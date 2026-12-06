"""Rebuild the Erdős 1053 archive and audit its explicitly declared constants."""

import argparse
import base64
import csv
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from graphlib import TopologicalSorter
from pathlib import Path
from urllib.request import Request, urlopen


LEAN = "4.33.1"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
FLAGS = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
DECL = re.compile(
    r"^(?:(private|protected)\s+)?(?:noncomputable\s+)?"
    r"(theorem|lemma|def|abbrev|structure|inductive|class|axiom|opaque|instance)\s+([^\s:({\[]+)"
)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(args, cwd, env, output=None):
    cmd = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if output:
        output.write_text(cmd.stdout, encoding="utf-8")
    if cmd.returncode:
        raise RuntimeError(f"{args} failed ({cmd.returncode})\n{cmd.stdout[-5000:]}")
    return cmd.stdout.strip()


def write_table(path, header, rows):
    with path.open("w", encoding="utf-8", newline="") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(header)
        w.writerows(rows)


def scan(path):
    namespace = []
    decls = []
    deps = []
    for original in path.read_text(encoding="utf-8-sig").splitlines():
        line = original.strip()
        if line.startswith("import "):
            deps.extend(w.strip("«»") for w in line.split()[1:])
        elif line.startswith("namespace "):
            namespace.append(line.split()[1])
        elif line == "end" or line.startswith("end "):
            if namespace:
                namespace.pop()
        elif match := DECL.match(line):
            visibility, kind, name = match.groups()
            decls.append((visibility or "public", kind, ".".join([*namespace, name])))
    if not decls or len({name for _, _, name in decls}) != len(decls):
        raise ValueError(f"Missing or duplicate declarations in {path}")
    return deps, decls


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("formal_conjectures", type=Path, help="Pinned checkout with its Lake dependencies built")
    ap.add_argument("--output", type=Path, help="Empty output directory (default: a fresh temporary directory)")
    ap.add_argument("--sources", type=Path, default=Path(__file__).resolve().parents[1] / "reductions")
    ap.add_argument("--check-board", action="store_true",
                    help="Also check the exact board leaf against two published GitHub blobs")
    args = ap.parse_args()
    project = args.formal_conjectures.resolve()
    work = args.output.resolve() if args.output else Path(tempfile.mkdtemp(prefix="erdos1053-audit-"))
    work.mkdir(parents=True, exist_ok=True)
    if any(work.iterdir()):
        raise ValueError(f"Output directory must be empty: {work}")
    print(f"Audit directory: {work}", flush=True)
    source = work / "sources"
    build = work / "oleans"
    source.mkdir()
    build.mkdir()
    env = dict(os.environ, LEAN_PATH=str(build), GIT_NO_LAZY_FETCH="1")
    lake = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / ("lake.exe" if os.name == "nt" else "lake"))
    lean = [lake, "env", "lean"]
    version = run([*lean, "--version"], project, env)
    if (project / "lean-toolchain").read_text().strip() != f"leanprover/lean4:v{LEAN}" or not re.search(r"version 4\.33\.1\b", version):
        raise ValueError(f"Wrong Lean toolchain: {version}")
    for checkout, expected in [(project, FORMAL), (project / ".lake/packages/mathlib", MATHLIB)]:
        if run(["git", "rev-parse", "HEAD"], checkout, env) != expected:
            raise ValueError(f"Wrong revision in {checkout}, expected {expected}")

    files = {p.stem: p for p in sorted(args.sources.glob("*.lean"))}
    if not files:
        raise ValueError(f"No Lean modules in {args.sources}")
    graph = {m: [d for d in scan(p)[0] if d in files] for m, p in files.items()}
    order = list(TopologicalSorter(graph).static_order())
    inventory = {}
    module_rows = []
    build_log = [version, f"formal-conjectures {FORMAL}", f"mathlib {MATHLIB}", " ".join(FLAGS)]
    for module in order:
        path = source / files[module].name
        shutil.copyfile(files[module], path)
        imports, decls = scan(path)
        if [d for d in imports if d in files] != graph[module]:
            raise ValueError(f"Imports changed during the build: {module}")
        print(f"Building {module}", flush=True)
        run([*lean, "-R", str(source), *FLAGS, "-o", str(build / (module + ".olean")), str(path)],
            project, env, work / (module + ".log"))
        inventory[module] = decls
        module_rows.append([module, sha(path), len(decls), ", ".join(graph[module])])
        build_log.append(f"PASS {module}")
    (work / "build.txt").write_text("\n".join(build_log) + "\n", encoding="utf-8")
    write_table(work / "modules.tsv", ["module", "source_sha256", "authored_declarations", "local_imports"], module_rows)
    audit_snapshot(work, project, lean, env, inventory, args.sources)
    if args.check_board:
        check_board(work, project, lean, env)


def audit_snapshot(work, project, lean, env, inventory, source_dir):
    # Recover kernel names from the built modules. Private names contain the module
    # and a numeric scope that cannot be reconstructed by concatenating identifiers.
    checks = [*(f"import «{m}»" for m in inventory), "import Lean", "",
              "/-! Axiom audit for the Erdős 1053 archive. -/", "",
              "open Lean Elab Command", "set_option pp.privateNames true"]
    for module, decls in inventory.items():
        checks += ["", "run_cmd do", "  let env ← getEnv", f"  let modName := `«{module}»",
                   "  let mut want : NameSet := {}"]
        checks += [f"  want := want.insert `{name}" for _, _, name in decls]
        checks.extend([
            '  let some idx := env.getModuleIdx? modName | throwError "Module missing: {modName}"',
            '  for nm in env.header.moduleData[idx.toNat]!.constNames do',
            '    let userName := (privateToUserName? nm).getD nm',
            '    if want.contains userName then',
            '      logInfo m!"DECL|{modName}|{userName}|{nm}"',
            '      elabCommand (← `(#print axioms $(mkIdent nm)))',
        ])
    audit = work / "AxiomAudit.lean"
    audit.write_text("\n".join(checks) + "\n", encoding="utf-8")
    raw = run([*lean, *FLAGS, str(audit)], project, env, work / "axioms.txt")
    records = {}
    for section in re.split(r"(?m)^DECL\|", raw)[1:]:
        header, _, body = section.partition("\n")
        module, name, kernel_name = header.strip().split("|")
        # Module names whose single component contains dots are printed quoted by Lean.
        key = (module.strip("«»"), name)
        body = " ".join(body.split())
        expected = re.escape(kernel_name)
        match = re.fullmatch(rf"'{expected}' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])", body)
        if not match or key in records:
            raise ValueError(f"Unexpected or duplicate audit entry: {header} {body}")
        axioms = match[1].split(", ") if match[1] else []
        if set(axioms) - ALLOWED:
            raise ValueError(f"Unexpected axioms in {name}: {axioms}")
        records[key] = ", ".join(axioms)
    expected_names = {(m, n) for m, ds in inventory.items() for _, _, n in ds}
    if records.keys() != expected_names:
        raise ValueError(f"Audit coverage mismatch: {records.keys() ^ expected_names}")
    files = list(source_dir.glob("*.lean"))
    if set(inventory) != {p.stem for p in files} or any(
        sha(p) != sha(work / "sources" / p.name) for p in files
    ):
        raise ValueError("Local sources changed during the build. Rerun on the final version.")
    rows = [[m, v, k, n, records[m, n]] for m in inventory for v, k, n in inventory[m]]
    write_table(work / "declarations.tsv", ["module", "visibility", "kind", "declaration", "axioms"], rows)
    print(f"Verified {len(files)} modules and {len(rows)} source declarations.", flush=True)


def check_board(work, project, lean, env):
    board = work / "board"
    parents = board / "OMAReductions"
    parents.mkdir(parents=True)
    env = dict(env, LEAN_PATH=str(board) + os.pathsep + str(work / "oleans"))
    root = "R_Erdos1053_erdos_1053_variants_guy_R1"
    for name, blob in [(root, "23bedfbd6d060156fa11446edf822d97f028267f"),
                       (root + "_H1_R1", "b5e07f493f61301fac93844ac42b72426827bf2d")]:
        url = "https://api.github.com/repos/lefttosolve2/open-math-agents/git/blobs/" + blob
        with urlopen(Request(url, headers={"User-Agent": "Erdos1053-archive-read/1"}), timeout=30) as r:
            data = base64.b64decode(json.load(r)["content"])
        if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() != blob:
            raise ValueError(f"Unexpected board source for {name}")
        path = parents / (name + ".lean")
        path.write_bytes(data)
        # The published child lacks a module docstring. Only that parent uses the style exception.
        flags = ["-Dlinter.style.moduleDocstring=false"] if name.endswith("_H1_R1") else []
        run([*lean, "-R", str(board), "-DwarningAsError=true", *flags, "-o",
             str(path.with_suffix(".olean")), str(path)], project, env, board / (name + ".log"))
    bridge = Path(__file__).resolve().with_name("GuyR1H1R1H3.lean")
    output = run([*lean, "-R", str(bridge.parent), *FLAGS, str(bridge)], project, env, board / "match.txt")
    if output != "'Archive.guy_r1_h1_r1_h3' depends on axioms: [propext, Classical.choice, Quot.sound]":
        raise ValueError(f"Unexpected board-leaf audit: {output}")
    print("Verified Guy.R1.H1.R1.H3 against the published parents.", flush=True)


if __name__ == "__main__":
    main()
