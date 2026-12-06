# Flat multiperfect numbers in Lean 4

A positive integer $n$ is *$k$-perfect* if its positive divisors sum to $kn$. Broughan and Zhou call an even number *flat* if $n=2^a m$ with $a\ge 1$ and $m$ odd and squarefree.

- **Unconditional multiplicity bound.** Every flat $k$-perfect number satisfies $k\le 9$. This answers the question in §5 asking for an upper bound on the possible multiplicities of flat multiperfect numbers. The Lean theorem `multiplier_le_nine_of_squarefree_odd_part` also allows $a=0$. [GuySquarefreeMultiplier.lean](reductions/GuySquarefreeMultiplier.lean#L229)
- **Divisibility by 3.** Every flat $k$-perfect number with $k\ge 4$ is divisible by 3. The theorem `multiplier_le_three_of_three_not_dvd` proves that $3\nmid m$ forces $k\le 3$. Thus $3\mid m$ and hence $3\mid n$ whenever $k\ge 4$. Taking $k=4$ proves the flat case of the §5 conjecture that every even four-perfect number is divisible by 3. [GuySmallPrimeCover.lean](reductions/GuySmallPrimeCover.lean#L200)

Both questions appear in Kevin A. Broughan and Qizhi Zhou, *Divisibility by 3 of Even Multiperfect Numbers of Abundancy 3 and 4*, **Journal of Integer Sequences** 13 (2010), Article 10.1.5, §5, p. 9. These proofs were checked by the Lean 4 kernel. Exhaustive historical-priority checking was outside the scope of this work. [Paper, §5](https://cs.uwaterloo.ca/journals/JIS/VOL13/Broughan/broughan17d.pdf#page=9)

## Partial results for Erdős 1053

For any $k$-perfect $n$, let $W$ be the product of $p/(p-1)$ over the odd primes $p$ with $p^2\mid n$, and let $r$ count those primes. Then $k\le(2W e^{4W})^2$. Writing $T=\log\log\log n$, the Erdős limit $k=o(\log\log n)$ holds on the family $W\le cT$ for each fixed $0<c<1/8$, and on the family $r\le T^2/1024$. The unrestricted Erdős limit and Guy’s finiteness question for each fixed $k\ge3$ remain open. [Multiplier bound](reductions/GuyRepeatedPrimeMultiplier.lean#L303) · [Restricted limits](reductions/GuyGrowingRepeatedPrimes.lean#L80)

## Reproduce the audit

Use Python 3.9 or later, Git, and a built checkout of `formal-conjectures` at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with Lake available through elan. Its manifest pins Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`. From the root of this archive, run the following command. The optional `--check-board` also verifies a Guy reduction step against two published source files fetched by hash. [Pinned upstream checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

```sh
python audit/verify.py /path/to/formal-conjectures --check-board
```

Lean **4.33.1** built all 14 modules with warnings as errors. The audit checked 262 source declarations, including 104 public theorems and lemmas. Every axiom reported belongs to the set `propext`, `Classical.choice`, `Quot.sound`. [Build record](audit/build.txt) · [Source hashes and imports](audit/modules.tsv) · [Declaration catalogue](audit/declarations.tsv) · [Raw axiom output](audit/axioms.txt)
