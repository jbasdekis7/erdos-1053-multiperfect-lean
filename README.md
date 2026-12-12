# Flat multiperfect numbers in Lean 4

For a positive integer $n$, let $\sigma(n)=\sum_{d\mid n}d$ be the sum of its positive divisors. If $\sigma(n)=kn$ for an integer $k$, then $n$ is *multiperfect* and $k$ is its *multiplicity*. Erdős Problem #1053 asks whether $k=o(\log\log n)$ as $n\to\infty$ through multiperfect numbers. Guy asks whether, for every fixed $k\ge 3$, only finitely many such $n$ exist. Both questions remain open in full generality. [Erdős Problem #1053](https://www.erdosproblems.com/1053)

Kevin A. Broughan and Qizhi Zhou call a positive integer *flat* if it has the form $n=2^a m$ with $a\ge 0$ and $m$ odd and squarefree (their Definition 1). In §5 of “Divisibility by 3 of Even Multiperfect Numbers of Abundancy 3 and 4” (*Journal of Integer Sequences* **13** (2010), Article 10.1.5), they ask for an upper bound on flat multiplicities and recall the conjecture that every even four-perfect number is divisible by 3. [Paper, §5, p. 9](https://cs.uwaterloo.ca/journals/JIS/VOL13/Broughan/broughan17d.pdf#page=9)

- **Multiplicity at most 4.** Every flat multiperfect number satisfies $k\le 4$. This proves Conjecture 7.6 of Zhou's thesis (*Multiply perfect numbers of low abundancy*, University of Waikato, 2010) and answers the question in §5 with a sharp bound: $n=1$, $6$, $120$ and $1379454720=2^8\cdot3\cdot5\cdot7\cdot19\cdot37\cdot73$ have $k=1$, $2$, $3$ and $4$. The proof goes through $k\le 9$ and $k\le 6$. Boundedness with an unspecified constant also follows from a general bound of Yi Yu ([doi:10.5281/zenodo.24730006](https://doi.org/10.5281/zenodo.24730006)). As a consequence, $k/\log\log n\to 0$ through multiperfect numbers with squarefree odd part. This restricted limit follows from bounded $k$ alone. It is not progress on Erdős's question, which concerns numbers of large multiplicity. [`multiplier_le_four_of_squarefree_odd_part`](reductions/FlatAbundancyFour.lean#L736) · [`multiplier_le_six_of_squarefree_odd_part`](reductions/PaperStrongerBound.lean#L364) · [`multiplier_le_nine_of_squarefree_odd_part`](reductions/GuySquarefreeMultiplier.lean#L229) · [`erdos_1053_squarefree_odd_part`](reductions/GuySquarefreeMultiplier.lean#L247)
- **Divisibility by 3 and an even exponent.** If $3\nmid m$, or if $a$ is odd, then $k\le 3$. Thus every flat multiperfect number with $k\ge 4$ has $3\mid m$, hence $3\mid n$, and $a$ even. At $k=4$ this proves the flat case of the divisibility conjecture recalled in §5. [`multiplier_le_three_of_three_not_dvd`](reductions/GuySmallPrimeCover.lean#L200) · [`three_dvd_of_fourperfect`](reductions/GuySmallPrimeCover.lean#L275) · [`multiplier_le_three_of_odd_exponent`](reductions/PaperStrongerBound.lean#L250) · [`three_dvd_and_even_exponent_of_four_le`](reductions/PaperStrongerBound.lean#L372)

**Paper.** J. Basdekis, *A bound on the abundancy of flat multiperfect numbers* (preprint, 2026), [doi:10.6084/m9.figshare.35304808](https://doi.org/10.6084/m9.figshare.35304808). It gives written proofs of the results above and discusses prior work. Version 1 proved $k\le 6$; version 2 adds $k\le 4$ (its Section 4). Its supplementary material contains this repository as of commit `0d9cf14`, together with the modules `PaperCorollaries`, `PaperStrongerBound` and `FlatAbundancyFour`. Those three modules were then added here unchanged.

## Proof idea

Apply the completely multiplicative weight defined by $F(2)=2$ and $F(p)=p-1$ for odd primes to the divisor-sum identity for $2^a m$. Among primes dividing $m$, only Mersenne primes can give $F(p+1)/F(p)\gt 1$. Their finite product of ratios is less than 4, and the factor at 2 is $F(2^{a+1}-1)/2^a\lt 2$. Thus $F(k)\lt 8$. Since $k\le F(k)^2\le 49$, a finite check gives $k\le 9$. For general $n$, let $s$ consist of 2 and the odd primes $p$ with $p^2\mid n$. Modify the weight to fix each prime in $s$. The ratios at these primes have product at most $2W=\prod_{p\in s}p/(p-1)$, where $W$ is the product over the odd primes in $s$. A sum of reciprocals bounds the remaining product by $e^{4W}$. Squaring gives $k\le(2W e^{4W})^2$. [Finite product estimate](reductions/GuySquarefreeMultiplier.lean#L106) · [Repeated-prime bound](reductions/GuyRepeatedPrimeMultiplier.lean#L303)

The paper sharpens the flat case. The Mersenne ratios multiply to at most 3, so $F(k)\lt 6$, which leaves $k\le 6$ or $k=9$. If $a$ is odd, then 3 divides $2^{a+1}-1$, and $k\le 3$. Next, compare the exponent of a small odd prime $\ell$ on the two sides of $(2^{a+1}-1)\prod_{p\mid m}(p+1)=k\,2^a m$. This forces primes $p\mid m$ with $\ell\mid p+1$, and their ratios are small. With $\ell=3$ this excludes $k=9$. A sharper Mersenne bound of $32/11$ and the primes 3, 5, 7, 11 and 13 then exclude $k=5$ and $k=6$. [Bound $k\le 6$](reductions/PaperStrongerBound.lean#L364) · [Exclusion of 5](reductions/FlatAbundancyFour.lean#L572) · [Exclusion of 6](reductions/FlatAbundancyFour.lean#L657)

## Repository map

In the flat classifications, the *index* is $t=a+1$. An index is *11-smooth* if all its prime divisors are at most 11.

The 11-smooth classifications below are not new results. The index of every flat multiperfect number has at most two prime factors, counted with multiplicity ([`cardFactors_exponent_succ_le_two`](reductions/FlatAbundancyFour.lean#L745)), so an 11-smooth index is at most 121. The computation of Cohen and Sorli ([*Integers* **12A** (2012), Article A6](https://math.colgate.edu/~integers/a6self/a6self.pdf), Theorem 7, which covers $a\le 718$) therefore already gives the same numbers, applied to $n/3$ for four-perfect numbers. The modules re-check them independently of that computation.

The Erdős 1053 limits below hold only for the families named. Erdős's question concerns all multiperfect numbers and remains open.

| Module | What it proves |
| --- | --- |
| **The paper's sharper bounds** | |
| [PaperCorollaries](reductions/PaperCorollaries.lean) | $k\ne 8$. Flat four-perfect numbers have even $a$, and the index of every flat multiperfect number has at most four prime factors, counted with multiplicity. |
| [PaperStrongerBound](reductions/PaperStrongerBound.lean) | $F(k)\lt 6$, which leaves $k\le 6$ or $k=9$. Also, $k\le 3$ when $a$ is odd, and a 3-adic count excludes $k=9$. Hence $k\le 6$, and $k\ge 4$ forces $3\mid m$ and $a$ even. |
| [FlatAbundancyFour](reductions/FlatAbundancyFour.lean) | Excludes $k=5$ and $k=6$, so $k\le 4$. Also shows that the index has at most two prime factors, counted with multiplicity. Twelve private declarations of PaperStrongerBound are copied into it verbatim. |
| **Multiplicity bounds and restricted Erdős 1053 limits** | |
| [GuySquarefreeMultiplier](reductions/GuySquarefreeMultiplier.lean) | The bound $k\le 9$, and the Erdős 1053 limit restricted to squarefree odd part. |
| [GuyRepeatedPrimeMultiplier](reductions/GuyRepeatedPrimeMultiplier.lean) | The bound in terms of $W$, and the limit restricted to numbers whose $W$, or whose number of repeated odd primes, is bounded. |
| [GuyGrowingRepeatedPrimes](reductions/GuyGrowingRepeatedPrimes.lean) | With $T=\log\log\log n$, the restricted limit holds when $W\le cT$ for fixed $0\lt c\lt 1/8$, or when at most $T^2/1024$ odd primes have squares dividing $n$. |
| **Flat 3- and 4-perfect structure and classifications** | |
| [GuyTriperfect](reductions/GuyTriperfect.lean) | A height and prime-successor product determine the odd part. For $k=3$ they give an exact test on $t$, which must be prime or semiprime. |
| [GuyTriperfectSmall](reductions/GuyTriperfectSmall.lean) | For 11-smooth $t$, re-verifies that the exponents $a$ that admit a flat triperfect number are exactly 3, 5, 8, 9, 13 and 14. |
| [GuyTriperfectChains](reductions/GuyTriperfectChains.lean) | A height bound passes from each divisor of $p+1$ to the odd prime $p$. Combining these chains with multiplicative orders rules out triperfect indices divisible by 1129, among other families. |
| [GuyTriperfectIndexGcd](reductions/GuyTriperfectIndexGcd.lean) | The unique flat triperfect number with $\gcd(t,2^t-1)\gt 1$ is $672$, at index 6. |
| [GuyTriperfectPrimitive](reductions/GuyTriperfectPrimitive.lean) | At $t=pq$ with $2^p-1$ and $2^q-1$ prime, tests triperfectness using the factor left in $2^t-1$ after removing each distinct prime among $2^p-1$ and $2^q-1$ once. |
| [GuyFourPerfect](reductions/GuyFourPerfect.lean) | Multiplication by 3 takes triperfect numbers coprime to 3 to four-perfect numbers. Re-verifies the classification of the flat four-perfect multiples of 3 with 11-smooth index. |
| [GuySmallPrimeCover](reductions/GuySmallPrimeCover.lean) | Proves $3\mid m$ for $k\ge 4$ and that at least one of 3, 5 and 7 divides $m$ for $k=3$. Completes that re-verification for all flat four-perfect numbers with 11-smooth index. |
| [GuySquarefreeResidues](reductions/GuySquarefreeResidues.lean) | At most $1+v_3(k)$ prime divisors of $m$ are congruent to 2 modulo 3, where $v_3(k)$ is the exponent of 3 in $k$. |
| **Guy variant reductions and obstructions** | |
| [R2](reductions/Erdos1053.erdos_1053.variants.guy.R2.lean) | For each fixed $k\ge 3$, bounds on repeated primes and on exponents at bounded primes imply finiteness. In that range, only $n=120$ occurs if every full prime power of exponent at least 2 in $n$ is at most 8. |
| [GuyH2](reductions/GuyH2.lean) | Given the repeated-prime bound, reduces the exponent bound to the prime 2. Also proves finiteness for odd numbers of fixed rational abundancy $\sigma(n)/n$ with a bounded number of distinct prime factors. |
| [GuyOddPerfect](reductions/GuyOddPerfect.lean) | Doubling identifies odd perfect numbers with triperfect numbers congruent to 2 modulo 4. Finiteness of all triperfect numbers would therefore imply finiteness of odd perfect numbers. The correspondence is classical (Cohen and Sorli, Lemma 1). |

## Reproduce the audit

With Git, Python 3.9 or later, and Lean’s toolchain manager `elan` (with `lake` on your path), run these commands from a directory where the two checkouts can sit side by side. The archive clone preserves line endings so that the audited source hashes also match on Windows. The pinned `formal-conjectures` manifest selects Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. [Pinned upstream checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

```sh
git clone --config core.autocrlf=false https://github.com/jbasdekis7/erdos-1053-multiperfect-lean.git
git clone https://github.com/google-deepmind/formal-conjectures.git
cd formal-conjectures
git checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
lake build FormalConjectures/ErdosProblems/1053.lean
cd ../erdos-1053-multiperfect-lean
python audit/verify.py ../formal-conjectures --check-board
```

The script builds all 17 modules with warnings as errors and runs `#print axioms` on 333 source declarations, including 119 public theorems and lemmas. The optional `--check-board` also checks a Guy reduction against two published source files fetched by hash. [Build record](audit/build.txt) · [Source hashes and imports](audit/modules.tsv) · [Declaration catalogue](audit/declarations.tsv) · [Raw axiom output](audit/axioms.txt)

These proofs were developed using AI coding agents and mechanically verified by the Lean 4.33.1 kernel. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`. Prior work is discussed in the paper above. [Apache-2.0 license](LICENSE)
