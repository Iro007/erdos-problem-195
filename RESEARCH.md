# Erdős Problem #195 — Research Log

## Exact Statement

Source: [erdosproblems.com/195](https://www.erdosproblems.com/195), [erdosproblemaday.com/problem/195](https://erdosproblemaday.com/problem/195), `FormalConjectures/ErdosProblems/195.lean`.

> What is the largest $k$ such that in any one-sided arrangement $a_1, a_2, a_3, \dots$ of all integers (i.e., any bijection $f : \mathbb{N} \to \mathbb{Z}$), there must exist a monotone $k$-term arithmetic progression $a_{i_1}, a_{i_2}, \dots, a_{i_k}$ with $i_1 < i_2 < \dots < i_k$ and common difference $r \in \mathbb{Z} \setminus \{0\}$?

## Known Literature Bounds (as of 2026-12-20)

- **Lower bound:** $k \ge 3$ — Davis, Entringer, Graham, and Simmons (1977), *Acta Arithmetica* 34, 81–90.
- **Upper bound:** $k \le 4$ — Adenwalla (2022/2024), *Discrete Mathematics* 347, 114183 (`arXiv:2211.04451`), constructing a bijection $\mathbb{N} \to \mathbb{Z}$ avoiding monotone 5-APs by alternating mod-$8$ residue orders across powers-of-$8$ annuli $X_i = [-8^i, -8^{i-1}-1] \cup [8^{i-1}, 8^i-1]$.
- Thus Erdős Problem #195 is purely **binary**: **$k = 3$ or $k = 4$** (does there exist a 4-AP-free bijection $f : \mathbb{N} \to \mathbb{Z}$?).

## Recent Context (Sept–Dec 2026)

1. **Erdős #196 SOLVED (Sept 2026):** Boon Suan Ho (`arXiv:2609.12780`, *"A 4AP-free permutation of the positive integers"*, Lean 4: `github.com/boonsuan/4ap`) constructed a 4-AP-free bijection $\mathbb{N}_0 \to \mathbb{N}_0$ via recursive `Extend(P, T)` over the reverse colexicographic 2-adic order $\lhd_2$.
2. **Erdős #195 OPEN (Dec 2026):**
   - `/submission/mzs8b5` (2026-12-18, Nicolas Fernando Martini, verified partial bound): any hypothetical 4-AP-free bijection $f : \mathbb{N} \to \mathbb{Z}$ satisfies $\limsup T(r)/r \ge 3.6563$ (Lean) / $3.7386$ (paper).
   - `/submission/vgyc36` (2026-12-20, Abraham Ledesma Márquez, partial): Lean reformulation `three_iff_no_cross` and obstructions for restricted priority schemes.

## Experimental Log & Results

1. **Ho's `Extend(P, T)` reproduction (`scripts/exp_195.py`):**
   - Reproduces exact first 15 terms `[0, 1, 3, 2, 11, 7, 15, 9, 5, 6, 4, 2063, 1039, 527, 2575]` of `arXiv:2609.12780`.
   - At stage $n=4$ (`len=11, max=15`), fails $\lhd_2$-safety on $\mathbb{Z}$ via 2-in-$P$ violation `(11, 5 | -1, -7)` since `11 lhd_2 5`.
   - Z3 finds `(0, -1)` has NO proper $\lhd_2$-safe extension inside `[-12, 12]` (explained unconditionally by **Theorem 1**).
2. **p-adic orders & alternating 2-adic order (`scripts/exp_195_deep.py`, `scripts/exp_195_alt.py`):**
   - 3-adic orders $\lhd_3$ are 4-AP-free on $\mathbb{Z}$ but NOT 3-AP-free (so 1-in-$P$ violations occur, e.g., `(1, -18, -37, -56)` under `0 < 2 < 1`, and Lemma 1 fails).
   - Alternating 2-adic orders $\lhd_0$ ($\sigma = 1,0,1,0,\dots$) and $\lhd_1$ ($\sigma = 0,1,0,1,\dots$) are 3-AP-free, satisfy the 4-AP comparison identity, satisfy Lemma 1, swap under parity rescaling ($2x, 2x+1$), and have **no extremum in $\mathbb{Z}$** ($\mathbb{Z}_2$-extrema $-1/3, -2/3 \notin \mathbb{Z}$) (**Theorem 2**).
   - Non-2-adic sign-split order `prec_star = (N_0, lhd_2) · (-N_+, rhd_2)` failed Z3 safe extension checks for `[-R, R]` (`R=1,2,3`) inside `[-6, 6]` and fails Lemma 1 across the sign boundary.
3. **Obstruction checks under $\lhd_0$ (`scripts/exp_195_build.py`, `scripts/exp_195_check2.py`):**
   - Under $\lhd_0$, Z3 found `[0] -> 2` SAT (`[0, 4, 2, 1]`), `[0, -1] -> 1` SAT (`[0, -1, 1]`), and `[0, -1] -> 3` SAT (`[0, -1, 7, 3, -3, 5, 1]`).
   - However, `[0, -1] -> 2` was UNSAT inside `[-14, 14]` with at most 8 added elements, and `[0, -1, 1]` with `Q = P O [2]` was UNSAT inside `[-12, 12]`.
   - Greedy `rev-lt0` closure starting from `[0, -1]` and target `2` diverged exponentially (`|W|=41`, `max|W| = 6.97e9` for `c`, `2.43e19` for `d`).
   - Proved **Theorem 3 (Parity-Block Reflection Obstruction)**: any 3-AP-free order putting odd before even blocks $Q = P\,O\,E$ whenever $|E| \ge 2$ and $B_1 < B_2$, where $B_1 = \max(e_1, 2e_1 - L)$ and $B_2 = \min(e_2, 2e_2 - U)$.

## Failed Attempts & Blockers

- **Lifting Ho via $\lhd_2$ on $\mathbb{Z}$:** Blocked unconditionally by Theorem 1 (`-1` is the minimum of $\lhd_2$).
- **Lifting Ho via $\rhd_2$ on $\mathbb{Z}$:** Blocked unconditionally by Theorem 1 (`0` is the minimum of $\rhd_2$).
- **Lifting Ho via $\lhd_0$ with parity blocks `Q = P O E`:** Eliminates Theorem 1, but blocked unconditionally by Theorem 3 for $|E| \ge 2$ with wide $E$.
- **Interleaving Ho's $\mathbb{N}_0$ sequence with $-1 - \text{Ho}$:** Fails immediately (`(0, -1, -2, -3)` for `(q, -1-q)`, `(-1, 0, 1, 2)` for `(-1-q, q)`).
- **Lifting Adenwalla's powers-of-$8$ annuli $X_i$ to eliminate 4-APs:** Crossings $(a_1 \in X_{<i}, a_2 \in X_i, a_3, a_4 \in X_{i+1})$ motivate enforcing $\prec$-safe tail completion on $X_{\le i}$, which hits Theorems 1 and 3 (local avoidance inside $X_{\le i} \cup X_{i+1}$ alone is not covered by Theorem 3).
- **Unresolved full question ($k = 3$ vs $k = 4$):** Remains open. A full construction via $|E| = 1$ would require preserving closure under the reflection $x \mapsto 2e - x$ across recursive calls.

## Next Step

Finalize and independently verify `PROOF.md` via `scripts/verify_195.py`, run an adversarial referee subagent audit, resolve any objections, publish to `Iro007/erdos-problem-195`, submit as a `partial` result on `erdosproblemaday.com/submit`, and produce an animation of the findings.
