# Erdős Problem #195 — Obstructions to 2-Adic Completion Extensions

This repository presents a **partial result** on [Erdős Problem #195](https://www.erdosproblems.com/195) (`FormalConjectures/ErdosProblems/195.lean`):

> What is the largest $k$ such that every bijection $f : \mathbb{N} \to \mathbb{Z}$ contains a monotone $k$-term arithmetic progression?

It is known that $k \in \{3, 4\}$. Following Boon Suan Ho's September 2026 solution of Erdős #196 ($\mathbb{N}_0$, `arXiv:2609.12780`) via 2-adic completion extensions `Q = P O E`, this work **does not** settle whether $k = 3$ or $k = 4$, but proves three exact structural results explaining why Ho's framework does not lift directly to $\mathbb{Z}$:

1. **Theorem 1 (Extremum Trap Theorem):** Any 3-AP-free order $\prec$ on $\mathbb{Z}$ satisfying $a \prec b \iff c \prec d$ on 4-APs and having a minimum $a_* \in \mathbb{Z}$ traps all finite $\prec$-safe extensions of any prefix containing $a_*$ inside a fixed finite interval. In particular, Ho's order $\lhd_2$ on $\mathbb{Z}$ (minimum $-1$) admits no nested safe sequence covering $\mathbb{Z}$, and $(0, -1)$ has no proper $\lhd_2$-safe extension.
2. **Theorem 2 (Alternating 2-adic Orders $\lhd_0, \lhd_1$):** Alternating bit preferences by coordinate index yields 3-AP-free orders satisfying the 4-AP comparison identity, Lemma 1, and parity anti-self-similarity ($\lhd_0 \leftrightarrow \lhd_1$), with **no minimum or maximum in $\mathbb{Z}$** ($\mathbb{Z}_2$-extrema $-1/3, -2/3 \notin \mathbb{Z}$), removing the Theorem 1 trap.
3. **Theorem 3 (Parity-Block Reflection Obstruction):** For **every** 3-AP-free order $\prec$ on $\mathbb{Z}$ placing all odd integers before all even integers (including $\lhd_2$ and $\lhd_0$), no Ho-style parity-block extension $Q = P\,O\,E$ exists whenever $|E| \ge 2$ and $B_1 < B_2$, where $B_1 = \max(e_1, 2e_1 - L)$ and $B_2 = \min(e_2, 2e_2 - U)$ (in particular, whenever $E$ contains both an even $< \min P$ and an even $> \max P$, or satisfies $e_2 > \max(\max P, 2e_1 - \min P)$).

## Files

- [`PROOF.md`](PROOF.md) — Complete, self-contained proofs of Lemma 0 and Theorems 1–3, plus blocker analysis.
- [`RESEARCH.md`](RESEARCH.md) — Full research log, experiments, failed attempts, and references.
- [`scripts/verify_195.py`](scripts/verify_195.py) — Independent verification script (exact arithmetic + Z3 SMT checks).
- [`scripts/exp_195.py`](scripts/exp_195.py), [`scripts/exp_195_deep.py`](scripts/exp_195_deep.py), [`scripts/exp_195_alt.py`](scripts/exp_195_alt.py), [`scripts/exp_195_build.py`](scripts/exp_195_build.py), [`scripts/exp_195_check2.py`](scripts/exp_195_check2.py) — Exploratory experiments.
- [`animation/`](animation/) — GIF animation, standalone interactive HTML5 Canvas visualizer, and key scene PNGs.

## Reproduction

```bash
python scripts/verify_195.py
```

Requires Python 3.10+ and `z3-solver` (`pip install z3-solver`). Exits with code `0` when all checks pass.

## Author

Ignacio Rosales (`irosales1090.ir@gmail.com`)
