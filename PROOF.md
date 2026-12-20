# Obstructions to Lifting 2-Adic Completion Extensions from Erdős #196 to Erdős #195

**Problem:** Erdős Problem #195 ([erdosproblems.com/195](https://www.erdosproblems.com/195), `FormalConjectures/ErdosProblems/195.lean`).  
**Claim type:** **Partial result** (structural obstruction theorems + alternating 2-adic order analysis). This note **does not** settle whether the answer to Erdős Problem #195 is $3$ or $4$.  
**Author:** Ignacio Rosales (`irosales1090.ir@gmail.com`).  
**Verification script:** [`scripts/verify_195.py`](scripts/verify_195.py) (exact integer arithmetic and Z3 SMT checks, exit code `0`).

---

## 1. Exact Statement and Context

> What is the largest $k$ such that every one-sided arrangement $a_1, a_2, a_3, \dots$ of all integers (i.e., every bijection $f : \mathbb{N} \to \mathbb{Z}$) contains a monotone $k$-term arithmetic progression $a_{i_1}, a_{i_2}, \dots, a_{i_k}$ with $i_1 < i_2 < \dots < i_k$ and common difference $r \in \mathbb{Z} \setminus \{0\}$?

Known bounds:
- $k \ge 3$: Davis, Entringer, Graham, and Simmons (1977), *Acta Arithmetica* 34, 81–90.
- $k \le 4$: Adenwalla (2022/2024), *Discrete Mathematics* 347, 114183 (`arXiv:2211.04451`), constructing a bijection $\mathbb{N} \to \mathbb{Z}$ avoiding monotone 5-APs.

Thus #195 asks solely whether $k = 3$ or $k = 4$, i.e., whether a 4-AP-free bijection $\mathbb{N} \to \mathbb{Z}$ exists.

In September 2026, Boon Suan Ho solved the $\mathbb{N}$-version (**Erdős Problem #196**, posed on positive integers $\mathbb{N}$; Ho constructs a permutation on $\mathbb{N}_0 = \{0, 1, 2, \dots\}$ and shifts by $+1$) in `arXiv:2609.12780` (*"A 4AP-free permutation of the positive integers"*, formalized at `github.com/boonsuan/4ap`). Ho introduced the reverse colexicographic 2-adic order $\lhd_2$ on $\mathbb{N}_0$, defined the completion $\mathcal{C}_\prec(P)$ placing a finite duplicate-free word $P$ before the remaining elements ordered by $\prec$, called $P$ *$\prec$-safe* if $\mathcal{C}_\prec(P)$ is 4-AP-free, and proved a recursive `Extend(P, T)` lemma appending parity-separated blocks $Q = P\,O\,E$ (new odds $O$ before new evens $E$).

Here we analyze structural barriers to lifting Ho's safe-completion framework from $\mathbb{N}_0$ to $\mathbb{Z}$:

1. **Theorem 1 (Extremum Trap Theorem):** Any 3-AP-free strict linear order $\prec$ on $\mathbb{Z}$ with the 4-AP comparison identity and a minimum element $a_* \in \mathbb{Z}$ traps every finite $\prec$-safe extension of any prefix containing $a_*$ inside a fixed bounded interval. In particular, Ho's two's-complement order $\lhd_2$ (minimum $a_* = -1$) cannot enumerate $\mathbb{Z}$ via nested safe prefixes, and the word $(0, -1)$ admits no proper $\lhd_2$-safe extension.
2. **Theorem 2 (Alternating 2-adic Orders):** The periodic alternating 2-adic orders $\lhd_0, \lhd_1$ (with bit preferences alternating $1 \prec 0$ and $0 \prec 1$ by bit index) preserve 3-AP-freeness, the 4-AP comparison identity, Lemma 1 (reverse-ordered finite sets are safe), and parity anti-self-similarity ($\lhd_0 \leftrightarrow \lhd_1$), while having **no minimum or maximum in $\mathbb{Z}$** (their $\mathbb{Z}_2$-extrema are $-1/3, -2/3 \notin \mathbb{Z}$), thereby removing the Theorem 1 trap.
3. **Theorem 3 (Parity-Block Reflection Obstruction):** Even after eliminating the extremum trap, **every** 3-AP-free strict linear order $\prec$ on $\mathbb{Z}$ placing all odd integers before all even integers (including $\lhd_2$, $\lhd_0$, and every 2-adic sign-sequence order with bit-0 rule $1 \prec 0$; dually $0 \prec 1$ with $P\,E\,O$) blocks Ho-style parity-block extensions $Q = P\,O\,E$ whenever $|E| \ge 2$ and $B_1 < B_2$, where $B_1 = \max(e_1, 2e_1 - L)$ and $B_2 = \min(e_2, 2e_2 - U)$. Unlike $\mathbb{N}_0$—where reflections $x \mapsto 2e - x$ fall below $0$—$\mathbb{Z}$ has no boundary to absorb them.

---

## 2. Preliminaries: Exact Finite Characterization of $\prec$-Safety

Let $\prec$ be a strict linear order on $\mathbb{Z}$. For a finite word $P = (p_1, \dots, p_\ell)$ of distinct integers in $\mathbb{Z}$, denote by $\mathcal{C}_\prec(P)$ the strict linear order on $\mathbb{Z}$ obtained by listing $p_1, \dots, p_\ell$ first (in that order), followed by $\mathbb{Z} \setminus P$ ordered by $\prec$. We say $P$ is *$\prec$-safe* if $\mathcal{C}_\prec(P)$ contains no 4-AP $(a, a+r, a+2r, a+3r)$ with $r \in \mathbb{Z} \setminus \{0\}$. We say $Q$ is a *finite $\prec$-safe extension* of $P$ if $Q$ is $\prec$-safe and has $P$ as a prefix ($Q = P\,W$ for some finite word $W$ of distinct integers in $\mathbb{Z} \setminus P$); it is *proper* if $W$ is nonempty.

Here and throughout, we call $(a, b, c, d)$ a *4-AP* if $b - a = c - b = d - c = r$ for some $r \in \mathbb{Z} \setminus \{0\}$, and say it occurs in a strict linear order $\prec'$ if $a \prec' b \prec' c \prec' d$. Similarly, $\prec$ is *3-AP-free* if there are no $a \in \mathbb{Z}$ and $r \in \mathbb{Z} \setminus \{0\}$ with $a \prec a+r \prec a+2r$. We say $\prec$ satisfies the *4-AP comparison identity* if for every 4-AP $(a, b, c, d)$,
$$a \prec b \iff c \prec d. \tag{1}$$

**Lemma 0 (Finite Characterization of $\prec$-Safety).** Suppose $\prec$ is 3-AP-free on $\mathbb{Z}$. Then a finite duplicate-free word $P$ over $\mathbb{Z}$ is $\prec$-safe if and only if there is no pair $(a, b)$ in $P$ with $a$ preceding $b$ in $P$ satisfying any of the following (where $c = 2b - a$ and $d = 3b - 2a$):
- **(2-in-$P$):** $c \notin P$, $d \notin P$, and $c \prec d$;
- **(3-in-$P$):** $c \in P$ strictly after $b$ in $P$, and $d \notin P$;
- **(4-in-$P$):** $c, d \in P$ with $a, b, c, d$ occurring in that order in $P$.

If $\prec$ also satisfies $(1)$, the condition $c \prec d$ in (2-in-$P$) is equivalent to $a \prec b$.

*Proof.* Every element of $P$ precedes every element of $\mathbb{Z} \setminus P$ in $\mathcal{C}_\prec(P)$, so for any 4-AP $(a, b, c, d)$ occurring in $\mathcal{C}_\prec(P)$, the intersection $\{a, b, c, d\} \cap P$ is an initial segment of length $t \in \{0, 1, 2, 3, 4\}$. If $t = 0$, then $(a, b, c)$ is a 3-AP in $(\mathbb{Z} \setminus P, \prec)$; if $t = 1$, then $(b, c, d)$ is a 3-AP in $(\mathbb{Z} \setminus P, \prec)$; both contradict 3-AP-freeness of $\prec$. The remaining cases $t = 2, 3, 4$ correspond precisely to (2-in-$P$), (3-in-$P$), and (4-in-$P$), noting that $a, b, c, d$ are automatically distinct since $r = b - a \neq 0$. The equivalence $c \prec d \iff a \prec b$ is $(1)$. $\square$

*(Remark: Throughout, we use $P$ both for the word and for its underlying finite set of entries.)*

---

## 3. Main Results

### Theorem 1 (Extremum Trap Theorem for $\prec$-Safe Extensions on $\mathbb{Z}$)

Let $\prec$ be a 3-AP-free strict linear order on $\mathbb{Z}$ satisfying the 4-AP comparison identity $(1)$, and suppose $\prec$ has a minimum element $a_* \in \mathbb{Z}$ (i.e., $a_* \prec x$ for all $x \in \mathbb{Z} \setminus \{a_*\}$). Let $P$ be any finite $\prec$-safe word containing $a_*$, let $B \subset P$ be the set of entries strictly preceding $a_*$ in $P$, and set
$$M^- = \min(B \cup \{a_*\}), \qquad M^+ = \max(B \cup \{a_*\}).$$
Then every finite $\prec$-safe extension $Q = P\,W$ of $P$ satisfies
$$Q \subseteq [M^-, M^+].$$
In particular, no sequence $(P^{(n)})_{n \ge 0}$ of finite $\prec$-safe words such that each $P^{(n)}$ is a prefix of $P^{(n+1)}$ can satisfy $\bigcup_{n \ge 0} P^{(n)} = \mathbb{Z}$.

*Proof.* Let $Q = P\,W$ be a finite $\prec$-safe extension of $P$, and let $S$ be the finite set of entries of $Q$ occurring strictly after $a_*$ in $Q$. As sets, $Q = B \cup \{a_*\} \cup S$ with $B \cup \{a_*\} \subseteq [M^-, M^+]$, so it suffices to show $S \subseteq [M^-, M^+]$. Suppose for contradiction that $S \not\subseteq [M^-, M^+]$. (Notice the argument below uses only that $Q$ is $\prec$-safe.)

- **Case 1: $\max S > M^+$.** Let $x^* = \max S$. Then $x^* > M^+ \ge a_*$, so $r = x^* - a_* > 0$. Set $c = x^* + r = 2x^* - a_*$ and $d = x^* + 2r = 3x^* - 2a_*$. Clearly $a_* < x^* < c < d$. Since $c, d > x^* = \max S$, neither lies in $S$; since $c, d > x^* > M^+ = \max(B \cup \{a_*\})$, neither lies in $B \cup \{a_*\}$. Hence $c, d \notin Q$. Because $a_*$ precedes $x^*$ in $Q$ and $a_* \prec x^*$ (as $a_*$ is the minimum of $\prec$ and $x^* \neq a_*$), Lemma 0 (2-in-$P$ with $(1)$) implies $Q$ is not $\prec$-safe, a contradiction.

- **Case 2: $\min S < M^-$.** Let $x_* = \min S$. Then $x_* < M^- \le a_*$, so $r = x_* - a_* < 0$. Set $c = x_* + r = 2x_* - a_*$ and $d = x_* + 2r = 3x_* - 2a_*$. Clearly $d < c < x_* < a_*$. Since $c, d < x_* = \min S$, neither lies in $S$; since $c, d < x_* < M^- = \min(B \cup \{a_*\})$, neither lies in $B \cup \{a_*\}$. Hence $c, d \notin Q$. Again $a_*$ precedes $x_*$ in $Q$ and $a_* \prec x_*$, contradicting Lemma 0.

For the final claim, if $\bigcup_{n \ge 0} P^{(n)} = \mathbb{Z}$, choose $n_0$ with $a_* \in P^{(n_0)}$. Then every $P^{(n)}$ for $n \ge n_0$ is a finite $\prec$-safe extension of $P^{(n_0)}$, hence contained in the fixed finite interval $[M^-, M^+]$ determined by $P^{(n_0)}$, contradicting $\bigcup_{n \ge 0} P^{(n)} = \mathbb{Z}$. $\square$

*Clarification on scope:* Theorem 1 rules out extending $P$ while preserving *$\prec$-safety* ($\mathcal{C}_\prec(Q)$ 4-AP-free). It does **not** rule out extending $P$ to an arbitrary finite 4-AP-free word covering larger intervals.

#### Corollary 1a (Failure of Ho's Order $\lhd_2$ and Its Dual $\rhd_2$ on $\mathbb{Z}$)

Define $\lhd_2$ on $\mathbb{Z}$ via the infinite two's-complement bit expansion $b_k(m) = \lfloor m / 2^k \rfloor \bmod 2 \in \{0, 1\}$ ($k \in \mathbb{N}_0$): for distinct $m, n \in \mathbb{Z}$, let $k$ be the least index with $b_k(m) \neq b_k(n)$, and set $m \lhd_2 n \iff b_k(m) > b_k(n)$. This is the natural extension of Boon Suan Ho's order from $\mathbb{N}_0$ to $\mathbb{Z}$ (it is the $\sigma = (1, 1, \dots)$ instance of the general $\lhd_\sigma$ family defined in Theorem 2 below, so by the same proof as Theorem 2(1)–(2) it is a 3-AP-free strict linear order satisfying $(1)$; it restricts to Ho's order on $\mathbb{N}_0$ and satisfies $2x \lhd_2 2y \iff x \lhd_2 y \iff 2x+1 \lhd_2 2y+1$).

1. Since $b_k(-1) = 1$ for all $k \ge 0$, the integer $a_* = -1$ is the **minimum** element of $\lhd_2$ on $\mathbb{Z}$. Hence Theorem 1 applies to $\lhd_2$: no nested sequence of $\lhd_2$-safe prefixes can enumerate $\mathbb{Z}$.
2. The word $P = (0, -1)$ is $\lhd_2$-safe (since $-1 \lhd_2 0$, not $0 \lhd_2 -1$) and has $B = \{0\}$, $a_* = -1$, so $[M^-, M^+] = [-1, 0] = P$. Thus $(0, -1)$ admits **no proper finite $\lhd_2$-safe extension** whatsoever.
3. For the dual order $\rhd_2$ ($m \rhd_2 n \iff n \lhd_2 m$, which is $\lhd_\sigma$ with $\sigma = (0, 0, \dots)$ and hence also a 3-AP-free strict linear order satisfying $(1)$), the integer $a_* = 0$ (all bits $0$) is the **minimum** element. Hence Theorem 1 also applies to $\rhd_2$, and $(-1, 0)$ admits no proper finite $\rhd_2$-safe extension.
4. More generally, for any integer $p \ge 2$ and any fixed strict digit order $\pi$ on $\{0, \dots, p-1\}$, consider the least-significant-digit-first $p$-adic order $\lhd_{p,\pi}$ on $\mathbb{Z}$ defined from the standard base-$p$ digits $d_k(m) = \lfloor m / p^k \rfloor \bmod p \in \{0, \dots, p-1\}$. If $\lhd_{p,\pi}$ satisfies the assumptions of Theorem 1 and the $\pi$-minimum digit is $0$ or $p-1$, then $a_* = 0$ (all digits $0$) or $a_* = -1$ (all digits $p-1$) lies in $\mathbb{Z}$ and Theorem 1 applies. *(Note: this corollary is non-vacuous for powers of $2$, e.g. $p = 4$ with $\pi = (0, 2, 3, 1)$, and vacuous whenever $p$ has an odd prime factor: writing $p = 2^m q$ with $m \ge 0$ and $q \ge 3$ odd, testing step $r = 2^m$ modulo $p$ forces the truth value of $(x \bmod p) <_\pi ((x+r) \bmod p)$ to agree with $((x+2r) \bmod p) <_\pi ((x+3r) \bmod p)$, hence to be constant along the $q$-cycle since $\gcd(2, q) = 1$, creating a directed cycle in $<_\pi$.)*

*(Remark on the maximum element: An element $a^*$ satisfying $x \prec a^*$ for all $x \neq a^*$ does **not** trigger Theorem 1 via pairs $(a^*, x)$, because $x \prec a^*$ rather than $a^* \prec x$; pairs $(b, a^*)$ with $b \in B$ can still trigger (2-in-$P$), forcing reflections of $B$ rather than trapping entries after $a^*$. Thus $0 = \max(\mathbb{N}_0, \lhd_2)$ causes no trap in Ho's proof on $\mathbb{N}_0$, whereas $-1 = \min(\mathbb{Z}, \lhd_2)$ breaks it on $\mathbb{Z}$.)*

---

### Theorem 2 (Alternating 2-adic Orders Eliminate the Extremum Trap)

For any binary sequence $\sigma = (\sigma_0, \sigma_1, \dots) \in \{0, 1\}^{\mathbb{N}_0}$, define $\lhd_\sigma$ on $\mathbb{Z}$ by setting, for distinct $m, n \in \mathbb{Z}$ with least differing two's-complement bit $k = \min\{j \ge 0 : b_j(m) \neq b_j(n)\}$,
$$m \lhd_\sigma n \iff b_k(m) = \sigma_k.$$
Specialize to the two periodic alternating sequences $\sigma^{(0)} = (1, 0, 1, 0, \dots)$ (so $\sigma^{(0)}_k = 1 - (k \bmod 2)$) and $\sigma^{(1)} = (0, 1, 0, 1, \dots)$ (so $\sigma^{(1)}_k = k \bmod 2$), and write $\lhd_0 = \lhd_{\sigma^{(0)}}$ and $\lhd_1 = \lhd_{\sigma^{(1)}}$. (Notice that $\lhd_0$ puts all odd integers before all even integers, while $\lhd_1$ puts all even integers before all odd integers; also $\lhd_1$ is the dual of $\lhd_0$.)

Then for both $i \in \{0, 1\}$:
1. **Strict linear order:** $\lhd_i$ is a strict linear order on $\mathbb{Z}$.
2. **3-AP-freeness and 4-AP comparison identity:** $\lhd_i$ is 3-AP-free on $\mathbb{Z}$ and satisfies $(1)$ for every 4-AP $(a, b, c, d)$ in $\mathbb{Z}$.
3. **Parity anti-self-similarity:** For all $x, y \in \mathbb{Z}$,
   $$2x \lhd_0 2y \iff x \lhd_1 y \iff 2x+1 \lhd_0 2y+1,$$
   $$2x \lhd_1 2y \iff x \lhd_0 y \iff 2x+1 \lhd_1 2y+1.$$
4. **Lemma 1 holds on $\mathbb{Z}$:** Every finite subset $S \subset \mathbb{Z}$, listed without repetition in reverse $\lhd_i$-order, is $\lhd_i$-safe.
5. **No extremum in $\mathbb{Z}$:** $\lhd_i$ has neither a minimum nor a maximum element in $\mathbb{Z}$. (In the 2-adic integers $\mathbb{Z}_2$, its infimum and supremum are $\{-1/3, -2/3\} \not\subset \mathbb{Z}$.) Thus Theorem 1 does not apply to $\lhd_0$ or $\lhd_1$.

*Proof.* Items 1 and 2 hold for **every** $\sigma \in \{0, 1\}^{\mathbb{N}_0}$ (including $\sigma = (1, 1, \dots)$ for $\lhd_2$ and $\sigma = (0, 0, \dots)$ for $\rhd_2$):

1. The map $\phi : \mathbb{Z} \to \{0, 1\}^{\mathbb{N}_0}$, $\phi(m) = (b_k(m))_{k \ge 0}$, is injective: if $m \neq n$, choose $K \ge 1$ with $2^K > |m - n|$; then $2^K \nmid (m - n)$, so $m$ and $n$ cannot agree modulo $2^K$. For every $K \ge 1$, the tuple $(b_0(m), \dots, b_{K-1}(m)) \in \{0, 1\}^K$ satisfies $m \equiv \sum_{j=0}^{K-1} b_j(m) 2^j \pmod{2^K}$ (proved by induction on $K$: writing $m = 2q + r$ with $q = \lfloor m/2 \rfloor$ and $r = m \bmod 2 \in \{0, 1\}$, we have $\lfloor m / 2^k \rfloor = \lfloor q / 2^{k-1} \rfloor$ for all $k \ge 1$). Thus $m$ and $n$ must differ at some index $k < K$. Therefore $\lhd_\sigma$ is the pullback along the injection $\phi$ of the lexicographic order on $\{0, 1\}^{\mathbb{N}_0}$ that orders coordinate $k$ by $\sigma_k \prec (1 - \sigma_k)$. Lexicographic order over the well-ordered index set $\mathbb{N}_0$ is a strict linear order, so $\lhd_\sigma$ is a strict linear order on $\mathbb{Z}$.

2. Let $a \in \mathbb{Z}$ and $r \in \mathbb{Z} \setminus \{0\}$. Write $r = 2^k q$ with $k \ge 0$ and $q$ odd. For every $t \in \mathbb{Z}$, $(a + tr) - a = t q \cdot 2^k$, so $a + tr \equiv a \pmod{2^k}$ and hence $b_j(a + tr) = b_j(a)$ for all $0 \le j < k$. Writing $a = s \cdot 2^k + u$ with $s \in \mathbb{Z}$ and $0 \le u < 2^k$, we have $\lfloor (a + tr) / 2^k \rfloor = s + tq$ in $\mathbb{Z}$, whose parity (i.e., $b_k(a + tr)$) is $b_k(a) + t \pmod 2$ since $q$ is odd. Thus $k$ is the least differing index of any two consecutive terms of $(a, a+r, a+2r, a+3r)$, with $b_k(a) = b_k(a+2r) \neq b_k(a+r) = b_k(a+3r)$. For a 3-AP $(a, a+r, a+2r)$, this forces $a+r$ either to precede both $a$ and $a+2r$ (if $b_k(a+r) = \sigma_k$) or to follow both (if $b_k(a+r) \neq \sigma_k$), so $\lhd_\sigma$ is 3-AP-free. For a 4-AP $(a, b, c, d)$, $a \lhd_\sigma b \iff b_k(a) = \sigma_k \iff b_k(c) = \sigma_k \iff c \lhd_\sigma d$, establishing $(1)$.

3. For $x = y$, all three strict comparisons are false. For $x \neq y$ and $r \in \{0, 1\}$, we have $\lfloor (2x + r)/2 \rfloor = x$, so $b_0(2x+r) = r$ and $b_k(2x+r) = b_{k-1}(x)$ for all $k \ge 1$. Hence the least differing bit of $(2x+r, 2y+r)$ is $k + 1$, where $k$ is the least differing bit of $(x, y)$. Since $\sigma^{(0)}_{k+1} = \sigma^{(1)}_k$ and $\sigma^{(1)}_{k+1} = \sigma^{(0)}_k$, we get $2x + r \lhd_0 2y + r \iff b_k(x) = \sigma^{(0)}_{k+1} = \sigma^{(1)}_k \iff x \lhd_1 y$, and symmetrically with $0$ and $1$ swapped.

4. Let $P$ list a finite set $S \subset \mathbb{Z}$ in reverse $\lhd_i$-order. Suppose $(a, b, c, d)$ is a 4-AP in $\mathcal{C}_{\lhd_i}(P)$. By Lemma 0, at least two terms lie in $P$: if $3$ or $4$ lie in $P$, then $(a, b, c)$ is a 3-AP in reverse $\lhd_i$-order, contradicting 3-AP-freeness of $\lhd_i$ (as $(c, b, a)$ would be a 3-AP in $\lhd_i$). Thus $a, b \in P$ and $c, d \notin P$. Since $P$ is in reverse $\lhd_i$-order, $b \lhd_i a$, so $\neg(a \lhd_i b)$; by Lemma 0 and $(1)$, this contradicts $c \lhd_i d$.

5. For any $m \in \mathbb{Z}$, choose $K \ge 1$ such that $2^K > |m|$. Then $b_j(m)$ is constant for all $j \ge K$, with value $c = 0$ if $m \ge 0$ and $c = 1$ if $m < 0$. Fix $i \in \{0, 1\}$. Since $\sigma^{(i)}_j$ alternates between $0$ and $1$, there exist $j_1, j_2 \ge K$ with $\sigma^{(i)}_{j_1} = 1 - c$ and $\sigma^{(i)}_{j_2} = c$. For any $j \ge K$, the integer $n_j = m + (1 - 2c) 2^j$ agrees with $m$ modulo $2^j$ (so $b_\ell(n_j) = b_\ell(m)$ for $\ell < j$) and satisfies $b_j(n_j) = 1 - c \neq c = b_j(m)$ (since $m + (1-2c)2^j \equiv m + 2^j \pmod{2^{j+1}}$). Therefore $n_{j_1} \lhd_i m$ (as $b_{j_1}(n_{j_1}) = 1 - c = \sigma^{(i)}_{j_1}$) and $m \lhd_i n_{j_2}$ (as $b_{j_2}(m) = c = \sigma^{(i)}_{j_2}$). Thus $m$ is neither a minimum nor a maximum of $\lhd_i$. (In $\mathbb{Z}_2$, the unique elements matching $\sigma^{(0)}$ and $\sigma^{(1)}$ at all coordinates are $\sum_{t=0}^\infty 2^{2t} = (1 - 4)^{-1} = -1/3$ and $\sum_{t=0}^\infty 2^{2t+1} = -2/3$, respectively.) $\square$

*(Remark: Item 5 extends to any non-eventually-constant sequence $\sigma \in \{0, 1\}^{\mathbb{N}_0}$, i.e., whenever $\alpha_\sigma = \sum_{k=0}^\infty \sigma_k 2^k \in \mathbb{Z}_2 \setminus \mathbb{Z}$, since then its complement $\sum_{k=0}^\infty (1 - \sigma_k) 2^k = -1 - \alpha_\sigma$ also lies in $\mathbb{Z}_2 \setminus \mathbb{Z}$. For item 3, a general $\sigma$ satisfies $2x+r \lhd_\sigma 2y+r \iff x \lhd_{S\sigma} y$, where $(S\sigma)_k = \sigma_{k+1}$.)*

---

### Theorem 3 (Parity-Block Reflection Obstruction for Ho-Style $Q = P\,O\,E$ on $\mathbb{Z}$)

Let $\prec$ be **any** 3-AP-free strict linear order on $\mathbb{Z}$ in which every odd integer precedes every even integer (in particular, $\lhd_2$, $\lhd_0$, and every $\lhd_\sigma$ with $\sigma_0 = 1$). Let $P$ be any finite $\prec$-safe word containing at least one odd integer, and set $L = \min P$ and $U = \max P$.

Suppose $Q = P\,O\,E$ is a finite $\prec$-safe extension of $P$ in which:
- $O \subset \mathbb{Z} \setminus P$ is a finite word consisting exclusively of odd integers, and
- $E \subset \mathbb{Z} \setminus P$ is a finite word consisting exclusively of even integers, with $|E| \ge 2$.

Let $e_1 = \min E < e_2 = \max E$, and define
$$B_1 = \max(e_1,\; 2e_1 - L), \qquad B_2 = \min(e_2,\; 2e_2 - U).$$
Then:
- **(a)** If $B_1 < B_2$, then $O = \emptyset$.
- **(b)** Consequently, if $B_1 < B_2$, then **no such $\prec$-safe extension $Q = P\,O\,E$ exists**.

*(Dual statement: If every even integer precedes every odd integer—as in $\rhd_2$ or $\lhd_1$—the identical theorem holds for $Q = P\,E\,O$ with parity roles reversed and $P$ containing at least one even integer.)*

*Proof.* First observe that for every $x \in O$ and every $e \in E$, we have
$$(2e - x \in P \cup O) \;\lor\; (3e - 2x \in P \cup E). \tag{$\star$}$$
Indeed, $x$ is odd and $e$ is even, so $r = e - x \neq 0$ is odd, and $x$ precedes $e$ in $Q = P\,O\,E$. Put $c = e + r = 2e - x$ (odd) and $d = e + 2r = 3e - 2x$ (even). If $c \notin P \cup O$ and $d \notin P \cup E$, then because $E$ contains only evens and $O$ contains only odds, we have $c, d \notin Q$. Since $c$ is odd and $d$ is even, $c \prec d$ by hypothesis. By Lemma 0 (2-in-$P$), $(x, e, c, d)$ is a 4-AP in $\mathcal{C}_\prec(Q)$, contradicting that $Q$ is $\prec$-safe. This proves $(\star)$.

*(a)* Assume $B_1 < B_2$ and suppose for contradiction that $O \neq \emptyset$. Set $x_{\min} = \min O$ and $x_{\max} = \max O$, so $x_{\min} \le x_{\max}$. Notice that since $(3e_1 - L)/2$ is the average of $e_1$ and $2e_1 - L$, we have $B_1 \ge (3e_1 - L)/2$; similarly $B_2 \le (3e_2 - U)/2$.

We first establish two implications:
1. **If $x_{\max} > B_1$, then $x_{\max} + x_{\min} \le 2e_1$.**  
   Since $x_{\max} > B_1 \ge 2e_1 - L$, we have $2e_1 - x_{\max} < L = \min P$, so $2e_1 - x_{\max} \notin P$. Since $x_{\max} > B_1 \ge (3e_1 - L)/2$, we have $3e_1 - 2x_{\max} < L = \min P$, so $3e_1 - 2x_{\max} \notin P$. Since $x_{\max} > B_1 \ge e_1$, we have $3e_1 - 2x_{\max} = e_1 - 2(x_{\max} - e_1) < e_1 = \min E$, so $3e_1 - 2x_{\max} \notin E$. Thus $3e_1 - 2x_{\max} \notin P \cup E$ and $2e_1 - x_{\max} \notin P$. Applying $(\star)$ with $x = x_{\max}$ and $e = e_1$ forces $2e_1 - x_{\max} \in O$, whence $x_{\min} \le 2e_1 - x_{\max}$, i.e., $x_{\max} + x_{\min} \le 2e_1$.

2. **If $x_{\min} < B_2$, then $x_{\max} + x_{\min} \ge 2e_2$.**  
   Since $x_{\min} < B_2 \le 2e_2 - U$, we have $2e_2 - x_{\min} > U = \max P$, so $2e_2 - x_{\min} \notin P$. Since $x_{\min} < B_2 \le (3e_2 - U)/2$, we have $3e_2 - 2x_{\min} > U = \max P$, so $3e_2 - 2x_{\min} \notin P$. Since $x_{\min} < B_2 \le e_2$, we have $3e_2 - 2x_{\min} = e_2 + 2(e_2 - x_{\min}) > e_2 = \max E$, so $3e_2 - 2x_{\min} \notin E$. Applying $(\star)$ with $x = x_{\min}$ and $e = e_2$ forces $2e_2 - x_{\min} \in O$, whence $x_{\max} \ge 2e_2 - x_{\min}$, i.e., $x_{\max} + x_{\min} \ge 2e_2$.

Now note that $e_1 \le B_1 < B_2 \le e_2$, and consider three exhaustive cases:
- If $x_{\max} > B_1$ and $x_{\min} < B_2$, then $2e_2 \le x_{\max} + x_{\min} \le 2e_1$, contradicting $e_1 < e_2$.
- If $x_{\max} \le B_1$, then $x_{\min} \le x_{\max} \le B_1 < B_2$, so implication (2) applies and yields $2e_2 \le x_{\max} + x_{\min} \le 2B_1$, i.e., $e_2 \le B_1$, contradicting $B_1 < B_2 \le e_2$.
- If $x_{\min} \ge B_2$, then $x_{\max} \ge x_{\min} \ge B_2 > B_1$, so implication (1) applies and yields $2B_2 \le x_{\max} + x_{\min} \le 2e_1$, i.e., $B_2 \le e_1$, contradicting $e_1 \le B_1 < B_2$.

In every case we reach a contradiction, so $O = \emptyset$.

*(b)* By (a), $O = \emptyset$, so $Q = P\,E$. Choose any odd integer $b \in P$; then $L \le b \le U$, and $b$ precedes every element of $E$ in $Q$.
- **If $b > B_1$:** Then $b > 2e_1 - L$, $b > (3e_1 - L)/2$, and $b > e_1$. Setting $c = 2e_1 - b$ (odd) and $d = 3e_1 - 2b$ (even), we have $c < L = \min P$ (so $c \notin P$, and $c \notin E$ since $c$ is odd) and $d < \min(L, e_1) = \min(P \cup E)$ (so $d \notin P \cup E$). Hence $c, d \notin Q$ and $c \prec d$ (odd precedes even), contradicting Lemma 0 (2-in-$P$) on $(b, e_1, c, d)$.
- **If $b \le B_1$:** Then $b < B_2$ (since $B_1 < B_2$), so $b < 2e_2 - U$, $b < (3e_2 - U)/2$, and $b < e_2$. Setting $c = 2e_2 - b$ (odd) and $d = 3e_2 - 2b$ (even), we have $c > U = \max P$ (so $c \notin Q$) and $d > \max(U, e_2) = \max(P \cup E)$ (so $d \notin Q$). Again $c \prec d$, contradicting Lemma 0 (2-in-$P$) on $(b, e_2, c, d)$. $\square$

#### Corollary 3a (Immediate Unextendable Target Configurations)

Under the hypotheses of Theorem 3 on $(\prec, P, L, U)$ (with $|E| \ge 2$):
1. No $\prec$-safe parity-block extension $Q = P\,O\,E$ can simultaneously include even elements $t^- \in E$ with $t^- < L$ and $t^+ \in E$ with $t^+ > U$ (since $e_1 \le t^- < L$ implies $B_1 = e_1 < L$, while $e_2 \ge t^+ > U$ implies $B_2 = e_2 > U$, giving $B_1 < L \le U < B_2$).
2. No $\prec$-safe parity-block extension $Q = P\,O\,E$ can have $e_2 > \max(U, 2e_1 - L)$ (note this automatically forces $e_1 < e_2$ if $e_1 \le L$ since $e_1 \le L \le U < e_2$, and also if $e_1 > L$ since $e_1 < 2e_1 - L < e_2$; moreover $B_2 = e_2$ and $B_1 = \max(e_1, 2e_1 - L) < e_2 = B_2$).
3. Symmetrically, no $\prec$-safe parity-block extension $Q = P\,O\,E$ can have $e_1 < \min(L, 2e_2 - U)$.

*(Sharpness: When $|E| = 1$, $e_1 = e_2$ so the hypothesis $|E| \ge 2$ fails and Theorem 3 does not forbid $Q = P\,O\,(e)$; indeed, $(\star)$ reduces to $(2e - x \in P \cup O) \lor (3e - 2x \in P)$, and for example under $\lhd_2$, $P = (0, 1)$, $O = (3)$, $E = (2)$ yields the $\lhd_2$-safe extension $Q = (0, 1, 3, 2)$.)*

---

## 4. Computational Verification and Relation to Recent Work

All checks below are independently reproduced by [`scripts/verify_195.py`](scripts/verify_195.py) (exit code `0`):

1. **Ho's `Extend(P, T)` on $\mathbb{N}_0$ (`arXiv:2609.12780`):** Our implementation matches all 15 quoted initial terms `[0, 1, 3, 2, 11, 7, 15, 9, 5, 6, 4, 2063, 1039, 527, 2575]` of Ho's permutation on $\mathbb{N}_0$, remains $\mathbb{N}_0$-safe through stage $n = 8$ (length $354$, max $2623$), and ceases to be $\lhd_2$-safe on $\mathbb{Z}$ at stage $n = 4$ (length $11$, max $15$) because of the 2-in-$P$ violation $(11, 5 \mid -1, -7)$ (as $11 \lhd_2 5$).
2. **Theorem 1 & Corollary 1a (Z3 SMT):** Z3 confirms `UNSAT` for any proper $\lhd_2$-safe extension of $(0, -1)$ inside $[-12, 12]$ (and of $(-1, 0)$ under $\rhd_2$ inside $[-12, 12]$), and confirms no safe extension exits $[M^-, M^+]$ inside $[-10, 10]$ for $5$ random $\lhd_2$-safe prefixes containing $-1$ (bounded window checks corroborating the unconditional proof). A sharpness control confirms $(0)$ (not containing $-1$) extends to $(0, 4, 1, 3, 2, -1)$ under $\lhd_2$.
3. **Theorem 2 (Finite verification):** Verifies $b_k(m) = \lfloor m / 2^k \rfloor \bmod 2$ matches `(m >> k) & 1` on $[-100, 100]$ ($0 \le k < 10$), the 2-adic partial-sum congruences for $-1/3$ and $-2/3$ ($1 \le K < 20$), irreflexivity/asymmetry/parity-rule and duality on $[-30, 30]$, transitivity on $[-12, 12]$, 3-AP-freeness and $(1)$ for $a \in [-30, 30]$ and $r \in [-20, 20] \setminus \{0\}$, parity anti-self-similarity on $[-20, 20]^2$, Lemma 1 on $100$ random subsets of $[-40, 40]$, and the explicit non-extremum witnesses $n_{j_1} \lhd_i m \lhd_i n_{j_2}$ on $[-30, 30]$.
4. **Theorem 3 & Corollary 3a (Z3 SMT + sharpness controls):**
   - For condition $(\star)$ alone, Z3 confirms `UNSAT` for any nonempty odd $O \subseteq [-120, 120] \setminus P$ on $6$ configurations $(P, E)$ covering Corollary 3a(1)–(3): $P = [-5, 5]$ with $E = \{-10, 20\}, \{-6, 6\}, \{6, 20\}, \{6, 100\}, \{-20, -6\}$, and $P = [-3, 3]$ with $E = \{-4, 4, 8\}$ (and confirms $O = \emptyset$ fails (2-in-$P$) in every case).
   - For full $\lhd_0$-safety of $Q = P\,O\,E$, Z3 confirms `UNSAT` on the instance $P = \operatorname{rev}_{\lhd_0}(\{-1, 0, 1\}) = (0, -1, 1)$ with $\{-2, 2\} \subseteq E$ inside $[-12, 12]$.
   - Sharpness controls confirm $(\star)$ is `SAT` when $|E| = 1$ ($P = \{-1, 0, 1\}, E = \{2\}$, yielding $O = \{-5, 9\}$; any pair $\{x, 4 - x\}$ disjoint from $P$ works) and when $|E| = 2$ with $B_1 \ge B_2$ ($P = \{-5, -3, -1, 1, 5, 7, 9\}, E = \{0, 2\}$, where $B_1 = 5 > -5 = B_2$, yielding $O = \{3\}$).
   - Additionally, under $\lhd_2$, the explicit word $Q = (0, 1, 3, 2)$ is verified $\lhd_2$-safe for $P = (0, 1), O = (3), E = (2)$, witnessing Corollary 3a sharpness when $|E| = 1$ and $t^- = L = 0 \in P$.
5. **Exploratory search under $\lhd_0$ (not a proof of impossibility):** Under the trap-free alternating order $\lhd_0$, Z3 found no finite $\lhd_0$-safe extension of $(0, -1)$ containing $2$ inside $[-14, 14]$ with at most $8$ added elements, and none of $(0, -1, 1)$ of the form $P\,O\,(2)$ inside $[-12, 12]$. Verified positive $\lhd_0$-safe words include $(0, 4, 2, 1)$, $(0, -1, 1)$, and $(0, -1, 7, 3, -3, 5, 1)$. These bounded checks do **not** rule out larger extensions or non-block interleavings.

### Why Erdős #195 Remains Open (Exact Blocker)

Comparing with the recent 2026 landscape:
- **Erdős #196 ($\mathbb{N}$, shifted to $\mathbb{N}_0$):** The parity classes $2\mathbb{N}_0$ and $2\mathbb{N}_0 + 1$ are closed under APs that stay within $\mathbb{N}_0$, and mixed-parity reflections $x \mapsto 2e - x$ terminate below $0$. Thus Ho's $Q = P\,O\,E$ terminates cleanly by setting $h = \max E$ and adding all integers $< h$ to the rescaled odd target set $T_1$.
- **Erdős #195 ($\mathbb{Z}$):** Natural adaptations hit sharp barriers:
  1. *Parity split ($2\mathbb{Z}$ vs $2\mathbb{Z}+1$)*: Theorem 1 eliminates Ho's $\lhd_2$ completion order (and $\rhd_2$); Theorem 3 eliminates Ho-style parity-block extensions $Q = P\,O\,E$ whenever $|E| \ge 2$ and $B_1 < B_2$ (including Corollary 3a(1)–(3)), even for trap-free orders like $\lhd_0$. Options not ruled out by Theorem 3 include clustered blocks with $B_1 \ge B_2$, interleaved extensions $Q = P\,O_1\,E_1\,O_2\,E_2\cdots$, single-even steps $|E| = 1$ (where $(\star)$ requires $(2e - x \in P \cup O) \lor (3e - 2x \in P)$ for $x \in O$, plus handling odd $b \in P$ and same-parity / 3-in-$P$ / 4-in-$P$ constraints), or abandoning $\prec$-safe tail completions altogether.
  2. *Sign split ($\mathbb{N}_0$ vs $-\mathbb{N}_+$)* (cf. Abraham Ledesma Márquez's `three_iff_no_cross`, Dec 2026): unlike parity cosets, $\mathbb{N}_0$ and $-\mathbb{N}_+$ are half-lines, so $2a_2 - a_1$ spills from $\mathbb{N}_0$ into $-\mathbb{N}_+$ and vice versa, creating a two-way coupling.
  3. *Powers-of-$8$ annulus alternation* (Adenwalla `arXiv:2211.04451`, Sec. 2): Adenwalla's 5-AP-free permutation $0, X_1, -1, X_2, X_3, \dots$ partitions $\mathbb{Z} \setminus \{0, -1\}$ into annuli $X_i$ of $[-8^i, -8^{i-1}-1] \cup [8^{i-1}, 8^i-1]$, alternating the residue-class order mod $8$ between $0, 4, 2, 6, 1, 5, 3, 7$ and $7, 3, 5, 1, 6, 2, 4, 0$ (with negative before positive inside each residue class of $X_1$, rather than pure $\lhd_2/\rhd_2$). This eliminates 5-APs and consecutive-block 4-APs, leaving 4-APs with $a_1 \in X_{<i}$, $a_2 \in X_i$, $a_3, a_4 \in X_{i+1}$. Enforcing *full $\prec$-safe tail completion* on $X_{\le i}$ would encounter Theorems 1 and 3 (though merely avoiding 4-APs locally inside $X_{\le i} \cup X_{i+1}$ allows reflections to escape into $X_{i+2}$ and is not covered by Theorem 3).
  4. Meanwhile, Nicolas Fernando Martini's Dec 2026 lower bound (`mzs8b5`) proves that for any hypothetical 4-AP-free bijection $f : \mathbb{N} \to \mathbb{Z}$, the rank-growth function $T(r) = \max\{f^{-1}(x) : |x| \le r\}$ satisfies $\limsup_{r \to \infty} T(r)/r \ge 3.6563$ (Lean; $3.7386$ on paper), which leaves doubly-exponential Ho-type constructions untouched.

Thus settling whether $k = 3$ or $k = 4$ remains completely open.

---

## References

- S. Adenwalla (2024), *Avoiding monotone arithmetic progressions in permutations of integers*, Discrete Mathematics 347, 114183. `arXiv:2211.04451`.
- J. A. Davis, R. C. Entringer, R. L. Graham, and G. J. Simmons (1977), *On permutations containing no long arithmetic progressions*, Acta Arithmetica 34(1), 81–90.
- B. S. Ho (2026), *A 4AP-free permutation of the positive integers*, `arXiv:2609.12780` (Lean 4: `github.com/boonsuan/4ap`).
- A. Ledesma Márquez (2026), *Erdős Problem #195 Lean 4 reformulation (`three_iff_no_cross`)*, `erdosproblemaday.com/submission/vgyc36`.
- N. F. Martini (2026), *Rank growth lower bound for 4-AP-free permutations of $\mathbb{Z}$*, `erdosproblemaday.com/submission/mzs8b5`.
