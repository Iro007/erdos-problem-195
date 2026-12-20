"""Deep experiments for Erdős Problem #195:
  1. Check trap theorem for (Z, lhd_2) and test single-element prefixes.
  2. Check 3-adic order lhd_3 with digit order 0 < 2 < 1 (where max = -1/2 is NOT in Z!)
     and 0 < 1 < 2, and 4-adic / 5-adic orders!
  3. Check Ho's permutation on N_0 lifted to Z by interleaving q and -1-q (and variations).
  4. Check crossing 4-APs and minimum window T(r)/r for small R using Z3!
"""

from __future__ import annotations
from functools import cmp_to_key
import random
from typing import Callable, Iterable, List, Optional, Sequence, Set, Tuple
import z3


# ---------------------------------------------------------------------------
# General p-adic order with arbitrary digit permutation
# ---------------------------------------------------------------------------
def make_padic_order(p: int, digit_order: Sequence[int]) -> Callable[[int, int], bool]:
    """Return strict order lhd(m, n) on Z using base-p expansion (p-adic digits).

    For m in Z, the k-th p-adic digit is ((m // p**k) % p), using Python floor div!
    Verify: m = sum_{k>=0} d_k p^k in Z_p. For m = -1, (-1 // p**k) = -1, (-1) % p = p-1.
    """
    rank = {d: i for i, d in enumerate(digit_order)}
    assert len(rank) == p

    def lhd(m: int, n: int) -> bool:
        if m == n:
            return False
        while True:
            dm = m % p
            dn = n % p
            if dm != dn:
                return rank[dm] < rank[dn]
            m //= p
            n //= p

    return lhd


def sort_by(items: Iterable[int], lt: Callable[[int, int], bool], reverse: bool = False) -> List[int]:
    def cmp(a: int, b: int) -> int:
        if a == b:
            return 0
        if lt(a, b):
            return 1 if reverse else -1
        return -1 if reverse else 1
    return sorted(items, key=cmp_to_key(cmp))


def check_4ap_free(word: Sequence[int]) -> Tuple[bool, Optional[Tuple[int, int, int, int]]]:
    pos = {x: i for i, x in enumerate(word)}
    n = len(word)
    for i in range(n):
        a = word[i]
        for j in range(i + 1, n):
            b = word[j]
            r = b - a
            if r == 0:
                continue
            c = b + r
            pc = pos.get(c)
            if pc is not None and pc > j:
                d = c + r
                pd = pos.get(d)
                if pd is not None and pd > pc:
                    return False, (a, b, c, d)
    return True, None


def check_3ap_free(word: Sequence[int]) -> Tuple[bool, Optional[Tuple[int, int, int]]]:
    pos = {x: i for i, x in enumerate(word)}
    n = len(word)
    for i in range(n):
        a = word[i]
        for j in range(i + 1, n):
            c = 2 * word[j] - a
            pc = pos.get(c)
            if pc is not None and pc > j:
                return False, (a, word[j], c)
    return True, None


def check_safe_general(word: Sequence[int], lt: Callable[[int, int], bool], tail_is_3ap_free: bool = True) -> Tuple[bool, Optional[str]]:
    """Exact safety check for C_lt(P) = P · (Z \\ P, lt) when lt is 3-AP-free.
    If tail_is_3ap_free is False (e.g. p=3), only checks 2/3/4-in-P (must separately verify tail is 4-AP-free!).
    """
    if len(set(word)) != len(word):
        return False, "duplicates"
    pos = {x: i for i, x in enumerate(word)}
    n = len(word)
    for i in range(n):
        a = word[i]
        for j in range(i + 1, n):
            b = word[j]
            r = b - a
            c, d = b + r, b + 2 * r
            pc, pd = pos.get(c), pos.get(d)
            if pc is None and pd is None:
                if lt(c, d):
                    return False, f"2-in-P ({a},{b}|{c},{d})"
            elif pc is not None and pc > j:
                if pd is None:
                    return False, f"3-in-P ({a},{b},{c}|{d})"
                elif pd > pc:
                    return False, f"4-in-P ({a},{b},{c},{d})"
    return True, None


# ---------------------------------------------------------------------------
# 1. Test 3-adic and 5-adic orders!
# ---------------------------------------------------------------------------
def test_padic_orders() -> None:
    print("=== 1. Testing p-adic orders on Z ([-30..30]) ===")
    sample = list(range(-30, 31))
    for name, p, dord in [
        ("lhd_2 (1<0)", 2, (1, 0)),
        ("lhd_3 (0<1<2)", 3, (0, 1, 2)),
        ("lhd_3 (0<2<1)", 3, (0, 2, 1)),
        ("lhd_3 (1<0<2)", 3, (1, 0, 2)),
        ("lhd_4 (0<1<2<3)", 4, (0, 1, 2, 3)),
        ("lhd_4 (0<2<1<3)", 4, (0, 2, 1, 3)),
        ("lhd_4 (1<3<0<2)", 4, (1, 3, 0, 2)),
        ("lhd_5 (0<2<4<1<3)", 5, (0, 2, 4, 1, 3)),
        ("lhd_5 (0<3<1<4<2)", 5, (0, 3, 1, 4, 2)),
    ]:
        lt = make_padic_order(p, dord)
        w = sort_by(sample, lt)
        ok3, b3 = check_3ap_free(w)
        ok4, b4 = check_4ap_free(w)
        # Check if rev(w) is safe!
        rw = list(reversed(w))
        oks, bs = check_safe_general(rw, lt)
        # Check if ANY pair (x, y) exists in Z where x is trapped (lt(2y-x, 3y-2x) for all huge |y|?)
        # Test small pairs on [-30, 30]
        print(f"  {name:18s}: 3AP-free={str(ok3):5s}, 4AP-free={str(ok4):5s}, rev-safe={str(oks):5s}" + (f" ({bs})" if not oks else ""))

    # WAIT: Check if a 3-AP-free p-adic order (or 4-AP-free) exists where
    # NO element of Z is the minimum (and preferably no element is the max either)!
    print("\n  Checking if ANY digit order for p=3 gives safe rev(S) or good properties:")
    # For p=3, (0<2<1) has max = -1/2 not in Z, min = 0 in Z.
    # For p=3, (1<0<2) has min = -1/2 not in Z, max = -1 in Z.
    # WAIT: What about checking 3-AP-free for p=3? (Impossible: 0,1,2 is a 3-AP and hits all 3 digits.)
    # What about 4-AP-free for ANY p=3 digit order?
    # Let's check for p=3, dord=(0,2,1): if P = [0, -1], can we extend it safely in [-M, M]?
    lt3 = make_padic_order(3, (0, 2, 1))
    print("  Testing Z3 safe extension of P=[0,-1] under lhd_3 (0<2<1):")
    for M in [3, 4, 5, 6]:
        res, w = z3_safe_ext(list(range(-M, M + 1)), lt3, [0, -1], target=1)
        print(f"    M={M}: {res}" + (f" len={len(w)} w={w}" if w else ""))


def z3_safe_ext(U: List[int], lt: Callable[[int, int], bool], prefix: List[int], target: Optional[int] = None, timeout_ms: int = 8000):
    s = z3.Solver()
    s.set("timeout", timeout_ms)
    inP = {v: z3.Bool(f"in_{v}") for v in U}
    rk = {v: z3.Int(f"rk_{v}") for v in U}
    for v in U:
        s.add(z3.Implies(inP[v], z3.And(rk[v] >= 0, rk[v] < len(U))))
        s.add(z3.Implies(z3.Not(inP[v]), rk[v] == -1))
    for i in range(len(U)):
        for j in range(i + 1, len(U)):
            s.add(z3.Implies(z3.And(inP[U[i]], inP[U[j]]), rk[U[i]] != rk[U[j]]))
    for idx, pv in enumerate(prefix):
        s.add(inP[pv], rk[pv] == idx)
    if target is not None:
        s.add(inP[target])
    Uset = set(U)
    for a in U:
        for b in U:
            if a == b:
                continue
            c, d = 2 * b - a, 3 * b - 2 * a
            ab = z3.And(inP[a], inP[b], rk[a] < rk[b])
            in_c = inP[c] if c in Uset else z3.BoolVal(False)
            in_d = inP[d] if d in Uset else z3.BoolVal(False)
            if lt(c, d):
                s.add(z3.Implies(ab, z3.Or(in_c, in_d)))
            if c in Uset:
                abc = z3.And(ab, in_c, rk[b] < rk[c])
                s.add(z3.Implies(abc, in_d))
                if d in Uset:
                    s.add(z3.Not(z3.And(abc, in_d, rk[c] < rk[d])))
    r = s.check()
    if r == z3.sat:
        m = s.model()
        w = sorted([v for v in U if z3.is_true(m.eval(inP[v]))], key=lambda v: m.eval(rk[v]).as_long())
        return "SAT", w
    return str(r), None


# ---------------------------------------------------------------------------
# 2. Check lhd_3 (0<2<1) for the 1-in-P violation! (Wait: lhd_3 is NOT 3-AP-free!)
# ---------------------------------------------------------------------------
def test_lhd3_1inP() -> None:
    print("\n=== 2. Checking 1-in-P violations for lhd_3 (0<2<1) ===")
    lt3 = make_padic_order(3, (0, 2, 1))
    # For a in [-5..5], check if there exists b,c,d with b < c < d in lhd_3!
    for a in [0, 1, -1, 2, -2]:
        found = None
        for r in range(-20, 21):
            if r == 0:
                continue
            b, c, d = a + r, a + 2 * r, a + 3 * r
            if lt3(b, c) and lt3(c, d):
                found = (a, b, c, d, r)
                break
        print(f"  a={a:2d}: 1-in-P violation = {found}")


# ---------------------------------------------------------------------------
# 3. Check Ho's construction lifted via simple interleavings!
# ---------------------------------------------------------------------------
def ho_extend(P: List[int], T: Set[int]) -> List[int]:
    m = max(P) if P else 0
    if m == 0:
        lt = make_padic_order(2, (1, 0))
        return sort_by(set(P) | set(T), lt, reverse=True)
    P0 = [x // 2 for x in P if x % 2 == 0]
    P1 = [(x - 1) // 2 for x in P if x % 2 == 1]
    T0 = {t // 2 for t in T if t % 2 == 0}
    R0 = ho_extend(P0, T0)
    E = [2 * x for x in R0[len(P0):]]
    h = max(E) if E else 0
    T1 = {(t - 1) // 2 for t in T if t % 2 == 1} | set(range(h))
    R1 = ho_extend(P1, T1)
    O = [2 * x + 1 for x in R1[len(P1):]]
    return P + O + E


def test_ho_lifts() -> None:
    print("\n=== 3. Testing Ho's N_0 sequence lifted to Z ===")
    P: List[int] = []
    for n in range(9):
        P = ho_extend(P, {n})
    print(f"  Base Ho word len={len(P)}, max={max(P)}")
    # Test various interleavings of P (nonneg) and -1-P (neg)
    schemes = {
        "q, -1-q": lambda P: [y for q in P for y in (q, -1 - q)],
        "-1-q, q": lambda P: [y for q in P for y in (-1 - q, q)],
        "pos if even else neg? (skip)": lambda P: [],
        "q, -q (skip 0 dup)": lambda P: [y for q in P for y in ((q,) if q == 0 else (q, -q))],
    }
    for name, fn in schemes.items():
        w = fn(P)
        if not w:
            continue
        ok, bad = check_4ap_free(w)
        print(f"  {name:28s}: 4AP-free={ok}, bad={bad}")

    # Test sparse interleaving: insert -1-q only at positions i^2? No, check first violation!
    # Also check: can a BIJECTION N -> Z use 2x (for x in Ho) and -2x-1 (for x in Ho)? Wait: missing odd pos and even neg!
    # What about: all EVEN integers in some order, and all ODD integers in some order?
    # Note: for a crossing 4-AP (a,b,c,d) where (a,b) even and (c,d) odd: IMPOSSIBLE (r would be even, so c,d even)!
    # So the ONLY crossing 4-APs between E and O have alternating parities:
    # (e, o, e, o) or (o, e, o, e)!
    # What if we interleave 2*P_0 (where P_0 is 4-AP-free on Z!) and 2*P_1 + 1 (where P_1 is 4-AP-free on Z!)?
    # That's Ho's idea! Wait: Ho's idea puts O BEFORE E, forcing every odd y <= 2x (for x in E) to precede x!
    # Why did that fail on Z? Because y = 2x - b can be arbitrarily LARGE POSITIVE when b < 0, AND arbitrarily LARGE NEGATIVE when b > 0!
    # Wait: what about putting a FINITE word P of ALL elements in [-R, R] in a 4-AP-free way and measuring L(R)?


# ---------------------------------------------------------------------------
# 4. Compute exact minimum radius M for a 4-AP-free word containing [-R, R]
#    AND test greedy/SAT for "clean" rays (three_iff_no_cross) with bounded growth T(r)/r!
# ---------------------------------------------------------------------------
def test_three_iff_no_cross() -> None:
    """For a 4-AP-free bijection f: N -> Z, let T(r) = max_{|x| <= r} f^{-1}(x).
    (1-indexed position.)
    Check exact minimum T(r) for r = 1, 2, 3, 4, 5, 6 using Z3!
    Wait: if f^{-1}(x) <= T for all |x| <= r, then the prefix of length T contains [-r, r]
    and is a 4-AP-free word of length T over Z.
    Actually, any 4-AP-free word of length T containing [-r, r] can be restricted to [-M, M],
    Wait: extra elements outside [-r, r] DO NOT HELP avoid 4-APs inside [-r, r]!
    Because deleting elements from a 4-AP-free word keeps it 4-AP-free!!
    Wait — right! Deleting helps! So minimum T(r) over Z is just 2r+1 (as we saw, [-6,6] has a 4-AP-free perm!).
    The constraint T(r) > 3.7386 r comes from the **GLOBAL** condition that ALL of Z appears (so you can't just put [-r,r] in front and ignore r+1, ... — actually the global condition restricts the prefix!).
    Wait: test up to what R does [-R, R] have a 4-AP-free permutation? (Remember: a finite 4-AP-free perm of [1, N] exists for ALL N, e.g. Ho's order / rev-lhd! Since lhd is 3-AP-free on ALL of Z, EVERY subset [-R, R] has a 4-AP-free (even 3-AP-free!) permutation!)
    """
    print("\n=== 4. Sanity check: lhd on [-R, R] is even 3-AP-free! ===")
    lt2 = make_padic_order(2, (1, 0))
    for R in [10, 50]:
        w = sort_by(range(-R, R + 1), lt2)
        ok3, _ = check_3ap_free(w)
        print(f"  [-{R}, {R}] sorted by lhd_2: 3-AP-free={ok3}")


# ---------------------------------------------------------------------------
# 5. WAIT A SECOND!! Check the Martini lower bound T(r)/r >= 3.7386!
#    How does a lower bound on T(r)/r work for a 4-AP-free bijection f: N -> Z?
#    Take the prefix P_r of length T(r) containing [-r, r].
#    For ANY 3-AP (a, b, c) in P_r (in order) with d = 2c - b not in P_r:
#      d MUST appear in Z \ P_r (which is after P_r!), completing a 4-AP!!
#    SO: **EVERY** monotone 3-AP (a, b, c) inside P_r MUST have d = 2c - b ALSO inside P_r (and before c)!!
#    WAIT: if |d| > r, then d is in P_r \ [-r, r], contributing +1 to |P_r| - (2r+1)!!
#    HOLD EVERYTHING!!
#    Check the minimum size of a finite word P in Z that:
#      (i) contains [-r, r],
#      (ii) is 4-AP-free, AND
#      (iii) for EVERY monotone 3-AP (a, b, c) in P, d = 2c - b is in P (and before c)!
#            (We call such a P "3-AP-closed" or "extendable"!)
#    OH!! WAIT A SECOND!!
#    Every prefix P_r = {f(1), ..., f(T(r))} of ANY 4-AP-free bijection f: N -> Z MUST satisfy (i), (ii), (iii)!!
#    Let's check the EXACT minimum |P| satisfying (i), (ii), (iii) for r = 1, 2, 3, 4, 5, 6 using Z3!!
# ---------------------------------------------------------------------------
def min_3ap_closed_word(r: int, extra_cap: int) -> Tuple[Optional[int], Optional[List[int]]]:
    """Wait: if we fix a bounding interval [-M, M], is a 3-AP-closed word containing [-r, r] easy to find?
    Note: ANY finite subset [-R, R] sorted by 3-AP-free lhd_2 has NO monotone 3-APs at all, so (iii) holds vacuously!
    Wait — NO! If P = [-r, r] sorted by lhd_2, then P has NO 3-APs, so (iii) holds vacuously!
    What breaks P = [-r, r] sorted by lhd_2 is the **2-AP rule**: if (a, b) in P and (c, d) = (2b-a, 3b-2a) are BOTH outside P,
    then in the rest of f, c must NOT precede d! (i.e., f^{-1}(d) < f^{-1}(c)!)
    And by parity/rearrangement, Martini uses the **2-AP constraints + 3-AP constraints** over the finite union of prefixes,
    Wait: for a prefix P = [f(1), ..., f(n)] containing [-r, r], if a < b in P_pos and c, d not in P, we get the
    DIRECTED CONSTRAINT d -> c (d must come before c in the future)!
    If the directed graph of forced orderings on Z \ P has a CYCLE (or a 3-AP in forced order!), IMPOSSIBLE!!
    OMG!!
    """
    pass


def check_directed_obstructions_for_word(w: Sequence[int]) -> Tuple[int, int, Optional[str]]:
    """Given a finite word w, build the forced ordering graph on Z \\ w:
    For every (a, b) in w (a before b) with c = 2b-a not in w and d = 3b-2a not in w:
      we MUST have pos(d) < pos(c)! Add directed edge d -> c.
    Check for:
      - 2-cycles (d -> c AND c -> d)!
      - 3-cycles!
      - Any monotone 3-AP in the forced edges (x -> y -> z with y-x = z-y)!
      - Any 3-AP (x, y, z) where x -> y -> z via reachability!
    """
    S = set(w)
    edges: Set[Tuple[int, int]] = set()
    n = len(w)
    # 3-in-P check first
    pos = {x: i for i, x in enumerate(w)}
    for i in range(n):
        a = w[i]
        for j in range(i + 1, n):
            b = w[j]
            r = b - a
            c, d = b + r, b + 2 * r
            pc = pos.get(c)
            if pc is None:
                if d not in S:
                    edges.add((d, c))
            elif pc > j:
                if d not in S:
                    return -1, 0, f"3-in-P ({a},{b},{c}|{d})"
                elif pos[d] > pc:
                    return -1, 0, f"4-in-P ({a},{b},{c},{d})"
    # Check 2-cycles
    for u, v in edges:
        if (v, u) in edges:
            return len(edges), 1, f"2-cycle: {u} <-> {v}"
    # Build adjacency list and check 3-cycles / cycles via Kahn's algorithm
    from collections import defaultdict, deque
    adj = defaultdict(list)
    indeg = defaultdict(int)
    nodes = set()
    for u, v in edges:
        adj[u].append(v)
        indeg[v] += 1
        nodes.add(u)
        nodes.add(v)
    q = deque([x for x in nodes if indeg[x] == 0])
    seen = 0
    while q:
        u = q.popleft()
        seen += 1
        for v in adj[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    if seen < len(nodes):
        return len(edges), 2, f"directed cycle! ({len(nodes)-seen} nodes in/after cycles)"
    return len(edges), 0, "DAG (no cycles)"


def test_forced_graph() -> None:
    print("\n=== 5. Testing forced future-order graph d -> c on [-r, r] ===")
    # A word w is "DAG-extendable" (necessary condition to be a prefix of a 4-AP-free bijection N -> Z!)
    # iff it is 3-AP-closed AND its forced graph G(w) on Z \ w is a DAG (actually, even better:
    # every element of Z\w must be placeable in a linear extension with NO 3-APs and NO 4-APs!).
    # Wait: test if [-r, r] sorted by lhd_2 is DAG-extendable!
    lt2 = make_padic_order(2, (1, 0))
    for r in [1, 2, 3, 4, 5]:
        w = sort_by(range(-r, r + 1), lt2)
        ne, code, msg = check_directed_obstructions_for_word(w)
        print(f"  [-{r},{r}] lhd_2: edges={ne}, code={code}, {msg}")
    print("  Testing reversed lhd_2:")
    for r in [1, 2, 3, 4, 5]:
        w = sort_by(range(-r, r + 1), lt2, reverse=True)
        ne, code, msg = check_directed_obstructions_for_word(w)
        print(f"  [-{r},{r}] rev-lhd_2: edges={ne}, code={code}, {msg}")
    print("  Testing [0, 1, -1, 2, -2, ...] (natural spiral):")
    for r in [1, 2, 3, 4, 5]:
        w = [0] + [x for k in range(1, r + 1) for x in (k, -k)]
        ne, code, msg = check_directed_obstructions_for_word(w)
        print(f"  [-{r},{r}] spiral: edges={ne}, code={code}, {msg}")


if __name__ == "__main__":
    test_padic_orders()
    test_lhd3_1inP()
    test_ho_lifts()
    test_three_iff_no_cross()
    test_forced_graph()
