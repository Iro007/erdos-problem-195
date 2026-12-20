"""Independent verification suite for Erdős Problem #195 partial results (PROOF.md).

Checks:
  1. Ho's Extend(P, T) on N_0 (arXiv:2609.12780): exact match to first 15 quoted
     terms, N_0-safety up to stage n=8, and Z-safety failure at stage n=4 with
     (11, 5 | -1, -7).
  2. Theorem 1 & Corollary 1a: Z3 UNSAT verification that (0, -1) has no proper
     lhd_2-safe extension in [-12, 12], that (-1, 0) has no proper rhd_2-safe
     extension in [-12, 12], and that random lhd_2-safe prefixes containing -1
     admit no safe extension exiting [M^-, M^+] in bounded windows; plus a SAT
     control for a prefix NOT containing -1 (confirming -1 is essential).
  3. Theorem 2: bit-expansion identity, strict linear order axioms, 3-AP-freeness,
     4-AP comparison identity, parity anti-self-similarity (lhd_0 <-> lhd_1),
     Lemma 1 on 100 random subsets of [-40, 40], and explicit non-extremum
     witnesses n_{j1} <_i m <_i n_{j2} for all m in [-30, 30] and 2-adic check
     of -1/3 and -2/3.
  4. Theorem 3 & Corollary 3a: Z3 UNSAT verification of reflection closure (*)
     with nonempty O for multiple (P, E) configurations covering Corollary 3a(1)-(3),
     full lhd_0-safety UNSAT check for Q = P O E inside [-12, 12], and
     sharpness SAT controls (when |E| = 1 or when B_1 >= B_2).
  5. Exploratory lhd_0 bounded search checks reported in Section 4(5).

Exits with code 0 iff every check passes.
"""

from __future__ import annotations

from functools import cmp_to_key
import random
import sys
from typing import Callable, Iterable, List, Optional, Sequence, Set, Tuple
import z3


# ---------------------------------------------------------------------------
# Basic 2-adic bit helper and orders
# ---------------------------------------------------------------------------
def bit(m: int, k: int) -> int:
    """Two's-complement bit k >= 0 of m in Z: floor(m / 2^k) mod 2."""
    return (m >> k) & 1


def lhd2(m: int, n: int) -> bool:
    """Ho's order extended to Z: at least differing bit k, m_k > n_k."""
    if m == n:
        return False
    diff = m ^ n
    lsb = diff & -diff
    return (m & lsb) != 0


def rhd2(m: int, n: int) -> bool:
    """Dual of lhd2: at least differing bit k, m_k < n_k."""
    return lhd2(n, m)


def make_sigma_order(first_bit: int) -> Callable[[int, int], bool]:
    """Alternating 2-adic order:
      first_bit = 0 -> lhd_0: sigma = (1,0,1,0,...), odd precedes even.
      first_bit = 1 -> lhd_1: sigma = (0,1,0,1,...), even precedes odd.
    """
    def lt(m: int, n: int) -> bool:
        if m == n:
            return False
        diff = m ^ n
        lsb = diff & -diff
        k = lsb.bit_length() - 1
        sigma_k = 1 - ((k + first_bit) % 2)
        return ((m >> k) & 1) == sigma_k
    return lt


lhd0 = make_sigma_order(0)
lhd1 = make_sigma_order(1)


def sort_by(items: Iterable[int], lt: Callable[[int, int], bool], reverse: bool = False) -> List[int]:
    def cmp(a: int, b: int) -> int:
        if a == b:
            return 0
        if lt(a, b):
            return 1 if reverse else -1
        return -1 if reverse else 1
    return sorted(items, key=cmp_to_key(cmp))


def check_safe_exact(
    word: Sequence[int],
    lt: Callable[[int, int], bool],
    domain_filter: Optional[Callable[[int], bool]] = None,
) -> Tuple[bool, Optional[str]]:
    """Exact Lemma 0 check for a 3-AP-free order lt (on Z, or N_0 via domain_filter)."""
    if len(set(word)) != len(word):
        return False, "duplicate entry"
    if domain_filter is not None and not all(domain_filter(x) for x in word):
        return False, "entry outside domain_filter"
    pos = {x: i for i, x in enumerate(word)}
    n = len(word)
    for i in range(n):
        a = word[i]
        for j in range(i + 1, n):
            b = word[j]
            r = b - a
            c = b + r
            d = c + r
            if domain_filter is not None and not (domain_filter(c) and domain_filter(d)):
                continue
            pc = pos.get(c)
            pd = pos.get(d)
            if pc is None and pd is None:
                if lt(c, d):
                    return False, f"2-in-P ({a},{b}|{c},{d})"
            elif pc is not None and pc > j:
                if pd is None:
                    return False, f"3-in-P ({a},{b},{c}|{d})"
                if pd > pc:
                    return False, f"4-in-P ({a},{b},{c},{d})"
    return True, None


def z3_safe_extension_solver(
    U: List[int],
    lt: Callable[[int, int], bool],
    prefix: Sequence[int],
    timeout_ms: int = 15000,
) -> Tuple[z3.Solver, dict, dict]:
    """Exact Z3 encoding of Lemma 0 for finite safe words Q subset U extending prefix."""
    s = z3.Solver()
    s.set("timeout", timeout_ms)
    inP = {v: z3.Bool(f"in_{v}") for v in U}
    rk = {v: z3.Int(f"rk_{v}") for v in U}
    for v in U:
        s.add(z3.Implies(inP[v], z3.And(rk[v] >= 0, rk[v] < len(U))))
        s.add(z3.Implies(z3.Not(inP[v]), rk[v] == -1))
    for i in range(len(U)):
        vi = U[i]
        for j in range(i + 1, len(U)):
            vj = U[j]
            s.add(z3.Implies(z3.And(inP[vi], inP[vj]), rk[vi] != rk[vj]))
    for idx, pv in enumerate(prefix):
        s.add(inP[pv], rk[pv] == idx)
    Uset = set(U)
    for a in U:
        for b in U:
            if a == b:
                continue
            c = 2 * b - a
            d = 3 * b - 2 * a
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
    return s, inP, rk


def extract_model_word(m: z3.ModelRef, U: List[int], inP: dict, rk: dict) -> List[int]:
    return sorted([v for v in U if z3.is_true(m.eval(inP[v]))], key=lambda v: m.eval(rk[v]).as_long())


# ---------------------------------------------------------------------------
# Check 1: Ho's Extend(P, T) on N_0 (arXiv:2609.12780)
# ---------------------------------------------------------------------------
def ho_extend(P: List[int], T: Set[int]) -> List[int]:
    m = max(P) if P else 0
    if m == 0:
        return sort_by(set(P) | set(T), lhd2, reverse=True)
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


def verify_check_1() -> None:
    print("[1] Ho's Extend(P, T) on N_0 (arXiv:2609.12780)")
    P: List[int] = []
    first_z_fail = None
    for n in range(9):
        P = ho_extend(P, {n})
        ok_n0, msg_n0 = check_safe_exact(P, lhd2, domain_filter=lambda x: x >= 0)
        assert ok_n0, f"N_0 safety failed at stage {n}: {msg_n0}"
        ok_z, msg_z = check_safe_exact(P, lhd2)
        if not ok_z and first_z_fail is None:
            first_z_fail = (n, len(P), max(P), msg_z)
    expected = [0, 1, 3, 2, 11, 7, 15, 9, 5, 6, 4, 2063, 1039, 527, 2575]
    assert P[:15] == expected, f"Mismatch: {P[:15]} != {expected}"
    assert first_z_fail == (4, 11, 15, "2-in-P (11,5|-1,-7)"), f"Unexpected Z fail: {first_z_fail}"
    assert lhd2(11, 5)
    print(f"    PASS: matches first 15 terms; N_0-safe through stage 8 (len={len(P)}, max={max(P)})")
    print(f"    PASS: first Z-safety failure at stage {first_z_fail[0]}: {first_z_fail[3]}")


# ---------------------------------------------------------------------------
# Check 2: Theorem 1 & Corollary 1a
# ---------------------------------------------------------------------------
def verify_check_2() -> None:
    print("[2] Theorem 1 & Corollary 1a (Extremum Trap Theorem)")
    # Verify -1 is min of lhd2 and 0 is max of lhd2 on [-50, 50]
    for x in range(-50, 51):
        if x != -1:
            assert lhd2(-1, x) and not lhd2(x, -1)
        if x != 0:
            assert lhd2(x, 0) and not lhd2(0, x)
        if x != 0:
            assert rhd2(0, x) and not rhd2(x, 0)

    # Corollary 1a(2): (0, -1) has no proper lhd2-safe extension in [-12, 12]
    ok, msg = check_safe_exact([0, -1], lhd2)
    assert ok, msg
    U = list(range(-12, 13))
    s, inP, rk = z3_safe_extension_solver(U, lhd2, [0, -1])
    s.add(z3.Or(*[inP[v] for v in U if v not in (0, -1)]))
    res = s.check()
    assert res == z3.unsat, f"Expected UNSAT for (0, -1) under lhd2, got {res}"
    print("    PASS: Z3 UNSAT — (0, -1) has no proper lhd2-safe extension in [-12, 12]")

    # Corollary 1a(3): (-1, 0) has no proper rhd2-safe extension in [-12, 12]
    ok, msg = check_safe_exact([-1, 0], rhd2)
    assert ok, msg
    s2, inP2, rk2 = z3_safe_extension_solver(U, rhd2, [-1, 0])
    s2.add(z3.Or(*[inP2[v] for v in U if v not in (-1, 0)]))
    res2 = s2.check()
    assert res2 == z3.unsat, f"Expected UNSAT for (-1, 0) under rhd2, got {res2}"
    print("    PASS: Z3 UNSAT — (-1, 0) has no proper rhd2-safe extension in [-12, 12]")

    # Test 5 random lhd2-safe prefixes containing -1 (size 5): no extension exits [M^-, M^+] in [-10, 10]
    rng = random.Random(195)
    U10 = list(range(-10, 11))
    for trial in range(5):
        pool = [x for x in range(-5, 6) if x != -1]
        S = set(rng.sample(pool, 4)) | {-1}
        P = sort_by(S, lhd2, reverse=True)
        assert check_safe_exact(P, lhd2)[0]
        idx = P.index(-1)
        B = P[:idx]
        m_lo = min(B + [-1])
        m_hi = max(B + [-1])
        st, inPt, rkt = z3_safe_extension_solver(U10, lhd2, P)
        outside = [v for v in U10 if v < m_lo or v > m_hi]
        st.add(z3.Or(*[inPt[v] for v in outside]))
        rt = st.check()
        assert rt == z3.unsat, f"Trial {trial} failed: P={P}, [{m_lo}, {m_hi}], res={rt}"
    print("    PASS: Z3 UNSAT — 5 random lhd2-safe prefixes with -1 stay trapped in [M^-, M^+]")

    # Sharpness control: (0,) does NOT contain -1 and DOES admit a proper lhd2-safe extension
    sc, inPc, rkc = z3_safe_extension_solver(list(range(-5, 6)), lhd2, [0])
    sc.add(inPc[2])
    assert sc.check() == z3.sat
    wc = extract_model_word(sc.model(), list(range(-5, 6)), inPc, rkc)
    assert check_safe_exact(wc, lhd2)[0] and 2 in wc
    print(f"    PASS: sharpness control — (0,) extends to {wc} under lhd2 (no -1 present)")


# ---------------------------------------------------------------------------
# Check 3: Theorem 2 (Alternating 2-adic orders lhd0, lhd1)
# ---------------------------------------------------------------------------
def verify_check_3() -> None:
    print("[3] Theorem 2 (Alternating 2-adic orders lhd_0, lhd_1)")
    # Bit expansion matches floor(m / 2^k) % 2 on [-100, 100]
    for m in range(-100, 101):
        for k in range(10):
            assert bit(m, k) == ((m // (1 << k)) % 2)
    # 2-adic identity: 3 * sum_{t=0}^{K-1} 2^{2t} = 4^K - 1 == -1 (mod 4^K),
    # and 3 * sum_{t=0}^{K-1} 2^{2t+1} = 2*(4^K - 1) == -2 (mod 4^K).
    for K in range(1, 20):
        s0 = sum(1 << (2 * t) for t in range(K))
        s1 = sum(1 << (2 * t + 1) for t in range(K))
        assert (3 * s0 + 1) % (1 << (2 * K)) == 0
        assert (3 * s1 + 2) % (1 << (2 * K)) == 0
    print("    PASS: 2-adic bit identities and -1/3, -2/3 partial sums verified")

    # Strict linear order axioms, 3-AP-freeness, comparison identity, parity rule
    dom = list(range(-30, 31))
    for name, lt, odd_first in [("lhd_0", lhd0, True), ("lhd_1", lhd1, False)]:
        # Irreflexivity & asymmetry
        for a in dom:
            assert not lt(a, a)
            for b in dom:
                if a != b:
                    assert lt(a, b) != lt(b, a)
                    if (a % 2) != (b % 2):
                        if odd_first:
                            assert lt(a, b) == (a % 2 == 1)
                        else:
                            assert lt(a, b) == (a % 2 == 0)
        # Transitivity on [-12, 12]
        sub = list(range(-12, 13))
        for a in sub:
            for b in sub:
                if not lt(a, b):
                    continue
                for c in sub:
                    if lt(b, c):
                        assert lt(a, c)
        # 3-AP-freeness and 4-AP comparison identity on all r in [-20, 20] \ {0}
        for a in dom:
            for r in range(-20, 21):
                if r == 0:
                    continue
                b, c, d = a + r, a + 2 * r, a + 3 * r
                assert not (lt(a, b) and lt(b, c))
                assert lt(a, b) == lt(c, d)
        # Non-extremum explicit witnesses from the proof
        for m in dom:
            K = max(1, (abs(m) + 1).bit_length() + 1)
            c_bit = 0 if m >= 0 else 1
            first = 0 if name == "lhd_0" else 1
            j1 = next(j for j in range(K, K + 4) if (1 - ((j + first) % 2)) == 1 - c_bit)
            j2 = next(j for j in range(K, K + 4) if (1 - ((j + first) % 2)) == c_bit)
            n1 = m + (1 - 2 * c_bit) * (1 << j1)
            n2 = m + (1 - 2 * c_bit) * (1 << j2)
            assert lt(n1, m) and lt(m, n2)
        # Dual check: lhd_1(a, b) == lhd_0(b, a)
        if name == "lhd_1":
            for a in dom:
                for b in dom:
                    assert lhd1(a, b) == lhd0(b, a)
    # Parity anti-self-similarity on [-20, 20]^2
    for x in range(-20, 21):
        for y in range(-20, 21):
            assert lhd0(2 * x, 2 * y) == lhd1(x, y)
            assert lhd0(2 * x + 1, 2 * y + 1) == lhd1(x, y)
            assert lhd1(2 * x, 2 * y) == lhd0(x, y)
            assert lhd1(2 * x + 1, 2 * y + 1) == lhd0(x, y)
    # Lemma 1 on 100 random subsets of [-40, 40]
    rng = random.Random(2026)
    for _ in range(100):
        S = rng.sample(range(-40, 41), rng.randint(1, 18))
        assert check_safe_exact(sort_by(S, lhd0, reverse=True), lhd0)[0]
        assert check_safe_exact(sort_by(S, lhd1, reverse=True), lhd1)[0]
    print("    PASS: order axioms, 3-AP-free, identity (1), duality, anti-self-similarity, witnesses, Lemma 1 (100 random sets)")


# ---------------------------------------------------------------------------
# Check 4: Theorem 3 & Corollary 3a (Parity-Block Reflection Obstruction)
# ---------------------------------------------------------------------------
def check_thm3_star_unsat(P_set: Set[int], E_set: Set[int], bound: int = 120) -> Tuple[str, Optional[List[int]]]:
    """Check if ANY nonempty odd set O subset [-bound, bound] \\ P_set satisfies (*):
       for all x in O and e in E_set: (2e - x in P_set u O) or (3e - 2x in P_set u E_set).
    """
    cand = [x for x in range(-bound, bound + 1) if x % 2 == 1 and x not in P_set]
    s = z3.Solver()
    s.set("timeout", 15000)
    inO = {x: z3.Bool(f"o_{x}") for x in cand}
    s.add(z3.Or(*inO.values()))
    PE = P_set | E_set
    for x in cand:
        for e in E_set:
            c = 2 * e - x
            d = 3 * e - 2 * x
            if c in P_set or d in PE:
                continue
            if c in inO:
                s.add(z3.Implies(inO[x], inO[c]))
            else:
                s.add(z3.Not(inO[x]))
    r = s.check()
    if r == z3.sat:
        m = s.model()
        return "sat", [x for x in cand if z3.is_true(m.eval(inO[x]))]
    return str(r), None


def verify_check_4() -> None:
    print("[4] Theorem 3 & Corollary 3a (Parity-Block Reflection Obstruction)")
    # Verify exact bounds B1 < B2 and UNSAT of nonempty O satisfying (*)
    cases = [
        ("Cor 3a(1): e1<L, e2>U", set(range(-5, 6)), {-10, 20}),
        ("Cor 3a(1): e1=L-1, e2=U+1", set(range(-5, 6)), {-6, 6}),
        ("Cor 3a(2): e2>max(U, 2e1-L)", set(range(-5, 6)), {6, 20}),
        ("Cor 3a(2): wide e2=100", set(range(-5, 6)), {6, 100}),
        ("Cor 3a(3): e1<min(L, 2e2-U)", set(range(-5, 6)), {-20, -6}),
        ("Mixed parity P=[-3,3], |E|=3", set(range(-3, 4)), {-4, 4, 8}),
    ]
    for label, P_set, E_set in cases:
        assert P_set.isdisjoint(E_set), f"{label}: P and E must be disjoint"
        L, U = min(P_set), max(P_set)
        e1, e2 = min(E_set), max(E_set)
        assert any(x % 2 == 1 for x in P_set) and all(e % 2 == 0 for e in E_set) and len(E_set) >= 2
        B1 = max(e1, 2 * e1 - L)
        B2 = min(e2, 2 * e2 - U)
        assert B1 < B2, f"{label}: expected B1 < B2, got {B1} >= {B2}"
        res, model_O = check_thm3_star_unsat(P_set, E_set, bound=120)
        assert res == "unsat", f"{label}: expected unsat, got {res} (O={model_O})"
        # Verify part (b): O = empty fails Lemma 0 (2-in-P) for some odd b in P
        b = next(x for x in P_set if x % 2 == 1)
        killed = False
        for e in (e1, e2):
            c, d = 2 * e - b, 3 * e - 2 * b
            if c not in P_set and d not in (P_set | E_set):
                killed = True
        assert killed, f"{label}: expected O=empty to fail 2-in-P"
        print(f"    PASS: {label} (B1={B1}, B2={B2}) -> Z3 UNSAT & O=empty killed")

    # Verify Corollary 3a(1) boundary sharpness example: P=(0,1), O=(3), E=(2) is lhd2-safe
    assert check_safe_exact([0, 1], lhd2)[0] and check_safe_exact([0, 1, 3, 2], lhd2)[0]
    print("    PASS: sharpness control (|E|=1, t^-=L=0 in P) — (0, 1, 3, 2) is lhd2-safe")

    # Full lhd_0-safety Z3 check for Q = P O E (arbitrary ordering inside O and E)
    P_word = sort_by([-1, 0, 1], lhd0, reverse=True)
    assert check_safe_exact(P_word, lhd0)[0]
    U_dom = list(range(-12, 13))
    s, inP, rk = z3_safe_extension_solver(U_dom, lhd0, P_word)
    # Force E = {-2, 2} (so e1 = -2 < L = -1 and e2 = 2 > U = 1) and all new odds before all new evens
    s.add(inP[-2], inP[2])
    for v in U_dom:
        if v not in P_word and v % 2 == 1:
            for e in U_dom:
                if e not in P_word and e % 2 == 0:
                    s.add(z3.Implies(z3.And(inP[v], inP[e]), rk[v] < rk[e]))
    res_full = s.check()
    assert res_full == z3.unsat, f"Full Q=POE check got {res_full}"
    print("    PASS: full lhd_0-safety Z3 UNSAT for P=rev_lhd0({-1,0,1}), E supseteq {-2, 2} in [-12, 12]")

    # Sharpness control 1: |E| = 1 admits nonempty O satisfying (*)
    res_s1, model_s1 = check_thm3_star_unsat({-1, 0, 1}, {2}, bound=20)
    assert res_s1 == "sat" and model_s1 is not None and len(model_s1) > 0
    print(f"    PASS: sharpness control (|E|=1) — SAT for (*) with O={model_s1[:6]} (len={len(model_s1)})")

    # Sharpness control 2: B_1 >= B_2 admits nonempty O satisfying (*)
    # P={-5,-3,-1,1,5,7,9}, E={0, 2} (disjoint!): L=-5, U=9, e1=0, e2=2 -> B1=max(0,5)=5, B2=min(2,-5)=-5 (B1 > B2)
    P_ctrl = {-5, -3, -1, 1, 5, 7, 9}
    assert P_ctrl.isdisjoint({0, 2})
    res_s2, model_s2 = check_thm3_star_unsat(P_ctrl, {0, 2}, bound=20)
    assert res_s2 == "sat" and model_s2 is not None and 3 in model_s2
    print(f"    PASS: sharpness control (B1>=B2) — SAT for (*) with O={model_s2[:6]} (len={len(model_s2)})")


# ---------------------------------------------------------------------------
# Check 5: Exploratory lhd_0 bounded search checks quoted in Section 4(5)
# ---------------------------------------------------------------------------
def verify_check_5() -> None:
    print("[5] Exploratory lhd_0 bounded checks (Section 4(5))")
    # [0, -1] -> t=2 in [-14, 14] with <= 8 extra elements
    U = list(range(-14, 15))
    s, inP, rk = z3_safe_extension_solver(U, lhd0, [0, -1])
    s.add(inP[2])
    s.add(z3.PbLe([(inP[v], 1) for v in U if v not in (0, -1)], 8))
    assert s.check() == z3.unsat
    print("    PASS: Z3 UNSAT — (0, -1) -> 2 in [-14, 14] with <= 8 extra elements under lhd_0")

    # (0, -1, 1) -> Q = P O [2] in [-12, 12] under lhd_0
    U12 = list(range(-12, 13))
    s2, inP2, rk2 = z3_safe_extension_solver(U12, lhd0, [0, -1, 1])
    s2.add(inP2[2])
    for v in U12:
        if v not in (0, -1, 1, 2):
            if v % 2 == 0:
                s2.add(z3.Not(inP2[v]))
            else:
                s2.add(z3.Implies(inP2[v], rk2[v] < rk2[2]))
    assert s2.check() == z3.unsat
    print("    PASS: Z3 UNSAT — (0, -1, 1) + O + [2] in [-12, 12] under lhd_0")

    # Positive examples: [0] -> 2 has [0, 4, 2, 1]; [0, -1] -> 1 has [0, -1, 1]
    assert check_safe_exact([0, 4, 2, 1], lhd0)[0]
    assert check_safe_exact([0, -1, 1], lhd0)[0]
    assert check_safe_exact([0, -1, 7, 3, -3, 5, 1], lhd0)[0]
    print("    PASS: explicit lhd_0-safe words [0, 4, 2, 1], [0, -1, 1], [0, -1, 7, 3, -3, 5, 1] verified")


def main() -> int:
    verify_check_1()
    verify_check_2()
    verify_check_3()
    verify_check_4()
    verify_check_5()
    print("\nALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
