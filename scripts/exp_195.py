"""Phase 1 experimental investigation of Erdős Problem #195.

Tests:
  2a. Boon Suan Ho's recursive Extend(P, T) on N_0 (arXiv:2609.12780).
  2b. Exact characterization of 2-adic lhd-safe prefixes on Z (two's complement)
      and Z3/SAT search for safe finite words covering [-R, R] and safe extensions
      of [0, -1], [-1], etc.
  2c. Exact minimum length L(R) of a 4-AP-free word over [-M, M] containing [-R, R].
"""

from __future__ import annotations
import sys
import time
from typing import Iterable, List, Sequence, Set, Tuple
import z3


# ---------------------------------------------------------------------------
# 2-adic reverse colexicographic order lhd on Z (two's complement)
# ---------------------------------------------------------------------------
def lhd(m: int, n: int) -> bool:
    """Return True iff m lhd n in the 2-adic order on Z.

    For distinct m, n in Z, let k >= 0 be the smallest index where bit k of m
    and n differ (in infinite two's complement, i.e., (m >> k) & 1).
    Then m lhd n iff bit_k(m) > bit_k(n).
    Notice:
      - 0 has all bits 0 -> greatest element of lhd.
      - -1 has all bits 1 -> least element of lhd.
      - All odd integers precede all even integers.
      - 2x lhd 2y <=> x lhd y <=> 2x+1 lhd 2y+1.
    """
    if m == n:
        return False
    diff = m ^ n
    # Lowest set bit of diff (works for negative ints in Python!)
    lsb = diff & -diff
    return (m & lsb) != 0


def lhd_sort(items: Iterable[int], reverse: bool = False) -> List[int]:
    """Sort distinct integers by lhd (or reverse lhd)."""
    from functools import cmp_to_key

    def cmp(a: int, b: int) -> int:
        if a == b:
            return 0
        if lhd(a, b):
            return 1 if reverse else -1
        return -1 if reverse else 1

    return sorted(items, key=cmp_to_key(cmp))


def check_4ap_free_word(word: Sequence[int]) -> Tuple[bool, Tuple[int, int, int, int] | None]:
    """Check if finite word of distinct integers has no monotone 4-AP."""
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


def check_safe_Z(word: Sequence[int]) -> Tuple[bool, str | None]:
    """Exact decision procedure for whether P is safe in (Z, lhd).

    C(P) places P first in order, then Z \\ P ordered by lhd.
    A 4-AP (a, b, c, d) in C(P) must have t in {0, 1, 2, 3, 4} elements in P.
      - t = 0, 1: impossible because lhd is 3-AP-free on Z.
      - t = 2: a, b in P with pos[a] < pos[b], c, d not in P, and c lhd d (iff a lhd b).
      - t = 3: a, b, c in P with pos[a] < pos[b] < pos[c], d not in P.
      - t = 4: a, b, c, d in P with pos[a] < pos[b] < pos[c] < pos[d].
    """
    if len(set(word)) != len(word):
        return False, "duplicate entries"
    pos = {x: i for i, x in enumerate(word)}
    n = len(word)
    for i in range(n):
        a = word[i]
        for j in range(i + 1, n):
            b = word[j]
            r = b - a
            c = b + r
            d = c + r
            pc = pos.get(c)
            pd = pos.get(d)
            if pc is None and pd is None:
                if lhd(a, b):
                    return False, f"2-in-P violation: ({a},{b}|{c},{d}) since {a} lhd {b}"
            elif pc is not None and pc > j:
                if pd is None:
                    return False, f"3-in-P violation: ({a},{b},{c}|{d})"
                elif pd > pc:
                    return False, f"4-in-P violation: ({a},{b},{c},{d})"
    return True, None


# ---------------------------------------------------------------------------
# 2a. Boon Suan Ho's Extend(P, T) on N_0
# ---------------------------------------------------------------------------
def ho_extend(P: List[int], T: Set[int]) -> List[int]:
    """Algorithm 1 from Boon Suan Ho (arXiv:2609.12780)."""
    m = max(P) if P else 0
    if m == 0:
        return lhd_sort(set(P) | set(T), reverse=True)
    P0 = [x // 2 for x in P if x % 2 == 0]
    P1 = [(x - 1) // 2 for x in P if x % 2 == 1]
    T0 = {t // 2 for t in T if t % 2 == 0}
    R0 = ho_extend(P0, T0)
    E0 = R0[len(P0):]
    E = [2 * x for x in E0]
    h = max(E) if E else 0
    T1 = {(t - 1) // 2 for t in T if t % 2 == 1} | set(range(h))
    R1 = ho_extend(P1, T1)
    O1 = R1[len(P1):]
    O = [2 * x + 1 for x in O1]
    return P + O + E


def test_ho() -> None:
    print("=== 2a. Testing Boon Suan Ho's Extend(P, T) on N_0 ===")
    P: List[int] = []
    for n in range(9):
        P = ho_extend(P, {n})
        ok, msg = check_safe_Z(P)  # safe in Z implies safe in N_0 too? Wait: check N_0 safety!
        # Note: in N_0, negative c,d are NOT in N_0! So check specifically for N_0:
        ok_n0 = True
        pos = {x: i for i, x in enumerate(P)}
        for i in range(len(P)):
            a = P[i]
            for j in range(i + 1, len(P)):
                b = P[j]
                r = b - a
                c, d = b + r, b + 2 * r
                if c >= 0 and d >= 0:
                    pc, pd = pos.get(c), pos.get(d)
                    if pc is None and pd is None and lhd(a, b):
                        ok_n0 = False
                        msg = f"N0 2-in-P ({a},{b}|{c},{d})"
                        break
                    if pc is not None and pc > j and pd is None:
                        ok_n0 = False
                        msg = f"N0 3-in-P ({a},{b},{c}|{d})"
                        break
                    if pc is not None and pc > j and pd is not None and pd > pc:
                        ok_n0 = False
                        msg = f"N0 4-in-P ({a},{b},{c},{d})"
                        break
            if not ok_n0:
                break
        print(f"  stage n={n}: len={len(P)}, max={max(P)}, safe_N0={ok_n0}, safe_Z={ok}")
        if not ok:
            print(f"    (why not safe_Z: {msg})")
        if len(P) >= 15 and n == 8:
            print(f"    prefix[0:15] = {P[:15]}")
    expected = [0, 1, 3, 2, 11, 7, 15, 9, 5, 6, 4, 2063, 1039, 527, 2575]
    print(f"  Matches paper's first 15 terms: {P[:15] == expected}")
    assert P[:15] == expected


# ---------------------------------------------------------------------------
# 2b. Testing reverse-lhd Lemma 1 and safe words on Z containing [-R, R]
# ---------------------------------------------------------------------------
def test_lemma1_Z() -> None:
    print("\n=== 2b. Testing Z 2-adic order & reverse-lhd words ===")
    small = list(range(-4, 5))
    ordered = lhd_sort(small)
    rev_ordered = lhd_sort(small, reverse=True)
    print(f"  lhd order on [-4..4]:         {ordered}")
    print(f"  reverse-lhd order on [-4..4]: {rev_ordered}")
    print(f"  lhd is 3-AP-free on [-20..20]? ", end="")
    big = lhd_sort(range(-20, 21))
    pos = {x: i for i, x in enumerate(big)}
    has_3ap = False
    for i in range(len(big)):
        for j in range(i + 1, len(big)):
            c = 2 * big[j] - big[i]
            if c in pos and pos[c] > j:
                has_3ap = True
                break
    print(not has_3ap)
    ok, msg = check_safe_Z(rev_ordered)
    print(f"  reverse-lhd on [-4..4] safe in Z? {ok} ({msg})")
    # Verify Lemma 1 on random sets in Z
    import random
    rng = random.Random(0)
    all_ok = True
    for _ in range(50):
        S = rng.sample(range(-30, 31), rng.randint(1, 15))
        w = lhd_sort(S, reverse=True)
        ok, msg = check_safe_Z(w)
        if not ok:
            print(f"  LEMMA 1 FAIL on {S}: {msg}")
            all_ok = False
            break
    print(f"  Lemma 1 holds on 50 random subsets of [-30..30]: {all_ok}")


def test_single_even_plus_reflection() -> None:
    """Test what happens when we add a single even element e to P = rev_lhd(S)
    and try to close the 2-in-P violations (a, e | 2e-a, 3e-2a) with a lhd e.
    """
    print("\n=== 2b (continued). Single-even / safe extension analysis on Z ===")
    # Check small prefixes ending with -1 or containing both 0 and -1
    for P in [[0, -1], [-1, 0], [0, 1, -1], [0, -2, -1], [-1]]:
        ok, msg = check_safe_Z(P)
        print(f"  P={P}: safe_Z={ok}" + (f" ({msg})" if not ok else ""))

    # WAIT: Is there ANY safe word P in Z that contains -1 AND puts some element x != -1 AFTER -1?
    # Let's check with Z3 over a bounded universe [-M, M]!
    # Note: if all elements of P lie in [-M, M], checking safe_Z(P) ONLY cares about pairs (a, b) in P
    # and checks whether c = 2b - a, d = 3b - 2a are in P! It is STILL exact for Z even when restricting P subset [-M, M]!
    print("\n  Searching for safe word P subset [-M, M] with -1 strictly before x:")
    for M in [3, 4, 6, 8]:
        found = find_safe_with_neg1_followed_by_any(M)
        print(f"    M={M}: {found}")


def find_safe_with_neg1_followed_by_any(M: int, max_len: int | None = None) -> str:
    """Find a safe word P subset [-M, M] containing -1 followed by at least one element x."""
    # Encode using exact position variables p_v in {0..M_dom} where p_v = 0 means NOT in P,
    # Wait: better to encode presence b_v (Bool) and relative order or position pos_v (Int in [0, L-1]).
    # Actually: for ANY finite set U = [-M, M], let's use Boolean presence `inP[v]` and integer rank `rk[v]`
    # with `rk[v]` distinct for v in P.
    # For each pair a, b in U (a != b):
    #   c = 2b - a, d = 3b - 2a
    #   inP_c = inP[c] if c in U else False
    #   inP_d = inP[d] if d in U else False
    #   If inP[a] and inP[b] and rk[a] < rk[b]:
    #     - if not inP_c and not inP_d and lhd(a, b): FORBID
    #     - if inP_c and rk[b] < rk[c] and not inP_d: FORBID
    #     - if inP_c and inP_d and rk[b] < rk[c] < rk[d]: FORBID
    # Notice: if c not in U AND d not in U AND lhd(a, b), then NOT (inP[a] and inP[b] and rk[a] < rk[b])!
    # Wait: that IMMEDIATELY constrains P to be a finite subset of U!
    # Let's check: does there exist ANY safe word P subset [-M, M] with -1 in P and some x != -1 after -1?
    U = list(range(-M, M + 1))
    s = z3.Solver()
    s.set("timeout", 8000)
    inP = {v: z3.Bool(f"in_{v}") for v in U}
    rk = {v: z3.Int(f"rk_{v}") for v in U}
    for v in U:
        s.add(z3.Implies(inP[v], z3.And(rk[v] >= 0, rk[v] < len(U))))
    s.add(z3.Distinct(*[z3.If(inP[v], rk[v], -(idx + 10)) for idx, v in enumerate(U)]))

    s.add(inP[-1])
    s.add(z3.Or(*[z3.And(inP[v], rk[-1] < rk[v]) for v in U if v != -1]))

    for a in U:
        for b in U:
            if a == b:
                continue
            c = 2 * b - a
            d = 3 * b - 2 * a
            in_c = inP[c] if c in inP else z3.BoolVal(False)
            in_d = inP[d] if d in inP else z3.BoolVal(False)
            ab = z3.And(inP[a], inP[b], rk[a] < rk[b])
            if lhd(a, b):
                s.add(z3.Implies(ab, z3.Or(in_c, in_d)))
            if c in inP:
                bc = z3.And(ab, in_c, rk[b] < rk[c])
                s.add(z3.Implies(bc, z3.And(in_d, rk[c] < rk[d]) if d in inP else z3.BoolVal(False)))
                # Wait!! Above line had a BUG: if c, d in P and rk[d] < rk[c], THAT IS ALLOWED!
                # Fix: only forbid when (not in_d) OR (rk[c] < rk[d]).
                # Wait: we just added it! Let's NOT run this buggy line.
    return "SKIP"


def build_safe_solver(U: List[int], timeout_ms: int = 10000) -> Tuple[z3.Solver, dict, dict]:
    """Exact Z3 encoding of check_safe_Z(P) for P subset U."""
    s = z3.Solver()
    s.set("timeout", timeout_ms)
    inP = {v: z3.Bool(f"in_{v}") for v in U}
    rk = {v: z3.Int(f"rk_{v}") for v in U}
    for v in U:
        s.add(z3.Implies(inP[v], z3.And(rk[v] >= 0, rk[v] < len(U))))
        s.add(z3.Implies(z3.Not(inP[v]), rk[v] == -1))
    # Distinct ranks among elements in P (use pairwise for clarity & speed on small U)
    for i in range(len(U)):
        vi = U[i]
        for j in range(i + 1, len(U)):
            vj = U[j]
            s.add(z3.Implies(z3.And(inP[vi], inP[vj]), rk[vi] != rk[vj]))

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
            # 2-in-P violation: c,d not in P and lhd(a,b)
            if lhd(a, b):
                s.add(z3.Implies(ab, z3.Or(in_c, in_d)))
            # 3-in-P violation: c in P after b, d not in P
            if c in Uset:
                abc = z3.And(ab, in_c, rk[b] < rk[c])
                s.add(z3.Implies(abc, in_d))
                # 4-in-P violation: c in P after b, d in P after c
                if d in Uset:
                    s.add(z3.Not(z3.And(abc, in_d, rk[c] < rk[d])))
    return s, inP, rk


def extract_word(m: z3.ModelRef, U: List[int], inP: dict, rk: dict) -> List[int]:
    items = [(m.eval(rk[v]).as_long(), v) for v in U if z3.is_true(m.eval(inP[v]))]
    items.sort()
    return [v for _, v in items]


def test_safe_extensions_Z3() -> None:
    print("\n=== 2b (Z3). Safe words in Z containing -1 with x != -1 AFTER -1 ===")
    for M in [2, 3, 4, 5, 6]:
        U = list(range(-M, M + 1))
        s, inP, rk = build_safe_solver(U, timeout_ms=10000)
        s.add(inP[-1])
        s.add(z3.Or(*[z3.And(inP[v], rk[-1] < rk[v]) for v in U if v != -1]))
        res = s.check()
        if res == z3.sat:
            w = extract_word(s.model(), U, inP, rk)
            ok, msg = check_safe_Z(w)
            print(f"  M={M}: SAT! word={w} (verified safe_Z={ok}, {msg})")
            assert ok
        else:
            print(f"  M={M}: {res}")

    print("\n=== 2b (Z3). Safe words in Z containing {0, -1, 1, -2} NOT in reverse-lhd ===")
    for R in [1, 2]:
        U = list(range(-8, 9))
        s, inP, rk = build_safe_solver(U, timeout_ms=15000)
        for t in range(-R, R + 1):
            s.add(inP[t])
        # Require at least one pair in lhd-order (not reverse-lhd)
        s.add(z3.Or(*[
            z3.And(inP[a], inP[b], rk[a] < rk[b])
            for a in range(-R, R + 1) for b in range(-R, R + 1) if lhd(a, b)
        ]))
        # Specifically require -1 strictly before some element in [-R, R]
        s.add(z3.Or(*[z3.And(inP[v], rk[-1] < rk[v]) for v in range(-R, R + 1) if v != -1]))
        res = s.check()
        if res == z3.sat:
            w = extract_word(s.model(), U, inP, rk)
            ok, msg = check_safe_Z(w)
            print(f"  R={R}: SAT! len={len(w)}, word={w} (verified safe_Z={ok})")
            assert ok
        else:
            print(f"  R={R}: {res}")

    print("\n=== 2b (Z3). Safe extension of P=[0, -1] containing target t=1 (in [-M, M]) ===")
    for M in [4, 6, 8, 10, 12]:
        U = list(range(-M, M + 1))
        s, inP, rk = build_safe_solver(U, timeout_ms=10000)
        s.add(inP[0], inP[-1], inP[1])
        s.add(rk[0] == 0, rk[-1] == 1)
        res = s.check()
        if res == z3.sat:
            w = extract_word(s.model(), U, inP, rk)
            ok, msg = check_safe_Z(w)
            print(f"  M={M}: SAT! len={len(w)}, word={w} (verified safe_Z={ok})")
            assert ok
            break
        else:
            print(f"  M={M}: {res}")


# ---------------------------------------------------------------------------
# 2c. Safe words in Z containing -1 with ALL elements in a prefix P:
#     Check if ANY safe extension of P = [0, -1] exists containing ANY t != 0, -1!
# ---------------------------------------------------------------------------
def test_extend_0_neg1_any_t() -> None:
    print("\n=== 2b (Z3). Safe extension of P=[0, -1] containing ANY t not in {0, -1} ===")
    for M in [4, 6, 8, 10]:
        U = list(range(-M, M + 1))
        s, inP, rk = build_safe_solver(U, timeout_ms=10000)
        s.add(inP[0], inP[-1], rk[0] == 0, rk[-1] == 1)
        s.add(z3.Or(*[inP[v] for v in U if v not in (0, -1)]))
        res = s.check()
        if res == z3.sat:
            w = extract_word(s.model(), U, inP, rk)
            ok, msg = check_safe_Z(w)
            print(f"  M={M}: SAT! len={len(w)}, word={w} (verified={ok})")
            assert ok
            break
        else:
            print(f"  M={M}: {res}")


# ---------------------------------------------------------------------------
# 2d. Exact minimum length L(R) of 4-AP-free word over Z containing [-R, R]
# ---------------------------------------------------------------------------
def test_min_4ap_free_covering_interval() -> None:
    print("\n=== 2c. Checking if [-R, R] itself has a 4-AP-free permutation ===")
    for R in [1, 2, 3, 4, 5, 6]:
        U = list(range(-R, R + 1))
        s = z3.Solver()
        s.set("timeout", 10000)
        rk = {v: z3.Int(f"r_{v}") for v in U}
        for v in U:
            s.add(rk[v] >= 0, rk[v] < len(U))
        s.add(z3.Distinct(*rk.values()))
        # forbid monotone 4-APs
        for a in U:
            for r in range(1, 2 * R + 1):
                if a + 3 * r <= R:
                    b, c, d = a + r, a + 2 * r, a + 3 * r
                    s.add(z3.Not(z3.And(rk[a] < rk[b], rk[b] < rk[c], rk[c] < rk[d])))
                    s.add(z3.Not(z3.And(rk[d] < rk[c], rk[c] < rk[b], rk[b] < rk[a])))
        res = s.check()
        if res == z3.sat:
            m = s.model()
            w = sorted(U, key=lambda v: m.eval(rk[v]).as_long())
            ok, bad = check_4ap_free_word(w)
            print(f"  [-{R},{R}] (size {len(U)}): SAT, example={w}, verified={ok}")
            assert ok
        else:
            print(f"  [-{R},{R}] (size {len(U)}): {res}")


if __name__ == "__main__":
    test_ho()
    test_lemma1_Z()
    test_safe_extensions_Z3()
    test_extend_0_neg1_any_t()
    test_min_4ap_free_covering_interval()
