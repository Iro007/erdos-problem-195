"""Check:
1. For lt0 (alternating 2-adic), test if P = [0, -1] + W (|W| <= 8) can cover t=2
   in ANY order (not just rev-lt0), and test if P = [0] can extend to {-1, 1, 2, -2}.
2. Check general Trap Theorem: for ANY 3-AP-free order lt on Z, what happens to
   safe words P containing an element a in the tail?
3. Check prec_star = (N_0, lhd_2) · (-N_+, rhd_2) and prec_evens_odds!
4. Check TWO-SIDED Ho lift: take Ho's sequence on N_0 and build an explicit
   prefix of Z by interleaving EVEN (2*Ho) and ODD (2*Ho+1)? Wait: Ho is on N_0,
   not Z! What about checking `min |S|` for a 3-AP-free subset, no, checking
   Martini-style greedy/Z3 lower bounds on T(r)/r!
"""

from __future__ import annotations
from functools import cmp_to_key
from typing import Callable, Iterable, List, Optional, Sequence, Tuple
import z3


def make_sigma_order(parity_first_bit: int) -> Callable[[int, int], bool]:
    def lt(m: int, n: int) -> bool:
        if m == n:
            return False
        diff = m ^ n
        lsb = diff & -diff
        k = lsb.bit_length() - 1
        want_one = ((k + parity_first_bit) % 2 == 0)
        return ((m & lsb) != 0) if want_one else ((m & lsb) == 0)
    return lt


lt0 = make_sigma_order(0)
lt1 = make_sigma_order(1)


def lhd2(m: int, n: int) -> bool:
    if m == n:
        return False
    diff = m ^ n
    lsb = diff & -diff
    return (m & lsb) != 0


def prec_star(m: int, n: int) -> bool:
    """N_0 in lhd2, followed by -N_+ in rev(lhd2)."""
    if m == n:
        return False
    if m >= 0 and n < 0:
        return True
    if m < 0 and n >= 0:
        return False
    if m >= 0 and n >= 0:
        return lhd2(m, n)
    return lhd2(n, m)  # rev(lhd2) on negatives


def check_safe(word: Sequence[int], lt: Callable[[int, int], bool]) -> Tuple[bool, Optional[str]]:
    if len(set(word)) != len(word):
        return False, "dup"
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
                if lt(c, d):  # note: use lt(c, d) directly so it works even for prec_star!
                    return False, f"2-in-P ({a},{b}|{c},{d})"
            elif pc is not None and pc > j:
                if pd is None:
                    return False, f"3-in-P ({a},{b},{c}|{d})"
                elif pd > pc:
                    return False, f"4-in-P ({a},{b},{c},{d})"
    return True, None


def z3_safe_ext(U: List[int], lt: Callable[[int, int], bool], prefix: List[int], target: Optional[int] = None, max_extra: Optional[int] = None, timeout_ms: int = 12000):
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
    if max_extra is not None:
        s.add(z3.PbLe([(inP[v], 1) for v in U if v not in prefix], max_extra))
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


def test_prec_star() -> None:
    print("=== 1. Testing prec_star = (N_0, lhd2) . (-N_+, rev-lhd2) ===")
    # Check if rev(prec_star) is safe? (We predicted NO because of sign crossing.)
    # Check if ANY safe word exists covering [-R, R]!
    for R in [1, 2, 3]:
        for M in [4, 6, 8]:
            res, w = z3_safe_ext(list(range(-M, M + 1)), prec_star, [], target=None, timeout_ms=8000)
            break
    # Better: require all of [-R, R] in P!
    for R in [1, 2, 3]:
        U = list(range(-6, 7))
        s = z3.Solver()
        s.set("timeout", 10000)
        inP = {v: z3.Bool(f"in_{v}") for v in U}
        rk = {v: z3.Int(f"rk_{v}") for v in U}
        for v in U:
            s.add(z3.Implies(inP[v], z3.And(rk[v] >= 0, rk[v] < len(U))))
            s.add(z3.Implies(z3.Not(inP[v]), rk[v] == -1))
        for i in range(len(U)):
            for j in range(i + 1, len(U)):
                s.add(z3.Implies(z3.And(inP[U[i]], inP[U[j]]), rk[U[i]] != rk[U[j]]))
        for t in range(-R, R + 1):
            s.add(inP[t])
        Uset = set(U)
        for a in U:
            for b in U:
                if a == b: continue
                c, d = 2*b - a, 3*b - 2*a
                ab = z3.And(inP[a], inP[b], rk[a] < rk[b])
                in_c = inP[c] if c in Uset else z3.BoolVal(False)
                in_d = inP[d] if d in Uset else z3.BoolVal(False)
                if prec_star(c, d):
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
            ok, msg = check_safe(w, prec_star)
            print(f"  [-{R},{R}] in U=[-6,6]: SAT! len={len(w)}, w={w} (safe={ok})")
        else:
            print(f"  [-{R},{R}] in U=[-6,6]: {r}")


def test_lt0_larger_M() -> None:
    print("\n=== 2. Testing lt0: [0, -1] -> t=2 for M=12, 14, 16 (max_extra=6, 8) ===")
    for M in [12, 14]:
        for cap in [6, 8]:
            res, w = z3_safe_ext(list(range(-M, M + 1)), lt0, [0, -1], target=2, max_extra=cap, timeout_ms=10000)
            print(f"  M={M}, max_extra={cap}: {res}" + (f" w={w}" if w else ""))
            if res == "SAT":
                return


def test_lt0_dead_end_single_elt() -> None:
    print("\n=== 3. Testing lt0: [0] -> t=2 (is even [0] extendable to 2?) ===")
    for M in [6, 8, 10, 12]:
        res, w = z3_safe_ext(list(range(-M, M + 1)), lt0, [0], target=2, timeout_ms=8000)
        print(f"  [0] -> 2 (M={M}): {res}" + (f" len={len(w)}, w={w}" if w else ""))
        if res == "SAT":
            break

    print("\n=== 4. Testing lt0: P=[-2, 0, 1] -> t=-1 (from earlier) ===")
    for M in [6, 8, 10, 12]:
        res, w = z3_safe_ext(list(range(-M, M + 1)), lt0, [-2, 0, 1], target=2, timeout_ms=8000)
        print(f"  [-2, 0, 1] -> 2 (M={M}): {res}" + (f" len={len(w)}, w={w}" if w else ""))
        if res == "SAT":
            break

    print("\n=== 5. Testing lt0: ALL safe words covering [-R, R] (min length in [-M, M]) ===")
    for R in [1, 2, 3]:
        U = list(range(-8, 9))
        s = z3.Optimize()
        s.set("timeout", 10000)
        inP = {v: z3.Bool(f"in_{v}") for v in U}
        rk = {v: z3.Int(f"rk_{v}") for v in U}
        for v in U:
            s.add(z3.Implies(inP[v], z3.And(rk[v] >= 0, rk[v] < len(U))))
            s.add(z3.Implies(z3.Not(inP[v]), rk[v] == -1))
        for i in range(len(U)):
            for j in range(i + 1, len(U)):
                s.add(z3.Implies(z3.And(inP[U[i]], inP[U[j]]), rk[U[i]] != rk[U[j]]))
        for t in range(-R, R + 1):
            s.add(inP[t])
        # Require at least one lhd pair (not just rev-lt0)
        s.add(z3.Or(*[z3.And(inP[a], inP[b], rk[a] < rk[b]) for a in range(-R, R + 1) for b in range(-R, R + 1) if lt0(a, b)]))
        Uset = set(U)
        for a in U:
            for b in U:
                if a == b: continue
                c, d = 2*b - a, 3*b - 2*a
                ab = z3.And(inP[a], inP[b], rk[a] < rk[b])
                in_c = inP[c] if c in Uset else z3.BoolVal(False)
                in_d = inP[d] if d in Uset else z3.BoolVal(False)
                if lt0(c, d):
                    s.add(z3.Implies(ab, z3.Or(in_c, in_d)))
                if c in Uset:
                    abc = z3.And(ab, in_c, rk[b] < rk[c])
                    s.add(z3.Implies(abc, in_d))
                    if d in Uset:
                        s.add(z3.Not(z3.And(abc, in_d, rk[c] < rk[d])))
        s.minimize(z3.Sum([z3.If(inP[v], 1, 0) for v in U]))
        r = s.check()
        if r == z3.sat:
            m = s.model()
            w = sorted([v for v in U if z3.is_true(m.eval(inP[v]))], key=lambda v: m.eval(rk[v]).as_long())
            print(f"  [-{R},{R}] non-rev: min len={len(w)}, w={w}")
        else:
            print(f"  [-{R},{R}] non-rev: {r}")


if __name__ == "__main__":
    test_prec_star()
    test_lt0_larger_M()
    test_lt0_dead_end_single_elt()
