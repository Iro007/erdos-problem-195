"""Test alternating 2-adic order lhd_alt (sigma = 1,0,1,0,...) and
reflection-closed extensions Q = P O [e] on Z using Z3 and exact checks.
"""

from __future__ import annotations
from functools import cmp_to_key
import random
from typing import Callable, Iterable, List, Optional, Sequence, Set, Tuple
import z3


def make_sigma_order(parity_first_bit: int) -> Callable[[int, int], bool]:
    """Return lhd_sigma where at lowest differing bit k >= 0:
      if (k + parity_first_bit) % 2 == 0: 1 < 0  (so odd < even at k=0 when parity_first_bit=0)
      else:                              0 < 1  (so even < odd at k=0 when parity_first_bit=1)
    Note:
      - 2x <_0 2y <=> x <_1 y <=> 2x+1 <_0 2y+1!
      - 2x <_1 2y <=> x <_0 y <=> 2x+1 <_1 2y+1!
    """
    def lt(m: int, n: int) -> bool:
        if m == n:
            return False
        diff = m ^ n
        lsb = diff & -diff
        k = lsb.bit_length() - 1
        want_one = ((k + parity_first_bit) % 2 == 0)
        bit_m = (m & lsb) != 0
        return bit_m if want_one else (not bit_m)
    return lt


lt0 = make_sigma_order(0)  # sigma = (1,0,1,0,...), odd < even, inf=-1/3, sup=-2/3
lt1 = make_sigma_order(1)  # sigma = (0,1,0,1,...), even < odd, inf=-2/3, sup=-1/3


def sort_by(items: Iterable[int], lt: Callable[[int, int], bool], reverse: bool = False) -> List[int]:
    def cmp(a: int, b: int) -> int:
        if a == b:
            return 0
        return (1 if reverse else -1) if lt(a, b) else (-1 if reverse else 1)
    return sorted(items, key=cmp_to_key(cmp))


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
                if lt(a, b):
                    return False, f"2-in-P ({a},{b}|{c},{d})"
            elif pc is not None and pc > j:
                if pd is None:
                    return False, f"3-in-P ({a},{b},{c}|{d})"
                elif pd > pc:
                    return False, f"4-in-P ({a},{b},{c},{d})"
    return True, None


def z3_safe_ext(U: List[int], lt: Callable[[int, int], bool], prefix: List[int], target: Optional[int] = None, timeout_ms: int = 10000):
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
            if lt(a, b):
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


def test_basics() -> None:
    print("=== 1. Alternating 2-adic order lt0 (1<0 at even k, 0<1 at odd k) ===")
    print("  lt0 on [-6..6]:    ", sort_by(range(-6, 7), lt0))
    print("  rev-lt0 on [-6..6]:", sort_by(range(-6, 7), lt0, reverse=True))
    # Verify self-similarity: 2x <_0 2y <=> x <_1 y <=> 2x+1 <_0 2y+1
    for x in range(-10, 11):
        for y in range(-10, 11):
            assert lt0(2 * x, 2 * y) == lt1(x, y)
            assert lt0(2 * x + 1, 2 * y + 1) == lt1(x, y)
            assert lt1(2 * x, 2 * y) == lt0(x, y)
            assert lt1(2 * x + 1, 2 * y + 1) == lt0(x, y)
    print("  Self-similarity (2x, 2x+1 swap lt0 <-> lt1): PASS")

    # Verify Lemma 1 on 50 random sets
    rng = random.Random(1)
    for _ in range(50):
        S = rng.sample(range(-30, 31), rng.randint(1, 15))
        ok, msg = check_safe(sort_by(S, lt0, reverse=True), lt0)
        assert ok, msg
        ok, msg = check_safe(sort_by(S, lt1, reverse=True), lt1)
        assert ok, msg
    print("  Lemma 1 on 50 random subsets (both lt0 and lt1): PASS")


def test_z3_extensions() -> None:
    print("\n=== 2. Z3 safe extensions under lt0 (alternating 2-adic) ===")
    # Test extending [0, -1] to cover target t=1, t=-2, t=2!
    for t in [1, -2, 2, -3, 3]:
        for M in [4, 6, 8, 10]:
            res, w = z3_safe_ext(list(range(-M, M + 1)), lt0, [0, -1], target=t, timeout_ms=8000)
            if res == "SAT":
                ok, msg = check_safe(w, lt0)
                print(f"  [0, -1] -> t={t:2d} (M={M}): SAT! len={len(w)}, w={w} (safe={ok})")
                assert ok
                break
        else:
            print(f"  [0, -1] -> t={t:2d}: none up to M=10")

    print("\n  Sequential safe extensions under lt0 starting from [] covering 0, 1, -1, 2, -2, 3, -3:")
    P: List[int] = []
    for t in [0, 1, -1, 2, -2, 3, -3]:
        if t in P:
            print(f"  target {t:2d}: already in P (len={len(P)})")
            continue
        found = False
        rad = max([abs(x) for x in P] + [abs(t), 2])
        for M in range(rad, rad + 10):
            res, w = z3_safe_ext(list(range(-M, M + 1)), lt0, P, target=t, timeout_ms=10000)
            if res == "SAT":
                ok, msg = check_safe(w, lt0)
                assert ok, msg
                new_part = w[len(P):]
                print(f"  target {t:2d} (M={M:2d}): len {len(P)} -> {len(w)}, added={new_part}")
                P = w
                found = True
                break
        if not found:
            print(f"  target {t:2d}: NOT FOUND up to M={rad+9}")
            break


def test_paired_reflection_symmetry() -> None:
    """Wait!! Look at the symmetry x -> 2e - x in Q = P O [e]!
    Wait: can we construct a recursive Extend(P, T) for lt0 that enforces
    the **stronger** invariant:
      Not only is P safe under lt0, we can extend P to cover T while keeping it
      closed under a prescribed single reflection?
    Wait: first check what a **reflection-closed** word looks like under lt0 / lt1!
    Suppose P is safe under lt0, and we want Q = P O [e] (with e even, e not in P)
    where O consists of new odd elements.
    Let's test in Z3: fix P = [0, 2] or [0, -1, 3, 2, ...] and test ALL possible
    structures of O when we force Q = P O [e] (all elements of O odd, followed by e).
    """
    print("\n=== 3. Testing Q = P O [e] (Ho-style single even e) under lt0 ===")
    # Check for safe P containing 0, -1, 1:
    P = sort_by([0, 1, -1], lt0, reverse=True)
    ok, _ = check_safe(P, lt0)
    print(f"  Start P = {P} (safe={ok})")
    for e in [2, -2, 4, -4]:
        for M in [6, 8, 10, 12]:
            U = list(range(-M, M + 1))
            s = z3.Solver()
            s.set("timeout", 6000)
            inP = {v: z3.Bool(f"in_{v}") for v in U}
            rk = {v: z3.Int(f"rk_{v}") for v in U}
            for v in U:
                s.add(z3.Implies(inP[v], z3.And(rk[v] >= 0, rk[v] < len(U))))
                s.add(z3.Implies(z3.Not(inP[v]), rk[v] == -1))
            for i in range(len(U)):
                for j in range(i + 1, len(U)):
                    s.add(z3.Implies(z3.And(inP[U[i]], inP[U[j]]), rk[U[i]] != rk[U[j]]))
            for idx, pv in enumerate(P):
                s.add(inP[pv], rk[pv] == idx)
            # All new elements except e must be ODD and strictly before e!
            s.add(inP[e])
            for v in U:
                if v not in P and v != e:
                    if v % 2 == 0:
                        s.add(z3.Not(inP[v]))
                    else:
                        s.add(z3.Implies(inP[v], rk[v] < rk[e]))
            Uset = set(U)
            for a in U:
                for b in U:
                    if a == b: continue
                    c, d = 2*b - a, 3*b - 2*a
                    ab = z3.And(inP[a], inP[b], rk[a] < rk[b])
                    in_c = inP[c] if c in Uset else z3.BoolVal(False)
                    in_d = inP[d] if d in Uset else z3.BoolVal(False)
                    if lt0(a, b):
                        s.add(z3.Implies(ab, z3.Or(in_c, in_d)))
                    if c in Uset:
                        abc = z3.And(ab, in_c, rk[b] < rk[c])
                        s.add(z3.Implies(abc, in_d))
                        if d in Uset:
                            s.add(z3.Not(z3.And(abc, in_d, rk[c] < rk[d])))
            if s.check() == z3.sat:
                m = s.model()
                w = sorted([v for v in U if z3.is_true(m.eval(inP[v]))], key=lambda v: m.eval(rk[v]).as_long())
                ok, _ = check_safe(w, lt0)
                print(f"  e={e:2d} (M={M:2d}): SAT! O={w[len(P):-1]} (safe={ok})")
                break
        else:
            print(f"  e={e:2d}: UNSAT up to M=12")


def test_reflection_in_ho_base() -> None:
    """WAIT A SECOND!
    Check if there is a **reflection-symmetric** safe extension procedure:
    Given a safe word P (under lt_p) and a finite target set T and a reflection center c in Z
    (involution rho(x) = c - x):
    Does there exist a safe extension Q = P W such that (Q \ P) is closed under rho,
    wait: for a, b in W, rho(a) and rho(b) are in W!
    Wait: can a finite word Q = P W have W closed under x -> c - x?
    Check if P = [0, 1, -1] (or any rev-lt0 word) works!
    """
    print("\n=== 4. Checking if lt0 admits rho-closed safe extensions Q = P W (W = rho(W)) ===")
    P = sort_by([0, 1, -1], lt0, reverse=True)
    # Try c = 2*e - 1 -> mapped to odd part! Wait: if e=2, rho(x) = 4 - x on odd ints.
    for e in [2, -2, 4, -4]:
        c = 2 * e
        U = list(range(-12, 13))
        P_odd = [x for x in P if x % 2 == 1]
        P_odd_rescaled = [(x - 1) // 2 for x in P_odd]
        # Under lt1, reflection on rescaled odds is z -> (e - 1) - z!
        c1 = e - 1
        # Check if rev-lt1 of any symmetric set S (S = c1 - S) is safe in lt1?
        # Already safe by Lemma 1!
        # WAIT: Check if P_odd_rescaled can be extended by W1 (with W1 = c1 - W1) safely under lt1!
        # For P_odd = [1, -1], P_odd_rescaled = [0, -1].
        # Try e = 2 -> c1 = 1 -> rho1(z) = 1 - z.
        # In lt1, let's check if for EVERY z, lt1(z, z') == lt1(c1-z, c1-z') or reversed!
        same = 0
        rev = 0
        for x in range(-10, 11):
            for y in range(x + 1, 11):
                if lt1(x, y) == lt1(c1 - x, c1 - y):
                    same += 1
                else:
                    rev += 1
        print(f"  e={e:2d}, c1={c1:2d}: rho1 on lt1: same={same}, rev={rev}")


def test_direct_recursive_alt() -> None:
    """WAIT: Check the simplest possible recursive test on lt0!
    Take P safe under lt0, e even not in P, such that P_even + [e] is safe under lt1.
    We want to find O (new odds) such that:
      (1) P_odd + O is safe under lt1 (after rescaling (x-1)/2),
      (2) O contains all required odd targets S_odd = {2e - b : b in P, odd} u {(3e-a)/2 : a in P_even, odd},
      (3) O is closed under rho(x) = 2e - x (up to P_odd)!
    Notice: since P_odd + O is safe under lt1, what if we ONLY require rho-symmetry on the
    **NEW** block O (i.e. put O as [x_1, ..., x_k, 2e-x_k, ..., 2e-x_1] or [x_1, 2e-x_1, ...])?
    WAIT: if c = 2e, check if placing `2e - x` right after `x` works when P_odd is empty:
    In fact, for ANY finite word `W = [x_1, x_2, ...]` with x in W => c-x in W,
    if P_odd is [0, -1] (say), check with Z3 if ANY rho-closed extension exists for
    P_odd = [0, -1], c1 = 1 (so e = 2), target = 0? No, target = 2!
    """
    print("\n=== 5. Z3 check: rho-closed safe extension of P1 (under lt1) with target t ===")
    for P1, c1, target in [
        ([0, -1], 1, 2),
        ([0, -1], -3, 2),
        ([-1, 0], 1, 2),
        ([0], 1, 2),
        ([0], -1, 2),
        ([0, 1, -1], 1, 2),
        ([0, 1, -1], 1, -2),
    ]:
        ok, _ = check_safe(P1, lt1)
        if not ok:
            print(f"  P1={P1} not safe under lt1, skip")
            continue
        for M in [6, 8, 10, 12]:
            U = list(range(-M, M + 1))
            s = z3.Solver()
            s.set("timeout", 6000)
            inP = {v: z3.Bool(f"in_{v}") for v in U}
            rk = {v: z3.Int(f"rk_{v}") for v in U}
            for v in U:
                s.add(z3.Implies(inP[v], z3.And(rk[v] >= 0, rk[v] < len(U))))
                s.add(z3.Implies(z3.Not(inP[v]), rk[v] == -1))
            for i in range(len(U)):
                for j in range(i + 1, len(U)):
                    s.add(z3.Implies(z3.And(inP[U[i]], inP[U[j]]), rk[U[i]] != rk[U[j]]))
            for idx, pv in enumerate(P1):
                s.add(inP[pv], rk[pv] == idx)
            s.add(inP[target])
            # Closure: for every v in U (inP[v]), c1 - v must be in P1 U O (i.e. inP[c1 - v])!
            Uset = set(U)
            for v in U:
                rv = c1 - v
                if rv in Uset:
                    s.add(z3.Implies(inP[v], inP[rv]))
                else:
                    s.add(z3.Not(inP[v]))
            for a in U:
                for b in U:
                    if a == b: continue
                    c, d = 2*b - a, 3*b - 2*a
                    ab = z3.And(inP[a], inP[b], rk[a] < rk[b])
                    in_c = inP[c] if c in Uset else z3.BoolVal(False)
                    in_d = inP[d] if d in Uset else z3.BoolVal(False)
                    if lt1(a, b):
                        s.add(z3.Implies(ab, z3.Or(in_c, in_d)))
                    if c in Uset:
                        abc = z3.And(ab, in_c, rk[b] < rk[c])
                        s.add(z3.Implies(abc, in_d))
                        if d in Uset:
                            s.add(z3.Not(z3.And(abc, in_d, rk[c] < rk[d])))
            if s.check() == z3.sat:
                m = s.model()
                w = sorted([v for v in U if z3.is_true(m.eval(inP[v]))], key=lambda v: m.eval(rk[v]).as_long())
                ok2, _ = check_safe(w, lt1)
                print(f"  P1={P1}, c1={c1}, t={target} (M={M}): SAT! len={len(w)}, O1={w[len(P1):]} (safe={ok2})")
                break
        else:
            print(f"  P1={P1}, c1={c1}, t={target}: UNSAT up to M=12")


if __name__ == "__main__":
    test_basics()
    test_z3_extensions()
    test_paired_reflection_symmetry()
    test_reflection_in_ho_base()
    test_direct_recursive_alt()
