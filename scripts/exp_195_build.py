"""Test building a safe + reflection-closed extension Q = P O [e] under lt0/lt1,
and check whether iteratively fixing violations terminates or blows up!
Also test: given ANY safe P under lt0, is there a deterministic recursive
Extend_Z(P, T) that terminates?
"""

from __future__ import annotations
from functools import cmp_to_key
from typing import Callable, Iterable, List, Optional, Sequence, Set, Tuple
import z3


def make_sigma_order(parity_first_bit: int) -> Callable[[int, int], bool]:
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


lt0 = make_sigma_order(0)  # sigma = (1,0,1,0,...), odd < even
lt1 = make_sigma_order(1)  # sigma = (0,1,0,1,...), even < odd


def sort_by(items: Iterable[int], lt: Callable[[int, int], bool], reverse: bool = False) -> List[int]:
    def cmp(a: int, b: int) -> int:
        if a == b:
            return 0
        return (1 if reverse else -1) if lt(a, b) else (-1 if reverse else 1)
    return sorted(items, key=cmp_to_key(cmp))


def find_violation(word: Sequence[int], lt: Callable[[int, int], bool]) -> Optional[Tuple[str, Tuple[int, ...]]]:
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
                    return "2", (a, b, c, d)
            elif pc is not None and pc > j:
                if pd is None:
                    return "3", (a, b, c, d)
                elif pd > pc:
                    return "4", (a, b, c, d)
    return None


def test_closure_growth() -> None:
    print("=== 1. Iterative reflection-closed safe extension of P1=[-1, 0], c1=1, T={1, 2} under lt1 ===")
    # Start with P1 = [-1, 0], W = {1, 2}, always keep W closed under rho(z) = 1 - z (mod P1)
    # Order W in reverse lt1!
    P1 = [-1, 0]
    c1 = 1
    Pset = set(P1)
    W: Set[int] = {1, 2}
    # Close W under rho
    for x in list(W):
        if c1 - x not in Pset:
            W.add(c1 - x)

    for step in range(40):
        word = P1 + sort_by(W, lt1, reverse=True)
        viol = find_violation(word, lt1)
        if viol is None:
            print(f"  SUCCESS at step {step}! |W|={len(W)}, W={sort_by(W, lt1, reverse=True)}")
            break
        kind, tup = viol
        a, b, c, d = tup
        if kind == "2":
            # Add c (or d!) to W, plus its reflection!
            # Try adding c
            new_elts = [c]
        elif kind == "3":
            new_elts = [d]
        else:
            print(f"  4-in-P violation {tup} at step {step}!")
            break
        for x in new_elts:
            if x not in Pset:
                W.add(x)
            if c1 - x not in Pset:
                W.add(c1 - x)
        if step < 12 or step % 10 == 0:
            print(f"  step {step:2d}: |W|={len(W):3d}, max|W|={max(abs(x) for x in W):6d}, viol=({kind}, {tup})")
    else:
        print(f"  Did not stop in 40 steps: |W|={len(W)}, max|W|={max(abs(x) for x in W)}")


def test_insert_at_front_no_ref() -> None:
    print("\n=== 2. Iterative safe extension (NO reflection) of P=[0, -1], T={2} under lt0 ===")
    P = [0, -1]
    Pset = set(P)
    W: Set[int] = {2}
    for step in range(30):
        word = P + sort_by(W, lt0, reverse=True)
        viol = find_violation(word, lt0)
        if viol is None:
            print(f"  SUCCESS at step {step}! len={len(word)}, word={word}")
            break
        kind, (a, b, c, d) = viol
        if kind == "2":
            W.add(c)
        elif kind == "3":
            W.add(d)
        else:
            print(f"  4-in-P {a,b,c,d} at step {step}!")
            break
        if step < 15:
            print(f"  step {step:2d}: |W|={len(W):3d}, max|W|={max(abs(x) for x in W):6d}, viol=({kind}, {(a,b,c,d)})")


def test_ho_on_Z_with_sigma() -> None:
    """Test Ho's EXACT algorithm on Z with lt0/lt1, EXCEPT using a bounded odd range
    derived from P and E! Wait: specifically check `P_0 = evens/2`, `P_1 = (odds-1)/2`,
    and ONLY use |E| = 1 (no reflection yet, then with reflection)!
    """
    print("\n=== 3. Checking why [0, -1] -> t=2 was UNSAT in M<=10 under lt0 ===")
    # Check with rev-lt0 greedy adding `c` when (a, b | c, d) triggers:
    # Start with P = [0, -1], W = {2}.
    # In P=[0, -1], if 2 is placed after -1, what are the forced pairs?
    #   (0, 2): 0 <_0 2! (0=...000, 2=...010, k=1 odd, 0 < 1 -> TRUE!) -> need 4 or 6!
    #   (-1, 2): 2 <_0 -1 (k=0 even, 1 < 0 -> odd < even -> -1 < 2 -> TRUE!!) -> need 5 or 8!
    # Wait: if we add 4 (or 6) AND 5 (or 8), 5 triggers (-1, 5) -> let's see!
    print("  Check lt0(0, 2):", lt0(0, 2), "  lt0(-1, 2):", lt0(-1, 2))
    print("  Try adding d instead of c!")
    for name, pick in [("always c", 0), ("always d", 1), ("smaller |.|", 2)]:
        P = [0, -1]
        W: Set[int] = {2}
        for step in range(40):
            word = P + sort_by(W, lt0, reverse=True)
            viol = find_violation(word, lt0)
            if viol is None:
                print(f"  [{name}] SUCCESS at step {step}! |W|={len(W)}, max|W|={max(abs(x) for x in W)}, W_head={sort_by(W, lt0, reverse=True)[:10]}")
                break
            kind, (a, b, c, d) = viol
            if kind == "2":
                if pick == 0:
                    W.add(c)
                elif pick == 1:
                    W.add(d)
                else:
                    W.add(c if abs(c) <= abs(d) else d)
            elif kind == "3":
                W.add(d)
            else:
                print(f"  [{name}] 4-in-P {(a,b,c,d)} at step {step}")
                break
        else:
            print(f"  [{name}] did not finish in 40 steps: |W|={len(W)}, max|W|={max(abs(x) for x in W)}")


def test_recursive_extend_Z_with_sigma() -> None:
    """HOLD EVERYTHING!
    Check what happens if we simply run Ho's algorithm on (Z, lt0) with:
      - T_1 = {(t-1)/2 : t in T odd}
              U {(2e - b - 1)/2 : e in E, b in P, b odd}
              U {((3e - a)/2 - 1)/2 : e in E, a in P_even, (3e-a)/2 odd}
      - AND iterate adding `2e - x` (Wait: what about |E|=1 and fixing the reflection?)
    First: check whether `P = [0, -1, 1]` -> `e = 2` has ANY safe extension `P + O + [2]`
    with `len(O) <= 30` (using Z3 on a fixed candidate pool built by expanding under `rho` and `lt1`!)
    """
    print("\n=== 4. Test adding single element to lt0: check 2-in-P traps for lt0! ===")
    # WAIT: For lt0, is there ANY pair (a, b) with a in P that traps Q = P W?!
    # Check: P = [0, -1].
    # Any x in W has 0 <_0 x <=> v_2(x) is ODD!
    # Any x in W has -1 <_0 x <=> v_2(x + 1) is EVEN!
    # WAIT: if x in W has v_2(x) odd AND v_2(x+1) even -> wait: x is EVEN, so x+1 is ODD, so v_2(x+1) = 0 (EVEN)!!
    # So FOR EVERY EVEN x in W: BOTH 0 <_0 x (if v_2(x) odd) AND -1 <_0 x (ALWAYS!!)!
    # If x is the largest positive even integer in W:
    #   (-1, x) forces 2x + 1 in W (odd) OR 3x + 2 in W (even, > x)!
    # If we put 2x + 1 in W: what about (-1, 2x+1)?
    #   (2x + 1) + 1 = 2(x + 1), v_2 = 1 (odd!) -> so 2x+1 <_0 -1 (DOES NOT trigger -1 again!!)!
    #   What about (0, 2x+1)? 2x+1 is odd -> 2x+1 <_0 0 (DOES NOT trigger 0 again!!)!
    #   What about (x, 2x+1)? x is even, 2x+1 is odd -> 2x+1 <_0 x (SAFE!!)!
    #   What about (2x+1, x) (putting 2x+1 BEFORE x!)?
    #     2x+1 <_0 x -> triggers 2x - (2x+1) = -1 (ALREADY IN P!!) -> SAFE!!
    # OH!! OH!! OH!! OH!!
    # STOP! TEST `W = [5, 2]` WITH `P = [0, -1]`!!
    for cand in [
        [0, -1, 5, 2],
        [0, -1, 6, 5, 2],
        [0, -1, 13, 5, 2],
        [0, -1, 5, 4, 2],
        [0, -1, 5, 1, 2],
        [0, -1, 4, 5, 2],
        [0, -1, 1, 5, 2],
        [0, -1, 4, 5, 2],
        [0, -1, 4, 2, 5],
        [0, -1, 1, 4, 5, 2],
    ]:
        v = find_violation(cand, lt0)
        print(f"  {str(cand):26s} -> violation = {v}")

    # OH!! Look at `[0, -1, 5, 4, 2]` and `[0, -1, 4, 5, 2]`!!
    # In `[0, -1, 4, 5, 2]`: check what `4` triggers: `(-1, 4)` -> `9` or `14`!
    # Look at `[0, -1, 5, 2]`: ONLY violation is `(0, 2 | 4, 6)`!
    # Instead of adding `4`, what about **`6`**, NO, `(-1, 4)` triggers `9` -> `(0, 4)` is SAFE (since `v_2(4) = 2` is even, so `4 <_0 0`!)
    # Check `[0, -1, 9, 4, 5, 2]`!!
    print("\n  WHOA! Testing [0, -1, 9, 4, 5, 2] and checking its violation:")
    w = [0, -1, 9, 4, 5, 2]
    print(f"  {w} -> {find_violation(w, lt0)}")
    # Wait: (9, 5) has 9 = 1001, 5 = 0101, bit 2: 0 < 1, bit 3: 1 vs 0 -> k=2 (even), 1 < 0 -> 5 < 9!
    # So put 5 before 9: [0, -1, 5, 9, 4, 2]? Wait:
    for w in [
        [0, -1, 5, 9, 4, 2],
        [0, -1, 9, 5, 4, 2],
        [0, -1, 4, 9, 5, 2],
        [0, -1, 13, 9, 5, 4, 2],
        [0, -1, 1, 9, 4, 5, 2],
    ]:
        print(f"  {str(w):28s} -> {find_violation(w, lt0)}")

    # OH!! **PUT `9, 5, 4, 2` WITH `4` BEFORE `5`? NO, `4` IS EVEN, `5` IS ODD!**
    # **CHECK `(-1, 2)` -> `5` AND `(0, 2)` -> `4`!!**
    # Try greedy BFS / beam search fixing violations by placing `c` RIGHT BEFORE `b` (anywhere in W)
    # under `lt0`, starting from `P = [0, -1]` and `t = 2`!
    print("\n  BFS/DFS test: P=[0, -1], add t=2, fixing by inserting c (or d) into rev-lt0:")
    W = [2]
    # Note: in `[0, -1, 9, 4, 5, 2]`, `9` came from `(-1, 4)`, and `4` came from `(0, 2)`!
    # Put `9, 5, 4, 2`! Look at ALL violations of `P + [9, 5, 4, 2]`:
    #   (9, 4) -> (-1, -6)? No, 9 odd, 4 even -> 9 <_0 4! -> c = 2*4 - 9 = -1 (ALREADY IN P!!)
    #   (9, 5) -> 1, -3? Wait: `lt0(9, 5)` is False (`5 <_0 9`)!
    #   (5, 4) -> c = 3? No, `5 <_0 4` -> c = 3, d = 2 (d=2 IS IN W!!)!
    #   (9, 2) -> c = -5, d = -12 -> `9 <_0 2` -> need -5 or -12!!
    # OH!! `(9, 2)` triggered `-5` (which is `2*2 - 9`!!)!
    # SO PUT `2` FIRST, wait no, put `-5` in W, and `-5` IS `2*2 - 9`, the reflection of `9` across `2`!
    # Let's run a recursive check closing `W` with `c = 2*2 - x`!
    P = [0, -1]
    W = {2}
    # Always close under `2e - x` when `x` is odd (here `e = 2`), AND fix `(0, 2)` with `4`, `(-1, 4)` with `9`!
    # Wait: `(-1, 2)` -> `5`! Notice `2*2 - 5 = -1` (in P!).
    # `(-1, 4)` -> `9`! Notice `2*2 - 9 = -5`!
    # Now check `[-1, -5, 9, 5, 4, 2]` — wait: **`-5` IS `2*2 - 9`**, AND `(-1, -5)` -> **`-9`**, wait!
    # Run the loop with `c` (and NOT `d` or WITH `d`)!
    for strategy in ["add_c_only", "add_d_only", "add_min_abs"]:
        W = {2}
        for step in range(30):
            word = [0, -1] + sort_by(W, lt0, reverse=True)
            v = find_violation(word, lt0)
            if v is None:
                print(f"  [{strategy}] **SOLVED** at step {step}! |W|={len(W)}, W={sort_by(W, lt0, reverse=True)}")
                break
            kind, (a, b, c, d) = v
            if kind == "2":
                pick = c if strategy == "add_c_only" else (d if strategy == "add_d_only" else (c if abs(c) < abs(d) else d))
                W.add(pick)
            elif kind == "3":
                W.add(d)
            else:
                print(f"  [{strategy}] 4-in-P {(a,b,c,d)} step {step}")
                break
        else:
            print(f"  [{strategy}] step 30: |W|={len(W)}, max={max(abs(x) for x in W)}")


def test_branch_and_bound_safe_ext() -> None:
    """For P = [0, -1] and target t = 2 under lt0, use Z3 with a larger M
    but restricting to small |W| (cardinality <= K) so it solves fast!
    """
    print("\n=== 5. Searching small-size safe extension of [0, -1] containing 2 under lt0 ===")
    # Also test: what if we use a DIFFERENT alternating pattern, e.g.,
    # `0` and `-1` in reverse-lt0: what is the MINIMUM size safe word extending [0, -1] to cover 2?
    # Test recursive backtracking! At each step, take current word `P + sort_by(W, lt0, reverse=True)`.
    # If there is a 2-in-P violation (a, b | c, d), branch on adding c OR adding d!
    # If there is a 3-in-P violation (a, b, c | d), MUST add d!
    # If there is a 4-in-P violation, FAIL (prune)!
    def solve_rev_ext(P: List[int], init_W: Set[int], max_W: int, lt: Callable[[int, int], bool], max_nodes: int = 20000):
        Pset = set(P)
        nodes = [0]
        from collections import deque
        # Iterative deepening on |W|!
        for cap in range(len(init_W), max_W + 1):
            seen = set()
            def dfs(W: frozenset) -> Optional[List[int]]:
                nodes[0] += 1
                if nodes[0] > max_nodes:
                    return None
                if W in seen:
                    return None
                seen.add(W)
                word = P + sort_by(W, lt, reverse=True)
                v = find_violation(word, lt)
                if v is None:
                    return word
                kind, (a, b, c, d) = v
                if kind == "4":
                    return None
                if len(W) >= cap:
                    return None
                if kind == "3":
                    if d in Pset:
                        return None
                    return dfs(W | {d})
                # kind == "2": branch on c or d
                # Try smallest |.| first
                opts = sorted([c, d], key=abs)
                for x in opts:
                    if x not in Pset:
                        res = dfs(W | {x})
                        if res is not None:
                            return res
                return None
            ans = dfs(frozenset(init_W))
            if ans is not None:
                return ans, nodes[0]
            if nodes[0] > max_nodes:
                return None, nodes[0]
        return None, nodes[0]

    ans, n = solve_rev_ext([0, -1], {2}, 15, lt0, max_nodes=30000)
    print(f"  [0, -1] + rev-lt0(W) with 2 in W: ans={ans} (nodes={n})")
    ans, n = solve_rev_ext([0, -1], {-2}, 15, lt0, max_nodes=30000)
    print(f"  [0, -1] + rev-lt0(W) with -2 in W: ans={ans} (nodes={n})")
    ans, n = solve_rev_ext([0, -1], {1}, 10, lt0, max_nodes=10000)
    print(f"  [0, -1] + rev-lt0(W) with 1 in W: ans={ans} (nodes={n})")


if __name__ == "__main__":
    test_closure_growth()
    test_insert_at_front_no_ref()
    test_ho_on_Z_with_sigma()
    test_recursive_extend_Z_with_sigma()
    test_branch_and_bound_safe_ext()
