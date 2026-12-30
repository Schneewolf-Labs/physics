#!/usr/bin/env python3
"""
Computational verification & falsification checks for Quantum Nonlocality
and Contextuality (Claims C1-C4).

Pure Python 3 stdlib (exact integer / Fraction arithmetic, zero floats):
  Part A (C1): Classical Bell-CHSH local hidden-variable bound (|S| <= 2).
  Part B (C2): Free *-algebra symbolic verification of Landau's identity and
               the integer-coefficient Tsirelson SOS identity:
                 2*(8 - S^2) = P_A^* P_A + P_B^* P_B + N^* N.
  Part C (C3): Exact 2-qubit Q[sqrt(2)] quantum witness saturating Tsirelson's
               bound (<Phi+|S|Phi+> = 2*sqrt(2), <S^2> = 8) and violating C1.
  Part D (C4): Peres-Mermin 3x3 Magic Square over Z[i] (2-qubit Pauli matrices)
               and Cabello-Esteban-Garcia-Alcaine 18-vector / 9-tetrad
               Kochen-Specker set in Z^4 (exact orthogonalities + uncolorability
               + 9-context minimality check).
"""

from __future__ import annotations

import itertools
import random
from fractions import Fraction
from typing import Dict, List, Tuple


# ---------------------------------------------------------------------------
# Part A: Classical Bell-CHSH Local Hidden-Variable Bound (C1)
# ---------------------------------------------------------------------------

def verify_chsh_classical() -> None:
    vals = []
    for a0, a1, b0, b1 in itertools.product((-1, 1), repeat=4):
        s = a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1
        assert s in (-2, 2), f"Unexpected deterministic CHSH value: {s}"
        assert s * s == 4
        vals.append(s)
    assert len(vals) == 16

    # Check exact rational convex combinations (LHV distributions)
    rng = random.Random(20261230)
    for _ in range(500):
        weights = [rng.randint(0, 100) for _ in range(16)]
        total = sum(weights)
        if total == 0:
            weights[0] = 1
            total = 1
        expect = Fraction(sum(w * v for w, v in zip(weights, vals)), total)
        assert -2 <= expect <= 2, f"LHV expectation out of bounds: {expect}"
    print("[Part A PASS] C1 Bell-CHSH classical LHV bound: all 16 deterministic strategies satisfy |S|=2; 500 exact LHV mixtures satisfy |E[S]|<=2.")


# ---------------------------------------------------------------------------
# Part B: Symbolic Free *-Algebra Verification of Landau & Tsirelson SOS (C2)
# ---------------------------------------------------------------------------

# Generators: 'A0', 'A1', 'B0', 'B1'
# Relations: A_i^2 = 1, B_j^2 = 1, A_i B_j = B_j A_i, and all self-adjoint.
# Canonical normal form of a word: (a_word, b_word), where:
#   a_word is a reduced alternating tuple of '0'/'1' (no adjacent equal chars),
#   b_word is a reduced alternating tuple of '0'/'1'.

Word = Tuple[str, str]
AlgElem = Dict[Word, int]


def reduce_word(w: str) -> str:
    stack: List[str] = []
    for ch in w:
        if stack and stack[-1] == ch:
            stack.pop()
        else:
            stack.append(ch)
    return "".join(stack)


def alg_clean(d: AlgElem) -> AlgElem:
    return {k: v for k, v in d.items() if v != 0}


def alg_add(x: AlgElem, y: AlgElem) -> AlgElem:
    out = dict(x)
    for k, v in y.items():
        out[k] = out.get(k, 0) + v
    return alg_clean(out)


def alg_sub(x: AlgElem, y: AlgElem) -> AlgElem:
    out = dict(x)
    for k, v in y.items():
        out[k] = out.get(k, 0) - v
    return alg_clean(out)


def alg_scale(c: int, x: AlgElem) -> AlgElem:
    if c == 0:
        return {}
    return {k: c * v for k, v in x.items()}


def alg_mul(x: AlgElem, y: AlgElem) -> AlgElem:
    out: AlgElem = {}
    for (ax, bx), vx in x.items():
        for (ay, by), vy in y.items():
            k = (reduce_word(ax + ay), reduce_word(bx + by))
            out[k] = out.get(k, 0) + vx * vy
    return alg_clean(out)


def alg_star(x: AlgElem) -> AlgElem:
    # (a_1...a_k b_1...b_m)^* = a_k...a_1 b_m...b_1 since A_i, B_j commute & are self-adjoint
    return {(a[::-1], b[::-1]): v for (a, b), v in x.items()}


def verify_tsirelson_sos() -> None:
    ONE: AlgElem = {("", ""): 1}
    A0: AlgElem = {("0", ""): 1}
    A1: AlgElem = {("1", ""): 1}
    B0: AlgElem = {("", "0"): 1}
    B1: AlgElem = {("", "1"): 1}

    S = alg_sub(
        alg_add(alg_add(alg_mul(A0, B0), alg_mul(A0, B1)), alg_mul(A1, B0)),
        alg_mul(A1, B1),
    )
    S2 = alg_mul(S, S)
    C = alg_sub(alg_mul(A0, A1), alg_mul(A1, A0))  # [A0, A1]
    D = alg_sub(alg_mul(B0, B1), alg_mul(B1, B0))  # [B0, B1]

    # 1. Landau's identity: S^2 = 4*1 - [A0, A1][B0, B1]
    landau_rhs = alg_sub(alg_scale(4, ONE), alg_mul(C, D))
    assert S2 == landau_rhs, f"Landau identity failed: {S2} != {landau_rhs}"

    # 2. Integer-coefficient Hermitian SOS identity:
    #    2*(8*1 - S^2) = P_A^* P_A + P_B^* P_B + N^* N
    PA = alg_add(alg_mul(A0, A1), alg_mul(A1, A0))
    PB = alg_add(alg_mul(B0, B1), alg_mul(B1, B0))
    N = alg_sub(C, D)

    assert alg_star(PA) == PA
    assert alg_star(PB) == PB
    assert alg_star(N) == alg_scale(-1, N)

    lhs = alg_scale(2, alg_sub(alg_scale(8, ONE), S2))
    rhs = alg_add(
        alg_add(alg_mul(alg_star(PA), PA), alg_mul(alg_star(PB), PB)),
        alg_mul(alg_star(N), N),
    )
    assert lhs == rhs, f"Tsirelson SOS identity failed:\n  lhs={lhs}\n  rhs={rhs}"

    # 3. Also check the shifted SOS form in Z[sqrt(2)] (cleared by multiplying by 2):
    #    4*sqrt(2) - 2*S ... wait: integer SOS already implies w(S)^2 <= w(S^2) <= 8!
    print("[Part B PASS] C2 Universal *-algebra identities verified symbolically: S^2 = 4 - [A0,A1][B0,B1] and 2(8 - S^2) = P_A^* P_A + P_B^* P_B + N^* N.")


# ---------------------------------------------------------------------------
# Part C: Exact Q[sqrt(2)] 2-Qubit Quantum Witness Saturating Tsirelson (C3)
# ---------------------------------------------------------------------------

class QSqrt2:
    """Exact element a + b*sqrt(2) in Q[sqrt(2)]."""
    __slots__ = ("a", "b")

    def __init__(self, a: Fraction | int, b: Fraction | int = 0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, o: QSqrt2) -> QSqrt2:
        return QSqrt2(self.a + o.a, self.b + o.b)

    def __sub__(self, o: QSqrt2) -> QSqrt2:
        return QSqrt2(self.a - o.a, self.b - o.b)

    def __neg__(self) -> QSqrt2:
        return QSqrt2(-self.a, -self.b)

    def __mul__(self, o: QSqrt2) -> QSqrt2:
        return QSqrt2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)

    def __eq__(self, o: object) -> bool:
        return isinstance(o, QSqrt2) and self.a == o.a and self.b == o.b

    def __repr__(self) -> str:
        return f"({self.a} + {self.b}*sqrt2)"


ZERO_Q2 = QSqrt2(0, 0)
ONE_Q2 = QSqrt2(1, 0)
INV_SQRT2 = QSqrt2(0, Fraction(1, 2))  # sqrt(2)/2


def mat_mul(A, B, zero):
    n = len(A)
    return [
        [sum((A[i][k] * B[k][j] for k in range(n)), zero) for j in range(n)]
        for i in range(n)
    ]


def mat_add(A, B):
    n = len(A)
    return [[A[i][j] + B[i][j] for j in range(n)] for i in range(n)]


def mat_sub(A, B):
    n = len(A)
    return [[A[i][j] - B[i][j] for j in range(n)] for i in range(n)]


def mat_transpose(A):
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def kron(A, B):
    out = []
    for rowA in A:
        for rowB in B:
            out.append([a * b for a in rowA for b in rowB])
    return out


def mat_vec(A, v, zero):
    return [sum((A[i][j] * v[j] for j in range(len(v))), zero) for i in range(len(A))]


def dot_real(u, v, zero):
    return sum((x * y for x, y in zip(u, v)), zero)


def verify_tsirelson_witness() -> None:
    I2 = [[ONE_Q2, ZERO_Q2], [ZERO_Q2, ONE_Q2]]
    Z2 = [[ONE_Q2, ZERO_Q2], [ZERO_Q2, -ONE_Q2]]
    X2 = [[ZERO_Q2, ONE_Q2], [ONE_Q2, ZERO_Q2]]
    I4 = kron(I2, I2)

    B0_single = [[INV_SQRT2, INV_SQRT2], [INV_SQRT2, -INV_SQRT2]]
    B1_single = [[INV_SQRT2, -INV_SQRT2], [-INV_SQRT2, -INV_SQRT2]]

    A0 = kron(Z2, I2)
    A1 = kron(X2, I2)
    B0 = kron(I2, B0_single)
    B1 = kron(I2, B1_single)

    for name, M in [("A0", A0), ("A1", A1), ("B0", B0), ("B1", B1)]:
        assert mat_transpose(M) == M, f"{name} not symmetric/Hermitian"
        assert mat_mul(M, M, ZERO_Q2) == I4, f"{name}^2 != I"

    for na, A in [("A0", A0), ("A1", A1)]:
        for nb, B in [("B0", B0), ("B1", B1)]:
            assert mat_mul(A, B, ZERO_Q2) == mat_mul(B, A, ZERO_Q2), f"[{na},{nb}] != 0"

    S = mat_sub(
        mat_add(mat_add(mat_mul(A0, B0, ZERO_Q2), mat_mul(A0, B1, ZERO_Q2)), mat_mul(A1, B0, ZERO_Q2)),
        mat_mul(A1, B1, ZERO_Q2),
    )
    phi_plus = [INV_SQRT2, ZERO_Q2, ZERO_Q2, INV_SQRT2]
    assert dot_real(phi_plus, phi_plus, ZERO_Q2) == ONE_Q2

    exp_S = dot_real(phi_plus, mat_vec(S, phi_plus, ZERO_Q2), ZERO_Q2)
    exp_S2 = dot_real(phi_plus, mat_vec(mat_mul(S, S, ZERO_Q2), phi_plus, ZERO_Q2), ZERO_Q2)
    assert exp_S == QSqrt2(0, 2), f"Expected 2*sqrt(2), got {exp_S}"
    assert exp_S * exp_S == QSqrt2(8, 0)
    assert exp_S2 == QSqrt2(8, 0)

    # Also verify all 3 SOS witnesses annihilate |Phi+>
    PA = mat_add(mat_mul(A0, A1, ZERO_Q2), mat_mul(A1, A0, ZERO_Q2))
    PB = mat_add(mat_mul(B0, B1, ZERO_Q2), mat_mul(B1, B0, ZERO_Q2))
    N = mat_sub(
        mat_sub(mat_mul(A0, A1, ZERO_Q2), mat_mul(A1, A0, ZERO_Q2)),
        mat_sub(mat_mul(B0, B1, ZERO_Q2), mat_mul(B1, B0, ZERO_Q2)),
    )
    zero_vec = [ZERO_Q2] * 4
    assert mat_vec(PA, phi_plus, ZERO_Q2) == zero_vec
    assert mat_vec(PB, phi_plus, ZERO_Q2) == zero_vec
    assert mat_vec(N, phi_plus, ZERO_Q2) == zero_vec

    print("[Part C PASS] C3 Exact Q[sqrt(2)] 2-qubit witness: Hermitian involutions commute across parties, <Phi+|S|Phi+> = 2*sqrt(2), <S^2> = 8, and all 3 SOS terms annihilate |Phi+>.")


# ---------------------------------------------------------------------------
# Part D1: Peres-Mermin Magic Square over Z[i] (C4a)
# ---------------------------------------------------------------------------

class Zi:
    """Gaussian integer a + b*i."""
    __slots__ = ("re", "im")

    def __init__(self, re: int, im: int = 0):
        self.re = re
        self.im = im

    def __add__(self, o: Zi) -> Zi:
        return Zi(self.re + o.re, self.im + o.im)

    def __sub__(self, o: Zi) -> Zi:
        return Zi(self.re - o.re, self.im - o.im)

    def __neg__(self) -> Zi:
        return Zi(-self.re, -self.im)

    def __mul__(self, o: Zi) -> Zi:
        return Zi(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def conj(self) -> Zi:
        return Zi(self.re, -self.im)

    def __eq__(self, o: object) -> bool:
        return isinstance(o, Zi) and self.re == o.re and self.im == o.im


ZERO_ZI = Zi(0, 0)
ONE_ZI = Zi(1, 0)
I_ZI = Zi(0, 1)


def mat_dagger_zi(A):
    n = len(A)
    return [[A[j][i].conj() for j in range(n)] for i in range(n)]


def verify_peres_mermin() -> None:
    I2 = [[ONE_ZI, ZERO_ZI], [ZERO_ZI, ONE_ZI]]
    X2 = [[ZERO_ZI, ONE_ZI], [ONE_ZI, ZERO_ZI]]
    Y2 = [[ZERO_ZI, -I_ZI], [I_ZI, ZERO_ZI]]
    Z2 = [[ONE_ZI, ZERO_ZI], [ZERO_ZI, -ONE_ZI]]
    I4 = kron(I2, I2)
    NEG_I4 = [[-x for x in row] for row in I4]

    grid = [
        [kron(X2, I2), kron(I2, X2), kron(X2, X2)],
        [kron(I2, Y2), kron(Y2, I2), kron(Y2, Y2)],
        [kron(X2, Y2), kron(Y2, X2), kron(Z2, Z2)],
    ]

    for r in range(3):
        for c in range(3):
            M = grid[r][c]
            assert mat_dagger_zi(M) == M, f"grid[{r}][{c}] not Hermitian"
            assert mat_mul(M, M, ZERO_ZI) == I4, f"grid[{r}][{c}]^2 != I4"

    # Rows: pairwise commuting, product = +I4
    for r in range(3):
        A, B, C = grid[r]
        for P, Q in [(A, B), (A, C), (B, C)]:
            assert mat_mul(P, Q, ZERO_ZI) == mat_mul(Q, P, ZERO_ZI)
        prod = mat_mul(mat_mul(A, B, ZERO_ZI), C, ZERO_ZI)
        assert prod == I4, f"Row {r} product != +I4"

    # Columns: pairwise commuting, col 0 & 1 product = +I4, col 2 product = -I4
    for c in range(3):
        A, B, C = grid[0][c], grid[1][c], grid[2][c]
        for P, Q in [(A, B), (A, C), (B, C)]:
            assert mat_mul(P, Q, ZERO_ZI) == mat_mul(Q, P, ZERO_ZI)
        prod = mat_mul(mat_mul(A, B, ZERO_ZI), C, ZERO_ZI)
        expected = NEG_I4 if c == 2 else I4
        assert prod == expected, f"Col {c} product mismatch"

    # Exhaustive check of all 2^9 = 512 noncontextual assignments v in {-1, +1}^9
    for assign in itertools.product((-1, 1), repeat=9):
        rows_ok = all(
            assign[3 * r] * assign[3 * r + 1] * assign[3 * r + 2] == 1
            for r in range(3)
        )
        cols_ok = (
            assign[0] * assign[3] * assign[6] == 1
            and assign[1] * assign[4] * assign[7] == 1
            and assign[2] * assign[5] * assign[8] == -1
        )
        assert not (rows_ok and cols_ok)

    print("[Part D1 PASS] C4a Peres-Mermin Magic Square: all 9 Z[i] 4x4 operators Hermitian involutions, contexts commute, products (+,+,+,+,+,-), 0/512 noncontextual assignments.")


# ---------------------------------------------------------------------------
# Part D2: Cabello-Esteban-Garcia-Alcaine 18-Vector KS Set in Z^4 (C4b)
# ---------------------------------------------------------------------------


def dot4(u: Tuple[int, int, int, int], v: Tuple[int, int, int, int]) -> int:
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2] + u[3] * v[3]


def verify_cabello_ks18() -> None:
    # Exact Cabello-Esteban-Garcia-Alcaine (1996, Phys. Lett. A 212, 183)
    # 18 rays in Z^4 forming 9 mutually orthogonal bases; each ray appears in exactly 2 bases.
    vecs: List[Tuple[int, int, int, int]] = [
        (0, 0, 0, 1),    # 0
        (0, 0, 1, 0),    # 1
        (1, 1, 0, 0),    # 2
        (1, -1, 0, 0),   # 3
        (0, 1, 0, 0),    # 4
        (1, 0, 1, 0),    # 5
        (1, 0, -1, 0),   # 6
        (1, -1, 1, -1),  # 7
        (1, -1, -1, 1),  # 8
        (0, 0, 1, 1),    # 9
        (1, 1, 1, 1),    # 10
        (0, 1, 0, -1),   # 11
        (1, 0, 0, 1),    # 12
        (1, 0, 0, -1),   # 13
        (0, 1, -1, 0),   # 14
        (1, 1, -1, 1),   # 15
        (1, 1, 1, -1),   # 16
        (-1, 1, 1, 1),   # 17
    ]
    tetrads: List[Tuple[int, int, int, int]] = [
        (0, 1, 2, 3),    # B0
        (0, 4, 5, 6),    # B1
        (7, 8, 2, 9),    # B2
        (7, 10, 6, 11),  # B3
        (1, 4, 12, 13),  # B4
        (8, 10, 13, 14), # B5
        (15, 16, 3, 9),  # B6
        (15, 17, 5, 11), # B7
        (16, 17, 12, 14),# B8
    ]

    # 1. All 18 vectors are nonzero and projectively distinct (no two are proportional)
    assert len(vecs) == 18
    for i, u in enumerate(vecs):
        assert dot4(u, u) > 0, f"Zero vector at {i}"
    for i in range(18):
        for j in range(i + 1, 18):
            u, v = vecs[i], vecs[j]
            # Not proportional iff Cauchy-Schwarz is strict: (u.v)^2 < (u.u)(v.v)
            assert dot4(u, v) ** 2 < dot4(u, u) * dot4(v, v), f"Proportional rays {i}, {j}"

    # 2. Every tetrad is pairwise mutually orthogonal (hence an orthogonal basis of R^4)
    counts = [0] * 18
    for bi, tet in enumerate(tetrads):
        assert len(set(tet)) == 4
        for idx in tet:
            counts[idx] += 1
        for x, y in itertools.combinations(tet, 2):
            assert dot4(vecs[x], vecs[y]) == 0, f"Non-orthogonal pair ({x},{y}) in basis {bi}: {vecs[x]} . {vecs[y]}"

    # 3. Every ray appears in EXACTLY 2 tetrads (double-counting parity obstruction: 2*sum = 9!)
    assert counts == [2] * 18, f"Expected all degrees 2, got {counts}"

    # 4. Exhaustive verification that NO 0/1 coloring exists (all 2^18 = 262,144 assignments)
    #    AND that removing ANY single tetrad makes the remaining 8 tetrads colorable (minimality)!
    def is_colorable(active_tetrads: List[Tuple[int, int, int, int]]) -> bool:
        # Backtracking solver
        assign: Dict[int, int] = {}

        def bt(ti: int) -> bool:
            if ti == len(active_tetrads):
                return True
            tet = active_tetrads[ti]
            for winner in tet:
                ok = True
                added = []
                for v in tet:
                    val = 1 if v == winner else 0
                    if v in assign:
                        if assign[v] != val:
                            ok = False
                            break
                    else:
                        assign[v] = val
                        added.append(v)
                if ok and bt(ti + 1):
                    return True
                for v in added:
                    del assign[v]
            return False

        return bt(0)

    assert not is_colorable(tetrads), "Cabello 18-vector KS set unexpectedly colorable!"
    for drop in range(9):
        sub = [t for i, t in enumerate(tetrads) if i != drop]
        assert is_colorable(sub), f"Subset dropping basis {drop} still uncolorable (not minimal)"

    print("[Part D2 PASS] C4b Cabello 18-vector / 9-tetrad KS set in Z^4: 18 distinct rays, 9 exact orthogonal bases, every ray in 2 bases (parity 2k=9), uncolorable & 9-basis minimal.")


def main() -> None:
    verify_chsh_classical()
    verify_tsirelson_sos()
    verify_tsirelson_witness()
    verify_peres_mermin()
    verify_cabello_ks18()
    print("ALL COMPUTATIONAL CHECKS PASSED.")


if __name__ == "__main__":
    main()
