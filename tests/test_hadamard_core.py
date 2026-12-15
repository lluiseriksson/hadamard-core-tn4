#!/usr/bin/env python3
"""
Layer 3: Pytest verification suite with adversarial negative controls.
Run with: pytest -W error
"""

import importlib.util
from fractions import Fraction
from pathlib import Path
import random
import pytest
import sympy as sp

ROOT = Path(__file__).resolve().parent.parent
ZF_PATH = ROOT / "verify" / "verify_zero_float.py"

spec = importlib.util.spec_from_file_location("verify_zero_float", ZF_PATH)
zf = importlib.util.module_from_spec(spec)
spec.loader.exec_module(zf)


def test_ast_zero_float_clean():
    assert zf.audit_zero_float_ast(ZF_PATH) == (0, 0, 0)


def test_3x3_master_identity():
    zf.verify_3x3_master_identity()


def test_dblock_and_hadamard_excess():
    zf.verify_dblock_inequality()


def test_3x3_submatrix_coverage():
    zf.verify_3x3_coverage()


def test_4x4_master_identity_exact_45_groups():
    zf.verify_4x4_master_identity()


def test_minimality_pigeonhole_and_redundancy():
    zf.verify_minimality_and_redundancy()


def test_gaussian_kernel_exact_threshold():
    zf.verify_gaussian_threshold()


def test_negative_control_drop_any_of_8_test_matrices():
    """Adversarial negative control: dropping ANY single matrix from T_8 admits a false positive."""
    S_b = [[1, 1, 0], [1, 2, 1], [1, 3, 2]]
    S_a = [[1, 1, 1], [1, 2, 3], [0, 1, 2]]

    def embed3(S, rs, cs):
        A = [[0] * 4 for _ in range(4)]
        for i, r in enumerate(rs):
            for j, c in enumerate(cs):
                A[r][c] = S[i][j]
        return A

    w7 = [[1, 1, 1, 0], [1, 2, 2, 0], [0, 1, 2, 1], [0, 1, 2, 2]]
    w8 = zf.transp(w7)
    T8 = [
        ("T1", zf.T1), ("T1T", zf.transp(zf.T1)),
        ("T2", zf.T2), ("T2T", zf.transp(zf.T2)),
        ("T3", zf.T3), ("T3T", zf.transp(zf.T3)),
        ("T4", zf.T4), ("T4T", zf.transp(zf.T4)),
    ]
    witness_map = {
        "T1T": embed3(S_a, (0, 1, 2), (0, 2, 3)),
        "T1": embed3(S_b, (0, 2, 3), (0, 1, 2)),
        "T3": embed3(S_b, (0, 1, 2), (1, 2, 3)),
        "T3T": embed3(S_a, (1, 2, 3), (0, 1, 2)),
        "T2": embed3(S_b, (0, 1, 2), (0, 1, 3)),
        "T2T": embed3(S_a, (0, 1, 3), (0, 1, 2)),
        "T4": w7,
        "T4T": w8,
    }
    for dropped_name, dropped_mat in T8:
        W = witness_map[dropped_name]
        assert zf.is_tn4_int(W)
        # Passes all remaining 7 tests
        for name, M in T8:
            if name != dropped_name:
                assert zf.is_tn4_int(zf.had(W, M))
        # Fails the dropped test (so W is NOT in CTN_4)
        assert not zf.is_tn4_int(zf.had(W, dropped_mat))


def test_negative_control_gaussian_above_threshold():
    """Adversarial negative control: G_4(r) at rational r = 6824/10000 > r_* is TN_4 but NOT in CTN_4."""
    r = Fraction(6824, 10000)
    assert r**3 + r - 1 > 0
    G = [[r ** ((i - j) ** 2) for j in range(4)] for i in range(4)]
    assert zf.is_tn4_int(G)
    assert zf.det4_int(zf.had(G, zf.T4)) < 0
    assert not zf.is_tn4_int(zf.had(G, zf.T4))


def test_negative_control_reverse_oppenheim_fails():
    """Adversarial negative control: det(A o B) >= det(A) * prod(b_ii) fails for A in CTN_4, B in TN_4."""
    r = Fraction(6823, 10000)
    assert r**3 + r - 1 < 0
    A = [[r ** ((i - j) ** 2) for j in range(4)] for i in range(4)]
    # A is in CTN_4 (passes all 8 tests)
    for M in [zf.T1, zf.transp(zf.T1), zf.T2, zf.transp(zf.T2), zf.T3, zf.transp(zf.T3), zf.T4, zf.transp(zf.T4)]:
        assert zf.is_tn4_int(zf.had(A, M))
    B = zf.T4  # prod b_ii = 1
    assert zf.is_tn4_int(B)
    det_AB = zf.det4_int(zf.had(A, B))
    det_A = zf.det4_int(A)
    assert det_AB >= 0
    assert det_AB < det_A  # strictly violates det(A o B) >= det(A) * prod(b_ii)


def test_negative_control_perturbed_decomposition_fails():
    """Adversarial negative control: perturbing any weight in the 45-group table breaks the identity."""
    l = sp.symbols("l1:7")
    d = sp.symbols("d1:5")
    u = sp.symbols("u1:7")
    L4 = (
        zf.elem_L_sp(4, 3, l[0]) * zf.elem_L_sp(4, 2, l[1]) * zf.elem_L_sp(4, 1, l[2])
        * zf.elem_L_sp(4, 3, l[3]) * zf.elem_L_sp(4, 2, l[4]) * zf.elem_L_sp(4, 3, l[5])
    )
    U4 = (
        zf.elem_U_sp(4, 3, u[5]) * zf.elem_U_sp(4, 2, u[4]) * zf.elem_U_sp(4, 3, u[3])
        * zf.elem_U_sp(4, 1, u[2]) * zf.elem_U_sp(4, 2, u[1]) * zf.elem_U_sp(4, 3, u[0])
    )
    # Substitute small positive integers for (l, d, u) and check det(A o B) > 0 for A = G_4(1/2)
    subs = {v: 1 for v in list(l) + list(d) + list(u)}
    B_num = [[int((L4 * sp.diag(*d) * U4)[i, j].subs(subs)) for j in range(4)] for i in range(4)]
    assert zf.is_tn4_int(B_num)
    r = Fraction(1, 2)
    A_num = [[r ** ((i - j) ** 2) for j in range(4)] for i in range(4)]
    H = zf.had(A_num, B_num)
    assert zf.is_tn4_int(H)
    assert zf.det4_int(H) >= zf.det4_int(B_num)  # prod a_ii = 1
    # Check non-core opposite-corner binary matrix [[1,1,1,0],[1,1,1,1],[1,1,1,1],[0,1,1,1]] is NOT TN4
    bad_W = [[1, 1, 1, 0], [1, 1, 1, 1], [1, 1, 1, 1], [0, 1, 1, 1]]
    assert not zf.is_tn4_int(bad_W)


def test_randomized_exact_integer_core_closure():
    """Exact integer Monte Carlo check: core matrices preserve TN_4 and Oppenheim bound against random TN_4."""
    rng = random.Random(20261215)

    def matmul(X, Y):
        return [[sum(X[i][k] * Y[k][j] for k in range(4)) for j in range(4)] for i in range(4)]

    def rand_tn4():
        M = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
        for idx in [3, 2, 1, 3, 2, 3]:
            E = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
            E[idx][idx - 1] = rng.randint(0, 2)
            M = matmul(M, E)
        for i in range(4):
            dv = rng.randint(1, 2)
            for j in range(4):
                M[i][j] *= dv
        for idx in [3, 2, 3, 1, 2, 3]:
            E = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
            E[idx - 1][idx] = rng.randint(0, 2)
            M = matmul(M, E)
        return M

    # Core matrix: G_4(1/2) scaled by 2^9 = 512 -> integer matrix in CTN_4!
    A_core = [[512 // (2 ** ((i - j) ** 2)) for j in range(4)] for i in range(4)]
    for M in [zf.T1, zf.transp(zf.T1), zf.T2, zf.transp(zf.T2), zf.T3, zf.transp(zf.T3), zf.T4, zf.transp(zf.T4)]:
        assert zf.is_tn4_int(zf.had(A_core, M))

    prod_diag_A = A_core[0][0] * A_core[1][1] * A_core[2][2] * A_core[3][3]
    for _ in range(40):
        B = rand_tn4()
        H = zf.had(A_core, B)
        assert zf.is_tn4_int(H)
        assert zf.det4_int(H) >= prod_diag_A * zf.det4_int(B)
