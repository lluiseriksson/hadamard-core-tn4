#!/usr/bin/env python3
"""
Layer 1: Exact Zero-Float Verification of the 4x4 Hadamard Core Characterization
and Minimal Eight-Matrix Test Set (Crans-Fallat-Johnson 2001, Section 6).

AST Discipline: ZERO float literals, ZERO float() calls, ZERO numpy/scipy/mpmath.
Every computation is performed over Z, Q (fractions.Fraction), and exact Z-polynomials (SymPy).
"""

import ast
import itertools
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

import sympy as sp

FORBIDDEN_IMPORTS = {"numpy", "scipy", "mpmath", "math", "cmath", "decimal", "statistics"}
FORBIDDEN_CALLS = {"float", "complex"}


def audit_zero_float_ast(filepath: Path) -> tuple[int, int, int]:
    tree = ast.parse(filepath.read_text(encoding="utf-8"))
    float_lits = 0
    bad_imports = 0
    bad_calls = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_IMPORTS:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in FORBIDDEN_IMPORTS:
                bad_imports += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                bad_calls += 1
    return (float_lits, bad_imports, bad_calls)


C2_3 = [(0, 1), (0, 2), (1, 2)]
C2_4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
C3_4 = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]

W3 = [[1, 1, 0], [1, 1, 1], [1, 1, 1]]
W3T = [[1, 1, 1], [1, 1, 1], [0, 1, 1]]

T1 = [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [0, 1, 1, 1]]
T2 = [[1, 1, 1, 1], [1, 1, 1, 1], [0, 1, 1, 1], [0, 0, 1, 1]]
T3 = [[1, 1, 1, 1], [1, 1, 1, 1], [0, 0, 1, 1], [0, 0, 1, 1]]
T4 = [[1, 1, 0, 0], [1, 1, 1, 1], [1, 1, 1, 1], [0, 0, 1, 1]]

V_COL = [[1, 1, 1, 1], [1, 1, 1, 1], [0, 1, 1, 1], [0, 1, 1, 1]]
V_ROW = [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [0, 0, 1, 1]]


def transp(M):
    n = len(M)
    return [[M[r][c] for r in range(n)] for c in range(n)]


def had(A, B):
    n = len(A)
    return [[A[i][j] * B[i][j] for j in range(n)] for i in range(n)]


def det3_int(m):
    return (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    )


def det4_int(M):
    m0, m1, m2, m3 = M
    return (
        m0[0] * det3_int([[m1[1], m1[2], m1[3]], [m2[1], m2[2], m2[3]], [m3[1], m3[2], m3[3]]])
        - m0[1] * det3_int([[m1[0], m1[2], m1[3]], [m2[0], m2[2], m2[3]], [m3[0], m3[2], m3[3]]])
        + m0[2] * det3_int([[m1[0], m1[1], m1[3]], [m2[0], m2[1], m2[3]], [m3[0], m3[1], m3[3]]])
        - m0[3] * det3_int([[m1[0], m1[1], m1[2]], [m2[0], m2[1], m2[2]], [m3[0], m3[1], m3[2]]])
    )


def is_tn3_int(M):
    for r in range(3):
        for c in range(3):
            if M[r][c] < 0:
                return False
    if det3_int(M) < 0:
        return False
    for r0, r1 in C2_3:
        for c0, c1 in C2_3:
            if M[r0][c0] * M[r1][c1] - M[r0][c1] * M[r1][c0] < 0:
                return False
    return True


def is_tn4_int(M):
    for r in range(4):
        for c in range(4):
            if M[r][c] < 0:
                return False
    if det4_int(M) < 0:
        return False
    for r0, r1, r2 in C3_4:
        for c0, c1, c2 in C3_4:
            sub = [
                [M[r0][c0], M[r0][c1], M[r0][c2]],
                [M[r1][c0], M[r1][c1], M[r1][c2]],
                [M[r2][c0], M[r2][c1], M[r2][c2]],
            ]
            if det3_int(sub) < 0:
                return False
    for r0, r1 in C2_4:
        for c0, c1 in C2_4:
            if M[r0][c0] * M[r1][c1] - M[r0][c1] * M[r1][c0] < 0:
                return False
    return True


def elem_L_sp(n, i, x):
    M = sp.eye(n)
    M[i, i - 1] = x
    return M


def elem_U_sp(n, i, x):
    M = sp.eye(n)
    M[i - 1, i] = x
    return M


CANONICAL_45_DECOMPOSITION = [
    (1, 17, [(1, 'M12_12*M34_34')]),
    (2, 16, [(1, 'a11*D234_234')]),
    (3, 13, [(1, 'a11*a44*M23_23')]),
    (4, 9, [(1, 'a11*D234_234_W3T')]),
    (5, 9, [(1, 'a11*D234_234_W3')]),
    (6, 9, [(1, 'a11*a22*M34_34')]),
    (7, 9, [(1, 'a11*D234_234'), (1, 'a11*a22*M34_34')]),
    (8, 8, [(2, 'a11*D234_234')]),
    (9, 6, [(1, 'detT4')]),
    (10, 6, [(1, 'detT4T')]),
    (11, 6, [(1, 'a44*D123_123')]),
    (12, 5, [(1, 'a44*D123_123'), (1, 'a11*a44*M23_23')]),
    (13, 4, [(1, 'detT2'), (1, 'M12_12*M34_34'), (1, 'a42*D123_134_W3T')]),
    (14, 4, [(1, 'detT4'), (1, 'M12_12*M34_34'), (1, 'M14_12*M23_34')]),
    (15, 4, [(2, 'M12_12*M34_34')]),
    (16, 3, [(1, 'detT4'), (1, 'M14_34*M23_12')]),
    (17, 3, [(1, 'detT4T'), (1, 'M12_23*M34_14')]),
    (18, 3, [(1, 'a44*D123_123_W3T')]),
    (19, 3, [(1, 'a44*D123_123_W3')]),
    (20, 3, [(1, 'a33*a44*M12_12')]),
    (21, 2, [(1, 'detT2'), (1, 'a42*D123_134_W3T')]),
    (22, 2, [(1, 'detT4'), (1, 'M14_12*M23_34')]),
    (23, 2, [(1, 'detT4'), (1, 'M14_34*M23_12'), (1, 'a11*D234_234_W3T')]),
    (24, 2, [(1, 'detT4T'), (1, 'M12_23*M34_14'), (1, 'a11*D234_234_W3')]),
    (25, 2, [(1, 'detA'), (1, 'Dblock')]),
    (26, 1, [(1, 'detT2')]),
    (27, 1, [(1, 'detT2T')]),
    (28, 1, [(1, 'detA')]),
    (29, 1, [(1, 'detA'), (1, 'a14*D234_123')]),
    (30, 1, [(1, 'detA'), (1, 'a41*D123_234')]),
    (31, 1, [(1, 'a11*a22*a33*a44')]),
    (32, 1, [(1, 'detA'), (1, 'detT2'), (1, 'a42*D123_134_W3T')]),
    (33, 1, [(1, 'detA'), (1, 'detT2T'), (1, 'a24*D134_123_W3')]),
    (34, 1, [(1, 'detA'), (1, 'a11*D234_234'), (1, 'a14*D234_123')]),
    (35, 1, [(1, 'detA'), (1, 'a11*D234_234'), (1, 'a41*D123_234')]),
    (36, 1, [(1, 'M14_23*M23_14'), (1, 'a11*D234_234'), (1, 'a44*D123_123')]),
    (37, 1, [(1, 'detA'), (1, 'detT4'), (1, 'a11*D234_234'), (1, 'a41*D123_234')]),
    (38, 1, [(1, 'detA'), (1, 'detT4T'), (1, 'a11*D234_234'), (1, 'a14*D234_123')]),
    (39, 1, [(2, 'detA'), (1, 'a11*D234_234')]),
    (40, 1, [(1, 'detA'), (2, 'a11*D234_234')]),
    (41, 1, [(1, 'detA'), (1, 'detT2'), (2, 'a11*D234_234'), (1, 'a42*D123_134_W3T')]),
    (42, 1, [(1, 'detA'), (1, 'detT2T'), (2, 'a11*D234_234'), (1, 'a24*D134_123_W3')]),
    (43, 1, [(4, 'a11*D234_234')]),
    (44, 1, [(1, 'detA'), (1, 'Dblock'), (1, 'a11*D234_234'), (1, 'a11*a22*M34_34')]),
    (45, 1, [(1, 'detA'), (1, 'detT2'), (1, 'detT2T'), (1, 'M12_12*M34_34'), (2, 'a11*D234_234'), (1, 'a24*D134_123_W3'), (1, 'a42*D123_134_W3T')]),
]


def verify_3x3_master_identity():
    l1, l2, l3, d1, d2, d3, u1, u2, u3 = sp.symbols("l1 l2 l3 d1 d2 d3 u1 u2 u3")
    B3 = sp.expand(
        elem_L_sp(3, 2, l1)
        * elem_L_sp(3, 1, l2)
        * elem_L_sp(3, 2, l3)
        * sp.diag(d1, d2, d3)
        * elem_U_sp(3, 2, u1)
        * elem_U_sp(3, 1, u2)
        * elem_U_sp(3, 2, u3)
    )
    A3 = sp.Matrix(3, 3, lambda i, j: sp.Symbol(f"a{i+1}{j+1}"))
    H3 = sp.Matrix(3, 3, lambda i, j: A3[i, j] * B3[i, j])
    det_H3 = sp.expand(H3.det())

    detA = sp.expand(A3.det())
    detW3 = sp.expand(sp.Matrix(3, 3, lambda i, j: A3[i, j] * W3[i][j]).det())
    detW3T = sp.expand(sp.Matrix(3, 3, lambda i, j: A3[i, j] * W3T[i][j]).det())
    M12 = sp.expand(A3[0, 0] * A3[1, 1] - A3[0, 1] * A3[1, 0])
    M23 = sp.expand(A3[1, 1] * A3[2, 2] - A3[1, 2] * A3[2, 1])

    rhs = sp.expand(
        l1 * l2**2 * d1**3 * u2**2 * u3 * detA
        + l1 * l2 * d1**2 * d2 * u1 * u2 * detW3
        + l1 * l2 * d1**2 * d2 * u2 * u3 * (detA + A3[0, 0] * M23)
        + l2 * l3 * d1**2 * d2 * u2 * u3 * detW3T
        + (l1 * d1 * d2**2 * u1 + l1 * d1 * d2**2 * u3 + l3 * d1 * d2**2 * u1 + l3 * d1 * d2**2 * u3) * A3[0, 0] * M23
        + (l2 * l3 * d1**2 * d2 * u1 * u2 + l2 * d1**2 * d3 * u2) * A3[2, 2] * M12
        + d1 * d2 * d3 * A3[0, 0] * A3[1, 1] * A3[2, 2]
    )
    assert sp.expand(det_H3 - rhs) == 0, "3x3 master identity mismatch!"
    poly = sp.Poly(det_H3, l1, l2, l3, d1, d2, d3, u1, u2, u3)
    assert len(poly.terms()) == 11, f"Expected 11 monomials, got {len(poly.terms())}"
    print("[PASS] Lemma 2.3: 3x3 Loewner-Whitney master identity (11 monomials) exact.")


def verify_dblock_inequality():
    l = sp.symbols("l1:7")
    d = sp.symbols("d1:5")
    u = sp.symbols("u1:7")
    vars_all = list(l) + list(d) + list(u)
    L4 = (
        elem_L_sp(4, 3, l[0])
        * elem_L_sp(4, 2, l[1])
        * elem_L_sp(4, 1, l[2])
        * elem_L_sp(4, 3, l[3])
        * elem_L_sp(4, 2, l[4])
        * elem_L_sp(4, 3, l[5])
    )
    U4 = (
        elem_U_sp(4, 3, u[5])
        * elem_U_sp(4, 2, u[4])
        * elem_U_sp(4, 3, u[3])
        * elem_U_sp(4, 1, u[2])
        * elem_U_sp(4, 2, u[1])
        * elem_U_sp(4, 3, u[0])
    )
    A = sp.expand(L4 * sp.diag(*d) * U4)
    m = lambda r, c: sp.expand(A.extract(r, c).det())
    dblock = sp.expand(m([0, 1], [0, 1]) * m([2, 3], [2, 3]) - m([0, 1], [2, 3]) * m([2, 3], [0, 1]))
    poly = sp.Poly(dblock, *vars_all)
    coeffs = [int(c) for _, c in poly.terms()]
    assert len(coeffs) == 19, f"Expected 19 terms, got {len(coeffs)}"
    assert all(c == 1 for c in coeffs), "Non-unit coefficient in D_block!"
    dblock_factored = d[0] * d[1] * (
        d[0] * d[2] * l[1] * l[2] * u[1] * u[2] * (l[3] + l[5]) * (u[3] + u[5])
        + d[0] * d[3] * l[1] * l[2] * u[1] * u[2]
        + d[1] * d[2] * (l[1] * l[3] + l[1] * l[5] + l[4] * l[5]) * (u[1] * u[3] + u[1] * u[5] + u[4] * u[5])
        + d[1] * d[3] * (l[1] + l[4]) * (u[1] + u[4])
        + d[2] * d[3]
    )
    assert sp.expand(dblock - dblock_factored) == 0, "Factored 19-term D_block mismatch!"
    assert sp.expand(m([0, 1], [0, 1]) - d[0] * d[1]) == 0
    assert sp.expand(m([0, 1], [2, 3]) - d[0] * d[1] * U4.extract([0, 1], [2, 3]).det()) == 0
    assert sp.expand(m([2, 3], [0, 1]) - d[0] * d[1] * L4.extract([2, 3], [0, 1]).det()) == 0
    had_excess = sp.expand(A[0, 0] * A[1, 1] * A[2, 2] * A[3, 3] - A.det())
    poly_had = sp.Poly(had_excess, *vars_all)
    assert all(int(c) > 0 for _, c in poly_had.terms())
    print("[PASS] Lemma 2.4: D_block(A) >= 0 (19 unit-positive LW terms + Cauchy-Binet) and Hadamard excess exact.")


def verify_3x3_coverage():
    T_dict = {
        "T1": T1, "T1T": transp(T1),
        "T2": T2, "T2T": transp(T2),
        "T3": T3, "T3T": transp(T3),
        "T4": T4, "T4T": transp(T4),
    }

    def cov(M):
        s = set()
        for r in C3_4:
            for c in C3_4:
                sub = [[M[i][j] for j in c] for i in r]
                if sub == W3:
                    s.add((r, c, "W3"))
                elif sub == W3T:
                    s.add((r, c, "W3T"))
        return s

    assert len(cov(T1) | cov(transp(T1))) == 18
    assert len(cov(T2) | cov(transp(T2))) == 14
    assert len(cov(T3) | cov(transp(T3))) == 8
    assert len(cov(T4) | cov(transp(T4))) == 8

    all_32 = {(r, c, t) for r in C3_4 for c in C3_4 for t in ("W3", "W3T")}
    covered_6 = set()
    for name in ("T1", "T1T", "T2", "T2T", "T3", "T3T"):
        covered_6 |= cov(T_dict[name])
    assert covered_6 == all_32, "3x3 coverage incomplete!"
    print("[PASS] Lemma 3.1: All 32 3x3 CTN3 conditions covered by {T1, T1^T, T2, T2^T, T3, T3^T}.")


def verify_4x4_master_identity():
    l = sp.symbols("l1:7")
    d = sp.symbols("d1:5")
    u = sp.symbols("u1:7")
    vars_all = list(l) + list(d) + list(u)
    L4 = (
        elem_L_sp(4, 3, l[0])
        * elem_L_sp(4, 2, l[1])
        * elem_L_sp(4, 1, l[2])
        * elem_L_sp(4, 3, l[3])
        * elem_L_sp(4, 2, l[4])
        * elem_L_sp(4, 3, l[5])
    )
    U4 = (
        elem_U_sp(4, 3, u[5])
        * elem_U_sp(4, 2, u[4])
        * elem_U_sp(4, 3, u[3])
        * elem_U_sp(4, 1, u[2])
        * elem_U_sp(4, 2, u[1])
        * elem_U_sp(4, 3, u[0])
    )
    B4 = sp.expand(L4 * sp.diag(*d) * U4)

    perms = [
        (p, 1 if sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j]) % 2 == 0 else -1)
        for p in itertools.permutations(range(4))
    ]
    Bdict = [
        [{mon: int(c) for mon, c in sp.Poly(B4[i, j], *vars_all).terms()} for j in range(4)]
        for i in range(4)
    ]
    mon_to_vec = defaultdict(lambda: [0] * 24)
    for pidx, (p, sgn) in enumerate(perms):
        cur = {(0,) * 16: sgn}
        for row in range(4):
            nxt = defaultdict(int)
            bd = Bdict[row][p[row]]
            for m1, c1 in cur.items():
                for m2, c2 in bd.items():
                    m = tuple(m1[k] + m2[k] for k in range(16))
                    nxt[m] += c1 * c2
            cur = nxt
        for m, c in cur.items():
            if c != 0:
                mon_to_vec[m][pidx] += c

    vec_to_mons = defaultdict(list)
    for m, v in mon_to_vec.items():
        tv = tuple(v)
        if any(x != 0 for x in tv):
            vec_to_mons[tv].append(m)

    groups = sorted(vec_to_mons.items(), key=lambda kv: (-len(kv[1]), kv[0]))
    assert len(groups) == 45, f"Expected 45 groups, got {len(groups)}"
    total_mons = sum(len(ms) for _, ms in groups)
    assert total_mons == 170, f"Expected 170 monomials, got {total_mons}"

    A = sp.Matrix(4, 4, lambda i, j: sp.Symbol(f"a{i+1}{j+1}"))
    m2 = lambda r, c: sp.expand(A.extract(r, c).det())

    def expr_to_vec24(expr):
        poly = sp.Poly(sp.expand(expr), *A)
        vec = []
        for p, _ in perms:
            mon = tuple(
                1 if (r * 4 + c) in (p[0], 4 + p[1], 8 + p[2], 12 + p[3]) else 0
                for r in range(4)
                for c in range(4)
            )
            vec.append(int(poly.coeff_monomial(mon)))
        return tuple(vec)

    gen_map = {}

    def reg(name, expr):
        gen_map[name] = expr_to_vec24(expr)

    reg("detA", A.det())
    reg("detT2", sp.Matrix(4, 4, lambda r, c: A[r, c] * T2[r][c]).det())
    reg("detT2T", sp.Matrix(4, 4, lambda r, c: A[r, c] * transp(T2)[r][c]).det())
    reg("detT4", sp.Matrix(4, 4, lambda r, c: A[r, c] * T4[r][c]).det())
    reg("detT4T", sp.Matrix(4, 4, lambda r, c: A[r, c] * transp(T4)[r][c]).det())
    reg("Dblock", m2([0, 1], [0, 1]) * m2([2, 3], [2, 3]) - m2([0, 1], [2, 3]) * m2([2, 3], [0, 1]))
    for R in [(0, 1), (0, 2), (0, 3)]:
        Rc = [r for r in range(4) if r not in R]
        for C in C2_4:
            Cc = [c for c in range(4) if c not in C]
            reg(
                f"M{R[0]+1}{R[1]+1}_{C[0]+1}{C[1]+1}*M{Rc[0]+1}{Rc[1]+1}_{Cc[0]+1}{Cc[1]+1}",
                m2(list(R), list(C)) * m2(Rc, Cc),
            )
    W3_sp = sp.Matrix(W3)
    W3T_sp = sp.Matrix(W3T)
    for i in range(4):
        Ri = [r for r in range(4) if r != i]
        for j in range(4):
            Cj = [c for c in range(4) if c != j]
            sub = A.extract(Ri, Cj)
            rtag = "".join(str(x + 1) for x in Ri)
            ctag = "".join(str(x + 1) for x in Cj)
            for tag, Wmat in [("", sp.ones(3, 3)), ("_W3", W3_sp), ("_W3T", W3T_sp)]:
                reg(
                    f"a{i+1}{j+1}*D{rtag}_{ctag}{tag}",
                    A[i, j] * sp.Matrix(3, 3, lambda r, c: sub[r, c] * Wmat[r, c]).det(),
                )
    reg("a11*a22*a33*a44", A[0, 0] * A[1, 1] * A[2, 2] * A[3, 3])
    for i, j in C2_4:
        rem = [k for k in range(4) if k not in (i, j)]
        reg(
            f"a{i+1}{i+1}*a{j+1}{j+1}*M{rem[0]+1}{rem[1]+1}_{rem[0]+1}{rem[1]+1}",
            A[i, i] * A[j, j] * m2(rem, rem),
        )

    assert len(CANONICAL_45_DECOMPOSITION) == 45
    used_gens = set()
    max_weight = 0
    for (gid, expected_nm, decomp), (vec, mons) in zip(CANONICAL_45_DECOMPOSITION, groups):
        assert len(mons) == expected_nm, f"Group {gid} monomial count mismatch"
        recon = [0] * 24
        for coeff, gname in decomp:
            assert isinstance(coeff, int) and coeff > 0, f"Non-positive integer weight in group {gid}"
            max_weight = max(max_weight, coeff)
            used_gens.add(gname)
            gv = gen_map[gname]
            for k in range(24):
                recon[k] += coeff * gv[k]
        assert tuple(recon) == vec, f"Exact integer reconstruction failed at group {gid}"

    assert len(used_gens) == 25, f"Expected 25 distinct generators, got {len(used_gens)}"
    assert max_weight == 4, f"Expected max weight 4, got {max_weight}"

    d_mon = (0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0)
    assert tuple(mon_to_vec[d_mon]) == gen_map["a11*a22*a33*a44"], "d1*d2*d3*d4 coeff mismatch!"

    print(
        f"[PASS] Proposition 3.2: All 45 coefficient polynomials (170 monomials, 25 generators, "
        f"max integer weight {max_weight}) verified identically over Z."
    )


def verify_minimality_and_redundancy():
    S_b = [[1, 1, 0], [1, 2, 1], [1, 3, 2]]
    S_a = [[1, 1, 1], [1, 2, 3], [0, 1, 2]]

    def embed3(S, rs, cs):
        A = [[0] * 4 for _ in range(4)]
        for i, r in enumerate(rs):
            for j, c in enumerate(cs):
                A[r][c] = S[i][j]
        return A

    w7 = [[1, 1, 1, 0], [1, 2, 2, 0], [0, 1, 2, 1], [0, 1, 2, 2]]
    w8 = transp(w7)

    witnesses = [
        ("T1T", embed3(S_a, (0, 1, 2), (0, 2, 3))),
        ("T1", embed3(S_b, (0, 2, 3), (0, 1, 2))),
        ("T3", embed3(S_b, (0, 1, 2), (1, 2, 3))),
        ("T3T", embed3(S_a, (1, 2, 3), (0, 1, 2))),
        ("T2", embed3(S_b, (0, 1, 2), (0, 1, 3))),
        ("T2T", embed3(S_a, (0, 1, 3), (0, 1, 2))),
        ("T4", w7),
        ("T4T", w8),
    ]

    T8 = [
        ("T1", T1), ("T1T", transp(T1)),
        ("T2", T2), ("T2T", transp(T2)),
        ("T3", T3), ("T3T", transp(T3)),
        ("T4", T4), ("T4T", transp(T4)),
    ]

    for target_name, W_wit in witnesses:
        assert is_tn4_int(W_wit), f"Witness for {target_name} is not TN4!"
        failed = [name for name, M in T8 if not is_tn4_int(had(W_wit, M))]
        assert failed == [target_name], f"Witness for {target_name} failed {failed}"

    assert det4_int(had(w7, T4)) == -2
    assert det4_int(had(w8, transp(T4))) == -2
    assert sorted({w7[r0][c0] * w7[r1][c1] - w7[r0][c1] * w7[r1][c0] for r0, r1 in C2_4 for c0, c1 in C2_4}) == [0, 1, 2, 4]
    assert sorted({det3_int([[w7[r][c] for c in cs] for r in rs]) for rs in C3_4 for cs in C3_4}) == [0, 1, 2]
    assert det4_int(w7) == 1
    for rs in C3_4:
        for cs in C3_4:
            sub = [[w7[r][c] for c in cs] for r in rs]
            assert det3_int(had(sub, W3)) >= 0 and det3_int(had(sub, W3T)) >= 0

    tn01 = []
    for bits in range(1 << 16):
        M = [[(bits >> (4 * i + j)) & 1 for j in range(4)] for i in range(4)]
        if is_tn4_int(M):
            tn01.append(M)
    assert len(tn01) == 2011, f"Expected 2011 {0,1}-TN matrices, got {len(tn01)}"

    max_caught = 0
    catch_w7 = []
    catch_w8 = []
    for M in tn01:
        caught = [idx for idx, (_, A) in enumerate(witnesses) if not is_tn4_int(had(A, M))]
        max_caught = max(max_caught, len(caught))
        if 6 in caught:
            catch_w7.append(M)
        if 7 in caught:
            catch_w8.append(M)
    assert max_caught == 1, f"Overlap found: max_caught={max_caught}"
    assert catch_w7 == [T4], "T4 is not the unique catcher of w7!"
    assert catch_w8 == [transp(T4)], "T4^T is not the unique catcher of w8!"

    all_32_list = [(r, c, t) for r in C3_4 for c in C3_4 for t in ("W3", "W3T")]
    idx32 = {item: k for k, item in enumerate(all_32_list)}
    mask_to_mats = defaultdict(list)
    for M in tn01:
        mask = 0
        for r in C3_4:
            for c in C3_4:
                sub = [[M[i][j] for j in c] for i in r]
                if sub == W3:
                    mask |= 1 << idx32[(r, c, "W3")]
                elif sub == W3T:
                    mask |= 1 << idx32[(r, c, "W3T")]
        if not is_tn4_int(had(w7, M)):
            mask |= 1 << 32
        if not is_tn4_int(had(w8, M)):
            mask |= 1 << 33
        if mask != 0:
            mask_to_mats[mask].append(M)

    masks = list(mask_to_mats.keys())
    maximal = [m for m in masks if not any(m != m2 and (m & m2) == m for m2 in masks)]
    assert len(maximal) == 12, f"Expected 12 maximal masks, got {len(maximal)}"
    for m in maximal:
        assert len(mask_to_mats[m]) == 1, "Maximal mask has >1 matrix!"
    target34 = (1 << 34) - 1
    sols8 = []
    for comb in itertools.combinations(maximal, 8):
        u_mask = 0
        for m in comb:
            u_mask |= m
        if u_mask == target34:
            sols8.append(comb)
    assert len(sols8) == 1, f"Expected unique size-8 cover among maximal masks, got {len(sols8)}"
    sol_mats = {tuple(tuple(r) for r in mask_to_mats[m][0]) for m in sols8[0]}
    t8_mats = {tuple(tuple(r) for r in M) for _, M in T8}
    assert sol_mats == t8_mats, "Unique size-8 cover does not equal T8!"

    # Global classification of ALL size-8 subsets of ALL 2,011 {0,1}-TN matrices covering all 34 bits:
    mat_mask = {}
    for m, ml in mask_to_mats.items():
        for M in ml:
            mat_mask[tuple(tuple(r) for r in M)] = m
    buckets6 = [[tuple(tuple(r) for r in M) for M in tn01 if not is_tn4_int(had(A, M))] for _, A in witnesses[:6]]
    m_t4_pair = mat_mask[tuple(tuple(r) for r in T4)] | mat_mask[tuple(tuple(r) for r in transp(T4))]
    global_sols = []
    for combo in itertools.product(*buckets6):
        um = m_t4_pair
        for Mt in combo:
            um |= mat_mask[Mt]
        if um == target34:
            global_sols.append(combo)
    assert len(global_sols) == 81, f"Expected 81 global size-8 covers, got {len(global_sols)}"
    t1_t = tuple(tuple(r) for r in T1)
    t1t_t = tuple(tuple(r) for r in transp(T1))
    t2_t = tuple(tuple(r) for r in T2)
    t2t_t = tuple(tuple(r) for r in transp(T2))
    assert {s[0] for s in global_sols} == {t1t_t}
    assert {s[1] for s in global_sols} == {t1_t}
    assert len({s[2] for s in global_sols}) == 9
    assert len({s[3] for s in global_sols}) == 9
    assert {s[4] for s in global_sols} == {t2_t}
    assert {s[5] for s in global_sols} == {t2t_t}
    for Mt in {s[2] for s in global_sols}:
        assert all(Mt[i][j] <= T3[i][j] for i in range(4) for j in range(4))
    for Mt in {s[3] for s in global_sols}:
        assert all(Mt[i][j] <= transp(T3)[i][j] for i in range(4) for j in range(4))

    A = sp.Matrix(4, 4, lambda i, j: sp.Symbol(f"a{i+1}{j+1}"))
    detM = lambda W: sp.expand(sp.Matrix(4, 4, lambda r, c: A[r, c] * W[r][c]).det())
    det3sub = lambda rs, cs, W3m=None: sp.expand(
        sp.Matrix(3, 3, lambda r, c: A[rs[r], cs[c]] * (1 if W3m is None else W3m[r][c])).det()
    )
    m2 = lambda rs, cs: sp.expand(A.extract(rs, cs).det())

    assert sp.expand(detM(T1) - (A.det() + A[3, 0] * det3sub([0, 1, 2], [1, 2, 3]))) == 0
    assert sp.expand(detM(V_COL) - (detM(T2) + A[3, 1] * det3sub([0, 1, 2], [0, 2, 3], W3T))) == 0
    assert sp.expand(detM(V_ROW) - (detM(T4) + m2([0, 3], [2, 3]) * m2([1, 2], [0, 1]))) == 0

    print("[PASS] Theorem 1.2: Pigeonhole lower bound >= 8 (0 overlaps over 2011 {0,1}-TN), uniqueness of T8, and redundancy identities exact.")


def verify_gaussian_threshold():
    r = sp.Symbol("r")
    G4 = sp.Matrix(4, 4, lambda i, j: r ** ((i - j) ** 2))

    r_lo = Fraction(6823278, 10**7)
    r_hi = Fraction(6823279, 10**7)
    assert r_lo**3 + r_lo - 1 == Fraction(-1146833289881, 125000000000000000000) < 0
    assert r_hi**3 + r_hi - 1 == Fraction(230496722146639, 1000000000000000000000) > 0

    r_b = Fraction(683, 1000)
    assert r_b**3 + r_b - 1 == Fraction(1611987, 10**9) > 0
    u_b = Fraction(467, 1000)
    assert r_b**2 == Fraction(466489, 10**6) < u_b

    det_G4 = sp.factor(G4.det())
    assert sp.expand(det_G4 - (r - 1)**6 * (r + 1)**6 * (r**2 + 1)**2 * (r**2 - r + 1) * (r**2 + r + 1)) == 0

    det_T4 = sp.factor(sp.Matrix(4, 4, lambda i, j: G4[i, j] * T4[i][j]).det())
    assert sp.expand(det_T4 - (1 - r**2)**2 * (1 + r + r**3) * (1 - r - r**3)) == 0

    det_T2 = sp.factor(sp.Matrix(4, 4, lambda i, j: G4[i, j] * T2[i][j]).det())
    assert sp.expand(det_T2 - (1 - r**2) * (1 - 2 * r**2 - r**4 + r**6 + r**8 + r**10)) == 0

    f_T2_val = 1 - 2 * u_b - u_b**2 + u_b**3 + u_b**4 + u_b**5
    assert f_T2_val == Fraction(19533208088107, 10**15) > 0

    u_sym = r**2
    qs_gauss = [
        1 - u_sym - u_sym**2,
        1 - u_sym - u_sym**3,
        1 - u_sym**2 - u_sym**3,
        1 - u_sym**2 - u_sym**4 - u_sym**6,
        1 + u_sym - u_sym**2 - u_sym**3 - u_sym**4,
        1 - u_sym + u_sym**2 - u_sym**3 - u_sym**5,
    ]
    r_star = sp.real_roots(r**3 + r - 1)[0]
    for rs in C3_4:
        for cs in C3_4:
            S = G4.extract(list(rs), list(cs))
            for W3m in (W3, W3T):
                expr = sp.expand(sp.Matrix(3, 3, lambda i, j: S[i, j] * W3m[i][j]).det())
                matched_q = any(
                    sp.expand(expr - r**k * (1 - u_sym) * ((1 + u_sym) ** eps) * qv) == 0
                    for qv in qs_gauss
                    for k in range(4)
                    for eps in (0, 1)
                )
                assert matched_q, f"3x3 Gaussian poly unmatched at {rs}x{cs}!"
                p = sp.Poly(expr, r)
                assert p.eval(sp.Rational(1, 2)) > 0
                rts = [rt for rt in sp.real_roots(p) if 0 < rt < 1]
                for rt in rts:
                    assert rt > r_star, f"3x3 root {rt} <= r_star!"

    for name, M in [("T1", T1), ("T2", T2), ("T3", T3)]:
        p = sp.Poly(sp.Matrix(4, 4, lambda i, j: G4[i, j] * M[i][j]).det(), r)
        assert p.eval(sp.Rational(1, 2)) > 0
        rts = [rt for rt in sp.real_roots(p) if 0 < rt < 1]
        for rt in rts:
            assert rt > r_star, f"4x4 {name} root {rt} <= r_star!"

    G3 = sp.Matrix(3, 3, lambda i, j: r ** ((i - j) ** 2))
    det_G3_W3 = sp.factor(sp.Matrix(3, 3, lambda i, j: G3[i, j] * W3[i][j]).det())
    assert sp.expand(det_G3_W3 - (1 - r**2) * (1 - r**2 - r**4)) == 0

    print("[PASS] Theorem 1.3: Exact Gaussian kernel threshold r^3+r-1=0 (and Sturm positivity on (0, r_*]) exact.")


def verify_lw_factorization_ratios():
    B4 = sp.Matrix(4, 4, lambda i, j: sp.Symbol(f"b{i+1}{j+1}"))
    m4 = lambda rs, cs: sp.expand(B4.extract([r - 1 for r in rs], [c - 1 for c in cs]).det())
    l4 = [
        m4([4], [1]) / m4([3], [1]),
        m4([3], [1]) / m4([2], [1]),
        m4([2], [1]) / m4([1], [1]),
        m4([3, 4], [1, 2]) * m4([2], [1]) / (m4([2, 3], [1, 2]) * m4([3], [1])),
        m4([2, 3], [1, 2]) * m4([1], [1]) / (m4([1, 2], [1, 2]) * m4([2], [1])),
        m4([2, 3, 4], [1, 2, 3]) * m4([1, 2], [1, 2]) / (m4([1, 2, 3], [1, 2, 3]) * m4([2, 3], [1, 2])),
    ]
    d4 = [
        m4([1], [1]),
        m4([1, 2], [1, 2]) / m4([1], [1]),
        m4([1, 2, 3], [1, 2, 3]) / m4([1, 2], [1, 2]),
        m4([1, 2, 3, 4], [1, 2, 3, 4]) / m4([1, 2, 3], [1, 2, 3]),
    ]
    u4 = [
        m4([1], [4]) / m4([1], [3]),
        m4([1], [3]) / m4([1], [2]),
        m4([1], [2]) / m4([1], [1]),
        m4([1, 2], [3, 4]) * m4([1], [2]) / (m4([1, 2], [2, 3]) * m4([1], [3])),
        m4([1, 2], [2, 3]) * m4([1], [1]) / (m4([1, 2], [1, 2]) * m4([1], [2])),
        m4([1, 2, 3], [2, 3, 4]) * m4([1, 2], [1, 2]) / (m4([1, 2, 3], [1, 2, 3]) * m4([1, 2], [2, 3])),
    ]
    L4 = (
        elem_L_sp(4, 3, l4[0]) * elem_L_sp(4, 2, l4[1]) * elem_L_sp(4, 1, l4[2])
        * elem_L_sp(4, 3, l4[3]) * elem_L_sp(4, 2, l4[4]) * elem_L_sp(4, 3, l4[5])
    )
    U4 = (
        elem_U_sp(4, 3, u4[5]) * elem_U_sp(4, 2, u4[4]) * elem_U_sp(4, 3, u4[3])
        * elem_U_sp(4, 1, u4[2]) * elem_U_sp(4, 2, u4[1]) * elem_U_sp(4, 3, u4[0])
    )
    diff4 = (L4 * sp.diag(*d4) * U4 - B4).applyfunc(sp.cancel)
    assert diff4 == sp.zeros(4, 4), "4x4 LW rational identity failed!"

    B3 = sp.Matrix(3, 3, lambda i, j: sp.Symbol(f"c{i+1}{j+1}"))
    m3 = lambda rs, cs: sp.expand(B3.extract([r - 1 for r in rs], [c - 1 for c in cs]).det())
    l3 = [
        m3([3], [1]) / m3([2], [1]),
        m3([2], [1]) / m3([1], [1]),
        m3([2, 3], [1, 2]) * m3([1], [1]) / (m3([1, 2], [1, 2]) * m3([2], [1])),
    ]
    d3 = [m3([1], [1]), m3([1, 2], [1, 2]) / m3([1], [1]), m3([1, 2, 3], [1, 2, 3]) / m3([1, 2], [1, 2])]
    u3 = [
        m3([1, 2], [2, 3]) * m3([1], [1]) / (m3([1, 2], [1, 2]) * m3([1], [2])),
        m3([1], [2]) / m3([1], [1]),
        m3([1], [3]) / m3([1], [2]),
    ]
    L3 = elem_L_sp(3, 2, l3[0]) * elem_L_sp(3, 1, l3[1]) * elem_L_sp(3, 2, l3[2])
    U3 = elem_U_sp(3, 2, u3[0]) * elem_U_sp(3, 1, u3[1]) * elem_U_sp(3, 2, u3[2])
    diff3 = (L3 * sp.diag(*d3) * U3 - B3).applyfunc(sp.cancel)
    assert diff3 == sp.zeros(3, 3), "3x3 LW rational identity failed!"
    print("[PASS] Lemma 2.2: Exact 3x3 (9-parameter) and 4x4 (16-parameter) minor-ratio bidiagonal factorizations verified identically.")


def main():
    ast_tuple = audit_zero_float_ast(Path(__file__))
    assert ast_tuple == (0, 0, 0), f"AST zero-float violation: {ast_tuple}"
    print(f"[PASS] AST zero-float audit: {ast_tuple}")
    verify_lw_factorization_ratios()
    verify_3x3_master_identity()
    verify_dblock_inequality()
    verify_3x3_coverage()
    verify_4x4_master_identity()
    verify_minimality_and_redundancy()
    verify_gaussian_threshold()
    print("ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()
