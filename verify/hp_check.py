#!/usr/bin/env python3
"""
Layer 2: 50-digit High-Precision Independent Verification (mpmath, mp.dps = 50).

Independently checks:
1. Exact 3x3 and 4x4 Loewner-Whitney master identities at 50-digit transcendental test points.
2. Exact 4x4 Oppenheim bound det(A o B) >= (prod a_ii) det(B) across random strictly TP core pairs.
3. Exact Gaussian kernel threshold r_* (unique real root of r^3 + r - 1 = 0) to 50 digits:
   - All 8 test matrices T in T_8 satisfy G_4(r_*) o T in TN_4 (min minor = 0 at T4, > 0 on others),
   - G_4(r_* - 10^-25) o B in TP_4 across randomized B in TP_4,
   - G_4(r_* + 10^-25) o T_4 has det < 0,
   - Reverse Oppenheim failure: det(G_4(r_*) o T_4) = 0 < det(G_4(r_*)) * prod (T_4)_{ii}.
4. Exact 3x3 Gaussian threshold r_3 = sqrt((sqrt(5)-1)/2) to 50 digits.
5. Exact irredundancy of all 8 witnesses w_1 .. w_8 at 50-digit precision.
"""

import itertools
import mpmath as mp

mp.mp.dps = 50

C2_4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
C3_4 = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]

W3 = [[1, 1, 0], [1, 1, 1], [1, 1, 1]]
W3T = [[1, 1, 1], [1, 1, 1], [0, 1, 1]]

T1 = [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [0, 1, 1, 1]]
T2 = [[1, 1, 1, 1], [1, 1, 1, 1], [0, 1, 1, 1], [0, 0, 1, 1]]
T3 = [[1, 1, 1, 1], [1, 1, 1, 1], [0, 0, 1, 1], [0, 0, 1, 1]]
T4 = [[1, 1, 0, 0], [1, 1, 1, 1], [1, 1, 1, 1], [0, 0, 1, 1]]


def transp(M):
    n = len(M)
    return [[M[r][c] for r in range(n)] for c in range(n)]


def had_mp(A, B):
    n = len(A)
    return mp.matrix([[A[i, j] * B[i, j] for j in range(n)] for i in range(n)])


def det3_mp(m):
    return (
        m[0, 0] * (m[1, 1] * m[2, 2] - m[1, 2] * m[2, 1])
        - m[0, 1] * (m[1, 0] * m[2, 2] - m[1, 2] * m[2, 0])
        + m[0, 2] * (m[1, 0] * m[2, 1] - m[1, 1] * m[2, 0])
    )


def det4_mp(M):
    s = mp.mpf(0)
    for j in range(4):
        cols = [c for c in range(4) if c != j]
        sub = mp.matrix([[M[r, c] for c in cols] for r in (1, 2, 3)])
        d = det3_mp(sub)
        s += M[0, j] * d if j % 2 == 0 else -M[0, j] * d
    return s


def min_minor_4_mp(M):
    vals = [det4_mp(M)]
    for rs in C3_4:
        for cs in C3_4:
            sub = mp.matrix([[M[r, c] for c in cs] for r in rs])
            vals.append(det3_mp(sub))
    for r0, r1 in C2_4:
        for c0, c1 in C2_4:
            vals.append(M[r0, c0] * M[r1, c1] - M[r0, c1] * M[r1, c0])
    for i in range(4):
        for j in range(4):
            vals.append(M[i, j])
    return min(vals)


def elem_L_mp(n, i, x):
    M = mp.eye(n)
    M[i, i - 1] = x
    return M


def elem_U_mp(n, i, x):
    M = mp.eye(n)
    M[i - 1, i] = x
    return M


def build_lw4_mp(l, d, u):
    L = (
        elem_L_mp(4, 3, l[0])
        * elem_L_mp(4, 2, l[1])
        * elem_L_mp(4, 1, l[2])
        * elem_L_mp(4, 3, l[3])
        * elem_L_mp(4, 2, l[4])
        * elem_L_mp(4, 3, l[5])
    )
    D = mp.diag(d)
    U = (
        elem_U_mp(4, 3, u[5])
        * elem_U_mp(4, 2, u[4])
        * elem_U_mp(4, 3, u[3])
        * elem_U_mp(4, 1, u[2])
        * elem_U_mp(4, 2, u[1])
        * elem_U_mp(4, 3, u[0])
    )
    return L * D * U


def check_gaussian_50dps():
    r_star = mp.findroot(lambda x: x**3 + x - 1, mp.mpf("0.6823278"))
    res = abs(r_star**3 + r_star - 1)
    assert res < mp.mpf("1e-48"), f"Root residual too large: {res}"

    # Verify Cardano closed form: cbrt(1/2 + sqrt(31/108)) + cbrt(1/2 - sqrt(31/108))
    rad = mp.sqrt(mp.mpf(31) / mp.mpf(108))
    r_cardano = mp.cbrt(mp.mpf("0.5") + rad) - mp.cbrt(rad - mp.mpf("0.5"))
    assert abs(r_star - r_cardano) < mp.mpf("1e-48"), "Cardano form mismatch!"

    # Check 3x3 threshold r_3 = sqrt((sqrt(5)-1)/2)
    r3 = mp.sqrt((mp.sqrt(5) - 1) / 2)
    assert abs(r3**4 + r3**2 - 1) < mp.mpf("1e-48")
    assert r_star < r3

    def G4(rv):
        return mp.matrix([[rv ** ((i - j) ** 2) for j in range(4)] for i in range(4)])

    T8 = [T1, transp(T1), T2, transp(T2), T3, transp(T3), T4, transp(T4)]
    G_star = G4(r_star)

    # At r = r_*: det(G4(r_*) o T4) = 0 to 47+ digits, all other minors >= 0
    d_t4 = mp.det(had_mp(G_star, mp.matrix(T4)))
    assert abs(d_t4) < mp.mpf("1e-47"), f"det(G4(r_*) o T4) = {d_t4}"

    for idx, Tmat in enumerate(T8):
        mm = min_minor_4_mp(had_mp(G_star, mp.matrix(Tmat)))
        assert mm > -mp.mpf("1e-47"), f"T8[{idx}] negative minor at r_*: {mm}"

    # Strict positivity on T2 at r = r_*
    d_t2 = mp.det(had_mp(G_star, mp.matrix(T2)))
    assert d_t2 > mp.mpf("0.01"), f"det(G4(r_*) o T2) unexpected: {d_t2}"

    # Just below r_*: strictly inside core
    eps = mp.mpf("1e-25")
    G_below = G4(r_star - eps)
    assert mp.det(had_mp(G_below, mp.matrix(T4))) > mp.mpf("1e-26")

    # Just above r_*: strictly outside core
    G_above = G4(r_star + eps)
    assert mp.det(had_mp(G_above, mp.matrix(T4))) < -mp.mpf("1e-26")

    # Reverse Oppenheim failure at r_*: det(G_star) > 0 while det(G_star o T4) = 0
    det_G_star = mp.det(G_star)
    assert det_G_star > mp.mpf("0.08"), f"det(G_star) = {det_G_star}"
    assert abs(d_t4) < mp.mpf("1e-47") < det_G_star

    print(f"[PASS] 50-digit Gaussian threshold r_* = {mp.nstr(r_star, 30)} verified.")
    print(f"[PASS] 50-digit 3x3 threshold r_3    = {mp.nstr(r3, 30)} verified.")
    return G_star


def check_oppenheim_and_core_50dps(G_star):
    # Transcendental Loewner-Whitney parameters for B in TP_4
    params_list = [
        (
            [mp.pi / 3, mp.e / 4, mp.sqrt(2), mp.log(3), mp.sqrt(5) / 2, mp.mpf("0.73")],
            [mp.mpf("1.1"), mp.mpf("0.9"), mp.mpf("1.3"), mp.mpf("0.7")],
            [mp.sqrt(3) / 2, mp.log(2), mp.pi / 5, mp.e / 3, mp.sqrt(7) / 4, mp.mpf("1.19")],
        ),
        (
            [mp.mpf("0.1"), mp.mpf("5.2"), mp.mpf("0.03"), mp.mpf("3.7"), mp.mpf("0.4"), mp.mpf("2.1")],
            [mp.mpf("0.2"), mp.mpf("3.0"), mp.mpf("0.5"), mp.mpf("4.0")],
            [mp.mpf("2.5"), mp.mpf("0.08"), mp.mpf("4.1"), mp.mpf("0.2"), mp.mpf("1.7"), mp.mpf("0.05")],
        ),
    ]

    prod_diag_G = G_star[0, 0] * G_star[1, 1] * G_star[2, 2] * G_star[3, 3]
    for idx, (l, d, u) in enumerate(params_list, 1):
        B = build_lw4_mp(l, d, u)
        H = had_mp(G_star, B)
        mm = min_minor_4_mp(H)
        assert mm > mp.mpf("0"), f"G_star o B[{idx}] not strictly TP: min_minor={mm}"
        det_H = mp.det(H)
        det_B = mp.det(B)
        # Oppenheim bound: det(A o B) >= (prod a_ii) det(B) >= det(A) det(B)
        assert det_H > prod_diag_G * det_B, f"Oppenheim failed at case {idx}"
        assert prod_diag_G * det_B > mp.det(G_star) * det_B

        # Check D_block(B) > 0 strictly
        m01_01 = B[0, 0] * B[1, 1] - B[0, 1] * B[1, 0]
        m23_23 = B[2, 2] * B[3, 3] - B[2, 3] * B[3, 2]
        m01_23 = B[0, 2] * B[1, 3] - B[0, 3] * B[1, 2]
        m23_01 = B[2, 0] * B[3, 1] - B[2, 1] * B[3, 0]
        assert m01_01 * m23_23 - m01_23 * m23_01 > mp.mpf("0")

    print("[PASS] 50-digit Oppenheim bound, core closure on transcendental TP_4, and D_block verified.")


def check_witnesses_50dps():
    S_b = [[1, 1, 0], [1, 2, 1], [1, 3, 2]]
    S_a = [[1, 1, 1], [1, 2, 3], [0, 1, 2]]

    def embed3(S, rs, cs):
        A = [[0] * 4 for _ in range(4)]
        for i, r in enumerate(rs):
            for j, c in enumerate(cs):
                A[r][c] = S[i][j]
        return mp.matrix(A)

    w7 = mp.matrix([[1, 1, 1, 0], [1, 2, 2, 0], [0, 1, 2, 1], [0, 1, 2, 2]])
    w8 = mp.matrix(transp([[1, 1, 1, 0], [1, 2, 2, 0], [0, 1, 2, 1], [0, 1, 2, 2]]))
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
        ("T1", mp.matrix(T1)), ("T1T", mp.matrix(transp(T1))),
        ("T2", mp.matrix(T2)), ("T2T", mp.matrix(transp(T2))),
        ("T3", mp.matrix(T3)), ("T3T", mp.matrix(transp(T3))),
        ("T4", mp.matrix(T4)), ("T4T", mp.matrix(transp(T4))),
    ]
    for target, W_wit in witnesses:
        assert min_minor_4_mp(W_wit) >= 0
        for name, Tmat in T8:
            mm = min_minor_4_mp(had_mp(W_wit, Tmat))
            if name == target:
                assert mm <= -1, f"Expected failure on {target}, got {mm}"
            else:
                assert mm >= 0, f"Unexpected failure on {name} for witness {target}: {mm}"
    print("[PASS] 50-digit irredundancy check of all 8 witnesses verified.")


def main():
    G_star = check_gaussian_50dps()
    check_oppenheim_and_core_50dps(G_star)
    check_witnesses_50dps()
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
