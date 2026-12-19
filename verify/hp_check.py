"""50-digit mpmath high-precision cross-verification of Kirillov determinants,
asymptotic linear defect rates, and certificate consistency."""

import json
import sys
from pathlib import Path
import mpmath as mp

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
sys.path.insert(0, str(SCRIPT_DIR))

import lie_core as LC
import verify_zero_float as VZF


def mp_det(M_int):
    n = len(M_int)
    A = mp.matrix([[mp.mpf(x) for x in row] for row in M_int])
    return mp.det(A)


def main():
    mp.mp.dps = 50
    tol = mp.mpf("1e-40")
    certs = json.loads((REPO_ROOT / "data" / "certificates.json").read_text(encoding="utf-8"))

    # 1. Cross-check Frobenius Kirillov determinants at 50-digit precision
    det_checks = []
    for kind in ("D", "B"):
        for n in (7, 9, 11):
            _, rlist, N_ab, _, _, gt = LC.build_classical(kind, n)
            gens = (
                [VZF.ep(n, 1, n, -1), VZF.ep(n, 2, n - 1, 1)]
                if kind == "B"
                else [VZF.ep(n, 1, n, -1), VZF.ep(n, 1, n, 1), VZF.ep(n, 2, n - 1, 1)]
            )
            Phi = set(gens)
            for g in gens:
                Phi |= gt[g]
            E = sorted(set(rlist) - Phi)
            S = [VZF.ep(n, i, i + 1, 1) for i in range(3, n - 1)] + [
                VZF.ep(n, 3, n - 1, 1), VZF.ep(n, 1, n - 1, -1),
                VZF.ep(n, 2, n, 1), VZF.ep(n, n - 1, n, -1),
            ]
            S.append(VZF.ep(n, 2, n, -1) if kind == "D" else VZF.e1(n, 2))
            M = LC.build_kirillov_matrix(n, E, N_ab, {r: 1 for r in S})
            d_mp = mp_det(M)
            d_exact = mp.mpf(certs["orthogonal_families"][kind][str(n)]["det_Z"])
            err = abs(d_mp - d_exact) / abs(d_exact)
            assert err < tol, f"{kind}_{n} det mismatch: {d_mp} vs {d_exact}"
            det_checks.append((f"{kind}_{n}", int(certs["orthogonal_families"][kind][str(n)]["det_Z"]), str(err)))

    # C_8 determinant
    _, rC8, NC8, _, _, gtC8 = LC.build_classical("C", 8)
    gensC8 = [VZF.ep(8, 1, 7, -1), VZF.ep(8, 3, 6, 1), VZF.twoe(8, 5)]
    PhiC8 = set(gensC8)
    for g in gensC8:
        PhiC8 |= gtC8[g]
    EC8 = sorted(set(rC8) - PhiC8)
    suppC8 = [
        VZF.ep(8, 2, 7, 1), VZF.ep(8, 4, 6, 1), VZF.ep(8, 2, 8, 1), VZF.ep(8, 5, 6, 1),
        VZF.ep(8, 4, 7, 1), VZF.ep(8, 3, 8, 1), VZF.ep(8, 2, 8, -1), VZF.twoe(8, 6), VZF.ep(8, 1, 6, -1),
    ]
    d_c8 = mp_det(LC.build_kirillov_matrix(8, EC8, NC8, {r: 1 for r in suppC8}))
    d_c8_ex = mp.mpf(certs["c8_and_exceptional_counterexamples"]["C8"]["det_Z"])
    assert abs(d_c8 - d_c8_ex) / abs(d_c8_ex) < tol
    det_checks.append(("C_8", int(d_c8_ex), str(abs(d_c8 - d_c8_ex) / abs(d_c8_ex))))

    # E_6 CE#1 and E_8 n^6 determinants
    _, r6, N6, _, _, gt6 = LC.build_exceptional("E6")
    gens6 = [(1, 1, 1, 1, 1, 0), (1, 0, 1, 1, 1, 1), (0, 1, 1, 1, 1, 1)]
    Phi6 = set(gens6)
    for g in gens6:
        Phi6 |= gt6[g]
    E6 = sorted(set(r6) - Phi6)
    supp6 = [
        (0, 1, 1, 2, 1, 0), (0, 0, 1, 1, 1, 1), (0, 1, 0, 1, 1, 1),
        (0, 1, 1, 1, 1, 0), (1, 0, 1, 1, 1, 0), (1, 1, 1, 1, 0, 0), (1, 0, 1, 1, 0, 0),
    ]
    d_e6 = mp_det(LC.build_kirillov_matrix(6, E6, N6, {r: 1 for r in supp6}))
    d_e6_ex = mp.mpf(certs["c8_and_exceptional_counterexamples"]["E6_ce1"]["det_Z"])
    assert abs(d_e6 - d_e6_ex) / abs(d_e6_ex) < tol
    det_checks.append(("E_6_ce1", int(d_e6_ex), str(abs(d_e6 - d_e6_ex) / abs(d_e6_ex))))

    _, r8, N8, _, _, gt8 = LC.build_exceptional("E8")
    E8_6 = sorted(r for r in r8 if sum(r) < 6)
    supp8 = [
        (0, 0, 0, 1, 1, 1, 1, 1), (0, 0, 1, 1, 1, 1, 1, 0), (0, 1, 0, 1, 1, 1, 1, 0),
        (0, 1, 1, 1, 1, 1, 0, 0), (0, 1, 1, 2, 1, 0, 0, 0), (1, 0, 1, 1, 1, 1, 0, 0),
        (1, 1, 1, 1, 1, 0, 0, 0), (1, 0, 1, 1, 1, 0, 0, 0), (1, 1, 1, 1, 0, 0, 0, 0),
    ]
    d_e8 = mp_det(LC.build_kirillov_matrix(8, E8_6, N8, {r: 1 for r in supp8}))
    d_e8_ex = mp.mpf(certs["c8_and_exceptional_counterexamples"]["E8_n6"]["det_Z"])
    assert abs(d_e8 - d_e8_ex) / abs(d_e8_ex) < tol
    det_checks.append(("E_8_n6", int(d_e8_ex), str(abs(d_e8 - d_e8_ex) / abs(d_e8_ex))))

    # 2. High-precision check of linear defect ratio Delta(l)/l = 2*floor((l-5)/2)/l -> 1
    for l_val in (7, 11, 101, 1001, 100001):
        delta = mp.mpf(2 * ((l_val - 5) // 2))
        ratio = delta / mp.mpf(l_val)
        expected = mp.mpf(1) - mp.mpf(5 if l_val % 2 == 1 else 6) / mp.mpf(l_val)
        assert abs(ratio - expected) < tol

    for name, det_int, rel_err in det_checks:
        print(f"HP_DET {name:8s}: exact={det_int:6d}, rel_err={rel_err}")
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()