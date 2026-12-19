"""Adversarial pytest suite (-W error) for the complete Righi-Yu classification."""

import json
import sys
from pathlib import Path
import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "verify"))

import lie_core as LC
import verify_zero_float as VZF


def test_ast_zero_float():
    counts = VZF.check_ast_zero_float([
        REPO_ROOT / "verify" / "lie_core.py",
        REPO_ROOT / "verify" / "verify_zero_float.py",
    ])
    assert counts == (0, 0, 0)


def test_certificates_present_and_consistent():
    certs = json.loads((REPO_ROOT / "data" / "certificates.json").read_text(encoding="utf-8"))
    assert certs["ast_zero_float"] == [0, 0, 0]
    assert certs["orthogonal_families"]["D"]["7"]["corank_Q"] == 0
    assert certs["orthogonal_families"]["D"]["7"]["hb_Q_verified"] == 2
    assert certs["orthogonal_families"]["B"]["7"]["corank_Q"] == 0
    assert certs["orthogonal_families"]["B"]["7"]["hb_Q_verified"] == 2
    assert certs["c8_and_exceptional_counterexamples"]["C8"]["defect"] == 2
    assert certs["c8_and_exceptional_counterexamples"]["E6_ce1"]["defect"] == 2
    assert certs["c8_and_exceptional_counterexamples"]["E8_n13"]["defect"] == 4


def test_negative_control_jacobi_tamper():
    _, r6, N6, _, _, _ = LC.build_exceptional("E6")
    LC.verify_jacobi(6, r6, N6)
    N6_bad = dict(N6)
    # Flip sign of one bracket pair -> Jacobi must fail!
    a = (1, 0, 0, 0, 0, 0)
    b = (0, 0, 1, 0, 0, 0)
    N6_bad[(a, b)] = -N6_bad[(a, b)]
    N6_bad[(b, a)] = -N6_bad[(b, a)]
    with pytest.raises(AssertionError):
        LC.verify_jacobi(6, r6, N6_bad)


def test_negative_control_D7_and_B7_support_minimality():
    """Removing e_{n-1}-e_n from S_{D,7} or S_{B,7} increases corank from 0 to 2."""
    for kind in ("D", "B"):
        _, rlist, N_ab, _, _, gt = LC.build_classical(kind, 7)
        gens = (
            [VZF.ep(7, 1, 7, -1), VZF.ep(7, 2, 6, 1)]
            if kind == "B"
            else [VZF.ep(7, 1, 7, -1), VZF.ep(7, 1, 7, 1), VZF.ep(7, 2, 6, 1)]
        )
        Phi = set(gens)
        for g in gens:
            Phi |= gt[g]
        E = sorted(set(rlist) - Phi)
        S_full = [VZF.ep(7, i, i + 1, 1) for i in range(3, 6)] + [
            VZF.ep(7, 3, 6, 1), VZF.ep(7, 1, 6, -1), VZF.ep(7, 2, 7, 1), VZF.ep(7, 6, 7, -1),
        ]
        S_full.append(VZF.ep(7, 2, 7, -1) if kind == "D" else VZF.e1(7, 2))
        assert LC.corank_Q(7, E, N_ab, {r: 1 for r in S_full}) == 0
        # Drop the linking root e_6 - e_7: corank jumps to 2 (no longer beats hb=2!)
        S_drop = [r for r in S_full if r != VZF.ep(7, 6, 7, -1)]
        assert LC.corank_Q(7, E, N_ab, {r: 1 for r in S_drop}) == 2


def test_negative_control_below_threshold_rank6():
    """At rank 6, Phi_{D,6} and Phi_{B,6} have zero defect (no counterexample)."""
    for kind, exp_hb in (("D", 1), ("B", 2)):
        _, rlist, N_ab, sc, _, gt = LC.build_classical(kind, 6)
        gens = (
            [VZF.ep(6, 1, 6, -1), VZF.ep(6, 2, 5, 1)]
            if kind == "B"
            else [VZF.ep(6, 1, 6, -1), VZF.ep(6, 1, 6, 1), VZF.ep(6, 2, 5, 1)]
        )
        Phi = set(gens)
        for g in gens:
            Phi |= gt[g]
        E = sorted(set(rlist) - Phi)
        hb, _ = LC.exact_min_H_bound_Q(6, E, gt)
        assert hb == exp_hb
        sym_chi, _, _ = LC.exact_symbolic_corank(6, E, N_ab, sc)
        assert sym_chi == hb


def test_negative_control_tutte_berge_tamper():
    """Verify Tutte-Berge barrier detects invalid/empty barriers when odd components are insufficient."""
    # Complete graph K_4 has perfect matching (corank 0): empty barrier gives 0, singleton gives 0.
    adj = [{1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}]
    assert LC.verify_tutte_berge_barrier(4, adj, []) == 0
    assert LC.verify_tutte_berge_barrier(4, adj, [0]) == 0
    # Star K_{1,3} (center 0, leaves 1,2,3): barrier {0} yields 3 odd components - 1 = 2!
    star = [{1, 2, 3}, {0}, {0}, {0}]
    assert LC.verify_tutte_berge_barrier(4, star, [0]) == 2
    assert LC.verify_tutte_berge_barrier(4, star, []) == 0


def test_subdiagram_additivity_C8_to_C9_and_E6_to_E7():
    """Directly verify Subdiagram Lifting Proposition on C_8 -> C_9 and E_6 -> E_7."""
    # C_9 lifted ideal Psi_{C,9} = <e1-e2, e2-e8, e4+e7, 2e6>
    _, r9, N9, _, _, gt9 = LC.build_classical("C", 9)
    gens9 = [VZF.ep(9, 1, 2, -1), VZF.ep(9, 2, 8, -1), VZF.ep(9, 4, 7, 1), VZF.twoe(9, 6)]
    Phi9 = set(gens9)
    for g in gens9:
        Phi9 |= gt9[g]
    E9 = sorted(set(r9) - Phi9)
    assert len(E9) == 42  # identical to E_{C,8}, with central Cartan dim 1!
    supp9 = [
        VZF.ep(9, 3, 8, 1), VZF.ep(9, 5, 7, 1), VZF.ep(9, 3, 9, 1), VZF.ep(9, 6, 7, 1),
        VZF.ep(9, 5, 8, 1), VZF.ep(9, 4, 9, 1), VZF.ep(9, 3, 9, -1), VZF.twoe(9, 7), VZF.ep(9, 2, 7, -1),
    ]
    cr9 = LC.corank_Q(9, E9, N9, {r: 1 for r in supp9})
    hb9, _ = LC.exact_min_H_bound_Q(9, E9, gt9)
    assert cr9 == 1 and hb9 == 3 and (hb9 - cr9) == 2

    # E_7 lifted from E_6 CE#1 via simple root alpha_7 = (0,0,0,0,0,0,1)
    _, r7, N7, _, _, gt7 = LC.build_exceptional("E7")
    gens7 = [(0, 0, 0, 0, 0, 0, 1), (1, 1, 1, 1, 1, 0, 0), (1, 0, 1, 1, 1, 1, 0), (0, 1, 1, 1, 1, 1, 0)]
    Phi7 = set(gens7)
    for g in gens7:
        Phi7 |= gt7[g]
    E7 = sorted(set(r7) - Phi7)
    assert len(E7) == 22
    supp7 = [
        (0, 1, 1, 2, 1, 0, 0), (0, 0, 1, 1, 1, 1, 0), (0, 1, 0, 1, 1, 1, 0),
        (0, 1, 1, 1, 1, 0, 0), (1, 0, 1, 1, 1, 0, 0), (1, 1, 1, 1, 0, 0, 0), (1, 0, 1, 1, 0, 0, 0),
    ]
    cr7 = LC.corank_Q(7, E7, N7, {r: 1 for r in supp7})
    hb7, _ = LC.exact_min_H_bound_Q(7, E7, gt7)
    assert cr7 == 1 and hb7 == 3 and (hb7 - cr7) == 2


def test_coadjoint_retraction_invariance_on_F4():
    """Verify birational coadjoint retraction preserves exact rank on all 3 F_4 symbolic cases."""
    simple, rlist, N_ab, sc, lt, gt = LC.build_exceptional("F4")
    ideals = LC.all_lower_ideals(rlist, lt)
    full = [sorted(E) for E in ideals if set(simple).issubset(E)]
    checked = 0
    for E in full:
        hb, _ = LC.exact_min_H_bound_Q(4, E, gt)
        if hb >= 2:
            sym_chi, nsteps, _ = LC.exact_symbolic_corank(4, E, N_ab, sc)
            assert sym_chi == hb
            assert nsteps >= 1
            checked += 1
    assert checked == 9