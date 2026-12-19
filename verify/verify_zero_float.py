"""Zero-float exact rational and symbolic verification of the complete
Killing-Cartan classification of Righi-Yu (2010) Conjecture 6.1."""

import ast
import json
import sys
from pathlib import Path

import networkx as nx

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
sys.path.insert(0, str(SCRIPT_DIR))

import lie_core as LC


def check_ast_zero_float(paths):
    """Verify AST (float_literals, float_calls, float_imports) == (0, 0, 0)."""
    forbidden_mods = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal"}
    fl_lit = 0
    fl_call = 0
    fl_imp = 0
    for p in paths:
        tree = ast.parse(Path(p).read_text(encoding="utf-8"), filename=str(p))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                fl_lit += 1
            elif isinstance(node, ast.Call):
                if isinstance(node.func, ast.Name) and node.func.id == "float":
                    fl_call += 1
            elif isinstance(node, ast.Import):
                for alias in node.names:
                    if alias.name.split(".")[0] in forbidden_mods:
                        fl_imp += 1
            elif isinstance(node, ast.ImportFrom):
                if node.module and node.module.split(".")[0] in forbidden_mods:
                    fl_imp += 1
    assert (fl_lit, fl_call, fl_imp) == (0, 0, 0), f"AST violation: {(fl_lit, fl_call, fl_imp)}"
    return (fl_lit, fl_call, fl_imp)


def ep(n, i, j, s=1):
    v = [0] * n
    v[i - 1] = 1
    v[j - 1] = s
    return tuple(v)


def e1(n, i):
    v = [0] * n
    v[i - 1] = 1
    return tuple(v)


def twoe(n, i):
    v = [0] * n
    v[i - 1] = 2
    return tuple(v)


def explicit_attaining_hseq(kind, n):
    seq = [ep(n, 1, n - 1, -1), ep(n, 2, n, 1), ep(n, 2, n, -1)]
    i = 3
    while i + 1 <= n - 1:
        seq.append(ep(n, i, i + 1, 1))
        if i + 1 < n - 1:
            if i == 3:
                seq.append(ep(n, 3, n - 1, 1))
                seq.append(ep(n, 4, n, -1))
            else:
                seq.append(ep(n, i, n - 1, 1))
                seq.append(ep(n, i, n, -1))
                seq.append(ep(n, i + 1, n, -1))
        else:
            if n == 5:
                seq.append(ep(n, n - 1, n, -1))
            else:
                seq.append(ep(n, n - 2, n, -1))
                seq.append(ep(n, n - 1, n, -1))
        i += 2
    if n % 2 == 0:
        if kind == "B":
            seq.append(e1(n, n - 1))
            seq.append(ep(n, n - 1, n, -1))
        else:
            seq.append(ep(n, n - 1, n, -1))
    return seq


def step_H(n, E, th):
    return E - (
        {th}
        | {a for a in E if a != th and tuple(th[k] - a[k] for k in range(n)) in E}
    )


def verify_orthogonal_families():
    """Verify D_l and B_l infinite counterexample families in exact Q."""
    out = {"D": {}, "B": {}, "closed_8states": {"D": {}, "B": {}}, "attaining_hseq": {"D": {}, "B": {}}}
    for kind in ("D", "B"):
        for n in range(5, 15):
            simple, rlist, N_ab, sc, lt, gt = LC.build_classical(kind, n)
            if kind == "B":
                gens = [ep(n, 1, n, -1), ep(n, 2, n - 1, 1)]
            else:
                gens = [ep(n, 1, n, -1), ep(n, 1, n, 1), ep(n, 2, n - 1, 1)]
            Phi = set(gens)
            for g in gens:
                Phi |= gt[g]
            rset = set(rlist)
            for a in Phi:
                for b in rlist:
                    s = tuple(a[k] + b[k] for k in range(n))
                    if s in rset:
                        assert s in Phi
            E = sorted(rset - Phi)
            exp_E = (n - 1) ** 2 + 1 if kind == "B" else (n - 1) * (n - 2) + 1
            assert len(E) == exp_E

            seq = explicit_attaining_hseq(kind, n)
            seq_len, seq_d = LC.verify_h_sequence(n, E, gt, seq)
            exp_len = (2 * n - 5) if (kind == "D" or n % 2 == 1) else (2 * n - 4)
            assert seq_len == exp_len and seq_d == n
            out["attaining_hseq"][kind][str(n)] = {"len": seq_len, "d": seq_d, "hb_upper": n + seq_len - 2 * seq_d}

            if n <= 9:
                E0 = set(E)
                M1 = ep(n, 1, n - 1, -1)
                M2 = ep(n, 2, n, 1)
                e12 = ep(n, 1, 2, -1)
                e2n1 = ep(n, 2, n - 1, -1)
                en1n = ep(n, n - 1, n, 1)
                E1 = step_H(n, E0, M1)
                E2 = step_H(n, E0, M2)
                E12 = step_H(n, E1, M2)
                E21 = step_H(n, E2, M1)
                Estar = E12 - {en1n}
                assert Estar == E21 - {e12}
                E0m = E0 - {e12}
                E1p = step_H(n, E0m, M1)
                assert E1p == E1 | {e2n1}
                E2m = E2 - {e12}
                assert step_H(n, E1p, M2) == Estar
                assert step_H(n, E2m, M1) == Estar
                wlog = (ep(n, 2, n, 1), ep(n, 2, n, -1)) if kind == "D" else None
                g = exp_len
                checks = [
                    ("E0", E0, g),
                    ("E1", E1, g - 1),
                    ("E2", E2, g + 1),
                    ("E12", E12, g - 2),
                    ("Estar", Estar, g - 1),
                    ("E0m", E0m, g + 1),
                    ("E1p", E1p, g),
                    ("E2m", E2m, g),
                ]
                st_dict = {}
                for lbl, S_set, exp_v in checks:
                    v, _ = LC.exact_min_H_len(n, S_set, gt, wlog_pair=wlog)
                    assert v == exp_v
                    st_dict[lbl] = v
                out["closed_8states"][kind][str(n)] = st_dict

            if 7 <= n <= 12:
                S_supp = [ep(n, i, i + 1, 1) for i in range(3, n - 1)] + [
                    ep(n, 3, n - 1, 1),
                    ep(n, 1, n - 1, -1),
                    ep(n, 2, n, 1),
                    ep(n, n - 1, n, -1),
                ]
                S_supp.append(ep(n, 2, n, -1) if kind == "D" else e1(n, 2))
                assert len(S_supp) == n + 1
                assert all(r in E for r in S_supp)
                M = LC.build_kirillov_matrix(n, E, N_ab, {r: 1 for r in S_supp})
                rk_Q = LC.rank_Q(M)
                cr_Q = len(M) - rk_Q
                exp_cr = (0 if n % 2 == 1 else 1) if kind == "D" else (0 if n % 2 == 1 else 2)
                assert cr_Q == exp_cr
                det_val = LC.det_Z(M) if cr_Q == 0 else 0
                if cr_Q == 0:
                    assert det_val != 0
                entry = {
                    "rank": n,
                    "size_E": len(E),
                    "dim_q": len(M),
                    "support_size": len(S_supp),
                    "corank_Q": cr_Q,
                    "det_Z": det_val,
                    "hb_exact_formula": exp_len - n,
                    "defect_lower_bound": (exp_len - n) - cr_Q,
                }
                if n <= 10:
                    hb_Q, states = LC.exact_min_H_bound_Q(n, E, gt)
                    assert hb_Q == exp_len - n
                    entry["hb_Q_verified"] = hb_Q
                    entry["hb_states"] = states
                out[kind][str(n)] = entry
    return out


def verify_C8_and_exceptional_counterexamples():
    """Verify exact-Q counterexamples in C_8, E_6 (all 3), E_7, and E_8 (n^6, n^13)."""
    res = {}

    _, rlist, N_ab, sc, lt, gt = LC.build_classical("C", 8)
    gens = [ep(8, 1, 7, -1), ep(8, 3, 6, 1), twoe(8, 5)]
    Phi = set(gens)
    for g in gens:
        Phi |= gt[g]
    E_C8 = sorted(set(rlist) - Phi)
    supp_C8 = [
        ep(8, 2, 7, 1), ep(8, 4, 6, 1), ep(8, 2, 8, 1), ep(8, 5, 6, 1),
        ep(8, 4, 7, 1), ep(8, 3, 8, 1), ep(8, 2, 8, -1), twoe(8, 6), ep(8, 1, 6, -1),
    ]
    M_C8 = LC.build_kirillov_matrix(8, E_C8, N_ab, {r: 1 for r in supp_C8})
    cr_C8 = len(M_C8) - LC.rank_Q(M_C8)
    det_C8 = LC.det_Z(M_C8)
    hb_C8, st_C8 = LC.exact_min_H_bound_Q(8, E_C8, gt)
    assert cr_C8 == 0 and det_C8 != 0 and hb_C8 == 2
    res["C8"] = {
        "size_E": len(E_C8), "dim_q": len(M_C8), "support_size": len(supp_C8),
        "corank_Q": cr_C8, "det_Z": det_C8, "hb_Q": hb_C8, "hb_states": st_C8, "defect": hb_C8 - cr_C8,
    }

    _, r6, N6, _, lt6, gt6 = LC.build_exceptional("E6")
    e6_specs = [
        ("E6_ce1",
         [(1, 1, 1, 1, 1, 0), (1, 0, 1, 1, 1, 1), (0, 1, 1, 1, 1, 1)],
         {(0, 1, 1, 2, 1, 0): 1, (0, 0, 1, 1, 1, 1): 1, (0, 1, 0, 1, 1, 1): 1,
          (0, 1, 1, 1, 1, 0): 1, (1, 0, 1, 1, 1, 0): 1, (1, 1, 1, 1, 0, 0): 1,
          (1, 0, 1, 1, 0, 0): 1}),
        ("E6_ce2",
         [(0, 1, 1, 2, 1, 1), (1, 1, 1, 2, 1, 0), (1, 0, 1, 1, 1, 1)],
         {(0, 0, 1, 1, 1, 1): 2, (0, 1, 0, 1, 1, 1): 1, (0, 1, 1, 1, 1, 1): 3,
          (0, 1, 1, 2, 1, 0): 1, (1, 0, 1, 1, 1, 0): 3, (1, 1, 1, 1, 0, 0): 1,
          (1, 1, 1, 1, 1, 0): 3}),
        ("E6_ce3",
         [(1, 1, 2, 2, 1, 0), (1, 0, 1, 1, 1, 1), (0, 1, 1, 2, 2, 1)],
         {(0, 0, 1, 1, 1, 1): 1, (0, 1, 0, 1, 1, 1): 1, (0, 1, 1, 2, 1, 0): 1,
          (0, 1, 1, 2, 1, 1): 1, (1, 0, 1, 0, 0, 0): 1, (1, 1, 1, 1, 1, 0): 1,
          (1, 1, 1, 2, 1, 0): 1}),
    ]
    for label, gens6, w_dict in e6_specs:
        Phi6 = set(gens6)
        for g in gens6:
            Phi6 |= gt6[g]
        E6 = sorted(set(r6) - Phi6)
        assert all(k in E6 for k in w_dict)
        M6 = LC.build_kirillov_matrix(6, E6, N6, w_dict)
        cr6 = len(M6) - LC.rank_Q(M6)
        det6 = LC.det_Z(M6)
        hb6, st6 = LC.exact_min_H_bound_Q(6, E6, gt6)
        assert cr6 == 0 and det6 != 0 and hb6 == 2
        res[label] = {
            "size_E": len(E6), "dim_q": len(M6), "support_size": len(w_dict),
            "corank_Q": cr6, "det_Z": det6, "hb_Q": hb6, "hb_states": st6, "defect": hb6 - cr6,
        }

    _, r7, N7, _, lt7, gt7 = LC.build_exceptional("E7")
    gens7 = [(0, 1, 0, 1, 1, 1, 0), (0, 0, 0, 0, 1, 1, 1), (1, 0, 1, 1, 1, 1, 0), (1, 1, 1, 1, 1, 0, 0)]
    Phi7 = set(gens7)
    for g in gens7:
        Phi7 |= gt7[g]
    E7 = sorted(set(r7) - Phi7)
    supp7 = [
        (0, 1, 1, 2, 1, 0, 0), (0, 0, 1, 1, 1, 1, 0), (1, 0, 1, 1, 1, 0, 0),
        (1, 1, 1, 1, 0, 0, 0), (0, 1, 0, 1, 1, 0, 0), (0, 1, 1, 1, 0, 0, 0),
        (0, 0, 0, 0, 0, 1, 1),
    ]
    M7 = LC.build_kirillov_matrix(7, E7, N7, {r: 1 for r in supp7})
    cr7 = len(M7) - LC.rank_Q(M7)
    det7 = LC.det_Z(M7)
    hb7, st7 = LC.exact_min_H_bound_Q(7, E7, gt7)
    assert cr7 == 0 and det7 != 0 and hb7 == 2
    res["E7_full"] = {
        "size_E": len(E7), "dim_q": len(M7), "support_size": len(supp7),
        "corank_Q": cr7, "det_Z": det7, "hb_Q": hb7, "hb_states": st7, "defect": hb7 - cr7,
    }

    _, r8, N8, _, lt8, gt8 = LC.build_exceptional("E8")
    E8_n6 = sorted(r for r in r8 if sum(r) < 6)
    supp_n6 = [
        (0, 0, 0, 1, 1, 1, 1, 1), (0, 0, 1, 1, 1, 1, 1, 0), (0, 1, 0, 1, 1, 1, 1, 0),
        (0, 1, 1, 1, 1, 1, 0, 0), (0, 1, 1, 2, 1, 0, 0, 0), (1, 0, 1, 1, 1, 1, 0, 0),
        (1, 1, 1, 1, 1, 0, 0, 0), (1, 0, 1, 1, 1, 0, 0, 0), (1, 1, 1, 1, 0, 0, 0, 0),
    ]
    M8_6 = LC.build_kirillov_matrix(8, E8_n6, N8, {r: 1 for r in supp_n6})
    cr8_6 = len(M8_6) - LC.rank_Q(M8_6)
    det8_6 = LC.det_Z(M8_6)
    hb8_6, st8_6 = LC.exact_min_H_bound_Q(8, E8_n6, gt8)
    assert cr8_6 == 0 and det8_6 != 0 and hb8_6 == 2
    res["E8_n6"] = {
        "size_E": len(E8_n6), "dim_q": len(M8_6), "support_size": len(supp_n6),
        "corank_Q": cr8_6, "det_Z": det8_6, "hb_Q": hb8_6, "hb_states": st8_6, "defect": hb8_6 - cr8_6,
    }

    E8_n13 = sorted(r for r in r8 if sum(r) < 13)
    supp_n13 = [
        (0, 1, 1, 2, 2, 2, 1, 0), (1, 1, 1, 2, 2, 1, 1, 1), (1, 1, 1, 2, 2, 2, 2, 1),
        (1, 1, 2, 2, 1, 1, 1, 1), (1, 1, 2, 2, 2, 2, 1, 1), (1, 1, 2, 3, 2, 1, 1, 0),
        (1, 1, 2, 3, 2, 1, 1, 1), (1, 2, 2, 3, 2, 1, 0, 0), (1, 2, 2, 3, 2, 1, 1, 0),
    ]
    M8_13 = LC.build_kirillov_matrix(8, E8_n13, N8, {r: 1 for r in supp_n13})
    cr8_13 = len(M8_13) - LC.rank_Q(M8_13)
    hb8_13, st8_13 = LC.exact_min_H_bound_Q(8, E8_n13, gt8)
    assert len(M8_13) == 87 and cr8_13 == 1 and hb8_13 == 5
    res["E8_n13"] = {
        "size_E": len(E8_n13), "dim_q": len(M8_13), "support_size": len(supp_n13),
        "all_ones": True, "corank_Q": cr8_13, "hb_Q": hb8_13, "hb_states": st8_13, "defect": hb8_13 - cr8_13,
    }
    return res


def certify_positive_type(label, n, simple, rlist, N_ab, sc, lt, gt):
    ideals = LC.all_lower_ideals(rlist, lt)
    sset = set(simple)
    full = [sorted(E) for E in ideals if sset.issubset(E)]
    parity_cnt = 0
    tb_cnt = 0
    sym_cnt = 0
    max_free = 0
    for E_list in full:
        hb, _ = LC.exact_min_H_bound_Q(n, E_list, gt)
        dim = n + len(E_list)
        if hb == 0:
            parity_cnt += 1
            continue
        if hb == 1:
            assert dim % 2 == 1
            parity_cnt += 1
            continue
        _, adj = LC.support_graph_adj(n, E_list, N_ab)
        G = nx.Graph()
        G.add_nodes_from(range(dim))
        for u in range(dim):
            for v in adj[u]:
                if u < v:
                    G.add_edge(u, v)
        matching = nx.max_weight_matching(G, maxcardinality=True)
        mate = [-1] * dim
        for u, v in matching:
            mate[u] = v
            mate[v] = u
        barrier = LC.find_tutte_berge_barrier_from_matching(dim, adj, mate)
        tb_lb = LC.verify_tutte_berge_barrier(dim, adj, barrier)
        if tb_lb >= hb:
            tb_cnt += 1
            continue
        sym_chi, _, nfree = LC.exact_symbolic_corank(n, E_list, N_ab, sc)
        assert sym_chi == hb, f"Positive cert mismatch in {label}: sym_chi={sym_chi} != hb={hb}"
        sym_cnt += 1
        if nfree > max_free:
            max_free = nfree
    assert parity_cnt + tb_cnt + sym_cnt == len(full)
    return {
        "total_ideals": len(ideals),
        "full_support_ideals": len(full),
        "certified_parity": parity_cnt,
        "certified_tutte_berge": tb_cnt,
        "certified_symbolic_coadjoint": sym_cnt,
        "max_symbolic_free_vars": max_free,
    }


def verify_all_positive_types():
    out = {}
    for name in ("G2", "F4"):
        simple, rlist, N_ab, sc, lt, gt = LC.build_exceptional(name)
        out[name] = certify_positive_type(name, len(simple), simple, rlist, N_ab, sc, lt, gt)
    for kind, ranks in (("B", (2, 3, 4, 5, 6)), ("C", (2, 3, 4, 5, 6, 7)), ("D", (4, 5, 6))):
        for rk in ranks:
            simple, rlist, N_ab, sc, lt, gt = LC.build_classical(kind, rk)
            out[f"{kind}{rk}"] = certify_positive_type(f"{kind}{rk}", rk, simple, rlist, N_ab, sc, lt, gt)
    return out


def main():
    check_mode = "--check" in sys.argv
    ast_counts = check_ast_zero_float([SCRIPT_DIR / "lie_core.py", SCRIPT_DIR / "verify_zero_float.py"])
    print(f"AST_ZERO_FLOAT_CHECK: {ast_counts} PASS", flush=True)

    orth = verify_orthogonal_families()
    print("ORTHOGONAL_FAMILIES (D_5..14, B_5..14): PASS", flush=True)

    ce_other = verify_C8_and_exceptional_counterexamples()
    print("C8_AND_E6_E7_E8_COUNTEREXAMPLES: PASS", flush=True)

    pos = verify_all_positive_types()
    print("POSITIVE_CLASSIFICATION (G2, F4, B2..6, C2..7, D4..6): PASS", flush=True)

    payload = {
        "ast_zero_float": list(ast_counts),
        "orthogonal_families": orth,
        "c8_and_exceptional_counterexamples": ce_other,
        "positive_below_threshold": pos,
    }
    encoded = json.dumps(payload, indent=2, sort_keys=True) + "\n"
    cert_path = REPO_ROOT / "data" / "certificates.json"
    if check_mode:
        existing = cert_path.read_text(encoding="utf-8")
        assert existing == encoded, "certificates.json differs from regenerated output!"
        print("BYTE_IDENTICAL_CHECK: PASS", flush=True)
    else:
        cert_path.parent.mkdir(parents=True, exist_ok=True)
        cert_path.write_text(encoded, encoding="utf-8", newline="\n")
        print(f"WROTE {cert_path} ({len(encoded)} bytes)", flush=True)
    print("VERIFY_ZERO_FLOAT_ALL_PASS", flush=True)


if __name__ == "__main__":
    main()