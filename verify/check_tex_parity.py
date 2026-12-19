"""Parse real LaTeX table cells in paper/main.tex and verify exact parity
with data/certificates.json, lean/RighiYuResolution.lean, and branding/hygiene rules."""

from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
TEX_PATH = ROOT / "paper" / "main.tex"
CERT_PATH = ROOT / "data" / "certificates.json"
LEAN_PATH = ROOT / "lean" / "RighiYuResolution.lean"
AUDIT_PATH = ROOT / "lean" / "AuditAxioms.lean"


def extract_table_rows(tex: str, label: str):
    blocks = re.findall(r"\\begin\{table\}.*?\\end\{table\}", tex, re.DOTALL)
    matches = [b for b in blocks if f"\\label{{{label}}}" in b]
    assert len(matches) == 1, f"Expected 1 table with label {label}, found {len(matches)}"
    block = matches[0]
    m_tab = re.search(r"\\midrule(.*?)\\bottomrule", block, re.DOTALL)
    assert m_tab is not None, f"midrule..bottomrule missing in {label}"
    body = m_tab.group(1)
    rows = []
    for raw_line in body.splitlines():
        line = raw_line.strip()
        if not line or line.startswith("\\midrule") or line.startswith("%"):
            continue
        assert line.endswith("\\\\"), f"Unexpected table row format in {label}: {line}"
        line = line[:-2].strip()
        cells = [c.strip() for c in line.split("&")]
        rows.append(cells)
    return rows


def parse_int_cell(cell: str) -> int:
    s = cell.strip()
    if s.startswith("$") and s.endswith("$"):
        s = s[1:-1].strip()
    s = s.replace("{,}", "").replace(",", "")
    return int(s)


def check_table_base8(tex: str, certs: dict):
    rows = extract_table_rows(tex, "tab:base8")
    assert len(rows) == 4, f"Expected 4 rows in tab:base8, got {len(rows)}"
    keys = ["E0", "E1", "E2", "E12", "Estar", "E0m", "E1p", "E2m"]
    for cells in rows:
        assert len(cells) == 10, f"Expected 10 cols in tab:base8: {cells}"
        m = re.fullmatch(r"\$([BD])_(\d+)\$", cells[0])
        assert m is not None, f"Bad type cell: {cells[0]}"
        typ, n_str = m.group(1), m.group(2)
        g_val = parse_int_cell(cells[1])
        rec = certs["orthogonal_families"]["closed_8states"][typ][n_str]
        assert g_val == rec["E0"], f"{typ}_{n_str} g(n) mismatch: {g_val} vs {rec['E0']}"
        for idx, k in enumerate(keys):
            v = parse_int_cell(cells[2 + idx])
            assert v == rec[k], f"{typ}_{n_str} {k} mismatch: {v} vs {rec[k]}"
    print("CHECK_TAB_BASE8: PASS (4 rows x 9 ints)")


def check_table_counterexamples(tex: str, certs: dict):
    rows = extract_table_rows(tex, "tab:counterexamples")
    assert len(rows) == 16, f"Expected 16 rows in tab:counterexamples, got {len(rows)}"
    mapping = {
        r"$D_7$ ($\Phi_{D,7}$)": ("orth", "D", "7", False),
        r"$D_8$ ($\Phi_{D,8}$)": ("orth", "D", "8", False),
        r"$D_9$ ($\Phi_{D,9}$)": ("orth", "D", "9", False),
        r"$D_{10}$ ($\Phi_{D,10}$)": ("orth", "D", "10", False),
        r"$D_{11}$ ($\Phi_{D,11}$)": ("orth", "D", "11", False),
        r"$B_7$ ($\Phi_{B,7}$)": ("orth", "B", "7", False),
        r"$B_8$ ($\Phi_{B,8}$)": ("orth", "B", "8", True),
        r"$B_9$ ($\Phi_{B,9}$)": ("orth", "B", "9", False),
        r"$B_{11}$ ($\Phi_{B,11}$)": ("orth", "B", "11", False),
        r"$C_8$ ($\Phi_{C,8}$)": ("ce", "C8", None, False),
        r"$E_6$ ($\Phi_{E_6}^{(1)}$)": ("ce", "E6_ce1", None, False),
        r"$E_6$ ($\Phi_{E_6}^{(2)}$)": ("ce", "E6_ce2", None, False),
        r"$E_6$ ($\Phi_{E_6}^{(3)}$)": ("ce", "E6_ce3", None, False),
        r"$E_7$ ($\Phi_{E_7}$)": ("ce", "E7_full", None, False),
        r"$E_8$ ($\blie/\nlie^6$)": ("ce", "E8_n6", None, False),
        r"$E_8$ ($\blie/\nlie^{13}$)": ("ce", "E8_n13", None, False),
    }
    seen = set()
    for cells in rows:
        assert len(cells) == 8, f"Expected 8 cols in tab:counterexamples: {cells}"
        w = cells[0]
        assert w in mapping, f"Unmapped witness row: {w}"
        seen.add(w)
        kind, k1, k2, is_lb = mapping[w]
        size_e = parse_int_cell(cells[1])
        dim_q = parse_int_cell(cells[2])
        supp = parse_int_cell(cells[3])
        corank = parse_int_cell(cells[4])
        det_val = parse_int_cell(cells[5])
        hb_val = parse_int_cell(cells[6])
        if is_lb:
            assert cells[7].startswith("$\\ge ") and cells[7].endswith("$"), f"Expected >= in {w}: {cells[7]}"
            defect_val = int(cells[7][5:-1].strip())
        else:
            defect_val = parse_int_cell(cells[7])
        if kind == "orth":
            rec = certs["orthogonal_families"][k1][k2]
            assert size_e == rec["size_E"], (w, size_e, rec["size_E"])
            assert dim_q == rec["dim_q"], (w, dim_q, rec["dim_q"])
            assert supp == rec["support_size"], (w, supp, rec["support_size"])
            assert corank == rec["corank_Q"], (w, corank, rec["corank_Q"])
            expected_det = rec["det_Z"] if rec["det_Z"] is not None else 0
            assert det_val == expected_det, (w, det_val, expected_det)
            assert hb_val == rec["hb_exact_formula"], (w, hb_val, rec["hb_exact_formula"])
            assert defect_val == rec["defect_lower_bound"], (w, defect_val, rec["defect_lower_bound"])
        else:
            rec = certs["c8_and_exceptional_counterexamples"][k1]
            assert size_e == rec["size_E"], (w, size_e, rec["size_E"])
            assert dim_q == rec["dim_q"], (w, dim_q, rec["dim_q"])
            assert supp == rec["support_size"], (w, supp, rec["support_size"])
            assert corank == rec["corank_Q"], (w, corank, rec["corank_Q"])
            expected_det = rec.get("det_Z", 0)
            assert det_val == expected_det, (w, det_val, expected_det)
            assert hb_val == rec["hb_Q"], (w, hb_val, rec["hb_Q"])
            assert defect_val == rec["defect"], (w, defect_val, rec["defect"])
    assert len(seen) == 16
    print("CHECK_TAB_COUNTEREXAMPLES: PASS (16 rows x 7 fields)")


def check_table_positive(tex: str, certs: dict):
    rows = extract_table_rows(tex, "tab:positive")
    assert len(rows) == 17, f"Expected 17 rows (16 types + Total) in tab:positive, got {len(rows)}"
    pos = certs["positive_below_threshold"]
    totals = [0, 0, 0, 0, 0, 0]
    seen_types = set()
    for cells in rows[:-1]:
        assert len(cells) == 7, f"Bad row in tab:positive: {cells}"
        m = re.fullmatch(r"\$([A-Z])_(\d+)\$", cells[0])
        assert m is not None, f"Bad type cell: {cells[0]}"
        key = m.group(1) + m.group(2)
        seen_types.add(key)
        rec = pos[key]
        vals = [parse_int_cell(c) for c in cells[1:]]
        exp = [
            rec["total_ideals"],
            rec["full_support_ideals"],
            rec["certified_parity"],
            rec["certified_tutte_berge"],
            rec["certified_symbolic_coadjoint"],
            rec["max_symbolic_free_vars"],
        ]
        assert vals == exp, f"{key} mismatch: {vals} vs {exp}"
        assert vals[1] == vals[2] + vals[3] + vals[4], f"{key} partition sum failed"
        for i in range(5):
            totals[i] += vals[i]
        totals[5] = max(totals[5], vals[5])
    assert seen_types == set(pos.keys()), f"Type set mismatch: {seen_types ^ set(pos.keys())}"
    tot_row = rows[-1]
    assert tot_row[0] == "Total", f"Expected Total row, got {tot_row[0]}"
    tot_vals = [parse_int_cell(c) for c in tot_row[1:]]
    assert tot_vals == totals, f"Total row mismatch: {tot_vals} vs {totals}"
    print(f"CHECK_TAB_POSITIVE: PASS (16 types + Total = {totals[0]}/{totals[1]})")


def check_table_lean(tex: str):
    rows = extract_table_rows(tex, "tab:lean")
    assert len(rows) == 12, f"Expected 12 Lean theorem rows, got {len(rows)}"
    lean_src = LEAN_PATH.read_text(encoding="utf-8")
    audit_src = AUDIT_PATH.read_text(encoding="utf-8")
    for cells in rows:
        m = re.fullmatch(r"\\texttt\{([^}]+)\}", cells[0])
        assert m is not None, f"Bad Lean theorem cell: {cells[0]}"
        thm_name = m.group(1).replace("\\_", "_")
        assert f"theorem {thm_name}" in lean_src, f"{thm_name} not found in RighiYuResolution.lean"
        assert f"#print axioms RighiYuResolution.{thm_name}" in audit_src, f"{thm_name} not audited in AuditAxioms.lean"
    print("CHECK_TAB_LEAN: PASS (12/12 theorems matched verbatim in Lean source & AuditAxioms)")


def check_hygiene(tex: str):
    assert tex.count(r"\documentclass") == 1, "Expected exactly 1 \\documentclass"
    assert r"\author{Lluis Eriksson}" in tex, "Canonical author Lluis Eriksson missing"
    assert "Lluís" not in tex and r"Llu\'is" not in tex and r"Llu\'{\i}s" not in tex, "Accented author name forbidden"
    non_ascii = [(i + 1, ch) for i, ch in enumerate(tex) if ord(ch) > 127]
    assert not non_ascii, f"Non-ASCII characters in main.tex: {non_ascii[:10]}"
    assert "\u2014" not in tex and "\u2013" not in tex, "Em/en dashes forbidden"
    # Strip allowed CLI flags inside \texttt{...} before checking for "--"
    stripped = re.sub(r"\\texttt\{[^}]*\}", "", tex)
    bad_dd = [ln for ln in stripped.splitlines() if "--" in ln and not ln.strip().startswith("%")]
    assert not bad_dd, f"Double-hyphen '--' found outside \\texttt{{}}: {bad_dd[:5]}"
    # Check no hardcoded 40-char git commit SHAs
    shas = re.findall(r"\b[0-9a-f]{40}\b", tex)
    assert not shas, f"Hardcoded 40-char commit SHA found: {shas}"
    print("CHECK_HYGIENE: PASS (canonical author, pure ASCII, zero prose dashes, zero commit SHAs)")


def main():
    tex = TEX_PATH.read_text(encoding="utf-8")
    certs = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    check_hygiene(tex)
    check_table_base8(tex, certs)
    check_table_counterexamples(tex, certs)
    check_table_positive(tex, certs)
    check_table_lean(tex)
    print("TEX_PARITY_ALL_PASS")


if __name__ == "__main__":
    main()
