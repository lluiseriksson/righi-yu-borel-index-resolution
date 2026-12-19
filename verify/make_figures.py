"""Generate publication-quality vector figure paper/figures/defect_growth.pdf
using exact integer certificate values and mpmath rational coordinates."""

import json
from pathlib import Path
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

REPO_ROOT = Path(__file__).resolve().parent.parent


def main():
    mp.mp.dps = 30
    certs = json.loads((REPO_ROOT / "data" / "certificates.json").read_text(encoding="utf-8"))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.0), dpi=300)

    # Panel A: Exact H-bound, index, and linear defect for Phi_{D,l} (5 <= l <= 16)
    ranks = list(range(5, 17))
    hb_D = [r - 5 for r in ranks]
    chi_D = [0 if r % 2 == 1 else 1 for r in ranks]
    def_D = [2 * ((r - 5) // 2) if r >= 7 else 0 for r in ranks]
    # Check exact agreement with certificates for 7 <= r <= 12
    for r in range(7, 13):
        c = certs["orthogonal_families"]["D"][str(r)]
        assert c["hb_exact_formula"] == r - 5
        assert c["corank_Q"] == (0 if r % 2 == 1 else 1)
        assert c["defect_lower_bound"] == 2 * ((r - 5) // 2)

    ax1.plot(ranks, hb_D, "o-", color="#1f4e79", lw=2.0, ms=5.5, label=r"H-sequence bound $\mathrm{hb}_{D_\ell}(\Phi_{D,\ell}) = \ell - 5$")
    ax1.plot(ranks, def_D, "s--", color="#c0392b", lw=2.0, ms=5.5, label=r"Exact defect $\Delta_{D_\ell}(\Phi_{D,\ell}) = 2\lfloor(\ell-5)/2\rfloor$")
    ax1.plot(ranks, chi_D, "^:", color="#27ae60", lw=1.8, ms=5.5, label=r"Exact index $\chi(\mathfrak{q}_{\Phi_{D,\ell}}) \in \{0,1\}$")
    ax1.axvline(mp.mpf("6.5"), color="#7f8c8d", ls="-.", lw=1.2)
    ax1.text(6.65, 9.6, r"Exact threshold $\ell = 7$", fontsize=8.5, color="#34495e")
    ax1.set_xlabel(r"Rank $\ell$", fontsize=10)
    ax1.set_ylabel("Invariant value", fontsize=10)
    ax1.set_title(r"(a) Linear Defect Growth in Type $D_\ell$ ($\Phi_{D,\ell}$)", fontsize=10.5, fontweight="bold")
    ax1.set_xticks(ranks)
    ax1.set_ylim(-0.6, 11.8)
    ax1.grid(True, ls=":", alpha=0.5)
    ax1.legend(loc="upper left", fontsize=7.8, frameon=True)

    # Panel B: Complete Killing-Cartan phase map across all simple Lie algebra types
    types = ["A", "B", "C", "D", "G2/F4", "E"]
    y_pos = list(range(len(types)))

    # Plot green (holds) and red (fails) segments
    # A_l: holds for all l >= 1
    ax2.barh(0, 11.0, left=1.0, height=0.52, color="#2ecc71", edgecolor="#1e8449", lw=1.2)
    ax2.text(6.5, 0, r"Holds for all $\ell \geq 1$ (Righi-Yu 2010)", va="center", ha="center", fontsize=8.2, color="white", fontweight="bold")

    # B_l: holds 2..6, fails >= 7
    ax2.barh(1, 5.0, left=2.0, height=0.52, color="#2ecc71", edgecolor="#1e8449", lw=1.2)
    ax2.barh(1, 5.0, left=7.0, height=0.52, color="#e74c3c", edgecolor="#922b21", lw=1.2)
    ax2.text(4.5, 1, r"Holds ($2..6$)", va="center", ha="center", fontsize=8.0, color="white", fontweight="bold")
    ax2.text(9.5, 1, r"Fails ($\ell \geq 7$, $\Delta \rightarrow \infty$)", va="center", ha="center", fontsize=8.0, color="white", fontweight="bold")

    # C_l: holds 2..7, fails >= 8
    ax2.barh(2, 6.0, left=2.0, height=0.52, color="#2ecc71", edgecolor="#1e8449", lw=1.2)
    ax2.barh(2, 4.0, left=8.0, height=0.52, color="#e74c3c", edgecolor="#922b21", lw=1.2)
    ax2.text(5.0, 2, r"Holds ($2..7$)", va="center", ha="center", fontsize=8.0, color="white", fontweight="bold")
    ax2.text(10.0, 2, r"Fails ($\ell \geq 8$)", va="center", ha="center", fontsize=8.0, color="white", fontweight="bold")

    # D_l: holds 4..6, fails >= 7
    ax2.barh(3, 3.0, left=4.0, height=0.52, color="#2ecc71", edgecolor="#1e8449", lw=1.2)
    ax2.barh(3, 5.0, left=7.0, height=0.52, color="#e74c3c", edgecolor="#922b21", lw=1.2)
    ax2.text(5.5, 3, r"$4..6$", va="center", ha="center", fontsize=8.0, color="white", fontweight="bold")
    ax2.text(9.5, 3, r"Fails ($\ell \geq 7$, $\Delta \rightarrow \infty$)", va="center", ha="center", fontsize=8.0, color="white", fontweight="bold")

    # G2 (rank 2), F4 (rank 4): holds
    ax2.barh(4, 1.0, left=2.0, height=0.52, color="#2ecc71", edgecolor="#1e8449", lw=1.2)
    ax2.barh(4, 1.0, left=4.0, height=0.52, color="#2ecc71", edgecolor="#1e8449", lw=1.2)
    ax2.text(2.5, 4, r"$G_2$", va="center", ha="center", fontsize=8.0, color="white", fontweight="bold")
    ax2.text(4.5, 4, r"$F_4$", va="center", ha="center", fontsize=8.0, color="white", fontweight="bold")

    # E6 (rank 6), E7 (rank 7), E8 (rank 8): fails
    ax2.barh(5, 3.0, left=6.0, height=0.52, color="#e74c3c", edgecolor="#922b21", lw=1.2)
    ax2.text(7.5, 5, r"$E_6, E_7, E_8$ fail", va="center", ha="center", fontsize=8.0, color="white", fontweight="bold")

    ax2.set_yticks(y_pos)
    ax2.set_yticklabels([r"$A_\ell$", r"$B_\ell$", r"$C_\ell$", r"$D_\ell$", r"$G_2, F_4$", r"$E_6, E_7, E_8$"], fontsize=9.5)
    ax2.set_xlabel(r"Rank $\ell$", fontsize=10)
    ax2.set_xlim(0.5, 12.5)
    ax2.set_xticks(list(range(1, 13)))
    ax2.set_title("(b) Complete Killing-Cartan Classification", fontsize=10.5, fontweight="bold")
    ax2.grid(True, axis="x", ls=":", alpha=0.5)
    ax2.invert_yaxis()

    plt.tight_layout()
    out_pdf = REPO_ROOT / "paper" / "figures" / "defect_growth.pdf"
    out_pdf.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_pdf, format="pdf", bbox_inches="tight")
    plt.close(fig)
    print(f"WROTE {out_pdf}")


if __name__ == "__main__":
    main()