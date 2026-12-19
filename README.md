# Complete Classification and Disproof of the Righi-Yu Conjecture on the Index of Borel Quotients by ad-Nilpotent Ideals

**Author:** Lluis Eriksson

This repository contains the manuscript (`paper/main.tex`, `paper/main.pdf`), exact zero-float rational and symbolic verification suite, 50-digit `mpmath` determinant cross-checks, adversarial test suite, and Lean 4.36.0 (`Init`-only) formalization accompanying the complete resolution of **Conjecture 6.1 of Righi and Yu (*J. Lie Theory* 20 (2010), no. 1, 49-63; arXiv:0908.4201)**.

## Main Result

Let $\mathfrak{g}$ be a finite-dimensional simple Lie algebra over an algebraically closed field of characteristic zero, with Borel subalgebra $\mathfrak{b}$. Righi and Yu's Conjecture 6.1 holds for every ad-nilpotent ideal $\mathfrak{g}^\Phi \subset \mathfrak{b}$ if and only if $\mathfrak{g}$ is of type
- $A_\ell$ ($\ell \ge 1$), $B_\ell$ ($2 \le \ell \le 6$), $C_\ell$ ($2 \le \ell \le 7$), $D_\ell$ ($4 \le \ell \le 6$), $G_2$, or $F_4$,

and fails for every remaining simple Lie algebra:
- $B_\ell$ ($\ell \ge 7$), $C_\ell$ ($\ell \ge 8$), $D_\ell$ ($\ell \ge 7$), $E_6$, $E_7$, and $E_8$.

In particular, failure already occurs at rank 6 in $E_6$, canonical lower-central-series quotients $\mathfrak{b}/\mathfrak{n}^6$ and $\mathfrak{b}/\mathfrak{n}^{13}$ fail in $E_8$, and the H-sequence defect grows linearly without bound as $2\lfloor(\ell-5)/2\rfloor$ along explicit orthogonal families $\Phi_{D,\ell}$ and $\Phi_{B,\ell}$ for all $\ell \ge 7$.

## Reproducibility Commands

```bash
# Layer 1: Exact rational & symbolic verification (AST zero-float 0,0,0)
python3 verify/verify_zero_float.py --check

# Layer 2: 50-digit mpmath determinant & asymptotic cross-checks
python3 verify/hp_check.py

# Layer 3: Manuscript table parity & hygiene check
python3 verify/check_tex_parity.py

# Layer 4: Automated pytest suite with adversarial negative controls
pytest -v -W error tests/test_righi_yu.py

# Layer 5: Lean 4.36.0 (Init-only) build, axiom audit, and kernel check
cd lean && lake build --wfail && lake env lean -DwarningAsError=true AuditAxioms.lean && lake env leanchecker --fresh RighiYuResolution && cd ..

# Bit-exact checksum verification (LF line endings)
sha256sum --check SHA256SUMS
```

## License

MIT License (see `LICENSE`).
