# Exact Characterization and Minimal Eight-Matrix Test Set for the 4x4 Hadamard Core of Totally Nonnegative Matrices

**Author:** Lluis Eriksson

This repository contains the complete LaTeX manuscript, exact zero-float symbolic verification, 50-digit high-precision cross-checks, adversarial test suite, and `Init`-only Lean 4.36.0 formalization resolving the 4x4 (and min(m,n) = 4) Hadamard core problem of Crans, Fallat, and Johnson (*Linear Algebra Appl.* 328, 2001, Section 6 / Conjecture 6.1; Fallat and Johnson, *Totally Nonnegative Matrices*, 2011, Section 8.2).

## Main Results

1. **Exact Finite Characterization (Theorem 1.1):** A matrix $A \in \mathrm{TN}_{4,4}$ lies in the Hadamard core $\mathrm{CTN}_{4,4}$ if and only if $A \circ T \in \mathrm{TN}_{4,4}$ for all eight matrices $T \in \mathcal{T}_8 = \{T_1, T_1^\top, T_2, T_2^\top, T_3, T_3^\top, T_4, T_4^\top\}$, equivalently if and only if every 3x3 submatrix of $A$ lies in $\mathrm{CTN}_{3,3}$ and $\det(A \circ T_2), \det(A \circ T_2^\top), \det(A \circ T_4), \det(A \circ T_4^\top) \ge 0$. The same 4x4 submatrix characterization extends to all $\mathrm{CTN}_{m,n}$ with $\min\{m,n\} = 4$.
2. **Global Minimality and Uniqueness (Theorem 1.2):** Every characterizing subset $\mathcal{S} \subseteq \{0,1\}\text{-}\mathrm{TN}_{4,4}$ satisfies $|\mathcal{S}| \ge 8$ (via eight explicit integer witnesses with zero common catchers over all 2,011 zero-one TN matrices). Among the twelve inclusion-maximal coverage signatures $\mathcal{T}_8 \cup \{V_{\mathrm{col}}, V_{\mathrm{col}}^\top, V_{\mathrm{row}}, V_{\mathrm{row}}^\top\}$, $\mathcal{T}_8$ is the unique test set of size 8, and the remaining two transpose pairs are redundant via exact one-line determinantal identities.
3. **Oppenheim Bound and Exact Gaussian Threshold (Theorem 1.3):** Every $A \in \mathrm{CTN}_{4,4}$ and $B \in \mathrm{TN}_{4,4}$ satisfy $\det(A \circ B) \ge (\prod_{i=1}^4 a_{ii})\det(B) \ge \det(A)\det(B)$, while the reverse Oppenheim inequality fails in general. The 4x4 Gaussian totally positive kernel $G_4(r) = (r^{(i-j)^2})_{i,j=1}^4$ lies in $\mathrm{CTN}_{4,4}$ if and only if $r \le r_* \approx 0.682327803828$, where $r_*$ is the unique positive real root of $r^3 + r - 1 = 0$.

## Five-Layer Verification

| Layer | File(s) | Scope |
|---|---|---|
| 1. Zero-Float Exact Symbolic | `verify/verify_zero_float.py` | AST `(0,0,0)` self-audit, LW minor ratios, 170-monomial / 45-group exact Z identity, 2,011 zero-one TN enumeration, Sturm isolation |
| 2. 50-Digit High-Precision | `verify/hp_check.py` | Independent `mpmath` (`mp.dps = 50`) cross-check on irrational TP4 matrices and threshold sign flip |
| 3. Adversarial Tests | `tests/test_hadamard_core.py` | `pytest -W error` with 12 tests including negative controls |
| 4. `Init`-Only Lean 4.36.0 | `lean/HadamardCoreTN4.lean`, `lean/AuditAxioms.lean` | 17 audited theorems over arbitrary `OrderedCommRing`, `-DwarningAsError=true`, 0 `sorry`/`admit`/`native_decide`, axioms subset of `{propext, Quot.sound}` |
| 5. Paper & CI | `paper/main.tex`, `paper/main.pdf`, `.github/workflows/ci.yml` | Zero-warning `pdflatex` manuscript and automated GitHub Actions verification |

## Running Locally

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error -v
cd lean && lake build && lake env lean -DwarningAsError=true AuditAxioms.lean
```

## License

MIT License. See [LICENSE](LICENSE).
