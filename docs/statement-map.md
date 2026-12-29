# Statement map

The compared theorems are `criticalStability`, `criticalStability_ratio`, `uniqueness` and `uniqueness_ratio` in the
namespace `CriticalCurvature`. Notation: `n = dim V = m + 1`, `F` is the one-homogeneous extension of `h`, `σ = ⟪u, e⟫`,
`a = σ ∂_e F`.

| Mathematical step | Lean | Status |
|---|---|---|
| The functional `N`, support functions, the datum | `lorentzN`, `SupportC2`, `gdata` | definitions |
| Divergence formula for homogeneous fields on the sphere | `sInt_divSum` | proved |
| `∫ F ΔG = ∫ G ΔF`, `∫ σ ΔF = 0` | `green_sphere`, `sInt_inner_lap` | proved |
| `2 ∫ a ΔF ≤ ∫ F ΔF` for convex `F` | `rankOne_energy` | proved |
| Moment identity for `F^p` | `power_moment` | proved |
| `∫_{F<y} \|a\| ≤ C y`, uniformly over proper subspaces | `coarea_slice` | proved |
| Weak bound for `\|a\| F^(-β)`, `β ≤ 1 - 2/m`, and the pairing with `N` | `fixedProjection_weakTail`, `fixedProjection_endpoint` | proved |
| The same pairing under a lower bound by the projection, `β ≤ 1` | `movingProjection` | proved |
| Rescaled limits are flat in the directions orthogonal to `e` | `limit_flat` | proved |
| Flat limits contradict the moment identity | `flat_contra` | proved |
| Upper bound for `max h` | `outer_bound` | proved |
| Weak equation for uniform limits; no line of zeros | `Approx.weak_limit`, `Approx.no_line` | proved |
| Positivity of the limit | `Approx.balance`, `Approx.pos` | proved |
| Newtonian potentials gain one derivative | `NP_Ck` | proved |
| Smoothness of the limit and the pointwise equation | `Approx.smooth`, `Approx.eqn` | proved |
| Differential inequality for `F λ_max(D²F) - (1-β)/2 \|∇F\|²` | `visc_ineq` | proved |
| Strong maximum principle for touching test functions | `strong_max` | proved |
| The limit is the unit ball | `Approx.eq_norm` | proved |
| Critical bound for the corrected Newtonian kernel | `kernel_pairing` | proved |
| Stability near the ball | `stability_near_one` | proved |
| Theorems A and B, uniqueness, `j = 1` | `criticalStability`, `criticalStability_ratio`, `uniqueness`, `uniqueness_ratio` | proved |
| The statements for `σ_j` | `StatementA j`, `StatementB j` | definitions only; **not proved for `j ≥ 2`** |
| The case `j = 1` of these statements | `statementA_one`, `statementB_one` | proved |
| Existence of solutions, optimality of the norm or of the exponent | none | not formalized |
