# Critical Lorentz stability for the `L_p` Christoffel problem near constant data

A Lean 4 proof of a stability estimate and of uniqueness for solutions of

`h^β (Δh + m h) = m g` on the unit sphere `S^m`, `m ≥ 3`, `0 < β < 1`,

when `g` is close to `1`. Here `h > 0` is the support function of a convex body in `ℝ^(m+1)`. This is the `L_p` Christoffel
problem with `p = 1 - β`, which is the case `j = 1` of the `L_p` Christoffel–Minkowski problem.

## Result

Put `N(F) = ∫_0^∞ |{|F| > t}|^(2/m) dt`. Up to a constant factor this is the quasinorm of the Lorentz space `L^(m/2,1)(S^m)`.

- **Theorem A** (`CriticalCurvature.criticalStability`). Let `K ⊂ (0, 1 - 2/m]` be compact. There are `δ, C > 0`, depending
  only on the space and on `K`, such that for `β ∈ K` and two solutions `h₁, h₂` with data `g₁, g₂`,
  `N(g₁ - 1) < δ` and `N(g₂ - 1) < δ` imply `‖h₁ - h₂‖_∞ ≤ C N(g₁ - g₂)`.
- **Theorem B** (`CriticalCurvature.criticalStability_ratio`). The same holds for compact `K ⊂ (0, 1)` among solutions with
  `h(-u) ≥ χ h(u)` for a fixed `χ > 0`. Then `δ, C` depend on `χ` as well.
- **Uniqueness** (`CriticalCurvature.uniqueness`, `CriticalCurvature.uniqueness_ratio`). In each case a datum with
  `N(g - 1) < δ` has at most one solution.

The solutions are assumed to be positive support functions of class `C²`. It is not assumed that they are close to each
other or to the ball, that the data are even or bounded, or that the bodies are strictly convex. Theorem A needs no
symmetry. No result from the literature is taken as a hypothesis.

The statements use the one-homogeneous extension `F` of `h` to a real inner product space `V` of finite dimension
`m + 1 ≥ 4`. The datum is `F^β ΔF / m` on the unit sphere.

## What is not proved

- The analogous theorems for the elementary symmetric functions `S_j` with `2 ≤ j < m/2`. `General.lean` contains their
  statements as definitions (`StatementA j`, `StatementB j`) and proves them only for `j = 1`. There is an informal proof
  for `j ≥ 2`, but it is not formalized.
- Existence of solutions.
- Optimality of the exponent `1 - 2/m` in Theorem A, or of the norm `N`.

## Relation to earlier work

- K. Patsalos, C. Saroglou, *A note on the L_p-Brunn-Minkowski inequality for intrinsic volumes and the
  L_p-Christoffel-Minkowski problem*, [arXiv:2411.17896](https://arxiv.org/abs/2411.17896). Theorem 1.4 gives existence and
  uniqueness of an even solution for even data close to `1` in `C^α`, for all `j`. The authors point out that it is not
  known whether evenness is needed. The theorems here are for `j = 1` and concern uniqueness and stability only.
- L. Chen, *Uniqueness of solutions to L_p-Christoffel-Minkowski problem for p < 1*,
  [arXiv:1905.11043](https://arxiv.org/abs/1905.11043). Uniqueness for constant data. The auxiliary function in the rigidity
  step here is of the same type.
- K. J. Böröczky, C. Saroglou, *Uniqueness when the L_p curvature is close to be a constant for p ∈ [0,1)*,
  [arXiv:2308.03367](https://arxiv.org/abs/2308.03367). The case `j = m`, without symmetry.
- S. Ding, J. Gao, G. Li, *Stability of Lp-Brunn-Minkowski inequalities for volume and intrinsic volumes*,
  [arXiv:2611.41430](https://arxiv.org/abs/2611.41430). Contains a uniqueness result without evenness for solutions close to
  the ball in `C²` which satisfy a centering condition.

A limited search in December 2026 found no earlier statement of these theorems and no earlier Lean formalization.
MathSciNet and zbMATH were not searched. This does not establish priority.

## Method

1. **Bounded radius.** If the maximum of `h` were unbounded, the rescaled bodies would converge to a segment. A linear
   deformation in one direction gives an energy inequality on the sphere. The datum may be replaced by `1` in it because
   the weight `|a| h^(-β)` is bounded in weak `L^(m/(m-2))`. This includes the endpoint `β = 1 - 2/m`. The limit
   contradicts a moment identity.
2. **The limit is the ball.** Uniform limits of solutions with `N(g - 1) → 0` are positive, by a balance condition and a
   reflection argument, and smooth, by Newtonian potentials. A maximum principle for
   `F λ_max(D²F) - (1-β)/2 |∇F|²` shows that they are constant.
3. **Stability near the ball.** The difference of two solutions, multiplied by a power of `|x|`, is represented by a
   corrected Newtonian kernel. This gives the critical estimate directly.

## Files

- `Challenge.lean`: the definitions and the four statements, for reading.
- `Solution.lean`: the same statements, proved from the development.
- `CriticalCurvature/`: the development, using only Mathlib.
- `docs/statement-map.md`: which mathematical steps are proved.
- `comparator.json`, `formalization.yaml`: verification settings and metadata.

The proofs use only the axioms `propext`, `Quot.sound`, and `Classical.choice`; `native_decide` is not used.

To check the project, install [elan](https://github.com/leanprover/elan) and run

```
lake exe cache get
lake build
bash scripts/verify-comparator.sh
```

The last command needs Linux with `bwrap`.

## How this was produced

Author and maintainer: Yoshitsugu Kojima ([ORCID 0009-0001-7629-4055](https://orcid.org/0009-0001-7629-4055)).

The theorems, for general `j`, come from informal notes generated by the AI system GPT-6.3 Astra. Claude Opus 5.6
(Anthropic) found the different proof for `j = 1` used here, wrote the Lean development and the public statements, and prepared this repository.
No human expert has reviewed the work, and it has not been peer reviewed.

## Licence

Apache-2.0. See `LICENSE`.
