module

public import Mathlib

/-!
# Definitions used in the statements

* `lorentzN μ m F = ∫_0^∞ μ {|F| > t}^(2/m) dt`, the critical Lorentz functional `N`.  It takes
  values in `ℝ≥0∞`, so no finiteness is hidden.
* `SupportC2 F`: `F` is the one-homogeneous extension of a positive support function of class `C²`.
* `gdata β F`: the prescribed function of the `L_p` Christoffel problem.
-/

@[expose] public section

open MeasureTheory Set Metric Module
open scoped ENNReal Laplacian

namespace CriticalCurvature

/-- The critical functional `N(F) = ∫_0^∞ μ({|F| > t})^(2/m) dt`. -/
noncomputable def lorentzN {α : Type*} [MeasurableSpace α] (μ : Measure α) (m : ℝ) (F : α → ℝ) :
    ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), (μ {x | t < |F x|}) ^ (2 / m)

/-- One-homogeneous extension of a positive support function of class `C²`. -/
structure SupportC2 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (F : V → ℝ) :
    Prop where
  convex : ConvexOn ℝ univ F
  homog : ∀ r : ℝ, 0 < r → ∀ x, F (r • x) = r * F x
  pos : ∀ x, x ≠ 0 → 0 < F x
  smooth : ContDiffOn ℝ 2 F {0}ᶜ

/-- The prescribed function `h^β · tr(∇²h + h I) / m`, `m = dim V - 1`, of the `L_p` Christoffel
problem. It is written with the one-homogeneous extension `F` of `h`, whose Euclidean Laplacian
restricts to `tr(∇²h + h I)` on the unit sphere. -/
noncomputable def gdata {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (β : ℝ) (F : V → ℝ) (u : V) : ℝ :=
  F u ^ β * Δ F u / ((finrank ℝ V : ℝ) - 1)

end CriticalCurvature
end
