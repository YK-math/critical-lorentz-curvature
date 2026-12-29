module

public import Mathlib

@[expose] public section

/-!
# Critical Lorentz stability for the `L_p` Christoffel problem near constant data

Let `m = dim V - 1 > 2`. For a positive support function `h` of class `C²` on the unit sphere of
`V` put `g = h^β · tr(∇²h + h I) / m`. The two theorems `criticalStability` and
`criticalStability_ratio` bound `‖h₁ - h₂‖_∞` by the critical Lorentz functional
`N(g₁ - g₂)`, `N(f) = ∫_0^∞ |{|f| > t}|^(2/m) dt`, as soon as both `N(g_i - 1)` are small.
`uniqueness` and `uniqueness_ratio` are the consequences for equal data. No closeness of the
solutions, no bound on the data, no evenness and no strict convexity is assumed.
Existence of solutions is not claimed.
-/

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

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Theorem A** (`j = 1`).  Let `m = dim V - 1 > 2` and let `K ⊆ (0, 1 - 2/m]` be compact.
There are `δ, C > 0`, depending only on `V` and `K`, such that two positive `C²` support functions
whose normalized data are `δ`-close to `1` in the critical Lorentz functional satisfy
`‖h₁ - h₂‖_∞ ≤ C N(g₁ - g₂)`.  No symmetry, no a priori closeness and no bound on the data are
assumed. -/
theorem criticalStability (hn : 4 ≤ finrank ℝ V) {K : Set ℝ} (hK : IsCompact K)
    (hK1 : K ⊆ Ioc 0 (1 - 2 / ((finrank ℝ V : ℝ) - 1))) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ β ∈ K, ∀ F₁ F₂ : V → ℝ, SupportC2 F₁ → SupportC2 F₂ →
      lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
        (fun u => gdata β F₁ u - 1) < ENNReal.ofReal δ →
      lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
        (fun u => gdata β F₂ u - 1) < ENNReal.ofReal δ →
      ∀ u : V, ‖u‖ = 1 → ENNReal.ofReal |F₁ u - F₂ u| ≤ ENNReal.ofReal C
        * lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
            (fun u => gdata β F₁ u - gdata β F₂ u) := by
  sorry

/-- **Theorem B** (`j = 1`).  For compact `K ⊆ (0, 1)` the same conclusion holds for pairs of
support functions sharing a fixed reflection ratio `h (-u) ≥ χ h u`; then `δ` and `C` depend
on `χ` as well. -/
theorem criticalStability_ratio (hn : 4 ≤ finrank ℝ V) {K : Set ℝ} (hK : IsCompact K)
    (hK1 : K ⊆ Ioo 0 1) {χ : ℝ} (hχ : 0 < χ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ β ∈ K, ∀ F₁ F₂ : V → ℝ, SupportC2 F₁ → SupportC2 F₂ →
      (∀ u : V, ‖u‖ = 1 → χ * F₁ u ≤ F₁ (-u)) → (∀ u : V, ‖u‖ = 1 → χ * F₂ u ≤ F₂ (-u)) →
      lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
        (fun u => gdata β F₁ u - 1) < ENNReal.ofReal δ →
      lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
        (fun u => gdata β F₂ u - 1) < ENNReal.ofReal δ →
      ∀ u : V, ‖u‖ = 1 → ENNReal.ofReal |F₁ u - F₂ u| ≤ ENNReal.ofReal C
        * lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
            (fun u => gdata β F₁ u - gdata β F₂ u) := by
  sorry

/-- **Uniqueness A.** Below the critical exponent, data close to `1` in the critical Lorentz
functional have at most one solution. -/
theorem uniqueness (hn : 4 ≤ finrank ℝ V) {K : Set ℝ} (hK : IsCompact K)
    (hK1 : K ⊆ Ioc 0 (1 - 2 / ((finrank ℝ V : ℝ) - 1))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β ∈ K, ∀ F₁ F₂ : V → ℝ, SupportC2 F₁ → SupportC2 F₂ →
      (∀ u : V, ‖u‖ = 1 → gdata β F₁ u = gdata β F₂ u) →
      lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
        (fun u => gdata β F₁ u - 1) < ENNReal.ofReal δ → F₁ = F₂ := by
  sorry

/-- **Uniqueness B.** For all exponents in a compact subset of `(0, 1)`, data close to `1` have
at most one solution in the class with a fixed reflection ratio. -/
theorem uniqueness_ratio (hn : 4 ≤ finrank ℝ V) {K : Set ℝ} (hK : IsCompact K)
    (hK1 : K ⊆ Ioo 0 1) {χ : ℝ} (hχ : 0 < χ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β ∈ K, ∀ F₁ F₂ : V → ℝ, SupportC2 F₁ → SupportC2 F₂ →
      (∀ u : V, ‖u‖ = 1 → χ * F₁ u ≤ F₁ (-u)) → (∀ u : V, ‖u‖ = 1 → χ * F₂ u ≤ F₂ (-u)) →
      (∀ u : V, ‖u‖ = 1 → gdata β F₁ u = gdata β F₂ u) →
      lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
        (fun u => gdata β F₁ u - 1) < ENNReal.ofReal δ → F₁ = F₂ := by
  sorry

end CriticalCurvature
