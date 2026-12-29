module

public import CriticalCurvature.Main

/-!
# The statement for a general elementary symmetric function

`curvData j β F` is the prescribed function `h^β σ_j(∇²h + h I) / binom(m, j)`.  The statements
`StatementA j` and `StatementB j` are **definitions**.  In this library they are proved only for
`j = 1`, where they follow from `criticalStability` and `criticalStability_ratio`; for `j ≥ 2` they
are not proved here.
-/

@[expose] public section

open MeasureTheory Set Metric Module Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal ContDiff Laplacian

namespace CriticalCurvature

section defs
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The Hessian matrix in an orthonormal basis. -/
noncomputable def hessMatrix (F : V → ℝ) (x : V) :
    Matrix (Fin (finrank ℝ V)) (Fin (finrank ℝ V)) ℝ :=
  Matrix.of fun i k => dd (dd F (stdOrthonormalBasis ℝ V i)) (stdOrthonormalBasis ℝ V k) x

/-- `σ_j` of the Hessian, read off from the characteristic polynomial.  For a one-homogeneous `F`
the radial direction is in the kernel, so on the unit sphere this is `σ_j(∇²h + h I)`. -/
noncomputable def sigmaHess (j : ℕ) (F : V → ℝ) (x : V) : ℝ :=
  (-1) ^ j * (hessMatrix F x).charpoly.coeff (finrank ℝ V - j)

/-- The prescribed function `h^β σ_j(∇²h + h I) / binom(m, j)`. -/
noncomputable def curvData (j : ℕ) (β : ℝ) (F : V → ℝ) (u : V) : ℝ :=
  F u ^ β * sigmaHess j F u / ((finrank ℝ V - 1).choose j : ℝ)

theorem sigmaHess_one (hn : 1 ≤ finrank ℝ V) {F : V → ℝ} {x : V} (h : ContDiffAt ℝ 2 F x) :
    sigmaHess 1 F x = Δ F x := by
  have : Nonempty (Fin (finrank ℝ V)) := ⟨⟨0, hn⟩⟩
  have t := Matrix.trace_eq_neg_charpoly_coeff (hessMatrix F x)
  rw [Fintype.card_fin] at t
  rw [sigmaHess, pow_one, neg_one_mul, ← t, lap_eq (stdOrthonormalBasis ℝ V) h]
  rfl

theorem curvData_one (hn : 1 ≤ finrank ℝ V) (β : ℝ) {F : V → ℝ} (h : SupportC2 F) {x : V}
    (hx : x ≠ 0) : curvData 1 β F x = gdata β F x := by
  rw [curvData, gdata, sigmaHess_one hn (cdOn_at h.smooth hx), Nat.choose_one_right,
    Nat.cast_sub hn, Nat.cast_one]

end defs

section statements
variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Conclusion shared by the two statements. -/
def StabilityBound (j : ℕ) (β δ C : ℝ) (F₁ F₂ : V → ℝ) : Prop :=
  lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
    (fun u => curvData j β F₁ u - 1) < ENNReal.ofReal δ →
  lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
    (fun u => curvData j β F₂ u - 1) < ENNReal.ofReal δ →
  ∀ u : V, ‖u‖ = 1 → ENNReal.ofReal |F₁ u - F₂ u| ≤ ENNReal.ofReal C
    * lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
        (fun u => curvData j β F₁ u - curvData j β F₂ u)

/-- Case A for a general `j` with `1 ≤ j`, `2j < m`.  **Only a statement**; see `statementA_one`. -/
def StatementA (j : ℕ) : Prop :=
  1 ≤ j → 2 * j + 1 < finrank ℝ V → ∀ K : Set ℝ, IsCompact K →
    K ⊆ Ioc 0 (1 - 2 / ((finrank ℝ V : ℝ) - 1)) → ∀ l : ℝ, 0 < l →
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ β ∈ K, ∀ F₁ F₂ : V → ℝ, SupportC2 F₁ → SupportC2 F₂ →
      (∀ u, ‖u‖ = 1 → l ≤ curvData j β F₁ u) → (∀ u, ‖u‖ = 1 → l ≤ curvData j β F₂ u) →
      StabilityBound V j β δ C F₁ F₂

/-- Case B for a general `j` with `1 ≤ j`, `2j < m`.  **Only a statement**; see `statementB_one`. -/
def StatementB (j : ℕ) : Prop :=
  1 ≤ j → 2 * j + 1 < finrank ℝ V → ∀ K : Set ℝ, IsCompact K → K ⊆ Ioo 0 1 →
    ∀ l χ : ℝ, 0 < l → 0 < χ →
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ β ∈ K, ∀ F₁ F₂ : V → ℝ, SupportC2 F₁ → SupportC2 F₂ →
      (∀ u, ‖u‖ = 1 → l ≤ curvData j β F₁ u) → (∀ u, ‖u‖ = 1 → l ≤ curvData j β F₂ u) →
      (∀ u, ‖u‖ = 1 → χ * F₁ u ≤ F₁ (-u)) → (∀ u, ‖u‖ = 1 → χ * F₂ u ≤ F₂ (-u)) →
      StabilityBound V j β δ C F₁ F₂

variable {V} in
theorem stabilityBound_one (hn : 1 ≤ finrank ℝ V) {β δ C : ℝ} {F₁ F₂ : V → ℝ} (h1 : SupportC2 F₁)
    (h2 : SupportC2 F₂)
    (h : lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
        (fun u => gdata β F₁ u - 1) < ENNReal.ofReal δ →
      lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
        (fun u => gdata β F₂ u - 1) < ENNReal.ofReal δ →
      ∀ u : V, ‖u‖ = 1 → ENNReal.ofReal |F₁ u - F₂ u| ≤ ENNReal.ofReal C
        * lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
            (fun u => gdata β F₁ u - gdata β F₂ u)) : StabilityBound V 1 β δ C F₁ F₂ := by
  have e1 : ∀ u : sphere (0 : V) 1, curvData 1 β F₁ u = gdata β F₁ u := fun u =>
    curvData_one hn β h1 (sphere_ne_zero u)
  have e2 : ∀ u : sphere (0 : V) 1, curvData 1 β F₂ u = gdata β F₂ u := fun u =>
    curvData_one hn β h2 (sphere_ne_zero u)
  unfold StabilityBound
  simpa only [e1, e2] using h

/-- The case `j = 1` of statement A; the lower bound on the data is not used. -/
theorem statementA_one : StatementA V 1 := by
  intro _ hn K hK hK1 l _
  obtain ⟨δ, C, hδ, hC, h⟩ := criticalStability (V := V) (by omega) hK hK1
  exact ⟨δ, C, hδ, hC, fun β hβ F₁ F₂ h1 h2 _ _ =>
    stabilityBound_one (by omega) h1 h2 (h β hβ F₁ F₂ h1 h2)⟩

/-- The case `j = 1` of statement B; the lower bound on the data is not used. -/
theorem statementB_one : StatementB V 1 := by
  intro _ hn K hK hK1 l χ _ hχ
  obtain ⟨δ, C, hδ, hC, h⟩ := criticalStability_ratio (V := V) (by omega) hK hK1 hχ
  exact ⟨δ, C, hδ, hC, fun β hβ F₁ F₂ h1 h2 _ _ r1 r2 =>
    stabilityBound_one (by omega) h1 h2 (h β hβ F₁ F₂ h1 h2 r1 r2)⟩

end statements

end CriticalCurvature
end
