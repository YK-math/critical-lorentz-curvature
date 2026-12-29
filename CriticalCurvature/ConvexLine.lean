module

public import Mathlib

/-!
# One-dimensional variation of a nonnegative convex function

For differentiable convex `φ ≥ 0` on `ℝ` and any weight `G`,
`∫ |φ'| G(φ) ≤ 2 ∫_0^∞ G`. This replaces the truncation and dyadic argument for (E3).
-/

@[expose] public section

open MeasureTheory Set ENNReal

namespace CriticalCurvature

theorem lintegral_deriv_comp_le_of_injOn {φ : ℝ → ℝ} (hd : Differentiable ℝ φ)
    (h0 : ∀ x, 0 ≤ φ x) (G : ℝ → ℝ≥0∞) {s : Set ℝ} (hs : MeasurableSet s) (hi : InjOn φ s) :
    ∫⁻ x in s, ENNReal.ofReal |deriv φ x| * G (φ x) ≤ ∫⁻ y in Ici (0 : ℝ), G y := by
  rw [← lintegral_image_eq_lintegral_abs_deriv_mul hs
    (fun x _ => (hd x).hasDerivAt.hasDerivWithinAt) hi G]
  exact lintegral_mono_set (by rintro _ ⟨x, _, rfl⟩; exact h0 x)

/-- **Weighted variation bound for convex functions.** -/
theorem lintegral_deriv_convex_le {φ : ℝ → ℝ} (hc : ConvexOn ℝ univ φ)
    (hd : Differentiable ℝ φ) (h0 : ∀ x, 0 ≤ φ x) (G : ℝ → ℝ≥0∞) :
    ∫⁻ x, ENNReal.ofReal |deriv φ x| * G (φ x) ≤ 2 * ∫⁻ y in Ici (0 : ℝ), G y := by
  have hmono : Monotone (deriv φ) := by
    have := hc.monotoneOn_deriv (fun x _ => hd x)
    exact fun x y hxy => this (by simp) (by simp) hxy
  have mP : MeasurableSet {x | 0 < deriv φ x} := measurableSet_lt measurable_const hmono.measurable
  have mN : MeasurableSet {x | deriv φ x < 0} := measurableSet_lt hmono.measurable measurable_const
  have iP : InjOn φ {x | 0 < deriv φ x} := by
    have hord : OrdConnected {x | 0 < deriv φ x} :=
      ⟨fun x hx y _ z hz => lt_of_lt_of_le hx (hmono hz.1)⟩
    have : StrictMonoOn φ {x | 0 < deriv φ x} :=
      strictMonoOn_of_deriv_pos hord.convex hd.continuous.continuousOn
        fun x hx => interior_subset hx
    exact this.injOn
  have iN : InjOn φ {x | deriv φ x < 0} := by
    have hord : OrdConnected {x | deriv φ x < 0} :=
      ⟨fun x _ y hy z hz => lt_of_le_of_lt (hmono hz.2) hy⟩
    have : StrictAntiOn φ {x | deriv φ x < 0} :=
      strictAntiOn_of_deriv_neg hord.convex hd.continuous.continuousOn
        fun x hx => interior_subset hx
    exact this.injOn
  have mZ : MeasurableSet {x | deriv φ x = 0} :=
    measurableSet_eq_fun hmono.measurable measurable_const
  have cover : (univ : Set ℝ) ⊆ ({x | 0 < deriv φ x} ∪ {x | deriv φ x < 0}) ∪ {x | deriv φ x = 0} := by
    intro x _
    rcases lt_trichotomy (deriv φ x) 0 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  calc ∫⁻ x, ENNReal.ofReal |deriv φ x| * G (φ x)
      ≤ ∫⁻ x in ({x | 0 < deriv φ x} ∪ {x | deriv φ x < 0}) ∪ {x | deriv φ x = 0},
          ENNReal.ofReal |deriv φ x| * G (φ x) := by
        rw [← setLIntegral_univ]; exact lintegral_mono_set cover
    _ ≤ ((∫⁻ x in {x | 0 < deriv φ x}, ENNReal.ofReal |deriv φ x| * G (φ x))
        + (∫⁻ x in {x | deriv φ x < 0}, ENNReal.ofReal |deriv φ x| * G (φ x)))
        + ∫⁻ x in {x | deriv φ x = 0}, ENNReal.ofReal |deriv φ x| * G (φ x) :=
        le_trans (lintegral_union_le _ _ _) (by gcongr; exact lintegral_union_le _ _ _)
    _ ≤ ((∫⁻ y in Ici (0 : ℝ), G y) + (∫⁻ y in Ici (0 : ℝ), G y)) + 0 := by
        refine add_le_add (add_le_add (lintegral_deriv_comp_le_of_injOn hd h0 G mP iP)
          (lintegral_deriv_comp_le_of_injOn hd h0 G mN iN)) ?_
        rw [setLIntegral_congr_fun (g := fun _ => 0) mZ]
        · simp
        · intro x hx; simp [mem_ofPred.1 hx]
    _ = _ := by rw [add_zero, two_mul]

end CriticalCurvature
end
