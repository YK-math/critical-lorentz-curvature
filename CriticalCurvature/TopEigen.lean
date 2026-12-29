module

public import CriticalCurvature.MinTest

/-!
# The largest eigenvalue of the Hessian
-/

@[expose] public section

open Set Metric Module Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Laplacian

namespace CriticalCurvature

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Largest eigenvalue of the (nonnegative) Hessian, as an operator norm. -/
noncomputable def lamMax {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (F : V → ℝ) (x : V) : ℝ := ‖fderiv ℝ (fderiv ℝ F) x‖

theorem lamMax_nonneg (F : V → ℝ) (x : V) : 0 ≤ lamMax F x := by
  unfold lamMax; positivity

theorem lamMax_cont {F : V → ℝ} (h : ContDiffOn ℝ 2 F {0}ᶜ) : ContinuousOn (lamMax F) {0}ᶜ :=
  ((h.fderiv_of_isOpen (m := 1) punct_open (by norm_num)).continuousOn_fderiv_of_isOpen punct_open
    (by simp)).norm

theorem hess_le_lamMax {F : V → ℝ} {x : V} (h : ContDiffAt ℝ 2 F x) (w : V) :
    dd (dd F w) w x ≤ lamMax F x * ‖w‖ ^ 2 := by
  rw [dd_dd_eq h]
  have := (fderiv ℝ (fderiv ℝ F) x).le_opNorm₂ w w
  refine (le_abs_self _).trans (this.trans (le_of_eq ?_))
  unfold lamMax; ring

variable [FiniteDimensional ℝ V]

theorem exists_top [Nontrivial V] {F : V → ℝ} (h : SupportC2 F) {x : V} (hx : x ≠ 0) :
    ∃ v : V, ‖v‖ = 1 ∧ dd (dd F v) v x = lamMax F x := by
  have cx := cdOn_at h.smooth hx
  have cq : Continuous fun w : V => dd (dd F w) w x := by
    simp only [dd_dd_eq cx]; fun_prop
  obtain ⟨v, hv, hmax⟩ := (isCompact_sphere (0 : V) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) cq.continuousOn
  have hv1 : ‖v‖ = 1 := by simpa using hv
  refine ⟨v, hv1, le_antisymm (by simpa [hv1] using hess_le_lamMax cx v) ?_⟩
  obtain ⟨L, hL⟩ : ∃ L, L = dd (dd F v) v x := ⟨_, rfl⟩
  have L0 : 0 ≤ L := hL ▸ hess_nonneg h.convex h.smooth hx v
  have hq : ∀ w : V, dd (dd F w) w x ≤ L * ‖w‖ ^ 2 := fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · rw [dd_dd_eq cx]; simp
    · have hp := norm_pos_iff.2 hw
      have := hmax (show ‖w‖⁻¹ • w ∈ sphere (0 : V) 1 by simp [norm_smul, hp.ne'])
      simp only [mem_ofPred_eq, ← hL] at this
      rw [dd_dd_smul_left cx, dd_smul_dir, ← mul_assoc, ← mul_inv,
        inv_mul_le_iff₀ (by positivity)] at this
      linarith [this, sq ‖w‖]
  rw [← hL]
  refine ContinuousLinearMap.opNorm_le_bound₂ _ L0 fun a b => ?_
  have h1 := hess_sq_le h.convex h.smooth hx b a
  rw [dd_dd_eq cx b a] at h1
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc _ ≤ _ := h1
    _ ≤ (L * ‖b‖ ^ 2) * (L * ‖a‖ ^ 2) := mul_le_mul (hq b) (hq a)
        (hess_nonneg h.convex h.smooth hx a) (by positivity)
    _ = _ := by ring

/-- A maximizing direction is an eigenvector. -/
theorem top_eigen {F : V → ℝ} (h : SupportC2 F) {x : V} (hx : x ≠ 0) {v : V} (hv : ‖v‖ = 1)
    (hv1 : dd (dd F v) v x = lamMax F x) (w : V) : dd (dd F v) w x = lamMax F x * ⟪v, w⟫ := by
  have cx := cdOn_at h.smooth hx
  have s := dd_comm cx v w
  have key : ∀ t : ℝ, 0 ≤ (lamMax F x * ‖w‖ ^ 2 - dd (dd F w) w x) * (t * t)
      + 2 * (lamMax F x * ⟪v, w⟫ - dd (dd F v) w x) * t + 0 := fun t => by
    have h1 := hess_le_lamMax cx (v + t • w)
    have h2 : ‖v + t • w‖ ^ 2 = 1 + 2 * t * ⟪v, w⟫ + t ^ 2 * ‖w‖ ^ 2 := by
      rw [norm_add_sq_real, hv, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have h3 : dd (dd F (v + t • w)) (v + t • w) x
        = lamMax F x + 2 * t * dd (dd F v) w x + t ^ 2 * dd (dd F w) w x := by
      rw [← hv1]
      simp only [dd_dd_eq cx] at s ⊢
      simp only [map_add, map_smul, clm_lin, smul_eq_mul]
      linear_combination (-t) * s
    rw [h2, h3] at h1
    linarith
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith [sq_nonneg (lamMax F x * ⟪v, w⟫ - dd (dd F v) w x)]

theorem hess_sq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {F : V → ℝ}
    (h : SupportC2 F) {x : V} (hx : x ≠ 0) :
    ∑ k, ∑ i, dd (dd F (b k)) (b i) x ^ 2 ≤ lamMax F x * Δ F x := by
  have cx := cdOn_at h.smooth hx
  rw [lap_eq b cx, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ i, dd (dd F (b k)) (b i) x ^ 2 := ⟨_, rfl⟩
  have s0 : 0 ≤ s := hs ▸ Finset.sum_nonneg fun i _ => sq_nonneg _
  let a : V := ∑ i, dd (dd F (b k)) (b i) x • b i
  have a1 : ‖a‖ ^ 2 = s := by
    rw [hs, ← real_inner_self_eq_norm_sq]
    simp only [a]
    rw [b.orthonormal.inner_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [sq]
  have a2 : dd (dd F (b k)) a x = s := by
    rw [hs]; simp only [a, dd, map_sum, map_smul, smul_eq_mul, sq]
  have h1 := hess_sq_le h.convex h.smooth hx (b k) a
  have h2 := hess_le_lamMax cx a
  have h3 := hess_nonneg h.convex h.smooth hx (b k)
  rw [a2] at h1
  rw [a1] at h2
  rw [← hs]
  rcases s0.eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_nonneg (lamMax_nonneg _ _) h3
  · have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 h3)
    by_contra! hc
    nlinarith

/-- Two orthonormal directions bound the trace from below. -/
theorem lap_ge_pair {F : V → ℝ} (h : SupportC2 F) {x : V} (hx : x ≠ 0) {v e : V} (hv : ‖v‖ = 1)
    (he : ‖e‖ = 1) (hve : ⟪v, e⟫ = 0) : dd (dd F v) v x + dd (dd F e) e x ≤ Δ F x := by
  classical
  have cx := cdOn_at h.smooth hx
  have ho : Orthonormal ℝ ((↑) : ({v, e} : Set V) → V) := by
    have hne : v ≠ e := by
      rintro rfl; rw [real_inner_self_eq_norm_sq, hv] at hve; norm_num at hve
    rw [orthonormal_subtype_iff_ite]
    have hev : ⟪e, v⟫ = 0 := by rw [real_inner_comm]; exact hve
    rintro a (rfl | rfl) c (rfl | rfl) <;>
      simp [hv, he, hve, hev, hne, hne.symm]
  have hne : v ≠ e := by
    rintro rfl; rw [real_inner_self_eq_norm_sq, hv] at hve; norm_num at hve
  obtain ⟨u, b, hu, hb⟩ := ho.exists_orthonormalBasis_extension
  let i : u := ⟨v, by exact_mod_cast hu (by simp)⟩
  let j : u := ⟨e, by exact_mod_cast hu (by simp)⟩
  have hij : i ≠ j := fun h => hne (congrArg Subtype.val h)
  have bi : b i = v := by rw [hb]
  have bj : b j = e := by rw [hb]
  rw [lap_eq b cx, ← bi, ← bj,
    ← Finset.sum_pair (f := fun k => dd (dd F (b k)) (b k) x) hij]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
    hess_nonneg h.convex h.smooth hx _

end CriticalCurvature
end
