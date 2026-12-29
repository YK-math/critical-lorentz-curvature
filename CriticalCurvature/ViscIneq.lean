module

public import CriticalCurvature.TopEigen
public import CriticalCurvature.Regularity

/-!
# The differential inequality for the largest eigenvalue

For a solution `F` of the limit equation the function
`W = F · λ_max(D²F) - (1-β)/2 · |∇F|²` satisfies a differential inequality with a good sign,
in the sense of test functions touching from above.  The variation of the maximizing direction is
`w(y) = v - ⟪y - x, v⟫ (∇F - F_v v) / F`.
-/

@[expose] public section

open Set Metric Module Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Laplacian

namespace CriticalCurvature

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The function to which the maximum principle is applied. -/
noncomputable def auxW {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (β : ℝ) (F : V → ℝ) (x : V) : ℝ := F x * lamMax F x - (1 - β) / 2 * ‖fderiv ℝ F x‖ ^ 2

theorem HasDD.inv {f : V → ℝ} {e x : V} {d : ℝ} (hf : HasDD f e x d) (h : f x ≠ 0) :
    HasDD (fun y => (f y)⁻¹) e x (-(f x ^ 2)⁻¹ * d) :=
  HasDD.comp (hasDerivAt_inv h) hf

theorem HasDD.rpow {f : V → ℝ} {e x : V} {d : ℝ} (hf : HasDD f e x d) (h : 0 < f x) (s : ℝ) :
    HasDD (fun y => f y ^ s) e x (f x ^ s * (s * d * (f x)⁻¹)) := by
  refine (HasDD.comp (φ := fun t => t ^ s) (Real.hasDerivAt_rpow_const (p := s) (Or.inl h.ne')) hf).congr ?_
  rw [Real.rpow_sub_one h.ne']; ring

variable [FiniteDimensional ℝ V]

/-- Logarithmic derivative of the right-hand side. -/
theorem HasDD.limRhs {β : ℝ} {F : V → ℝ} {x : V} (hx : x ≠ 0) (hp : 0 < F x) {e : V} {d : ℝ}
    (hF : HasDD F e x d) : HasDD (limRhs β F) e x
      (limRhs β F x * (-(1 - β) * (⟪x, e⟫ * (‖x‖ ^ 2)⁻¹) - β * (d * (F x)⁻¹))) := by
  have hn : ∀ y : V, y ≠ 0 → 0 < ‖y‖ ^ 2 := fun y hy => pow_pos (norm_pos_iff.2 hy) 2
  have e1 : ∀ y : V, ‖y‖ ^ (β - 1) = (‖y‖ ^ 2) ^ ((β - 1) / 2) := fun y => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
  have h1 := (HasDD.normsq e x).rpow (hn x hx) ((β - 1) / 2)
  have h2 := hF.rpow hp (-β)
  have ev : CriticalCurvature.limRhs β F =ᶠ[𝓝 x] fun y =>
      ((finrank ℝ V : ℝ) - 1) * ((‖y‖ ^ 2) ^ ((β - 1) / 2) * F y ^ (-β)) :=
    Eventually.of_forall fun y => by simp only [CriticalCurvature.limRhs, e1]
  refine (((h1.mul h2).cmul _).congr_fun ev).congr ?_
  simp only [CriticalCurvature.limRhs, e1]; ring

theorem sq_norm_fderiv {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (F : V → ℝ) (x : V) :
    ‖fderiv ℝ F x‖ ^ 2 = ∑ k, dd F (b k) x * dd F (b k) x := by
  obtain ⟨p, hp⟩ : ∃ p : V, ∀ e, fderiv ℝ F x e = ⟪p, e⟫ :=
    ⟨(toDual ℝ V).symm (fderiv ℝ F x), fun e => by simp⟩
  have h1 : fderiv ℝ F x = innerSL ℝ p := by ext e; simp [hp]
  rw [h1, innerSL_apply_norm, ← sum_inner_sq b p]
  exact Finset.sum_congr rfl fun k _ => by simp only [dd, hp]

/-- Second-order test with the rotating direction `v + ⟪y - x, v⟫ ζ`. -/
theorem second_test {β : ℝ} (hβ : 0 < β ∧ β < 1) {F : V → ℝ} (h : SupportC2 F)
    (c4 : ContDiffOn ℝ 4 F {0}ᶜ) {x : V} (hx : x ≠ 0) {φ : V → ℝ} (cφ : ContDiffAt ℝ 2 φ x)
    (h0 : φ x = auxW β F x) (hle : ∀ᶠ y in 𝓝 x, auxW β F y ≤ φ y) {p : V}
    (hp : ∀ e, dd F e x = ⟪p, e⟫) {v ζ : V} (hv : ‖v‖ = 1) (hv1 : dd (dd F v) v x = lamMax F x)
    (hζ : ⟪v, ζ⟫ = 0) :
    (∀ e, dd φ e x + (1 - β) * dd (dd F e) p x
        - (⟪p, e⟫ * lamMax F x + F x * dd (dd (dd F v) v) e x) = 0) ∧
    0 ≤ Δ φ x + (1 - β) * (lamMax F x * Δ F x + dd (Δ F) p x)
        - (Δ F x * lamMax F x + 2 * dd (dd (dd F v) v) p x + F x * dd (dd (Δ F) v) v x)
        + 2 * (‖ζ‖ ^ 2 * (F x * lamMax F x) - F x * dd (dd F ζ) ζ x)
        - 4 * (F x * dd (dd (dd F v) v) ζ x) := by
  let b := stdOrthonormalBasis ℝ V
  have cF := cdOn_at c4 hx
  have cF2 := cdOn_at h.smooth hx
  have c3 : ∀ e, ContDiffAt ℝ 3 (dd F e) x := fun e => cdAt_dd cF (by norm_num) e
  have c2 : ∀ a e, ContDiffAt ℝ 2 (dd (dd F a) e) x := fun a e => cdAt_dd (c3 a) (by norm_num) e
  have c32 : ∀ e, ContDiffAt ℝ 2 (dd F e) x := fun e => (c3 e).of_le (by norm_num)
  have sm : ∀ {k : ℕ∞ω} {f : V → ℝ}, ContDiffAt ℝ 2 f x → DifferentiableAt ℝ f x := fun c =>
    c.differentiableAt (by simp)
  set L := lamMax F x with hL
  let P : V → ℝ := fun y => φ y + (1 - β) / 2 * ∑ k, dd F (b k) y * dd F (b k) y
  let t : V → ℝ := fun y => ⟪y, v⟫ - ⟪x, v⟫
  let A : V → ℝ := fun y => ‖ζ‖ ^ 2 * P y - F y * dd (dd F ζ) ζ y
  let B : V → ℝ := fun y => 2 * (F y * dd (dd F v) ζ y)
  let N : V → ℝ := fun y => (P y - F y * dd (dd F v) v y) + (t y * (t y * A y) - t y * B y)
  have ct : ContDiffAt ℝ 2 t x :=
    ((contDiff_id.inner ℝ contDiff_const).sub contDiff_const).contDiffAt
  have cS : ContDiffAt ℝ 2 (fun y => ∑ k, dd F (b k) y * dd F (b k) y) x :=
    ContDiffAt.sum fun k _ => (c32 _).mul (c32 _)
  have cP : ContDiffAt ℝ 2 P x := cφ.add (contDiffAt_const.mul cS)
  have cA : ContDiffAt ℝ 2 A x := (contDiffAt_const.mul cP).sub (cF2.mul (c2 _ _))
  have cB : ContDiffAt ℝ 2 B x := contDiffAt_const.mul (cF2.mul (c2 _ _))
  have cN1 : ContDiffAt ℝ 2 (fun y => P y - F y * dd (dd F v) v y) x := cP.sub (cF2.mul (c2 _ _))
  have cN : ContDiffAt ℝ 2 N x := cN1.add ((ct.mul (ct.mul cA)).sub (ct.mul cB))
  have t0 : t x = 0 := sub_self _
  have Px : P x = F x * L := by
    simp only [P]
    rw [← sq_norm_fderiv, h0, auxW]; ring
  have eg := top_eigen h hx hv hv1
  have vζ : dd (dd F v) ζ x = 0 := by rw [eg, hζ, mul_zero]
  -- `N` is nonnegative and vanishes at `x`
  have N0 : N x = 0 := by simp only [N, t0, Px, hv1]; ring
  have Nn : ∀ᶠ y in 𝓝 x, N x ≤ N y := by
    filter_upwards [hle, punct_open.mem_nhds hx] with y hy hy0
    rw [N0]
    have cy := cdOn_at h.smooth hy0
    have h1 : F y * lamMax F y ≤ P y := by
      simp only [P]; rw [← sq_norm_fderiv]; rw [auxW] at hy; linarith
    have h2 := hess_le_lamMax cy (v + t y • ζ)
    have h3 : ‖v + t y • ζ‖ ^ 2 = 1 + t y ^ 2 * ‖ζ‖ ^ 2 := by
      rw [norm_add_sq_real, hv, real_inner_smul_right, hζ, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs]; ring
    have h4 : dd (dd F (v + t y • ζ)) (v + t y • ζ) y
        = dd (dd F v) v y + 2 * t y * dd (dd F v) ζ y + t y ^ 2 * dd (dd F ζ) ζ y := by
      have s := dd_comm cy v ζ
      simp only [dd_dd_eq cy] at s ⊢
      simp only [map_add, map_smul, clm_lin, smul_eq_mul]
      linear_combination (-t y) * s
    rw [h3, h4] at h2
    have hF := h.pos y hy0
    have h5 : 0 ≤ (P y - F y * lamMax F y) * (1 + t y ^ 2 * ‖ζ‖ ^ 2) :=
      mul_nonneg (by linarith) (by positivity)
    have h6 := mul_nonneg hF.le (sub_nonneg.2 h2)
    have : N y = (P y - F y * lamMax F y) * (1 + t y ^ 2 * ‖ζ‖ ^ 2)
        + F y * (lamMax F y * (1 + t y ^ 2 * ‖ζ‖ ^ 2)
          - (dd (dd F v) v y + 2 * t y * dd (dd F v) ζ y + t y ^ 2 * dd (dd F ζ) ζ y)) := by
      simp only [N, A, B]; ring
    rw [this]; linarith
  have hF1 : ∀ e, HasDD F e x ⟪p, e⟫ := fun e => ⟨cF2.differentiableAt (by simp), hp e⟩
  have T1 : ∀ e, HasDD (dd (dd F v) v) e x (dd (dd (dd F v) v) e x) := fun e =>
    HasDD.of ((c2 v v).differentiableAt (by simp)) e
  constructor
  · intro e
    have m := (min_test cN Nn e).1
    have dP : HasDD P e x (dd φ e x + (1 - β) * dd (dd F e) p x) := by
      have hS := HasDD.sum Finset.univ (f := fun k y => dd F (b k) y * dd F (b k) y) (e := e)
        (x := x) fun k _ => (HasDD.of ((c32 (b k)).differentiableAt (by simp)) e).mul
          (HasDD.of ((c32 (b k)).differentiableAt (by simp)) e)
      refine ((HasDD.of (cφ.differentiableAt (by simp)) e).add (hS.cmul ((1 - β) / 2))).congr ?_
      have e1 : dd (dd F e) p x = ∑ k, dd F (b k) x * dd (dd F (b k)) e x := by
        rw [← sum_inner_dd' b (dd F e) p x]
        exact Finset.sum_congr rfl fun k _ => by rw [hp, dd_comm cF2 e (b k)]
      rw [e1, Finset.mul_sum, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    have dt : HasDD t e x ⟪e, v⟫ :=
      ((HasDD.inner v e x).sub (HasDD.const ⟪x, v⟫ e x)).congr (sub_zero _)
    have dA := HasDD.of (cA.differentiableAt (by simp)) e
    have dB := HasDD.of (cB.differentiableAt (by simp)) e
    have := ((dP.sub ((hF1 e).mul (T1 e))).add ((dt.mul (dt.mul dA)).sub (dt.mul dB))).eq
    have m2 := this.symm.trans m
    rw [t0, hv1] at m2
    have Bx : B x = 0 := by simp only [B, vζ]; ring
    rw [Bx] at m2
    linarith
  · have m : 0 ≤ Δ N x := by
      rw [lap_eq b cN]
      exact Finset.sum_nonneg fun i _ => (min_test cN Nn (b i)).2
    have l1 : Δ N x = Δ P x - Δ (fun y => F y * dd (dd F v) v y) x + (2 * A x - 2 * dd B v x) := by
      have a1 := lap_aff2 (v := v) cA
      have a2 := lap_aff (v := v) cB
      rw [hv] at a1
      simp only [N]
      rw [lap_add' cN1 ((ct.mul (ct.mul cA)).sub (ct.mul cB)), lap_sub' cP (cF2.mul (c2 _ _)),
        lap_sub' (ct.mul (ct.mul cA)) (ct.mul cB)]
      simp only [t]
      rw [a1, a2]; ring
    have l2 : Δ (fun y => F y * dd (dd F v) v y) x
        = Δ F x * L + 2 * dd (dd (dd F v) v) p x + F x * dd (dd (Δ F) v) v x := by
      rw [lap_mul b cF2 (c2 v v), hv1]
      congr 2
      · congr 1
        rw [← sum_inner_dd' b (dd (dd F v) v) p x]
        exact Finset.sum_congr rfl fun k _ => by rw [hp]
      · rw [lap_dd (c3 v) v]
        have : Δ (dd F v) =ᶠ[𝓝 x] dd (Δ F) v := by
          filter_upwards [punct_open.mem_nhds hx] with y hy using
            lap_dd ((cdOn_at c4 hy).of_le (by norm_num)) v
        rw [dd_congr this]
    have l3 : Δ P x ≤ Δ φ x + (1 - β) * (L * Δ F x + dd (Δ F) p x) := by
      have a1 : Δ P x = Δ φ x + (1 - β) / 2 * Δ (fun y => ∑ k, dd F (b k) y * dd F (b k) y) x := by
        simp only [P]
        rw [lap_add' cφ (contDiffAt_const.mul cS)]
        congr 1
        exact laplacian_smul ((1 - β) / 2) cS
      have a2 : Δ (fun y => ∑ k, dd F (b k) y * dd F (b k) y) x
          = 2 * (∑ k, ∑ i, dd (dd F (b k)) (b i) x ^ 2) + 2 * dd (Δ F) p x := by
        have e1 : ∀ f : Fin (finrank ℝ V) → V → ℝ, (∀ k, ContDiffAt ℝ 2 (f k) x) →
            Δ (fun y => ∑ k, f k y) x = ∑ k, Δ (f k) x := fun f hf => by
          rw [lap_eq b (ContDiffAt.sum fun k _ => hf k)]
          simp only [fun k => lap_eq b (hf k)]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          have ev : dd (fun y => ∑ k, f k y) (b i) =ᶠ[𝓝 x] fun y => ∑ k, dd (f k) (b i) y := by
            have : ∀ᶠ y in 𝓝 x, ∀ k, DifferentiableAt ℝ (f k) y := by
              rw [eventually_all]
              intro k
              filter_upwards [((hf k).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)]
                with y hy using hy.differentiableAt (by simp)
            filter_upwards [this] with y hy using dd_sum _ (fun k _ => hy k) _
          rw [dd_congr ev, dd_sum _ fun k _ =>
            (cdAt_dd (k := 1) (hf k) (by norm_num) _).differentiableAt (by simp)]
        rw [e1 _ fun k => (c32 _).mul (c32 _), ← sum_inner_dd' b (Δ F) p x, Finset.mul_sum,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [lap_mul b (c32 _) (c32 _), lap_dd (cF.of_le (by norm_num)) (b k), hp, Finset.mul_sum,
          Finset.mul_sum]
        have : ∀ i, 2 * (dd (dd F (b k)) (b i) x * dd (dd F (b k)) (b i) x)
            = 2 * dd (dd F (b k)) (b i) x ^ 2 := fun i => by ring
        simp only [this]; ring
      have a3 := hess_sq_sum b h hx
      rw [a1, a2]
      nlinarith [mul_le_mul_of_nonneg_left a3 (by linarith [hβ.2] : 0 ≤ 1 - β)]
    have l4 : dd B v x = 2 * (F x * dd (dd (dd F v) v) ζ x) := by
      have := (((hF1 v).mul (HasDD.of ((c2 v ζ).differentiableAt (by simp)) v)).cmul 2).eq
      refine this.trans ?_
      rw [vζ, dd_comm (c32 v) ζ v]; ring
    have l5 : A x = ‖ζ‖ ^ 2 * (F x * L) - F x * dd (dd F ζ) ζ x := by simp only [A, Px]
    rw [l1, l2, l4, l5] at m
    linarith

end CriticalCurvature
end
