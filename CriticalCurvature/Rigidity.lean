module

public import CriticalCurvature.StrongMax

/-!
# Rigidity: the only solution of the limit equation is the unit ball
-/

@[expose] public section

open Set Metric Module Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Laplacian

namespace CriticalCurvature

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem auxW_homog {β : ℝ} {F : V → ℝ} (h : SupportC2 F) {r : ℝ} (hr : 0 < r) {x : V}
    (hx : x ≠ 0) : auxW β F (r • x) = auxW β F x := by
  have cx := cdOn_at h.smooth hx
  have cr := cdOn_at h.smooth (smul_ne_zero hr.ne' hx)
  have e1 : fderiv ℝ F (r • x) = fderiv ℝ F x := by
    ext e
    have := h.hom.dd e r hr x
    rw [sub_self, Real.rpow_zero, one_mul] at this
    exact this
  have e2 : fderiv ℝ (fderiv ℝ F) (r • x) = r⁻¹ • fderiv ℝ (fderiv ℝ F) x := by
    ext a b
    have := (h.hom.dd b).dd a r hr x
    rw [dd_dd_eq cx, dd_dd_eq cr, sub_self, zero_sub, Real.rpow_neg_one] at this
    exact this
  have key : ∀ A : V →L[ℝ] V →L[ℝ] ℝ, ‖r⁻¹ • A‖ = r⁻¹ * ‖A‖ := fun A => by
    have hr' := inv_pos.2 hr
    have le : ∀ (s : ℝ) (B : V →L[ℝ] V →L[ℝ] ℝ), 0 < s → ‖s • B‖ ≤ s * ‖B‖ := fun s B hs =>
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hs.le (norm_nonneg B)) fun v => by
        change ‖s • B v‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_assoc]
        exact mul_le_mul_of_nonneg_left (B.le_opNorm v) hs.le
    refine le_antisymm (le _ A hr') ?_
    have := le r (r⁻¹ • A) hr
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul] at this
    rwa [inv_mul_le_iff₀ hr]
  rw [auxW, auxW, e1, lamMax, lamMax, e2, key, h.homog r hr]
  field_simp

theorem limRhs_pos (hn : 2 ≤ finrank ℝ V) {β : ℝ} {F : V → ℝ} (h : SupportC2 F) {x : V}
    (hx : x ≠ 0) : 0 < limRhs β F x := by
  have : (2 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hn
  have h1 : (0 : ℝ) < finrank ℝ V - 1 := by linarith
  exact mul_pos h1 (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hx) _)
    (Real.rpow_pos_of_pos (h.pos x hx) _))

/-- The auxiliary function is constant. -/
theorem auxW_const (hn : 2 ≤ finrank ℝ V) {β : ℝ} (hβ : 0 < β ∧ β < 1) {F : V → ℝ}
    (h : SupportC2 F) (c4 : ContDiffOn ℝ 4 F {0}ᶜ) (eq : ∀ y, y ≠ 0 → Δ F y = limRhs β F y) :
    ∃ c, ∀ x, x ≠ 0 → auxW β F x = c := by
  have : Nontrivial V := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have cg : ContinuousOn (fun x => ‖fderiv ℝ F x‖) {0}ᶜ :=
    (h.smooth.continuousOn_fderiv_of_isOpen punct_open (by simp)).norm
  have cW : ContinuousOn (auxW β F) {0}ᶜ :=
    (h.smooth.continuousOn.mul (lamMax_cont h.smooth)).sub (continuousOn_const.mul (cg.pow 2))
  obtain ⟨x₁, hx₁, hmax⟩ := (isCompact_sphere (0 : V) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 zero_le_one)
    (cW.mono fun y hy => ne_zero_of_mem_sphere one_ne_zero ⟨y, hy⟩)
  have h1 : x₁ ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨x₁, hx₁⟩
  have hm : ∀ y, y ≠ 0 → auxW β F y ≤ auxW β F x₁ := fun y hy => by
    have hy0 := norm_pos_iff.2 hy
    rw [← auxW_homog h (inv_pos.2 hy0) hy]
    exact hmax (by simp [norm_smul, hy0.ne'])
  refine ⟨auxW β F x₁, fun x hx => ?_⟩
  refine const_of_loc ?_ cW h1 rfl (fun y hy hyc => ?_) hx
  · rw [← finrank_eq_rank]; exact_mod_cast (by omega : 1 < finrank ℝ V)
  · have cK : ContinuousAt (fun x => 6 * ‖fderiv ℝ F x‖ / F x) y :=
      (((continuousOn_const.mul cg).div h.smooth.continuousOn fun z hz => (h.pos z hz).ne').continuousAt
        (punct_open.mem_nhds hy))
    refine strong_max cW hm hy hyc (K := 6 * ‖fderiv ℝ F y‖ / F y + 1) ?_
    filter_upwards [cK.eventually_lt_const (lt_add_one _), punct_open.mem_nhds hy]
      with z hz hz0 φ cφ e0 hle
    have := visc_ineq hβ h c4 eq hz0 (by rw [eq z hz0]; exact limRhs_pos hn h hz0) cφ e0 hle
    nlinarith [norm_nonneg (fderiv ℝ φ z)]

/-- Where the Hessian has a second nonzero eigenvalue, the gradient is radial. -/
theorem grad_radial (hn : 2 ≤ finrank ℝ V) {β : ℝ} (hβ : 0 < β ∧ β < 1) {F : V → ℝ}
    (h : SupportC2 F) (c4 : ContDiffOn ℝ 4 F {0}ᶜ) (eq : ∀ y, y ≠ 0 → Δ F y = limRhs β F y)
    {x : V} (hx : x ≠ 0) (hlt : lamMax F x < Δ F x) (e : V) :
    dd F e x = F x / ‖x‖ ^ 2 * ⟪x, e⟫ := by
  have : Nontrivial V := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨c, hc⟩ := auxW_const hn hβ h c4 eq
  obtain ⟨p, hp⟩ : ∃ p : V, ∀ e, dd F e x = ⟪p, e⟫ :=
    ⟨(toDual ℝ V).symm (fderiv ℝ F x), fun e => by simp [dd]⟩
  obtain ⟨v, hv, hv1⟩ := exists_top h hx
  have hF := h.pos x hx
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hρ : 0 < Δ F x := by rw [eq x hx]; exact limRhs_pos hn h hx
  have m := rigidity_ineq hβ h c4 eq hx hρ (φ := fun _ => c) contDiffAt_const (hc x hx).symm (by
    filter_upwards [punct_open.mem_nhds hx] with y hy using (hc y hy).le) hp hv hv1
  have l0 : Δ (fun _ : V => c) x = 0 := by
    rw [lap_eq (stdOrthonormalBasis ℝ V) contDiffAt_const]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [show dd (fun _ : V => c) (stdOrthonormalBasis ℝ V i) = fun _ => 0 from
      funext fun y => dd_const _ _ _, dd_const]
  rw [l0, dd_const, dd_const] at m
  obtain ⟨a1, -⟩ := defect_nonneg h c4 hx hρ hp hv hv1
  have hβ1 := sub_pos.2 hβ.2
  have hβ0 := hβ.1
  have hd := sub_pos.2 hlt
  have k1 : 0 < (1 - β) * β * Δ F x / F x := by positivity
  have k2 : 0 < 2 * β * (Δ F x - lamMax F x) / F x := by positivity
  have m' : (1 - β) * β * Δ F x / F x * (‖p‖ ^ 2 - F x ^ 2 / ‖x‖ ^ 2 - ⟪p, v⟫ ^ 2)
      + 2 * β * (Δ F x - lamMax F x) / F x * ⟪p, v⟫ ^ 2 ≤ 0 := by
    refine le_trans (le_of_eq (by ring)) (m.trans (by simp))
  have g0 : ⟪p, v⟫ ^ 2 = 0 := by
    refine le_antisymm ?_ (sq_nonneg _)
    by_contra hh; push Not at hh
    linarith [mul_nonneg k1.le a1, mul_pos k2 hh]
  have g1 : ‖p‖ ^ 2 - F x ^ 2 / ‖x‖ ^ 2 = 0 := by
    rw [g0, sub_zero] at a1 m'
    refine le_antisymm ?_ a1
    by_contra hh; push Not at hh
    linarith [mul_pos k1 hh]
  have xp : ⟪p, x⟫ = F x := by
    rw [← hp, h.hom.euler ((cdOn_at h.smooth hx).differentiableAt (by simp)), one_mul]
  have g2 : ‖p - (F x / ‖x‖ ^ 2) • x‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, xp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have : F x ^ 2 / ‖x‖ ^ 2 = ‖p‖ ^ 2 := by linarith
    have e1 : (F x / ‖x‖ ^ 2) ^ 2 * ‖x‖ ^ 2 = F x ^ 2 / ‖x‖ ^ 2 := by field_simp
    have e2 : F x / ‖x‖ ^ 2 * F x = F x ^ 2 / ‖x‖ ^ 2 := by ring
    rw [e1, e2, this]; ring
  have g3 : p = (F x / ‖x‖ ^ 2) • x := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 g2))
  rw [hp, g3, real_inner_smul_left]

theorem exists_orth_pair (hn : 3 ≤ finrank ℝ V) (x v : V) :
    ∃ e : V, ‖e‖ = 1 ∧ ⟪x, e⟫ = 0 ∧ ⟪v, e⟫ = 0 := by
  classical
  let S : Submodule ℝ V := Submodule.span ℝ (({x, v} : Finset V) : Set V)
  have hS : finrank ℝ S ≤ 2 := (finrank_span_finset_le_card _).trans Finset.card_le_two
  have hne : Sᗮ ≠ ⊥ := fun hb => by
    have := S.finrank_add_finrank_orthogonal
    rw [hb, finrank_bot] at this; omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hs : ∀ y ∈ ({x, v} : Finset V), ⟪y, w⟫ = 0 := fun y hy =>
    (Submodule.mem_orthogonal S w).1 hw y (Submodule.subset_span hy)
  refine ⟨‖w‖⁻¹ • w, by simp [norm_smul, hw0], ?_, ?_⟩ <;>
    rw [real_inner_smul_right, hs _ (by simp), mul_zero]

/-- The unit ball is the only solution of the limit equation. -/
theorem rigidity (hn : 3 ≤ finrank ℝ V) {β : ℝ} (hβ : 0 < β ∧ β < 1) {F : V → ℝ}
    (h : SupportC2 F) (c4 : ContDiffOn ℝ 4 F {0}ᶜ) (eq : ∀ y, y ≠ 0 → Δ F y = limRhs β F y) :
    ∀ x, x ≠ 0 → F x = ‖x‖ := by
  have : Nontrivial V := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have cF := h.smooth.continuousOn
  -- the minimum of `F` on the unit sphere
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one)
    (cF.mono fun y hy => ne_zero_of_mem_sphere one_ne_zero ⟨y, hy⟩)
  have h0 : x₀ ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨x₀, hx₀⟩
  have n0 : ‖x₀‖ = 1 := by simpa using hx₀
  obtain ⟨c, hc⟩ : ∃ c, c = F x₀ := ⟨_, rfl⟩
  have c0 : 0 < c := hc ▸ h.pos _ h0
  have low : ∀ y, y ≠ 0 → c * ‖y‖ ≤ F y := fun y hy => by
    have hy0 := norm_pos_iff.2 hy
    have a : F x₀ ≤ F (‖y‖⁻¹ • y) := hmin (by simp [norm_smul, hy0.ne'])
    rw [h.homog _ (inv_pos.2 hy0), ← hc] at a
    calc c * ‖y‖ ≤ ‖y‖⁻¹ * F y * ‖y‖ := mul_le_mul_of_nonneg_right a hy0.le
      _ = F y := by field_simp
  let U : V → ℝ := fun y => F y * F y * (‖y‖ ^ 2)⁻¹
  have cU : ContDiffOn ℝ 2 U {0}ᶜ := (h.smooth.mul h.smooth).mul
    ((contDiff_norm_sq ℝ).contDiffOn.inv fun y hy => (pow_pos (norm_pos_iff.2 hy) 2).ne')
  have F1 : ∀ y, y ≠ 0 → ∀ e, HasDD F e y (dd F e y) := fun y hy e =>
    HasDD.of ((cdOn_at h.smooth hy).differentiableAt (by simp)) e
  have UC : ∀ y, y ≠ 0 → U y = c ^ 2 := fun y hy => by
    refine const_of_loc ?_ cU.continuousOn h0 (by simp only [U, n0, hc]; ring) (fun x hx hxc => ?_) hy
    · rw [← finrank_eq_rank]; exact_mod_cast (by omega : 1 < finrank ℝ V)
    have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hF := h.pos x hx
    have hxc' : F x * F x = c ^ 2 * ‖x‖ ^ 2 := by
      have : F x * F x * (‖x‖ ^ 2)⁻¹ = c ^ 2 := hxc
      rw [← this]; field_simp
    have hlt : lamMax F x < Δ F x := by
      obtain ⟨v, hv, hv1⟩ := exists_top h hx
      obtain ⟨e, he, hxe, hve⟩ := exists_orth_pair hn x v
      have cx := cdOn_at h.smooth hx
      have cn : ContDiffAt ℝ 2 (fun y : V => ‖y‖ ^ 2) x := (contDiff_norm_sq ℝ).contDiffAt
      have cG : ContDiffAt ℝ 2 (fun y => F y * F y - c ^ 2 * ‖y‖ ^ 2) x :=
        (cx.mul cx).sub (contDiffAt_const.mul cn)
      obtain ⟨t1, t2⟩ := min_test cG (by
        filter_upwards [punct_open.mem_nhds hx] with y hy
        rw [hxc', sub_self, sub_nonneg]
        have := low y hy
        nlinarith [mul_nonneg c0.le (norm_nonneg y)]) e
      have d1 : ∀ y, y ≠ 0 → HasDD (fun y => F y * F y - c ^ 2 * ‖y‖ ^ 2) e y
          (dd F e y * F y + F y * dd F e y - c ^ 2 * (2 * ⟪y, e⟫)) := fun y hy =>
        ((F1 y hy e).mul (F1 y hy e)).sub ((HasDD.normsq e y).cmul _)
      have ev : dd (fun y => F y * F y - c ^ 2 * ‖y‖ ^ 2) e =ᶠ[𝓝 x]
          fun y => dd F e y * F y + F y * dd F e y - c ^ 2 * (2 * ⟪y, e⟫) := by
        filter_upwards [punct_open.mem_nhds hx] with y hy using (d1 y hy).eq
      have d2 : HasDD (dd F e) e x (dd (dd F e) e x) :=
        HasDD.of ((cdAt_dd (k := 1) cx (by norm_num) e).differentiableAt (by simp)) e
      have d3 := (((d2.mul (F1 x hx e)).add ((F1 x hx e).mul d2)).sub
        (((HasDD.inner e e x).cmul 2).cmul (c ^ 2))).eq
      rw [(d1 x hx).eq, hxe] at t1
      rw [dd_congr ev, d3, real_inner_self_eq_norm_sq, he] at t2
      have t3 : dd F e x = 0 := by
        have : F x * dd F e x = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left hF.ne'
      rw [t3] at t2
      have t4 : 0 < dd (dd F e) e x := by
        by_contra hh; push Not at hh
        nlinarith [mul_nonneg hF.le (neg_nonneg.2 hh), pow_pos c0 2]
      have := lap_ge_pair h hx hv he hve
      linarith
    have evl : ∀ᶠ y in 𝓝 x, lamMax F y < Δ F y ∧ y ≠ 0 :=
      (((lamMax_cont h.smooth).continuousAt (punct_open.mem_nhds hx)).eventually_lt
        ((cont_lap h.smooth).continuousAt (punct_open.mem_nhds hx)) hlt).and (punct_open.mem_nhds hx)
    obtain ⟨r, r0, hB⟩ := Metric.eventually_nhds_iff_ball.1 evl
    have dU : ∀ y ∈ ball x r, DifferentiableAt ℝ U y := fun y hy =>
      (cdOn_at cU (hB y hy).2).differentiableAt (by simp)
    have gU : ∀ y ∈ ball x r, fderiv ℝ U y = 0 := fun y hy => by
      ext e
      have hy0 := (hB y hy).2
      have hyr : 0 < ‖y‖ := norm_pos_iff.2 hy0
      have := (((F1 y hy0 e).mul (F1 y hy0 e)).mul ((HasDD.normsq e y).inv (by positivity))).eq
      refine Eq.trans this ?_
      rw [grad_radial (by omega) hβ h c4 eq hy0 (hB y hy).1 e]
      change _ = (0 : ℝ)
      field_simp; ring
    filter_upwards [ball_mem_nhds x r0] with y hy
    rw [← hxc]
    exact (convex_ball x r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun z hz => (dU z hz).differentiableWithinAt)
      (fun z hz => by rw [fderivWithin_of_isOpen isOpen_ball hz, gU z hz]) hy (mem_ball_self r0)
  have FC : ∀ y, y ≠ 0 → F y * F y = c ^ 2 * ‖y‖ ^ 2 := fun y hy => by
    have hy0 := norm_pos_iff.2 hy
    have : F y * F y * (‖y‖ ^ 2)⁻¹ = c ^ 2 := UC y hy
    rw [← this]; field_simp
  -- the constant is one
  have hc1 : c = 1 := by
    let b := stdOrthonormalBasis ℝ V
    have cx := cdOn_at h.smooth h0
    have l1 := lap_mul b cx cx
    have ev : (fun y => F y * F y) =ᶠ[𝓝 x₀] fun y => c ^ 2 * ‖y‖ ^ 2 := by
      filter_upwards [punct_open.mem_nhds h0] with y hy using FC y hy
    have dF : ∀ e, dd F e x₀ = c * ⟪x₀, e⟫ := fun e => by
      have a := ((F1 x₀ h0 e).mul (F1 x₀ h0 e)).eq
      rw [dd_congr ev, ((HasDD.normsq e x₀).cmul _).eq, ← hc] at a
      have : c * (dd F e x₀ - c * ⟪x₀, e⟫) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left c0.ne']
    have l2 : Δ (fun y : V => c ^ 2 * ‖y‖ ^ 2) x₀ = 2 * c ^ 2 * finrank ℝ V := by
      rw [lap_eq b (contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt)]
      have : ∀ i, dd (dd (fun y : V => c ^ 2 * ‖y‖ ^ 2) (b i)) (b i) x₀ = 2 * c ^ 2 := fun i => by
        rw [show dd (fun y : V => c ^ 2 * ‖y‖ ^ 2) (b i) = fun y => c ^ 2 * (2 * ⟪y, b i⟫) from
          funext fun y => ((HasDD.normsq (b i) y).cmul _).eq,
          (((HasDD.inner (b i) (b i) x₀).cmul 2).cmul (c ^ 2)).eq, real_inner_self_eq_norm_sq,
          b.orthonormal.1 i]
        ring
      simp [this]; ring
    have l3 : ∑ i, dd F (b i) x₀ * dd F (b i) x₀ = c ^ 2 := by
      have : ∀ i, dd F (b i) x₀ * dd F (b i) x₀ = c ^ 2 * (⟪x₀, b i⟫ * ⟪x₀, b i⟫) := fun i => by
        rw [dF]; ring
      simp only [this, ← Finset.mul_sum, sum_inner_sq b, n0]; ring
    rw [(laplacian_congr_nhds ev).self_of_nhds, l2, l3, ← hc, eq x₀ h0, limRhs, n0, Real.one_rpow, one_mul, ← hc] at l1
    have hn' : (3 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hn
    have l4 : ((finrank ℝ V : ℝ) - 1) * (c * (c ^ (-β) - c)) = 0 := by linarith
    have l5 : c ^ (-β) = c := by
      have := (mul_eq_zero.1 l4).resolve_left (by linarith)
      linarith [(mul_eq_zero.1 this).resolve_left c0.ne']
    have l6 : c ^ (1 + β) = 1 := by
      rw [Real.rpow_add c0, Real.rpow_one]
      nth_rewrite 1 [← l5]
      rw [← Real.rpow_add c0]; simp
    have := Real.rpow_rpow_inv c0.le (by linarith [hβ.1] : 1 + β ≠ 0)
    rw [l6, Real.one_rpow] at this
    exact this.symm
  intro x hx
  have := FC x hx
  rw [hc1] at this
  have hF := h.pos x hx
  nlinarith [norm_nonneg x, norm_pos_iff.2 hx]

end CriticalCurvature
end
