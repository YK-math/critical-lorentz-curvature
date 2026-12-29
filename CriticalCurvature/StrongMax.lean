module

public import CriticalCurvature.ViscIneq

/-!
# The rigidity inequality and a strong maximum principle for touching test functions
-/

@[expose] public section

open Set Metric Module Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Laplacian

namespace CriticalCurvature

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem lamMax_pos {F : V → ℝ} (h : SupportC2 F) {x : V} (hx : x ≠ 0) (hρ : 0 < Δ F x) :
    0 < lamMax F x := by
  have cF := cdOn_at h.smooth hx
  refine lt_of_le_of_ne (lamMax_nonneg F x) fun h0 => ?_
  rw [lap_eq (stdOrthonormalBasis ℝ V) cF] at hρ
  have : ∑ i, dd (dd F (stdOrthonormalBasis ℝ V i)) (stdOrthonormalBasis ℝ V i) x ≤ 0 :=
    Finset.sum_nonpos fun i _ => by
      have := hess_le_lamMax cF (stdOrthonormalBasis ℝ V i); rwa [← h0, zero_mul] at this
  linarith

theorem top_orth {F : V → ℝ} (h : SupportC2 F) {x : V} (hx : x ≠ 0) (hρ : 0 < Δ F x) {v : V}
    (hv : ‖v‖ = 1) (hv1 : dd (dd F v) v x = lamMax F x) : ⟪x, v⟫ = 0 := by
  have := top_eigen h hx hv hv1 x
  rw [hess_radial h.hom h.smooth hx, real_inner_comm] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (lamMax_pos h hx hρ).ne'

theorem rigidity_ineq {β : ℝ} (hβ : 0 < β ∧ β < 1) {F : V → ℝ} (h : SupportC2 F)
    (c4 : ContDiffOn ℝ 4 F {0}ᶜ) (eq : ∀ y, y ≠ 0 → Δ F y = limRhs β F y) {x : V} (hx : x ≠ 0)
    (hρ : 0 < Δ F x)
    {φ : V → ℝ} (cφ : ContDiffAt ℝ 2 φ x)
    (h0 : φ x = auxW β F x) (hle : ∀ᶠ y in 𝓝 x, auxW β F y ≤ φ y) {p : V}
    (hp : ∀ e, dd F e x = ⟪p, e⟫) {v : V} (hv : ‖v‖ = 1) (hv1 : dd (dd F v) v x = lamMax F x) :
    (1 - β) * β * Δ F x * (‖p‖ ^ 2 - F x ^ 2 / ‖x‖ ^ 2 - ⟪p, v⟫ ^ 2) / F x
      + 2 * β * (Δ F x - lamMax F x) * ⟪p, v⟫ ^ 2 / F x
      ≤ Δ φ x + 4 / F x * dd φ (p - ⟪p, v⟫ • v) x - 2 / F x * dd φ p x := by
  have cF := cdOn_at h.smooth hx
  have hF := h.pos x hx
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hh : Homog 1 F := fun r hr x => by rw [Real.rpow_one]; exact h.homog r hr x
  have vv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have eg := top_eigen h hx hv hv1
  have xv : ⟪x, v⟫ = 0 := top_orth h hx hρ hv hv1
  have xp : ⟪x, p⟫ = F x := by
    rw [real_inner_comm, ← hp, hh.euler (cF.differentiableAt (by simp)), one_mul]
  obtain ⟨g, hg⟩ : ∃ g, g = ⟪p, v⟫ := ⟨_, rfl⟩
  rw [← hg]
  have hζ0 : ⟪v, -(F x)⁻¹ • (p - g • v)⟫ = 0 := by
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, vv, real_inner_comm, ← hg]
    ring
  obtain ⟨s1, s2⟩ := second_test hβ h c4 hx cφ h0 hle hp hv hv1 hζ0
  -- directional derivatives are linear in the direction
  have lin : ∀ f : V → ℝ, dd f (-(F x)⁻¹ • (p - g • v)) x
      = -(F x)⁻¹ * (dd f p x - g * dd f v x) := fun f => by simp [dd]
  have lin2 : dd φ (p - g • v) x = dd φ p x - g * dd φ v x := by simp [dd]
  have Bvp : dd (dd F v) p x = lamMax F x * g := by rw [eg, real_inner_comm, ← hg]
  have Bpv : dd (dd F p) v x = lamMax F x * g := by rw [dd_comm cF, Bvp]
  have Bz : ∀ e, dd (dd F (-(F x)⁻¹ • (p - g • v))) e x
      = -(F x)⁻¹ * (dd (dd F p) e x - g * dd (dd F v) e x) := fun e => by
    simp [dd_dd_eq cF]
  have Nz : ‖-(F x)⁻¹ • (p - g • v)‖ ^ 2 = (F x)⁻¹ ^ 2 * (‖p‖ ^ 2 - g ^ 2) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_sq_real, real_inner_smul_right,
      ← hg, norm_smul, hv, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have Bnn : 0 ≤ dd (dd F p) p x - lamMax F x * g ^ 2 := by
    have := hess_nonneg h.convex h.smooth hx (p - g • v)
    have e : dd (dd F (p - g • v)) (p - g • v) x = dd (dd F p) p x - lamMax F x * g ^ 2 := by
      have a1 := dd_dd_eq cF p v
      have a2 := dd_dd_eq cF v p
      have a3 := dd_dd_eq cF v v
      rw [Bpv] at a1; rw [Bvp] at a2; rw [hv1] at a3
      rw [dd_dd_eq cF, dd_dd_eq cF]
      simp only [map_sub, map_smul, smul_eq_mul]
      have : ∀ (S T : V →L[ℝ] ℝ) (c : ℝ) (a : V), (S - c • T) a = S a - c * T a :=
        fun _ _ _ _ => rfl
      rw [this, this, ← a1, ← a2, ← a3]; ring
    rwa [e] at this
  -- derivatives of the right-hand side
  have ev : Δ F =ᶠ[𝓝 x] limRhs β F := by
    filter_upwards [punct_open.mem_nhds hx] with y hy using eq y hy
  have F1 : ∀ y, y ≠ 0 → ∀ e, HasDD F e y (dd F e y) := fun y hy e =>
    HasDD.of ((cdOn_at h.smooth hy).differentiableAt (by simp)) e
  have Rp : dd (Δ F) p x = Δ F x * (-(1 - β) * (F x * (‖x‖ ^ 2)⁻¹) - β * (‖p‖ ^ 2 * (F x)⁻¹)) := by
    rw [dd_congr ev, (HasDD.limRhs hx hF (F1 x hx p)).eq, hp, xp, real_inner_self_eq_norm_sq,
      eq x hx]
  have Rvv : dd (dd (Δ F) v) v x = Δ F x * (β ^ 2 * g ^ 2 / F x ^ 2 - (1 - β) / ‖x‖ ^ 2
      - β * lamMax F x / F x + β * g ^ 2 / F x ^ 2) := by
    have e1 : dd (Δ F) v =ᶠ[𝓝 x] fun y => limRhs β F y *
        (-(1 - β) * (⟪y, v⟫ * (‖y‖ ^ 2)⁻¹) - β * (dd F v y * (F y)⁻¹)) := by
      filter_upwards [ev.eventuallyEq_nhds, punct_open.mem_nhds hx] with y hy hy0
      rw [dd_congr hy, (HasDD.limRhs hy0 (h.pos y hy0) (F1 y hy0 v)).eq]
    have d1 := HasDD.limRhs (β := β) hx hF (F1 x hx v)
    have d2 := (HasDD.inner v v x).mul ((HasDD.normsq v x).inv (by positivity))
    have d3 : HasDD (dd F v) v x (lamMax F x) :=
      ⟨(cdAt_dd (k := 1) cF (by norm_num) v).differentiableAt (by simp), hv1⟩
    have d4 := d3.mul ((F1 x hx v).inv hF.ne')
    have := (d1.mul ((d2.cmul (-(1 - β))).sub (d4.cmul β))).eq
    rw [dd_congr e1]
    refine this.trans ?_
    rw [xv, vv, hp, ← hg, eq x hx]
    field_simp
    ring
  have sp := s1 p
  have sz := s1 (-(F x)⁻¹ • (p - g • v))
  rw [real_inner_self_eq_norm_sq] at sp
  have ip : ⟪p, -(F x)⁻¹ • (p - g • v)⟫ = -(F x)⁻¹ * (‖p‖ ^ 2 - g ^ 2) := by
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      ← hg]; ring
  have dBz : dd (dd F (-(F x)⁻¹ • (p - g • v))) p x
      = -(F x)⁻¹ * (dd (dd F p) p x - lamMax F x * g ^ 2) := by rw [Bz, Bvp]; ring
  have dBzz : dd (dd F (-(F x)⁻¹ • (p - g • v))) (-(F x)⁻¹ • (p - g • v)) x
      = (F x)⁻¹ ^ 2 * (dd (dd F p) p x - lamMax F x * g ^ 2) := by
    rw [lin, dBz, Bz, Bpv, hv1]; ring
  rw [dBz, ip, lin φ] at sz
  rw [Nz, dBzz, Rp, Rvv] at s2
  rw [lin2]
  generalize dd (dd (dd F v) v) (-(F x)⁻¹ • (p - g • v)) x = Tz at sz s2
  generalize dd (dd (dd F v) v) p x = Tp at sp s2
  generalize dd (dd F p) p x = Bpp at *
  generalize dd φ p x = fp at *
  generalize dd φ v x = fv at *
  generalize Δ φ x = D at *
  generalize Δ F x = ρ at *
  generalize lamMax F x = L at *
  generalize F x = f at *
  generalize ‖p‖ ^ 2 = P2 at *
  generalize ‖x‖ = r at *
  have hTp : Tp = (fp + (1 - β) * Bpp - P2 * L) / f := by field_simp; linarith
  have hTz : f * Tz = -f⁻¹ * (fp - g * fv) + (1 - β) * (-f⁻¹ * (Bpp - L * g ^ 2))
      - -f⁻¹ * (P2 - g ^ 2) * L := by linarith
  rw [hTz, hTp] at s2
  have h9 : 0 ≤ 2 * β * (Bpp - L * g ^ 2) / f := by have := hβ.1; positivity
  rw [← sub_nonneg]
  refine (add_nonneg s2 h9).trans (le_of_eq ?_)
  field_simp
  ring

theorem defect_nonneg {F : V → ℝ} (h : SupportC2 F)
    (_c4 : ContDiffOn ℝ 4 F {0}ᶜ) {x : V} (hx : x ≠ 0)
    (hρ : 0 < Δ F x) {p : V}
    (hp : ∀ e, dd F e x = ⟪p, e⟫) {v : V} (hv : ‖v‖ = 1) (hv1 : dd (dd F v) v x = lamMax F x) :
    0 ≤ ‖p‖ ^ 2 - F x ^ 2 / ‖x‖ ^ 2 - ⟪p, v⟫ ^ 2 ∧ lamMax F x ≤ Δ F x := by
  have cF := cdOn_at h.smooth hx
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have xv := top_orth h hx hρ hv hv1
  have xp : ⟪p, x⟫ = F x := by
    rw [← hp, h.hom.euler (cF.differentiableAt (by simp)), one_mul]
  constructor
  · have := sq_nonneg ‖p - (F x / ‖x‖ ^ 2) • x - ⟪p, v⟫ • v‖
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_left, xv, xp, norm_smul,
      norm_smul, hv, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at this
    have e : (F x / ‖x‖ ^ 2) ^ 2 * ‖x‖ ^ 2 = F x ^ 2 / ‖x‖ ^ 2 := by field_simp
    have e2 : F x / ‖x‖ ^ 2 * F x = F x ^ 2 / ‖x‖ ^ 2 := by ring
    rw [e, e2] at this
    nlinarith
  · have := lap_ge_pair h hx hv (e := ‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hr.ne']) (by rw [real_inner_smul_right, real_inner_comm, xv, mul_zero])
    have h2 := hess_nonneg h.convex h.smooth hx (‖x‖⁻¹ • x)
    linarith

/-- The inequality in the form used by the maximum principle. -/
theorem visc_ineq [Nontrivial V] {β : ℝ} (hβ : 0 < β ∧ β < 1) {F : V → ℝ} (h : SupportC2 F)
    (c4 : ContDiffOn ℝ 4 F {0}ᶜ) (eq : ∀ y, y ≠ 0 → Δ F y = limRhs β F y) {x : V} (hx : x ≠ 0)
    (hρ : 0 < Δ F x)
    {φ : V → ℝ} (cφ : ContDiffAt ℝ 2 φ x)
    (h0 : φ x = auxW β F x) (hle : ∀ᶠ y in 𝓝 x, auxW β F y ≤ φ y) :
    0 ≤ Δ φ x + 6 * ‖fderiv ℝ F x‖ / F x * ‖fderiv ℝ φ x‖ := by
  obtain ⟨p, hp⟩ : ∃ p : V, ∀ e, fderiv ℝ F x e = ⟪p, e⟫ :=
    ⟨(toDual ℝ V).symm (fderiv ℝ F x), fun e => by simp⟩
  have np : ‖fderiv ℝ F x‖ = ‖p‖ := by
    have : fderiv ℝ F x = innerSL ℝ p := by ext e; simp [hp]
    rw [this, innerSL_apply_norm]
  obtain ⟨v, hv, hv1⟩ := exists_top h hx
  have m := rigidity_ineq hβ h c4 eq hx hρ cφ h0 hle hp hv hv1
  have hF := h.pos x hx
  obtain ⟨a1, a2⟩ := defect_nonneg h c4 hx hρ hp hv hv1
  have b1 : 0 ≤ (1 - β) * β * Δ F x * (‖p‖ ^ 2 - F x ^ 2 / ‖x‖ ^ 2 - ⟪p, v⟫ ^ 2) / F x := by
    have := hβ.1; have := sub_nonneg.2 hβ.2.le; positivity
  have b2 : 0 ≤ 2 * β * (Δ F x - lamMax F x) * ⟪p, v⟫ ^ 2 / F x := by
    have := hβ.1; have := sub_nonneg.2 a2; positivity
  have G : ‖p - ⟪p, v⟫ • v‖ ≤ ‖p‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hv, Real.norm_eq_abs, mul_one, sq_abs]
    nlinarith [sq_nonneg ⟪p, v⟫]
  have c1 : dd φ (p - ⟪p, v⟫ • v) x ≤ ‖fderiv ℝ φ x‖ * ‖p‖ :=
    (le_abs_self _).trans (((fderiv ℝ φ x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left G (norm_nonneg _)))
  have c2 : -dd φ p x ≤ ‖fderiv ℝ φ x‖ * ‖p‖ :=
    (neg_le_abs _).trans ((fderiv ℝ φ x).le_opNorm _)
  have d1 := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ 4 / F x)
  have d2 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ 2 / F x)
  rw [np]
  have : 6 * ‖p‖ / F x * ‖fderiv ℝ φ x‖
      = 4 / F x * (‖fderiv ℝ φ x‖ * ‖p‖) + 2 / F x * (‖fderiv ℝ φ x‖ * ‖p‖) := by ring
  rw [this]; linarith

section smp

theorem hasDD_distsq (z e x : V) : HasDD (fun y : V => ‖y - z‖ ^ 2) e x (2 * ⟪x - z, e⟫) := by
  have h := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z).norm_sq
  refine ⟨h.differentiableAt, ?_⟩
  have := h.fderiv
  simp only [id] at this
  rw [dd, this]; simp [inner_sub_left]

theorem lap_gauss (α : ℝ) (z x : V) : Δ (fun y : V => Real.exp (-α * ‖y - z‖ ^ 2)) x
    = Real.exp (-α * ‖x - z‖ ^ 2) * (4 * α ^ 2 * ‖x - z‖ ^ 2 - 2 * α * finrank ℝ V) := by
  let b := stdOrthonormalBasis ℝ V
  have cg : ContDiff ℝ 2 fun y : V => Real.exp (-α * ‖y - z‖ ^ 2) :=
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).exp
  have d1 : ∀ e y, HasDD (fun y : V => Real.exp (-α * ‖y - z‖ ^ 2)) e y
      (Real.exp (-α * ‖y - z‖ ^ 2) * (-α * (2 * ⟪y - z, e⟫))) := fun e y =>
    HasDD.comp (φ := Real.exp) (Real.hasDerivAt_exp _) ((hasDD_distsq z e y).cmul (-α))
  have d2 : ∀ e, ‖e‖ = 1 → dd (dd (fun y : V => Real.exp (-α * ‖y - z‖ ^ 2)) e) e x
      = Real.exp (-α * ‖x - z‖ ^ 2) * (4 * α ^ 2 * (⟪x - z, e⟫ * ⟪x - z, e⟫) - 2 * α) :=
    fun e he => by
    have e1 : dd (fun y : V => Real.exp (-α * ‖y - z‖ ^ 2)) e
        = fun y => Real.exp (-α * ‖y - z‖ ^ 2) * (-α * (2 * (⟪y, e⟫ - ⟪z, e⟫))) :=
      funext fun y => by rw [(d1 e y).eq, inner_sub_left]
    rw [e1]
    have := ((d1 e x).mul ((((HasDD.inner e e x).sub (HasDD.const ⟪z, e⟫ e x)).cmul 2).cmul (-α))).eq
    refine this.trans ?_
    rw [real_inner_self_eq_norm_sq, he, inner_sub_left]; ring
  rw [lap_eq b cg.contDiffAt, Finset.sum_congr rfl fun i _ => d2 (b i) (b.orthonormal.1 i),
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_inner_sq b]
  simp; ring

theorem fderiv_gauss_le {α : ℝ} (hα : 0 ≤ α) (z x : V) :
    ‖fderiv ℝ (fun y : V => Real.exp (-α * ‖y - z‖ ^ 2)) x‖
      ≤ Real.exp (-α * ‖x - z‖ ^ 2) * (2 * α * ‖x - z‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  have := (HasDD.comp (φ := Real.exp) (Real.hasDerivAt_exp _) ((hasDD_distsq z e x).cmul (-α))).eq
  rw [dd] at this
  rw [this, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hα, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith [mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (x - z) e) hα]

/-- Strong maximum principle for test functions touching from above. -/
theorem strong_max {W : V → ℝ} (cW : ContinuousOn W {0}ᶜ) {c : ℝ} (hm : ∀ y, y ≠ 0 → W y ≤ c)
    {x₁ : V} (h1 : x₁ ≠ 0) (hc : W x₁ = c) {K : ℝ}
    (hv : ∀ᶠ x in 𝓝 x₁, ∀ φ : V → ℝ, ContDiffAt ℝ 2 φ x → φ x = W x → (∀ᶠ y in 𝓝 x, W y ≤ φ y) →
      0 ≤ Δ φ x + K * ‖fderiv ℝ φ x‖) : ∀ᶠ y in 𝓝 x₁, W y = c := by
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1 (hv.and (punct_open.mem_nhds h1))
  by_contra hne
  have : ∃ᶠ y in 𝓝 x₁, W y ≠ c := not_eventually.1 hne
  obtain ⟨y, hyc, hy⟩ := (this.and_eventually (ball_mem_nhds x₁ (by positivity : 0 < r / 8))).exists
  replace hy : dist y x₁ < r / 8 := hy
  -- the nearest point of the contact set
  obtain ⟨q, ⟨hq1, hq2⟩, hq3⟩ : ∃ q ∈ closedBall x₁ (r / 4) ∩ W ⁻¹' {c},
      ∀ p ∈ closedBall x₁ (r / 4) ∩ W ⁻¹' {c}, dist q y ≤ dist p y := by
    have hcl : IsCompact (closedBall x₁ (r / 4) ∩ W ⁻¹' {c}) := by
      refine (isCompact_closedBall x₁ (r / 4)).of_isClosed_subset ?_ inter_subset_left
      refine ContinuousOn.preimage_isClosed_of_isClosed (cW.mono fun p hp => ?_) isClosed_closedBall
        isClosed_singleton
      exact (hB p (closedBall_subset_ball (by linarith) hp)).2
    obtain ⟨q, hq, hq3⟩ := hcl.exists_isMinOn ⟨x₁, mem_closedBall_self (by positivity), hc⟩
      (f := fun p => dist p y) (by fun_prop)
    exact ⟨q, hq, fun p hp => hq3 hp⟩
  have hqc : W q = c := hq2
  obtain ⟨d, hd⟩ : ∃ d, d = dist q y := ⟨_, rfl⟩
  have d0 : 0 < d := hd ▸ dist_pos.2 fun h => hyc (h ▸ hqc)
  have d1 : d < r / 8 := by
    have := hq3 x₁ ⟨mem_closedBall_self (by positivity), hc⟩
    rw [dist_comm x₁] at this; linarith
  have qx : dist q x₁ ≤ r / 4 := hq1
  have inside : ∀ p, dist p y < d → W p < c := fun p hp => by
    have px : dist p x₁ ≤ r / 4 := by linarith [dist_triangle p y x₁]
    refine lt_of_le_of_ne (hm p (hB p (by rw [mem_ball]; linarith)).2) fun h => ?_
    have := hq3 p ⟨px, h⟩
    linarith
  -- the inner ball
  let z : V := (2 : ℝ)⁻¹ • (y + q)
  have zq : dist q z = d / 2 := by
    have : q - z = (2 : ℝ)⁻¹ • (q - y) := by
      simp only [z]; module
    rw [dist_eq_norm, this, norm_smul, hd, dist_eq_norm]; norm_num; ring
  have zy : dist z y = d / 2 := by
    have : z - y = (2 : ℝ)⁻¹ • (q - y) := by
      simp only [z]; module
    rw [dist_eq_norm, this, norm_smul, hd, dist_eq_norm]; norm_num; ring
  have strict : ∀ p, dist p z ≤ d / 2 → p ≠ q → W p < c := fun p hp hpq => by
    refine inside p ?_
    by_contra hge
    push Not at hge
    have t := dist_triangle p z y
    have e1 : dist p z = d / 2 := by linarith
    -- equality in the triangle inequality, through the parallelogram identity
    apply hpq
    have a1 : ‖p - z‖ = d / 2 := by rw [← dist_eq_norm, e1]
    have a2 : ‖z - y‖ = d / 2 := by rw [← dist_eq_norm, zy]
    have a3 : d ≤ ‖(p - z) + (z - y)‖ := by rw [sub_add_sub_cancel, ← dist_eq_norm]; exact hge
    have a4 := parallelogram_law_with_norm ℝ (p - z) (z - y)
    have a5 : ‖(p - z) - (z - y)‖ = 0 := by
      have : ‖(p - z) - (z - y)‖ * ‖(p - z) - (z - y)‖ ≤ 0 := by
        rw [a1, a2] at a4; nlinarith
      nlinarith [norm_nonneg ((p - z) - (z - y))]
    have a6 : (p - z) - (z - y) = p - q := by simp only [z]; module
    rw [a6] at a5
    exact sub_eq_zero.1 (norm_eq_zero.1 a5)
  obtain ⟨R, hR⟩ : ∃ R, R = d / 2 := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  rw [← hR] at zq strict
  obtain ⟨α, hα⟩ : ∃ α, α = 2 * (finrank ℝ V + |K| * (3 * R / 2) + 1) / R ^ 2 := ⟨_, rfl⟩
  have α0 : 0 < α := by rw [hα]; positivity
  have αR : α * R ^ 2 = 2 * (finrank ℝ V + |K| * (3 * R / 2) + 1) := by rw [hα]; field_simp
  let G : V → ℝ := fun x => Real.exp (-α * ‖x - z‖ ^ 2)
  have cG : ContDiff ℝ 2 G := (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).exp
  let g₀ := Real.exp (-α * R ^ 2)
  have Gq : G q = g₀ := by simp only [G, g₀]; rw [← dist_eq_norm, zq]
  have near : ∀ p, dist p q ≤ R / 2 → p ∈ ball x₁ r := fun p hp => by
    rw [mem_ball]; linarith [dist_triangle p q x₁]
  -- a gap on the part of the small sphere inside the closed ball
  obtain ⟨c', hc', hgap⟩ : ∃ c' < c, ∀ p ∈ sphere q (R / 2) ∩ closedBall z R, W p ≤ c' := by
    have hK : IsCompact (sphere q (R / 2) ∩ closedBall z R) :=
      (isCompact_sphere q (R / 2)).inter_right isClosed_closedBall
    have sK : sphere q (R / 2) ∩ closedBall z R ⊆ {0}ᶜ := fun p hp =>
      (hB p (near p (mem_sphere.1 hp.1).le)).2
    have cK : ContinuousOn (fun p => -W p) (sphere q (R / 2) ∩ closedBall z R) := (cW.mono sK).neg
    obtain ⟨a, ha, h⟩ := hK.exists_forall_le' cK (a := -c) fun p hp => by
      refine neg_lt_neg (strict p hp.2 ?_)
      rintro rfl
      have := hp.1; rw [mem_sphere, dist_self] at this; linarith
    exact ⟨-a, by linarith, fun p hp => by have : a ≤ -W p := h p hp; linarith⟩
  obtain ⟨ε, hε, hε1⟩ : ∃ ε > 0, c' + ε < c := ⟨(c - c') / 2, by linarith, by linarith⟩
  have G1 : ∀ p, G p ≤ 1 := fun p => Real.exp_le_one_iff.2 (by
    have := mul_nonneg α0.le (sq_nonneg ‖p - z‖); linarith)
  have g0 : 0 < g₀ := Real.exp_pos _
  -- maximum of the perturbed function
  obtain ⟨p, hp, hmax⟩ := (isCompact_closedBall q (R / 2)).exists_isMaxOn
    ⟨q, mem_closedBall_self (by positivity)⟩ (f := fun p => W p + ε * (G p - g₀))
    ((cW.mono fun p hp => (hB p (near p hp)).2).add
      (continuousOn_const.mul (cG.continuous.continuousOn.sub continuousOn_const)))
  have pq : c ≤ W p + ε * (G p - g₀) := by
    have : W q + ε * (G q - g₀) ≤ W p + ε * (G p - g₀) :=
      hmax (mem_closedBall_self (by positivity : 0 ≤ R / 2))
    rw [Gq, hqc] at this; linarith
  have pin : p ∈ ball q (R / 2) := by
    rw [mem_ball]
    refine lt_of_le_of_ne hp fun he => ?_
    by_cases hz : dist p z ≤ R
    · have a := hgap p ⟨he, hz⟩
      have : ε * (G p - g₀) ≤ ε * 1 := mul_le_mul_of_nonneg_left (by linarith [G1 p]) hε.le
      linarith
    · push Not at hz
      have a := hm p (hB p (near p hp)).2
      have : G p < g₀ := Real.exp_lt_exp.2 (by
        rw [← dist_eq_norm]
        have := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hz R0.le two_ne_zero) α0
        linarith)
      nlinarith
  -- the test function
  obtain ⟨M, hM⟩ : ∃ M, M = W p + ε * (G p - g₀) + ε * g₀ := ⟨_, rfl⟩
  have key := (hB p (near p hp)).1 (fun y => M + (-ε) * G y)
    (contDiffAt_const.add (contDiffAt_const.mul cG.contDiffAt)) (by rw [hM]; ring) (by
      filter_upwards [isOpen_ball.mem_nhds pin] with y hy
      have : W y + ε * (G y - g₀) ≤ W p + ε * (G p - g₀) := hmax (ball_subset_closedBall hy)
      rw [hM]; linarith)
  have l1 : Δ (fun y => M + (-ε) * G y) p = -ε * Δ G p := by
    rw [lap_add' contDiffAt_const (contDiffAt_const.mul cG.contDiffAt)]
    have : Δ (fun _ : V => M) p = 0 := by
      rw [lap_eq (stdOrthonormalBasis ℝ V) contDiffAt_const]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [show dd (fun _ : V => M) (stdOrthonormalBasis ℝ V i) = fun _ => 0 from
        funext fun y => dd_const _ _ _, dd_const]
    rw [this, zero_add]
    exact laplacian_smul (-ε) cG.contDiffAt
  have l2 : ‖fderiv ℝ (fun y => M + (-ε) * G y) p‖ = ε * ‖fderiv ℝ G p‖ := by
    rw [fderiv_const_add, fderiv_const_mul (cG.contDiffAt.differentiableAt (by simp)), norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_pos hε]
  rw [l1, l2, lap_gauss] at key
  have b1 := fderiv_gauss_le α0.le z p
  obtain ⟨s, hs⟩ : ∃ s, s = ‖p - z‖ := ⟨_, rfl⟩
  have s1 : R / 2 ≤ s := by
    rw [hs, ← dist_eq_norm]
    have := dist_triangle q p z; rw [mem_ball, dist_comm] at pin; linarith
  have s2 : s ≤ 3 * R / 2 := by
    rw [hs, ← dist_eq_norm]
    have := dist_triangle p q z; rw [mem_ball] at pin; linarith
  rw [← hs] at key b1
  have E := Real.exp_pos (-α * s ^ 2)
  obtain ⟨E0, hE0⟩ : ∃ E0, E0 = Real.exp (-α * s ^ 2) := ⟨_, rfl⟩
  rw [← hE0] at key b1 E
  have b2 : K * (ε * ‖fderiv ℝ G p‖) ≤ |K| * (ε * (E0 * (2 * α * (3 * R / 2)))) := by
    refine mul_le_mul (le_abs_self K) (mul_le_mul_of_nonneg_left (b1.trans ?_) hε.le)
      (by positivity) (abs_nonneg K)
    gcongr
  have b3 : R ^ 2 / 4 ≤ s ^ 2 := by nlinarith
  have b4 : 0 ≤ ε * E0 * (2 * α) * (2 * α * s ^ 2 - finrank ℝ V - |K| * (3 * R / 2) - 1) := by
    refine mul_nonneg (by positivity) ?_
    nlinarith [mul_le_mul_of_nonneg_left b3 α0.le]
  have b5 : 0 < ε * E0 * (2 * α) := by positivity
  nlinarith

end smp

end CriticalCurvature
end
