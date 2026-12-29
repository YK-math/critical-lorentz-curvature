module

public import CriticalCurvature.Positivity
public import CriticalCurvature.Potential

/-!
# Regularity of the limit and the pointwise limit equation

Radial cutoffs turn the limit equation into a Newtonian representation; one derivative is gained
at every step.
-/

@[expose] public section

open MeasureTheory Set Metric Module Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal ContDiff Laplacian

namespace CriticalCurvature

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The radial coefficient produced by differentiating a cutoff. -/
noncomputable def radCoef (n : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  4 * deriv f t + 4 * t * deriv (deriv f) t + 2 * n * deriv f t

theorem radCoef_contDiff (n : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (radCoef n f) := by
  have h1 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.1 h1).2
  exact ((contDiff_const.mul h1).add ((contDiff_const.mul contDiff_id).mul h2)).add
    (contDiff_const.mul h1)

theorem radCoef_zero (n : ℝ) {f : ℝ → ℝ} {t : ℝ} (h : f =ᶠ[𝓝 t] fun _ => 0) :
    radCoef n f t = 0 := by
  have h1 : deriv f =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [h.eventuallyEq_nhds] with s hs
    rw [hs.deriv_eq]; simp
  unfold radCoef
  rw [h1.self_of_nhds, h1.deriv_eq]; simp

omit [MeasurableSpace V] [BorelSpace V] in
theorem lap_rad {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {F : V → ℝ} (hF : Homog 1 F)
    (cF : ContDiffOn ℝ 2 F {0}ᶜ) {x : V} (hx : x ≠ 0) :
    Δ (fun x => f (‖x‖ ^ 2) * F x) x
      = f (‖x‖ ^ 2) * Δ F x + radCoef (finrank ℝ V) f (‖x‖ ^ 2) * F x := by
  let b := stdOrthonormalBasis ℝ V
  have h1 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have cf : ContDiff ℝ 2 fun x : V => f (‖x‖ ^ 2) :=
    ContDiff.comp (by exact_mod_cast contDiff_infty.1 hf 2) (contDiff_norm_sq ℝ)
  have d0 : ∀ t, HasDerivAt f (deriv f t) t := fun t =>
    (hf.differentiable (by simp) t).hasDerivAt
  have d1 : ∀ t, HasDerivAt (deriv f) (deriv (deriv f) t) t := fun t =>
    (h1.differentiable (by simp) t).hasDerivAt
  have r0 : ∀ (e y : V), HasDD (fun y : V => f (‖y‖ ^ 2)) e y (deriv f (‖y‖ ^ 2) * (2 * ⟪y, e⟫)) :=
    fun e y => HasDD.comp (f := fun y : V => ‖y‖ ^ 2) (d0 _) (HasDD.normsq e y)
  have r1 : ∀ (e y : V), HasDD (fun y : V => deriv f (‖y‖ ^ 2)) e y
      (deriv (deriv f) (‖y‖ ^ 2) * (2 * ⟪y, e⟫)) :=
    fun e y => HasDD.comp (f := fun y : V => ‖y‖ ^ 2) (d1 _) (HasDD.normsq e y)
  have hF1 : ∀ y : V, y ≠ 0 → ∀ e, HasDD F e y (dd F e y) := fun y hy e =>
    HasDD.of (cdOn_diff cF (by simp) hy) e
  have key : ∀ e : V, ‖e‖ = 1 → dd (dd (fun x => f (‖x‖ ^ 2) * F x) e) e x
      = f (‖x‖ ^ 2) * dd (dd F e) e x + 4 * deriv f (‖x‖ ^ 2) * (⟪x, e⟫ * dd F e x)
        + 4 * deriv (deriv f) (‖x‖ ^ 2) * F x * (⟪x, e⟫ * ⟪x, e⟫) + 2 * deriv f (‖x‖ ^ 2) * F x := by
    intro e he
    have ev : dd (fun x => f (‖x‖ ^ 2) * F x) e =ᶠ[𝓝 x] fun y =>
        deriv f (‖y‖ ^ 2) * (2 * ⟪y, e⟫) * F y + f (‖y‖ ^ 2) * dd F e y := by
      filter_upwards [punct_open.mem_nhds hx] with y hy
      exact ((r0 e y).mul (hF1 y hy e)).eq
    have h2 := HasDD.of (cdOn_diff (cdOn_dd (k := 1) cF (by norm_num) e) (by simp) hx) e
    refine (((((r1 e x).mul ((HasDD.inner e e x).cmul 2)).mul (hF1 x hx e)).add
      ((r0 e x).mul h2)).congr_fun ev).eq.trans ?_
    rw [real_inner_self_eq_norm_sq, he]; ring
  rw [lap_eq b (cf.contDiffAt.mul (cdOn_at cF hx)), lap_eq b (cdOn_at cF hx),
    Finset.sum_congr rfl fun i _ => key (b i) (b.norm_eq_one i)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_inner_dd', sum_inner_sq, hF.euler (cdOn_diff cF (by simp) hx)]
  simp [radCoef]; ring

section
variable {F : ℕ → V → ℝ} {β E : ℕ → ℝ} {M : ℝ} {H : V → ℝ} {b : ℝ}

/-- Right-hand side of the limit equation. -/
noncomputable def limRhs (b : ℝ) (H : V → ℝ) (x : V) : ℝ :=
  ((finrank ℝ V : ℝ) - 1) * (‖x‖ ^ (b - 1) * H x ^ (-b))

omit [MeasurableSpace V] [BorelSpace V] in
theorem limRhs_Ck {k : ℕ∞ω} (hp : ∀ x, x ≠ 0 → 0 < H x) (hk : ContDiffOn ℝ k H {0}ᶜ) :
    ContDiffOn ℝ k (limRhs b H) {0}ᶜ := by
  refine contDiffOn_const.mul (ContDiffOn.mul ?_ ?_)
  · intro x hx
    exact ((contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.2 hx)).contDiffWithinAt
  · exact hk.rpow_const_of_ne fun x hx => (hp x hx).ne'

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem compact_radial [ProperSpace V] {f : ℝ → ℝ} {T : ℝ} (h1 : ∀ t, T < t → f t = 0) (K : V → ℝ) :
    HasCompactSupport fun x => f (‖x‖ ^ 2) * K x := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : V) (|T| + 1)) fun x hx => ?_
  have h2 : |T| + 1 < ‖x‖ := by simpa using hx
  have h3 := le_abs_self T
  have h4 := abs_nonneg T
  rw [h1 _ (by nlinarith), zero_mul]

theorem Approx.rep (h : Approx F β E M H b) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {δ T : ℝ}
    (hδ : 0 < δ) (h0 : ∀ t, t < δ → f t = 0) (h1 : ∀ t, T < t → f t = 0) (x : V) :
    kap V * (f (‖x‖ ^ 2) * H x) = -NP (fun y => f (‖y‖ ^ 2) * limRhs b H y
      + radCoef (finrank ℝ V) f (‖y‖ ^ 2) * H y) x := by
  have hdim := h.dim
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨a, ha⟩ : ∃ a, a = radCoef (finrank ℝ V) f := ⟨_, rfl⟩
  have ca : ContDiff ℝ ∞ a := ha ▸ radCoef_contDiff _ hf
  have a0 : ∀ t, t < δ → a t = 0 := fun t ht => by
    rw [ha]; refine radCoef_zero _ ?_
    filter_upwards [gt_mem_nhds ht] with s hs using h0 s hs
  have a1 : ∀ t, T < t → a t = 0 := fun t ht => by
    rw [ha]; refine radCoef_zero _ ?_
    filter_upwards [lt_mem_nhds ht] with s hs using h1 s hs
  have cH0 : ContDiffOn ℝ ((0 : ℕ∞) : ℕ∞ω) H {0}ᶜ :=
    contDiffOn_zero.2 h.hH.continuous.continuousOn
  have pH : ∀ x : V, x ≠ 0 → 0 < H x := fun x hx => h.pos hx
  have nz : ∀ (g : ℝ → ℝ) (K : V → ℝ), (∀ t, t < δ → g t = 0) →
      (0 : V) ∉ tsupport fun x => g (‖x‖ ^ 2) * K x := fun g K hg => by
    rw [notMem_tsupport_iff_eventuallyEq]
    have : ∀ᶠ x : V in 𝓝 0, ‖x‖ ^ 2 < δ :=
      (continuous_norm.pow 2).continuousAt.eventually_lt continuousAt_const (by simpa using hδ)
    filter_upwards [this] with y hy
    rw [hg _ hy, zero_mul]; rfl
  rw [← ha]
  refine newton_rep (by omega) ?_ (compact_radial h1 H) ?_ ?_ x ?_
  · exact (contDiff_annulus hf hδ h0 cH0).continuous
  · exact (contDiff_annulus hf hδ h0 (limRhs_Ck (b := b) pH cH0)).continuous.add
      (contDiff_annulus ca hδ a0 cH0).continuous
  · exact (compact_radial h1 _).add (compact_radial a1 _)
  intro d hd
  obtain ⟨q, hq⟩ : ∃ q, q = qk ((2 - (finrank ℝ V : ℝ)) / 2) d x := ⟨_, rfl⟩
  have cq : ContDiff ℝ 2 q := hq ▸ contDiff_qk hd x
  rw [← hq]
  have cf : Continuous fun y : V => f (‖y‖ ^ 2) := hf.continuous.comp (by fun_prop)
  have caa : Continuous fun y : V => a (‖y‖ ^ 2) := ca.continuous.comp (by fun_prop)
  have cL : Continuous (Δ q) := by
    rw [show Δ q = fun x => ∑ i, dd (dd q (stdOrthonormalBasis ℝ V i)) (stdOrthonormalBasis ℝ V i) x
      from funext fun x => lap_eq _ cq.contDiffAt]
    exact continuous_finsetSum _ fun i _ => continuous_dd
      ((cq.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const) _
  have l1 := h.lhs_limit (cf.mul cL) (compact_radial h1 (Δ q))
  have l2 := h.lhs_limit (caa.mul cq.continuous) (compact_radial a1 q)
  have l3 := h.rhs_limit (cf.mul cq.continuous) (compact_radial h1 q) fun y hy =>
    h.pos fun hh => nz f q h0 (hh ▸ hy)
  have eq : ∀ i, ∫ y, F i y * (f (‖y‖ ^ 2) * Δ q y)
      = (∫ y, Δ (F i) y * (f (‖y‖ ^ 2) * q y)) + ∫ y, F i y * (a (‖y‖ ^ 2) * q y) := by
    intro i
    have cW : ContDiff ℝ 2 fun y => f (‖y‖ ^ 2) * F i y :=
      contDiff_annulus (k := 2) hf hδ h0 (h.supp i).smooth
    have := integral_lap_comm cq cW (compact_radial h1 (F i))
    have e1 : ∀ y, F i y * (f (‖y‖ ^ 2) * Δ q y) = f (‖y‖ ^ 2) * F i y * Δ q y := fun y => by ring
    simp only [e1]
    rw [this, ← integral_add]
    · refine integral_congr_ae ?_
      filter_upwards [ae_ne_pt (V := V) (by omega) 0] with y hy
      rw [lap_rad hf (h.supp i).hom (h.supp i).smooth hy, ← ha]; ring
    · exact (cont_mul_local (cont_lap (h.supp i).smooth) (cf.mul cq.continuous)
        (nz f q h0)).integrable_of_hasCompactSupport (compact_radial h1 q).mul_left
    · exact ((h.sub i).continuous.mul (caa.mul cq.continuous)).integrable_of_hasCompactSupport
        (compact_radial a1 q).mul_left
  have lim := tendsto_nhds_unique l1 ((l3.add l2).congr fun i => (eq i).symm)
  have e1 : ∀ y, f (‖y‖ ^ 2) * H y * Δ q y = H y * (f (‖y‖ ^ 2) * Δ q y) := fun y => by ring
  simp only [e1]
  refine Eq.trans lim ?_
  rw [← integral_add]
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [limRhs, Pi.mul_apply]; ring
  · exact (cont_mul_local (limRhs_Ck (b := b) pH cH0).continuousOn (cf.mul cq.continuous)
      (nz f q h0)).integrable_of_hasCompactSupport (compact_radial h1 q).mul_left
  · exact (h.hH.continuous.mul (caa.mul cq.continuous)).integrable_of_hasCompactSupport
      (compact_radial a1 q).mul_left

/-- The limit is smooth off the origin. -/
theorem Approx.smooth (h : Approx F β E M H b) (k : ℕ) : ContDiffOn ℝ k H {0}ᶜ := by
  have hdim := h.dim
  induction k with
  | zero => exact contDiffOn_zero.2 h.hH.continuous.continuousOn
  | succ k ih =>
    intro x0 hx0
    have hp : 0 < ‖x0‖ ^ 2 := pow_pos (norm_pos_iff.2 hx0) 2
    obtain ⟨t0, ht0⟩ : ∃ t0 : ℝ, t0 = ‖x0‖ ^ 2 := ⟨_, rfl⟩
    rw [← ht0] at hp
    let f : ContDiffBump t0 := ⟨t0 / 4, t0 / 2, by positivity, by linarith⟩
    have hf : ContDiff ℝ ∞ (f : ℝ → ℝ) := f.contDiff
    have f0 : ∀ t, t < t0 / 2 → f t = 0 := fun t ht => f.zero_of_le_dist (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
      change t0 / 2 ≤ _; linarith)
    have f1 : ∀ t, 2 * t0 < t → f t = 0 := fun t ht => f.zero_of_le_dist (by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      change t0 / 2 ≤ _; linarith)
    have a0 : ∀ t, t < t0 / 2 → radCoef (finrank ℝ V) f t = 0 := fun t ht => by
      refine radCoef_zero _ ?_
      filter_upwards [gt_mem_nhds ht] with s hs using f0 s hs
    have a1 : ∀ t, 2 * t0 < t → radCoef (finrank ℝ V) f t = 0 := fun t ht => by
      refine radCoef_zero _ ?_
      filter_upwards [lt_mem_nhds ht] with s hs using f1 s hs
    have pH : ∀ x : V, x ≠ 0 → 0 < H x := fun x hx => h.pos hx
    have ih' : ContDiffOn ℝ ((k : ℕ∞) : ℕ∞ω) H {0}ᶜ := by exact_mod_cast ih
    have cG := (contDiff_annulus hf (by linarith : 0 < t0 / 2) f0 (limRhs_Ck (b := b) pH ih')).add
      (contDiff_annulus (radCoef_contDiff (finrank ℝ V) hf) (by linarith : 0 < t0 / 2) a0 ih')
    have key := NP_Ck (V := V) (by omega) k (by exact_mod_cast cG)
      ((compact_radial f1 _).add (compact_radial a1 _))
    have hk := (kap_pos (V := V) (by omega)).ne'
    have e : ∀ x, f (‖x‖ ^ 2) * H x = -(kap V)⁻¹ * NP (fun y => f (‖y‖ ^ 2) * limRhs b H y
        + radCoef (finrank ℝ V) f (‖y‖ ^ 2) * H y) x := fun x => by
      have := h.rep hf (by linarith : 0 < t0 / 2) f0 f1 x
      field_simp; linarith
    refine ContDiffAt.contDiffWithinAt ?_
    push_cast
    refine ((contDiff_const (c := -(kap V)⁻¹)).mul key).contDiffAt.congr_of_eventuallyEq ?_
    have : ∀ᶠ x : V in 𝓝 x0, ‖x‖ ^ 2 ∈ ball t0 (t0 / 4) := by
      have c : ContinuousAt (fun x : V => ‖x‖ ^ 2) x0 := by fun_prop
      exact c.eventually_mem (by rw [← ht0]; exact ball_mem_nhds _ (by linarith))
    filter_upwards [this] with x hx
    refine Eq.trans ?_ (e x)
    rw [f.one_of_mem_closedBall (ball_subset_closedBall hx), one_mul]

theorem Approx.suppC2 (h : Approx F β E M H b) : SupportC2 H :=
  ⟨h.hH.convexOn, h.hH.homog, fun _ hx => h.pos hx, h.smooth 2⟩

/-- The limit equation. -/
theorem Approx.eqn (h : Approx F β E M H b) {x : V} (hx : x ≠ 0) : Δ H x = limRhs b H x := by
  have pH : ∀ x : V, x ≠ 0 → 0 < H x := fun x hx => h.pos hx
  have c1 := cont_lap (h.smooth 2)
  have c2 := (limRhs_Ck (b := b) pH (h.smooth 2)).continuousOn
  have ae := punct_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := (volume : Measure V))
    (f := fun x => Δ H x - limRhs b H x)
    ((c1.sub c2).locallyIntegrableOn punct_open.measurableSet) fun g cg hg hs => by
      have cg2 : ContDiff ℝ 2 g := by exact_mod_cast contDiff_infty.1 cg 2
      have g0 : (0 : V) ∉ tsupport g := fun hh => hs hh rfl
      have w := h.weak_limit cg2 hg fun x hx => h.pos (hs hx)
      rw [← lap_comm_local (h.smooth 2) cg2 hg g0] at w
      have i1 := (cont_mul_local c1 cg.continuous g0).integrable_of_hasCompactSupport
        (μ := (volume : Measure V)) hg.mul_left
      have i2 := (cont_mul_local c2 cg.continuous g0).integrable_of_hasCompactSupport
        (μ := (volume : Measure V)) hg.mul_left
      have : ∀ x, g x • (Δ H x - limRhs b H x) = Δ H x * g x - limRhs b H x * g x := fun x => by
        rw [smul_eq_mul]; ring
      simp only [this]
      rw [integral_sub i1 i2, w]
      simp only [limRhs, sub_self]
  have ae' : Δ H =ᵐ[(volume : Measure V).restrict {0}ᶜ] limRhs b H := by
    rw [EventuallyEq, ae_restrict_iff' punct_open.measurableSet]
    exact ae.mono fun x h hx => sub_eq_zero.1 (h hx)
  exact Measure.eqOn_open_of_ae_eq ae' punct_open c1 c2 hx

end

end CriticalCurvature
end
