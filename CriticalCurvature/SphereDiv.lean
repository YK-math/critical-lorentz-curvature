module

public import CriticalCurvature.SphereCoarea

/-!
# Divergence identities on the unit sphere for homogeneous functions

`dd H e` is the directional derivative. For `H ∈ C¹(V ∖ 0)` homogeneous of degree `q`,
`∫_S ∂_e H = (n + q - 1) ∫_S ⟪e, u⟫ H`. An antisymmetric version avoids third derivatives.
Both follow by testing on an annulus with a radial weight and separating variables.
-/

@[expose] public section

open MeasureTheory Set Metric Module Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CriticalCurvature

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Directional derivative as a function of the base point. -/
noncomputable def dd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (H : V → ℝ) (e : V) (x : V) : ℝ := fderiv ℝ H x e

/-- Positive homogeneity of degree `q`. -/
def Homog {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (q : ℝ) (G : V → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ x, G (r • x) = r ^ q * G x

section homog
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {p q : ℝ} {G H : V → ℝ}

theorem Homog.dd (hH : Homog q H) (e : V) : Homog (q - 1) (dd H e) := by
  intro r hr x
  have h1 : fderiv ℝ (fun y => H (r • y)) x = r • fderiv ℝ H (r • x) := fderiv_comp_smul (f := H) r
  have h2 : (fun y => H (r • y)) = (r ^ q) • H := by
    funext y; simpa using hH r hr y
  have := invertibleOfNonzero (Real.rpow_pos_of_pos hr q).ne'
  rw [h2, fderiv_const_smul_of_invertible] at h1
  have h3 : r⁻¹ * (r ^ q * fderiv ℝ H x e) = r⁻¹ * (r * fderiv ℝ H (r • x) e) :=
    congrArg (fun T : V →L[ℝ] ℝ => r⁻¹ * T e) h1
  rw [inv_mul_cancel_left₀ hr.ne'] at h3
  rw [CriticalCurvature.dd, ← h3, Real.rpow_sub hr, Real.rpow_one, CriticalCurvature.dd]
  ring

theorem Homog.mul (hG : Homog p G) (hH : Homog q H) : Homog (p + q) fun x => G x * H x := by
  intro r hr x
  simp only [hG r hr x, hH r hr x, Real.rpow_add hr]; ring

theorem Homog.add (hG : Homog q G) (hH : Homog q H) : Homog q fun x => G x + H x := by
  intro r hr x
  simp only [hG r hr x, hH r hr x]; ring

theorem Homog.sub (hG : Homog q G) (hH : Homog q H) : Homog q fun x => G x - H x := by
  intro r hr x
  simp only [hG r hr x, hH r hr x]; ring

theorem Homog.const_mul (c : ℝ) (hG : Homog q G) : Homog q fun x => c * G x := by
  intro r hr x
  simp only [hG r hr x]; ring

theorem Homog.sum {ι : Type*} (s : Finset ι) {G : ι → V → ℝ} (h : ∀ i ∈ s, Homog q (G i)) :
    Homog q fun x => ∑ i ∈ s, G i x := by
  intro r hr x
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi r hr x

theorem homog_inner (e : V) : Homog 1 fun x : V => ⟪x, e⟫ := by
  intro r hr x
  simp [real_inner_smul_left]

theorem homog_norm : Homog 1 fun x : V => ‖x‖ := by
  intro r hr x
  simp [norm_smul, abs_of_pos hr]

theorem Homog.congr_deg (h : Homog p G) (e : p = q) : Homog q G := e ▸ h

/-- Euler's identity. -/
theorem Homog.euler (hH : Homog q H) {x : V} (hd : DifferentiableAt ℝ H x) :
    CriticalCurvature.dd H x x = q * H x := by
  have h1 : HasDerivAt (fun r : ℝ => H (r • x)) (fderiv ℝ H x x) 1 := by
    have a : HasDerivAt (fun r : ℝ => r • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have b : HasFDerivAt H (fderiv ℝ H x) ((1 : ℝ) • x) := by rw [one_smul]; exact hd.hasFDerivAt
    exact b.comp_hasDerivAt (1 : ℝ) a
  have h2 : HasDerivAt (fun r : ℝ => r ^ q * H x) (q * H x) 1 := by
    simpa using (Real.hasDerivAt_rpow_const (x := 1) (p := q) (Or.inl one_ne_zero)).mul_const (H x)
  have h3 : (fun r : ℝ => H (r • x)) =ᶠ[𝓝 1] fun r => r ^ q * H x := by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with r hr using hH r hr x
  exact h1.unique (h2.congr_of_eventuallyEq h3)

end homog

/-- Separation of variables. No integrability is needed. -/
theorem integral_radial_split [Nontrivial V] (ρ : ℝ → ℝ) {q : ℝ} {G : V → ℝ} (hG : Homog q G) :
    ∫ x, ρ ‖x‖ * G x = (∫ u : sphere (0 : V) 1, G u ∂(volume : Measure V).toSphere)
      * ∫ r in Ioi (0 : ℝ), r ^ (finrank ℝ V - 1) * (ρ r * r ^ q) := by
  have mp := (volume : Measure V).measurePreserving_homeomorphUnitSphereProd
  calc ∫ x, ρ ‖x‖ * G x
      = ∫ x : ({(0 : V)}ᶜ : Set V), ρ ‖(x : V)‖ * G x ∂(volume.comap Subtype.val) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl
          (fun x : V => ρ ‖x‖ * G x), restrict_compl_singleton]
    _ = ∫ z : sphere (0 : V) 1 × Ioi (0 : ℝ), G z.1 * (ρ z.2 * (z.2 : ℝ) ^ q)
          ∂((volume : Measure V).toSphere.prod (Measure.volumeIoiPow (finrank ℝ V - 1))) := by
        rw [← mp.integral_comp (Homeomorph.measurableEmbedding _)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        have hx : 0 < ‖(x : V)‖ := norm_pos_iff.2 x.2
        have e := hG ‖(x : V)‖ hx (‖(x : V)‖⁻¹ • (x : V))
        rw [smul_smul, mul_inv_cancel₀ hx.ne', one_smul] at e
        simp only [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
        rw [e]; ring
    _ = _ := by
        rw [integral_prod_mul (fun u : sphere (0 : V) 1 => G u)
          (fun r : Ioi (0 : ℝ) => ρ r * (r : ℝ) ^ q)]
        congr 1
        rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul₀
          (by fun_prop) (by simp)]
        rw [← integral_subtype_comap measurableSet_Ioi
          (fun r : ℝ => r ^ (finrank ℝ V - 1) * (ρ r * r ^ q))]
        refine integral_congr_ae (Eventually.of_forall fun r => ?_)
        have : (0 : ℝ) < r := r.2
        simp only [smul_eq_mul]
        rw [ENNReal.toReal_ofReal (by positivity)]

/-! ### The radial cutoff -/

/-- Smooth bump on the line: equal to `1` on `[3/2, 5/2]`, supported in `[1, 3]`. -/
noncomputable def wB : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- A larger bump, equal to `1` on `[1/2, 7/2]`, supported in `[1/4, 15/4]`. -/
noncomputable def wB' : ContDiffBump (2 : ℝ) := ⟨3 / 2, 7 / 4, by norm_num, by norm_num⟩

theorem wB_contDiff : ContDiff ℝ ∞ (wB : ℝ → ℝ) := wB.contDiff

theorem wB_zero {t : ℝ} (h : t < 1 ∨ 3 < t) : wB t = 0 := by
  apply wB.zero_of_le_dist
  rw [Real.dist_eq, show wB.rOut = 1 from rfl]
  rcases h with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

theorem wB'_one {t : ℝ} (h1 : 1 / 2 ≤ t) (h2 : t ≤ 7 / 2) : wB' t = 1 := by
  apply wB'.one_of_mem_closedBall
  rw [mem_closedBall, Real.dist_eq, show wB'.rIn = 3 / 2 from rfl, abs_le]
  constructor <;> linarith

theorem wB'_zero {t : ℝ} (h : t < 1 / 4 ∨ 15 / 4 < t) : wB' t = 0 := by
  apply wB'.zero_of_le_dist
  rw [Real.dist_eq, show wB'.rOut = 7 / 4 from rfl]
  rcases h with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

theorem deriv_wB_zero {t : ℝ} (h : t < 1 ∨ 3 < t) : deriv wB t = 0 := by
  have : (wB : ℝ → ℝ) =ᶠ[𝓝 t] fun _ => 0 := by
    rcases h with h | h
    · filter_upwards [gt_mem_nhds h] with s hs using wB_zero (Or.inl hs)
    · filter_upwards [lt_mem_nhds h] with s hs using wB_zero (Or.inr hs)
  rw [this.deriv_eq]; simp

/-- The radial mass, positive in every degree. -/
noncomputable def radMass (n : ℕ) (q : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * (wB (r ^ 2) * r ^ (q - 1))

theorem continuous_rad {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ t, t < 1 → f t = 0) (q : ℝ) :
    Continuous fun r : ℝ => f (r ^ 2) * r ^ q := by
  rw [continuous_iff_continuousAt]
  intro r
  rcases eq_or_ne r 0 with rfl | hr
  · have : (fun r : ℝ => f (r ^ 2) * r ^ q) =ᶠ[𝓝 0] fun _ => 0 := by
      have : ∀ᶠ r : ℝ in 𝓝 0, r ^ 2 < 1 :=
        (continuous_pow 2).continuousAt.eventually_lt continuousAt_const (by norm_num)
      filter_upwards [this] with r hr
      rw [h0 _ hr, zero_mul]
    exact continuousAt_const.congr this.symm
  · exact (hf.comp (continuous_pow 2)).continuousAt.mul (Real.continuousAt_rpow_const _ _ (Or.inl hr))

theorem compact_rad {f : ℝ → ℝ} (h0 : ∀ t, 3 < t → f t = 0) (g : ℝ → ℝ) :
    HasCompactSupport fun r : ℝ => f (r ^ 2) * g r := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun r hr => ?_
  rw [h0, zero_mul]
  by_contra h
  apply hr
  constructor <;> nlinarith

theorem integrable_rad {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ t, t < 1 ∨ 3 < t → f t = 0)
    (n : ℕ) (q : ℝ) : Integrable fun r : ℝ => r ^ (n - 1) * (f (r ^ 2) * r ^ q) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (continuous_pow _).mul (continuous_rad hf (fun t h => h0 t (Or.inl h)) q)
  · exact (compact_rad (fun t h => h0 t (Or.inr h)) _).mul_left

theorem radMass_pos (n : ℕ) (q : ℝ) : 0 < radMass n q := by
  unfold radMass
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo (5 / 4 : ℝ) (3 / 2)) ?_)
    · simp; norm_num
    · intro r hr
      have h0 : 0 < r := by linarith [hr.1]
      refine ⟨?_, h0⟩
      rw [Function.mem_support]
      have : wB (r ^ 2) = 1 := by
        apply wB.one_of_mem_closedBall
        rw [mem_closedBall, Real.dist_eq, show wB.rIn = 1 / 2 from rfl, abs_le]
        constructor <;> nlinarith [hr.1, hr.2]
      rw [this]; positivity
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
    have h0 : (0 : ℝ) < r := hr
    have := wB.nonneg' (r ^ 2)
    simp only [Pi.zero_apply]; positivity
  · exact (integrable_rad wB.continuous (fun t h => wB_zero h) n (q - 1)).integrableOn

theorem radMass_deriv {n : ℕ} (hn : 0 < n) (q : ℝ) :
    ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * (2 * deriv wB (r ^ 2) * r ^ (q + 1))
      = -((n + q - 1) * radMass n q) := by
  let ψ : ℝ → ℝ := fun r => wB (r ^ 2) * r ^ (n + q - 1)
  have hψ : ContDiff ℝ 1 ψ := by
    rw [contDiff_iff_contDiffAt]
    intro r
    rcases eq_or_ne r 0 with rfl | hr
    · have : ψ =ᶠ[𝓝 0] fun _ => 0 := by
        have : ∀ᶠ r : ℝ in 𝓝 0, r ^ 2 < 1 :=
          (continuous_pow 2).continuousAt.eventually_lt continuousAt_const (by norm_num)
        filter_upwards [this] with r hr
        simp only [ψ]; rw [wB_zero (Or.inl hr), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq this
    · exact ((wB_contDiff.of_le (by simp)).comp (contDiff_id.pow 2)).contDiffAt.mul
        (Real.contDiffAt_rpow_const_of_ne hr)
  have h := (compact_rad (fun t h => wB_zero (Or.inr h)) _).integral_Ioi_deriv_eq hψ 0
  have h00 : ψ 0 = 0 := by simp only [ψ]; rw [wB_zero (Or.inl (by norm_num)), zero_mul]
  rw [h00, neg_zero] at h
  have hd : ∀ r ∈ Ioi (0 : ℝ), deriv ψ r
      = r ^ (n - 1) * (2 * deriv wB (r ^ 2) * r ^ (q + 1))
        + (n + q - 1) * (r ^ (n - 1) * (wB (r ^ 2) * r ^ (q - 1))) := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    have d1 : HasDerivAt (fun r : ℝ => wB (r ^ 2)) (deriv wB (r ^ 2) * (2 * r)) r := by
      have a := ((wB_contDiff.differentiable (by simp)) (r ^ 2)).hasDerivAt
      have b : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
      exact HasDerivAt.comp (h := fun r : ℝ => r ^ 2) (h₂ := (wB : ℝ → ℝ)) r a b
    have d2 := Real.hasDerivAt_rpow_const (x := r) (p := n + q - 1) (Or.inl hr0.ne')
    rw [show deriv ψ r = _ from (d1.mul d2).deriv]
    have e0 : (r : ℝ) ^ (n - 1) = r ^ ((n : ℝ) - 1) := by
      rw [← Real.rpow_natCast]; congr 1
      push_cast [Nat.cast_sub hn]; ring
    have e1 : r ^ ((n : ℝ) + q - 1) * r = r ^ ((n : ℝ) - 1) * r ^ (q + 1) := by
      rw [← Real.rpow_add hr0, ← Real.rpow_add_one hr0.ne']; congr 1; ring
    have e2 : r ^ ((n : ℝ) + q - 1 - 1) = r ^ ((n : ℝ) - 1) * r ^ (q - 1) := by
      rw [← Real.rpow_add hr0]; congr 1; ring
    rw [e0, e2]
    linear_combination (2 * deriv wB (r ^ 2)) * e1
  rw [setIntegral_congr_fun measurableSet_Ioi hd, integral_add, integral_const_mul] at h
  · unfold radMass; linarith
  · have hc : Continuous fun t => 2 * deriv wB t :=
      continuous_const.mul (wB_contDiff.continuous_deriv (by simp))
    exact (integrable_rad (f := fun t => 2 * deriv wB t) hc
      (fun t h => by rw [deriv_wB_zero h, mul_zero]) n (q + 1)).integrableOn
  · exact ((integrable_rad wB.continuous (fun t h => wB_zero h) n (q - 1)).const_mul _).integrableOn

/-- A radial weight supported in an annulus times a function continuous off the origin. -/
theorem continuous_annulus {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ t, t < 1 ∨ 3 < t → f t = 0)
    {G : V → ℝ} (hG : ContinuousOn G {0}ᶜ) : Continuous fun x => f (‖x‖ ^ 2) * G x := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have : (fun x : V => f (‖x‖ ^ 2) * G x) =ᶠ[𝓝 0] fun _ => 0 := by
      have : ∀ᶠ x : V in 𝓝 0, ‖x‖ ^ 2 < 1 :=
        (continuous_norm.pow 2).continuousAt.eventually_lt continuousAt_const (by simp)
      filter_upwards [this] with r hr
      rw [h0 _ (Or.inl hr), zero_mul]
    exact continuousAt_const.congr this.symm
  · exact (hf.comp (continuous_norm.pow 2)).continuousAt.mul
      (hG.continuousAt (isOpen_compl_singleton.mem_nhds hx))

theorem compact_annulus {f : ℝ → ℝ} (h0 : ∀ t, t < 1 ∨ 3 < t → f t = 0) (G : V → ℝ) :
    HasCompactSupport fun x => f (‖x‖ ^ 2) * G x := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : V) 2) fun x hr => ?_
  rw [h0, zero_mul]
  right
  have : 2 < ‖x‖ := by simpa using hr
  nlinarith

theorem integrable_annulus {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ t, t < 1 ∨ 3 < t → f t = 0)
    {G : V → ℝ} (hG : ContinuousOn G {0}ᶜ) : Integrable fun x => f (‖x‖ ^ 2) * G x :=
  (continuous_annulus hf h0 hG).integrable_of_hasCompactSupport (compact_annulus h0 G)

/-- Passing from an annulus identity to the sphere. -/
theorem sphere_of_annulus [Nontrivial V] {q : ℝ} {G₁ G₂ : V → ℝ} (h1 : Homog (q - 1) G₁)
    (h2 : Homog (q + 1) G₂) (c1 : ContinuousOn G₁ {0}ᶜ) (c2 : ContinuousOn G₂ {0}ᶜ)
    (h : ∫ x, (wB (‖x‖ ^ 2) * G₁ x + 2 * deriv wB (‖x‖ ^ 2) * G₂ x) = 0) :
    ∫ u : sphere (0 : V) 1, G₁ u ∂(volume : Measure V).toSphere
      = (finrank ℝ V + q - 1) * ∫ u : sphere (0 : V) 1, G₂ u ∂(volume : Measure V).toSphere := by
  have hc : Continuous fun t => 2 * deriv wB t :=
    continuous_const.mul (wB_contDiff.continuous_deriv (by simp))
  rw [integral_add (integrable_annulus wB.continuous (fun t h => wB_zero h) c1)
    (integrable_annulus (f := fun t => 2 * deriv wB t) hc
      (fun t h => by rw [deriv_wB_zero h, mul_zero]) c2),
    integral_radial_split (fun r => wB (r ^ 2)) h1,
    integral_radial_split (fun r => 2 * deriv wB (r ^ 2)) h2,
    radMass_deriv finrank_pos q] at h
  have hp := radMass_pos (finrank ℝ V) q
  change _ * radMass (finrank ℝ V) q + _ = 0 at h
  have : radMass (finrank ℝ V) q * (∫ u : sphere (0 : V) 1, G₁ u ∂(volume : Measure V).toSphere
      - (finrank ℝ V + q - 1) * ∫ u : sphere (0 : V) 1, G₂ u ∂(volume : Measure V).toSphere)
      = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd h' hp.ne'
  · linarith

/-! ### Integration by parts for compactly supported `C¹` functions -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem dd_mul {f g : V → ℝ} {x : V} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (e : V) : dd (fun y => f y * g y) e x = dd f e x * g x + f x * dd g e x := by
  unfold dd
  rw [fderiv_fun_mul hf hg]; simp; ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_dd {f : V → ℝ} (hf : ContDiff ℝ 1 f) (e : V) : Continuous (dd f e) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem compact_dd {f : V → ℝ} (hc : HasCompactSupport f) (e : V) : HasCompactSupport (dd f e) :=
  (hc.fderiv ℝ).comp_left (g := fun T : V →L[ℝ] ℝ => T e) (by simp)

theorem integral_mul_dd {f g : V → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport f) (e : V) : ∫ x, f x * dd g e x = -∫ x, dd f e x * g x := by
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)
  · exact ((continuous_dd hf e).mul hg.continuous).integrable_of_hasCompactSupport
      ((compact_dd hc e).mul_right)
  · exact (hf.continuous.mul (continuous_dd hg e)).integrable_of_hasCompactSupport hc.mul_right
  · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_right

theorem integral_dd_eq_zero {f : V → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (e : V) :
    ∫ x, dd f e x = 0 := by
  have := integral_mul_dd hf (contDiff_const (c := (1 : ℝ))) hc e
  simp [dd] at this
  simpa [dd] using this

/-- Derivative of a translation pairing. -/
theorem hasDerivAt_pairing {f v : V → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v) (b : V) :
    HasDerivAt (fun h : ℝ => ∫ x, f x * v (x + h • b)) (∫ x, f x * dd v b x) 0 := by
  obtain ⟨C, hC⟩ := (compact_dd hvc b).exists_bound_of_continuous (continuous_dd hv b)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure V))
    (F := fun (h : ℝ) x => f x * v (x + h • b)) (F' := fun h x => f x * dd v b (x + h • b))
    (x₀ := (0 : ℝ)) (s := univ) (bound := fun x => ‖f x‖ * C) univ_mem
    (Eventually.of_forall fun h => (hf.mul (hv.continuous.comp
      (continuous_id.add continuous_const))).aestronglyMeasurable)
    ((hf.mul (hv.continuous.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
      hfc.mul_right)
    ((hf.mul ((continuous_dd hv b).comp
      (continuous_id.add continuous_const))).aestronglyMeasurable)
    (Eventually.of_forall fun x h _ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
    ((hf.norm.integrable_of_hasCompactSupport hfc.norm).mul_const C)
    (Eventually.of_forall fun x h _ => by
      have a : HasDerivAt (fun h : ℝ => x + h • b) b h := by
        simpa using ((hasDerivAt_id h).smul_const b).const_add x
      exact (((hv.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt h a).const_mul (f x))
  simpa using key.2

/-- Weak commutation of derivatives for `C¹` functions. -/
theorem integral_dd_comm {u v : V → ℝ} (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u)
    (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v) (a b : V) :
    ∫ x, dd u a x * dd v b x = ∫ x, dd u b x * dd v a x := by
  have h1 := hasDerivAt_pairing (continuous_dd hu a) (compact_dd huc a) hv hvc b
  have h2 := hasDerivAt_pairing (continuous_dd hv a) (compact_dd hvc a) hu huc (-b)
  have e : (fun h : ℝ => ∫ x, dd u a x * v (x + h • b))
      = fun h : ℝ => -∫ x, dd v a x * u (x + h • -b) := by
    funext h
    have hv' : ContDiff ℝ 1 fun x => v (x + h • b) := hv.comp (contDiff_id.add contDiff_const)
    have i1 := integral_mul_dd hu hv' huc a
    have i2 : ∀ x, dd (fun x => v (x + h • b)) a x = dd v a (x + h • b) := by
      intro x; unfold dd; rw [fderiv_comp_add_right]
    simp only [i2] at i1
    rw [← neg_eq_iff_eq_neg, ← i1, ← integral_add_right_eq_self _ (h • -b)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_neg, neg_add_cancel_right]; ring
  rw [e] at h1
  have := h1.unique h2.neg
  rw [this, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [dd]; ring

/-! ### The two sphere identities -/

/-- The localized function and its derivative. -/
theorem contDiff_annulus {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ t, t < δ → f t = 0) {H : V → ℝ} {k : ℕ∞} (hH : ContDiffOn ℝ k H {0}ᶜ) :
    ContDiff ℝ k fun x => f (‖x‖ ^ 2) * H x := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have : (fun x : V => f (‖x‖ ^ 2) * H x) =ᶠ[𝓝 0] fun _ => 0 := by
      have : ∀ᶠ x : V in 𝓝 0, ‖x‖ ^ 2 < δ :=
        (continuous_norm.pow 2).continuousAt.eventually_lt continuousAt_const (by simpa using hδ)
      filter_upwards [this] with r hr
      rw [h0 _ hr, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq this
  · exact ((hf.of_le (by exact_mod_cast le_top)).comp (contDiff_norm_sq ℝ)).contDiffAt.mul
      (hH.contDiffAt (isOpen_compl_singleton.mem_nhds hx))

theorem dd_annulus {H : V → ℝ} (hH : ContDiffOn ℝ 1 H {0}ᶜ) (e x : V) :
    dd (fun x => wB (‖x‖ ^ 2) * H x) e x
      = wB (‖x‖ ^ 2) * dd H e x + 2 * deriv wB (‖x‖ ^ 2) * (⟪x, e⟫ * H x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · have : (fun x : V => wB (‖x‖ ^ 2) * H x) =ᶠ[𝓝 0] fun _ => 0 := by
      have : ∀ᶠ x : V in 𝓝 0, ‖x‖ ^ 2 < 1 :=
        (continuous_norm.pow 2).continuousAt.eventually_lt continuousAt_const (by simp)
      filter_upwards [this] with r hr
      rw [wB_zero (Or.inl hr), zero_mul]
    unfold dd
    rw [this.fderiv_eq]
    simp [wB_zero (t := 0) (Or.inl one_pos)]
  · have d1 : HasFDerivAt (fun x : V => wB (‖x‖ ^ 2))
        (deriv wB (‖x‖ ^ 2) • (2 • (innerSL ℝ x))) x := by
      have a := ((wB_contDiff.differentiable (by simp)) (‖x‖ ^ 2)).hasDerivAt
      exact HasDerivAt.comp_hasFDerivAt (f := fun x : V => ‖x‖ ^ 2) (h₂ := (wB : ℝ → ℝ)) x a
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have d2 := (hH.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
    rw [dd_mul d1.differentiableAt d2]
    unfold dd
    rw [d1.fderiv]
    simp; ring

/-- **Divergence identity.** -/
theorem sphere_div [Nontrivial V] {q : ℝ} {H : V → ℝ} (hh : Homog q H)
    (hH : ContDiffOn ℝ 1 H {0}ᶜ) (e : V) :
    ∫ u : sphere (0 : V) 1, dd H e u ∂(volume : Measure V).toSphere
      = (finrank ℝ V + q - 1)
        * ∫ u : sphere (0 : V) 1, ⟪(u : V), e⟫ * H u ∂(volume : Measure V).toSphere := by
  refine sphere_of_annulus (hh.dd e) (((homog_inner e).mul hh).congr_deg (by ring)) ?_ ?_ ?_
  · exact (hH.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)).clm_apply
      continuousOn_const
  · exact (continuous_id.inner continuous_const).continuousOn.mul hH.continuousOn
  · simp only [← dd_annulus hH e]
    exact integral_dd_eq_zero (contDiff_annulus wB_contDiff one_pos
      (fun t h => wB_zero (Or.inl h)) (k := 1) hH) (compact_annulus (fun t h => wB_zero h) H) e

/-- **Antisymmetric divergence identity**, for `C¹` factors. -/
theorem sphere_curl [Nontrivial V] {p q : ℝ} {f g : V → ℝ} (hf : Homog p f) (hg : Homog q g)
    (cf : ContDiffOn ℝ 1 f {0}ᶜ) (cg : ContDiffOn ℝ 1 g {0}ᶜ) (a b : V) :
    ∫ u : sphere (0 : V) 1, (dd f a u * dd g b u - dd f b u * dd g a u)
        ∂(volume : Measure V).toSphere
      = (finrank ℝ V + (p + q - 1) - 1) * ∫ u : sphere (0 : V) 1,
          (⟪(u : V), a⟫ * (f u * dd g b u) - ⟪(u : V), b⟫ * (f u * dd g a u))
            ∂(volume : Measure V).toSphere := by
  have cd : ∀ {h : V → ℝ}, ContDiffOn ℝ 1 h {0}ᶜ → ∀ e, ContinuousOn (dd h e) {0}ᶜ :=
    fun hH e => (hH.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)).clm_apply
      continuousOn_const
  have ci : ∀ e : V, ContinuousOn (fun x : V => ⟪x, e⟫) {0}ᶜ :=
    fun e => (continuous_id.inner continuous_const).continuousOn
  refine sphere_of_annulus
    (G₁ := fun x => dd f a x * dd g b x - dd f b x * dd g a x)
    (G₂ := fun x => ⟪x, a⟫ * (f x * dd g b x) - ⟪x, b⟫ * (f x * dd g a x))
    ((((hf.dd a).mul (hg.dd b)).sub ((hf.dd b).mul (hg.dd a))).congr_deg (by ring))
    ((((homog_inner a).mul (hf.mul (hg.dd b))).sub
      ((homog_inner b).mul (hf.mul (hg.dd a)))).congr_deg (by ring))
    (((cd cf a).mul (cd cg b)).sub ((cd cf b).mul (cd cg a)))
    (((ci a).mul (cf.continuousOn.mul (cd cg b))).sub
      ((ci b).mul (cf.continuousOn.mul (cd cg a)))) ?_
  let U : V → ℝ := fun x => wB (‖x‖ ^ 2) * f x
  let W : V → ℝ := fun x => wB' (‖x‖ ^ 2) * g x
  have hU : ContDiff ℝ 1 U := contDiff_annulus wB_contDiff one_pos
      (fun t h => wB_zero (Or.inl h)) (k := 1) cf
  have hUc : HasCompactSupport U := compact_annulus (fun t h => wB_zero h) f
  have hW : ContDiff ℝ 1 W := contDiff_annulus (wB'.contDiff) (δ := 1 / 4) (by norm_num)
      (fun t h => wB'_zero (Or.inl h)) (k := 1) cg
  have hWc : HasCompactSupport W := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : V) 2) fun x hr => ?_
    have : 2 < ‖x‖ := by simpa using hr
    simp only [W]
    rw [wB'_zero (Or.inr (by nlinarith)), zero_mul]
  have key : ∀ e e' x, dd U e x * dd W e' x = dd U e x * dd g e' x := by
    intro e e' x
    by_cases hx : 1 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ 3
    · have : W =ᶠ[𝓝 x] g := by
        have c : Continuous fun y : V => ‖y‖ ^ 2 := continuous_norm.pow 2
        have h1 : ∀ᶠ y in 𝓝 x, 1 / 2 < ‖y‖ ^ 2 :=
          continuousAt_const.eventually_lt c.continuousAt (by linarith [hx.1])
        have h2 : ∀ᶠ y in 𝓝 x, ‖y‖ ^ 2 < 7 / 2 :=
          c.continuousAt.eventually_lt continuousAt_const (by linarith [hx.2] : ‖x‖ ^ 2 < 7 / 2)
        filter_upwards [h1, h2] with y h1 h2
        simp only [W]; rw [wB'_one h1.le h2.le, one_mul]
      unfold dd; rw [this.fderiv_eq]
    · have h' : ‖x‖ ^ 2 < 1 ∨ 3 < ‖x‖ ^ 2 := by
        by_contra hh; push Not at hh; exact hx hh
      have : dd U e x = 0 := by
        rw [dd_annulus cf e x, wB_zero h', deriv_wB_zero h']; ring
      rw [this, zero_mul, zero_mul]
  have h := integral_dd_comm hU hUc hW hWc a b
  simp only [key] at h
  have i : ∀ e e', Integrable fun x => dd U e x * dd g e' x := by
    intro e e'
    simp only [← key]
    exact ((continuous_dd hU e).mul (continuous_dd hW e')).integrable_of_hasCompactSupport
      (compact_dd hUc e).mul_right
  rw [← sub_eq_zero, ← integral_sub (i a b) (i b a)] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [U, dd_annulus cf]
  ring

end CriticalCurvature
end
