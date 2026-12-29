module

public import CriticalCurvature.ConvexLine

/-!
# A coarea bound on the sphere for directional derivatives of gauges

For a convex, positively homogeneous `F > 0` that is differentiable off the origin, and a proper
subspace `L`, the function `a(u) = DF(u)(Π_L u)` on the unit sphere satisfies
`∫ |a| G(F) ≤ C ∫_0^∞ G` for every antitone weight `G ≥ 0`.
The sphere integral is lifted to the unit ball by homogeneity; the ball is split along `L ⊕ Lᗮ`,
and `L` is integrated in polar coordinates, where `F` is convex along each ray.
-/

@[expose] public section

open MeasureTheory Set ENNReal Metric Module

namespace CriticalCurvature

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Support functions, extended one-homogeneously: convex, positive and differentiable off `0`. -/
structure IsGauge {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (F : V → ℝ) :
    Prop where
  convex : ConvexOn ℝ univ F
  homog : ∀ r : ℝ, 0 < r → ∀ x, F (r • x) = r * F x
  pos : ∀ x, x ≠ 0 → 0 < F x
  diff : ∀ x, x ≠ 0 → DifferentiableAt ℝ F x

namespace IsGauge

variable {F : V → ℝ}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem map_zero (hF : IsGauge F) : F 0 = 0 := by
  have := hF.homog 2 (by norm_num) 0
  rw [smul_zero] at this; linarith

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem nonneg (hF : IsGauge F) (x : V) : 0 ≤ F x := by
  rcases eq_or_ne x 0 with rfl | h
  · rw [hF.map_zero]
  · exact (hF.pos x h).le

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuous (hF : IsGauge F) : Continuous F := by
  have := hF.convex.continuousOn isOpen_univ
  exact continuousOn_univ.1 this

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem fderiv_smul (hF : IsGauge F) {r : ℝ} (hr : 0 < r) (x : V) :
    fderiv ℝ F (r • x) = fderiv ℝ F x := by
  have h1 : fderiv ℝ (fun y => F (r • y)) x = r • fderiv ℝ F (r • x) := fderiv_comp_smul (f := F) r
  have h2 : (fun y => F (r • y)) = r • F := by
    funext y; simpa using hF.homog r hr y
  have := invertibleOfNonzero hr.ne'
  rw [h2, fderiv_const_smul_of_invertible] at h1
  have := congrArg (fun T => r⁻¹ • T) h1
  simpa [smul_smul, inv_mul_cancel₀ hr.ne'] using this.symm

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem add_le (hF : IsGauge F) (x y : V) : F (x + y) ≤ F x + F y := by
  have := hF.convex.2 (mem_univ x) (mem_univ y) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  rw [← smul_add, hF.homog _ (by norm_num)] at this
  simp only [smul_eq_mul] at this; linarith

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The derivative is dominated by the gauge: the gradient is a point of the convex body. -/
theorem fderiv_le (hF : IsGauge F) {x : V} (hx : x ≠ 0) (v : V) : fderiv ℝ F x v ≤ F v := by
  have hd := (hF.diff x hx).hasFDerivAt.hasLineDerivAt v
  have hd' : HasDerivAt (fun t : ℝ => F (x + t • v)) (fderiv ℝ F x v) 0 := hd
  refine le_of_tendsto (hd'.tendsto_slope_zero_right) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0 : ℝ) < t := ht
  have h1 := hF.add_le x (t • v)
  rw [hF.homog t ht'] at h1
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  rw [inv_mul_le_iff₀ ht']; linarith

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem abs_fderiv_le (hF : IsGauge F) (h1 : ∀ v, F v ≤ ‖v‖) {x : V} (hx : x ≠ 0) (v : V) :
    |fderiv ℝ F x v| ≤ ‖v‖ := by
  rw [abs_le]
  have a := (hF.fderiv_le hx v).trans (h1 v)
  have b := (hF.fderiv_le hx (-v)).trans (h1 (-v))
  rw [map_neg, norm_neg] at b
  constructor <;> linarith

theorem measurable_fderiv_apply (F : V → ℝ) {P : V → V} (hP : Measurable P) :
    Measurable fun x => fderiv ℝ F x (P x) := by
  have h := (measurable_fderiv ℝ F).prodMk hP
  exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := ℝ)).continuous.measurable.comp h

end IsGauge

/-- Polar coordinates for `ℝ≥0∞`-valued functions. -/
theorem lintegral_polar [Nontrivial V] {f : V → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ u : sphere (0 : V) 1, (∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (finrank ℝ V - 1)) * f (r • (u : V)))
        ∂(volume : Measure V).toSphere := by
  have mp := (volume : Measure V).measurePreserving_homeomorphUnitSphereProd
  have hg : Measurable fun p : sphere (0 : V) 1 × Ioi (0 : ℝ) => f ((p.2 : ℝ) • (p.1 : V)) := by
    fun_prop
  calc ∫⁻ x, f x = ∫⁻ x : ({(0 : V)}ᶜ : Set V), f (x : V) ∂(volume.comap Subtype.val) := by
        rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫⁻ p, f ((p.2 : ℝ) • (p.1 : V))
          ∂((volume : Measure V).toSphere.prod (Measure.volumeIoiPow (finrank ℝ V - 1))) := by
        rw [← mp.lintegral_comp hg]
        refine lintegral_congr fun x => ?_
        have hx : ‖(x : V)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
        simp [smul_smul, hx]
    _ = _ := by
        rw [lintegral_prod _ hg.aemeasurable]
        refine lintegral_congr fun u => ?_
        have h1 : Measurable fun r : Ioi (0 : ℝ) => f ((r : ℝ) • (u : V)) := by fun_prop
        rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) h1]
        simp only [Pi.mul_apply]
        rw [lintegral_subtype_comap measurableSet_Ioi
          (fun r : ℝ => ENNReal.ofReal (r ^ (finrank ℝ V - 1)) * f (r • (u : V)))]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- One ray through a point of `Lᗮ`. -/
theorem ray_bound {F : V → ℝ} (hF : IsGauge F) (G : ℝ → ℝ≥0∞) {θ z : V}
    (hne : ∀ r : ℝ, r • θ + z ≠ 0) :
    ∫⁻ r : ℝ, ENNReal.ofReal |fderiv ℝ F (r • θ + z) θ| * G (F (r • θ + z))
      ≤ 2 * ∫⁻ y in Ici (0 : ℝ), G y := by
  have hder : ∀ r : ℝ, HasDerivAt (fun r : ℝ => F (r • θ + z)) (fderiv ℝ F (r • θ + z) θ) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => r • θ + z) θ r := by
      simpa using ((hasDerivAt_id r).smul_const θ).add_const z
    exact (hF.diff _ (hne r)).hasFDerivAt.comp_hasDerivAt r h1
  have hconv : ConvexOn ℝ univ (fun r : ℝ => F (r • θ + z)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have := hF.convex.2 (mem_univ (x • θ + z)) (mem_univ (y • θ + z)) ha hb hab
    have e : a • (x • θ + z) + b • (y • θ + z) = (a • x + b • y) • θ + z := by
      have : z = (a + b) • z := by rw [hab, one_smul]
      conv_rhs => rw [this]
      simp only [smul_add, add_smul, smul_smul, smul_eq_mul]; abel
    rw [e] at this; exact this
  have := lintegral_deriv_convex_le hconv (fun r => (hder r).differentiableAt)
    (fun r => hF.nonneg _) G
  simpa only [fun r => (hder r).deriv] using this

/-- The explicit constant in the coarea bound. -/
noncomputable def coareaConst (L : Submodule ℝ V) : ℝ≥0∞ :=
  (finrank ℝ V + 1) * ((volume : Measure Lᗮ) (ball 0 1)
    * (2 * (volume : Measure L).toSphere univ))

theorem coareaConst_ne_top (L : Submodule ℝ V) : coareaConst L ≠ ⊤ := by
  unfold coareaConst
  have : (volume : Measure Lᗮ) (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have : (volume : Measure L).toSphere univ ≠ ⊤ := measure_ne_top _ _
  finiteness

/-- Integration over `L ⊕ Lᗮ`. -/
theorem lintegral_split (L : Submodule ℝ V) {f : V → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ z : Lᗮ, ∫⁻ p : L, f ((p : V) + (z : V)) := by
  have e1 := (L.orthogonalDecomposition.symm.measurePreserving).lintegral_comp hf
  have e2 := (WithLp.volume_preserving_toLp L Lᗮ).lintegral_comp
    (hf.comp L.orthogonalDecomposition.symm.continuous.measurable)
  rw [← e1]
  simp only [Function.comp_def] at e2
  rw [← e2, Measure.volume_eq_prod, lintegral_prod_symm']
  · refine lintegral_congr fun z => lintegral_congr fun p => ?_
    simp [Submodule.orthogonalDecomposition_symm_apply]
  · fun_prop

/-- **Coarea bound on the sphere.** -/
theorem sphere_coarea {F : V → ℝ} (hF : IsGauge F) (L : Submodule ℝ V) (hL : L ≠ ⊤)
    {G : ℝ → ℝ≥0∞} (hG : Antitone G) :
    ∫⁻ u : sphere (0 : V) 1, ENNReal.ofReal |fderiv ℝ F u (L.starProjection u)| * G (F u)
        ∂(volume : Measure V).toSphere
      ≤ coareaConst L * ∫⁻ y in Ici (0 : ℝ), G y := by
  rcases eq_or_ne L ⊥ with rfl | hb
  · simp
  have : Nontrivial L := Submodule.nontrivial_iff_ne_bot.2 hb
  have : Nontrivial V := (Submodule.subtype_injective L).nontrivial
  have : Nontrivial Lᗮ := Submodule.nontrivial_iff_ne_bot.2
    (by rwa [Ne, Submodule.orthogonal_eq_bot_iff])
  set P := L.starProjection
  have hGm : Measurable G := hG.measurable
  have hFm : Measurable F := hF.continuous.measurable
  have hPm : Measurable P := P.continuous.measurable
  let g : V → ℝ≥0∞ := (ball (0 : V) 1).indicator
    fun x => ENNReal.ofReal |fderiv ℝ F x (P x)| * G (F x)
  have hg0 : Measurable fun x => ENNReal.ofReal |fderiv ℝ F x (P x)| * G (F x) :=
    ((IsGauge.measurable_fderiv_apply F hPm).abs.ennreal_ofReal).mul (hGm.comp hFm)
  have hg : Measurable g := hg0.indicator measurableSet_ball
  -- lower bound of the ball integral by the sphere integral
  have low : ∫⁻ u : sphere (0 : V) 1, ENNReal.ofReal |fderiv ℝ F u (P u)| * G (F u)
      ∂(volume : Measure V).toSphere ≤ (finrank ℝ V + 1) * ∫⁻ x, g x := by
    rw [lintegral_polar hg]
    have hrad : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (finrank ℝ V))
        = ((finrank ℝ V + 1 : ℝ≥0∞))⁻¹ := by
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
          integral_pow]
        rw [show ((1 : ℝ) ^ (finrank ℝ V + 1) - 0 ^ (finrank ℝ V + 1)) / ((finrank ℝ V : ℝ) + 1)
          = ((finrank ℝ V : ℝ) + 1)⁻¹ by simp, ENNReal.ofReal_inv_of_pos (by positivity)]
        congr 1
        rw [ENNReal.ofReal_add (by positivity) zero_le_one]; simp
      · exact (continuous_pow _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      · refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun r hr => ?_)
        have := hr.1
        simp only [Pi.zero_apply]; positivity
    have pt : ∀ u : sphere (0 : V) 1,
        (finrank ℝ V + 1 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal |fderiv ℝ F u (P u)| * G (F u))
        ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ V - 1)) * g (r • (u : V)) := by
      intro u
      have hu : ‖(u : V)‖ = 1 := by simp
      have hu0 : (u : V) ≠ 0 := by intro h; simp [h] at hu
      rw [← hrad, ← lintegral_mul_const _ (by fun_prop)]
      refine le_trans ?_ (lintegral_mono_set (s := Ioo (0 : ℝ) 1) Ioo_subset_Ioi_self)
      refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
      have hr0 : 0 < r := hr.1
      have hmem : r • (u : V) ∈ ball (0 : V) 1 := by
        simp [norm_smul, abs_of_pos hr0, hr.2]
      simp only [g, indicator_of_mem hmem]
      rw [hF.fderiv_smul hr0, map_smul, map_smul, hF.homog r hr0, smul_eq_mul, abs_mul,
        abs_of_pos hr0, ENNReal.ofReal_mul hr0.le]
      have hpow : r ^ finrank ℝ V = r ^ (finrank ℝ V - 1) * r := by
        rw [← pow_succ, Nat.sub_add_cancel finrank_pos]
      rw [hpow, ENNReal.ofReal_mul (by positivity)]
      have hle : G (F u) ≤ G (r * F u) := hG (by
        have := hF.pos u hu0; nlinarith [hr.2])
      calc _ = ENNReal.ofReal (r ^ (finrank ℝ V - 1)) * (ENNReal.ofReal r
              * ENNReal.ofReal |fderiv ℝ F u (P u)| * G (F u)) := by ring
        _ ≤ _ := by gcongr
    have hne0 : (finrank ℝ V + 1 : ℝ≥0∞) ≠ 0 := by positivity
    have hnt : (finrank ℝ V + 1 : ℝ≥0∞) ≠ ⊤ := by finiteness
    calc _ = ∫⁻ u : sphere (0 : V) 1, (finrank ℝ V + 1 : ℝ≥0∞) * ((finrank ℝ V + 1 : ℝ≥0∞)⁻¹
              * (ENNReal.ofReal |fderiv ℝ F u (P u)| * G (F u)))
              ∂(volume : Measure V).toSphere := by
            refine lintegral_congr fun u => ?_
            rw [← mul_assoc, ENNReal.mul_inv_cancel hne0 hnt, one_mul]
      _ = _ := lintegral_const_mul' _ _ hnt
      _ ≤ _ := by gcongr with u; exact pt u
  -- upper bound of the ball integral
  have up : ∫⁻ x, g x ≤ (volume : Measure Lᗮ) (ball 0 1)
      * (2 * (volume : Measure L).toSphere univ) * ∫⁻ y in Ici (0 : ℝ), G y := by
    rw [lintegral_split L hg]
    have fib : ∀ᵐ z : Lᗮ, ∫⁻ p : L, g ((p : V) + (z : V))
        ≤ (ball (0 : Lᗮ) 1).indicator (fun _ => 2 * (volume : Measure L).toSphere univ
          * ∫⁻ y in Ici (0 : ℝ), G y) z := by
      have hz0 : ∀ᵐ z : Lᗮ, z ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [hz0] with z hz
      have orth : ∀ p : L, ‖(p : V) + (z : V)‖ ^ 2 = ‖(p : V)‖ ^ 2 + ‖(z : V)‖ ^ 2 := by
        intro p
        have : inner ℝ (p : V) (z : V) = 0 := z.2 p p.2
        rw [norm_add_sq_real, this]; ring
      have hproj : ∀ p : L, P ((p : V) + (z : V)) = p := by
        intro p
        rw [map_add]
        have h1 : P (p : V) = p := Submodule.starProjection_eq_self_iff.2 p.2
        have h2 : P (z : V) = 0 := (L.starProjection_apply_eq_zero_iff).2 z.2
        rw [h1, h2, add_zero]
      by_cases hzb : z ∈ ball (0 : Lᗮ) 1
      · rw [indicator_of_mem hzb]
        have hm : Measurable fun p : L => g ((p : V) + (z : V)) := by fun_prop
        rw [lintegral_polar hm]
        calc _ ≤ ∫⁻ _ : sphere (0 : L) 1, (2 * ∫⁻ y in Ici (0 : ℝ), G y)
                ∂(volume : Measure L).toSphere := by
              refine lintegral_mono fun θ => ?_
              have hθ : ‖((θ : L) : V)‖ = 1 := by
                have : ‖(θ : L)‖ = 1 := by simp
                rw [Submodule.norm_coe]; exact this
              have hne : ∀ r : ℝ, r • ((θ : L) : V) + (z : V) ≠ 0 := by
                intro r h0
                have := orth (r • (θ : L))
                rw [Submodule.coe_smul, h0, norm_zero] at this
                have hz' : 0 < ‖(z : V)‖ := norm_pos_iff.2 (by simpa using hz)
                nlinarith [sq_nonneg ‖r • ((θ : L) : V)‖]
              refine le_trans ?_ (ray_bound hF G hne)
              refine le_trans (setLIntegral_mono' measurableSet_Ioi (g := fun r : ℝ =>
                ENNReal.ofReal |fderiv ℝ F (r • ((θ : L) : V) + z) ((θ : L) : V)|
                  * G (F (r • ((θ : L) : V) + z))) fun r hr => ?_) (setLIntegral_le_lintegral _ _)
              have hr0 : (0 : ℝ) < r := hr
              by_cases hb1 : r • ((θ : L) : V) + (z : V) ∈ ball (0 : V) 1
              · have hr1 : r ≤ 1 := by
                  have h1 := orth (r • (θ : L))
                  rw [Submodule.coe_smul, norm_smul, hθ, mul_one, Real.norm_eq_abs, sq_abs] at h1
                  have h2 : ‖r • ((θ : L) : V) + (z : V)‖ < 1 := by simpa using hb1
                  nlinarith [sq_nonneg ‖(z : V)‖, norm_nonneg (r • ((θ : L) : V) + (z : V))]
                have hp := hproj (r • (θ : L))
                rw [Submodule.coe_smul] at hp
                simp only [g, Submodule.coe_smul, indicator_of_mem hb1, hp]
                rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hr0, ← mul_assoc,
                  ← ENNReal.ofReal_mul (by positivity)]
                gcongr
                have : r ^ (finrank ℝ L - 1) * r ≤ 1 := by
                  have := pow_le_one₀ (n := finrank ℝ L - 1) hr0.le hr1
                  nlinarith
                calc r ^ (finrank ℝ L - 1) * (r * |fderiv ℝ F (r • ((θ : L) : V) + z) ((θ : L) : V)|)
                    = (r ^ (finrank ℝ L - 1) * r)
                      * |fderiv ℝ F (r • ((θ : L) : V) + z) ((θ : L) : V)| := by ring
                  _ ≤ 1 * |fderiv ℝ F (r • ((θ : L) : V) + z) ((θ : L) : V)| := by gcongr
                  _ = _ := one_mul _
              · simp only [g, Submodule.coe_smul, indicator_of_notMem hb1, mul_zero]
                exact zero_le
          _ = _ := by rw [lintegral_const]; ring
      · rw [indicator_of_notMem hzb]
        have : ∀ p : L, g ((p : V) + (z : V)) = 0 := by
          intro p
          apply indicator_of_notMem
          intro hmem
          apply hzb
          have h2 : ‖(p : V) + (z : V)‖ < 1 := by simpa using hmem
          have h3 : ‖(z : V)‖ < 1 := by
            nlinarith [orth p, sq_nonneg ‖(p : V)‖, norm_nonneg ((p : V) + (z : V)),
              norm_nonneg (z : V)]
          simpa using h3
        simp [this]
    refine le_trans (lintegral_mono_ae fib) ?_
    rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
    apply le_of_eq; ring
  refine low.trans ?_
  calc _ ≤ (finrank ℝ V + 1 : ℝ≥0∞) * ((volume : Measure Lᗮ) (ball 0 1)
      * (2 * (volume : Measure L).toSphere univ) * ∫⁻ y in Ici (0 : ℝ), G y) := by gcongr
    _ = _ := by rw [coareaConst]; ring

end CriticalCurvature
end
