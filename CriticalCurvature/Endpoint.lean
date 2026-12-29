module

public import CriticalCurvature.Lorentz
public import CriticalCurvature.SphereCoarea

/-!
# Endpoint pairings for projected gradients

`a(u) = DF(u)(Π_L u)` on the unit sphere, weighted by `F^{-β}`.

* `coarea_slice`: the linear sublevel bound `∫_{F<y} |a| ≤ C y`.
* `fixedProjection_endpoint`: `∫ |f| |a| F^{-β} ≤ C N(f)`, uniformly for `0 ≤ β ≤ 1 - 2/m`,
  over all gauges below the norm and all proper subspaces.
* `movingProjection`: the same for `0 ≤ β ≤ 1` when `c ‖Π_L u‖ ≤ F(u)`.
-/

@[expose] public section

open MeasureTheory Set ENNReal Metric Module

namespace CriticalCurvature

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Volume of the unit ball of a `k`-dimensional inner product space, as a function of `k`. -/
noncomputable def ballVol (k : ℕ) : ℝ≥0∞ := (volume : Measure (EuclideanSpace ℝ (Fin k))) (ball 0 1)

theorem ballVol_ne_top (k : ℕ) : ballVol k ≠ ⊤ := measure_ball_lt_top.ne

theorem volume_ball_eq_ballVol (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (volume : Measure E) (ball 0 1) = ballVol (finrank ℝ E) := by
  let e := (stdOrthonormalBasis ℝ E).repr
  have h := e.measurePreserving.measure_preimage (s := ball 0 1)
    measurableSet_ball.nullMeasurableSet
  rw [ballVol, ← h, e.preimage_ball, map_zero]

/-- A bound for the coarea constant that only depends on `dim V`. -/
noncomputable def coareaDimConst (n : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
    (n + 1) * (ballVol l * (2 * (k * ballVol k)))

theorem coareaDimConst_ne_top (n : ℕ) : coareaDimConst n ≠ ⊤ := by
  unfold coareaDimConst
  refine ENNReal.sum_ne_top.2 fun k _ => ENNReal.sum_ne_top.2 fun l _ => ?_
  have := ballVol_ne_top k
  have := ballVol_ne_top l
  finiteness

theorem coareaConst_le (L : Submodule ℝ V) : coareaConst L ≤ coareaDimConst (finrank ℝ V) := by
  have e : coareaConst L = (finrank ℝ V + 1) * (ballVol (finrank ℝ Lᗮ)
      * (2 * (finrank ℝ L * ballVol (finrank ℝ L)))) := by
    rw [coareaConst, Measure.toSphere_apply_univ, volume_ball_eq_ballVol, volume_ball_eq_ballVol]
  rw [e, coareaDimConst]
  have h1 : finrank ℝ L ∈ Finset.range (finrank ℝ V + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le L.finrank_le)
  have h2 : finrank ℝ Lᗮ ∈ Finset.range (finrank ℝ V + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le Lᗮ.finrank_le)
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => ∑ l ∈ Finset.range (finrank ℝ V + 1),
    ((finrank ℝ V : ℝ≥0∞) + 1) * (ballVol l * (2 * (k * ballVol k)))) (fun _ _ => zero_le) h1)
  exact Finset.single_le_sum (f := fun l => ((finrank ℝ V : ℝ≥0∞) + 1)
    * (ballVol l * (2 * (finrank ℝ L * ballVol (finrank ℝ L))))) (fun _ _ => zero_le) h2

/-- The directional derivative `DF(u)(Π_L u)` on the unit sphere. -/
noncomputable def projGrad (F : V → ℝ) (L : Submodule ℝ V) (u : sphere (0 : V) 1) : ℝ :=
  fderiv ℝ F u (L.starProjection u)

theorem measurable_projGrad (F : V → ℝ) (L : Submodule ℝ V) : Measurable (projGrad F L) :=
  (IsGauge.measurable_fderiv_apply F L.starProjection.continuous.measurable).comp
    measurable_subtypeVal

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem sphere_ne_zero (u : sphere (0 : V) 1) : (u : V) ≠ 0 := by
  intro h
  have : ‖(u : V)‖ = 1 := by simp
  simp [h] at this

omit [MeasurableSpace V] [BorelSpace V] in
theorem abs_projGrad_le {F : V → ℝ} (hF : IsGauge F) (h1 : ∀ v, F v ≤ ‖v‖) (L : Submodule ℝ V)
    (u : sphere (0 : V) 1) : |projGrad F L u| ≤ ‖L.starProjection (u : V)‖ :=
  hF.abs_fderiv_le h1 (sphere_ne_zero u) _

theorem abs_projGrad_le_one {F : V → ℝ} (hF : IsGauge F) (h1 : ∀ v, F v ≤ ‖v‖)
    (L : Submodule ℝ V) (u : sphere (0 : V) 1) : |projGrad F L u| ≤ 1 := by
  refine (abs_projGrad_le hF h1 L u).trans ((L.norm_starProjection_apply_le (u : V)).trans ?_)
  simp

/-- **Linear sublevel bound.** `∫_{F<y} |DF(u) Πu| dσ ≤ C y`. -/
theorem coarea_slice {F : V → ℝ} (hF : IsGauge F) (L : Submodule ℝ V) (hL : L ≠ ⊤) (y : ℝ) :
    ∫⁻ u in {u : sphere (0 : V) 1 | F u < y}, ENNReal.ofReal |projGrad F L u|
        ∂(volume : Measure V).toSphere
      ≤ coareaConst L * ENNReal.ofReal y := by
  have hG : Antitone ((Iio y).indicator fun _ : ℝ => (1 : ℝ≥0∞)) := by
    intro a b hab
    by_cases hb : b < y
    · rw [indicator_of_mem (show a ∈ Iio y from hab.trans_lt hb), indicator_of_mem hb]
    · rw [indicator_of_notMem hb]; exact zero_le
  have h := sphere_coarea hF L hL hG
  have hm : MeasurableSet {u : sphere (0 : V) 1 | F u < y} :=
    measurableSet_lt (hF.continuous.measurable.comp measurable_subtypeVal) measurable_const
  rw [← lintegral_indicator hm]
  calc _ = _ := lintegral_congr fun u => ?_
    _ ≤ _ := h
    _ = _ := by
      rw [setLIntegral_indicator measurableSet_Iio, Set.inter_comm, Ici_inter_Iio]
      simp
  by_cases hu : F u < y
  · rw [indicator_of_mem (show u ∈ {u : sphere (0 : V) 1 | F u < y} from hu),
      indicator_of_mem (show F u ∈ Iio y from hu)]
    simp [projGrad]
  · rw [indicator_of_notMem (show u ∉ {u : sphere (0 : V) 1 | F u < y} from hu),
      indicator_of_notMem (show F u ∉ Iio y from hu), mul_zero]

/-- The weighted sublevel bound `∫_{F<y} |a| F^{-β} ≤ C y^{1-β}/(1-β)`. -/
theorem coarea_weight {F : V → ℝ} (hF : IsGauge F) (L : Submodule ℝ V) (hL : L ≠ ⊤)
    {y β : ℝ} (hy : 0 < y) (hb0 : 0 ≤ β) (hb1 : β < 1) :
    ∫⁻ u in {u : sphere (0 : V) 1 | F u < y}, ENNReal.ofReal (|projGrad F L u| * F u ^ (-β))
        ∂(volume : Measure V).toSphere
      ≤ coareaConst L * ENNReal.ofReal (y ^ (1 - β) / (1 - β)) := by
  have hG : Antitone ((Iio y).indicator fun s : ℝ => (ENNReal.ofReal s ^ β)⁻¹) := by
    intro a b hab
    by_cases hb : b < y
    · rw [indicator_of_mem (show a ∈ Iio y from hab.trans_lt hb), indicator_of_mem hb]
      gcongr
    · rw [indicator_of_notMem hb]; exact zero_le
  have h := sphere_coarea hF L hL hG
  have hm : MeasurableSet {u : sphere (0 : V) 1 | F u < y} :=
    measurableSet_lt (hF.continuous.measurable.comp measurable_subtypeVal) measurable_const
  have key : ∀ s : ℝ, 0 < s → (ENNReal.ofReal s ^ β)⁻¹ = ENNReal.ofReal (s ^ (-β)) := by
    intro s hs
    rw [ENNReal.ofReal_rpow_of_pos hs, Real.rpow_neg hs.le,
      ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hs _)]
  have hint : ∫⁻ s in Ici (0 : ℝ), (Iio y).indicator (fun s : ℝ => (ENNReal.ofReal s ^ β)⁻¹) s
      = ENNReal.ofReal (y ^ (1 - β) / (1 - β)) := by
    rw [setLIntegral_congr (Ioi_ae_eq_Ici (a := (0 : ℝ))).symm,
      setLIntegral_indicator measurableSet_Iio, Set.inter_comm, Ioi_inter_Iio,
      setLIntegral_congr_fun measurableSet_Ioo (fun s hs => key s hs.1),
      ← ofReal_integral_eq_lintegral_ofReal]
    · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.le,
        integral_rpow (Or.inl (by linarith))]
      rw [show -β + 1 = 1 - β by ring, Real.zero_rpow (by linarith), sub_zero]
    · have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := y)
        (show -1 < -β by linarith))
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hy.le] at this
      exact this
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun s hs => ?_)
      exact Real.rpow_nonneg hs.1.le _
  rw [hint] at h
  rw [← lintegral_indicator hm]
  refine le_trans (le_of_eq (lintegral_congr fun u => ?_)) h
  have hpos := hF.pos u (sphere_ne_zero u)
  by_cases hu : F u < y
  · rw [indicator_of_mem (show u ∈ {u : sphere (0 : V) 1 | F u < y} from hu),
      indicator_of_mem (show F u ∈ Iio y from hu), key _ hpos,
      ENNReal.ofReal_mul (abs_nonneg _)]
    rfl
  · rw [indicator_of_notMem (show u ∉ {u : sphere (0 : V) 1 | F u < y} from hu),
      indicator_of_notMem (show F u ∉ Iio y from hu), mul_zero]

/-- The constant of the weak tail. -/
noncomputable def tailConst (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (m : ℝ) : ℝ :=
  (coareaDimConst (finrank ℝ V)).toReal * (m / 2)
    + ((volume : Measure V).toSphere univ).toReal + 1

theorem tailConst_pos {m : ℝ} (hm : 2 < m) : 0 < tailConst V m := by
  unfold tailConst; positivity

/-- Weak tail of the endpoint weight, with a constant uniform in `β ∈ [0, 1 - 2/m]`. -/
theorem fixedProjection_weakTail {m β : ℝ} (hm : 2 < m) (hb0 : 0 ≤ β) (hb1 : β ≤ 1 - 2 / m)
    {F : V → ℝ} (hF : IsGauge F) (h1 : ∀ v, F v ≤ ‖v‖) (L : Submodule ℝ V) (hL : L ≠ ⊤)
    {t : ℝ} (ht : 0 < t) :
    (volume : Measure V).toSphere {u | t < |projGrad F L u| * F u ^ (-β)}
      ≤ ENNReal.ofReal (tailConst V m * t ^ (-(m / (m - 2)))) := by
  have hm0 : 0 < m := by linarith
  have hm2 : 0 < m - 2 := by linarith
  have h2m : 0 < 2 / m := by positivity
  have hBpos := tailConst_pos (V := V) hm
  set μ := (volume : Measure V).toSphere
  set C := (coareaDimConst (finrank ℝ V)).toReal with hC
  have hC0 : 0 ≤ C := toReal_nonneg
  rcases lt_or_ge t 1 with ht1 | ht1
  · refine (measure_mono (subset_univ _)).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hp : 1 ≤ t ^ (-(m / (m - 2))) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1.le (by
        have : 0 < m / (m - 2) := by positivity
        linarith)
    have : (μ univ).toReal ≤ tailConst V m := by
      unfold tailConst; nlinarith [mul_nonneg hC0 (show 0 ≤ m / 2 by positivity)]
    nlinarith
  · rcases hb0.eq_or_lt with rfl | hb
    · have : {u : sphere (0 : V) 1 | t < |projGrad F L u| * F u ^ (-(0 : ℝ))} = ∅ := by
        ext u
        simp only [neg_zero, Real.rpow_zero, mul_one, mem_ofPred_eq, mem_empty_iff_false, iff_false,
          not_lt]
        exact (abs_projGrad_le_one hF h1 L u).trans ht1
      rw [this, measure_empty]; exact zero_le
    · set y := t ^ (-(1 / β)) with hy
      have hy0 : 0 < y := Real.rpow_pos_of_pos ht _
      have hb1' : β < 1 := by linarith
      have hsub : {u : sphere (0 : V) 1 | t < |projGrad F L u| * F u ^ (-β)}
          ⊆ {u | F u < y} := by
        intro u hu
        have hpos := hF.pos u (sphere_ne_zero u)
        have h2 : t < F u ^ (-β) := by
          refine lt_of_lt_of_le hu ?_
          have := Real.rpow_pos_of_pos hpos (-β)
          nlinarith [abs_projGrad_le_one hF h1 L u]
        have h3 : (F u ^ (-β)) ^ (-(1 / β)) < t ^ (-(1 / β)) :=
          Real.rpow_lt_rpow_of_neg ht h2 (by
            have : 0 < 1 / β := by positivity
            linarith)
        rw [← Real.rpow_mul hpos.le] at h3
        rw [show -β * -(1 / β) = 1 by field_simp, Real.rpow_one] at h3
        exact h3
      have hW : Measurable fun u : sphere (0 : V) 1 =>
          ENNReal.ofReal (|projGrad F L u| * F u ^ (-β)) :=
        ((measurable_projGrad F L).abs.mul
          ((hF.continuous.measurable.comp measurable_subtypeVal).pow_const _)).ennreal_ofReal
      have cheb : ENNReal.ofReal t * μ {u | t < |projGrad F L u| * F u ^ (-β)}
          ≤ ENNReal.ofReal (C * (y ^ (1 - β) / (1 - β))) := by
        calc _ ≤ ∫⁻ u in {u | t < |projGrad F L u| * F u ^ (-β)},
                ENNReal.ofReal (|projGrad F L u| * F u ^ (-β)) ∂μ := by
              rw [← setLIntegral_const]
              refine setLIntegral_mono hW fun u hu => ?_
              exact ENNReal.ofReal_le_ofReal (le_of_lt hu)
          _ ≤ _ := lintegral_mono_set hsub
          _ ≤ _ := coarea_weight hF L hL hy0 hb0 hb1'
          _ ≤ _ := by
              rw [ENNReal.ofReal_mul hC0, hC, ENNReal.ofReal_toReal (coareaDimConst_ne_top _)]
              gcongr
              exact coareaConst_le L
      rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (by simpa using ht))
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_div_of_pos ht] at cheb
      refine cheb.trans (ENNReal.ofReal_le_ofReal ?_)
      have e1 : y ^ (1 - β) / t = t ^ (-(1 / β)) := by
        rw [hy, ← Real.rpow_mul ht.le, div_eq_mul_inv, ← Real.rpow_neg_one t, ← Real.rpow_add ht]
        congr 1; field_simp; ring
      have e2 : t ^ (-(1 / β)) ≤ t ^ (-(m / (m - 2))) := by
        refine Real.rpow_le_rpow_of_exponent_le ht1 (neg_le_neg ?_)
        rw [div_le_div_iff₀ hm2 hb]
        have : β * m ≤ m - 2 := by
          calc β * m ≤ (1 - 2 / m) * m := by gcongr
            _ = m - 2 := by field_simp
        nlinarith
      have e3 : 1 / (1 - β) ≤ m / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        have : 2 / m * m ≤ (1 - β) * m := by gcongr; linarith
        rw [div_mul_cancel₀ _ hm0.ne'] at this; linarith
      calc C * (y ^ (1 - β) / (1 - β)) / t = C * (1 / (1 - β)) * (y ^ (1 - β) / t) := by ring
        _ ≤ C * (m / 2) * t ^ (-(m / (m - 2))) := by rw [e1]; gcongr
        _ ≤ tailConst V m * t ^ (-(m / (m - 2))) := by
            gcongr
            unfold tailConst
            have : 0 ≤ (μ univ).toReal := toReal_nonneg
            linarith

/-- **Endpoint pairing for a fixed projection**, uniform in the gauge, the subspace and
`β ∈ [0, 1 - 2/m]`. -/
theorem fixedProjection_endpoint {m β : ℝ} (hm : 2 < m) (hb0 : 0 ≤ β) (hb1 : β ≤ 1 - 2 / m)
    {F : V → ℝ} (hF : IsGauge F) (h1 : ∀ v, F v ≤ ‖v‖) (L : Submodule ℝ V) (hL : L ≠ ⊤)
    {f : sphere (0 : V) 1 → ℝ} (hf : Measurable f) :
    ∫⁻ u, ENNReal.ofReal (|f u| * (|projGrad F L u| * F u ^ (-β)))
        ∂(volume : Measure V).toSphere
      ≤ ENNReal.ofReal (m / 2 * tailConst V m ^ (1 - 2 / m))
        * lorentzN (volume : Measure V).toSphere m f :=
  pairing_of_weakTail _ hm (tailConst_pos hm)
    ((measurable_projGrad F L).abs.mul
      ((hF.continuous.measurable.comp measurable_subtypeVal).pow_const _))
    (fun _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hF.nonneg _) _))
    (fun _ ht => fixedProjection_weakTail hm hb0 hb1 hF h1 L hL ht) hf

/-- **Pairing for a projection adapted to the body.** If `c ‖Π_L u‖ ≤ F(u)`, the weight is
bounded and the whole range `β ≤ 1` is allowed. -/
theorem movingProjection {m β c : ℝ} (hm : 2 ≤ m) (hb1 : β ≤ 1) (hc : 0 < c)
    {F : V → ℝ} (hF : IsGauge F) (h1 : ∀ v, F v ≤ ‖v‖) (L : Submodule ℝ V)
    (hcF : ∀ u : sphere (0 : V) 1, c * ‖L.starProjection (u : V)‖ ≤ F u)
    {f : sphere (0 : V) 1 → ℝ} (hf : Measurable f) :
    ∫⁻ u, ENNReal.ofReal (|f u| * (|projGrad F L u| * F u ^ (-β)))
        ∂(volume : Measure V).toSphere
      ≤ ENNReal.ofReal c⁻¹ * (((volume : Measure V).toSphere univ) ^ (1 - 2 / m)
        * lorentzN (volume : Measure V).toSphere m f) := by
  refine le_trans ?_ (mul_le_mul_right (lintegral_abs_le_lorentzN _ hm hf) _)
  rw [← lintegral_const_mul _ hf.abs.ennreal_ofReal]
  refine lintegral_mono fun u => ?_
  have hpos := hF.pos u (sphere_ne_zero u)
  have hle : F u ≤ 1 := by simpa using h1 (u : V)
  rw [← ENNReal.ofReal_mul (by positivity), mul_comm c⁻¹]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  have a1 : |projGrad F L u| ≤ c⁻¹ * F u := by
    rw [le_inv_mul_iff₀ hc]
    exact (mul_le_mul_of_nonneg_left (abs_projGrad_le hF h1 L u) hc.le).trans (hcF u)
  calc |projGrad F L u| * F u ^ (-β) ≤ c⁻¹ * F u * F u ^ (-β) := by
        gcongr
    _ = c⁻¹ * F u ^ (1 - β) := by
        rw [mul_assoc]; congr 1
        rw [show 1 - β = 1 + -β by ring, Real.rpow_add hpos, Real.rpow_one]
    _ ≤ c⁻¹ * 1 := by
        gcongr
        exact Real.rpow_le_one hpos.le hle (by linarith)
    _ = c⁻¹ := mul_one _

omit [MeasurableSpace V] [BorelSpace V] in
/-- Points of a convex body whose span controls the projection, stably under perturbation:
if `x` is linearly independent, there are `δ, c > 0` such that every family `y` within `δ` of
`x` satisfies `c ‖Π_{span y} u‖ ≤ sup_l |⟪y_l, u⟫|`. -/
theorem exists_stable_span_bound {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → V}
    (hx : LinearIndependent ℝ x) :
    ∃ δ > 0, ∃ c > 0, ∀ y : ι → V, (∀ l, ‖y l - x l‖ ≤ δ) → ∀ (u : V) (M : ℝ),
      (∀ l, |inner ℝ (y l) u| ≤ M) →
        c * ‖(Submodule.span ℝ (range y)).starProjection u‖ ≤ M := by
  obtain ⟨K, hK, hanti⟩ := (Fintype.linearCombination ℝ x).toContinuousLinearMap
    |>.exists_antilipschitzWith (by
      exact LinearMap.ker_eq_bot.2 hx.fintypeLinearCombination_injective)
  have hKx : ∀ a : ι → ℝ, ‖a‖ ≤ K * ‖∑ l, a l • x l‖ := by
    intro a
    have := hanti.le_mul_norm_sub a 0
    simpa [Fintype.linearCombination_apply] using this
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨1 / (2 * K * (N + 1)), by positivity, 1 / (2 * K * (N + 1)), by positivity, ?_⟩
  intro y hy u M hM
  obtain ⟨l0⟩ := ‹Nonempty ι›
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM l0)
  have hKy : ∀ a : ι → ℝ, ‖a‖ ≤ 2 * K * ‖∑ l, a l • y l‖ := by
    intro a
    have h3 : ‖∑ l, a l • x l‖ ≤ ‖∑ l, a l • y l‖ + N * (‖a‖ * (1 / (2 * K * (N + 1)))) := by
      have : ∑ l, a l • x l = ∑ l, a l • y l - ∑ l, a l • (y l - x l) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => by rw [smul_sub]; abel
      rw [this]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
      calc ∑ l, ‖a l • (y l - x l)‖ ≤ ∑ _l : ι, ‖a‖ * (1 / (2 * K * (N + 1))) := by
            refine Finset.sum_le_sum fun l _ => ?_
            rw [norm_smul]
            exact mul_le_mul (norm_le_pi_norm a l) (hy l) (norm_nonneg _) (norm_nonneg _)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hN]; rfl
    have h4 := hKx a
    have h5 : K * (N * (‖a‖ * (1 / (2 * K * (N + 1))))) ≤ ‖a‖ / 2 := by
      rw [show K * (N * (‖a‖ * (1 / (2 * K * (N + 1))))) = ‖a‖ / 2 * (N / (N + 1)) by field_simp]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [div_le_one (by positivity)]; linarith
    have h6 := mul_le_mul_of_nonneg_left h3 hK0.le
    rw [mul_add] at h6
    linarith
  set P := (Submodule.span ℝ (range y)).starProjection
  have hmem : P u ∈ Submodule.span ℝ (range y) := Submodule.starProjection_apply_mem _ _
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  have hsq : ‖P u‖ ^ 2 ≤ N * (‖a‖ * M) := by
    have e1 : ‖P u‖ ^ 2 = inner ℝ (P u) u := by
      have h0 : inner ℝ (P u) (u - P u) = 0 :=
        Submodule.sub_starProjection_mem_orthogonal u (P u) hmem
      rw [inner_sub_right, real_inner_self_eq_norm_sq] at h0; linarith
    rw [e1]; conv_lhs => rw [← ha]
    rw [sum_inner]
    calc ∑ l, inner ℝ (a l • y l) u ≤ ∑ _l : ι, ‖a‖ * M := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [real_inner_smul_left]
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul (norm_le_pi_norm a l) (hM l) (abs_nonneg _) (norm_nonneg _)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hN]; rfl
  have hA := hKy a
  rw [ha] at hA
  rcases (norm_nonneg (P u)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact hM0
  · have h7 : ‖P u‖ * ‖P u‖ ≤ ‖P u‖ * (N * (2 * K * M)) := by
      calc _ = ‖P u‖ ^ 2 := by ring
        _ ≤ N * (‖a‖ * M) := hsq
        _ ≤ N * (2 * K * ‖P u‖ * M) := by gcongr
        _ = _ := by ring
    have h8 := le_of_mul_le_mul_left h7 h0
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    have : 0 ≤ K * M := by positivity
    nlinarith

end CriticalCurvature
end
