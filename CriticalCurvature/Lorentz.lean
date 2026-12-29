module

public import CriticalCurvature.Defs

/-!
# The critical Lorentz functional and layer-cake pairing

`lorentzN μ m F = ∫_0^∞ μ {|F| > t}^(2/m) dt` is the functional `N` of the paper.
All integrals are `ℝ≥0∞`-valued, so no finiteness is hidden.
-/

@[expose] public section

open MeasureTheory Set ENNReal

namespace CriticalCurvature

variable {α : Type*} [MeasurableSpace α]

/-- **Layer pairing.** A set estimate `∫_D W ≤ A μ(D)^(2/m)` for all measurable `D`
upgrades to `∫ |F| W ≤ A N(F)`. -/
theorem layerPairing (μ : Measure α) {m : ℝ} {W : α → ℝ≥0∞} (hW : Measurable W)
    {F : α → ℝ} (hF : Measurable F) {A : ℝ≥0∞}
    (h : ∀ D, MeasurableSet D → ∫⁻ x in D, W x ∂μ ≤ A * (μ D) ^ (2 / m)) :
    ∫⁻ x, ENNReal.ofReal |F x| * W x ∂μ ≤ A * lorentzN μ m F := by
  have habs : Measurable fun x => |F x| := hF.abs
  have h1 : ∫⁻ x, ENNReal.ofReal |F x| * W x ∂μ
      = ∫⁻ x, ENNReal.ofReal |F x| ∂(μ.withDensity W) := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hW habs.ennreal_ofReal]
    exact lintegral_congr fun x => by simp [mul_comm]
  rw [h1, lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall fun x => abs_nonneg _)
    habs.aemeasurable, lorentzN]
  have hmeas : Measurable fun t : ℝ => (μ {x | t < |F x|}) ^ (2 / m) := by
    apply Measurable.pow_const
    exact Antitone.measurable fun s t hst => measure_mono fun x hx => lt_of_le_of_lt hst hx
  rw [← lintegral_const_mul _ hmeas]
  refine lintegral_mono fun t => ?_
  have hD : MeasurableSet {x | t < |F x|} := measurableSet_lt measurable_const habs
  simpa [withDensity_apply _ hD] using h _ hD

/-- The `L¹` norm is controlled by `N` on a finite measure space. -/
theorem lintegral_abs_le_lorentzN (μ : Measure α) {m : ℝ} (hm : 2 ≤ m)
    {F : α → ℝ} (hF : Measurable F) :
    ∫⁻ x, ENNReal.ofReal |F x| ∂μ ≤ (μ univ) ^ (1 - 2 / m) * lorentzN μ m F := by
  have hm0 : 0 < m := by linarith
  have h2 : 0 ≤ 1 - 2 / m := by rw [sub_nonneg, div_le_one hm0]; exact hm
  have h3 : 0 ≤ 2 / m := by positivity
  have := layerPairing μ (m := m) (W := fun _ => 1) measurable_const hF
    (A := (μ univ) ^ (1 - 2 / m)) (by
      intro D _
      simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul]
      calc μ D = (μ D) ^ ((1 - 2 / m) + 2 / m) := by simp
        _ = (μ D) ^ (1 - 2 / m) * (μ D) ^ (2 / m) := ENNReal.rpow_add_of_nonneg _ _ h2 h3
        _ ≤ _ := by gcongr; exact subset_univ D)
  simpa using this

theorem lorentzN_mono (μ : Measure α) {m : ℝ} (hm : 0 < m) {F G : α → ℝ}
    (h : ∀ x, |F x| ≤ |G x|) : lorentzN μ m F ≤ lorentzN μ m G := by
  refine lintegral_mono fun t => ?_
  have : 0 ≤ 2 / m := by positivity
  exact ENNReal.rpow_le_rpow (measure_mono fun x hx => lt_of_lt_of_le hx (h x)) this

theorem lorentzN_neg (μ : Measure α) (m : ℝ) (F : α → ℝ) :
    lorentzN μ m (fun x => -F x) = lorentzN μ m F := by simp [lorentzN]

theorem lintegral_Ioi_scale (f : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    ∫⁻ t in Ioi (0 : ℝ), f t = ENNReal.ofReal c * ∫⁻ t in Ioi (0 : ℝ), f (c * t) := by
  have himg : (fun t => c * t) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext y; constructor
    · rintro ⟨t, ht, rfl⟩; exact mul_pos hc ht
    · intro hy; exact ⟨y / c, div_pos hy hc, by field_simp⟩
  have := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ)) (f := fun t => c * t)
    (f' := fun _ => c) measurableSet_Ioi
    (fun x _ => by simpa using ((hasDerivAt_id x).const_mul c).hasDerivWithinAt)
    (fun x _ y _ h => mul_left_cancel₀ hc.ne' h) f
  rw [himg] at this
  rw [this, lintegral_const_mul' _ _ (by finiteness), abs_of_pos hc]

/-- Exact homogeneity of `N`. -/
theorem lorentzN_const_mul (μ : Measure α) {m : ℝ} (hm : 0 < m) (c : ℝ) (F : α → ℝ) :
    lorentzN μ m (fun x => c * F x) = ENNReal.ofReal |c| * lorentzN μ m F := by
  rcases eq_or_ne c 0 with rfl | hc
  · have h2 : 0 < 2 / m := by positivity
    simp only [lorentzN, zero_mul, abs_zero, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi]
    · simp
    · intro t ht
      have : {x : α | t < 0} = ∅ := by ext; simp [le_of_lt (mem_Ioi.1 ht)]
      simp [this, h2]
  · have hc' : 0 < |c| := abs_pos.2 hc
    have key := lintegral_Ioi_scale (fun t => (μ {x | t < |c * F x|}) ^ (2 / m)) hc'
    have e : ∀ t : ℝ, {x | |c| * t < |c * F x|} = {x | t < |F x|} := by
      intro t; ext x; simp [abs_mul, hc']
    simp only [e] at key
    rw [lorentzN, lorentzN, key]

/-- `N` is a quasi-norm: `N(F+G) ≤ 2 (N(F) + N(G))` when `m ≥ 2`. -/
theorem lorentzN_add_le (μ : Measure α) {m : ℝ} (hm : 2 ≤ m) {F G : α → ℝ} :
    lorentzN μ m (fun x => F x + G x) ≤ 2 * (lorentzN μ m F + lorentzN μ m G) := by
  have hm0 : 0 < m := by linarith
  have h2 : 0 ≤ 2 / m := by positivity
  have h21 : 2 / m ≤ 1 := by rw [div_le_one hm0]; exact hm
  have half : ∀ H : α → ℝ, ∫⁻ t in Ioi (0 : ℝ), (μ {x | t / 2 < |H x|}) ^ (2 / m)
      = 2 * lorentzN μ m H := by
    intro H
    have := lorentzN_const_mul μ hm0 2 H
    simp only [lorentzN] at this ⊢
    rw [show ENNReal.ofReal |(2 : ℝ)| = 2 by simp] at this
    rw [← this]
    refine lintegral_congr fun t => ?_
    congr 2; ext x
    simp only [mem_ofPred_eq, abs_mul, abs_two]
    constructor <;> intro h <;> linarith
  have hmeas : Measurable fun t : ℝ => (μ {x | t / 2 < |F x|}) ^ (2 / m) := by
    apply Measurable.pow_const
    exact Antitone.measurable fun s t hst => measure_mono fun x hx =>
      lt_of_le_of_lt (by linarith) (mem_ofPred.1 hx)
  calc lorentzN μ m (fun x => F x + G x)
      ≤ ∫⁻ t in Ioi (0 : ℝ), ((μ {x | t / 2 < |F x|}) ^ (2 / m)
          + (μ {x | t / 2 < |G x|}) ^ (2 / m)) := by
        refine lintegral_mono fun t => ?_
        refine le_trans (ENNReal.rpow_le_rpow ?_ h2) (ENNReal.rpow_add_le_add_rpow _ _ h2 h21)
        refine le_trans (measure_mono ?_) (measure_union_le _ _)
        intro x hx
        simp only [mem_ofPred_eq, mem_union] at hx ⊢
        by_contra hcon
        push Not at hcon
        have := abs_add_le (F x) (G x)
        linarith [hcon.1, hcon.2]
    _ = _ := by rw [lintegral_add_left hmeas, half, half, mul_add]

/-- **Weak tails give the set estimate**, including the endpoint exponent. If
`μ{W > t} ≤ B t^(-q)` for `t > 0`, `q > 1`, then `∫_D W ≤ (q/(q-1)) B^(1/q) μ(D)^(1-1/q)`. -/
theorem setBound_of_weakTail (μ : Measure α) [IsFiniteMeasure μ] {q B : ℝ} (hq : 1 < q)
    (hB : 0 < B) {W : α → ℝ} (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x)
    (h : ∀ t : ℝ, 0 < t → μ {x | t < W x} ≤ ENNReal.ofReal (B * t ^ (-q)))
    (D : Set α) :
    ∫⁻ x in D, ENNReal.ofReal (W x) ∂μ
      ≤ ENNReal.ofReal (q / (q - 1) * B ^ (1 / q)) * (μ D) ^ (1 - 1 / q) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  rcases eq_or_ne (μ D) 0 with h0 | h0
  · rw [Measure.restrict_eq_zero.2 h0]; simp
  set d : ℝ := (μ D).toReal with hd
  have hdpos : 0 < d := ENNReal.toReal_pos h0 (measure_ne_top μ D)
  have hdD : μ D = ENNReal.ofReal d := (ENNReal.ofReal_toReal (measure_ne_top μ D)).symm
  set T : ℝ := (B / d) ^ (1 / q) with hT
  have hTpos : 0 < T := by positivity
  rw [lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall hW0) hW.aemeasurable]
  have split : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hTpos.le).symm
  rw [split]
  refine le_trans (lintegral_union_le _ _ _) ?_
  have b1 : ∫⁻ t in Ioc 0 T, (μ.restrict D) {x | t < W x} ≤ ENNReal.ofReal (d * T) := by
    calc _ ≤ ∫⁻ _ in Ioc 0 T, ENNReal.ofReal d := by
          refine lintegral_mono fun t => ?_
          rw [← hdD]
          exact le_trans (measure_mono (subset_univ _)) (by simp)
      _ = _ := by simp [ENNReal.ofReal_mul hdpos.le]
  have hint : IntegrableOn (fun t : ℝ => B * t ^ (-q)) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hTpos).const_mul B
  have b2 : ∫⁻ t in Ioi T, (μ.restrict D) {x | t < W x}
      ≤ ENNReal.ofReal (B * (T ^ (1 - q) / (q - 1))) := by
    calc _ ≤ ∫⁻ t in Ioi T, ENNReal.ofReal (B * t ^ (-q)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
          exact le_trans (Measure.restrict_apply_le _ _) (h t (hTpos.trans ht))
      _ = ENNReal.ofReal (∫ t in Ioi T, B * t ^ (-q)) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint]
          refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
          have : 0 < t := hTpos.trans ht
          simp only [Pi.zero_apply]; positivity
      _ = _ := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hTpos]
          congr 2
          rw [show -q + 1 = -(q - 1) by ring, show 1 - q = -(q - 1) by ring, neg_div_neg_eq]
  refine le_trans (add_le_add b1 b2) ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), hdD,
    ENNReal.ofReal_rpow_of_pos hdpos, ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  have e1 : d * T = B ^ (1 / q) * d ^ (1 - 1 / q) := by
    rw [hT, Real.div_rpow hB.le hdpos.le, Real.rpow_sub hdpos, Real.rpow_one]; ring
  have e2 : B * T ^ (1 - q) = B ^ (1 / q) * d ^ (1 - 1 / q) := by
    rw [hT, ← Real.rpow_mul (by positivity), Real.div_rpow hB.le hdpos.le]
    have x1 : 1 / q * (1 - q) = 1 / q - 1 := by field_simp
    rw [x1, Real.rpow_sub hB, Real.rpow_one, show 1 / q - 1 = -(1 - 1 / q) by ring,
      Real.rpow_neg hdpos.le]
    field_simp
  rw [e1, mul_div_assoc', e2]
  field_simp
  ring

/-- The two previous steps in one line, at the exponent `q = m/(m-2)`. -/
theorem pairing_of_weakTail (μ : Measure α) [IsFiniteMeasure μ] {m B : ℝ} (hm : 2 < m)
    (hB : 0 < B) {W : α → ℝ} (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x)
    (h : ∀ t : ℝ, 0 < t → μ {x | t < W x} ≤ ENNReal.ofReal (B * t ^ (-(m / (m - 2)))))
    {F : α → ℝ} (hF : Measurable F) :
    ∫⁻ x, ENNReal.ofReal (|F x| * W x) ∂μ
      ≤ ENNReal.ofReal (m / 2 * B ^ (1 - 2 / m)) * lorentzN μ m F := by
  have hm2 : 0 < m - 2 := by linarith
  have hm0 : 0 < m := by linarith
  have hq : 1 < m / (m - 2) := by rw [one_lt_div hm2]; linarith
  simp only [ENNReal.ofReal_mul (abs_nonneg _)]
  refine layerPairing μ hW.ennreal_ofReal hF fun D _ => ?_
  have := setBound_of_weakTail μ hq hB hW hW0 h D
  have e1 : 1 / (m / (m - 2)) = 1 - 2 / m := by field_simp
  have e2 : m / (m - 2) / (m / (m - 2) - 1) = m / 2 := by
    have : m / (m - 2) - 1 = 2 / (m - 2) := by field_simp; ring
    rw [this]; field_simp
  rwa [e1, e2, show 1 - (1 - 2 / m) = 2 / m by ring] at this

end CriticalCurvature
end
