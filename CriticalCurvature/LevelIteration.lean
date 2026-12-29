module

public import CriticalCurvature.Lorentz

/-!
# Level iteration at the critical exponent

If truncations of `v` satisfy the tested support estimate
`(c-b) μ{v > c} ≤ A μ{v > b}^γ ∫_{v > b} f`, then `v ≤ C A ∫ μ{f > t}^γ dt`.
-/

@[expose] public section

open MeasureTheory Set ENNReal

namespace CriticalCurvature

variable {α : Type*} [MeasurableSpace α]

/-- The explicit constant of the dyadic summation. -/
noncomputable def iterConst (γ : ℝ) : ℝ := (1 - 2 ^ (γ - 1))⁻¹ + (1 - 2 ^ (-γ))⁻¹

theorem two_rpow_lt_one {s : ℝ} (hs : s < 0) : (2 : ℝ) ^ s < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hs

theorem iterConst_pos {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) : 0 < iterConst γ := by
  have a := two_rpow_lt_one (s := γ - 1) (by linarith)
  have b := two_rpow_lt_one (s := -γ) (by linarith)
  unfold iterConst
  have := inv_pos.2 (sub_pos.2 a)
  have := inv_pos.2 (sub_pos.2 b)
  linarith

/-- Finite dyadic sums crossing the value `a`. -/
theorem dyadic_cross {γ M a : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hM : 0 < M) (ha : 0 < a) (n : ℕ) :
    ∑ i ∈ Finset.range n, (M / 2 ^ i) ^ (γ - 1) * min (M / 2 ^ i) a ≤ iterConst γ * a ^ γ := by
  set r : ℝ := 2 ^ (γ - 1) with hr
  set s : ℝ := 2 ^ (-γ) with hs
  have hr0 : 0 < r := by positivity
  have hs0 : 0 < s := by positivity
  have hr1 : r < 1 := two_rpow_lt_one (by linarith)
  have hs1 : s < 1 := two_rpow_lt_one (by linarith)
  have ap : 0 < a ^ γ := by positivity
  -- strengthened statement, by induction on `n`, for every `M`
  have main : ∀ n : ℕ, ∀ M : ℝ, 0 < M →
      ∑ i ∈ Finset.range n, (M / 2 ^ i) ^ (γ - 1) * min (M / 2 ^ i) a
        ≤ if M < a then (1 - s)⁻¹ * M ^ γ
          else (1 - s)⁻¹ * a ^ γ + (1 - r)⁻¹ * a ^ γ - (1 - r)⁻¹ * r * (a * M ^ (γ - 1)) := by
    intro n
    induction n with
    | zero =>
      intro M hM
      simp only [Finset.range_zero, Finset.sum_empty]
      have i1 := inv_pos.2 (sub_pos.2 hs1)
      have i2 := inv_pos.2 (sub_pos.2 hr1)
      split_ifs with hc
      · positivity
      · push Not at hc
        have : a * M ^ (γ - 1) ≤ a ^ γ := by
          calc a * M ^ (γ - 1) ≤ a * a ^ (γ - 1) := by
                gcongr ?_ * ?_
                exact Real.rpow_le_rpow_of_nonpos ha hc (by linarith)
            _ = a ^ γ := by rw [Real.rpow_sub_one ha.ne']; field_simp
        have q0 : 0 < a * M ^ (γ - 1) := by positivity
        have : r * (a * M ^ (γ - 1)) ≤ a ^ γ := by nlinarith
        have := mul_le_mul_of_nonneg_left this i2.le
        have : 0 < (1 - s)⁻¹ * a ^ γ := by positivity
        nlinarith
    | succ n ih =>
      intro M hM
      rw [Finset.sum_range_succ']
      have e : ∀ i : ℕ, M / 2 ^ (i + 1) = (M / 2) / 2 ^ i := by
        intro i; rw [pow_succ]; field_simp
      simp only [e, pow_zero, div_one]
      have IH := ih (M / 2) (by positivity)
      have i1 : (1 - s)⁻¹ * (1 - s) = 1 := inv_mul_cancel₀ (sub_pos.2 hs1).ne'
      have i2 : (1 - r)⁻¹ * (1 - r) = 1 := inv_mul_cancel₀ (sub_pos.2 hr1).ne'
      have j1 := inv_pos.2 (sub_pos.2 hs1)
      have j2 := inv_pos.2 (sub_pos.2 hr1)
      have hMg : M ^ (γ - 1) * M = M ^ γ := by rw [Real.rpow_sub_one hM.ne']; field_simp
      have hMs : (M / 2) ^ γ = s * M ^ γ := by
        rw [Real.div_rpow hM.le (by norm_num), hs, Real.rpow_neg (by norm_num)]; field_simp
      have hMr : r * (M / 2) ^ (γ - 1) = M ^ (γ - 1) := by
        rw [Real.div_rpow hM.le (by norm_num), hr]; field_simp
      have hMg0 : 0 < M ^ γ := by positivity
      by_cases hc : M < a
      · have hc2 : M / 2 < a := by linarith
        rw [ite_eq_left hc2, hMs] at IH
        rw [ite_eq_left hc, min_eq_left hc.le, hMg]
        have : (1 - s)⁻¹ * (s * M ^ γ) + M ^ γ = (1 - s)⁻¹ * M ^ γ := by
          linear_combination (-(M ^ γ)) * i1
        linarith
      · rw [ite_eq_right hc]
        push Not at hc
        rw [min_eq_right hc]
        by_cases hc2 : M / 2 < a
        · rw [ite_eq_left hc2] at IH
          have k1 : (M / 2) ^ γ ≤ a ^ γ := Real.rpow_le_rpow (by positivity) hc2.le h0.le
          have k2 : a * M ^ (γ - 1) ≤ a ^ γ := by
            calc a * M ^ (γ - 1) ≤ a * a ^ (γ - 1) := by
                  gcongr ?_ * ?_
                  exact Real.rpow_le_rpow_of_nonpos ha hc (by linarith)
              _ = a ^ γ := by rw [Real.rpow_sub_one ha.ne']; field_simp
          have k3 := mul_le_mul_of_nonneg_left k1 j1.le
          have k4 := mul_le_mul_of_nonneg_left k2 j2.le
          have k5 : (1 - r)⁻¹ * (a * M ^ (γ - 1))
              = a * M ^ (γ - 1) + (1 - r)⁻¹ * r * (a * M ^ (γ - 1)) := by
            linear_combination (a * M ^ (γ - 1)) * i2
          nlinarith
        · rw [ite_eq_right hc2] at IH
          have k6 : (1 - r)⁻¹ * r * (a * (M / 2) ^ (γ - 1)) = (1 - r)⁻¹ * (a * M ^ (γ - 1)) := by
            rw [← hMr]; ring
          have k5 : (1 - r)⁻¹ * (a * M ^ (γ - 1))
              = a * M ^ (γ - 1) + (1 - r)⁻¹ * r * (a * M ^ (γ - 1)) := by
            linear_combination (a * M ^ (γ - 1)) * i2
          rw [k6, k5] at IH
          linarith
  refine le_trans (main n M hM) ?_
  have j1 := inv_pos.2 (sub_pos.2 hs1)
  have j2 := inv_pos.2 (sub_pos.2 hr1)
  have ic : iterConst γ * a ^ γ = (1 - r)⁻¹ * a ^ γ + (1 - s)⁻¹ * a ^ γ := by
    rw [iterConst, ← hr, ← hs]; ring
  rw [ic]
  split_ifs with hc
  · have k1 : M ^ γ ≤ a ^ γ := Real.rpow_le_rpow hM.le hc.le h0.le
    have := mul_le_mul_of_nonneg_left k1 j1.le
    have : 0 < (1 - r)⁻¹ * a ^ γ := by positivity
    linarith
  · have : 0 < (1 - r)⁻¹ * r * (a * M ^ (γ - 1)) := by positivity
    linarith

theorem setLIntegral_le_layer_min (μ : Measure α) {f : α → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (E : Set α) {u : ℝ≥0∞} (hu : μ E ≤ u) :
    ∫⁻ x in E, ENNReal.ofReal (f x) ∂μ ≤ ∫⁻ t in Ioi (0 : ℝ), min u (μ {x | t < f x}) := by
  rw [lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall hf0) hf.aemeasurable]
  refine lintegral_mono fun t => le_min ?_ (Measure.restrict_apply_le _ _)
  exact le_trans (measure_mono (subset_univ _)) (by simpa using hu)

/-- **Level iteration at the critical exponent.** The tested support estimate for truncations
of `v` between any two positive levels implies `v ≤ 2 A C_γ ∫_0^∞ μ{f > t}^γ dt` a.e. -/
theorem levelIteration (μ : Measure α) [IsFiniteMeasure μ] {γ A : ℝ} (h0 : 0 < γ) (h1 : γ < 1)
    (hA : 0 < A) {v f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (h : ∀ b c : ℝ, 0 < b → b < c → ENNReal.ofReal (c - b) * μ {x | c < v x}
      ≤ ENNReal.ofReal A * (μ {x | b < v x}) ^ γ * ∫⁻ x in {x | b < v x}, ENNReal.ofReal (f x) ∂μ) :
    ∀ᵐ x ∂μ, ENNReal.ofReal (v x)
      ≤ ENNReal.ofReal (2 * A * iterConst γ) * ∫⁻ t in Ioi (0 : ℝ), (μ {x | t < f x}) ^ γ := by
  set N : ℝ≥0∞ := ∫⁻ t in Ioi (0 : ℝ), (μ {x | t < f x}) ^ γ with hN
  have hC := iterConst_pos h0 h1
  have hc0 : 0 < 2 * A * iterConst γ := by positivity
  rcases eq_or_ne N ⊤ with hT | hT
  · rw [hT, ENNReal.mul_top (by simpa using hc0)]; simp
  rcases eq_or_ne (μ univ) 0 with hμ | hμ
  · rw [Measure.measure_univ_eq_zero.1 hμ]; simp
  set M : ℝ := (μ univ).toReal with hM
  have hMpos : 0 < M := ENNReal.toReal_pos hμ (measure_ne_top _ _)
  have hMe : μ univ = ENNReal.ofReal M := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  let u : ℕ → ℝ := fun i => M / 2 ^ i
  have hu : ∀ i, 0 < u i := fun i => by positivity
  have Dm : Measurable fun t : ℝ => μ {x | t < f x} :=
    Antitone.measurable fun s t hst => measure_mono fun x hx => lt_of_le_of_lt hst hx
  let J : ℕ → ℝ≥0∞ := fun i => ∫⁻ t in Ioi (0 : ℝ), min (ENNReal.ofReal (u i)) (μ {x | t < f x})
  let S : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal (2 * A * (u i) ^ (γ - 1)) * J i
  have hS : ∀ n, ∑ i ∈ Finset.range n, S i ≤ ENNReal.ofReal (2 * A * iterConst γ) * N := by
    intro n
    have mm : ∀ i, Measurable fun t : ℝ =>
        ENNReal.ofReal ((u i) ^ (γ - 1)) * min (ENNReal.ofReal (u i)) (μ {x | t < f x}) :=
      fun i => (measurable_const.min Dm).const_mul _
    calc ∑ i ∈ Finset.range n, S i
        = ENNReal.ofReal (2 * A) * ∑ i ∈ Finset.range n, ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal ((u i) ^ (γ - 1)) * min (ENNReal.ofReal (u i)) (μ {x | t < f x}) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [lintegral_const_mul _ (measurable_const.min Dm), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (2 * A) * ∫⁻ t in Ioi (0 : ℝ), ∑ i ∈ Finset.range n,
            ENNReal.ofReal ((u i) ^ (γ - 1)) * min (ENNReal.ofReal (u i)) (μ {x | t < f x}) := by
          rw [lintegral_finsetSum _ fun i _ => mm i]
      _ ≤ ENNReal.ofReal (2 * A) * ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (iterConst γ) * (μ {x | t < f x}) ^ γ := by
          gcongr with t
          rcases eq_or_ne (μ {x | t < f x}) 0 with hz | hz
          · simp [hz]
          set a : ℝ := (μ {x | t < f x}).toReal
          have ha : 0 < a := ENNReal.toReal_pos hz (measure_ne_top _ _)
          have hae : μ {x | t < f x} = ENNReal.ofReal a :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
          rw [hae, ENNReal.ofReal_rpow_of_pos ha, ← ENNReal.ofReal_mul hC.le]
          have : ∀ i, ENNReal.ofReal ((u i) ^ (γ - 1)) * min (ENNReal.ofReal (u i)) (ENNReal.ofReal a)
              = ENNReal.ofReal ((u i) ^ (γ - 1) * min (u i) a) := by
            intro i
            rw [← ENNReal.ofReal_min, ← ENNReal.ofReal_mul (by have := hu i; positivity)]
          simp only [this]
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by
            have := hu i; positivity]
          exact ENNReal.ofReal_le_ofReal (dyadic_cross h0 h1 hMpos ha n)
      _ = _ := by
          rw [lintegral_const_mul _ (Dm.pow_const _), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
  set T : ℝ := (ENNReal.ofReal (2 * A * iterConst γ) * N).toReal with hTdef
  have hTfin : ENNReal.ofReal (2 * A * iterConst γ) * N ≠ ⊤ := ENNReal.mul_ne_top (by simp) hT
  have hSfin : ∀ i, S i ≠ ⊤ := fun i => ne_top_of_le_ne_top hTfin
    (le_trans (Finset.single_le_sum (f := S) (fun _ _ => zero_le)
      (Finset.self_mem_range_succ i)) (hS (i + 1)))
  -- main claim, with an arbitrarily small starting height
  have main : ∀ ε : ℝ, 0 < ε → μ {x | T + 3 * ε < v x} = 0 := by
    intro ε hε
    let b : ℕ → ℝ := fun n => ε + ∑ i ∈ Finset.range n, ((S i).toReal + ε / 2 ^ i)
    have hbpos : ∀ n, 0 < b n := fun n => by
      have : 0 ≤ ∑ i ∈ Finset.range n, ((S i).toReal + ε / 2 ^ i) :=
        Finset.sum_nonneg fun i _ => by positivity
      simp only [b]; linarith
    have hbs : ∀ n, b (n + 1) - b n = (S n).toReal + ε / 2 ^ n := fun n => by
      simp only [b, Finset.sum_range_succ]; ring
    have hbT : ∀ n, b n ≤ T + 3 * ε := by
      intro n
      have k1 : ∑ i ∈ Finset.range n, (S i).toReal ≤ T := by
        rw [← ENNReal.toReal_sum fun i _ => hSfin i]
        exact ENNReal.toReal_mono hTfin (hS n)
      have k2 : ∑ i ∈ Finset.range n, ε / 2 ^ i ≤ ε * 2 := by
        have := sum_geometric_two_le n
        calc ∑ i ∈ Finset.range n, ε / 2 ^ i = ε * ∑ i ∈ Finset.range n, (1 / (2 : ℝ)) ^ i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [one_div, inv_pow]; rfl
          _ ≤ _ := by gcongr
      simp only [b, Finset.sum_add_distrib]; linarith
    have step : ∀ n, μ {x | b n < v x} ≤ ENNReal.ofReal (u n) := by
      intro n
      induction n with
      | zero => simp only [u, pow_zero, div_one, ← hMe]; exact measure_mono (subset_univ _)
      | succ n ih =>
        set δ : ℝ := (S n).toReal + ε / 2 ^ n with hδ
        have hδ0 : 0 < δ := by positivity
        have hlt : b n < b (n + 1) := by linarith [hbs n]
        have t1 := h (b n) (b (n + 1)) (hbpos n) hlt
        rw [hbs n] at t1
        have t2 : ENNReal.ofReal A * (μ {x | b n < v x}) ^ γ
            * ∫⁻ x in {x | b n < v x}, ENNReal.ofReal (f x) ∂μ
            ≤ ENNReal.ofReal A * (ENNReal.ofReal (u n)) ^ γ * J n := by
          gcongr
          exact setLIntegral_le_layer_min μ hf hf0 _ ih
        have t3 : ENNReal.ofReal A * (ENNReal.ofReal (u n)) ^ γ * J n
            = S n * ENNReal.ofReal (u n / 2) := by
          have e : A * u n ^ γ = 2 * A * u n ^ (γ - 1) * (u n / 2) := by
            rw [Real.rpow_sub_one (hu n).ne']; field_simp [(hu n).ne']
          rw [ENNReal.ofReal_rpow_of_pos (hu n), ← ENNReal.ofReal_mul hA.le, e,
            ENNReal.ofReal_mul (by have := hu n; positivity)]
          simp only [S]; ring
        have t4 : S n ≤ ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_toReal (hSfin n)]
          exact ENNReal.ofReal_le_ofReal (by rw [hδ]; have : 0 < ε / 2 ^ n := by positivity
                                             linarith)
        have t5 : ENNReal.ofReal δ * μ {x | b (n + 1) < v x}
            ≤ ENNReal.ofReal δ * ENNReal.ofReal (u n / 2) :=
          t1.trans (t2.trans (t3.le.trans (by gcongr)))
        have t6 := (ENNReal.mul_le_mul_iff_right (by simpa using hδ0) (by simp)).1 t5
        have : u (n + 1) = u n / 2 := by simp only [u, pow_succ]; field_simp
        rwa [this]
    have lim : Filter.Tendsto (fun n => ENNReal.ofReal (u n)) Filter.atTop (nhds 0) := by
      have : Filter.Tendsto u Filter.atTop (nhds 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).const_mul M
        simp only [mul_zero] at this
        refine this.congr fun n => ?_
        simp only [u, one_div, inv_pow]; rfl
      simpa using ENNReal.tendsto_ofReal this
    refine le_antisymm (ge_of_tendsto' lim fun n => ?_) zero_le
    exact (measure_mono fun x hx => lt_of_le_of_lt (hbT n) hx).trans (step n)
  have ae : ∀ k : ℕ, ∀ᵐ x ∂μ, v x ≤ T + 3 * (1 / ((k : ℝ) + 1)) := by
    intro k
    have := main (1 / ((k : ℝ) + 1)) (by positivity)
    rw [ae_iff]; simpa only [not_le] using this
  filter_upwards [ae_all_iff.2 ae] with x hx
  have hle : v x ≤ T := by
    have l : Filter.Tendsto (fun k : ℕ => T + 3 * (1 / ((k : ℝ) + 1))) Filter.atTop
        (nhds (T + 3 * 0)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 3).const_add T
    simpa using ge_of_tendsto' l hx
  calc ENNReal.ofReal (v x) ≤ ENNReal.ofReal T := ENNReal.ofReal_le_ofReal hle
    _ = _ := ENNReal.ofReal_toReal hTfin

end CriticalCurvature
end
