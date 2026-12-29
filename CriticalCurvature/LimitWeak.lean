module

public import CriticalCurvature.OuterRadius

/-!
# Weak form of the limit equation

`Approx` records a sequence of solutions with data tending to `1` and its uniform limit `H`.
On compactly supported tests inside `{0 < H}` one can pass to the limit.
-/

@[expose] public section

open MeasureTheory Set Metric Module Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal ContDiff Laplacian

namespace CriticalCurvature

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem cont_mul_local {f ψ : V → ℝ} (hf : ContinuousOn f {0}ᶜ) (hψ : Continuous ψ)
    (h0 : (0 : V) ∉ tsupport ψ) : Continuous fun x => f x * ψ x := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have : (fun x => f x * ψ x) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds h0] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
    exact continuousAt_const.congr this.symm
  · exact (hf.continuousAt (isOpen_compl_singleton.mem_nhds hx)).mul hψ.continuousAt

/-- Green's identity when the first factor is only `C²` off the origin. -/
theorem lap_comm_local {W ψ : V → ℝ} (hW : ContDiffOn ℝ 2 W {0}ᶜ) (hψ : ContDiff ℝ 2 ψ)
    (hc : HasCompactSupport ψ) (h0 : (0 : V) ∉ tsupport ψ) :
    ∫ y, Δ W y * ψ y = ∫ y, W y * Δ ψ y := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (isClosed_tsupport ψ).isOpen_compl 0 h0
  let χ : ContDiffBump (0 : V) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have cχ : ContDiff ℝ 2 fun x => 1 - χ x := contDiff_const.sub χ.contDiff
  have cW : ContDiff ℝ 2 fun x => (1 - χ x) * W x := by
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [χ.eventuallyEq_one] with y hy
      rw [hy]; simp
    · exact cχ.contDiffAt.mul (cdOn_at hW hx)
  have ev : ∀ x ∈ tsupport ψ, (fun x => (1 - χ x) * W x) =ᶠ[𝓝 x] W := fun x hx => by
    have hx' : x ∈ (closedBall (0 : V) (r / 2))ᶜ := fun h =>
      hb (closedBall_subset_ball (by linarith) h) hx
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx'] with y hy
    have : χ y = 0 := χ.zero_of_le_dist (by
      have := mt mem_closedBall.2 hy; exact (not_le.1 this).le)
    rw [this]; simp
  have := integral_lap_comm cW hψ hc
  have e1 : ∀ y, Δ W y * ψ y = ψ y * Δ (fun x => (1 - χ x) * W x) y := fun y => by
    by_cases hy : y ∈ tsupport ψ
    · rw [(laplacian_congr_nhds (ev y hy)).self_of_nhds, mul_comm]
    · rw [image_eq_zero_of_notMem_tsupport hy]; simp
  have e2 : ∀ y, W y * Δ ψ y = Δ ψ y * ((1 - χ y) * W y) := fun y => by
    by_cases hy : y ∈ tsupport ψ
    · rw [show (1 - χ y) * W y = W y from (ev y hy).self_of_nhds, mul_comm]
    · have : ψ =ᶠ[𝓝 y] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hy
      rw [(laplacian_congr_nhds this).self_of_nhds]
      have : Δ (fun _ : V => (0 : ℝ)) y = 0 := by
        rw [lap_eq (stdOrthonormalBasis ℝ V) contDiffAt_const]
        have : ∀ a : V, dd (fun _ : V => (0 : ℝ)) a = fun _ => 0 := fun a => funext fun z => dd_const _ _ _
        simp [this]
      rw [this]; simp
  simp only [e1, e2, this]

/-- A sequence of solutions with data tending to `1`, converging uniformly to `H`. -/
structure Approx {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (F : ℕ → V → ℝ) (β E : ℕ → ℝ)
    (M : ℝ) (H : V → ℝ) (b : ℝ) : Prop where
  dim : 4 ≤ finrank ℝ V
  supp : ∀ i, SupportC2 (F i)
  sub : ∀ i, Sublin M (F i)
  hM : 1 ≤ M
  hβ : ∀ i, 0 < β i ∧ β i < 1
  hb : 0 < b ∧ b < 1
  tb : Tendsto β atTop (𝓝 b)
  hH : Sublin M H
  unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x : V, |F i x - H x| ≤ ε * ‖x‖
  En : ∀ i, 0 ≤ E i
  Et : Tendsto E atTop (𝓝 0)
  err : ∀ i, ∫⁻ u : sphere (0 : V) 1, ENNReal.ofReal |gdata (β i) (F i) u - 1|
    ∂(volume : Measure V).toSphere ≤ ENNReal.ofReal (E i)

theorem cont_gdata {β : ℝ} {F : V → ℝ} (h : SupportC2 F) : ContinuousOn (gdata β F) {0}ᶜ :=
  ((h.smooth.continuousOn.rpow_const fun x hx => Or.inl (h.pos x hx).ne').mul
    (cont_lap h.smooth)).div_const _

theorem gdata_homog {β : ℝ} {F : V → ℝ} (h : SupportC2 F) {r : ℝ} (hr : 0 < r) {x : V}
    (hx : x ≠ 0) : gdata β F (r • x) = r ^ (β - 1) * gdata β F x := by
  have := h.hom.lap (h.smooth) hr hx
  unfold gdata
  rw [this, h.homog r hr, Real.mul_rpow hr.le (h.pos x hx).le,
    show β - 1 = β + (1 - 1 - 1) by ring, Real.rpow_add hr]
  ring

theorem lap_of_gdata (hn : 2 ≤ finrank ℝ V) {β : ℝ} {F : V → ℝ} (h : SupportC2 F) {x : V}
    (hx : x ≠ 0) : Δ F x = ((finrank ℝ V : ℝ) - 1) * gdata β F x * F x ^ (-β) := by
  have := lap_normalized hn (β := β) (R := 1) h one_pos hx
  simpa using this

/-- Error of the data on a shell. -/
theorem shell_error [Nontrivial V] {β : ℝ} (hβ : 0 < β ∧ β < 1) {F : V → ℝ} (h : SupportC2 F)
    {r R : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hR : 1 ≤ R) :
    ∫⁻ x : V, (closedBall (0 : V) R \ ball 0 r).indicator
      (fun x => ENNReal.ofReal |gdata β F x - ‖x‖ ^ (β - 1)|) x
      ≤ ENNReal.ofReal (R ^ finrank ℝ V * r⁻¹)
        * ∫⁻ u : sphere (0 : V) 1, ENNReal.ofReal |gdata β F u - 1|
          ∂(volume : Measure V).toSphere := by
  have mg : Measurable (gdata β F) := measurable_of_continuousOn_compl_singleton 0 (cont_gdata h)
  have mf : Measurable ((closedBall (0 : V) R \ ball 0 r).indicator
      (fun x => ENNReal.ofReal |gdata β F x - ‖x‖ ^ (β - 1)|)) :=
    (((mg.sub (measurable_norm.pow_const _)).abs).ennreal_ofReal).indicator
      (measurableSet_closedBall.diff measurableSet_ball)
  rw [lintegral_polar mf, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun u => ?_
  have hu : ‖(u : V)‖ = 1 := by simp
  have pt : ∀ s ∈ Ioi (0 : ℝ), ENNReal.ofReal (s ^ (finrank ℝ V - 1))
      * (closedBall (0 : V) R \ ball 0 r).indicator
        (fun x => ENNReal.ofReal |gdata β F x - ‖x‖ ^ (β - 1)|) (s • (u : V))
      ≤ (Icc 0 R).indicator (fun _ => ENNReal.ofReal (R ^ (finrank ℝ V - 1) * r⁻¹
        * |gdata β F u - 1|)) s := by
    intro s hs
    have hs : 0 < s := hs
    have ns : ‖s • (u : V)‖ = s := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hs.le]
    by_cases hm : s • (u : V) ∈ closedBall (0 : V) R \ ball 0 r
    · have h1 : s ≤ R := by simpa [ns] using hm.1
      have h2 : r ≤ s := by simpa [ns] using hm.2
      rw [indicator_of_mem hm, indicator_of_mem (show s ∈ Icc 0 R from ⟨hs.le, h1⟩), ns,
        gdata_homog h hs (sphere_ne_zero u), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show s ^ (β - 1) * gdata β F u - s ^ (β - 1) = s ^ (β - 1) * (gdata β F u - 1) by ring,
        abs_mul, abs_of_nonneg (Real.rpow_nonneg hs.le _), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      refine mul_le_mul (pow_le_pow_left₀ hs.le h1 _) ?_ (Real.rpow_nonneg hs.le _) (by positivity)
      calc s ^ (β - 1) ≤ r ^ (β - 1) := Real.rpow_le_rpow_of_nonpos hr h2 (by linarith)
        _ ≤ r ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
        _ = r⁻¹ := Real.rpow_neg_one r
    · rw [indicator_of_notMem hm]; simp
  refine (setLIntegral_mono' measurableSet_Ioi pt).trans ?_
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, sub_zero,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have : finrank ℝ V = finrank ℝ V - 1 + 1 := (Nat.sub_add_cancel Module.finrank_pos).symm
  rw [show R ^ finrank ℝ V = R ^ (finrank ℝ V - 1) * R by rw [← pow_succ, ← this]]
  ring

section
variable {F : ℕ → V → ℝ} {β E : ℕ → ℝ} {M : ℝ} {H : V → ℝ} {b : ℝ}

theorem Approx.pt (h : Approx F β E M H b) (x : V) :
    Tendsto (fun i => F i x) atTop (𝓝 (H x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.unif (ε / (2 * (‖x‖ + 1))) (by positivity)] with i hi
  refine (hi x).trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith [norm_nonneg x]

theorem Approx.lhs_limit (h : Approx F β E M H b) {Φ : V → ℝ} (cΦ : Continuous Φ)
    (hc : HasCompactSupport Φ) :
    Tendsto (fun i => ∫ x, F i x * Φ x) atTop (𝓝 (∫ x, H x * Φ x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => M * ‖x‖ * |Φ x|)
    (fun i => ((h.sub i).continuous.mul cΦ).aestronglyMeasurable) ?_ (fun i => ?_) ?_
  · refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_)
    exact HasCompactSupport.mul_left hc.abs
  · refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((h.sub i).nonneg x)]
    exact mul_le_mul_of_nonneg_right ((h.sub i).le x) (abs_nonneg _)
  · exact Eventually.of_forall fun x => (h.pt x).mul_const _

theorem Approx.rhs_limit (h : Approx F β E M H b) {Ψ : V → ℝ} (cΨ : Continuous Ψ)
    (hc : HasCompactSupport Ψ) (hs : ∀ x ∈ tsupport Ψ, 0 < H x) :
    Tendsto (fun i => ∫ x, Δ (F i) x * Ψ x) atTop
      (𝓝 (∫ x, ((finrank ℝ V : ℝ) - 1) * (‖x‖ ^ (b - 1) * H x ^ (-b)) * Ψ x)) := by
  have hdim := h.dim
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h4 : (4 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hdim
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (finrank ℝ V : ℝ) - 1 := ⟨_, rfl⟩
  have hm0 : 0 < m := by linarith
  have h0 : (0 : V) ∉ tsupport Ψ := fun hh => by
    have := hs 0 hh; rw [h.hH.map_zero] at this; exact lt_irrefl _ this
  -- constants
  obtain ⟨r, hr, hr1, hrK⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ x ∈ tsupport Ψ, r ≤ ‖x‖ := by
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (isClosed_tsupport Ψ).isOpen_compl 0 h0
    refine ⟨min r 1, by positivity, min_le_right _ _, fun x hx => ?_⟩
    by_contra hlt
    exact hb (by simpa using (not_le.1 hlt).trans_le (min_le_left _ _)) hx
  obtain ⟨R, hR1, hRK⟩ : ∃ R : ℝ, 1 ≤ R ∧ ∀ x ∈ tsupport Ψ, ‖x‖ ≤ R := by
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.exists_norm_le
    exact ⟨max R 1, le_max_right _ _, fun x hx => (hR x hx).trans (le_max_left _ _)⟩
  obtain ⟨c, hc0, hc1, hcK⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ x ∈ tsupport Ψ, 2 * c ≤ H x := by
    rcases (tsupport Ψ).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, le_rfl, by simp [he]⟩
    · obtain ⟨x0, hx0, hmin⟩ := hc.isCompact.exists_isMinOn hne h.hH.continuous.continuousOn
      have p := hs x0 hx0
      exact ⟨min (H x0 / 2) 1, by positivity, min_le_right _ _, fun x hx => by
        have : H x0 ≤ H x := hmin hx
        linarith [min_le_left (H x0 / 2) 1]⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ x, |Ψ x| ≤ B := by
    obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous cΨ
    exact ⟨B, hB⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have low : ∀ᶠ i in atTop, ∀ x ∈ tsupport Ψ, c ≤ F i x := by
    filter_upwards [h.unif (c / R) (by positivity)] with i hi x hx
    have h1 := (abs_le.1 (hi x)).1
    have h2 : c / R * ‖x‖ ≤ c := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      exact mul_le_mul_of_nonneg_left (hRK x hx) hc0.le
    linarith [hcK x hx]
  have pw : ∀ i, ∀ x ∈ tsupport Ψ, c ≤ F i x → F i x ^ (-(β i)) ≤ c⁻¹ := fun i x _ hh =>
    calc F i x ^ (-(β i)) ≤ c ^ (-(β i)) :=
          Real.rpow_le_rpow_of_nonpos hc0 hh (by linarith [(h.hβ i).1])
      _ ≤ c ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hc0 hc1 (by linarith [(h.hβ i).2])
      _ = c⁻¹ := Real.rpow_neg_one c
  -- the main part
  let P : ℕ → V → ℝ := fun i x => m * (‖x‖ ^ (β i - 1) * F i x ^ (-(β i)))
  have cP : ∀ i, ContinuousOn (P i) {0}ᶜ := fun i => continuousOn_const.mul
    ((continuous_norm.continuousOn.rpow_const fun x hx => Or.inl (norm_ne_zero_iff.2 hx)).mul
      ((h.supp i).smooth.continuousOn.rpow_const fun x hx => Or.inl ((h.supp i).pos x hx).ne'))
  have main : Tendsto (fun i => ∫ x, P i x * Ψ x) atTop
      (𝓝 (∫ x, m * (‖x‖ ^ (b - 1) * H x ^ (-b)) * Ψ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => m * (r⁻¹ * c⁻¹) * |Ψ x|)
      (Eventually.of_forall fun i => (cont_mul_local (cP i) cΨ h0).aestronglyMeasurable) ?_ ?_ ?_
    · filter_upwards [low] with i hi
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hx : x ∈ tsupport Ψ
      · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hx0 : 0 < ‖x‖ := hr.trans_le (hrK x hx)
        have a1 := Real.rpow_nonneg hx0.le (β i - 1)
        have a2 := Real.rpow_nonneg ((h.sub i).nonneg x) (-(β i))
        rw [abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (pw i x hx (hi x hx)) a2 (by positivity))
          hm0.le
        calc ‖x‖ ^ (β i - 1) ≤ r ^ (β i - 1) :=
              Real.rpow_le_rpow_of_nonpos hr (hrK x hx) (by linarith [(h.hβ i).2])
          _ ≤ r ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith [(h.hβ i).1])
          _ = r⁻¹ := Real.rpow_neg_one r
      · rw [image_eq_zero_of_notMem_tsupport hx]; simp
    · exact (continuous_const.mul cΨ.abs).integrable_of_hasCompactSupport hc.abs.mul_left
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ tsupport Ψ
      · have hx0 : 0 < ‖x‖ := hr.trans_le (hrK x hx)
        exact (((tendsto_const_nhds.rpow (h.tb.sub_const 1) (Or.inl hx0.ne')).mul
          ((h.pt x).rpow h.tb.neg (Or.inl (hs x hx).ne'))).const_mul m).mul_const _
      · rw [image_eq_zero_of_notMem_tsupport hx]; simp
  -- the error part
  have err : Tendsto (fun i => (∫ x, Δ (F i) x * Ψ x) - ∫ x, P i x * Ψ x) atTop (𝓝 0) := by
    have lim : Tendsto (fun i => m * c⁻¹ * B * (R ^ finrank ℝ V * r⁻¹) * E i) atTop (𝓝 0) := by
      simpa using h.Et.const_mul (m * c⁻¹ * B * (R ^ finrank ℝ V * r⁻¹))
    refine squeeze_zero_norm' ?_ lim
    filter_upwards [low] with i hi
    have i1 : Integrable fun x => Δ (F i) x * Ψ x :=
      (cont_mul_local (cont_lap (h.supp i).smooth) cΨ h0).integrable_of_hasCompactSupport hc.mul_left
    have i2 : Integrable fun x => P i x * Ψ x :=
      (cont_mul_local (cP i) cΨ h0).integrable_of_hasCompactSupport hc.mul_left
    rw [← integral_sub i1 i2, ← ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by positivity) (h.En i)), ofReal_norm]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc]
    refine le_trans ?_ (mul_le_mul_right ((shell_error (h.hβ i) (h.supp i) hr hr1 hR1).trans
      (mul_le_mul_right (h.err i) _)) _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ tsupport Ψ
    · have hx0 : x ≠ 0 := fun hh => h0 (hh ▸ hx)
      have hmem : x ∈ closedBall (0 : V) R \ ball 0 r :=
        ⟨by simpa using hRK x hx, by simpa using hrK x hx⟩
      rw [indicator_of_mem hmem, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have a2 := Real.rpow_nonneg ((h.sub i).nonneg x) (-(β i))
      have e : Δ (F i) x * Ψ x - P i x * Ψ x
          = m * F i x ^ (-(β i)) * Ψ x * (gdata (β i) (F i) x - ‖x‖ ^ (β i - 1)) := by
        rw [lap_of_gdata (β := β i) (by omega) (h.supp i) hx0, ← hm]; simp only [P]; ring
      rw [e, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pw i x hx (hi x hx)) hm0.le) (hB x)
        (abs_nonneg _) (by positivity)
    · rw [image_eq_zero_of_notMem_tsupport hx]; simp
  have := err.add main
  rw [← hm]
  simpa using this

/-- Weak form of the limit equation on `{0 < H}`. -/
theorem Approx.weak_limit (h : Approx F β E M H b) {Ψ : V → ℝ} (cΨ : ContDiff ℝ 2 Ψ)
    (hc : HasCompactSupport Ψ) (hs : ∀ x ∈ tsupport Ψ, 0 < H x) :
    ∫ x, H x * Δ Ψ x = ∫ x, ((finrank ℝ V : ℝ) - 1) * (‖x‖ ^ (b - 1) * H x ^ (-b)) * Ψ x := by
  have h0 : (0 : V) ∉ tsupport Ψ := fun hh => by
    have := hs 0 hh; rw [h.hH.map_zero] at this; exact lt_irrefl _ this
  have cL : Continuous (Δ Ψ) := by
    rw [show Δ Ψ = fun x => ∑ i, dd (dd Ψ (stdOrthonormalBasis ℝ V i)) (stdOrthonormalBasis ℝ V i) x
      from funext fun x => lap_eq _ cΨ.contDiffAt]
    exact continuous_finsetSum _ fun i _ => continuous_dd
      ((cΨ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const) _
  have cc : HasCompactSupport (Δ Ψ) := by
    rw [show Δ Ψ = fun x => ∑ i, dd (dd Ψ (stdOrthonormalBasis ℝ V i)) (stdOrthonormalBasis ℝ V i) x
      from funext fun x => lap_eq _ cΨ.contDiffAt]
    refine hc.mono' fun x hx => ?_
    by_contra hx'
    refine hx (Finset.sum_eq_zero fun i _ => ?_)
    have e : Ψ =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hx'
    rw [dd_congr (dd_eventuallyEq e _)]
    have : dd (fun _ : V => (0 : ℝ)) (stdOrthonormalBasis ℝ V i) = fun _ => 0 :=
      funext fun z => dd_const _ _ _
    rw [this, dd_const]
  refine tendsto_nhds_unique (h.lhs_limit cL cc) ((h.rhs_limit cΨ.continuous hc hs).congr fun i => ?_)
  exact lap_comm_local (h.supp i).smooth cΨ hc h0

omit [MeasurableSpace V] [BorelSpace V] in
theorem norm_lt_shift {x z : V} (hz : ‖z‖ = 1) (hx : 0 < ⟪x, z⟫) : 0 < ‖x‖ ∧ ‖x‖ < ‖x + z‖ := by
  refine ⟨norm_pos_iff.2 (by rintro rfl; simp at hx), ?_⟩
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [norm_add_sq_real, hz]; linarith

theorem weight_strict {x0 z : V} {m b : ℝ} {H : V → ℝ} (hm : 0 < m) (cH : Continuous H)
    (hb : b < 1) (hz : ‖z‖ = 1) {χ : ContDiffBump x0}
    (sub : ∀ x ∈ tsupport (χ : V → ℝ), 0 < H x ∧ 0 < ⟪x, z⟫)
    (heq : ∫ x, m * (‖x + z‖ ^ (b - 1) * H x ^ (-b)) * χ x
      = ∫ x, m * (‖x‖ ^ (b - 1) * H x ^ (-b)) * χ x) : False := by
  have cw : ∀ k : V → V, Continuous k → (∀ x ∈ tsupport (χ : V → ℝ), k x ≠ 0) →
      Continuous fun x => m * (‖k x‖ ^ (b - 1) * H x ^ (-b)) * χ x := by
    intro k ck hk
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ tsupport (χ : V → ℝ)
    · exact (continuousAt_const.mul ((ck.norm.continuousAt.rpow_const
        (Or.inl (norm_ne_zero_iff.2 (hk x hx)))).mul (cH.continuousAt.rpow_const
          (Or.inl (sub x hx).1.ne')))).mul χ.continuous.continuousAt
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isClosed_tsupport (χ : V → ℝ)).isOpen_compl.mem_nhds hx] with w hw
      rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
  have c1 := cw (fun x => x) continuous_id fun x hx =>
    norm_pos_iff.1 (norm_lt_shift hz (sub x hx).2).1
  have c2 := cw (fun x => x + z) (by fun_prop) fun x hx => by
    have := norm_lt_shift hz (sub x hx).2
    exact norm_pos_iff.1 (this.1.trans this.2)
  have i1 := c1.integrable_of_hasCompactSupport (μ := volume) χ.hasCompactSupport.mul_left
  have i2 := c2.integrable_of_hasCompactSupport (μ := volume) χ.hasCompactSupport.mul_left
  have hd := integral_sub i1 i2
  rw [heq, sub_self] at hd
  have cD := c1.sub c2
  have hx : x0 ∈ tsupport (χ : V → ℝ) := by
    rw [χ.tsupport_eq]; exact mem_closedBall_self χ.rOut_pos.le
  have pt : ∀ x, m * (‖x‖ ^ (b - 1) * H x ^ (-b)) * χ x - m * (‖x + z‖ ^ (b - 1) * H x ^ (-b)) * χ x
      = m * ((‖x‖ ^ (b - 1) - ‖x + z‖ ^ (b - 1)) * H x ^ (-b)) * χ x := fun x => by ring
  have pos := cD.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := volume) (x := x0)
    (HasCompactSupport.sub χ.hasCompactSupport.mul_left χ.hasCompactSupport.mul_left) ?_ ?_
  · exact absurd hd pos.ne'
  · intro x
    simp only [Pi.sub_apply, Pi.zero_apply]
    rw [pt]
    by_cases hx : x ∈ tsupport (χ : V → ℝ)
    · obtain ⟨a1, a2⟩ := sub x hx
      obtain ⟨a3, a4⟩ := norm_lt_shift hz a2
      have := Real.rpow_le_rpow_of_nonpos a3 a4.le (by linarith : b - 1 ≤ 0)
      exact mul_nonneg (mul_nonneg hm.le (mul_nonneg (by linarith)
        (Real.rpow_nonneg a1.le _))) χ.nonneg
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  · simp only [Pi.sub_apply]
    rw [pt]
    obtain ⟨a3, a4⟩ := norm_lt_shift hz (sub _ hx).2
    have := Real.rpow_lt_rpow_of_neg a3 a4 (by linarith : b - 1 < 0)
    have e : χ x0 = 1 := χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le)
    rw [e, mul_one]
    exact (mul_pos hm (mul_pos (by linarith) (Real.rpow_pos_of_pos (sub _ hx).1 _))).ne'

theorem lap_shift {χ : V → ℝ} (cχ : ContDiff ℝ 2 χ) (a x : V) :
    Δ (fun x => χ (x + a)) x = Δ χ (x + a) := by
  have c : ContDiff ℝ 2 fun x => χ (x + a) := cχ.comp (contDiff_id.add contDiff_const)
  rw [lap_eq (stdOrthonormalBasis ℝ V) c.contDiffAt, lap_eq (stdOrthonormalBasis ℝ V) cχ.contDiffAt]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∀ (f : V → ℝ) (e : V), dd (fun x => f (x + a)) e = fun x => dd f e (x + a) :=
    fun f e => funext fun x => by simp only [dd]; rw [fderiv_comp_add_right]
  simp only [this]

theorem Approx.shift_eq (h : Approx F β E M H b) {z : V} (inv : ∀ t : ℝ, ∀ x, H (x + t • z) = H x)
    {χ : V → ℝ} (cχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) (hs : ∀ x ∈ tsupport χ, 0 < H x) :
    ∫ x, ((finrank ℝ V : ℝ) - 1) * (‖x‖ ^ (b - 1) * H x ^ (-b)) * χ x
      = ∫ x, ((finrank ℝ V : ℝ) - 1) * (‖x + z‖ ^ (b - 1) * H x ^ (-b)) * χ x := by
  obtain ⟨a, ha⟩ : ∃ a : V, a = (-1 : ℝ) • z := ⟨_, rfl⟩
  have inv' : ∀ x, H (x + a) = H x := fun x => by rw [ha, inv]
  have haz : ∀ x, x + a + z = x := fun x => by rw [ha]; simp
  have cΨ : ContDiff ℝ 2 fun x => χ (x + a) := cχ.comp (contDiff_id.add contDiff_const)
  have tsΨ : tsupport (fun x => χ (x + a)) = Homeomorph.addRight a ⁻¹' tsupport χ :=
    tsupport_comp_eq_preimage χ (Homeomorph.addRight a)
  have hcΨ : HasCompactSupport fun x => χ (x + a) := hc.comp_homeomorph (Homeomorph.addRight a)
  have w1 := h.weak_limit cχ hc hs
  have w2 := h.weak_limit cΨ hcΨ fun x hx => by
    rw [tsΨ] at hx
    have := hs _ hx
    rwa [Homeomorph.coe_addRight, inv'] at this
  have s1 : ∫ x, H x * Δ (fun x => χ (x + a)) x = ∫ x, H x * Δ χ x := by
    rw [← integral_add_right_eq_self (fun x => H x * Δ χ x) a]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show H x * Δ (fun x => χ (x + a)) x = H (x + a) * Δ χ (x + a)
    rw [inv', lap_shift cχ]
  rw [← w1, ← s1, w2, ← integral_add_right_eq_self (fun x => ((finrank ℝ V : ℝ) - 1)
    * (‖x + z‖ ^ (b - 1) * H x ^ (-b)) * χ x) a]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show _ = ((finrank ℝ V : ℝ) - 1) * (‖x + a + z‖ ^ (b - 1) * H (x + a) ^ (-b)) * χ (x + a)
  rw [haz, inv']

/-- The limit is not translation invariant in any direction. -/
theorem Approx.no_line (h : Approx F β E M H b) {y z : V} (hy : 0 < H y) (hz : ‖z‖ = 1)
    (h1 : H z = 0) (h2 : H (-z) = 0) : False := by
  have hdim := h.dim
  have h4 : (4 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hdim
  have inv : ∀ t : ℝ, ∀ x, H (x + t • z) = H x := by
    have k : ∀ t : ℝ, H (t • z) = 0 := fun t => by
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · rw [show t • z = (-t) • -z by simp, h.hH.homog _ (by linarith), h2, mul_zero]
      · rw [zero_smul, h.hH.map_zero]
      · rw [h.hH.homog _ ht, h1, mul_zero]
    intro t x
    have a1 := h.hH.add_le x (t • z)
    have a2 := h.hH.add_le (x + t • z) ((-t) • z)
    rw [k] at a1 a2
    rw [show x + t • z + (-t) • z = x by rw [neg_smul]; abel] at a2
    linarith
  -- a base point with positive component along `z`
  let x0 : V := y + (1 - ⟪y, z⟫) • z
  have hx0 : 0 < H x0 := by rw [inv]; exact hy
  have hi0 : ⟪x0, z⟫ = 1 := by
    simp only [x0, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hz]; ring
  have op : IsOpen ({x : V | 0 < H x} ∩ {x : V | 0 < ⟪x, z⟫}) :=
    (isOpen_lt continuous_const h.hH.continuous).inter
      (isOpen_lt continuous_const (by fun_prop))
  obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 op x0 ⟨hx0, by rw [mem_ofPred_eq, hi0]; norm_num⟩
  let χ : ContDiffBump x0 := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have sub : ∀ x ∈ tsupport (χ : V → ℝ), 0 < H x ∧ 0 < ⟪x, z⟫ := fun x hx => by
    rw [χ.tsupport_eq] at hx
    exact hrb (closedBall_subset_ball (show r / 2 < r by linarith) hx)
  have cχ : ContDiff ℝ 2 (χ : V → ℝ) := χ.contDiff
  exact weight_strict (by linarith) h.hH.continuous h.hb.2 hz sub
    (h.shift_eq inv cχ χ.hasCompactSupport fun x hx => (sub x hx).1).symm

end

end CriticalCurvature
end
