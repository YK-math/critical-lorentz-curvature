module

public import CriticalCurvature.KernelBound

/-!
# Pairing with the renormalized Newtonian kernel

For `‖x‖ = 1` the kernel `kK x`, weighted by `‖y‖^(s-2)`, pairs with a `0`-homogeneous function
in terms of its critical Lorentz functional on the sphere.
-/

@[expose] public section

open MeasureTheory Set Metric Module Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal

namespace CriticalCurvature

section radial

theorem lintegral_radW {s : ℝ} (h1 : 1 < s) (h2 : s < 2) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (radW s r) ≤ ENNReal.ofReal (1 / (s - 1) + 1 / (2 - s)) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ)),
    lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl), ENNReal.ofReal_add
      (by have : 0 < s - 1 := by linarith
          positivity) (by have : 0 < 2 - s := by linarith
                          positivity)]
  refine add_le_add ?_ ?_
  · rw [setLIntegral_congr_fun (g := fun r => ENNReal.ofReal (r ^ (s - 2))) measurableSet_Ioc
      (fun r hr => by simp only [radW]; rw [ite_eq_left]; exact hr.2)]
    have int : IntegrableOn (fun r : ℝ => r ^ (s - 2)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    rw [← ofReal_integral_eq_lintegral_ofReal int
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr =>
        Real.rpow_nonneg hr.1.le _)), ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith)), Real.one_rpow, Real.zero_rpow (by linarith)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [show s - 2 + 1 = s - 1 by ring, sub_zero]
  · rw [setLIntegral_congr_fun (g := fun r => ENNReal.ofReal (r ^ (s - 3))) measurableSet_Ioi
      (fun r hr => by simp only [radW]; rw [ite_eq_right]; exact not_le.2 hr)]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr =>
        Real.rpow_nonneg (zero_lt_one.trans hr).le _)),
      integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [show s - 3 + 1 = -(2 - s) by ring, neg_div_neg_eq]

theorem lintegral_cauchy {p a : ℝ} (hp : 1 ≤ p) (ha : 0 < a) :
    ∫⁻ r : ℝ, ENNReal.ofReal (((1 - r) ^ 2 + a ^ 2) ^ (-p))
      ≤ ENNReal.ofReal (Real.pi * a ^ (1 - 2 * p)) := by
  have pt : ∀ r : ℝ, ((1 - r) ^ 2 + a ^ 2) ^ (-p) ≤ a ^ (-(2 * p)) * (1 + ((r - 1) / a) ^ 2)⁻¹ := by
    intro r
    have e : (1 - r) ^ 2 + a ^ 2 = a ^ 2 * (1 + ((r - 1) / a) ^ 2) := by field_simp; ring
    have h1 : 1 ≤ 1 + ((r - 1) / a) ^ 2 := by linarith [sq_nonneg ((r - 1) / a)]
    rw [e, Real.mul_rpow (by positivity) (by positivity)]
    have e2 : (a ^ 2) ^ (-p) = a ^ (-(2 * p)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; congr 1; push_cast; ring
    rw [e2]
    gcongr
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have i1 : Integrable fun r : ℝ => (1 + ((r - 1) / a) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_div ha.ne').comp_sub_right 1
  have v1 : ∫ r : ℝ, (1 + ((r - 1) / a) ^ 2)⁻¹ = a * Real.pi := by
    rw [integral_sub_right_eq_self (fun r : ℝ => (1 + (r / a) ^ 2)⁻¹) 1,
      Measure.integral_comp_div (fun r : ℝ => (1 + r ^ 2)⁻¹) a, integral_univ_inv_one_add_sq,
      abs_of_pos ha, smul_eq_mul]
  calc _ ≤ ∫⁻ r : ℝ, ENNReal.ofReal (a ^ (-(2 * p)) * (1 + ((r - 1) / a) ^ 2)⁻¹) :=
        lintegral_mono fun r => ENNReal.ofReal_le_ofReal (pt r)
    _ = ENNReal.ofReal (∫ r : ℝ, a ^ (-(2 * p)) * (1 + ((r - 1) / a) ^ 2)⁻¹) :=
        (ofReal_integral_eq_lintegral_ofReal (i1.const_mul _)
          (Eventually.of_forall fun r => by positivity)).symm
    _ = _ := by
        rw [integral_const_mul, v1, show 1 - 2 * p = -(2 * p) + 1 by ring, Real.rpow_add_one ha.ne']
        congr 1; ring

end radial

section geom
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The renormalized Newtonian kernel with pole `x`. -/
noncomputable def kK {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y : V) : ℝ :=
  ‖y - x‖ ^ (2 - (finrank ℝ V : ℝ)) - ‖y‖ ^ (2 - (finrank ℝ V : ℝ))
    - (finrank ℝ V - 2) * (⟪y, x⟫ * ‖y‖ ^ (-(finrank ℝ V : ℝ)))

theorem measurable_kK (x : V) : Measurable (kK x) := by
  unfold kK; fun_prop

/-- Spherical caps have the expected size. -/
theorem cap_measure [Nontrivial V] {x : V} {δ : ℝ} (hδ : 0 < δ) :
    (volume : Measure V).toSphere {u | ‖(u : V) - x‖ < δ}
      ≤ ENNReal.ofReal ((volume (ball (0 : V) 1)).toReal * 2 ^ finrank ℝ V
          * δ ^ (finrank ℝ V - 1)) := by
  set σ := (volume : Measure V).toSphere
  set n := finrank ℝ V with hn
  have hn1 : 1 ≤ n := finrank_pos
  have hS : MeasurableSet {u : sphere (0 : V) 1 | ‖(u : V) - x‖ < δ} :=
    measurableSet_lt (by fun_prop) measurable_const
  have low : σ {u | ‖(u : V) - x‖ < δ} * ENNReal.ofReal δ ≤ volume (ball x (2 * δ)) := by
    rw [← lintegral_indicator_one measurableSet_ball,
      lintegral_polar (measurable_one.indicator measurableSet_ball), mul_comm,
      ← setLIntegral_const, ← lintegral_indicator hS]
    refine lintegral_mono fun u => ?_
    by_cases hu : ‖(u : V) - x‖ < δ
    · rw [indicator_of_mem (by exact hu)]
      calc ENNReal.ofReal δ = ∫⁻ r in Ioo (1 : ℝ) (1 + δ), 1 := by simp
        _ ≤ ∫⁻ r in Ioo (1 : ℝ) (1 + δ), ENNReal.ofReal (r ^ (n - 1))
              * (ball x (2 * δ)).indicator 1 (r • (u : V)) := by
            refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
            have hm : r • (u : V) ∈ ball x (2 * δ) := by
              rw [mem_ball_iff_norm]
              have e : r • (u : V) - x = (r - 1) • (u : V) + ((u : V) - x) := by module
              rw [e]
              refine (norm_add_le _ _).trans_lt ?_
              rw [norm_smul, Real.norm_of_nonneg (by linarith [hr.1])]
              have : ‖(u : V)‖ = 1 := by simp
              rw [this]; linarith [hr.2]
            rw [indicator_of_mem hm, Pi.one_apply, mul_one]
            exact ENNReal.one_le_ofReal.2 (one_le_pow₀ hr.1.le)
        _ ≤ _ := lintegral_mono_set fun r hr => mem_Ioi.2 (zero_lt_one.trans hr.1)
    · rw [indicator_of_notMem (by exact hu)]; exact zero_le
  rw [Measure.addHaar_ball _ _ (by positivity), ← hn] at low
  have hδ' : ENNReal.ofReal δ ≠ 0 := by simpa using hδ
  rw [← ENNReal.le_div_iff_mul_le (Or.inl hδ') (Or.inl ENNReal.ofReal_ne_top)] at low
  refine low.trans (le_of_eq ?_)
  have hv : volume (ball (0 : V) 1) = ENNReal.ofReal (volume (ball (0 : V) 1)).toReal :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  symm
  rw [ENNReal.eq_div_iff hδ' ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hδ.le]
  nth_rewrite 2 [hv]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [hk]; simp only [Nat.add_sub_cancel]; ring

theorem sphere_singleton [Nontrivial V] (hn : 2 ≤ finrank ℝ V) (x : V) :
    ∀ᵐ u : sphere (0 : V) 1 ∂(volume : Measure V).toSphere, (u : V) ≠ x := by
  rw [ae_iff]
  simp only [not_not]
  refine le_antisymm ?_ zero_le
  have t : Tendsto (fun δ : ℝ => ENNReal.ofReal ((volume (ball (0 : V) 1)).toReal * 2 ^ finrank ℝ V
      * δ ^ (finrank ℝ V - 1))) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun δ : ℝ => ENNReal.ofReal ((volume (ball (0 : V) 1)).toReal
      * 2 ^ finrank ℝ V * δ ^ (finrank ℝ V - 1)) := ENNReal.continuous_ofReal.comp (by fun_prop)
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [zero_pow (show finrank ℝ V - 1 ≠ 0 by omega)] using this
  refine ge_of_tendsto t ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  refine (measure_mono fun u hu => ?_).trans (cap_measure (x := x) hδ)
  have : (u : V) = x := hu
  simpa [this] using hδ

/-- Weak tail of `‖u - x‖^(3-n)`. -/
theorem weakTail_dist [Nontrivial V] (hn : 4 ≤ finrank ℝ V) (x : V) (t : ℝ) (ht : 0 < t) :
    (volume : Measure V).toSphere {u | t < ‖(u : V) - x‖ ^ (3 - (finrank ℝ V : ℝ))}
      ≤ ENNReal.ofReal ((volume (ball (0 : V) 1)).toReal * 2 ^ finrank ℝ V
        * t ^ (-(((finrank ℝ V : ℝ) - 1) / ((finrank ℝ V : ℝ) - 1 - 2)))) := by
  have h4 : (4 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hn
  set n : ℝ := (finrank ℝ V : ℝ) with hnn
  have hk : 0 < n - 3 := by linarith
  have hδ : 0 < t ^ (-(1 / (n - 3))) := Real.rpow_pos_of_pos ht _
  refine (measure_mono fun u hu => ?_).trans ((cap_measure (x := x) hδ).trans (le_of_eq ?_))
  · simp only [mem_ofPred_eq] at hu ⊢
    set d := ‖(u : V) - x‖
    rcases (norm_nonneg ((u : V) - x)).eq_or_lt with h0 | h0
    · exact lt_of_eq_of_lt h0.symm hδ
    · have := Real.rpow_lt_rpow_of_neg ht hu (z := -(1 / (n - 3)))
        (by have : 0 < 1 / (n - 3) := by positivity
            linarith)
      rwa [← Real.rpow_mul h0.le, show (3 - n) * -(1 / (n - 3)) = 1 by field_simp; ring,
        Real.rpow_one] at this
  · congr 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1
    have : ((finrank ℝ V - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp [hnn]
    rw [this, show n - 1 - 2 = n - 3 by ring]; ring

/-- **Kernel pairing.** -/
theorem kernel_pairing [Nontrivial V] (hn : 4 ≤ finrank ℝ V) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 + κ ≤ s → s ≤ 2 - κ → ∀ x : V, ‖x‖ = 1 → ∀ g : V → ℝ,
      Measurable g → Homog 0 g →
      ∫⁻ y, ENNReal.ofReal (|kK x y| * (‖y‖ ^ (s - 2) * |g y|))
        ≤ ENNReal.ofReal C * lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
            (fun u => g u) := by
  have h4 : (4 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hn
  set n : ℝ := (finrank ℝ V : ℝ) with hnn
  set σ := (volume : Measure V).toSphere with hσ
  obtain ⟨A, hA, hker⟩ := kernel_scalar (p := (n - 2) / 2) (by linarith)
  set D : ℝ := (volume (ball (0 : V) 1)).toReal * 2 ^ finrank ℝ V with hD
  have hDp : 0 < D := by
    have : 0 < (volume (ball (0 : V) 1)).toReal :=
      ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
    positivity
  set M : ℝ := (σ univ ^ (1 - 2 / (n - 1))).toReal with hM
  have hMt : σ univ ^ (1 - 2 / (n - 1)) = ENNReal.ofReal M := by
    refine (ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _))).symm
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  set P : ℝ := (n - 1) / 2 * D ^ (1 - 2 / (n - 1)) with hP
  have hPp : 0 < P := by
    have : 0 < n - 1 := by linarith
    positivity
  set Q : ℝ := Real.pi * 2 ^ (n - 3) with hQ
  have hQp : 0 < Q := by have := Real.pi_pos; positivity
  have hMn : 0 ≤ M := ENNReal.toReal_nonneg
  refine ⟨A * (2 / κ * M + Q * P), by positivity, ?_⟩
  intro s hs1 hs2 x hx g hg hgh
  have hgu : ∀ r : ℝ, 0 < r → ∀ u : V, g (r • u) = g u := fun r hr u => by
    rw [hgh r hr u, Real.rpow_zero, one_mul]
  have hgs : Measurable fun u : sphere (0 : V) 1 => g u := hg.comp measurable_subtypeVal
  have hmeas : Measurable fun y : V => ENNReal.ofReal (|kK x y| * (‖y‖ ^ (s - 2) * |g y|)) :=
    ((measurable_kK x).abs.mul ((measurable_norm.pow_const _).mul hg.abs)).ennreal_ofReal
  rw [lintegral_polar hmeas]
  -- radial estimate
  have rad : ∀ u : sphere (0 : V) 1, (u : V) ≠ x →
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ V - 1))
        * ENNReal.ofReal (|kK x (r • (u : V))| * (‖r • (u : V)‖ ^ (s - 2) * |g (r • (u : V))|))
      ≤ ENNReal.ofReal A * (ENNReal.ofReal (2 / κ) * ENNReal.ofReal |g u|
          + ENNReal.ofReal Q * ENNReal.ofReal (|g u| * ‖(u : V) - x‖ ^ (3 - n))) := by
    intro u hu
    have hu1 : ‖(u : V)‖ = 1 := by simp
    have hd : 0 < ‖(u : V) - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hu)
    set a := ‖(u : V) - x‖ / 2 with ha
    have hap : 0 < a := by positivity
    set c := ⟪(u : V), x⟫ with hc
    have hc1 : |c| ≤ 1 := by simpa [hu1, hx] using abs_real_inner_le_norm (u : V) x
    have had : 4 * a ^ 2 = 2 - 2 * c := by
      have := norm_sub_sq_real (u : V) x
      rw [hu1, hx] at this
      rw [ha]; linarith
    have pt : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ V - 1))
        * ENNReal.ofReal (|kK x (r • (u : V))| * (‖r • (u : V)‖ ^ (s - 2) * |g (r • (u : V))|))
        ≤ ENNReal.ofReal (A * |g u|) * (ENNReal.ofReal (radW s r)
            + ENNReal.ofReal (((1 - r) ^ 2 + a ^ 2) ^ (-((n - 2) / 2)))) := by
      intro r hr
      have hr0 : (0 : ℝ) < r := hr
      have hnr : ‖r • (u : V)‖ = r := by rw [norm_smul, hu1, Real.norm_of_nonneg hr0.le, mul_one]
      rw [hgu r hr0, hnr, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (radW_nonneg hr0) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have key := hker s r c a (by linarith) (by linarith) hr0 hc1 had.le (by positivity)
      have e0 : ‖r • (u : V) - x‖ ^ 2 = 1 - 2 * r * c + r ^ 2 := by
        rw [norm_sub_sq_real, hnr, hx, real_inner_smul_left]; ring
      have e1 : ‖r • (u : V) - x‖ ^ (2 - n) = (1 - 2 * r * c + r ^ 2) ^ (-((n - 2) / 2)) := by
        rw [← e0, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; push_cast; ring
      have e2 : r * r ^ (-n) = r ^ (-(2 * ((n - 2) / 2) + 1)) := by
        rw [mul_comm, ← Real.rpow_add_one hr0.ne']; congr 1; ring
      have e3 : r ^ (finrank ℝ V - 1) = r ^ (2 * ((n - 2) / 2) + 1) := by
        rw [← Real.rpow_natCast]; congr 1
        rw [Nat.cast_sub (by omega)]; simp [← hnn]; ring
      have e4 : kK x (r • (u : V)) = (1 - 2 * r * c + r ^ 2) ^ (-((n - 2) / 2))
          - r ^ (-(2 * ((n - 2) / 2)))
          - 2 * ((n - 2) / 2) * c * r ^ (-(2 * ((n - 2) / 2) + 1)) := by
        unfold kK
        rw [← hnn, e1, hnr, real_inner_smul_left, ← hc, ← e2]
        rw [show -(2 * ((n - 2) / 2)) = 2 - n by ring]; ring
      rw [e4, e3]
      have := mul_le_mul_of_nonneg_right key (abs_nonneg (g u))
      linarith
    refine (setLIntegral_mono' measurableSet_Ioi pt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ (by fun_prop),
      ENNReal.ofReal_mul hA.le, mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [mul_add]
    refine add_le_add ?_ ?_
    · rw [mul_comm]
      refine mul_le_mul_left ((lintegral_radW (by linarith) (by linarith)).trans
        (ENNReal.ofReal_le_ofReal ?_)) _
      have i1 : 1 / (s - 1) ≤ 1 / κ := one_div_le_one_div_of_le hκ (by linarith)
      have i2 : 1 / (2 - s) ≤ 1 / κ := one_div_le_one_div_of_le hκ (by linarith)
      calc _ ≤ 1 / κ + 1 / κ := add_le_add i1 i2
        _ = _ := by ring
    · refine (mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans
        (lintegral_cauchy (p := (n - 2) / 2) (by linarith) hap)) _).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul hQp.le]
      congr 1
      have : a ^ (1 - 2 * ((n - 2) / 2)) = 2 ^ (n - 3) * ‖(u : V) - x‖ ^ (3 - n) := by
        rw [ha, Real.div_rpow hd.le (by norm_num), show 1 - 2 * ((n - 2) / 2) = 3 - n by ring,
          div_eq_mul_inv, ← Real.rpow_neg (by norm_num), show -(3 - n) = n - 3 by ring, mul_comm]
      rw [this, hQ]; ring
  have i1 := lintegral_abs_le_lorentzN σ (m := n - 1) (by linarith) hgs
  have i2 := pairing_of_weakTail σ (m := n - 1) (by linarith) hDp
    (W := fun u : sphere (0 : V) 1 => ‖(u : V) - x‖ ^ (3 - n)) (by fun_prop)
    (fun u => by positivity) (weakTail_dist hn x) hgs
  calc _ ≤ ∫⁻ u, ENNReal.ofReal A * (ENNReal.ofReal (2 / κ) * ENNReal.ofReal |g u|
          + ENNReal.ofReal Q * ENNReal.ofReal (|g u| * ‖(u : V) - x‖ ^ (3 - n))) ∂σ := by
        refine lintegral_mono_ae ?_
        filter_upwards [sphere_singleton (by omega) x] with u hu using rad u hu
    _ = ENNReal.ofReal A * (ENNReal.ofReal (2 / κ) * ∫⁻ u, ENNReal.ofReal |g u| ∂σ
          + ENNReal.ofReal Q * ∫⁻ u, ENNReal.ofReal (|g u| * ‖(u : V) - x‖ ^ (3 - n)) ∂σ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (by fun_prop),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal (2 / κ) * (ENNReal.ofReal M * lorentzN σ (n - 1) fun u => g u)
          + ENNReal.ofReal Q * (ENNReal.ofReal P * lorentzN σ (n - 1) fun u => g u)) := by
        rw [hMt] at i1
        gcongr
    _ = _ := by
        rw [ENNReal.ofReal_mul hA.le, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (p := 2 / κ) (by positivity), ENNReal.ofReal_mul hQp.le]
        clear_value Q P M
        generalize ENNReal.ofReal (2 / κ) = z
        ring

end geom

end CriticalCurvature
end
