module

public import CriticalCurvature.KernelGeom
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The linear estimate

For a `C²`, `1`-homogeneous `D`, the sup norm of `D` on the sphere is bounded by the critical
Lorentz functional of `ΔD + (n-1) β D`, uniformly for `β₀ ≤ β ≤ 1`.
-/

@[expose] public section

open MeasureTheory Set Metric Module Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal ContDiff Laplacian

namespace CriticalCurvature

theorem lorentzN_const_ne_top {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {m : ℝ} (hm : 0 < m) (c : ℝ) : lorentzN μ m (fun _ => c) ≠ ⊤ := by
  have h2 : 0 < 2 / m := by positivity
  have hle : lorentzN μ m (fun _ => c) ≤ ∫⁻ t in Ioo (0 : ℝ) |c|, (μ univ) ^ (2 / m) := by
    unfold lorentzN
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun t => ?_
    by_cases ht : 0 < t
    · rw [indicator_of_mem (mem_Ioi.2 ht)]
      by_cases h : t < |c|
      · rw [indicator_of_mem (mem_Ioo.2 ⟨ht, h⟩)]
        exact ENNReal.rpow_le_rpow (measure_mono (subset_univ _)) h2.le
      · have : {x : α | t < |c|} = ∅ := by ext; simp [h]
        rw [this, measure_empty, ENNReal.zero_rpow_of_pos h2]; exact zero_le
    · rw [indicator_of_notMem (by simpa using ht)]; exact zero_le
  refine ne_top_of_le_ne_top ?_ hle
  rw [setLIntegral_const]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg h2.le (measure_ne_top _ _)) (by simp)

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem HasDD.logNorm {y : V} (hy : y ≠ 0) (e : V) :
    HasDD (fun y : V => Real.log ‖y‖) e y (⟪y, e⟫ * (‖y‖ ^ 2)⁻¹) := by
  have hp : 0 < ‖y‖ := norm_pos_iff.2 hy
  have h2 : HasDerivAt (fun t : ℝ => 1 / 2 * Real.log t) (1 / 2 * (‖y‖ ^ 2)⁻¹) (‖y‖ ^ 2) :=
    (Real.hasDerivAt_log (by positivity)).const_mul _
  refine ((HasDD.comp (f := fun y : V => ‖y‖ ^ 2) h2 (HasDD.normsq e y)).congr_fun ?_).congr (by ring)
  refine Eventually.of_forall fun z => ?_
  simp only [Real.log_pow]; push_cast; ring

theorem HasDD.invsq {y : V} (hy : y ≠ 0) (e : V) :
    HasDD (fun y : V => (‖y‖ ^ 2)⁻¹) e y (-(2 * ⟪y, e⟫) * (‖y‖ ^ 2)⁻¹ ^ 2) := by
  have hp : 0 < ‖y‖ := norm_pos_iff.2 hy
  refine (HasDD.comp (f := fun y : V => ‖y‖ ^ 2) (hasDerivAt_inv (by positivity))
    (HasDD.normsq e y)).congr ?_
  field_simp

/-- Laplacian of `φ(t log ‖y‖) E(y)` for an `s`-homogeneous `E`. -/
theorem lap_cutoff {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {s t : ℝ} {E : V → ℝ} (hE : Homog s E)
    (cE : ContDiffOn ℝ 2 E {0}ᶜ) {y : V} (hy : y ≠ 0) :
    Δ (fun y => φ (t * Real.log ‖y‖) * E y) y = φ (t * Real.log ‖y‖) * Δ E y
      + (t * deriv φ (t * Real.log ‖y‖) * (2 * s + finrank ℝ V - 2)
          + t ^ 2 * deriv (deriv φ) (t * Real.log ‖y‖)) * (‖y‖ ^ 2)⁻¹ * E y := by
  let b := stdOrthonormalBasis ℝ V
  have d1 : ∀ r, HasDerivAt φ (deriv φ r) r := fun r =>
    (hφ.differentiable (by simp) r).hasDerivAt
  have d2 : ∀ r, HasDerivAt (deriv φ) (deriv (deriv φ) r) r := fun r =>
    ((hφ.iterate_deriv 1).differentiable (by simp) r).hasDerivAt
  have hp : 0 < ‖y‖ := norm_pos_iff.2 hy
  have cL : ContDiffAt ℝ 2 (fun y : V => φ (t * Real.log ‖y‖)) y :=
    (show ContDiff ℝ 2 φ by exact_mod_cast contDiff_infty.1 hφ 2).contDiffAt.comp y
      (contDiffAt_const.mul ((contDiffAt_norm ℝ hy).log hp.ne'))
  have cE' := cdOn_at cE hy
  rw [lap_eq b (cL.mul cE'), lap_eq b cE']
  have h1 : ∀ (ψ ψ' : ℝ → ℝ), (∀ r, HasDerivAt ψ (ψ' r) r) → ∀ z : V, z ≠ 0 → ∀ e : V,
      HasDD (fun y : V => ψ (t * Real.log ‖y‖)) e z
        (ψ' (t * Real.log ‖z‖) * (t * (⟪z, e⟫ * (‖z‖ ^ 2)⁻¹))) := fun ψ ψ' h z hz e =>
    HasDD.comp (f := fun y : V => t * Real.log ‖y‖) (h _) ((HasDD.logNorm hz e).cmul t)
  have key : ∀ i, dd (dd (fun y => φ (t * Real.log ‖y‖) * E y) (b i)) (b i) y
      = φ (t * Real.log ‖y‖) * dd (dd E (b i)) (b i) y
        + 2 * t * deriv φ (t * Real.log ‖y‖) * (‖y‖ ^ 2)⁻¹ * (⟪y, b i⟫ * dd E (b i) y)
        + (t ^ 2 * deriv (deriv φ) (t * Real.log ‖y‖) * (‖y‖ ^ 2)⁻¹ ^ 2
          - 2 * t * deriv φ (t * Real.log ‖y‖) * (‖y‖ ^ 2)⁻¹ ^ 2) * E y * (⟪y, b i⟫ * ⟪y, b i⟫)
        + t * deriv φ (t * Real.log ‖y‖) * (‖y‖ ^ 2)⁻¹ * E y := by
    intro i
    have dE : ∀ z : V, z ≠ 0 → HasDD E (b i) z (dd E (b i) z) := fun z hz =>
      HasDD.of (cdOn_diff cE (by norm_num) hz) _
    have ev : dd (fun y => φ (t * Real.log ‖y‖) * E y) (b i) =ᶠ[𝓝 y] fun z =>
        (deriv φ (t * Real.log ‖z‖) * (t * (⟪z, b i⟫ * (‖z‖ ^ 2)⁻¹))) * E z
          + φ (t * Real.log ‖z‖) * dd E (b i) z := by
      filter_upwards [punct_open.mem_nhds hy] with z hz
      exact ((h1 φ _ d1 z hz (b i)).mul (dE z hz)).eq
    have ddE : HasDD (dd E (b i)) (b i) y (dd (dd E (b i)) (b i) y) :=
      HasDD.of (cdOn_diff (cdOn_dd (k := 1) cE (by norm_num) _) (by norm_num) hy) _
    refine ((((h1 _ _ d2 y hy (b i)).mul (((HasDD.inner (b i) (b i) y).mul
      (HasDD.invsq hy (b i))).cmul t)).mul (dE y hy)).add
        ((h1 φ _ d1 y hy (b i)).mul ddE) |>.congr_fun ev).eq.trans ?_
    rw [b.inner_eq_one i]; ring
  rw [Finset.sum_congr rfl fun i _ => key i]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_inner_dd' b, sum_inner_sq b, hE.euler (cdOn_diff cE (by norm_num) hy)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- Laplacian of `‖y‖^(s-1) D(y)` for `1`-homogeneous `D`. -/
theorem lap_twist {s : ℝ} {D : V → ℝ} (hD : Homog 1 D) (cD : ContDiffOn ℝ 2 D {0}ᶜ) {y : V}
    (hy : y ≠ 0) :
    Δ (fun y => ‖y‖ ^ (s - 1) * D y) y
      = ‖y‖ ^ (s - 2) * (‖y‖ * Δ D y + (s - 1) * (s + finrank ℝ V - 1) * (‖y‖⁻¹ * D y)) := by
  have hφ : ContDiff ℝ ∞ fun r : ℝ => Real.exp r := Real.contDiff_exp
  have hp : 0 < ‖y‖ := norm_pos_iff.2 hy
  have ev : (fun y : V => ‖y‖ ^ (s - 1) * D y) =ᶠ[𝓝 y]
      fun y => Real.exp ((s - 1) * Real.log ‖y‖) * D y := by
    filter_upwards [punct_open.mem_nhds hy] with z hz
    rw [Real.rpow_def_of_pos (norm_pos_iff.2 hz), mul_comm (Real.log _)]
  rw [(laplacian_congr_nhds ev).self_of_nhds, lap_cutoff hφ hD cD hy]
  simp only [Real.deriv_exp]
  rw [mul_comm (s - 1) (Real.log _), ← Real.rpow_def_of_pos hp]
  have e1 : ‖y‖ ^ (s - 1) = ‖y‖ ^ (s - 2) * ‖y‖ := by
    rw [← Real.rpow_add_one hp.ne']; congr 1; ring
  rw [e1]; field_simp; ring

variable [MeasurableSpace V] [BorelSpace V]

/-- Pointwise bound for an `s`-homogeneous function in terms of its Laplacian. -/
theorem homog_bound (hn : 4 ≤ finrank ℝ V) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 + κ ≤ s → s ≤ 2 - κ → ∀ E g : V → ℝ, Homog s E →
      ContDiffOn ℝ 2 E {0}ᶜ → Homog 0 g → Measurable g →
      (∀ y, y ≠ 0 → Δ E y = ‖y‖ ^ (s - 2) * g y) → ∀ x : V, ‖x‖ = 1 →
      ENNReal.ofReal |E x| ≤ ENNReal.ofReal C
        * lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1) (fun u => g u) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h4 : (4 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hn
  obtain ⟨C, hC, hker⟩ := kernel_pairing (V := V) hn hκ
  have hk := kap_pos (V := V) (by omega)
  refine ⟨C / kap V, by positivity, ?_⟩
  intro s hs1 hs2 E g hE cE hg mg hL x hx
  set σ := (volume : Measure V).toSphere
  let η : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : ℝ → ℝ := η
  have hφ : ContDiff ℝ ∞ φ := η.contDiff
  have φ1 : ∀ r, |r| ≤ 1 → φ r = 1 := fun r hr => η.one_of_mem_closedBall (by simpa using hr)
  have φ0 : ∀ r, 2 ≤ |r| → φ r = 0 := fun r hr => η.zero_of_le_dist (by simpa using hr)
  have φb : ∀ r, |φ r| ≤ 1 := fun r => by
    rw [abs_of_nonneg η.nonneg]; exact η.le_one
  have hcφ : HasCompactSupport φ := η.hasCompactSupport
  obtain ⟨B1, hB1⟩ := hcφ.deriv.exists_bound_of_continuous (hφ.continuous_deriv (by simp))
  obtain ⟨B2, hB2⟩ := hcφ.deriv.deriv.exists_bound_of_continuous
    ((hφ.iterate_deriv 1).continuous_deriv (by simp))
  have E0 : E 0 = 0 := by
    have h := hE 2 (by norm_num) 0
    rw [smul_zero] at h
    have : (1 : ℝ) < 2 ^ s := Real.one_lt_rpow (by norm_num) (by linarith)
    have : ((2 : ℝ) ^ s - 1) * E 0 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  obtain ⟨B3, hB3⟩ : ∃ B, ∀ y : V, ‖y‖ = 1 → |E y| ≤ B := by
    have hs : IsCompact (sphere (0 : V) 1) := isCompact_sphere _ _
    obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn (f := E)
      (cE.continuousOn.mono fun y hy h => by simp [mem_singleton_iff.1 h] at hy)
    exact ⟨B, fun y hy => hB y (by simpa using hy)⟩
  have Ebd : ∀ y : V, y ≠ 0 → |E y| ≤ B3 * ‖y‖ ^ s := by
    intro y hy
    have hp : 0 < ‖y‖ := norm_pos_iff.2 hy
    have h := hE ‖y‖ hp (‖y‖⁻¹ • y)
    rw [smul_inv_smul₀ hp.ne'] at h
    rw [h, abs_mul, abs_of_nonneg (by positivity), mul_comm]
    gcongr
    exact hB3 _ (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne'])
  have B3n : 0 ≤ B3 := (abs_nonneg _).trans (hB3 x hx)
  have B1n : 0 ≤ B1 := (norm_nonneg _).trans (hB1 0)
  have B2n : 0 ≤ B2 := (norm_nonneg _).trans (hB2 0)
  set M : ℝ := (B1 * (2 * s + finrank ℝ V) + B2) * B3 with hM
  have hs0 : 0 < s := by linarith
  have hMn : 0 ≤ M := by positivity
  -- the estimate for each cutoff scale
  have step : ∀ t : ℝ, 0 < t → t ≤ 1 → ENNReal.ofReal (kap V * |E x|)
      ≤ ENNReal.ofReal C * lorentzN σ ((finrank ℝ V : ℝ) - 1) (fun u => g u)
        + ENNReal.ofReal t * (ENNReal.ofReal C
          * lorentzN σ ((finrank ℝ V : ℝ) - 1) (fun _ => M)) := by
    intro t ht ht1
    let W : V → ℝ := fun y => φ (t * Real.log ‖y‖) * E y
    have near : ∀ y : V, ‖y‖ < Real.exp (-(2 / t)) → W y = 0 := by
      intro y hy
      rcases eq_or_ne y 0 with rfl | h0
      · simp [W, E0]
      · have hp : 0 < ‖y‖ := norm_pos_iff.2 h0
        have : Real.log ‖y‖ < -(2 / t) := (Real.log_lt_iff_lt_exp hp).2 hy
        have h3 : t * Real.log ‖y‖ < t * (-(2 / t)) := mul_lt_mul_of_pos_left this ht
        rw [show t * (-(2 / t)) = -2 by field_simp] at h3
        simp only [W]
        rw [φ0 _ (by rw [abs_of_neg (by linarith)]; linarith), zero_mul]
    have far : ∀ y : V, Real.exp (2 / t) < ‖y‖ → W y = 0 := by
      intro y hy
      have hp : 0 < ‖y‖ := (Real.exp_pos _).trans hy
      have : 2 / t < Real.log ‖y‖ := (Real.lt_log_iff_exp_lt hp).2 hy
      have h3 : t * (2 / t) < t * Real.log ‖y‖ := mul_lt_mul_of_pos_left this ht
      rw [show t * (2 / t) = 2 by field_simp] at h3
      simp only [W]
      rw [φ0 _ (by rw [abs_of_pos (by linarith)]; linarith), zero_mul]
    have nearN : ∀ y : V, ‖y‖ < Real.exp (-(2 / t)) → W =ᶠ[𝓝 y] fun _ => 0 := by
      intro y hy
      have : ∀ᶠ z : V in 𝓝 y, ‖z‖ < Real.exp (-(2 / t)) :=
        continuous_norm.continuousAt.eventually_lt continuousAt_const hy
      filter_upwards [this] with z hz using near z hz
    have cW : ContDiff ℝ 2 W := by
      rw [contDiff_iff_contDiffAt]
      intro y
      rcases eq_or_ne y 0 with rfl | hy
      · exact contDiffAt_const.congr_of_eventuallyEq (nearN 0 (by simp; positivity))
      · exact ((show ContDiff ℝ 2 φ by exact_mod_cast contDiff_infty.1 hφ 2).contDiffAt.comp y
          (contDiffAt_const.mul ((contDiffAt_norm ℝ hy).log (norm_ne_zero_iff.2 hy)))).mul
            (cdOn_at cE hy)
    have hcW : HasCompactSupport W := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : V) (Real.exp (2 / t))) fun y hy => ?_
      exact far y (by simpa using hy)
    have lapb : ∀ y : V, y ≠ 0 → |Δ W y| ≤ ‖y‖ ^ (s - 2) * (|g y| + t * M) := by
      intro y hy
      have hp : 0 < ‖y‖ := norm_pos_iff.2 hy
      rw [lap_cutoff hφ hE cE hy, hL y hy]
      set r := t * Real.log ‖y‖
      have hp2 : 0 < ‖y‖ ^ (s - 2) := Real.rpow_pos_of_pos hp _
      have e1 : (‖y‖ ^ 2)⁻¹ * ‖y‖ ^ s = ‖y‖ ^ (s - 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_neg hp.le, ← Real.rpow_add hp]; congr 1; push_cast; ring
      have a1 : |φ r * (‖y‖ ^ (s - 2) * g y)| ≤ ‖y‖ ^ (s - 2) * |g y| := by
        rw [abs_mul, abs_mul, abs_of_pos hp2]
        calc _ ≤ 1 * (‖y‖ ^ (s - 2) * |g y|) := by gcongr; exact φb r
          _ = _ := one_mul _
      have a2 : |t * deriv φ r * (2 * s + finrank ℝ V - 2) + t ^ 2 * deriv (deriv φ) r|
          ≤ t * (B1 * (2 * s + finrank ℝ V) + B2) := by
        refine (abs_add_le _ _).trans ?_
        have b1 : |deriv φ r| ≤ B1 := hB1 r
        have b2 : |deriv (deriv φ) r| ≤ B2 := hB2 r
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos ht, abs_of_pos (by linarith : 0 < 2 * s + (finrank ℝ V : ℝ) - 2),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2)]
        have c1 : t * |deriv φ r| * (2 * s + finrank ℝ V - 2) ≤ t * B1 * (2 * s + finrank ℝ V) := by
          gcongr <;> linarith
        have c2 : t ^ 2 * |deriv (deriv φ) r| ≤ t * B2 := by
          have : t ^ 2 ≤ t := by nlinarith
          gcongr
        linarith
      calc _ ≤ ‖y‖ ^ (s - 2) * |g y|
            + t * (B1 * (2 * s + finrank ℝ V) + B2) * (‖y‖ ^ 2)⁻¹ * (B3 * ‖y‖ ^ s) := by
            refine (abs_add_le _ _).trans (add_le_add a1 ?_)
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (‖y‖ ^ 2)⁻¹)]
            exact mul_le_mul (by gcongr) (Ebd y hy) (abs_nonneg _) (by positivity)
        _ = _ := by rw [hM, ← e1]; ring
    -- representation
    have ae0 := ae_ne_pt (V := V) (by omega) 0
    have aex := ae_ne_pt (V := V) (by omega) x
    let b := stdOrthonormalBasis ℝ V
    have h1 : ∀ e, ContDiff ℝ 1 (dd W e) := fun e =>
      (cW.fderiv_right (by norm_num)).clm_apply contDiff_const
    have eL : Δ W = fun y => ∑ i, dd (dd W (b i)) (b i) y := funext fun y => lap_eq b cW.contDiffAt
    have cL : Continuous (Δ W) := by
      rw [eL]; exact continuous_finsetSum _ fun i _ => continuous_dd (h1 _) _
    have sL : ∀ y, W =ᶠ[𝓝 y] (fun _ => 0) → Δ W y = 0 := fun y h => by
      rw [(laplacian_congr_nhds h).self_of_nhds]; simp
    have hcL : HasCompactSupport (Δ W) := HasCompactSupport.intro hcW fun y hy =>
      sL y (notMem_tsupport_iff_eventuallyEq.1 hy)
    have loc := locInt_norm_rpow (V := V) (s := 2 - (finrank ℝ V : ℝ)) (by omega) (by linarith)
    have r1 := newton_rep_C2 (by omega) cW hcW x
    have r2 := newton_rep_C2 (by omega) cW hcW 0
    have j1 := integrable_shift_mul loc cL hcL x
    have j2 := integrable_shift_mul loc cL hcL 0
    have W0 : W 0 = 0 := near 0 (by simp; positivity)
    have Wx : W x = E x := by
      simp only [W]; rw [hx, Real.log_one, mul_zero, φ1 0 (by simp), one_mul]
    let dip : V → ℝ := fun y => ⟪y, x⟫ * qk (-(finrank ℝ V : ℝ) / 2) 0 0 y
    have hqp : ∀ y : V, y ≠ 0 → 0 < ‖y - 0‖ ^ 2 + 0 := fun y hy => by
      have := norm_pos_iff.2 hy
      simp; positivity
    have cdip : ContDiffOn ℝ 2 dip {0}ᶜ := fun y hy =>
      ((contDiff_id.inner ℝ contDiff_const).contDiffAt.mul
        (contDiffAt_qk (hqp y hy))).contDiffWithinAt
    have r3 := integral_harmonic cdip (fun y hy => lap_dipole hy) cW hcW
      (Real.exp_pos (-(2 / t))) near
    have edip : ∀ y : V, y ≠ 0 → dip y = ⟪y, x⟫ * ‖y‖ ^ (-(finrank ℝ V : ℝ)) := by
      intro y hy
      simp only [dip, qk, sub_zero, add_zero]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
    have j3 : Integrable fun y => dip y * Δ W y := by
      have c : Continuous fun y => dip y * Δ W y := by
        rw [continuous_iff_continuousAt]
        intro y
        rcases eq_or_ne y 0 with rfl | hy
        · have : (fun y => dip y * Δ W y) =ᶠ[𝓝 0] fun _ => 0 := by
            have : ∀ᶠ z : V in 𝓝 0, ‖z‖ < Real.exp (-(2 / t)) :=
              continuous_norm.continuousAt.eventually_lt continuousAt_const (by simp; positivity)
            filter_upwards [this] with z hz
            rw [sL z (nearN z hz), mul_zero]
          exact continuousAt_const.congr this.symm
        · exact (cdip.continuousOn.continuousAt (punct_open.mem_nhds hy)).mul cL.continuousAt
      exact c.integrable_of_hasCompactSupport hcL.mul_left
    have rep : kap V * E x = -∫ y, kK x y * Δ W y := by
      have e : ∫ y, kK x y * Δ W y = (∫ y, Δ W y * ‖y - x‖ ^ (2 - (finrank ℝ V : ℝ)))
          - (∫ y, Δ W y * ‖y - 0‖ ^ (2 - (finrank ℝ V : ℝ)))
          - (finrank ℝ V - 2) * ∫ y, dip y * Δ W y := by
        have j12 : Integrable fun y => Δ W y * ‖y - x‖ ^ (2 - (finrank ℝ V : ℝ))
            - Δ W y * ‖y - 0‖ ^ (2 - (finrank ℝ V : ℝ)) := j1.sub j2
        rw [← integral_const_mul, ← integral_sub j1 j2, ← integral_sub j12 (j3.const_mul _)]
        refine integral_congr_ae ?_
        filter_upwards [ae0] with y hy
        simp only [kK, sub_zero, edip y hy]; ring
      rw [W0, mul_zero] at r2
      rw [e, r3, ← Wx, r1]
      linarith
    have mW : Measurable fun y => kK x y * Δ W y := (measurable_kK x).mul cL.measurable
    calc ENNReal.ofReal (kap V * |E x|) = ENNReal.ofReal ‖∫ y, kK x y * Δ W y‖ := by
          congr 1
          rw [show kap V * |E x| = |kap V * E x| by rw [abs_mul, abs_of_pos hk], rep, abs_neg]; rfl
      _ ≤ ∫⁻ y, ENNReal.ofReal ‖kK x y * Δ W y‖ := by
          have := eNorm_integral_le_lintegral_eNorm (μ := (volume : Measure V)) (fun y => kK x y * Δ W y)
          simpa only [ofReal_norm] using this
      _ ≤ ∫⁻ y, (ENNReal.ofReal (|kK x y| * (‖y‖ ^ (s - 2) * |g y|))
            + ENNReal.ofReal t * ENNReal.ofReal (|kK x y| * (‖y‖ ^ (s - 2) * |M|))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae0] with y hy
          rw [← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hMn]
          calc _ ≤ |kK x y| * (‖y‖ ^ (s - 2) * (|g y| + t * M)) := by gcongr; exact lapb y hy
            _ = _ := by ring
      _ = (∫⁻ y, ENNReal.ofReal (|kK x y| * (‖y‖ ^ (s - 2) * |g y|)))
            + ENNReal.ofReal t * ∫⁻ y, ENNReal.ofReal (|kK x y| * (‖y‖ ^ (s - 2) * |M|)) := by
          rw [lintegral_add_left, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact ((measurable_kK x).abs.mul ((measurable_norm.pow_const _).mul mg.abs)).ennreal_ofReal
      _ ≤ _ := by
          gcongr
          · exact hker s hs1 hs2 x hx g mg hg
          · exact hker s hs1 hs2 x hx (fun _ => M) measurable_const (fun r hr y => by simp)
  have lim : Tendsto (fun t : ℝ => ENNReal.ofReal C * lorentzN σ ((finrank ℝ V : ℝ) - 1) (fun u => g u)
        + ENNReal.ofReal t * (ENNReal.ofReal C
          * lorentzN σ ((finrank ℝ V : ℝ) - 1) (fun _ => M))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal C * lorentzN σ ((finrank ℝ V : ℝ) - 1) (fun u => g u) + 0)) := by
    refine Tendsto.add tendsto_const_nhds ?_
    have h1 : Tendsto (fun t : ℝ => ENNReal.ofReal t) (𝓝[>] 0) (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    have h2 := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal C
      * lorentzN σ ((finrank ℝ V : ℝ) - 1) (fun _ => M)) h1 (Or.inr (ENNReal.mul_ne_top
        ENNReal.ofReal_ne_top (lorentzN_const_ne_top σ (by linarith) M)))
    simpa using h2
  rw [add_zero] at lim
  have fin := ge_of_tendsto lim (by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht using step t ht.1 ht.2)
  rw [ENNReal.ofReal_mul hk.le] at fin
  have hk' : ENNReal.ofReal (kap V) ≠ 0 := by simpa using hk
  rw [ENNReal.ofReal_div_of_pos hk, ENNReal.div_eq_inv_mul, mul_assoc,
    ← ENNReal.mul_le_iff_le_inv hk' ENNReal.ofReal_ne_top]
  exact fin

/-- **Linear estimate.** -/
theorem linear_estimate (hn : 4 ≤ finrank ℝ V) {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, β₀ ≤ β → β ≤ 1 → ∀ D : V → ℝ, Homog 1 D →
      ContDiffOn ℝ 2 D {0}ᶜ → ∀ x : V, ‖x‖ = 1 →
      ENNReal.ofReal |D x| ≤ ENNReal.ofReal C
        * lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
            (fun u => Δ D u + ((finrank ℝ V : ℝ) - 1) * β * D u) := by
  have h4 : (4 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hn
  set n : ℝ := (finrank ℝ V : ℝ) with hnn
  set κ : ℝ := min (1 / 2) (min ((n - 1) * β₀ / (n + 1)) (2 / (n + 2))) with hκ
  have k1 : κ ≤ 1 / 2 := min_le_left _ _
  have k2 : κ * (n + 1) ≤ (n - 1) * β₀ := by
    rw [← le_div_iff₀ (by linarith)]; exact (min_le_right _ _).trans (min_le_left _ _)
  have k3 : κ * (n + 2) ≤ 2 := by
    rw [← le_div_iff₀ (by linarith)]; exact (min_le_right _ _).trans (min_le_right _ _)
  have k0 : 0 < κ := by
    have : 0 < n - 1 := by linarith
    have : 0 < n + 1 := by linarith
    have : 0 < n + 2 := by linarith
    refine lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  obtain ⟨C, hC, H⟩ := homog_bound (V := V) hn k0
  refine ⟨C, hC, fun β h1 h2 D hD cD x hx => ?_⟩
  obtain ⟨s, hs, hsr⟩ : ∃ s ∈ Icc (1 + κ) (2 - κ), (s - 1) * (s + n - 1) = (n - 1) * β := by
    have c : ContinuousOn (fun s : ℝ => (s - 1) * (s + n - 1)) (Icc (1 + κ) (2 - κ)) := by fun_prop
    have := intermediate_value_Icc (by linarith : 1 + κ ≤ 2 - κ) c
    refine this ⟨?_, ?_⟩
    · have : (n - 1) * β₀ ≤ (n - 1) * β := mul_le_mul_of_nonneg_left h1 (by linarith)
      nlinarith
    · have : (n - 1) * β ≤ (n - 1) * 1 := mul_le_mul_of_nonneg_left h2 (by linarith)
      nlinarith
  have hs1 : 1 < s := by linarith [hs.1]
  let g : V → ℝ := fun y => ‖y‖ * Δ D y + (s - 1) * (s + finrank ℝ V - 1) * (‖y‖⁻¹ * D y)
  have hLh : ∀ r : ℝ, 0 < r → ∀ y : V, y ≠ 0 → Δ D (r • y) = r ^ (-1 : ℝ) * Δ D y :=
    fun r hr y hy => by
      have := hD.lap cD hr hy
      rwa [show (1 : ℝ) - 1 - 1 = -1 by norm_num] at this
  have hg : Homog 0 g := by
    intro r hr y
    rcases eq_or_ne y 0 with rfl | hy
    · simp [g]
    simp only [g, hLh r hr y hy, hD r hr y, norm_smul, Real.norm_of_nonneg hr.le, Real.rpow_zero,
      Real.rpow_one, Real.rpow_neg_one]
    field_simp
  have mg : Measurable g := by
    exact (measurable_norm.mul (measurable_of_continuousOn_compl_singleton 0 (cont_lap cD))).add
      ((measurable_norm.inv.mul
        (measurable_of_continuousOn_compl_singleton 0 cD.continuousOn)).const_mul _)
  have hEh : Homog s fun y : V => ‖y‖ ^ (s - 1) * D y := by
    intro r hr y
    simp only [hD r hr y, norm_smul, Real.norm_of_nonneg hr.le, Real.rpow_one]
    rw [Real.mul_rpow hr.le (norm_nonneg _)]
    have : r ^ s = r ^ (s - 1) * r := by rw [← Real.rpow_add_one hr.ne']; congr 1; ring
    rw [this]; ring
  have cE : ContDiffOn ℝ 2 (fun y : V => ‖y‖ ^ (s - 1) * D y) {0}ᶜ := fun y hy =>
    (((contDiffAt_norm ℝ hy).rpow_const_of_ne (norm_ne_zero_iff.2 hy)).mul
      (cdOn_at cD hy)).contDiffWithinAt
  have := H s hs.1 hs.2 _ g hEh cE hg mg (fun y hy => lap_twist hD cD hy) x hx
  simp only [hx, Real.one_rpow, one_mul] at this
  refine this.trans (le_of_eq ?_)
  congr 2
  funext u
  have hu : ‖(u : V)‖ = 1 := by simp
  simp only [g, hu, ← hnn, hsr]; ring

end

end CriticalCurvature
end
