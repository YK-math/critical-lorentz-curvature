module

public import CriticalCurvature.Kernel
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Regularity of Newtonian potentials

The potential of a continuous compactly supported density is of class `C¹`; one derivative is
gained at every level.
-/

@[expose] public section

open MeasureTheory Set Metric Module Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Laplacian Convolution

namespace CriticalCurvature

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Uniform estimate for a convolution error. -/
theorem conv_err {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {G : V → ℝ} {B : ℝ}
    (cG : Continuous G) (hB : ∀ x, |G x| ≤ B) {k l : V → W} (ik : Integrable k)
    (il : Integrable l) (x : V) :
    ‖(∫ y, G y • k (x - y)) - ∫ y, G y • l (x - y)‖ ≤ B * ∫ z, ‖k z - l z‖ := by
  have hi : ∀ {k : V → W}, Integrable k → Integrable fun y => G y • k (x - y) := fun ik =>
    (ik.comp_sub_left x).bdd_smul B cG.aestronglyMeasurable
      (Eventually.of_forall fun y => hB y)
  rw [← integral_sub (hi ik) (hi il), ← integral_sub_left_eq_self (fun z => ‖k z - l z‖) volume x,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((ik.sub il).comp_sub_left x).norm.const_mul B)
    (Eventually.of_forall fun y => ?_)
  rw [← smul_sub, norm_smul]
  exact mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _)

theorem conv_unif {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {G : V → ℝ} {B : ℝ}
    (cG : Continuous G) (hB : ∀ x, |G x| ≤ B) {k : V → W} {l : ℕ → V → W}
    (ik : Integrable k) (il : ∀ j, Integrable (l j))
    (h : Tendsto (fun j => ∫ z, ‖l j z - k z‖) atTop (𝓝 0)) :
    TendstoUniformly (fun j x => ∫ y, G y • l j (x - y)) (fun x => ∫ y, G y • k (x - y)) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have := (h.const_mul B).eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [this] with j hj x
  rw [dist_comm, dist_eq_norm]
  exact (conv_err cG hB (il j) ik x).trans_lt hj

/-- Convolution with a kernel approximated in `W^{1,1}` by compactly supported `C¹` kernels. -/
theorem conv_C1 {G k : V → ℝ} {K : V → V →L[ℝ] ℝ} {κ : ℕ → V → ℝ} (cG : Continuous G)
    (hGc : HasCompactSupport G) (c : ∀ j, ContDiff ℝ 1 (κ j)) (cc : ∀ j, HasCompactSupport (κ j))
    (ik : Integrable k) (iK : Integrable K)
    (l1 : Tendsto (fun j => ∫ z, ‖κ j z - k z‖) atTop (𝓝 0))
    (l2 : Tendsto (fun j => ∫ z, ‖fderiv ℝ (κ j) z - K z‖) atTop (𝓝 0)) :
    ContDiff ℝ 1 fun x => ∫ y, G y • k (x - y) := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ x, |G x| ≤ B := by
    obtain ⟨B, hB⟩ := hGc.exists_bound_of_continuous cG
    exact ⟨B, hB⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have ic : ∀ j, Integrable (κ j) := fun j => (c j).continuous.integrable_of_hasCompactSupport (cc j)
  have cf : ∀ j, Continuous (fderiv ℝ (κ j)) := fun j => (c j).continuous_fderiv (by simp)
  have ifd : ∀ j, Integrable (fderiv ℝ (κ j)) := fun j =>
    (cf j).integrable_of_hasCompactSupport ((cc j).fderiv ℝ)
  have hd : ∀ j x, HasFDerivAt (fun x => ∫ y, G y • κ j (x - y))
      (∫ y, G y • fderiv ℝ (κ j) (x - y)) x := fun j x => by
    have := (cc j).hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
      cG.locallyIntegrable (c j) x
    exact this
  have u1 := conv_unif cG hB ik ic l1
  have u2 := conv_unif cG hB iK ifd l2
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨_, u2.continuous (Eventually.of_forall fun j => ?_).frequently,
    fun x => hasFDerivAt_of_tendstoUniformly u2 hd (fun x => u1.tendsto_at x) x⟩
  exact hGc.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) cG
    (cf j).locallyIntegrable

theorem fderiv_qk {a δ : ℝ} {z : V} (h : 0 < ‖z‖ ^ 2 + δ) :
    HasFDerivAt (fun z : V => (‖z‖ ^ 2 + δ) ^ a)
      ((2 * a * (‖z‖ ^ 2 + δ) ^ (a - 1)) • innerSL ℝ z) z := by
  have h1 : HasFDerivAt (fun z : V => ‖z‖ ^ 2 + δ) ((2 : ℕ) • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const δ
  have := h1.rpow_const (p := a) (Or.inl h.ne')
  refine this.congr_fderiv ?_
  ext e; simp; ring

/-- The Newtonian kernel cut off by a bump is approximated in `W^{1,1}`. -/
theorem newton_cut {G : V → ℝ} (cG : Continuous G) (hGc : HasCompactSupport G)
    (hn : 3 ≤ finrank ℝ V) (η : ContDiffBump (0 : V)) :
    ContDiff ℝ 1 fun x => ∫ y, G y • (η (x - y) * (‖x - y‖ ^ 2) ^ ((2 - (finrank ℝ V : ℝ)) / 2)) := by
  have h3 : (3 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hn
  obtain ⟨n, hnn⟩ : ∃ n : ℝ, n = (finrank ℝ V : ℝ) := ⟨_, rfl⟩
  rw [← hnn] at h3 ⊢
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (2 - n) / 2 := ⟨_, rfl⟩
  rw [← ha]
  have ha0 : a < 0 := by rw [ha]; linarith
  let δ : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hδ : ∀ j, 0 < δ j := fun j => by positivity
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have cη : ContDiff ℝ 1 (η : V → ℝ) := η.contDiff
  obtain ⟨C, hC⟩ := (η.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (cη.continuous_fderiv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let κ : ℕ → V → ℝ := fun j z => η z * (‖z‖ ^ 2 + δ j) ^ a
  let K : V → V →L[ℝ] ℝ := fun z =>
    η z • ((2 * a * (‖z‖ ^ 2) ^ (a - 1)) • innerSL ℝ z) + (‖z‖ ^ 2) ^ a • fderiv ℝ η z
  have pj : ∀ j (z : V), 0 < ‖z‖ ^ 2 + δ j := fun j z => by have := hδ j; positivity
  have fκ : ∀ j z, fderiv ℝ (κ j) z = η z • ((2 * a * (‖z‖ ^ 2 + δ j) ^ (a - 1)) • innerSL ℝ z)
      + (‖z‖ ^ 2 + δ j) ^ a • fderiv ℝ η z := fun j z =>
    ((cη.differentiable (by simp) z).hasFDerivAt.mul (fderiv_qk (pj j z))).fderiv
  have cκ : ∀ j, ContDiff ℝ 1 (κ j) := fun j => cη.mul <|
    ((contDiff_norm_sq ℝ).add contDiff_const).rpow_const_of_ne fun z => (pj j z).ne'
  have ccκ : ∀ j, HasCompactSupport (κ j) := fun j => η.hasCompactSupport.mul_right
  -- the dominating function
  let g : V → ℝ := (closedBall (0 : V) η.rOut).indicator
    fun z => ‖z‖ ^ (2 * a) + (2 * |a| * ‖z‖ ^ (2 * a - 1) + C * ‖z‖ ^ (2 * a))
  have ig : Integrable g := by
    have l1 := locInt_norm_rpow (V := V) (s := 2 * a) (by omega) (by rw [← hnn, ha]; linarith)
    have l2 := locInt_norm_rpow (V := V) (s := 2 * a - 1) (by omega) (by rw [← hnn, ha]; linarith)
    have K := isCompact_closedBall (0 : V) η.rOut
    refine IntegrableOn.integrable_indicator ?_ measurableSet_closedBall
    exact (l1.integrableOn_isCompact K).add (((l2.integrableOn_isCompact K).const_mul _).add
      ((l1.integrableOn_isCompact K).const_mul _))
  have pw : ∀ (z : V) (s : ℝ), z ≠ 0 → (‖z‖ ^ 2) ^ s = ‖z‖ ^ (2 * s) := fun z s hz => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z)]; norm_num
  have mono : ∀ (z : V) (s : ℝ) (d : ℝ), z ≠ 0 → s ≤ 0 → 0 ≤ d →
      (‖z‖ ^ 2 + d) ^ s ≤ ‖z‖ ^ (2 * s) := fun z s d hz hs hd => by
    have := norm_pos_iff.2 hz
    rw [← pw z s hz]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hs
  have dom0 : ∀ (d : ℝ) (z : V), z ≠ 0 → 0 ≤ d → ‖η z * (‖z‖ ^ 2 + d) ^ a‖ ≤ g z := by
    intro d z hz hd
    have hp := norm_pos_iff.2 hz
    by_cases hm : z ∈ closedBall (0 : V) η.rOut
    · simp only [g]
      rw [indicator_of_mem hm, norm_mul, Real.norm_of_nonneg η.nonneg,
        Real.norm_of_nonneg (by positivity)]
      have h1 : η z * (‖z‖ ^ 2 + d) ^ a ≤ 1 * ‖z‖ ^ (2 * a) :=
        mul_le_mul η.le_one (mono z a d hz ha0.le hd) (by positivity) zero_le_one
      have : 0 ≤ 2 * |a| * ‖z‖ ^ (2 * a - 1) + C * ‖z‖ ^ (2 * a) := by positivity
      linarith
    · simp only [g]
      rw [indicator_of_notMem hm, η.zero_of_le_dist (not_le.1 (mt mem_closedBall.2 hm)).le]; simp
  have dom1 : ∀ (d : ℝ) (z : V), z ≠ 0 → 0 ≤ d →
      ‖η z • ((2 * a * (‖z‖ ^ 2 + d) ^ (a - 1)) • innerSL ℝ z)
        + (‖z‖ ^ 2 + d) ^ a • fderiv ℝ η z‖ ≤ g z := by
    intro d z hz hd
    have hp := norm_pos_iff.2 hz
    by_cases hm : z ∈ closedBall (0 : V) η.rOut
    · simp only [g]
      rw [indicator_of_mem hm]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖η z • ((2 * a * (‖z‖ ^ 2 + d) ^ (a - 1)) • innerSL ℝ z)‖
          ≤ 2 * |a| * ‖z‖ ^ (2 * a - 1) := by
        rw [norm_smul, norm_smul, innerSL_apply_norm, Real.norm_of_nonneg η.nonneg, norm_mul,
          norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (‖z‖ ^ 2 + d) ^ (a - 1)),
          Real.norm_eq_abs a, Real.norm_of_nonneg zero_le_two]
        have h2 := mono z (a - 1) d hz (by linarith) hd
        have e : ‖z‖ ^ (2 * a - 1) = ‖z‖ ^ (2 * (a - 1)) * ‖z‖ := by
          rw [← Real.rpow_add_one hp.ne']; congr 1; ring
        rw [e]
        calc η z * (2 * |a| * (‖z‖ ^ 2 + d) ^ (a - 1) * ‖z‖)
            ≤ 1 * (2 * |a| * ‖z‖ ^ (2 * (a - 1)) * ‖z‖) := by
              refine mul_le_mul η.le_one ?_ (by positivity) zero_le_one
              gcongr
          _ = _ := by ring
      have h2 : ‖(‖z‖ ^ 2 + d) ^ a • fderiv ℝ η z‖ ≤ C * ‖z‖ ^ (2 * a) := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
        exact mul_le_mul (hC z) (mono z a d hz ha0.le hd) (by positivity) hC0
      have : 0 ≤ ‖z‖ ^ (2 * a) := by positivity
      linarith
    · simp only [g]
      have h0 : (η : V → ℝ) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hm] with y hy
        exact η.zero_of_le_dist (not_le.1 (mt mem_closedBall.2 hy)).le
      rw [indicator_of_notMem hm, h0.self_of_nhds, h0.fderiv_eq]; simp
  have lim : ∀ (z : V) (s : ℝ), z ≠ 0 →
      Tendsto (fun j => (‖z‖ ^ 2 + δ j) ^ s) atTop (𝓝 ((‖z‖ ^ 2) ^ s)) := fun z s hz => by
    have hp := norm_pos_iff.2 hz
    have := (hδ0.const_add (‖z‖ ^ 2)).rpow_const (p := s) (Or.inl (by positivity))
    simpa using this
  have ne := ae_ne_pt (V := V) (by omega) 0
  have mp : ∀ s : ℝ, AEStronglyMeasurable (fun z : V => (‖z‖ ^ 2) ^ s) volume := fun s =>
    ((measurable_norm.pow_const 2).pow_const s).aestronglyMeasurable
  have mk : AEStronglyMeasurable (fun z : V => η z * (‖z‖ ^ 2) ^ a) volume :=
    η.continuous.aestronglyMeasurable.mul (mp a)
  have mK : AEStronglyMeasurable K volume :=
    (η.continuous.aestronglyMeasurable.smul (((mp (a - 1)).const_mul (2 * a)).smul
      (innerSL ℝ (E := V)).continuous.aestronglyMeasurable)).add
      ((mp a).smul (cη.continuous_fderiv (by simp)).aestronglyMeasurable)
  have ik : Integrable fun z : V => η z * (‖z‖ ^ 2) ^ a :=
    ig.mono' mk (ne.mono fun z hz => by simpa using dom0 0 z hz le_rfl)
  have iK : Integrable K := ig.mono' mK (ne.mono fun z hz => by simpa using dom1 0 z hz le_rfl)
  refine conv_C1 cG hGc cκ ccκ ik iK ?_ ?_
  · rw [show (0 : ℝ) = ∫ _ : V, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun z => 2 * g z)
      (fun j => ((cκ j).continuous.aestronglyMeasurable.sub mk).norm) (ig.const_mul 2)
      (fun j => ?_) ?_
    · filter_upwards [ne] with z hz
      rw [norm_norm]
      refine (norm_sub_le _ _).trans ?_
      have h1 := dom0 (δ j) z hz (hδ j).le
      have h2 := dom0 0 z hz le_rfl
      rw [add_zero] at h2
      simp only [κ]; linarith
    · filter_upwards [ne] with z hz
      have := (((lim z a hz).const_mul (η z)).sub_const (η z * (‖z‖ ^ 2) ^ a)).norm
      simpa using this
  · rw [show (0 : ℝ) = ∫ _ : V, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun z => 2 * g z)
      (fun j => (((cκ j).continuous_fderiv (by simp)).aestronglyMeasurable.sub mK).norm)
      (ig.const_mul 2) (fun j => ?_) ?_
    · filter_upwards [ne] with z hz
      rw [norm_norm]
      refine (norm_sub_le _ _).trans ?_
      have h1 := dom1 (δ j) z hz (hδ j).le
      have h2 := dom1 0 z hz le_rfl
      simp only [add_zero] at h2
      rw [fκ]; simp only [K]; linarith
    · filter_upwards [ne] with z hz
      have := (((((lim z (a - 1) hz).const_mul (2 * a)).smul_const (innerSL ℝ z)).const_smul
        (η z)).add ((lim z a hz).smul_const (fderiv ℝ η z))).sub_const (K z)
      simp only [fκ]
      simpa [K] using this.norm

/-- The Newtonian potential of a density. -/
noncomputable def NP (G : V → ℝ) (x : V) : ℝ :=
  ∫ y, G y * ‖y - x‖ ^ (2 - (finrank ℝ V : ℝ))

/-- The potential of a continuous compactly supported density is `C¹`. -/
theorem NP_C1 {G : V → ℝ} (cG : Continuous G) (hGc : HasCompactSupport G)
    (hn : 3 ≤ finrank ℝ V) : ContDiff ℝ 1 (NP G) := by
  rw [contDiff_iff_contDiffAt]
  intro x0
  obtain ⟨R, hR⟩ := hGc.isCompact.isBounded.exists_norm_le
  obtain ⟨S, hS, hS0⟩ : ∃ S : ℝ, |R| + ‖x0‖ + 1 = S ∧ 0 < S := ⟨_, rfl, by positivity⟩
  let η : ContDiffBump (0 : V) := ⟨S, S + 1, hS0, by linarith⟩
  refine (newton_cut cG hGc hn η).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds x0 one_pos] with x hx
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_pt (by omega) x] with y hy
  by_cases hm : y ∈ tsupport G
  · have h1 : ‖x - y‖ ≤ S := by
      have a1 := hR y hm
      have a2 : ‖x - x0‖ < 1 := by simpa [dist_eq_norm] using hx
      have a3 : x - y = (x - x0) + x0 - y := by abel
      have a4 := norm_sub_le ((x - x0) + x0) y
      have a5 := norm_add_le (x - x0) x0
      rw [a3]; linarith [le_abs_self R]
    have h2 : η (x - y) = 1 := η.one_of_mem_closedBall (by simpa [η] using h1)
    simp only [h2, one_mul, smul_eq_mul]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), norm_sub_rev]
    congr 2; push_cast; ring
  · simp [image_eq_zero_of_notMem_tsupport hm]

/-- One derivative is gained. -/
theorem NP_Ck (hn : 3 ≤ finrank ℝ V) (k : ℕ) : ∀ {G : V → ℝ}, ContDiff ℝ k G →
    HasCompactSupport G → ContDiff ℝ (k + 1) (NP G) := by
  induction k with
  | zero => intro G cG hGc; simpa using NP_C1 cG.continuous hGc hn
  | succ k ih =>
    intro G cG hGc
    have h3 : (3 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hn
    have li := locInt_norm_rpow (V := V) (s := 2 - (finrank ℝ V : ℝ)) (by omega) (by linarith)
    have cG1 : ContDiff ℝ 1 G := cG.of_le (by norm_cast; omega)
    let L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
    have e1 : ∀ G : V → ℝ, NP G = (fun z : V => ‖z‖ ^ (2 - (finrank ℝ V : ℝ))) ⋆[L, volume] G := by
      intro G; funext x
      unfold NP
      rw [convolution_def, ← integral_sub_left_eq_self _ volume x]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [L, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [sub_sub_cancel_left, norm_neg, mul_comm]
    have hd : ∀ x, HasFDerivAt (NP G) _ x := fun x => by
      rw [e1]; exact hGc.hasFDerivAt_convolution_right L li cG1 x
    have e2 : ∀ e x, fderiv ℝ (NP G) x e = NP (dd G e) x := fun e x => by
      rw [(hd x).fderiv, convolution_precompR_apply L li (hGc.fderiv ℝ)
        (cG1.continuous_fderiv (by simp)), e1]
      rfl
    push_cast
    rw [contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x => (hd x).differentiableAt, fun h => ?_, fun e => ?_⟩
    · exact absurd h (WithTop.natCast_ne_top _)
    · simp only [e2]
      refine ih ?_ (compact_dd hGc e)
      push_cast at cG
      exact (cG.fderiv_right le_rfl).clm_apply contDiff_const

end CriticalCurvature
end
