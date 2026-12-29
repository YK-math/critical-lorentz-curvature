module

public import CriticalCurvature.Basic
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The Newtonian kernel

Powers of `‖y - c‖² + δ`, their Laplacians, and the representation
`κ W(x) = - ∫ G(y) ‖y - x‖^(2-n) dy` for compactly supported continuous `W` with weak Laplacian `G`.
-/

@[expose] public section

open MeasureTheory Set Metric Module Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Laplacian

namespace CriticalCurvature

section powers
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The shifted regularized power. -/
noncomputable def qk {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a δ : ℝ) (c y : V) : ℝ := (‖y - c‖ ^ 2 + δ) ^ a

theorem HasDD.normsqSub (c e y : V) : HasDD (fun y : V => ‖y - c‖ ^ 2) e y (2 * ⟪y - c, e⟫) := by
  have h := ((HasDD.normsq e y).sub ((HasDD.inner c e y).cmul 2)).add (HasDD.const (‖c‖ ^ 2) e y)
  have e1 : (fun y : V => ‖y - c‖ ^ 2) = fun y => ‖y‖ ^ 2 - 2 * ⟪y, c⟫ + ‖c‖ ^ 2 := by
    funext y; rw [norm_sub_sq_real]
  rw [e1]
  refine h.congr ?_
  rw [inner_sub_left, real_inner_comm e c]; ring

theorem HasDD.qk {a δ : ℝ} {c y : V} (h : 0 < ‖y - c‖ ^ 2 + δ) (e : V) :
    HasDD (CriticalCurvature.qk a δ c) e y
      (a * (‖y - c‖ ^ 2 + δ) ^ (a - 1) * (2 * ⟪y - c, e⟫)) := by
  have h1 := (HasDD.normsqSub c e y).add (HasDD.const δ e y)
  have h2 : HasDerivAt (fun t : ℝ => t ^ a) (a * (‖y - c‖ ^ 2 + δ) ^ (a - 1)) (‖y - c‖ ^ 2 + δ) :=
    Real.hasDerivAt_rpow_const (Or.inl h.ne')
  refine (HasDD.comp (f := fun y : V => ‖y - c‖ ^ 2 + δ) h2 h1).congr ?_
  ring

theorem qk_pos_nhds {δ : ℝ} {c y : V} (h : 0 < ‖y - c‖ ^ 2 + δ) :
    ∀ᶠ z in 𝓝 y, 0 < ‖z - c‖ ^ 2 + δ := by
  have : Continuous fun z : V => ‖z - c‖ ^ 2 + δ := by fun_prop
  exact continuousAt_const.eventually_lt this.continuousAt h

theorem HasDD.qk2 {a δ : ℝ} {c y : V} (h : 0 < ‖y - c‖ ^ 2 + δ) (e : V) :
    HasDD (dd (CriticalCurvature.qk a δ c) e) e y
      (4 * a * (a - 1) * (‖y - c‖ ^ 2 + δ) ^ (a - 2) * (⟪y - c, e⟫ * ⟪y - c, e⟫)
        + 2 * a * (‖y - c‖ ^ 2 + δ) ^ (a - 1) * ⟪e, e⟫) := by
  have h1 := (((HasDD.qk (a := a - 1) h e).cmul a).mul
    (((HasDD.inner e e y).sub (HasDD.const ⟪c, e⟫ e y)).cmul 2))
  have ev : dd (CriticalCurvature.qk a δ c) e =ᶠ[𝓝 y]
      fun z => a * CriticalCurvature.qk (a - 1) δ c z * (2 * (⟪z, e⟫ - ⟪c, e⟫)) := by
    filter_upwards [qk_pos_nhds h] with z hz
    rw [(HasDD.qk hz e).eq, inner_sub_left]; rfl
  refine (h1.congr_fun ev).congr ?_
  rw [← inner_sub_left, show a - 1 - 1 = a - 2 by ring]
  simp only [CriticalCurvature.qk]; ring

theorem contDiffAt_qk {a δ : ℝ} {c y : V} (h : 0 < ‖y - c‖ ^ 2 + δ) {k : ℕ∞ω} :
    ContDiffAt ℝ k (qk a δ c) y := by
  have : ContDiff ℝ k fun z : V => ‖z - c‖ ^ 2 + δ :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const
  exact this.contDiffAt.rpow_const_of_ne h.ne'

theorem contDiff_qk {a δ : ℝ} (hδ : 0 < δ) (c : V) {k : ℕ∞ω} : ContDiff ℝ k (qk a δ c) :=
  contDiff_iff_contDiffAt.2 fun y => contDiffAt_qk (by positivity)

theorem lap_qk [FiniteDimensional ℝ V] {a δ : ℝ} {c y : V} (h : 0 < ‖y - c‖ ^ 2 + δ) :
    Δ (qk a δ c) y = 4 * a * (a - 1) * (‖y - c‖ ^ 2 + δ) ^ (a - 2) * ‖y - c‖ ^ 2
      + 2 * a * finrank ℝ V * (‖y - c‖ ^ 2 + δ) ^ (a - 1) := by
  let b := stdOrthonormalBasis ℝ V
  rw [lap_eq b (contDiffAt_qk h)]
  have : ∀ i, dd (dd (qk a δ c) (b i)) (b i) y
      = 4 * a * (a - 1) * (‖y - c‖ ^ 2 + δ) ^ (a - 2) * (⟪y - c, b i⟫ * ⟪y - c, b i⟫)
        + 2 * a * (‖y - c‖ ^ 2 + δ) ^ (a - 1) := by
    intro i; rw [(HasDD.qk2 h (b i)).eq, b.inner_eq_one i, mul_one]
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_inner_sq b]
  simp; ring

/-- The Laplacian of the regularized Newtonian kernel. -/
theorem lap_newton [FiniteDimensional ℝ V] {δ : ℝ} {c y : V} (h : 0 < ‖y - c‖ ^ 2 + δ) :
    Δ (qk ((2 - (finrank ℝ V : ℝ)) / 2) δ c) y
      = -(finrank ℝ V * (finrank ℝ V - 2) * δ
          * (‖y - c‖ ^ 2 + δ) ^ (-((finrank ℝ V : ℝ) + 2) / 2)) := by
  rw [lap_qk h]
  set n : ℝ := (finrank ℝ V : ℝ)
  have e : (‖y - c‖ ^ 2 + δ) ^ ((2 - n) / 2 - 1)
      = (‖y - c‖ ^ 2 + δ) ^ (-(n + 2) / 2) * (‖y - c‖ ^ 2 + δ) := by
    rw [← Real.rpow_add_one h.ne']; congr 1; ring
  rw [e, show (2 - n) / 2 - 2 = -(n + 2) / 2 by ring]
  ring

/-- The dipole `⟪y, x⟫ ‖y‖^(-n)` is harmonic off the origin. -/
theorem lap_dipole [FiniteDimensional ℝ V] {x y : V} (hy : y ≠ 0) :
    Δ (fun y : V => ⟪y, x⟫ * qk (-(finrank ℝ V : ℝ) / 2) 0 0 y) y = 0 := by
  let b := stdOrthonormalBasis ℝ V
  have h : ∀ z : V, z ≠ 0 → 0 < ‖z - 0‖ ^ 2 + 0 := fun z hz => by
    have := norm_pos_iff.2 hz
    simp; positivity
  have ci : ContDiff ℝ 2 fun y : V => ⟪y, x⟫ := contDiff_id.inner ℝ contDiff_const
  rw [lap_eq b (ci.contDiffAt.mul (contDiffAt_qk (h y hy)))]
  set a : ℝ := -(finrank ℝ V : ℝ) / 2 with ha
  have key : ∀ i, dd (dd (fun y : V => ⟪y, x⟫ * qk a 0 0 y) (b i)) (b i) y
      = 4 * a * qk (a - 1) 0 0 y * (⟪y, b i⟫ * ⟪b i, x⟫) + ⟪y, x⟫ * dd (dd (qk a 0 0) (b i)) (b i) y := by
    intro i
    have ev : dd (fun y : V => ⟪y, x⟫ * qk a 0 0 y) (b i) =ᶠ[𝓝 y]
        fun z => ⟪b i, x⟫ * qk a 0 0 z + ⟪z, x⟫ * dd (qk a 0 0) (b i) z := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
      exact ((HasDD.inner x (b i) z).mul (HasDD.of (HasDD.qk (h z hz) (b i)).diff (b i))).eq
    have h1 := HasDD.qk (a := a) (h y hy) (b i)
    have h2 := HasDD.of (HasDD.qk2 (a := a) (h y hy) (b i)).diff (b i)
    refine (((h1.cmul ⟪b i, x⟫).add ((HasDD.inner x (b i) y).mul h2)).congr_fun ev).eq.trans ?_
    rw [h1.eq]
    simp only [qk, sub_zero]; ring
  have hq := h y hy
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, b.sum_inner_mul_inner, ← lap_eq b (contDiffAt_qk hq), lap_qk hq]
  simp only [qk, sub_zero, add_zero] at hq ⊢
  have e : (‖y‖ ^ 2) ^ (a - 1) = (‖y‖ ^ 2) ^ (a - 2) * ‖y‖ ^ 2 := by
    rw [← Real.rpow_add_one hq.ne']; congr 1; ring
  have hn : (finrank ℝ V : ℝ) = -2 * a := by rw [ha]; ring
  rw [e, hn]; ring

end powers

section integrals
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Green's identity against a compactly supported `C²` function. -/
theorem integral_lap_comm {k ψ : V → ℝ} (hk : ContDiff ℝ 2 k) (hψ : ContDiff ℝ 2 ψ)
    (hc : HasCompactSupport ψ) : ∫ y, ψ y * Δ k y = ∫ y, Δ ψ y * k y := by
  let b := stdOrthonormalBasis ℝ V
  have h1 : ∀ {f : V → ℝ}, ContDiff ℝ 2 f → ∀ e, ContDiff ℝ 1 (dd f e) := fun hf e =>
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  have h2 : ∀ {f : V → ℝ}, ContDiff ℝ 2 f → ∀ e, Continuous (dd (dd f e) e) := fun hf e =>
    continuous_dd (h1 hf e) e
  have c1 := fun e => compact_dd hc e
  simp only [lap_eq b hk.contDiffAt, lap_eq b hψ.contDiffAt, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_dd (hψ.of_le (by norm_num)) (h1 hk _) hc]
    have := integral_mul_dd (h1 hψ (b i)) (hk.of_le (by norm_num)) (c1 (b i)) (b i)
    linarith
  · exact fun i _ => ((h2 hψ _).mul hk.continuous).integrable_of_hasCompactSupport
      (compact_dd (c1 _) _).mul_right
  · exact fun i _ => (hψ.continuous.mul (h2 hk _)).integrable_of_hasCompactSupport hc.mul_right

/-- Pairing with a function harmonic off the origin, for `ψ` vanishing near the origin. -/
theorem integral_harmonic {k ψ : V → ℝ} (hk : ContDiffOn ℝ 2 k {0}ᶜ) (hh : ∀ y, y ≠ 0 → Δ k y = 0)
    (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (h0 : ∀ y, ‖y‖ < ρ → ψ y = 0) : ∫ y, k y * Δ ψ y = 0 := by
  let η : ContDiffBump (0 : V) := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  let K : V → ℝ := fun y => (1 - η y) * k y
  have near : ∀ y, ‖y‖ < ρ / 4 → K =ᶠ[𝓝 y] fun _ => 0 := by
    intro y hy
    have : ∀ᶠ z : V in 𝓝 y, ‖z‖ < ρ / 4 := continuous_norm.continuousAt.eventually_lt continuousAt_const hy
    filter_upwards [this] with z hz
    simp only [K]
    rw [η.one_of_mem_closedBall (by simpa using hz.le)]; ring
  have far : ∀ y, ρ / 2 < ‖y‖ → K =ᶠ[𝓝 y] k := by
    intro y hy
    have : ∀ᶠ z : V in 𝓝 y, ρ / 2 < ‖z‖ := continuousAt_const.eventually_lt continuous_norm.continuousAt hy
    filter_upwards [this] with z hz
    simp only [K]
    rw [η.zero_of_le_dist (by simpa using hz.le)]; ring
  have hK : ContDiff ℝ 2 K := by
    rw [contDiff_iff_contDiffAt]
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · exact contDiffAt_const.congr_of_eventuallyEq (near 0 (by simp; positivity))
    · exact (contDiffAt_const.sub (η.contDiff.contDiffAt)).mul (cdOn_at hk hy)
  have h := integral_lap_comm hK hψ hc
  have e1 : ∀ y, ψ y * Δ K y = 0 := by
    intro y
    by_cases hy : ‖y‖ < ρ
    · rw [h0 y hy, zero_mul]
    · push Not at hy
      have hy0 : y ≠ 0 := by rintro rfl; simp at hy; linarith
      rw [(laplacian_congr_nhds (far y (by linarith))).self_of_nhds, hh y hy0, mul_zero]
  have e2 : ∀ y, Δ ψ y * K y = k y * Δ ψ y := by
    intro y
    by_cases hy : ‖y‖ < ρ
    · have : ψ =ᶠ[𝓝 y] fun _ => 0 := by
        have : ∀ᶠ z : V in 𝓝 y, ‖z‖ < ρ := continuous_norm.continuousAt.eventually_lt continuousAt_const hy
        filter_upwards [this] with z hz using h0 z hz
      have : Δ ψ y = 0 := by rw [(laplacian_congr_nhds this).self_of_nhds]; simp
      rw [this]; ring
    · push Not at hy
      rw [(far y (by linarith)).self_of_nhds]; ring
  simp only [e1, e2, integral_zero] at h
  exact h.symm

/-- Normalization of the Newtonian kernel. -/
noncomputable def kap (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] : ℝ :=
  ∫ z : V, (finrank ℝ V : ℝ) * (finrank ℝ V - 2) * (1 + ‖z‖ ^ 2) ^ (-((finrank ℝ V : ℝ) + 2) / 2)

theorem integrable_kap : Integrable fun z : V => (finrank ℝ V : ℝ) * (finrank ℝ V - 2)
    * (1 + ‖z‖ ^ 2) ^ (-((finrank ℝ V : ℝ) + 2) / 2) :=
  (integrable_rpow_neg_one_add_norm_sq (by linarith)).const_mul _

theorem kap_pos (hn : 3 ≤ finrank ℝ V) : 0 < kap V := by
  have h3 : (3 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hn
  have hp : ∀ z : V, 0 < (finrank ℝ V : ℝ) * (finrank ℝ V - 2)
      * (1 + ‖z‖ ^ 2) ^ (-((finrank ℝ V : ℝ) + 2) / 2) := fun z => by
    have : 0 < (finrank ℝ V : ℝ) - 2 := by linarith
    positivity
  unfold kap
  rw [integral_pos_iff_support_of_nonneg (fun z => (hp z).le) integrable_kap]
  have : (Function.support fun z : V => (finrank ℝ V : ℝ) * (finrank ℝ V - 2)
      * (1 + ‖z‖ ^ 2) ^ (-((finrank ℝ V : ℝ) + 2) / 2)) = univ :=
    eq_univ_of_forall fun z => (hp z).ne'
  rw [this]
  exact isOpen_univ.measure_pos _ univ_nonempty

/-- Local integrability of the kernels. -/
theorem locInt_norm_rpow (hn : 1 ≤ finrank ℝ V) {s : ℝ} (hs : -(finrank ℝ V : ℝ) < s) :
    LocallyIntegrable (fun z : V => ‖z‖ ^ s) := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := -s) hn (by linarith)
    (Eventually.of_forall fun x => ?_) (measurable_norm.pow_const s).aestronglyMeasurable
  rw [neg_neg, one_mul, Real.norm_of_nonneg (by positivity)]

theorem integrable_shift_mul {k G : V → ℝ} (hk : LocallyIntegrable k) (hG : Continuous G)
    (hc : HasCompactSupport G) (x : V) : Integrable fun y => G y * k (y - x) := by
  have h := hk.integrable_smul_left_of_hasCompactSupport (hG.comp (Homeomorph.addRight x).continuous)
    (hc.comp_homeomorph (Homeomorph.addRight x))
  simpa using h.comp_sub_right x

theorem ae_ne_pt (hn : 1 ≤ finrank ℝ V) (x : V) : ∀ᵐ y : V, y ≠ x := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [ae_iff]
  simp

theorem newton_approx {W : V → ℝ} (hW : Continuous W) (hc : HasCompactSupport W) (x : V) :
    Tendsto (fun ε : ℝ => ∫ y, W y * (finrank ℝ V * (finrank ℝ V - 2) * ε ^ 2
        * (‖y - x‖ ^ 2 + ε ^ 2) ^ (-((finrank ℝ V : ℝ) + 2) / 2))) (𝓝[>] 0) (𝓝 (W x * kap V)) := by
  set n : ℝ := (finrank ℝ V : ℝ) with hn
  have e : ∀ ε : ℝ, 0 < ε → ∫ y, W y * (n * (n - 2) * ε ^ 2
      * (‖y - x‖ ^ 2 + ε ^ 2) ^ (-(n + 2) / 2))
      = ∫ z, W (x + ε • z) * (n * (n - 2) * (1 + ‖z‖ ^ 2) ^ (-(n + 2) / 2)) := by
    intro ε hε
    rw [← integral_add_left_eq_self _ x]
    simp only [add_sub_cancel_left]
    have h := Measure.integral_comp_smul_of_nonneg (volume : Measure V)
      (fun z => W (x + z) * (n * (n - 2) * ε ^ 2 * (‖z‖ ^ 2 + ε ^ 2) ^ (-(n + 2) / 2))) ε (hR := hε.le)
    have hp : (0 : ℝ) < ε ^ finrank ℝ V := by positivity
    rw [smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hp.ne', ← integral_const_mul] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have h1 : ‖ε • z‖ ^ 2 + ε ^ 2 = ε ^ 2 * (1 + ‖z‖ ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg hε.le]; ring
    have h2 : (ε ^ 2) ^ (-(n + 2) / 2) = ε ^ (-(n + 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]; congr 1; push_cast; ring
    have h3 : ε ^ finrank ℝ V * (ε ^ 2 * ε ^ (-(n + 2))) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hε, ← Real.rpow_add hε, ← hn,
        show n + (((2 : ℕ) : ℝ) + -(n + 2)) = 0 by push_cast; ring, Real.rpow_zero]
    simp only
    rw [h1, Real.mul_rpow (by positivity) (by positivity), h2]
    linear_combination (W (x + ε • z) * n * (n - 2) * (1 + ‖z‖ ^ 2) ^ (-(n + 2) / 2)) * h3
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hW
  have ik : Integrable fun z : V => n * (n - 2) * (1 + ‖z‖ ^ 2) ^ (-(n + 2) / 2) := integrable_kap
  have lim : Tendsto (fun ε : ℝ => ∫ z, W (x + ε • z) * (n * (n - 2) * (1 + ‖z‖ ^ 2) ^ (-(n + 2) / 2)))
      (𝓝[>] 0) (𝓝 (∫ z : V, W x * (n * (n - 2) * (1 + ‖z‖ ^ 2) ^ (-(n + 2) / 2)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z : V => C * ‖n * (n - 2) * (1 + ‖z‖ ^ 2) ^ (-(n + 2) / 2)‖) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun ε => (Continuous.aestronglyMeasurable (by fun_prop)).mul
        ik.aestronglyMeasurable
    · exact Eventually.of_forall fun ε => Eventually.of_forall fun z => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    · exact ik.norm.const_mul C
    · refine Eventually.of_forall fun z => Tendsto.mul_const _ ?_
      have : Continuous fun ε : ℝ => W (x + ε • z) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [integral_const_mul] at lim
  refine (lim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε using (e ε hε).symm

/-- **Newtonian representation** of a compactly supported continuous function from its weak
Laplacian, tested on the regularized kernels. -/
theorem newton_rep (hn : 3 ≤ finrank ℝ V) {W G : V → ℝ} (hW : Continuous W)
    (hWc : HasCompactSupport W) (hG : Continuous G) (hGc : HasCompactSupport G) (x : V)
    (h : ∀ δ : ℝ, 0 < δ → ∫ y, W y * Δ (qk ((2 - (finrank ℝ V : ℝ)) / 2) δ x) y
      = ∫ y, G y * qk ((2 - (finrank ℝ V : ℝ)) / 2) δ x y) :
    kap V * W x = -∫ y, G y * ‖y - x‖ ^ (2 - (finrank ℝ V : ℝ)) := by
  have h3 : (3 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hn
  set n : ℝ := (finrank ℝ V : ℝ) with hnn
  have l1 := newton_approx hW hWc x
  have int := integrable_shift_mul (locInt_norm_rpow (V := V) (s := 2 - n) (by omega)
    (by rw [← hnn]; linarith)) hG hGc x
  have l2 : Tendsto (fun ε : ℝ => ∫ y, G y * qk ((2 - n) / 2) (ε ^ 2) x y) (𝓝[>] 0)
      (𝓝 (∫ y, G y * ‖y - x‖ ^ (2 - n))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => ‖G y * ‖y - x‖ ^ (2 - n)‖) ?_ ?_ int.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have : (0 : ℝ) < ε ^ 2 := pow_pos hε 2
      exact (hG.mul (contDiff_qk (k := 0) this x).continuous).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_ne_pt (by omega) x] with y hy
      have hp : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      unfold qk
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      have e : ‖y - x‖ ^ (2 - n) = (‖y - x‖ ^ 2) ^ ((2 - n) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; congr 1; push_cast; ring
      rw [e]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [sq_nonneg ε]) (by linarith)
    · filter_upwards [ae_ne_pt (by omega) x] with y hy
      have hp : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
      refine Tendsto.const_mul _ ?_
      have e : ‖y - x‖ ^ (2 - n) = (‖y - x‖ ^ 2 + 0 ^ 2) ^ ((2 - n) / 2) := by
        rw [zero_pow two_ne_zero, add_zero, ← Real.rpow_natCast, ← Real.rpow_mul hp.le]
        congr 1; push_cast; ring
      rw [e]
      have c : ContinuousAt (fun ε : ℝ => (‖y - x‖ ^ 2 + ε ^ 2) ^ ((2 - n) / 2)) 0 :=
        ContinuousAt.rpow_const (by fun_prop) (Or.inl (by simp; exact sub_ne_zero.2 hy))
      exact c.tendsto.mono_left nhdsWithin_le_nhds
  have l3 := l1.neg
  have eq : (fun ε : ℝ => -∫ y, W y * (n * (n - 2) * ε ^ 2
      * (‖y - x‖ ^ 2 + ε ^ 2) ^ (-(n + 2) / 2)))
      =ᶠ[𝓝[>] 0] fun ε : ℝ => ∫ y, G y * qk ((2 - n) / 2) (ε ^ 2) x y := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε2 : (0 : ℝ) < ε ^ 2 := pow_pos hε 2
    rw [← h _ hε2, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [lap_newton (by positivity)]; ring
  have := tendsto_nhds_unique (l3.congr' eq) l2
  linarith

/-- Newtonian representation for `C²` functions. -/
theorem newton_rep_C2 (hn : 3 ≤ finrank ℝ V) {W : V → ℝ} (hW : ContDiff ℝ 2 W)
    (hWc : HasCompactSupport W) (x : V) :
    kap V * W x = -∫ y, Δ W y * ‖y - x‖ ^ (2 - (finrank ℝ V : ℝ)) := by
  let b := stdOrthonormalBasis ℝ V
  have h1 : ∀ e, ContDiff ℝ 1 (dd W e) := fun e =>
    (hW.fderiv_right (by norm_num)).clm_apply contDiff_const
  have e : Δ W = fun y => ∑ i, dd (dd W (b i)) (b i) y := funext fun y => lap_eq b hW.contDiffAt
  refine newton_rep hn hW.continuous hWc ?_ ?_ x fun δ hδ =>
    integral_lap_comm (contDiff_qk hδ x) hW hWc
  · rw [e]; exact continuous_finsetSum _ fun i _ => continuous_dd (h1 _) _
  · have : ∀ y, y ∉ tsupport W → Δ W y = 0 := fun y hy => by
      have : W =ᶠ[𝓝 y] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hy
      rw [(laplacian_congr_nhds this).self_of_nhds]; simp
    exact HasCompactSupport.intro hWc this

end integrals

end CriticalCurvature
end
