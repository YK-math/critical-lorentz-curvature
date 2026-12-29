module

public import CriticalCurvature.Identities
public import CriticalCurvature.Lorentz
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Compactness of families of gauges
-/

@[expose] public section

open MeasureTheory Set Metric Module Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal BoundedContinuousFunction

namespace CriticalCurvature

/-- Nonnegative sublinear functions bounded by `M ‖·‖`. -/
structure Sublin {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (M : ℝ) (G : V → ℝ) :
    Prop where
  homog : ∀ r : ℝ, 0 < r → ∀ x, G (r • x) = r * G x
  add_le : ∀ x y, G (x + y) ≤ G x + G y
  nonneg : ∀ x, 0 ≤ G x
  le : ∀ x, G x ≤ M * ‖x‖

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {M : ℝ} {G : V → ℝ}

theorem Sublin.map_zero (h : Sublin M G) : G 0 = 0 := by
  have := h.homog 2 (by norm_num) 0
  rw [smul_zero] at this; linarith

theorem Sublin.lip (h : Sublin M G) (x y : V) : |G x - G y| ≤ M * ‖x - y‖ := by
  have h1 := h.add_le (x - y) y
  have h2 := h.add_le (y - x) x
  rw [sub_add_cancel] at h1 h2
  have h3 := h.le (x - y)
  have h4 := h.le (y - x)
  rw [norm_sub_rev] at h4
  rw [abs_le]; constructor <;> linarith

theorem Sublin.continuous (h : Sublin M G) : Continuous G := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => h.lip y x) ?_
  have : Continuous fun y : V => M * ‖y - x‖ := by fun_prop
  simpa using this.tendsto x

theorem Sublin.hom (h : Sublin M G) : Homog 1 G := by
  intro r hr x; rw [Real.rpow_one]; exact h.homog r hr x

theorem Sublin.polar (h : Sublin M G) {x : V} (hx : x ≠ 0) : G x = ‖x‖ * G (‖x‖⁻¹ • x) := by
  have hp := norm_pos_iff.2 hx
  rw [← h.homog _ hp, smul_inv_smul₀ hp.ne']

theorem Sublin.convexOn (h : Sublin M G) : ConvexOn ℝ univ G := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  have key : ∀ (c : ℝ) (z : V), 0 ≤ c → G (c • z) = c * G z := by
    intro c z hc
    rcases hc.eq_or_lt with rfl | hc
    · rw [zero_smul, h.map_zero, zero_mul]
    · exact h.homog c hc z
  have := h.add_le (a • x) (b • y)
  rwa [key a x ha, key b y hb] at this

theorem norm_inv_smul {x : V} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

theorem IsGauge.sublin {F : V → ℝ} (h : IsGauge F) (hM : ∀ u : V, ‖u‖ = 1 → F u ≤ M) :
    Sublin M F := by
  refine ⟨h.homog, h.add_le, h.nonneg, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rw [h.map_zero]; simp
  · have hp := norm_pos_iff.2 hx
    have := h.homog ‖x‖ hp (‖x‖⁻¹ • x)
    rw [smul_inv_smul₀ hp.ne'] at this
    rw [this, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _ (norm_inv_smul hx)) hp.le

variable [FiniteDimensional ℝ V]

open Classical in
/-- **Compactness.** -/
theorem gauge_subseq (hM : 0 ≤ M) {F : ℕ → V → ℝ} (hF : ∀ i, Sublin M (F i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : V → ℝ, Sublin M G ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x : V, |F (φ i) x - G x| ≤ ε * ‖x‖) ∧
      ∀ x, Tendsto (fun i => F (φ i) x) atTop (𝓝 (G x)) := by
  let S := sphere (0 : V) 1
  let f : ℕ → (S →ᵇ ℝ) := fun i =>
    BoundedContinuousFunction.mkOfCompact ⟨fun u => F i u, (hF i).continuous.comp continuous_subtypeVal⟩
  let A : Set (S →ᵇ ℝ) := {g | ∀ u v : S, g u ∈ Icc 0 M ∧ dist (g u) (g v) ≤ M * dist u v}
  have hA : IsCompact A := by
    refine BoundedContinuousFunction.arzela_ascoli₂ (Icc 0 M) isCompact_Icc A ?_
      (fun g x hg => (hg x x).1) ?_
    · have : A = ⋂ u : S, ⋂ v : S, {g : S →ᵇ ℝ | g u ∈ Icc 0 M ∧ dist (g u) (g v) ≤ M * dist u v} := by
        ext g; simp [A]
      rw [this]
      refine isClosed_iInter fun u => isClosed_iInter fun v => ?_
      have e1 : Continuous fun g : S →ᵇ ℝ => g u := continuous_eval_const _
      have e2 : Continuous fun g : S →ᵇ ℝ => g v := continuous_eval_const _
      exact (isClosed_Icc.preimage e1).inter (isClosed_le (e1.dist e2) continuous_const)
    · refine (LipschitzWith.uniformEquicontinuous (K := ⟨M, hM⟩) _ fun g => ?_).equicontinuous
      exact LipschitzWith.of_dist_le_mul fun u v => (g.2 u v).2
  have hfA : ∀ i, f i ∈ A := fun i u v => by
    have hu : ‖(u : V)‖ = 1 := by simp
    refine ⟨⟨(hF i).nonneg _, ?_⟩, ?_⟩
    · have := (hF i).le u; rwa [hu, mul_one] at this
    · have := (hF i).lip u v
      rw [Subtype.dist_eq, dist_eq_norm (u : V), Real.dist_eq]; exact this
  obtain ⟨g, _, φ, hφ, hg⟩ := hA.tendsto_subseq hfA
  let G : V → ℝ := fun x => if h : x = 0 then 0 else
    ‖x‖ * g ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_inv_smul h)⟩
  have unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x : V, |F (φ i) x - G x| ≤ ε * ‖x‖ := by
    intro ε hε
    have := (Metric.tendsto_nhds.1 hg) ε hε
    filter_upwards [this] with i hi x
    by_cases hx : x = 0
    · subst hx; simp [G, (hF _).map_zero]
    · simp only [G, hx, dite_false]
      rw [(hF (φ i)).polar hx, ← mul_sub, abs_mul, abs_norm, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact ((BoundedContinuousFunction.dist_coe_le_dist (f := f (φ i)) (g := g)
        ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_inv_smul hx)⟩).trans hi.le)
  have ptw : ∀ x, Tendsto (fun i => F (φ i) x) atTop (𝓝 (G x)) := by
    intro x
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [unif (ε / (‖x‖ + 1)) (by positivity)] with i hi
    rw [Real.dist_eq]
    refine (hi x).trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg x]
  refine ⟨φ, hφ, G, ⟨?_, ?_, ?_, ?_⟩, unif, ptw⟩
  · intro r hr x
    refine tendsto_nhds_unique (ptw (r • x)) ?_
    simp only [(hF _).homog r hr x]
    exact (ptw x).const_mul r
  · exact fun x y => le_of_tendsto_of_tendsto' (ptw (x + y)) ((ptw x).add (ptw y))
      fun i => (hF _).add_le x y
  · exact fun x => ge_of_tendsto' (ptw x) fun i => (hF _).nonneg x
  · exact fun x => le_of_tendsto' (ptw x) fun i => (hF _).le x

/-- A point of the body where the maximum of the support function is attained. -/
theorem Sublin.ge_inner (h : Sublin 1 G) {e : V} (he : ‖e‖ = 1) (h1 : G e = 1) (x : V) :
    ⟪x, e⟫ ≤ G x := by
  have key : ∀ t : ℝ, 0 < t → ⟪x, e⟫ - t * (‖x‖ ^ 2 / 2) ≤ G x := by
    intro t ht
    have a1 := h.add_le (t • x) (e - t • x)
    rw [add_sub_cancel, h1, h.homog t ht] at a1
    have a2 := h.le (e - t • x)
    have a3 : ‖e - t • x‖ ^ 2 = 1 - 2 * t * ⟪x, e⟫ + t ^ 2 * ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, he, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le,
        real_inner_comm]; ring
    have a4 : 2 * ‖e - t • x‖ ≤ 1 + ‖e - t • x‖ ^ 2 := by nlinarith [sq_nonneg (‖e - t • x‖ - 1)]
    have : t * (⟪x, e⟫ - t * (‖x‖ ^ 2 / 2)) ≤ t * G x := by nlinarith
    exact le_of_mul_le_mul_left this ht
  have lim : Tendsto (fun t : ℝ => ⟪x, e⟫ - t * (‖x‖ ^ 2 / 2)) (𝓝[>] 0) (𝓝 (⟪x, e⟫ - 0 * (‖x‖ ^ 2 / 2))) := by
    have : Continuous fun t : ℝ => ⟪x, e⟫ - t * (‖x‖ ^ 2 / 2) := by fun_prop
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [zero_mul, sub_zero] at lim
  exact le_of_tendsto lim (by filter_upwards [self_mem_nhdsWithin] with t ht using key t ht)

variable [MeasurableSpace V] [BorelSpace V]

theorem sInt_pos {H : V → ℝ} (cH : ContinuousOn H {0}ᶜ) (h0 : ∀ x : V, ‖x‖ = 1 → 0 ≤ H x)
    {e : V} (he : ‖e‖ = 1) (hp : 0 < H e) : 0 < sInt H := by
  have h := integral_pos_iff_support_of_nonneg (μ := (volume : Measure V).toSphere)
    (f := fun u : sphere (0 : V) 1 => H u) (fun u => h0 u (by simp)) (sphere_int cH)
  refine h.2 ?_
  exact (sphere_cont cH).isOpen_support.measure_pos _ ⟨⟨e, by simpa using he⟩, hp.ne'⟩

theorem sInt_tendsto {H : ℕ → V → ℝ} {H' : V → ℝ} (cH : ∀ i, ContinuousOn (H i) {0}ᶜ) (B : ℝ)
    (hB : ∀ i, ∀ x : V, ‖x‖ = 1 → |H i x| ≤ B)
    (h : ∀ x : V, ‖x‖ = 1 → Tendsto (fun i => H i x) atTop (𝓝 (H' x))) :
    Tendsto (fun i => sInt (H i)) atTop (𝓝 (sInt H')) :=
  tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun i => (sphere_int (cH i)).aestronglyMeasurable) (integrable_const B)
    (fun i => Eventually.of_forall fun u => hB i u (by simp))
    (Eventually.of_forall fun u => h u (by simp))

/-- `|∫ G| ≤ c` from a bound on the lower integral. -/
theorem abs_sInt_le {H : V → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ u : sphere (0 : V) 1, ENNReal.ofReal |H u| ∂(volume : Measure V).toSphere
      ≤ ENNReal.ofReal c) : |sInt H| ≤ c := by
  have h1 := eNorm_integral_le_lintegral_eNorm (μ := (volume : Measure V).toSphere)
    (fun u : sphere (0 : V) 1 => H u)
  have h2 : ENNReal.ofReal |sInt H| ≤ ENNReal.ofReal c := by
    refine le_trans ?_ h
    simp only [← ofReal_norm] at h1
    exact h1
  exact (ENNReal.ofReal_le_ofReal_iff hc).1 h2

end

end CriticalCurvature
end
