module

public import CriticalCurvature.Rigidity

/-!
# Main theorems for the first elementary symmetric function

`F` is the one-homogeneous extension of the support function `h`, and on the unit sphere
`gdata β F u = h(u)^β · tr(∇²h + h I)(u) / m` with `m = dim V - 1`.
-/

@[expose] public section

open MeasureTheory Set Metric Module Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal ContDiff Laplacian

namespace CriticalCurvature

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem Approx.eq_norm {F : ℕ → V → ℝ} {β E : ℕ → ℝ} {M b : ℝ} {H : V → ℝ}
    (h : Approx F β E M H b) {x : V} (hx : x ≠ 0) : H x = ‖x‖ := by
  have := h.dim
  exact rigidity (by omega) h.hb h.suppC2 (by exact_mod_cast h.smooth 4) (fun y hy => h.eqn hy) x hx

/-- Solutions with data close to one are uniformly close to the unit ball. -/
theorem near_one (hn : 4 ≤ finrank ℝ V) {β₀ β₁ A η : ℝ} (hβ₀ : 0 < β₀) (hβ₁ : β₁ < 1)
    (hA : 0 ≤ A) (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ β ∈ Icc β₀ β₁, ∀ F : V → ℝ, SupportC2 F →
      EndpointProp A β F →
      lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
        (fun u => gdata β F u - 1) < ENNReal.ofReal δ → ∀ u : V, ‖u‖ = 1 → |F u - 1| ≤ η := by
  obtain ⟨δ₀, R₀, hδ₀, hR₀, hR⟩ := outer_bound (V := V) hn hβ₀ hβ₁ hA
  by_contra! hcon
  have hk : ∀ k : ℕ, (0 : ℝ) < k + 1 := fun k => by positivity
  choose β hβ F hF hend hN u hu hgt using fun k : ℕ =>
    hcon (min δ₀ (1 / (k + 1))) (lt_min hδ₀ (by have := hk k; positivity))
  let M := max R₀ 1
  have hsub : ∀ k, Sublin M (F k) := fun k => (hF k).isGauge.sublin fun v hv =>
    (hR (β k) (hβ k) (F k) (hF k) (hend k)
      ((hN k).trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))) v hv).trans (le_max_left _ _)
  obtain ⟨b, hb, φ₁, hφ₁, t1⟩ := isCompact_Icc.tendsto_subseq hβ
  obtain ⟨φ₂, hφ₂, H, hH, unif, -⟩ := gauge_subseq (M := M) (zero_le_one.trans (le_max_right _ _))
    (F := fun i => F (φ₁ i)) fun i => hsub _
  let ψ : ℕ → ℕ := fun i => φ₁ (φ₂ i)
  have hψ : StrictMono ψ := hφ₁.comp hφ₂
  set σ := (volume : Measure V).toSphere with hσ
  have h4 : (4 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hn
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (finrank ℝ V : ℝ) - 1 := ⟨_, rfl⟩
  have hm2 : 2 ≤ m := by linarith
  rw [← hm] at hN
  have hexp : 0 ≤ 1 - 2 / m := by rw [sub_nonneg, div_le_one (by linarith)]; exact hm2
  have hfin : (σ univ) ^ (1 - 2 / m) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top _ _)
  let C := ((σ univ) ^ (1 - 2 / m)).toReal
  have t0 : Tendsto (fun k : ℕ => C * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
  have ap : Approx (fun i => F (ψ i)) (fun i => β (ψ i)) (fun i => C * (1 / ((ψ i : ℝ) + 1))) M H b :=
    { dim := hn
      supp := fun i => hF _
      sub := fun i => hsub _
      hM := le_max_right _ _
      hβ := fun i => ⟨hβ₀.trans_le (hβ _).1, (hβ _).2.trans_lt hβ₁⟩
      hb := ⟨hβ₀.trans_le hb.1, hb.2.trans_lt hβ₁⟩
      tb := t1.comp hφ₂.tendsto_atTop
      hH := hH
      unif := unif
      En := fun i => by have := hk (ψ i); positivity
      Et := t0.comp hψ.tendsto_atTop
      err := fun i => by
        have mg : Measurable fun u : sphere (0 : V) 1 => gdata (β (ψ i)) (F (ψ i)) u - 1 :=
          ((sphere_cont (cont_gdata (hF _))).sub continuous_const).measurable
        refine (lintegral_abs_le_lorentzN σ hm2 mg).trans ?_
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
        exact mul_le_mul_right ((hN _).le.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) _ }
  obtain ⟨i, hi⟩ := (unif η hη).exists
  have h1 := hi (u (ψ i))
  have hu0 : u (ψ i) ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; norm_num)
  rw [ap.eq_norm hu0, hu, mul_one] at h1
  exact absurd h1 (not_le.2 (hgt (ψ i)))

/-- Stability for any class satisfying the endpoint estimate with a fixed constant. -/
theorem stability_of_endpoint (hn : 4 ≤ finrank ℝ V) {β₀ β₁ A : ℝ} (hβ₀ : 0 < β₀) (hβ₁ : β₁ < 1)
    (hA : 0 ≤ A) : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ β ∈ Icc β₀ β₁, ∀ F₁ F₂ : V → ℝ,
      SupportC2 F₁ → SupportC2 F₂ → EndpointProp A β F₁ → EndpointProp A β F₂ →
      lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
        (fun u => gdata β F₁ u - 1) < ENNReal.ofReal δ →
      lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
        (fun u => gdata β F₂ u - 1) < ENNReal.ofReal δ →
      ∀ u : V, ‖u‖ = 1 → ENNReal.ofReal |F₁ u - F₂ u| ≤ ENNReal.ofReal C
        * lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
            (fun u => gdata β F₁ u - gdata β F₂ u) := by
  obtain ⟨η, δ, C, hη, hδ, hC, h⟩ := stability_near_one (V := V) hn hβ₀
  obtain ⟨δ', hδ', h'⟩ := near_one (V := V) hn hβ₀ hβ₁ hA hη
  refine ⟨min δ δ', C, lt_min hδ hδ', hC, fun β hβ F₁ F₂ h1 h2 e1 e2 n1 n2 => ?_⟩
  have l1 := ENNReal.ofReal_le_ofReal (min_le_left δ δ')
  have l2 := ENNReal.ofReal_le_ofReal (min_le_right δ δ')
  exact h β hβ.1 (hβ.2.trans hβ₁.le) F₁ F₂ h1 h2 (h' β hβ F₁ h1 e1 (n1.trans_le l2))
    (h' β hβ F₂ h2 e2 (n2.trans_le l2)) (n2.trans_le l1)

omit [MeasurableSpace V] [BorelSpace V] in
theorem projGrad_span (f : V → ℝ) {e : V} (he : ‖e‖ = 1) (u : sphere (0 : V) 1) :
    projGrad f (ℝ ∙ e) u = ⟪(u : V), e⟫ * dd f e u := by
  rw [projGrad, Submodule.starProjection_unit_singleton ℝ he, map_smul, smul_eq_mul,
    real_inner_comm, dd]

/-- Below the critical exponent the endpoint estimate holds without symmetry assumptions. -/
theorem endpointProp_general (hn : 4 ≤ finrank ℝ V) : ∃ A : ℝ, 0 ≤ A ∧ ∀ β : ℝ, 0 ≤ β →
    β ≤ 1 - 2 / ((finrank ℝ V : ℝ) - 1) → ∀ F : V → ℝ, EndpointProp A β F := by
  have h4 : (4 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hn
  have hm : (2 : ℝ) < (finrank ℝ V : ℝ) - 1 := by linarith
  refine ⟨((finrank ℝ V : ℝ) - 1) / 2 * tailConst V ((finrank ℝ V : ℝ) - 1)
    ^ (1 - 2 / ((finrank ℝ V : ℝ) - 1)), ?_, fun β h0 h1 F f hf _ hle e he _ φ hφ => ?_⟩
  rotate_left
  · have hL : (ℝ ∙ e) ≠ ⊤ := fun h => by
      have := finrank_span_singleton (K := ℝ) (v := e) (norm_ne_zero_iff.1 (by rw [he]; norm_num))
      rw [h, finrank_top] at this; omega
    have := fixedProjection_endpoint hm h0 h1 hf.isGauge hle (ℝ ∙ e) hL
      (f := fun u => φ u) (sphere_cont hφ).measurable
    simpa only [projGrad_span f he, abs_mul] using this
  · have := tailConst_pos (V := V) hm
    positivity

/-- With a uniform reflection ratio `F (-u) ≥ χ F u` the endpoint estimate holds for `β ≤ 1`. -/
theorem endpointProp_ratio (hn : 4 ≤ finrank ℝ V) {χ : ℝ} (hχ : 0 < χ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ β : ℝ, β ≤ 1 → ∀ F : V → ℝ, (∀ u : V, ‖u‖ = 1 → χ * F u ≤ F (-u)) → EndpointProp A β F := by
  have h4 : (4 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hn
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (finrank ℝ V : ℝ) - 1 := ⟨_, rfl⟩
  have hm2 : 2 ≤ m := by linarith
  have hexp : 0 ≤ 1 - 2 / m := by rw [sub_nonneg, div_le_one (by linarith)]; exact hm2
  have hfin : ((volume : Measure V).toSphere univ) ^ (1 - 2 / m) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top _ _)
  have hc : 0 < min χ 1 := lt_min hχ one_pos
  refine ⟨(min χ 1)⁻¹ * (((volume : Measure V).toSphere univ) ^ (1 - 2 / m)).toReal,
    mul_nonneg (inv_pos.2 hc).le ENNReal.toReal_nonneg, fun β h1 F hF f hf hR hle e he hfe φ hφ => ?_⟩
  obtain ⟨R, hR, hfR⟩ := hR
  have hs : Sublin 1 f := hf.isGauge.sublin fun u hu => (hle u).trans hu.le
  have := movingProjection hm2 h1 hc hf.isGauge hle (ℝ ∙ e) (fun u => ?_)
    (f := fun u => φ u) (sphere_cont hφ).measurable
  · rw [← hm, ENNReal.ofReal_mul (inv_pos.2 hc).le, ENNReal.ofReal_toReal hfin, mul_assoc]
    simpa only [projGrad_span f he, abs_mul] using this
  · have hu : ‖(u : V)‖ = 1 := by simp
    rw [Submodule.starProjection_unit_singleton ℝ he, norm_smul, he, mul_one, Real.norm_eq_abs,
      real_inner_comm]
    have p1 := hs.ge_inner he hfe u
    have p2 := hs.ge_inner he hfe (-u)
    rw [inner_neg_left] at p2
    have p3 : χ * f (-u) ≤ f u := by
      have := hF (-u) (by rw [norm_neg, hu])
      rw [neg_neg] at this
      rw [hfR, hfR]
      have := mul_le_mul_of_nonneg_left this (inv_pos.2 hR).le
      linarith
    have m1 := min_le_left χ 1
    have m2 := min_le_right χ 1
    rcases le_total 0 ⟪(u : V), e⟫ with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_nonpos h]
      nlinarith [mul_le_mul_of_nonneg_left p2 hχ.le, mul_le_mul_of_nonneg_right m1 (neg_nonneg.2 h)]

theorem compact_subset_Icc {K : Set ℝ} (hK : IsCompact K) {P : ℝ → Prop} (hP : ∀ β ∈ K, P β)
    {d : ℝ} (hd : P d) : ∃ β₀ β₁, P β₀ ∧ P β₁ ∧ K ⊆ Icc β₀ β₁ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨d, d, hd, hd, empty_subset _⟩
  · obtain ⟨a, ha, h1⟩ := hK.exists_isLeast hne
    obtain ⟨b, hb, h2⟩ := hK.exists_isGreatest hne
    exact ⟨a, b, hP a ha, hP b hb, fun x hx => ⟨h1 hx, h2 hx⟩⟩

/-- **Theorem A** (`j = 1`).  Let `m = dim V - 1 > 2` and let `K ⊆ (0, 1 - 2/m]` be compact.
There are `δ, C > 0`, depending only on `V` and `K`, such that two positive `C²` support functions
whose normalized data are `δ`-close to `1` in the critical Lorentz functional satisfy
`‖h₁ - h₂‖_∞ ≤ C N(g₁ - g₂)`.  No symmetry, no a priori closeness and no bound on the data are
assumed. -/
theorem criticalStability (hn : 4 ≤ finrank ℝ V) {K : Set ℝ} (hK : IsCompact K)
    (hK1 : K ⊆ Ioc 0 (1 - 2 / ((finrank ℝ V : ℝ) - 1))) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ β ∈ K, ∀ F₁ F₂ : V → ℝ, SupportC2 F₁ → SupportC2 F₂ →
      lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
        (fun u => gdata β F₁ u - 1) < ENNReal.ofReal δ →
      lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
        (fun u => gdata β F₂ u - 1) < ENNReal.ofReal δ →
      ∀ u : V, ‖u‖ = 1 → ENNReal.ofReal |F₁ u - F₂ u| ≤ ENNReal.ofReal C
        * lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
            (fun u => gdata β F₁ u - gdata β F₂ u) := by
  have h4 : (4 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hn
  have hm : (2 : ℝ) < (finrank ℝ V : ℝ) - 1 := by linarith
  have h2 : 2 / ((finrank ℝ V : ℝ) - 1) < 1 := (div_lt_one (by linarith)).2 hm
  have h3 : 0 < 2 / ((finrank ℝ V : ℝ) - 1) := by positivity
  obtain ⟨β₀, β₁, h0, h1, hs⟩ := compact_subset_Icc hK (P := fun β => β ∈ Ioc 0 _) hK1
    (right_mem_Ioc.2 (sub_pos.2 h2))
  obtain ⟨A, hA, hE⟩ := endpointProp_general (V := V) hn
  obtain ⟨δ, C, hδ, hC, h⟩ := stability_of_endpoint (V := V) hn h0.1
    (by linarith [h1.2] : β₁ < 1) hA
  exact ⟨δ, C, hδ, hC, fun β hβ F₁ F₂ f1 f2 => h β (hs hβ) F₁ F₂ f1 f2
    (hE β (hK1 hβ).1.le (hK1 hβ).2 F₁) (hE β (hK1 hβ).1.le (hK1 hβ).2 F₂)⟩

/-- **Theorem B** (`j = 1`).  For compact `K ⊆ (0, 1)` the same conclusion holds for pairs of
support functions sharing a fixed reflection ratio `h (-u) ≥ χ h u`; then `δ` and `C` depend
on `χ` as well. -/
theorem criticalStability_ratio (hn : 4 ≤ finrank ℝ V) {K : Set ℝ} (hK : IsCompact K)
    (hK1 : K ⊆ Ioo 0 1) {χ : ℝ} (hχ : 0 < χ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ β ∈ K, ∀ F₁ F₂ : V → ℝ, SupportC2 F₁ → SupportC2 F₂ →
      (∀ u : V, ‖u‖ = 1 → χ * F₁ u ≤ F₁ (-u)) → (∀ u : V, ‖u‖ = 1 → χ * F₂ u ≤ F₂ (-u)) →
      lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
        (fun u => gdata β F₁ u - 1) < ENNReal.ofReal δ →
      lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
        (fun u => gdata β F₂ u - 1) < ENNReal.ofReal δ →
      ∀ u : V, ‖u‖ = 1 → ENNReal.ofReal |F₁ u - F₂ u| ≤ ENNReal.ofReal C
        * lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
            (fun u => gdata β F₁ u - gdata β F₂ u) := by
  obtain ⟨β₀, β₁, h0, h1, hs⟩ := compact_subset_Icc hK (P := fun β => β ∈ Ioo 0 1) hK1
    (d := 1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨A, hA, hE⟩ := endpointProp_ratio (V := V) hn hχ
  obtain ⟨δ, C, hδ, hC, h⟩ := stability_of_endpoint (V := V) hn h0.1 h1.2 hA
  exact ⟨δ, C, hδ, hC, fun β hβ F₁ F₂ f1 f2 r1 r2 => h β (hs hβ) F₁ F₂ f1 f2
    (hE β (hK1 hβ).2.le F₁ r1) (hE β (hK1 hβ).2.le F₂ r2)⟩

/-- A vanishing right-hand side forces equality of the bodies. -/
theorem eq_of_stability (hn : 4 ≤ finrank ℝ V) {β C : ℝ} {F₁ F₂ : V → ℝ} (h1 : SupportC2 F₁)
    (h2 : SupportC2 F₂) (hg : ∀ u : V, ‖u‖ = 1 → gdata β F₁ u = gdata β F₂ u)
    (h : ∀ u : V, ‖u‖ = 1 → ENNReal.ofReal |F₁ u - F₂ u| ≤ ENNReal.ofReal C
        * lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
            (fun u => gdata β F₁ u - gdata β F₂ u)) : F₁ = F₂ := by
  have h4 : (4 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hn
  have z : lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
      (fun u => gdata β F₁ u - gdata β F₂ u) = 0 := by
    have := lorentzN_const_mul (volume : Measure V).toSphere (m := (finrank ℝ V : ℝ) - 1)
      (by linarith) 0 (fun _ => (0 : ℝ))
    simp only [zero_mul, abs_zero, ENNReal.ofReal_zero] at this
    rw [← this]
    congr 1
    exact funext fun u => sub_eq_zero.2 (hg u (by simp))
  funext x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [h1.isGauge.map_zero, h2.isGauge.map_zero]
  · have hp := norm_pos_iff.2 hx
    have n1 : ‖‖x‖⁻¹ • x‖ = 1 := norm_inv_smul hx
    have := h _ n1
    rw [z, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    have e := sub_eq_zero.1 (abs_nonpos_iff.1 this)
    rw [h1.homog _ (inv_pos.2 hp), h2.homog _ (inv_pos.2 hp)] at e
    exact mul_left_cancel₀ (inv_pos.2 hp).ne' e

/-- **Uniqueness A.** Below the critical exponent, data close to `1` in the critical Lorentz
functional have at most one solution. -/
theorem uniqueness (hn : 4 ≤ finrank ℝ V) {K : Set ℝ} (hK : IsCompact K)
    (hK1 : K ⊆ Ioc 0 (1 - 2 / ((finrank ℝ V : ℝ) - 1))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β ∈ K, ∀ F₁ F₂ : V → ℝ, SupportC2 F₁ → SupportC2 F₂ →
      (∀ u : V, ‖u‖ = 1 → gdata β F₁ u = gdata β F₂ u) →
      lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
        (fun u => gdata β F₁ u - 1) < ENNReal.ofReal δ → F₁ = F₂ := by
  obtain ⟨δ, C, hδ, -, h⟩ := criticalStability (V := V) hn hK hK1
  refine ⟨δ, hδ, fun β hβ F₁ F₂ h1 h2 hg hN => eq_of_stability hn h1 h2 hg
    (h β hβ F₁ F₂ h1 h2 hN ?_)⟩
  have : (fun u : sphere (0 : V) 1 => gdata β F₂ u - 1) =
      fun u : sphere (0 : V) 1 => gdata β F₁ u - 1 :=
    funext fun u => by rw [hg u (by simp)]
  rwa [this]

/-- **Uniqueness B.** For all exponents in a compact subset of `(0, 1)`, data close to `1` have
at most one solution in the class with a fixed reflection ratio. -/
theorem uniqueness_ratio (hn : 4 ≤ finrank ℝ V) {K : Set ℝ} (hK : IsCompact K)
    (hK1 : K ⊆ Ioo 0 1) {χ : ℝ} (hχ : 0 < χ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β ∈ K, ∀ F₁ F₂ : V → ℝ, SupportC2 F₁ → SupportC2 F₂ →
      (∀ u : V, ‖u‖ = 1 → χ * F₁ u ≤ F₁ (-u)) → (∀ u : V, ‖u‖ = 1 → χ * F₂ u ≤ F₂ (-u)) →
      (∀ u : V, ‖u‖ = 1 → gdata β F₁ u = gdata β F₂ u) →
      lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
        (fun u => gdata β F₁ u - 1) < ENNReal.ofReal δ → F₁ = F₂ := by
  obtain ⟨δ, C, hδ, -, h⟩ := criticalStability_ratio (V := V) hn hK hK1 hχ
  refine ⟨δ, hδ, fun β hβ F₁ F₂ h1 h2 r1 r2 hg hN => eq_of_stability hn h1 h2 hg
    (h β hβ F₁ F₂ h1 h2 r1 r2 hN ?_)⟩
  have : (fun u : sphere (0 : V) 1 => gdata β F₂ u - 1) =
      fun u : sphere (0 : V) 1 => gdata β F₁ u - 1 :=
    funext fun u => by rw [hg u (by simp)]
  rwa [this]

end CriticalCurvature
end
