module

public import CriticalCurvature.LimitWeak
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The limit is positive off the origin
-/

@[expose] public section

open MeasureTheory Set Metric Module Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal ContDiff Laplacian Pointwise

namespace CriticalCurvature

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The sphere integral is invariant under linear isometries. -/
theorem sInt_isometry (R : V ≃ₗᵢ[ℝ] V) {G : V → ℝ} (cG : ContinuousOn G {0}ᶜ) :
    sInt (fun x => G (R x)) = sInt G := by
  let T : sphere (0 : V) 1 → sphere (0 : V) 1 := fun u => ⟨R u, by simp⟩
  have cT : Continuous T := (R.continuous.comp continuous_subtypeVal).subtype_mk _
  have hmap : Measure.map T (volume : Measure V).toSphere = (volume : Measure V).toSphere := by
    ext s hs
    rw [Measure.map_apply cT.measurable hs, Measure.toSphere_apply' _ (cT.measurable hs),
      Measure.toSphere_apply' _ hs]
    congr 1
    have : Ioo (0 : ℝ) 1 • ((↑) '' (T ⁻¹' s) : Set V) = R ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s : Set V)) := by
      ext x
      simp only [Set.mem_smul, mem_image, mem_preimage]
      constructor
      · rintro ⟨t, ht, _, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨t, ht, _, ⟨T u, hu, rfl⟩, by simp [T]⟩
      · rintro ⟨t, ht, _, ⟨u, hu, rfl⟩, hx⟩
        refine ⟨t, ht, _, ⟨⟨R.symm u, by simp⟩, ?_, rfl⟩, ?_⟩
        · have : T ⟨R.symm u, by simp⟩ = u := Subtype.ext (by simp [T])
          rw [this]; exact hu
        · apply R.injective; rw [← hx]; simp
    rw [this]
    exact R.measurePreserving.measure_preimage_equiv (f := R.toMeasurableEquiv) _
  have := integral_map (μ := (volume : Measure V).toSphere) cT.measurable.aemeasurable
    (f := fun u : sphere (0 : V) 1 => G u) (sphere_cont cG).aestronglyMeasurable
  rw [hmap] at this
  exact this.symm

omit [MeasurableSpace V] [BorelSpace V] in
/-- The convex hull of a compact set is compact (Carathéodory). -/
theorem isCompact_hull {C : Set V} (hC : IsCompact C) : IsCompact (convexHull ℝ C) := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
  · simp
  let N := finrank ℝ V + 1
  let Φ : (Fin N → ℝ) × (Fin N → V) → V := fun p => ∑ i, p.1 i • p.2 i
  have cΦ : Continuous Φ := by fun_prop
  let S : Set (Fin N → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have cS : IsCompact S := by
    refine (isCompact_Icc (a := (0 : Fin N → ℝ)) (b := 1)).of_isClosed_subset ?_ fun w hw =>
      ⟨hw.1, fun i => (Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)).trans hw.2.le⟩
    have : S = (⋂ i, {w | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} := by ext w; simp [S]
    rw [this]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hK : IsCompact (S ×ˢ (univ.pi fun _ : Fin N => C)) := cS.prod (isCompact_univ_pi fun _ => hC)
  convert hK.image cΦ using 1
  refine Subset.antisymm ?_ ?_
  · rw [convexHull_eq_union]
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨t, ht, hai, hx⟩ := hx
    obtain ⟨w, w0, w1, hw⟩ := Finset.mem_convexHull'.1 hx
    have hcard : Fintype.card t ≤ Fintype.card (Fin N) := by
      rw [Fintype.card_fin]
      exact hai.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
    obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard
    classical
    let W : Fin N → ℝ := Function.extend ι (fun y : t => w y) 0
    let Z : Fin N → V := Function.extend ι (fun y : t => (y : V)) fun _ => c₀
    have Wι : ∀ y : t, W (ι y) = w y := fun y => ι.injective.extend_apply _ _ _
    have Zι : ∀ y : t, Z (ι y) = y := fun y => ι.injective.extend_apply _ _ _
    have Wo : ∀ j, j ∉ Set.range ι → W j = 0 := fun j hj => by
      simp only [W]; rw [Function.extend_apply' _ _ _ (by simpa using hj)]; rfl
    refine ⟨(W, Z), ⟨⟨fun j => ?_, ?_⟩, fun j _ => ?_⟩, ?_⟩
    · by_cases hj : j ∈ Set.range ι
      · obtain ⟨y, rfl⟩ := hj
        show 0 ≤ W (ι y); rw [Wι]; exact w0 y y.2
      · exact (Wo j hj).ge
    · show ∑ j, W j = 1
      rw [← w1, ← Finset.sum_coe_sort t w]
      exact (Fintype.sum_of_injective ι ι.injective _ _ Wo fun y => (Wι y).symm).symm
    · by_cases hj : j ∈ Set.range ι
      · obtain ⟨y, rfl⟩ := hj
        show Z (ι y) ∈ C; rw [Zι]; exact ht y.2
      · show Z j ∈ C
        simp only [Z]; rw [Function.extend_apply' _ _ _ (by simpa using hj)]; exact hc₀
    · show ∑ j, W j • Z j = x
      rw [← hw, ← Finset.sum_coe_sort t fun y => w y • y]
      refine (Fintype.sum_of_injective ι ι.injective _ _ (fun j hj => ?_) fun y => ?_).symm
      · rw [Wo j hj, zero_smul]
      · rw [Wι, Zι]
  · rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
    exact (convex_convexHull ℝ C).sum_mem (fun i _ => hw.1 i) hw.2
      fun i _ => subset_convexHull ℝ C (hz i (mem_univ i))

variable {F : ℕ → V → ℝ} {β E : ℕ → ℝ} {M : ℝ} {H : V → ℝ} {b : ℝ}

/-- The limit is not identically zero. -/
theorem Approx.nonzero (h : Approx F β E M H b) : ∃ y : V, 0 < H y := by
  have hdim := h.dim
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h4 : (4 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hdim
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (finrank ℝ V : ℝ) - 1 := ⟨_, rfl⟩
  have hm0 : 0 < m := by linarith
  by_contra! hcon
  have H0 : ∀ x, H x = 0 := fun x => le_antisymm (hcon x) (h.hH.nonneg x)
  have hM := h.hM
  set S1 := sInt fun _ : V => (1 : ℝ) with hS1
  have S1p : 0 < S1 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact sInt_pos continuousOn_const (fun _ _ => zero_le_one) (norm_inv_smul hv) one_pos
  have key : ∀ i, M⁻¹ * (S1 - E i) ≤ sInt (F i) := fun i => by
    have a1 := sInt_lap (h.supp i).hom (h.supp i).smooth
    rw [← hm] at a1
    have kg : ContinuousOn (fun x => |gdata (β i) (F i) x - 1|) {0}ᶜ :=
      ((cont_gdata (h.supp i)).sub continuousOn_const).abs
    have a2 : sInt (fun x => m * M⁻¹ * (1 - |gdata (β i) (F i) x - 1|)) ≤ sInt (Δ (F i)) := by
      refine sInt_mono (continuousOn_const.mul (continuousOn_const.sub kg))
        (cont_lap (h.supp i).smooth) fun x hx => ?_
      have hx0 := unit_ne_zero hx
      have hp := (h.supp i).pos x hx0
      rw [lap_of_gdata (β := β i) (by omega) (h.supp i) hx0, ← hm]
      have g0 := gdata_nonneg (β := β i) (by omega) (h.supp i) hx0
      have p1 : M⁻¹ ≤ F i x ^ (-(β i)) := by
        have hle : F i x ≤ M := by simpa [hx] using (h.sub i).le x
        calc M⁻¹ = M ^ (-1 : ℝ) := (Real.rpow_neg_one M).symm
          _ ≤ M ^ (-(β i)) := Real.rpow_le_rpow_of_exponent_le hM (by linarith [(h.hβ i).2])
          _ ≤ _ := Real.rpow_le_rpow_of_nonpos hp hle (by linarith [(h.hβ i).1])
      have g1 : 1 - |gdata (β i) (F i) x - 1| ≤ gdata (β i) (F i) x := by
        linarith [neg_abs_le (gdata (β i) (F i) x - 1)]
      have Mi : 0 ≤ M⁻¹ := by positivity
      calc m * M⁻¹ * (1 - |gdata (β i) (F i) x - 1|) ≤ m * M⁻¹ * gdata (β i) (F i) x := by gcongr
        _ = m * gdata (β i) (F i) x * M⁻¹ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left p1 (mul_nonneg hm0.le g0)
    rw [sInt_const_mul, sInt_sub continuousOn_const kg, a1, mul_assoc] at a2
    have a3 := le_of_mul_le_mul_left a2 hm0
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) a3
    have := (abs_le.1 (abs_sInt_le (h.En i) (by simpa only [abs_abs] using h.err i)
      (H := fun x => |gdata (β i) (F i) x - 1|))).2
    linarith
  have t1 : Tendsto (fun i => sInt (F i)) atTop (𝓝 (sInt H)) :=
    sInt_tendsto (fun i => (h.supp i).smooth.continuousOn) M
      (fun i x hx => by
        rw [abs_of_nonneg ((h.sub i).nonneg x)]; simpa [hx] using (h.sub i).le x)
      fun x _ => h.pt x
  have t2 : Tendsto (fun i => M⁻¹ * (S1 - E i)) atTop (𝓝 (M⁻¹ * (S1 - 0))) :=
    (h.Et.const_sub S1).const_mul _
  have := le_of_tendsto_of_tendsto' t2 t1 key
  have z : sInt H = 0 := by simp [sInt, H0]
  rw [z, sub_zero] at this
  have : 0 < M⁻¹ * S1 := by positivity
  linarith

/-- Truncated balance condition in the limit. -/
theorem Approx.balance (h : Approx F β E M H b) {e : V} (he : ‖e‖ = 1) {c : ℝ} (hc : 0 < c)
    (hc1 : c ≤ 1) (hs : ∀ x : V, ‖x‖ = 1 → ⟪x, e⟫ ≤ 0 → 2 * c ≤ H x) :
    sInt (fun x => ⟪x, e⟫ * max (H x) c ^ (-b)) ≤ 0 := by
  have hdim := h.dim
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h4 : (4 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hdim
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (finrank ℝ V : ℝ) - 1 := ⟨_, rfl⟩
  have hm0 : 0 < m := by linarith
  have ki : ContinuousOn (fun x : V => ⟪x, e⟫) {0}ᶜ :=
    (continuous_id.inner continuous_const).continuousOn
  have mp : ∀ y : ℝ, 0 < max y c := fun y => hc.trans_le (le_max_right _ _)
  have kK : ∀ i, ContinuousOn (fun x => max (F i x) c ^ (-(β i))) {0}ᶜ := fun i =>
    (((h.sub i).continuous.max continuous_const).rpow_const fun x => Or.inl (mp _).ne').continuousOn
  have Kb : ∀ i x, 0 ≤ max (F i x) c ^ (-(β i)) ∧ max (F i x) c ^ (-(β i)) ≤ c⁻¹ := fun i x =>
    ⟨Real.rpow_nonneg (mp _).le _, calc
      max (F i x) c ^ (-(β i)) ≤ c ^ (-(β i)) :=
          Real.rpow_le_rpow_of_nonpos hc (le_max_right _ _) (by linarith [(h.hβ i).1])
      _ ≤ c ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hc hc1 (by linarith [(h.hβ i).2])
      _ = c⁻¹ := Real.rpow_neg_one c⟩
  have ib : ∀ x : V, ‖x‖ = 1 → |⟪x, e⟫| ≤ 1 := fun x hx => by
    simpa [hx, he] using abs_real_inner_le_norm x e
  have t1 : Tendsto (fun i => sInt fun x => ⟪x, e⟫ * max (F i x) c ^ (-(β i))) atTop
      (𝓝 (sInt fun x => ⟪x, e⟫ * max (H x) c ^ (-b))) := by
    refine sInt_tendsto (fun i => ki.mul (kK i)) (1 * c⁻¹) (fun i x hx => ?_) fun x _ => ?_
    · rw [abs_mul, abs_of_nonneg (Kb i x).1]
      exact mul_le_mul (ib x hx) (Kb i x).2 (Kb i x).1 zero_le_one
    · exact (((h.pt x).max tendsto_const_nhds).rpow h.tb.neg (Or.inl (mp _).ne')).const_mul _
  have t2 : Tendsto (fun i => c⁻¹ * E i) atTop (𝓝 0) := by simpa using h.Et.const_mul c⁻¹
  refine le_of_tendsto_of_tendsto t1 t2 ?_
  filter_upwards [h.unif c hc] with i hi
  have a0 := sInt_inner_lap (h.supp i).hom (h.supp i).smooth e
  have kg := cont_gdata (β := β i) (h.supp i)
  have kT : ContinuousOn (fun x => (1 - gdata (β i) (F i) x) * (⟪x, e⟫ * max (F i x) c ^ (-(β i))))
      {0}ᶜ := (continuousOn_const.sub kg).mul (ki.mul (kK i))
  have a1 : sInt (fun x => ⟪x, e⟫ * max (F i x) c ^ (-(β i)))
      ≤ sInt fun x => (1 - gdata (β i) (F i) x) * (⟪x, e⟫ * max (F i x) c ^ (-(β i)))
        + m⁻¹ * (⟪x, e⟫ * Δ (F i) x) := by
    refine sInt_mono (ki.mul (kK i))
      (kT.add (continuousOn_const.mul (ki.mul (cont_lap (h.supp i).smooth)))) fun x hx => ?_
    have hx0 := unit_ne_zero hx
    have g0 := gdata_nonneg (β := β i) (by omega) (h.supp i) hx0
    have hp := (h.supp i).pos x hx0
    have e1 : m⁻¹ * (⟪x, e⟫ * Δ (F i) x) = gdata (β i) (F i) x * (⟪x, e⟫ * F i x ^ (-(β i))) := by
      rw [lap_of_gdata (β := β i) (by omega) (h.supp i) hx0, ← hm]; field_simp
    rw [e1]
    have k : ⟪x, e⟫ * max (F i x) c ^ (-(β i)) ≤ ⟪x, e⟫ * F i x ^ (-(β i)) := by
      rcases le_total 0 ⟪x, e⟫ with hs0 | hs0
      · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hp (le_max_left _ _)
          (by linarith [(h.hβ i).1])) hs0
      · have h1 := (abs_le.1 (hi x)).1
        rw [hx, mul_one] at h1
        rw [max_eq_left (by linarith [hs x hx hs0])]
    have := mul_le_mul_of_nonneg_left k g0
    linarith
  have kL : ContinuousOn (fun x => m⁻¹ * (⟪x, e⟫ * Δ (F i) x)) {0}ᶜ :=
    continuousOn_const.mul (ki.mul (cont_lap (h.supp i).smooth))
  rw [sInt_add kT kL, sInt_const_mul,
    a0, mul_zero, add_zero] at a1
  refine a1.trans ((le_abs_self _).trans (abs_sInt_le (mul_nonneg (by positivity) (h.En i)) ?_))
  rw [ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ (mul_le_mul_right (h.err i) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun u => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hu : ‖(u : V)‖ = 1 := by simp
  rw [abs_mul, abs_sub_comm, mul_comm, abs_mul, abs_of_nonneg (Kb i u).1]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  calc _ ≤ 1 * c⁻¹ := mul_le_mul (ib u hu) (Kb i u).2 (Kb i u).1 zero_le_one
    _ = c⁻¹ := one_mul _

/-- **The limit is positive off the origin.** -/
theorem Approx.pos (h : Approx F β E M H b) {x : V} (hx : x ≠ 0) : 0 < H x := by
  have hdim := h.dim
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  by_contra hcon
  have hx0 : H x = 0 := le_antisymm (not_lt.1 hcon) (h.hH.nonneg x)
  obtain ⟨y, hy⟩ := h.nonzero
  have hsm : ∀ (t : ℝ) (z : V), 0 ≤ t → H z = 0 → H (t • z) = 0 := fun t z ht hz => by
    rcases ht.eq_or_lt with rfl | ht
    · rw [zero_smul, h.hH.map_zero]
    · rw [h.hH.homog t ht, hz, mul_zero]
  have hadd : ∀ z w : V, H z = 0 → H w = 0 → H (z + w) = 0 := fun z w hz hw =>
    le_antisymm (by have := h.hH.add_le z w; rwa [hz, hw, add_zero] at this) (h.hH.nonneg _)
  -- the zero cone is pointed
  have pointed : ∀ z : V, z ≠ 0 → H z = 0 → H (-z) ≠ 0 := fun z hz h1 h2 => by
    refine h.no_line hy (norm_inv_smul hz) (hsm _ _ (by positivity) h1) ?_
    rw [← smul_neg]; exact hsm _ _ (by positivity) h2
  let C : Set V := {z | H z = 0} ∩ sphere 0 1
  have cC : IsCompact C := (isCompact_sphere (0 : V) 1).inter_left
    (isClosed_eq h.hH.continuous continuous_const)
  have hC : (‖x‖⁻¹ • x) ∈ C := ⟨hsm _ _ (by positivity) hx0, by simpa using norm_inv_smul hx⟩
  have conv : convexHull ℝ C ⊆ {z | H z = 0 ∧ z ≠ 0} := by
    refine convexHull_min (fun z hz => ⟨hz.1, ?_⟩) ?_
    · exact unit_ne_zero (by simpa using hz.2)
    · rintro z ⟨h1, hz⟩ w ⟨h2, hw⟩ s t hs ht hst
      refine ⟨hadd _ _ (hsm _ _ hs h1) (hsm _ _ ht h2), fun h0 => ?_⟩
      rcases hs.eq_or_lt with rfl | hs
      · rw [zero_add] at hst; rw [hst, zero_smul, zero_add, one_smul] at h0; exact hw h0
      · refine pointed z hz h1 ?_
        have : -z = (s⁻¹ * t) • w := by
          rw [mul_smul, eq_neg_of_add_eq_zero_right h0, smul_neg, inv_smul_smul₀ hs.ne']
        rw [this]; exact hsm _ _ (by positivity) h2
  have cH := isCompact_hull cC
  obtain ⟨e, heD, hemin⟩ := exists_norm_eq_iInf_of_complete_convex
    (⟨_, subset_convexHull ℝ C hC⟩ : (convexHull ℝ C).Nonempty) cH.isComplete
    (convex_convexHull ℝ C) 0
  rw [norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ C) heD] at hemin
  obtain ⟨he0, hene⟩ := conv heD
  have hpos : ∀ z ∈ C, 0 < ⟪z, e⟫ := fun z hz => by
    have h1 := hemin z (subset_convexHull ℝ C hz)
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_comm] at h1
    have : 0 < ‖e‖ ^ 2 := by have := norm_pos_iff.2 hene; positivity
    linarith
  obtain ⟨a, ha⟩ : ∃ a : V, a = ‖e‖⁻¹ • e := ⟨_, rfl⟩
  have na : ‖a‖ = 1 := by rw [ha]; exact norm_inv_smul hene
  have Ha : H a = 0 := by rw [ha]; exact hsm _ _ (by positivity) he0
  have hpos' : ∀ z ∈ C, 0 < ⟪z, a⟫ := fun z hz => by
    rw [ha, real_inner_smul_right]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 hene)) (hpos z hz)
  -- lower bound on the opposite hemisphere
  obtain ⟨c, hc, hc1, hcs⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ x : V, ‖x‖ = 1 → ⟪x, a⟫ ≤ 0 → 2 * c ≤ H x := by
    have hK : IsCompact ({x : V | ⟪x, a⟫ ≤ 0} ∩ sphere 0 1) :=
      (isCompact_sphere (0 : V) 1).inter_left
        (isClosed_le (continuous_id.inner continuous_const) continuous_const)
    have hne : ({x : V | ⟪x, a⟫ ≤ 0} ∩ sphere 0 1).Nonempty :=
      ⟨-a, by simp [na], by simp [na]⟩
    obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hne h.hH.continuous.continuousOn
    have p : 0 < H x0 := by
      refine lt_of_le_of_ne (h.hH.nonneg _) fun h0 => ?_
      exact absurd (hpos' x0 ⟨h0.symm, hx0.2⟩) (not_lt.2 hx0.1)
    refine ⟨min (H x0 / 2) 1, by positivity, min_le_right _ _, fun x hx hxa => ?_⟩
    have : H x0 ≤ H x := hmin ⟨hxa, by simpa using hx⟩
    linarith [min_le_left (H x0 / 2) 1]
  have bal := h.balance na hc hc1 hcs
  -- reflection
  let R : V ≃ₗᵢ[ℝ] V := (ℝ ∙ a)ᗮ.reflection
  have hR : ∀ x, R x = x - (2 * ⟪x, a⟫) • a := fun x => by
    rw [show R x = (ℝ ∙ a)ᗮ.reflection x from rfl, Submodule.reflection_orthogonal_apply,
      Submodule.reflection_singleton_apply]
    simp only [na, real_inner_comm a x]
    norm_num [two_smul, mul_smul, smul_sub]
  have Ra : ∀ x, ⟪R x, a⟫ = -⟪x, a⟫ := fun x => by
    rw [hR, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, na]; ring
  let K : V → ℝ := fun x => max (H x) c ^ (-b)
  have mp : ∀ y : ℝ, 0 < max y c := fun y => hc.trans_le (le_max_right _ _)
  have cK : Continuous K := (h.hH.continuous.max continuous_const).rpow_const
    fun x => Or.inl (mp _).ne'
  have ci : Continuous fun x : V => ⟪x, a⟫ := continuous_id.inner continuous_const
  have r1 := sInt_isometry R (G := fun x => ⟪x, a⟫ * K x) (ci.mul cK).continuousOn
  have kR : Continuous fun x => ⟪x, a⟫ * K (R x) := ci.mul (cK.comp R.continuous)
  have r2 : sInt (fun x => ⟪x, a⟫ * (K x - K (R x))) = 2 * sInt fun x => ⟪x, a⟫ * K x := by
    have : sInt (fun x => ⟪x, a⟫ * (K x - K (R x)))
        = sInt fun x => ⟪x, a⟫ * K x - ⟪x, a⟫ * K (R x) := sInt_congr fun x _ => by ring
    have k1 : ContinuousOn (fun x => ⟪x, a⟫ * K x) {0}ᶜ := (ci.mul cK).continuousOn
    rw [this, sInt_sub k1 kR.continuousOn]
    have : sInt (fun x => ⟪R x, a⟫ * K (R x)) = (-1) * sInt fun x => ⟪x, a⟫ * K (R x) := by
      rw [← sInt_const_mul]; exact sInt_congr fun x _ => by rw [Ra]; ring
    rw [this] at r1; linarith
  have mono : ∀ x, 0 < ⟪x, a⟫ → H x ≤ H (R x) := fun x hx => by
    have h1 := h.hH.add_le (R x) ((2 * ⟪x, a⟫) • a)
    rw [hsm _ _ (by positivity) Ha, add_zero, hR x, sub_add_cancel] at h1
    rwa [hR x]
  have RR : ∀ x, R (R x) = x := fun x => Submodule.reflection_reflection _ x
  have Kmono : ∀ x y, H x ≤ H y → K y ≤ K x := fun x y hxy =>
    Real.rpow_le_rpow_of_nonpos (mp _) (max_le_max_right c hxy) (by linarith [h.hb.1])
  have pos : 0 < sInt fun x => ⟪x, a⟫ * (K x - K (R x)) := by
    refine sInt_pos (ci.mul (cK.sub (cK.comp R.continuous))).continuousOn (fun x _ => ?_) na ?_
    · rcases lt_trichotomy ⟪x, a⟫ 0 with h0 | h0 | h0
      · have := mono (R x) (by rw [Ra]; linarith)
        rw [RR] at this
        exact mul_nonneg_of_nonpos_of_nonpos h0.le (by linarith [Kmono _ _ this])
      · rw [h0, zero_mul]
      · exact mul_nonneg h0.le (by linarith [Kmono _ _ (mono x h0)])
    · rw [real_inner_self_eq_norm_sq, na]
      have h1 : R a = -a := by rw [hR, real_inner_self_eq_norm_sq, na]; norm_num [two_smul]
      have h2 := hcs (-a) (by rwa [norm_neg]) (by
        rw [inner_neg_left, real_inner_self_eq_norm_sq, na]; norm_num)
      have : K (R a) < K a := by
        refine Real.rpow_lt_rpow_of_neg (mp _) ?_ (by linarith [h.hb.1])
        rw [Ha, h1, max_eq_right hc.le]
        exact lt_max_of_lt_left (by linarith)
      linarith
  rw [r2] at pos
  linarith

end CriticalCurvature
end
