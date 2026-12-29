module

public import CriticalCurvature.Compactness
public import CriticalCurvature.Endpoint
public import CriticalCurvature.Stability
public import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Upper bound for the outer radius

If the data are close to `1` in the critical Lorentz functional, the support functions are bounded.
-/

@[expose] public section

open MeasureTheory Set Metric Module Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal ContDiff Laplacian

namespace CriticalCurvature

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem SupportC2.smul {F : V → ℝ} (h : SupportC2 F) {c : ℝ} (hc : 0 < c) :
    SupportC2 fun x => c * F x := by
  refine ⟨?_, ?_, fun x hx => mul_pos hc (h.pos x hx), contDiffOn_const.mul h.smooth⟩
  · simpa using h.convex.smul hc.le
  · intro r hr x; rw [h.homog r hr x]; ring

theorem lap_smul {F : V → ℝ} (h : ContDiffOn ℝ 2 F {0}ᶜ) (c : ℝ) {x : V} (hx : x ≠ 0) :
    Δ (fun x => c * F x) x = c * Δ F x := by
  exact laplacian_smul c (cdOn_at h hx)

theorem lap_nonneg {F : V → ℝ} (h : SupportC2 F) {x : V} (hx : x ≠ 0) : 0 ≤ Δ F x := by
  rw [lap_eq (stdOrthonormalBasis ℝ V) (cdOn_at h.smooth hx)]
  exact Finset.sum_nonneg fun i _ => hess_nonneg h.convex h.smooth hx _

theorem unit_ne_zero {x : V} (hx : ‖x‖ = 1) : x ≠ 0 := by
  rintro rfl; simp at hx

theorem gdata_nonneg (hn : 2 ≤ finrank ℝ V) {β : ℝ} {F : V → ℝ} (h : SupportC2 F) {x : V}
    (hx : x ≠ 0) : 0 ≤ gdata β F x := by
  have : (2 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hn
  unfold gdata
  exact div_nonneg (mul_nonneg (Real.rpow_nonneg (h.pos x hx).le _) (lap_nonneg h hx)) (by linarith)

/-- The normalized equation. -/
theorem lap_normalized (hn : 2 ≤ finrank ℝ V) {β R : ℝ} {F : V → ℝ} (h : SupportC2 F) (hR : 0 < R)
    {x : V} (hx : x ≠ 0) :
    Δ (fun x => R⁻¹ * F x) x = ((finrank ℝ V : ℝ) - 1) * R ^ (-(1 + β)) * gdata β F x
      * (R⁻¹ * F x) ^ (-β) := by
  have h2 : (2 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hn
  have hm : (finrank ℝ V : ℝ) - 1 ≠ 0 := by linarith
  have hF := h.pos x hx
  rw [lap_smul h.smooth _ hx, Real.mul_rpow (by positivity) hF.le, Real.inv_rpow hR.le,
    Real.rpow_neg hR.le β, inv_inv, gdata]
  have e1 : F x ^ β * F x ^ (-β) = 1 := by rw [← Real.rpow_add hF]; simp
  have e2 : R ^ (-(1 + β)) * R ^ β = R⁻¹ := by
    rw [← Real.rpow_add hR, ← Real.rpow_neg_one]; congr 1; ring
  field_simp
  calc _ = (R ^ (-(1 + β)) * R ^ β * R) * (F x ^ β * F x ^ (-β)) * Δ F x := by
        rw [e1, e2, inv_mul_cancel₀ hR.ne']; ring
    _ = _ := by ring

/-- The comparison function `√(⟪x,e⟫² + ⟪x,e'⟫² + ε²‖x‖²)`. -/
theorem comparison {e e' : V} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) (hee : ⟪e, e'⟫ = 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ q : V → ℝ, Homog 1 q ∧ ContDiffOn ℝ 2 q {0}ᶜ ∧
      (∀ x : V, ‖x‖ = 1 → q x ≤ |⟪x, e⟫| + |⟪x, e'⟫| + ε) ∧
      ∀ x : V, ‖x‖ = 1 → (1 + ε)⁻¹ ≤ Δ q x := by
  let Q : V → ℝ := fun x => ⟪x, e⟫ * ⟪x, e⟫ + ⟪x, e'⟫ * ⟪x, e'⟫ + ε ^ 2 * ‖x‖ ^ 2
  have hQ : ∀ x : V, x ≠ 0 → 0 < Q x := fun x hx => by
    have := norm_pos_iff.2 hx
    simp only [Q]; have h1 := mul_self_nonneg ⟪x, e⟫; have h2 := mul_self_nonneg ⟪x, e'⟫
    have : 0 < ε ^ 2 * ‖x‖ ^ 2 := by positivity
    linarith
  have cQ : ContDiff ℝ 2 Q := by
    have a : ∀ z : V, ContDiff ℝ 2 fun x : V => ⟪x, z⟫ := fun z => contDiff_id.inner ℝ contDiff_const
    exact (((a e).mul (a e)).add ((a e').mul (a e'))).add
      (contDiff_const.mul (contDiff_id.norm_sq ℝ))
  refine ⟨fun x => √(Q x), ?_, ?_, ?_, ?_⟩
  · intro r hr x
    have : Q (r • x) = r ^ 2 * Q x := by
      simp only [Q, real_inner_smul_left, norm_smul, Real.norm_of_nonneg hr.le]; ring
    simp only [this]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le, Real.rpow_one]
  · exact fun x hx => (cQ.contDiffAt.sqrt (hQ x hx).ne').contDiffWithinAt
  · intro x hx
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    simp only [Q, hx]
    have h1 := abs_nonneg ⟪x, e⟫
    have h2 := abs_nonneg ⟪x, e'⟫
    rw [← abs_mul_abs_self ⟪x, e⟫, ← abs_mul_abs_self ⟪x, e'⟫]
    nlinarith [mul_nonneg h1 h2, mul_nonneg h1 hε.le, mul_nonneg h2 hε.le]
  · intro x hx
    have hx0 := unit_ne_zero hx
    let b := stdOrthonormalBasis ℝ V
    rw [lap_eq b (cQ.contDiffAt.sqrt (hQ x hx0).ne')]
    let P : V → V → ℝ := fun a x => ⟪x, e⟫ * ⟪a, e⟫ + ⟪x, e'⟫ * ⟪a, e'⟫ + ε ^ 2 * ⟪x, a⟫
    have d1 : ∀ z : V, z ≠ 0 → ∀ a, HasDD (fun x => √(Q x)) a z (P a z * (√(Q z))⁻¹) := by
      intro z hz a
      have hs := Real.sqrt_pos.2 (hQ z hz)
      have h0 : HasDD Q a z (2 * P a z) := by
        refine ((((HasDD.inner e a z).mul (HasDD.inner e a z)).add
          ((HasDD.inner e' a z).mul (HasDD.inner e' a z))).add
            ((HasDD.normsq a z).cmul (ε ^ 2))).congr ?_
        simp only [P]; ring
      refine (HasDD.comp (f := Q) (Real.hasDerivAt_sqrt (hQ z hz).ne') h0).congr ?_
      field_simp
    have hs := Real.sqrt_pos.2 (hQ x hx0)
    set S := √(Q x) with hS
    have hS2 : S ^ 2 = Q x := Real.sq_sqrt (hQ x hx0).le
    have d2 : ∀ a, dd (dd (fun x => √(Q x)) a) a x = P a a * S⁻¹ - P a x * P a x * S⁻¹ ^ 3 := by
      intro a
      have ev : dd (fun x => √(Q x)) a =ᶠ[𝓝 x] fun z => P a z * (√(Q z))⁻¹ := by
        filter_upwards [punct_open.mem_nhds hx0] with z hz using (d1 z hz a).eq
      have hP : HasDD (P a) a x (P a a) := by
        refine ((((HasDD.inner e a x).mul (HasDD.const ⟪a, e⟫ a x)).add
          ((HasDD.inner e' a x).mul (HasDD.const ⟪a, e'⟫ a x))).add
            ((HasDD.inner a a x).cmul (ε ^ 2))).congr ?_
        simp only [P]; ring
      have hi := HasDD.comp (f := fun x => √(Q x)) (hasDerivAt_inv hs.ne') (d1 x hx0 a)
      refine ((hP.mul hi).congr_fun ev).eq.trans ?_
      rw [← hS]; field_simp; ring
    rw [Finset.sum_congr rfl fun i _ => d2 (b i), Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul]
    have s1 : ∑ i, P (b i) (b i) = 2 + ε ^ 2 * finrank ℝ V := by
      simp only [P, Finset.sum_add_distrib, ← Finset.mul_sum]
      have a1 : ∀ z : V, ∑ i, ⟪b i, z⟫ * ⟪b i, z⟫ = ‖z‖ ^ 2 := fun z => by
        rw [← sum_inner_sq b]; exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
      rw [a1, a1, he, he']
      simp
      norm_num
    set A := ⟪x, e⟫ * ⟪x, e⟫ + ⟪x, e'⟫ * ⟪x, e'⟫ with hA
    have s2 : ∑ i, P (b i) x * P (b i) x = A + 2 * ε ^ 2 * A + ε ^ 4 := by
      have : ∀ i, P (b i) x = ⟪⟪x, e⟫ • e + ⟪x, e'⟫ • e' + ε ^ 2 • x, b i⟫ := fun i => by
        simp only [P, inner_add_left, real_inner_smul_left]
        rw [real_inner_comm e (b i), real_inner_comm e' (b i)]
      simp only [this]
      rw [sum_inner_sq b, norm_add_sq_real, norm_add_sq_real]
      simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, norm_smul, he, he',
        hx, hee, Real.norm_eq_abs, mul_pow, sq_abs, abs_pow]
      rw [real_inner_comm x e, real_inner_comm x e']
      simp only [hA]; ring
    have hQA : Q x = A + ε ^ 2 := by simp only [Q, hx, hA]; ring
    have hSle : S ≤ 1 + ε := by
      have : A ≤ 1 := by
        have h0 := norm_sub_sq_real x (⟪x, e⟫ • e + ⟪x, e'⟫ • e')
        have h1 : ‖⟪x, e⟫ • e + ⟪x, e'⟫ • e'‖ ^ 2 = A := by
          rw [norm_add_sq_real]
          simp only [real_inner_smul_left, real_inner_smul_right, norm_smul, he, he', hee,
            Real.norm_eq_abs, mul_pow, sq_abs]
          simp only [hA]; ring
        have h2 : ⟪x, ⟪x, e⟫ • e + ⟪x, e'⟫ • e'⟫ = A := by
          simp only [inner_add_right, real_inner_smul_right]; rfl
        rw [h1, h2, hx] at h0
        nlinarith [sq_nonneg ‖x - (⟪x, e⟫ • e + ⟪x, e'⟫ • e')‖]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [hQA]; nlinarith
    have hA0 : 0 ≤ A := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hn2 : (2 : ℝ) ≤ finrank ℝ V := by
      have : LinearIndependent ℝ ![e, e'] := by
        have o : Orthonormal ℝ ![e, e'] := by
          refine ⟨fun i => by fin_cases i <;> simp [he, he'], fun i j hij => ?_⟩
          fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm e e']
        exact o.linearIndependent
      have := this.fintype_card_le_finrank
      simp at this; exact_mod_cast this
    rw [s1, s2]
    have : S⁻¹ ≤ (2 + ε ^ 2 * finrank ℝ V) * S⁻¹ - (A + 2 * ε ^ 2 * A + ε ^ 4) * S⁻¹ ^ 3 := by
      have k : (A + 2 * ε ^ 2 * A + ε ^ 4) ≤ (1 + ε ^ 2 * finrank ℝ V) * S ^ 2 := by
        rw [hS2, hQA]
        have : ε ^ 2 * 2 * (A + ε ^ 2) ≤ ε ^ 2 * finrank ℝ V * (A + ε ^ 2) := by gcongr
        nlinarith [sq_nonneg ε, sq_nonneg (ε ^ 2)]
      have k2 : (A + 2 * ε ^ 2 * A + ε ^ 4) * S⁻¹ ^ 3 ≤ (1 + ε ^ 2 * finrank ℝ V) * S⁻¹ := by
        calc _ ≤ (1 + ε ^ 2 * finrank ℝ V) * S ^ 2 * S⁻¹ ^ 3 := by gcongr
          _ = _ := by field_simp
      linarith
    refine le_trans ?_ this
    exact inv_anti₀ hs hSle

end

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem sInt_lap [Nontrivial V] {F : V → ℝ} (hF : Homog 1 F) (cF : ContDiffOn ℝ 2 F {0}ᶜ) :
    sInt (Δ F) = ((finrank ℝ V : ℝ) - 1) * sInt F := by
  let b := stdOrthonormalBasis ℝ V
  have h := sInt_divSum b (q := 0) (H := fun i => dd F (b i))
    (fun i => (hF.dd (b i)).congr_deg (by ring)) (fun i => cdOn_dd cF (by norm_num) (b i))
  rw [add_zero] at h
  have e1 : sInt (Δ F) = sInt fun x => ∑ i, dd (dd F (b i)) (b i) x :=
    sInt_congr fun x hx => lap_eq b (cdOn_at cF (unit_ne_zero hx))
  have e2 : (sInt fun x => ∑ i, ⟪x, b i⟫ * dd F (b i) x) = sInt F := by
    refine sInt_congr fun x hx => ?_
    rw [sum_inner_dd' b F x x, hF.euler (cdOn_diff cF (by simp) (unit_ne_zero hx)), one_mul]
  rw [e1, h, e2]

/-- Quantitative lower bound for the energy of a gauge lying above a two-dimensional gauge. -/
theorem energy_lower [Nontrivial V] {f : V → ℝ} (hf : SupportC2 f) {e e' w : V} (he : ‖e‖ = 1)
    (he' : ‖e'‖ = 1) (hee : ⟪e, e'⟫ = 0) {c ε ε' : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (h : ∀ x : V, ‖x‖ = 1 → ⟪x, w⟫ + c * (|⟪x, e⟫| + |⟪x, e'⟫|) - ε' ≤ f x) :
    (c * (1 + ε)⁻¹ - (c * ε + ε') * ((finrank ℝ V : ℝ) - 1)) * sInt f
      ≤ sInt fun x => f x * Δ f x := by
  obtain ⟨q, hq, cq, qle, qlap⟩ := comparison he he' hee hε
  have kf := hf.smooth.continuousOn
  have kL := cont_lap hf.smooth
  have kq := cq.continuousOn
  have kqL := cont_lap cq
  have ki : ContinuousOn (fun x : V => ⟪x, w⟫) {0}ᶜ :=
    (continuous_id.inner continuous_const).continuousOn
  have k1 : ContinuousOn (fun x => ⟪x, w⟫ * Δ f x) {0}ᶜ := ki.mul kL
  have k2 : ContinuousOn (fun x => c * (q x * Δ f x)) {0}ᶜ := continuousOn_const.mul (kq.mul kL)
  have k3 : ContinuousOn (fun x => (c * ε + ε') * Δ f x) {0}ᶜ := continuousOn_const.mul kL
  have a1 : sInt (fun x => (⟪x, w⟫ * Δ f x + c * (q x * Δ f x)) - (c * ε + ε') * Δ f x)
      ≤ sInt fun x => f x * Δ f x := by
    refine sInt_mono ((k1.add k2).sub k3) (kf.mul kL) fun x hx => ?_
    have := lap_nonneg hf (unit_ne_zero hx)
    have h1 := h x hx
    have h2 := mul_le_mul_of_nonneg_left (qle x hx) hc.le
    have : (⟪x, w⟫ + c * q x - (c * ε + ε')) * Δ f x ≤ f x * Δ f x :=
      mul_le_mul_of_nonneg_right (by linarith) this
    linarith
  have a2 : (1 + ε)⁻¹ * sInt f ≤ sInt fun x => q x * Δ f x := by
    rw [green_sphere hq hf.hom cq hf.smooth, ← sInt_const_mul]
    refine sInt_mono (continuousOn_const.mul kf) (kf.mul kqL) fun x hx => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (qlap x hx) (hf.pos x (unit_ne_zero hx)).le
  rw [sInt_sub (G := fun x => ⟪x, w⟫ * Δ f x + c * (q x * Δ f x)) (k1.add k2) k3,
    sInt_add k1 k2, sInt_inner_lap hf.hom hf.smooth, sInt_const_mul, sInt_const_mul,
    sInt_lap hf.hom hf.smooth] at a1
  have := mul_le_mul_of_nonneg_left a2 hc.le
  linarith

/-- A nonzero nonnegative sublinear function that is positive orthogonally to `e` lies above a
two-dimensional gauge. -/
theorem planar_minorant {G : V → ℝ} (hG : Sublin 1 G) {e v : V} (he : ‖e‖ = 1) (h1 : G e = 1)
    (hv : ⟪v, e⟫ = 0) (hp : 0 < G v) : ∃ e' w : V, ∃ c : ℝ, 0 < c ∧ ‖e'‖ = 1 ∧ ⟪e, e'⟫ = 0 ∧
      ∀ x, ⟪x, w⟫ + c * (|⟪x, e⟫| + |⟪x, e'⟫|) ≤ G x := by
  have hv0 : v ≠ 0 := by rintro rfl; rw [hG.map_zero] at hp; exact lt_irrefl _ hp
  have H : ∀ c : ℝ, c • v = 0 → (RingHom.id ℝ) c • G v = 0 := fun c hc => by
    rcases smul_eq_zero.1 hc with h | h
    · simp [h]
    · exact absurd h hv0
  obtain ⟨g, g1, g2⟩ := exists_extension_of_le_sublinear (LinearPMap.mkSpanSingleton' v (G v) H) G
    hG.homog hG.add_le (by
      rintro ⟨y, hy⟩
      have hy' := hy
      rw [LinearPMap.domain_mkSpanSingleton, Submodule.mem_span_singleton] at hy'
      obtain ⟨t, rfl⟩ := hy'
      rw [LinearPMap.mkSpanSingleton'_apply]
      simp only [RingHom.id_apply, smul_eq_mul]
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · exact (mul_nonpos_of_nonpos_of_nonneg ht.le hp.le).trans (hG.nonneg _)
      · simp [hG.map_zero]
      · exact (hG.homog t ht v).ge)
  have gv : g v = G v := by
    have hm : v ∈ (LinearPMap.mkSpanSingleton' v (G v) H).domain := by
      rw [LinearPMap.domain_mkSpanSingleton]; exact Submodule.mem_span_singleton_self v
    rw [← LinearPMap.mkSpanSingleton'_apply_self v (G v) H hm]
    exact g1 ⟨v, hm⟩
  let ζ : V := (InnerProductSpace.toDual ℝ V).symm (LinearMap.toContinuousLinearMap g)
  have hζ : ∀ x, ⟪x, ζ⟫ = g x := fun x => by
    rw [real_inner_comm]
    simp [ζ, InnerProductSpace.toDual_symm_apply]
  set α := ⟪ζ, e⟫ with hα
  set ζ' : V := ζ - α • e with hζ'
  have hz0 : ζ' ≠ 0 := by
    intro h0
    have : ⟪v, ζ'⟫ = G v := by
      rw [hζ', inner_sub_right, real_inner_smul_right, hv, hζ, gv]; ring
    rw [h0, inner_zero_right] at this; linarith
  set γ := ‖ζ'‖ with hγ
  have hγ0 : 0 < γ := norm_pos_iff.2 hz0
  have hK : 0 < 1 + (1 + |α|) / γ := by positivity
  refine ⟨γ⁻¹ • ζ', (1 / 3 : ℝ) • (e + ζ), (6 * (1 + (1 + |α|) / γ))⁻¹, by positivity,
    norm_inv_smul hz0, ?_, fun x => ?_⟩
  · rw [real_inner_smul_right, hζ', inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he, real_inner_comm ζ e, ← hα]; ring
  · set a := ⟪x, e⟫
    set b := ⟪x, ζ⟫ with hb
    have hx' : ⟪x, γ⁻¹ • ζ'⟫ = γ⁻¹ * (b - α * a) := by
      rw [real_inner_smul_right, hζ', inner_sub_right, real_inner_smul_right]
    have ha : a ≤ G x := hG.ge_inner he h1 x
    have hb' : b ≤ G x := by rw [hb, hζ]; exact g2 x
    have h0 := hG.nonneg x
    have k1 : |γ⁻¹ * (b - α * a)| ≤ (1 + |α|) / γ * (|a| + |b|) := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hγ0), div_mul_eq_mul_div, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hγ0).le
      calc |b - α * a| ≤ |b| + |α| * |a| := by rw [← abs_mul]; exact abs_sub b _
        _ ≤ _ := by nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg α,
              mul_nonneg (abs_nonneg α) (abs_nonneg b)]
    have k2 : (6 * (1 + (1 + |α|) / γ))⁻¹ * (|a| + |⟪x, γ⁻¹ • ζ'⟫|) ≤ (|a| + |b|) / 6 := by
      rw [hx', inv_mul_le_iff₀ (by positivity)]
      have := abs_nonneg b
      linarith
    have k3 : ⟪x, (1 / 3 : ℝ) • (e + ζ)⟫ = (a + b) / 3 := by
      rw [real_inner_smul_right, inner_add_right]; ring
    rw [k3]
    rcases abs_cases a with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;> rcases abs_cases b with ⟨u3, u4⟩ | ⟨u3, u4⟩ <;>
      rw [u1, u3] at k2 <;> rw [u1] <;> linarith

/-- If the energies tend to zero, the limit vanishes orthogonally to `e`. -/
theorem limit_flat [Nontrivial V] {f : ℕ → V → ℝ} (hf : ∀ i, SupportC2 (f i)) {G : V → ℝ}
    (hG : Sublin 1 G) (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x : V, |f i x - G x| ≤ ε * ‖x‖)
    (hI : Tendsto (fun i => sInt (f i)) atTop (𝓝 (sInt G)))
    (hE : Tendsto (fun i => sInt fun x => f i x * Δ (f i) x) atTop (𝓝 0))
    {e v : V} (he : ‖e‖ = 1) (h1 : G e = 1) (hv : ⟪v, e⟫ = 0) : G v = 0 := by
  by_contra hne
  have hp : 0 < G v := lt_of_le_of_ne (hG.nonneg v) (Ne.symm hne)
  obtain ⟨e', w, c, hc, he', hee, hw⟩ := planar_minorant hG he h1 hv hp
  have hn : (1 : ℝ) ≤ finrank ℝ V := by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := V))
  obtain ⟨n, hn'⟩ : ∃ n : ℝ, n = (finrank ℝ V : ℝ) := ⟨_, rfl⟩
  rw [← hn'] at hn
  have hε : 0 < 1 / (8 * n) := by positivity
  have hS := sInt_pos hG.continuous.continuousOn (fun x _ => hG.nonneg x) he (by rw [h1]; norm_num)
  have ev : ∀ᶠ i in atTop, c / 2 * sInt (f i) ≤ sInt fun x => f i x * Δ (f i) x := by
    filter_upwards [hu (c * (1 / (8 * n))) (by positivity)] with i hi
    refine le_trans ?_ (energy_lower (hf i) (w := w) (ε' := c * (1 / (8 * n))) he he' hee hc hε
      fun x hx => ?_)
    · refine mul_le_mul_of_nonneg_right ?_
        (sInt_nonneg fun x hx => ((hf i).pos x (unit_ne_zero hx)).le)
      rw [← hn']
      have t1 : (8 / 9 : ℝ) ≤ (1 + 1 / (8 * n))⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) (by positivity)]
        have : 1 / (8 * n) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        norm_num at this ⊢; linarith
      have t2 : (1 / (8 * n)) * (n - 1) ≤ 1 / 8 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
      have : (1 / 2 : ℝ) ≤ (1 + 1 / (8 * n))⁻¹ - 2 * ((1 / (8 * n)) * (n - 1)) := by linarith
      have := mul_le_mul_of_nonneg_left this hc.le
      linarith
    · have := (abs_le.1 (hi x)).1
      rw [hx, mul_one] at this
      linarith [hw x]
  have := le_of_tendsto_of_tendsto (hI.const_mul (c / 2)) hE ev
  have : 0 < c / 2 * sInt G := by positivity
  linarith

/-- The rank-one estimate for a normalized solution. -/
theorem moment_ineq [Nontrivial V] {f g : V → ℝ} (hf : SupportC2 f) (h1 : ∀ x, f x ≤ ‖x‖) {e : V}
    (he : ‖e‖ = 1) {β K A E : ℝ} (hβ : β < 1) (hK : 0 < K) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (cg : ContinuousOn g {0}ᶜ)
    (eq : ∀ x : V, ‖x‖ = 1 → Δ f x = K * g x * f x ^ (-β))
    (eA : ∫⁻ u : sphere (0 : V) 1, ENNReal.ofReal
      (|g u - 1| * (|⟪(u : V), e⟫ * dd f e u| * f u ^ (-β))) ∂(volume : Measure V).toSphere
        ≤ ENNReal.ofReal A)
    (eE : ∫⁻ u : sphere (0 : V) 1, ENNReal.ofReal |g u - 1| ∂(volume : Measure V).toSphere
        ≤ ENNReal.ofReal E) :
    2 * ((finrank ℝ V + (1 - β)) * sInt (fun x => ⟪x, e⟫ ^ 2 * f x ^ (1 - β))
      - sInt fun x => f x ^ (1 - β)) ≤ (1 - β) * sInt (fun x => f x ^ (1 - β))
        + (1 - β) * (2 * A + E) := by
  have hp : 0 < 1 - β := by linarith
  have hpos : ∀ x : V, x ≠ 0 → 0 < f x := hf.pos
  have kf := hf.smooth.continuousOn
  have kr : ∀ q : ℝ, ContinuousOn (fun x => f x ^ q) {0}ᶜ := fun q =>
    kf.rpow_const fun x hx => Or.inl (hpos x hx).ne'
  have kd := cont_dd (hf.smooth.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)) e
  have ki : ContinuousOn (fun x : V => ⟪x, e⟫) {0}ᶜ :=
    (continuous_id.inner continuous_const).continuousOn
  have kg1 : ContinuousOn (fun x => g x - 1) {0}ᶜ := cg.sub continuousOn_const
  let T : V → ℝ := fun x => ⟪x, e⟫ * dd f e x * f x ^ (-β)
  have kT : ContinuousOn T {0}ᶜ := (ki.mul kd).mul (kr _)
  have kgT : ContinuousOn (fun x => (g x - 1) * T x) {0}ᶜ := kg1.mul kT
  have bA : |sInt fun x => (g x - 1) * T x| ≤ A := by
    refine abs_sInt_le hA (le_trans (lintegral_mono fun u => ENNReal.ofReal_le_ofReal ?_) eA)
    simp only [T]
    rw [abs_mul, abs_mul (⟪(u : V), e⟫ * dd f e u),
      abs_of_nonneg (Real.rpow_nonneg (hpos u (sphere_ne_zero u)).le _)]
  have kgp : ContinuousOn (fun x => (g x - 1) * f x ^ (1 - β)) {0}ᶜ := kg1.mul (kr _)
  have bE : |sInt fun x => (g x - 1) * f x ^ (1 - β)| ≤ E := by
    refine abs_sInt_le hE (le_trans (lintegral_mono fun u => ENNReal.ofReal_le_ofReal ?_) eE)
    have h0 := hpos u (sphere_ne_zero u)
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg h0.le _)]
    refine mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one h0.le ?_ hp.le)
    simpa using h1 (u : V)
  have r := rankOne_energy hf he
  have r1 : sInt (fun x => ⟪x, e⟫ * dd f e x * Δ f x) = K * (sInt (fun x => (g x - 1) * T x) + sInt T) := by
    rw [← sInt_add kgT kT, ← sInt_const_mul]
    refine sInt_congr fun x hx => ?_
    rw [eq x hx]; simp only [T]; ring
  have r2 : sInt (fun x => f x * Δ f x)
      = K * (sInt (fun x => (g x - 1) * f x ^ (1 - β)) + sInt fun x => f x ^ (1 - β)) := by
    rw [← sInt_add kgp (kr _), ← sInt_const_mul]
    refine sInt_congr fun x hx => ?_
    have h0 := hpos x (unit_ne_zero hx)
    rw [eq x hx, show 1 - β = 1 + -β by ring, Real.rpow_add h0, Real.rpow_one]; ring
  rw [r1, r2] at r
  have r3 : 2 * (sInt (fun x => (g x - 1) * T x) + sInt T)
      ≤ sInt (fun x => (g x - 1) * f x ^ (1 - β)) + sInt fun x => f x ^ (1 - β) := by
    refine le_of_mul_le_mul_left ?_ hK; linarith
  have pm := power_moment hf.hom hpos (hf.smooth.of_le (by norm_num)) he (1 - β)
  have kT' : ContinuousOn (fun x => (1 - β) * (⟪x, e⟫ * dd f e x * f x ^ (-β))) {0}ᶜ :=
    continuousOn_const.mul kT
  rw [show 1 - β - 1 = -β by ring, sInt_add (kr _) kT', sInt_const_mul] at pm
  rw [← pm]
  have b1 := (abs_le.1 bA).1
  have b2 := (abs_le.1 bE).2
  have : 2 * sInt T ≤ sInt (fun x => f x ^ (1 - β)) + (2 * A + E) := by linarith
  have := mul_le_mul_of_nonneg_left this hp.le
  simp only [T] at this ⊢
  linarith

/-- The endpoint pairing property used in the convergence argument. -/
def EndpointProp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (A β : ℝ) (F : V → ℝ) : Prop :=
  ∀ f : V → ℝ, SupportC2 f → (∃ R : ℝ, 0 < R ∧ ∀ x, f x = R⁻¹ * F x) → (∀ x, f x ≤ ‖x‖) →
    ∀ e : V, ‖e‖ = 1 → f e = 1 → ∀ φ : V → ℝ, ContinuousOn φ {0}ᶜ →
      ∫⁻ u : sphere (0 : V) 1, ENNReal.ofReal
        (|φ u| * (|⟪(u : V), e⟫ * dd f e u| * f u ^ (-β))) ∂(volume : Measure V).toSphere
      ≤ ENNReal.ofReal A * lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
          (fun u => φ u)

theorem sphere_energy_bound [Nontrivial V] {f g : V → ℝ} (hf : SupportC2 f) (h1 : ∀ x, f x ≤ ‖x‖)
    {β K E : ℝ} (hβ : β < 1) (hK : 0 < K) (hE : 0 ≤ E) (cg : ContinuousOn g {0}ᶜ)
    (eq : ∀ x : V, ‖x‖ = 1 → Δ f x = K * g x * f x ^ (-β))
    (eE : ∫⁻ u : sphere (0 : V) 1, ENNReal.ofReal |g u - 1| ∂(volume : Measure V).toSphere
        ≤ ENNReal.ofReal E) :
    sInt (fun x => f x * Δ f x) ≤ K * (E + sInt fun _ : V => (1 : ℝ)) := by
  have hp : 0 < 1 - β := by linarith
  have kg1 : ContinuousOn (fun x => |g x - 1|) {0}ᶜ := (cg.sub continuousOn_const).abs
  have bE : abs (sInt fun x => |g x - 1|) ≤ E := abs_sInt_le hE (by simpa only [abs_abs] using eE)
  have h2 : sInt (fun x => f x * Δ f x) ≤ sInt fun x => K * (|g x - 1| + 1) := by
    refine sInt_mono (hf.smooth.continuousOn.mul (cont_lap hf.smooth))
      (continuousOn_const.mul (kg1.add continuousOn_const)) fun x hx => ?_
    have h0 := hf.pos x (unit_ne_zero hx)
    have e1 : f x * Δ f x = K * (g x * f x ^ (1 - β)) := by
      rw [eq x hx, show 1 - β = 1 + -β by ring, Real.rpow_add h0, Real.rpow_one]; ring
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    have a1 : f x ^ (1 - β) ≤ 1 := Real.rpow_le_one h0.le (by simpa [hx] using h1 x) hp.le
    have a0 := Real.rpow_nonneg h0.le (1 - β)
    have a2 : g x ≤ |g x - 1| + 1 := by linarith [le_abs_self (g x - 1)]
    calc g x * f x ^ (1 - β) ≤ (|g x - 1| + 1) * f x ^ (1 - β) := by gcongr
      _ ≤ _ := mul_le_of_le_one_right (by positivity) a1
  rw [sInt_const_mul, sInt_add kg1 continuousOn_const] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ hK.le)
  linarith [(abs_le.1 bE).2]

theorem flat_contra [Nontrivial V] {G : V → ℝ} (hG : Sublin 1 G) {e : V} (he : ‖e‖ = 1)
    (h1 : G e = 1) (hv : ∀ v : V, ⟪v, e⟫ = 0 → G v = 0) {p : ℝ} (hp : 0 < p)
    (h : 2 * ((finrank ℝ V + p) * sInt (fun x => ⟪x, e⟫ ^ 2 * G x ^ p) - sInt fun x => G x ^ p)
      ≤ p * sInt fun x => G x ^ p) : False := by
  have he' : ‖-e‖ = 1 := by rwa [norm_neg]
  have key : ∀ x, G x ^ p = max ⟪x, e⟫ 0 ^ p + G (-e) ^ p * max ⟪x, -e⟫ 0 ^ p := by
    intro x
    set s := ⟪x, e⟫ with hs
    have hy : ⟪x - s • e, e⟫ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
    have hy' : ⟪-(x - s • e), e⟫ = 0 := by rw [inner_neg_left, hy, neg_zero]
    have a1 := hG.add_le (s • e) (x - s • e)
    have a2 := hG.add_le x (-(x - s • e))
    rw [hv _ hy, add_sub_cancel, add_zero] at a1
    rw [hv _ hy', show x + -(x - s • e) = s • e by abel, add_zero] at a2
    have a3 := le_antisymm a1 a2
    rw [a3, inner_neg_right, ← hs]
    rcases lt_trichotomy s 0 with h0 | h0 | h0
    · have : s • e = (-s) • -e := by simp
      rw [this, hG.homog _ (by linarith), max_eq_right h0.le, max_eq_left (by linarith : 0 ≤ -s),
        Real.zero_rpow hp.ne', Real.mul_rpow (by linarith) (hG.nonneg _)]; ring
    · rw [h0, zero_smul, hG.map_zero]; simp [Real.zero_rpow hp.ne']
    · rw [hG.homog _ h0, h1, max_eq_left h0.le, max_eq_right (by linarith : -s ≤ 0),
        Real.zero_rpow hp.ne']; simp
  have ck : ∀ a : V, Continuous fun x : V => max ⟪x, a⟫ 0 ^ p := fun a =>
    ((continuous_id.inner continuous_const).max continuous_const).rpow_const fun _ => Or.inr hp.le
  have ci : ∀ a : V, Continuous fun x : V => ⟪x, a⟫ ^ 2 * max ⟪x, a⟫ 0 ^ p := fun a =>
    ((continuous_id.inner continuous_const).pow 2).mul (ck a)
  have m1 := half_moment he hp
  have m2 := half_moment he' hp
  have e1 : sInt (fun x => G x ^ p) = sInt (fun x : V => max ⟪x, e⟫ 0 ^ p)
      + G (-e) ^ p * sInt fun x : V => max ⟪x, -e⟫ 0 ^ p := by
    have k2 : ContinuousOn (fun x : V => G (-e) ^ p * max ⟪x, -e⟫ 0 ^ p) {0}ᶜ :=
      (continuous_const.mul (ck _)).continuousOn
    rw [← sInt_const_mul, ← sInt_add (ck e).continuousOn k2]
    exact sInt_congr fun x _ => key x
  have e2 : sInt (fun x => ⟪x, e⟫ ^ 2 * G x ^ p) = sInt (fun x : V => ⟪x, e⟫ ^ 2 * max ⟪x, e⟫ 0 ^ p)
      + G (-e) ^ p * sInt fun x : V => ⟪x, -e⟫ ^ 2 * max ⟪x, -e⟫ 0 ^ p := by
    have k2 : ContinuousOn (fun x : V => G (-e) ^ p * (⟪x, -e⟫ ^ 2 * max ⟪x, -e⟫ 0 ^ p)) {0}ᶜ :=
      (continuous_const.mul (ci _)).continuousOn
    rw [← sInt_const_mul, ← sInt_add (ci e).continuousOn k2]
    refine sInt_congr fun x _ => ?_
    rw [key x, inner_neg_right]; ring
  have cG : Continuous fun x => G x ^ p := hG.continuous.rpow_const fun _ => Or.inr hp.le
  have pos : 0 < sInt fun x => G x ^ p := sInt_pos cG.continuousOn
    (fun x _ => Real.rpow_nonneg (hG.nonneg x) _) he (by rw [h1]; simp)
  have : (finrank ℝ V + p) * sInt (fun x => ⟪x, e⟫ ^ 2 * G x ^ p)
      = (p + 1) * sInt fun x => G x ^ p := by
    rw [e1, e2, mul_add, ← m1, mul_left_comm, ← m2]; ring
  rw [this] at h
  nlinarith

/-- **Uniform upper bound** for solutions whose data are close to `1`. -/
theorem outer_bound (hn : 4 ≤ finrank ℝ V) {β₀ β₁ A : ℝ} (hβ₀ : 0 < β₀) (hβ₁ : β₁ < 1)
    (hA : 0 ≤ A) : ∃ δ R₀ : ℝ, 0 < δ ∧ 0 < R₀ ∧ ∀ β ∈ Icc β₀ β₁, ∀ F : V → ℝ, SupportC2 F →
      EndpointProp A β F →
      lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
        (fun u => gdata β F u - 1) < ENNReal.ofReal δ → ∀ u : V, ‖u‖ = 1 → F u ≤ R₀ := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h4 : (4 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hn
  by_contra! hcon
  have hk : ∀ k : ℕ, (0 : ℝ) < k + 1 := fun k => by positivity
  choose β hβ F hF hend hN u hu hgt using fun k : ℕ =>
    hcon (1 / (k + 1)) (k + 1) (by have := hk k; positivity) (hk k)
  have hmax : ∀ k, ∃ e : V, ‖e‖ = 1 ∧ ∀ x : V, ‖x‖ = 1 → F k x ≤ F k e := by
    intro k
    obtain ⟨e, he, hm⟩ := (isCompact_sphere (0 : V) 1).exists_isMaxOn ⟨u k, by simpa using hu k⟩
      (hF k).isGauge.continuous.continuousOn
    exact ⟨e, by simpa using he, fun x hx => hm (by simpa using hx)⟩
  choose e he hm using hmax
  set R : ℕ → ℝ := fun k => F k (e k) with hR
  have hRk : ∀ k : ℕ, (k : ℝ) + 1 < R k := fun k => (hgt k).trans_le (hm k _ (hu k))
  have hR0 : ∀ k, 0 < R k := fun k => (hk k).trans (hRk k)
  set f : ℕ → V → ℝ := fun k x => (R k)⁻¹ * F k x with hf'
  have hf : ∀ k, SupportC2 (f k) := fun k => (hF k).smul (inv_pos.2 (hR0 k))
  have sF : ∀ k, Sublin 1 (f k) := fun k => (hf k).isGauge.sublin fun x hx => by
    simp only [f]; rw [inv_mul_le_iff₀ (hR0 k), mul_one]; exact hm k x hx
  have fe : ∀ k, f k (e k) = 1 := fun k => inv_mul_cancel₀ (hR0 k).ne'
  have fle : ∀ k x, f k x ≤ ‖x‖ := fun k x => by simpa using (sF k).le x
  -- subsequence
  obtain ⟨φ, hφ, G, hG, hu1, hu2⟩ := gauge_subseq zero_le_one sF
  obtain ⟨e₀, he₀, ψ, hψ, hψe⟩ := (isCompact_sphere (0 : V) 1).tendsto_subseq
    (x := fun i => e (φ i)) (fun i => by simpa using he (φ i))
  obtain ⟨b, hb, χ, hω, hωb⟩ := isCompact_Icc.tendsto_subseq (x := fun i => β (φ (ψ i)))
    (fun i => hβ (φ (ψ i)))
  replace he₀ : ‖e₀‖ = 1 := by simpa using he₀
  set θ : ℕ → ℕ := fun i => φ (ψ (χ i)) with hθ
  have hθm : StrictMono θ := hφ.comp (hψ.comp hω)
  have hθt := hθm.tendsto_atTop
  have hsub : Tendsto (fun i => ψ (χ i)) atTop atTop := (hψ.comp hω).tendsto_atTop
  have hu1' : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x : V, |f (θ i) x - G x| ≤ ε * ‖x‖ :=
    fun ε hε => hsub.eventually (hu1 ε hε)
  have hu2' : ∀ x, Tendsto (fun i => f (θ i) x) atTop (𝓝 (G x)) := fun x => (hu2 x).comp hsub
  have het : Tendsto (fun i => e (θ i)) atTop (𝓝 e₀) := hψe.comp hω.tendsto_atTop
  have hbt : Tendsto (fun i => β (θ i)) atTop (𝓝 b) := hωb
  have Ge : G e₀ = 1 := by
    have t1 : Tendsto (fun i => G (e (θ i))) atTop (𝓝 (G e₀)) :=
      (hG.continuous.tendsto e₀).comp het
    refine tendsto_nhds_unique t1 ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hu1' (ε / 2) (by positivity)] with i hi
    have := hi (e (θ i))
    rw [fe, he, mul_one, abs_sub_comm] at this
    rw [Real.dist_eq]; linarith
  have hb1 : b < 1 := hb.2.trans_lt hβ₁
  -- error terms
  obtain ⟨m, hm'⟩ : ∃ m : ℝ, m = (finrank ℝ V : ℝ) - 1 := ⟨_, rfl⟩
  have hm3 : 3 ≤ m := by linarith
  set σ := (volume : Measure V).toSphere with hσ
  set E0 : ℝ := (σ univ ^ (1 - 2 / m)).toReal with hE0
  have hE0n : 0 ≤ E0 := ENNReal.toReal_nonneg
  have hE0e : σ univ ^ (1 - 2 / m) = ENNReal.ofReal E0 := by
    refine (ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _))).symm
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have cg : ∀ k, ContinuousOn (gdata (β k) (F k)) {0}ᶜ := fun k =>
    (((hF k).smooth.continuousOn.rpow_const fun x hx => Or.inl ((hF k).pos x hx).ne').mul
      (cont_lap (hF k).smooth)).div_const _
  have cg1 : ∀ k, ContinuousOn (fun x => gdata (β k) (F k) x - 1) {0}ᶜ := fun k =>
    (cg k).sub continuousOn_const
  have eE : ∀ k : ℕ, ∫⁻ u : sphere (0 : V) 1, ENNReal.ofReal |gdata (β k) (F k) u - 1| ∂σ
      ≤ ENNReal.ofReal (E0 * (1 / ((k : ℝ) + 1))) := fun k => by
    refine (lintegral_abs_le_lorentzN σ (m := m) (by linarith)
      (sphere_cont (cg1 k)).measurable).trans ?_
    rw [hE0e, ENNReal.ofReal_mul hE0n, hm']
    exact mul_le_mul_right (hN k).le _
  have eA : ∀ k : ℕ, ∫⁻ u : sphere (0 : V) 1, ENNReal.ofReal (|gdata (β k) (F k) u - 1|
      * (|⟪(u : V), e k⟫ * dd (f k) (e k) u| * f k u ^ (-(β k)))) ∂σ
      ≤ ENNReal.ofReal (A * (1 / ((k : ℝ) + 1))) := fun k => by
    refine (hend k (f k) (hf k) ⟨R k, hR0 k, fun _ => rfl⟩ (fle k) (e k) (he k) (fe k) _
      (cg1 k)).trans ?_
    rw [ENNReal.ofReal_mul hA]
    exact mul_le_mul_right (hN k).le _
  set K : ℕ → ℝ := fun k => m * R k ^ (-(1 + β k)) with hK
  have hKp : ∀ k, 0 < K k := fun k => mul_pos (by linarith) (Real.rpow_pos_of_pos (hR0 k) _)
  have hKle : ∀ k : ℕ, K k ≤ m * (1 / ((k : ℝ) + 1)) := fun k => by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have h1 : 1 ≤ R k := by have := hRk k; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
    calc R k ^ (-(1 + β k)) ≤ R k ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by linarith [(hβ k).1])
      _ = 1 / R k := by rw [Real.rpow_neg_one, one_div]
      _ ≤ _ := one_div_le_one_div_of_le (hk k) (hRk k).le
  have eq : ∀ k, ∀ x : V, ‖x‖ = 1 →
      Δ (f k) x = K k * gdata (β k) (F k) x * f k x ^ (-(β k)) := fun k x hx => by
    rw [hK, hm']; exact lap_normalized (by omega) (hF k) (hR0 k) (unit_ne_zero hx)
  have t0 : Tendsto (fun i : ℕ => 1 / ((θ i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hθt
  -- energies tend to zero
  have hE : Tendsto (fun i => sInt fun x => f (θ i) x * Δ (f (θ i)) x) atTop (𝓝 0) := by
    have lim : Tendsto (fun i : ℕ => (m * (1 / ((θ i : ℝ) + 1)))
        * (E0 + sInt fun _ : V => (1 : ℝ))) atTop (𝓝 0) := by
      simpa using (t0.const_mul m).mul_const (E0 + sInt fun _ : V => (1 : ℝ))
    refine squeeze_zero (fun i => sInt_nonneg fun x hx => mul_nonneg
      ((hf _).pos x (unit_ne_zero hx)).le (lap_nonneg (hf _) (unit_ne_zero hx))) (fun i => ?_) lim
    refine (sphere_energy_bound (hf (θ i)) (fle _) ((hβ _).2.trans_lt hβ₁) (hKp _)
      (mul_nonneg hE0n (one_div_pos.2 (hk _)).le) (cg _) (eq _) (eE _)).trans ?_
    have s1 : 0 ≤ sInt fun _ : V => (1 : ℝ) := sInt_nonneg fun _ _ => zero_le_one
    have : 1 / ((θ i : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (hk _)]; have : (0 : ℝ) ≤ θ i := Nat.cast_nonneg _; linarith
    refine mul_le_mul (hKle _) ?_ ?_ (mul_nonneg (by linarith) (one_div_pos.2 (hk _)).le)
    · have := mul_le_mul_of_nonneg_left this hE0n; linarith
    · exact add_nonneg (mul_nonneg hE0n (one_div_pos.2 (hk _)).le) s1
  have b01 : ∀ k, ∀ x : V, ‖x‖ = 1 → 0 ≤ f k x ∧ f k x ≤ 1 := fun k x hx =>
    ⟨(sF k).nonneg x, by simpa [hx] using fle k x⟩
  have hI : Tendsto (fun i => sInt (f (θ i))) atTop (𝓝 (sInt G)) :=
    sInt_tendsto (fun i => (hf _).smooth.continuousOn) 1
      (fun i x hx => by rw [abs_of_nonneg (b01 _ x hx).1]; exact (b01 _ x hx).2) fun x _ => hu2' x
  have flat : ∀ v : V, ⟪v, e₀⟫ = 0 → G v = 0 := fun v hv =>
    limit_flat (fun i => hf (θ i)) hG hu1' hI hE he₀ Ge hv
  -- pass to the limit in the moment inequality
  have hbp : Tendsto (fun i => 1 - β (θ i)) atTop (𝓝 (1 - b)) := hbt.const_sub 1
  have p0 : ∀ k, 0 < 1 - β k := fun k => by linarith [(hβ k).2]
  have cr : ∀ k, ContinuousOn (fun x => f k x ^ (1 - β k)) {0}ᶜ := fun k =>
    (hf k).smooth.continuousOn.rpow_const fun x hx => Or.inl ((hf k).pos x hx).ne'
  have br : ∀ k, ∀ x : V, ‖x‖ = 1 → 0 ≤ f k x ^ (1 - β k) ∧ f k x ^ (1 - β k) ≤ 1 := fun k x hx =>
    ⟨Real.rpow_nonneg (b01 k x hx).1 _, Real.rpow_le_one (b01 k x hx).1 (b01 k x hx).2 (p0 k).le⟩
  have pr : ∀ x, Tendsto (fun i => f (θ i) x ^ (1 - β (θ i))) atTop (𝓝 (G x ^ (1 - b))) := fun x =>
    (hu2' x).rpow hbp (Or.inr (by linarith))
  have I1 : Tendsto (fun i => sInt fun x => f (θ i) x ^ (1 - β (θ i))) atTop
      (𝓝 (sInt fun x => G x ^ (1 - b))) :=
    sInt_tendsto (fun i => cr _) 1
      (fun i x hx => by rw [abs_of_nonneg (br _ x hx).1]; exact (br _ x hx).2) fun x _ => pr x
  have I2 : Tendsto (fun i => sInt fun x => ⟪x, e (θ i)⟫ ^ 2 * f (θ i) x ^ (1 - β (θ i))) atTop
      (𝓝 (sInt fun x => ⟪x, e₀⟫ ^ 2 * G x ^ (1 - b))) := by
    refine sInt_tendsto (fun i => ((continuous_id.inner continuous_const).pow 2).continuousOn.mul
      (cr _)) 1 (fun i x hx => ?_) fun x _ => ?_
    · have h1 : |⟪x, e (θ i)⟫| ≤ 1 := by
        simpa [hx, he] using abs_real_inner_le_norm x (e (θ i))
      rw [abs_mul, abs_pow, abs_of_nonneg (br _ x hx).1]
      nlinarith [pow_le_one₀ (n := 2) (abs_nonneg _) h1, sq_nonneg |⟪x, e (θ i)⟫|, (br (θ i) x hx).1, (br (θ i) x hx).2]
    · exact ((((continuous_const.inner continuous_id).tendsto e₀).comp het).pow 2).mul (pr x)
  refine flat_contra hG he₀ Ge flat (p := 1 - b) (by linarith) ?_
  have hl := ((((hbp.const_add (finrank ℝ V : ℝ)).mul I2).sub I1).const_mul 2)
  have hr := (hbp.mul I1).add (hbp.mul (((t0.const_mul A).const_mul 2).add (t0.const_mul E0)))
  have := le_of_tendsto_of_tendsto' hl hr fun i =>
    moment_ineq (hf (θ i)) (fle _) (he _) ((hβ _).2.trans_lt hβ₁) (hKp _)
      (mul_nonneg hA (one_div_pos.2 (hk _)).le) (mul_nonneg hE0n (one_div_pos.2 (hk _)).le)
      (cg _) (eq _) (eA _) (eE _)
  simpa using this

end

end CriticalCurvature
end
