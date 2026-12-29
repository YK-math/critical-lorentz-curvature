module

public import CriticalCurvature.LinearEst
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Critical Lorentz stability near the constant solution
-/

@[expose] public section

open MeasureTheory Set Metric Module Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal ContDiff Laplacian

namespace CriticalCurvature

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem psi_lip {β η a b : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hη : η ≤ 1 / 2)
    (ha : |a - 1| ≤ η) (hb : |b - 1| ≤ η) :
    |a ^ (-β) - b ^ (-β) + β * (a - b)| ≤ 128 * η * |a - b| := by
  have hη0 : 0 ≤ η := (abs_nonneg _).trans ha
  have conv : Convex ℝ (closedBall (1 : ℝ) η) := convex_closedBall _ _
  have dv : ∀ t ∈ closedBall (1 : ℝ) η, HasDerivWithinAt (fun t : ℝ => t ^ (-β) + β * t)
      (-β * t ^ (-β - 1) + β * 1) (closedBall (1 : ℝ) η) t := by
    intro t ht
    have h1 := abs_le.1 (show |t - 1| ≤ η from ht)
    have ht0 : 0 < t := by linarith [h1.1]
    exact ((Real.hasDerivAt_rpow_const (Or.inl ht0.ne')).add
      ((hasDerivAt_id t).const_mul β)).hasDerivWithinAt
  have bd : ∀ t ∈ closedBall (1 : ℝ) η, ‖-β * t ^ (-β - 1) + β * 1‖ ≤ 128 * η := by
    intro t ht
    have h1 := abs_le.1 (show |t - 1| ≤ η from ht)
    have ht0 : 1 / 4 ≤ t := by linarith [h1.1]
    have ht1 : 0 < t := by linarith
    have l := rpow_neg_ge (by linarith : 0 ≤ β + 1) ht1
    have u := rpow_neg_le (by linarith : 0 ≤ β + 1) ht1
    have w := rpow_neg_le_four (by linarith : 0 ≤ β + 1 + 1) ht0
    have w2 : (4 : ℝ) ^ (β + 1 + 1) ≤ 64 := by
      calc (4 : ℝ) ^ (β + 1 + 1) ≤ 4 ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 64 := by norm_num
    rw [show -β - 1 = -(β + 1) by ring]
    set Y := t ^ (-(β + 1))
    have hZ : 0 ≤ t ^ (-(β + 1 + 1)) := by positivity
    set Z := t ^ (-(β + 1 + 1))
    have u1 : (β + 1) * (1 - t) * Z ≤ 2 * η * 64 := by
      calc (β + 1) * (1 - t) * Z ≤ (β + 1) * η * Z := by gcongr; linarith
        _ ≤ 2 * η * 64 := by gcongr <;> linarith
    have l1 : (β + 1) * (t - 1) ≤ 2 * η := by
      calc _ ≤ (β + 1) * η := by gcongr; linarith
        _ ≤ _ := by gcongr; linarith
    have hY : |1 - Y| ≤ 128 * η := by rw [abs_le]; constructor <;> linarith
    calc ‖-β * Y + β * 1‖ = β * |1 - Y| := by
          rw [Real.norm_eq_abs, show -β * Y + β * 1 = β * (1 - Y) by ring, abs_mul, abs_of_nonneg hβ]
      _ ≤ 1 * (128 * η) := by gcongr
      _ = _ := one_mul _
  have := conv.norm_image_sub_le_of_norm_hasDerivWithin_le dv bd
    (show b ∈ closedBall (1 : ℝ) η from hb) (show a ∈ closedBall (1 : ℝ) η from ha)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  convert this using 2
  ring

variable [MeasurableSpace V] [BorelSpace V]

/-- **Stability near the constant solution.** -/
theorem stability_near_one (hn : 4 ≤ finrank ℝ V) {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    ∃ η δ C : ℝ, 0 < η ∧ 0 < δ ∧ 0 < C ∧ ∀ β : ℝ, β₀ ≤ β → β ≤ 1 → ∀ F₁ F₂ : V → ℝ,
      SupportC2 F₁ → SupportC2 F₂ → (∀ u, ‖u‖ = 1 → |F₁ u - 1| ≤ η) →
      (∀ u, ‖u‖ = 1 → |F₂ u - 1| ≤ η) →
      lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
        (fun u => gdata β F₂ u - 1) < ENNReal.ofReal δ →
      ∀ u : V, ‖u‖ = 1 → ENNReal.ofReal |F₁ u - F₂ u| ≤ ENNReal.ofReal C
        * lorentzN (volume : Measure V).toSphere ((finrank ℝ V : ℝ) - 1)
            (fun u => gdata β F₁ u - gdata β F₂ u) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h4 : (4 : ℝ) ≤ finrank ℝ V := by exact_mod_cast hn
  obtain ⟨C₀, hC₀, lin⟩ := linear_estimate (V := V) hn hβ₀
  set σ := (volume : Measure V).toSphere with hσ
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (finrank ℝ V : ℝ) - 1 := ⟨_, rfl⟩
  have hm3 : 3 ≤ m := by linarith
  have hm0 : 0 < m := by linarith
  simp only [gdata, ← hm] at lin ⊢
  set N1 : ℝ := (lorentzN σ m (fun _ => (1 : ℝ))).toReal with hN1
  have hN1e : lorentzN σ m (fun _ => (1 : ℝ)) = ENNReal.ofReal N1 :=
    (ENNReal.ofReal_toReal (lorentzN_const_ne_top σ hm0 1)).symm
  have hN1n : 0 ≤ N1 := ENNReal.toReal_nonneg
  set η : ℝ := min (1 / 2) (1 / (2048 * m * C₀ * (N1 + 1))) with hη
  have hηp : 0 < η := lt_min (by norm_num) (by positivity)
  have hη2 : η ≤ 1 / 2 := min_le_left _ _
  have hη3 : 2048 * m * C₀ * (N1 + 1) * η ≤ 1 := by
    have := min_le_right (1 / 2) (1 / (2048 * m * C₀ * (N1 + 1)))
    rw [← hη, le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨η, 1 / (1040 * m * C₀), 2 * (8 * m * C₀), hηp, by positivity, by positivity, ?_⟩
  intro β hβ1 hβ2 F₁ F₂ h1 h2 a1 a2 hN u hu
  have hβ0 : 0 ≤ β := by linarith
  let D : V → ℝ := fun y => F₁ y - F₂ y
  have hD : Homog 1 D := h1.hom.sub h2.hom
  have cD : ContDiffOn ℝ 2 D {0}ᶜ := h1.smooth.sub h2.smooth
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_sphere (0 : V) 1).exists_isMaxOn ⟨u, by simpa using hu⟩
    (f := fun y => |D y|) ((cD.continuousOn.mono fun y hy h => by
      simp [mem_singleton_iff.1 h] at hy).abs)
  have hx₀1 : ‖x₀‖ = 1 := by simpa using hx₀
  set S : ℝ := |D x₀| with hS
  have hSn : 0 ≤ S := abs_nonneg _
  have hSb : ∀ y : V, ‖y‖ = 1 → |D y| ≤ S := fun y hy => hmax (by simpa using hy)
  set g₁ : V → ℝ := fun u => F₁ u ^ β * Δ F₁ u / m with hg₁
  set g₂ : V → ℝ := fun u => F₂ u ^ β * Δ F₂ u / m with hg₂
  have main := lin β hβ1 hβ2 D hD cD x₀ hx₀1
  -- pointwise bound
  have pt : ∀ v : sphere (0 : V) 1, |Δ D v + m * β * D v|
      ≤ |4 * m * (g₁ v - g₂ v) + 0| + |S * (65 * m * |g₂ v - 1| + 128 * m * η)| := by
    intro v
    have hv : ‖(v : V)‖ = 1 := by simp
    have hv0 := sphere_ne_zero v
    set a := F₁ v
    set b := F₂ v
    have ha := a1 v hv
    have hb := a2 v hv
    have ha4 : 1 / 4 ≤ a := by linarith [(abs_le.1 ha).1]
    have hb4 : 1 / 4 ≤ b := by linarith [(abs_le.1 hb).1]
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    have eL : Δ D v = Δ F₁ v - Δ F₂ v := by
      have := (cdOn_at h1.smooth hv0).laplacian_sub (cdOn_at h2.smooth hv0)
      exact this
    have e1 : Δ F₁ v = m * g₁ v * a ^ (-β) := by
      have : a ^ β * a ^ (-β) = 1 := by rw [← Real.rpow_add ha0]; simp
      simp only [hg₁]; field_simp; linear_combination (-Δ F₁ v) * this
    have e2 : Δ F₂ v = m * g₂ v * b ^ (-β) := by
      have : b ^ β * b ^ (-β) = 1 := by rw [← Real.rpow_add hb0]; simp
      simp only [hg₂]; field_simp; linear_combination (-Δ F₂ v) * this
    have p1 := psi_lip hβ0 hβ2 hη2 ha hb
    have p2 : |a ^ (-β) - b ^ (-β)| ≤ 65 * S := by
      have : a ^ (-β) - b ^ (-β) = (a ^ (-β) - b ^ (-β) + β * (a - b)) - β * (a - b) := by ring
      rw [this]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hβ0]
      have hs := hSb v hv
      have q1 : 128 * η * |a - b| ≤ 64 * S := by gcongr; linarith
      have q2 : β * |a - b| ≤ 1 * S := by gcongr
      linarith
    have p3 : |a ^ (-β) - b ^ (-β) + β * (a - b)| ≤ 128 * η * S :=
      p1.trans (by gcongr; exact hSb v hv)
    have p4 : |a ^ (-β)| ≤ 4 := by
      rw [abs_of_nonneg (by positivity)]
      refine (rpow_neg_le_four hβ0 ha4).trans ?_
      calc (4 : ℝ) ^ β ≤ 4 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ2
        _ = 4 := by simp
    have eq : Δ D v + m * β * D v = m * (a ^ (-β) * (g₁ v - g₂ v)
        + (g₂ v - 1) * (a ^ (-β) - b ^ (-β)) + (a ^ (-β) - b ^ (-β) + β * (a - b))) := by
      rw [eL, e1, e2]; simp only [D]; ring
    rw [eq, abs_mul, abs_of_pos hm0, add_zero, abs_mul (4 * m), abs_of_pos (by positivity : 0 < 4 * m),
      abs_of_nonneg (by positivity : 0 ≤ S * (65 * m * |g₂ v - 1| + 128 * m * η))]
    calc _ ≤ m * (|a ^ (-β)| * |g₁ v - g₂ v| + |g₂ v - 1| * |a ^ (-β) - b ^ (-β)|
            + |a ^ (-β) - b ^ (-β) + β * (a - b)|) := by
          rw [← abs_mul, ← abs_mul]; gcongr; exact abs_add_three _ _ _
      _ ≤ m * (4 * |g₁ v - g₂ v| + |g₂ v - 1| * (65 * S) + 128 * η * S) := by gcongr
      _ = _ := by ring
  have nb : lorentzN σ m (fun v => Δ D v + m * β * D v)
      ≤ ENNReal.ofReal (8 * m) * lorentzN σ m (fun v => g₁ v - g₂ v)
        + ENNReal.ofReal (4 * S) * (ENNReal.ofReal (65 * m) * lorentzN σ m (fun v => g₂ v - 1)
          + ENNReal.ofReal (128 * m * η) * lorentzN σ m (fun _ => (1 : ℝ))) := by
    have s1 : lorentzN σ m (fun v => Δ D v + m * β * D v)
        ≤ lorentzN σ m (fun v : sphere (0 : V) 1 => |4 * m * (g₁ v - g₂ v)|
            + |S * (65 * m * |g₂ v - 1| + 128 * m * η)|) :=
      lorentzN_mono σ hm0 fun v => (pt v).trans (by rw [add_zero]; exact le_abs_self _)
    have absN : ∀ G : sphere (0 : V) 1 → ℝ, lorentzN σ m (fun v => |G v|) = lorentzN σ m G :=
      fun G => by simp [lorentzN]
    refine s1.trans ((lorentzN_add_le σ (by linarith)).trans ?_)
    rw [absN, absN, lorentzN_const_mul σ hm0, lorentzN_const_mul σ hm0,
      abs_of_pos (by positivity : 0 < 4 * m), abs_of_nonneg hSn]
    have s2 : lorentzN σ m (fun v : sphere (0 : V) 1 => 65 * m * |g₂ v - 1| + 128 * m * η)
        ≤ 2 * (ENNReal.ofReal (65 * m) * lorentzN σ m (fun v => g₂ v - 1)
          + ENNReal.ofReal (128 * m * η) * lorentzN σ m (fun _ => (1 : ℝ))) := by
      refine (lorentzN_add_le σ (by linarith)).trans ?_
      rw [lorentzN_const_mul σ hm0, absN, abs_of_pos (by positivity : 0 < 65 * m)]
      have := lorentzN_const_mul σ hm0 (128 * m * η) (fun _ : sphere (0 : V) 1 => (1 : ℝ))
      rw [mul_one, abs_of_pos (by positivity : 0 < 128 * m * η)] at this
      rw [this]
    have two : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    calc _ ≤ 2 * (ENNReal.ofReal (4 * m) * lorentzN σ m (fun v => g₁ v - g₂ v)
            + ENNReal.ofReal S * (2 * (ENNReal.ofReal (65 * m) * lorentzN σ m (fun v => g₂ v - 1)
          + ENNReal.ofReal (128 * m * η) * lorentzN σ m (fun _ => (1 : ℝ))))) := by gcongr
      _ = _ := by
          rw [show 8 * m = 2 * (4 * m) by ring, show 4 * S = 2 * (2 * S) by ring,
            ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_mul (p := 2) (q := 2 * S) (by norm_num),
            ENNReal.ofReal_mul (p := 2) (q := S) (by norm_num), ← two]
          ring
  have small : ENNReal.ofReal C₀ * (ENNReal.ofReal (4 * S)
      * (ENNReal.ofReal (65 * m) * lorentzN σ m (fun v => g₂ v - 1)
          + ENNReal.ofReal (128 * m * η) * lorentzN σ m (fun _ => (1 : ℝ)))) ≤ ENNReal.ofReal (S / 2) := by
    calc _ ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal (4 * S)
      * (ENNReal.ofReal (65 * m) * ENNReal.ofReal (1 / (1040 * m * C₀))
          + ENNReal.ofReal (128 * m * η) * ENNReal.ofReal N1)) := by
          rw [hN1e]; gcongr
      _ = ENNReal.ofReal (C₀ * (4 * S * (65 * m * (1 / (1040 * m * C₀)) + 128 * m * η * N1))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul hC₀.le]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e : C₀ * (4 * S * (65 * m * (1 / (1040 * m * C₀)) + 128 * m * η * N1))
              = S * (1 / 4 + 512 * m * C₀ * η * N1) := by field_simp; ring
          rw [e]
          have k : 512 * m * C₀ * η * N1 ≤ 1 / 4 := by
            have : 0 ≤ m * C₀ * η := by positivity
            nlinarith
          calc _ ≤ S * (1 / 4 + 1 / 4) := by gcongr
            _ = _ := by ring
  have tot : ENNReal.ofReal S ≤ ENNReal.ofReal (8 * m * C₀) * lorentzN σ m (fun v => g₁ v - g₂ v)
      + ENNReal.ofReal (S / 2) := by
    refine main.trans ((mul_le_mul_right nb _).trans ?_)
    rw [mul_add]
    refine add_le_add (le_of_eq ?_) small
    rw [← mul_assoc, ← ENNReal.ofReal_mul hC₀.le]; congr 2; ring
  have half : ENNReal.ofReal (S / 2) ≤ ENNReal.ofReal (8 * m * C₀) * lorentzN σ m (fun v => g₁ v - g₂ v) := by
    have e : ENNReal.ofReal S = ENNReal.ofReal (S / 2) + ENNReal.ofReal (S / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    rw [e] at tot
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top tot
  calc ENNReal.ofReal |F₁ u - F₂ u| ≤ ENNReal.ofReal S := ENNReal.ofReal_le_ofReal (hSb u hu)
    _ = ENNReal.ofReal 2 * ENNReal.ofReal (S / 2) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (8 * m * C₀) * lorentzN σ m (fun v => g₁ v - g₂ v)) := by
        gcongr
    _ = ENNReal.ofReal (2 * (8 * m * C₀)) * lorentzN σ m (fun v => g₁ v - g₂ v) := by
        rw [ENNReal.ofReal_mul (p := 2) (by norm_num), mul_assoc (ENNReal.ofReal 2)]

end

end CriticalCurvature
end
