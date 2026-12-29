module

public import CriticalCurvature.Kernel
public import CriticalCurvature.Lorentz
public import CriticalCurvature.SphereCoarea
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Radial bounds for the renormalized Newtonian kernel
-/

@[expose] public section

open MeasureTheory Set Metric Module Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal

namespace CriticalCurvature

section scalar

theorem rpow_neg_ge {b y : ℝ} (hb : 0 ≤ b) (hy : 0 < y) : 1 - b * (y - 1) ≤ y ^ (-b) := by
  rw [Real.rpow_def_of_pos hy]
  have h1 := Real.add_one_le_exp (Real.log y * -b)
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hy) hb
  linarith

theorem rpow_neg_le {b y : ℝ} (hb : 0 ≤ b) (hy : 0 < y) :
    y ^ (-b) ≤ 1 + b * (1 - y) * y ^ (-(b + 1)) := by
  have h1 := rpow_neg_ge hb (inv_pos.2 hy)
  rw [Real.inv_rpow hy.le, ← Real.rpow_neg hy.le, neg_neg] at h1
  have h2 : 0 < y ^ (-b) := Real.rpow_pos_of_pos hy _
  have h3 := mul_le_mul_of_nonneg_right h1 h2.le
  have e1 : y ^ b * y ^ (-b) = 1 := by rw [← Real.rpow_add hy]; simp
  have e2 : y⁻¹ * y ^ (-b) = y ^ (-(b + 1)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hy]; congr 1; ring
  have e3 : y ^ (-(b + 1)) * y = y ^ (-b) := by
    rw [← Real.rpow_add_one hy.ne']; congr 1; ring
  rw [e1] at h3
  have : (1 - b * (y⁻¹ - 1)) * y ^ (-b) = y ^ (-b) - b * (y ^ (-(b + 1)) - y ^ (-(b + 1)) * y) := by
    rw [e3, ← e2]; ring
  rw [this] at h3
  linarith

theorem rpow_neg_le_four {b y : ℝ} (hb : 0 ≤ b) (hy : 1 / 4 ≤ y) : y ^ (-b) ≤ 4 ^ b := by
  have := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 4) hy (by linarith : -b ≤ 0)
  refine this.trans (le_of_eq ?_)
  rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]

/-- Second order Taylor bound. -/
theorem taylor_rpow {p y : ℝ} (hp : 0 ≤ p) (hy : 1 / 4 ≤ y) :
    |y ^ (-p) - 1 + p * (y - 1)| ≤ p * (p + 1) * 4 ^ (p + 2) * (y - 1) ^ 2 := by
  have hy0 : 0 < y := by linarith
  have l := rpow_neg_ge hp hy0
  have u := rpow_neg_le hp hy0
  have l2 := rpow_neg_ge (by linarith : 0 ≤ p + 1) hy0
  have u2 := rpow_neg_le (by linarith : 0 ≤ p + 1) hy0
  have b := rpow_neg_le_four (by linarith : 0 ≤ p + 1 + 1) hy
  have b1 : (1 : ℝ) ≤ 4 ^ (p + 1 + 1) := Real.one_le_rpow (by norm_num) (by linarith)
  rw [show p + 2 = p + 1 + 1 by ring]
  set B : ℝ := 4 ^ (p + 1 + 1)
  set Y := y ^ (-(p + 1))
  set Z := y ^ (-(p + 1 + 1))
  have hZ : 0 < Z := Real.rpow_pos_of_pos hy0 _
  rw [abs_of_nonneg (by linarith)]
  have key : (1 - y) * (Y - 1) ≤ (p + 1) * B * (y - 1) ^ 2 := by
    rcases le_total y 1 with h | h
    · have := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 u2) (sub_nonneg.2 h)
      refine this.trans ?_
      have : (1 - y) * ((p + 1) * (1 - y) * Z) = (p + 1) * Z * (y - 1) ^ 2 := by ring
      rw [this]; gcongr
    · have : (1 - y) * (Y - 1) = (y - 1) * (1 - Y) := by ring
      rw [this]
      calc (y - 1) * (1 - Y) ≤ (y - 1) * ((p + 1) * (y - 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = (p + 1) * 1 * (y - 1) ^ 2 := by ring
        _ ≤ _ := by gcongr
  calc y ^ (-p) - 1 + p * (y - 1) ≤ p * ((1 - y) * (Y - 1)) := by linarith
    _ ≤ p * ((p + 1) * B * (y - 1) ^ 2) := mul_le_mul_of_nonneg_left key hp
    _ = _ := by ring

/-- The radial weight. -/
noncomputable def radW (s r : ℝ) : ℝ := if r ≤ 1 then r ^ (s - 2) else r ^ (s - 3)

theorem radW_nonneg {s r : ℝ} (hr : 0 < r) : 0 ≤ radW s r := by
  unfold radW; split_ifs <;> positivity

theorem kernel_scalar {p : ℝ} (hp : 1 ≤ p) : ∃ A : ℝ, 0 < A ∧ ∀ s r c a : ℝ, 1 < s → s < 2 → 0 < r →
    |c| ≤ 1 → 4 * a ^ 2 ≤ 2 - 2 * c → 0 < (1 - r) ^ 2 + a ^ 2 →
    |(1 - 2 * r * c + r ^ 2) ^ (-p) - r ^ (-(2 * p)) - 2 * p * c * r ^ (-(2 * p + 1))|
        * r ^ (2 * p + 1) * r ^ (s - 2)
      ≤ A * (radW s r + ((1 - r) ^ 2 + a ^ 2) ^ (-p)) := by
  have hp0 : 0 < p := by linarith
  set C : ℝ := p * (p + 1) * 4 ^ (p + 2) with hC
  have hCp : 0 < C := by positivity
  refine ⟨4 ^ p + (9 * C + p) + 2 ^ (2 * p + 2) + 4 * (1 + p), by positivity, ?_⟩
  intro s r c a h1 h2 hr hc ha hpos
  obtain ⟨hc1, hc2⟩ := abs_le.1 hc
  set q := 1 - 2 * r * c + r ^ 2 with hq
  have q1 : (1 - r) ^ 2 ≤ q := by nlinarith
  have hrs : 0 < r ^ (s - 2) := Real.rpow_pos_of_pos hr _
  have T0 : 0 ≤ ((1 - r) ^ 2 + a ^ 2) ^ (-p) := by positivity
  have e1 : r ^ (-(2 * p)) * r ^ (2 * p + 1) = r := by
    rw [← Real.rpow_add hr, show -(2 * p) + (2 * p + 1) = 1 by ring, Real.rpow_one]
  have e2 : r ^ (-(2 * p + 1)) * r ^ (2 * p + 1) = 1 := by
    rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
  have hR : 0 < r ^ (2 * p + 1) := Real.rpow_pos_of_pos hr _
  have hqn : 0 ≤ q ^ (-p) := Real.rpow_nonneg (le_trans (sq_nonneg _) q1) _
  -- crude bound
  have crude : |q ^ (-p) - r ^ (-(2 * p)) - 2 * p * c * r ^ (-(2 * p + 1))| * r ^ (2 * p + 1)
      ≤ q ^ (-p) * r ^ (2 * p + 1) + r + 2 * p := by
    rw [← abs_of_pos hR, ← abs_mul, abs_of_pos hR,
      show (q ^ (-p) - r ^ (-(2 * p)) - 2 * p * c * r ^ (-(2 * p + 1))) * r ^ (2 * p + 1)
        = q ^ (-p) * r ^ (2 * p + 1) - r ^ (-(2 * p)) * r ^ (2 * p + 1)
          - 2 * p * c * (r ^ (-(2 * p + 1)) * r ^ (2 * p + 1)) by ring, e1, e2, mul_one]
    have a1 : 0 ≤ q ^ (-p) * r ^ (2 * p + 1) := by positivity
    rw [abs_le]; constructor <;> nlinarith
  rcases lt_or_ge r (1 / 2) with hr1 | hr1
  · have W : radW s r = r ^ (s - 2) := by unfold radW; rw [ite_eq_left]; linarith
    rw [W]
    have b1 : q ^ (-p) ≤ 4 ^ p := rpow_neg_le_four hp0.le (by nlinarith)
    have b2 : r ^ (2 * p + 1) ≤ 1 := Real.rpow_le_one hr.le (by linarith) (by linarith)
    have b3 : q ^ (-p) * r ^ (2 * p + 1) ≤ 4 ^ p * 1 := by gcongr
    calc _ ≤ (4 ^ p * 1 + r + 2 * p) * r ^ (s - 2) := by gcongr; linarith
      _ ≤ (4 ^ p + (9 * C + p) + 2 ^ (2 * p + 2) + 4 * (1 + p)) * r ^ (s - 2) := by
          have : (0 : ℝ) < 2 ^ (2 * p + 2) := by positivity
          refine mul_le_mul_of_nonneg_right ?_ hrs.le
          linarith
      _ ≤ _ := by gcongr; linarith
  rcases lt_or_ge r 2 with hr2 | hr2
  · -- middle region
    have b1 : (1 - r) ^ 2 + a ^ 2 ≤ q := by nlinarith
    have rs2 : r ^ (s - 2) ≤ 2 := by
      have := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) hr1 (by linarith : s - 2 ≤ 0)
      refine this.trans ?_
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      calc (2 : ℝ) ^ (-(s - 2)) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := by simp
    have rad : r ^ (s - 2) ≤ 2 * radW s r := by
      unfold radW; split_ifs with h
      · linarith
      · have : r ^ (s - 2) = r ^ (s - 3) * r := by
          rw [← Real.rpow_add_one hr.ne']; congr 1; ring
        rw [this, mul_comm]
        gcongr
    have Rp : r ^ (2 * p + 1) ≤ 2 ^ (2 * p + 1) := Real.rpow_le_rpow hr.le hr2.le (by linarith)
    have e4 : (2 : ℝ) ^ (2 * p + 2) = 2 ^ (2 * p + 1) * 2 := by
      rw [← Real.rpow_add_one (by norm_num)]; congr 1; ring
    have rw0 := radW_nonneg (s := s) hr
    · have b2 : q ^ (-p) ≤ ((1 - r) ^ 2 + a ^ 2) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos hpos b1 (by linarith)
      calc _ ≤ (q ^ (-p) * r ^ (2 * p + 1) + r + 2 * p) * r ^ (s - 2) := by gcongr
        _ = q ^ (-p) * r ^ (2 * p + 1) * r ^ (s - 2) + (r + 2 * p) * r ^ (s - 2) := by ring
        _ ≤ ((1 - r) ^ 2 + a ^ 2) ^ (-p) * 2 ^ (2 * p + 1) * 2 + (2 + 2 * p) * (2 * radW s r) := by
            gcongr
        _ = 2 ^ (2 * p + 2) * ((1 - r) ^ 2 + a ^ 2) ^ (-p) + 4 * (1 + p) * radW s r := by
            rw [e4]; ring
        _ ≤ _ := by
            have h5 : (0 : ℝ) < 4 ^ p := by positivity
            have h6 : (0 : ℝ) < 2 ^ (2 * p + 2) := by positivity
            nlinarith [mul_nonneg h5.le rw0, mul_nonneg h5.le T0, mul_nonneg h6.le rw0,
              mul_nonneg hCp.le rw0, mul_nonneg hCp.le T0, mul_nonneg hp0.le rw0,
              mul_nonneg hp0.le T0]

  · -- outer region
    have W : radW s r = r ^ (s - 3) := by unfold radW; rw [ite_eq_right]; linarith
    set y := 1 - 2 * c / r + 1 / r ^ 2 with hy
    have hqy : q = r ^ 2 * y := by rw [hq, hy]; field_simp; ring
    have hy4 : 1 / 4 ≤ y := by
      have : (1 / 4) * r ^ 2 ≤ q := by nlinarith
      rw [hqy] at this
      have h2 : 0 < r ^ 2 := by positivity
      nlinarith
    have hyn : 0 < y := by linarith
    have e5 : q ^ (-p) = r ^ (-(2 * p)) * y ^ (-p) := by
      rw [hqy, Real.mul_rpow (by positivity) hyn.le]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; congr 1; push_cast; ring
    have tay := taylor_rpow hp0.le hy4
    rw [← hC] at tay
    have w : (y - 1) ^ 2 ≤ 9 / r ^ 2 := by
      have h3 : |y - 1| ≤ 3 / r := by
        rw [hy, show 1 - 2 * c / r + 1 / r ^ 2 - 1 = (-2 * c + 1 / r) / r by field_simp; ring, abs_div,
          abs_of_pos hr]
        gcongr
        have : 1 / r ≤ 1 := by rw [div_le_one hr]; linarith
        have : 0 < 1 / r := by positivity
        rw [abs_le]; constructor <;> linarith
      calc (y - 1) ^ 2 = |y - 1| ^ 2 := (sq_abs _).symm
        _ ≤ (3 / r) ^ 2 := by gcongr
        _ = _ := by ring
    have main : |q ^ (-p) - r ^ (-(2 * p)) - 2 * p * c * r ^ (-(2 * p + 1))| * r ^ (2 * p + 1)
        ≤ (9 * C + p) / r := by
      have h9 : ∀ X : ℝ, |X| * r ^ (2 * p + 1) = |X * r ^ (2 * p + 1)| := fun X => by
        rw [abs_mul, abs_of_pos hR]
      rw [h9,
        show (q ^ (-p) - r ^ (-(2 * p)) - 2 * p * c * r ^ (-(2 * p + 1))) * r ^ (2 * p + 1)
          = (r ^ (-(2 * p)) * r ^ (2 * p + 1)) * (y ^ (-p) - 1)
            - 2 * p * c * (r ^ (-(2 * p + 1)) * r ^ (2 * p + 1)) by rw [e5]; ring, e1, e2,
        show r * (y ^ (-p) - 1) - 2 * p * c * 1
          = r * ((y ^ (-p) - 1 + p * (y - 1)) - p / r ^ 2) by rw [hy]; field_simp; ring,
        abs_mul, abs_of_pos hr]
      have : |(y ^ (-p) - 1 + p * (y - 1)) - p / r ^ 2| ≤ C * (9 / r ^ 2) + p / r ^ 2 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (by positivity : 0 ≤ p / r ^ 2)]
        gcongr
        exact tay.trans (by gcongr)
      calc _ ≤ r * (C * (9 / r ^ 2) + p / r ^ 2) := by gcongr
        _ = _ := by field_simp
    have e6 : r ^ (s - 2) = r ^ (s - 3) * r := by
      rw [← Real.rpow_add_one hr.ne']; congr 1; ring
    have h7 : 0 < r ^ (s - 3) := by positivity
    rw [W]
    calc _ ≤ (9 * C + p) / r * r ^ (s - 2) := by gcongr
      _ = (9 * C + p) * r ^ (s - 3) := by rw [e6]; field_simp
      _ ≤ (4 ^ p + (9 * C + p) + 2 ^ (2 * p + 2) + 4 * (1 + p)) * r ^ (s - 3) := by
          have : (0 : ℝ) < 2 ^ (2 * p + 2) := by positivity
          have : (0 : ℝ) < 4 ^ p := by positivity
          refine mul_le_mul_of_nonneg_right ?_ h7.le
          linarith
      _ ≤ _ := by gcongr; linarith

end scalar

end CriticalCurvature
end
