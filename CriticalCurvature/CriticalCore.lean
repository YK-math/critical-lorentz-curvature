module
public import Std

/-!
Algebraic steps for a critical curvature estimate on the sphere.
Only the scalar steps below are proved. The measures, convex geometry,
differential equations and convergence arguments remain to be formalized.
-/
@[expose] public section
namespace CriticalCurvature
open Std Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- The scalar truncation in the proof of (E3). -/
def cut [DecidableLE R] (x y : R) : R := if x ≤ y then x else y

theorem cut_product [DecidableLE R] {b c y : R}
    (hb : 1 ≤ 2*b) (hy : 0 ≤ y) :
    cut (b*c) y = cut (b * cut c (2*y)) y := by
  by_cases h : c ≤ 2*y
  · simp [cut, h]
  · have h₁ := OrderedRing.mul_nonneg (show 0 ≤ 2*b-1 by grind) hy
    have h₂ := OrderedRing.mul_nonneg (show 0 ≤ b by grind) (show 0 ≤ c-2*y by grind)
    simp only [cut, ite_eq_right h]
    have g : y ≤ b*(2*y) := by grind
    have g' : y ≤ b*c := by grind
    grind

/-- Bound a finite geometric accumulation, before taking its limit. -/
theorem dyadic_bound {s : Nat → R} {a r : R} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hlt : r < 1) (first : s 0 = 0) (step : ∀ n, s (n+1) ≤ a+r*s n)
    (n : Nat) : (1-r)*s n ≤ a := by
  induction n with
  | zero => rw [first]; grind
  | succ n ih =>
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_left (step n) (show 0 ≤ 1-r by grind)
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_left ih hr
    grind

/-- The weak conjugate exponent comparison, with denominators cleared. -/
theorem tail_exponent {m β q : R} (hm : 2 < m) (hq : (m-2)*q = m) :
    β*q ≤ 1 ↔ m*β ≤ m-2 := by
  have e : (m-2)*(1-β*q) = m-2-m*β := by
    calc
      _ = m-2-((m-2)*q)*β := by grind
      _ = _ := by rw [hq]
  constructor
  · intro h
    have := OrderedRing.mul_nonneg (show 0 ≤ m-2 by grind) (show 0 ≤ 1-β*q by grind)
    grind
  · intro h
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_pos (show 0 < m-2 by grind) (show 0 < β*q-1 by grind)
    grind

/-- If x is a signed support sample and d is the opposite support,
the common ratio gives both signs of the sample. -/
theorem opposite_bound {χ f d x : R} (hχ : 0 ≤ χ) (h1 : χ ≤ 1)
    (hp : 0 ≤ f) (hx : x ≤ f) (hd : -x ≤ d) (h : χ*d ≤ f) :
    χ*x ≤ f ∧ χ*(-x) ≤ f := by
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hx hχ
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left hd hχ
  have h₄ := OrderedRing.mul_nonneg (show 0 ≤ 1-χ by grind) hp
  grind

/-- Moment identity and projection inequality cannot coexist for k ≤ j.
M and A denote the limiting second moment and first variation. -/
theorem projection_conflict {p Z M A n j k : R} (hp : 0 < p) (hz : 0 < Z)
    (hk : k ≤ j) (moment : (n+p)*M = (k+p)*Z)
    (parts : p*A = (n+p)*M-k*Z) (var : (j+1)*A ≤ k*Z) : False := by
  have eq : A = Z := by
    have e : p*A = p*Z := by grind
    have g : A ≤ Z := by
      apply Classical.byContradiction
      intro hn
      have := OrderedRing.mul_pos hp (show 0 < A-Z by grind)
      grind
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_pos hp (show 0 < Z-A by grind)
    grind
  rw [eq] at var
  have := OrderedRing.mul_pos (show 0 < j+1-k by grind) hz
  grind

/-- Coefficient estimate from one summand of the factorization denominator. -/
theorem factor_bound {c D t B : R} (ht : 0 < t) (htd : t ≤ D)
    (hb : 0 ≤ B) (h : c*D = B*t) : c ≤ B := by
  apply Classical.byContradiction
  intro hn
  have h₁ := OrderedRing.mul_pos (show 0 < c-B by grind) (show 0 < D by grind)
  have h₂ := OrderedRing.mul_nonneg hb (show 0 ≤ D-t by grind)
  grind

/-- Exclusion of the first two positive spherical modes after scaling by m. -/
theorem spectral_gap {m j β : R} (hm : 2 < m) (hj : 1 ≤ j)
    (hp : 0 < β) (hb : β < 1) :
    m*j < m*(j+β) ∧ m*(j+β) < 2*j*(m+1) := by
  have h₁ := OrderedRing.mul_pos (show 0 < m by grind) hp
  have h₂ := OrderedRing.mul_pos (show 0 < m by grind) (show 0 < j-β by grind)
  grind

/-- Energy estimate after the nonnegative square has been isolated. -/
theorem energy_bound {c mass integral energy rem : R}
    (lower : c*mass ≤ integral) (identity : integral = energy-rem)
    (sq : 0 ≤ rem) : c*mass ≤ energy := by grind

/-- Halving step from the tested level-set bound, without division. -/
theorem half_step {step size next cost : R} (hs : 0 < step)
    (test : step*step*next ≤ step*cost) (budget : 2*cost ≤ step*size) :
    2*next ≤ size := by
  apply Classical.byContradiction
  intro hn
  have h₁ := OrderedRing.mul_pos (OrderedRing.mul_pos hs hs)
    (show 0 < 2*next-size by grind)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left budget (show 0 ≤ step by grind)
  grind

/-- Four times the cap barrier at the peak, for |h-1| ≤ 1/32. -/
theorem peak {h : R} (hh : 32*h ≤ 33) : 1 < 2*(2-6*h+5) := by grind

/-- Twice the cap barrier is negative on the rim, where x ≤ 3/4. -/
theorem rim {w h x : R} (hw : w ≤ 1) (hh : 31 ≤ 32*h)
    (hx : 4*x ≤ 3) : 2*w-6*h+5*x < 0 := by grind

/-- Positivity is confined to the shrinking superlevel set. -/
theorem localize {w h x : R} (hh : 31 ≤ 32*h) (hx : x ≤ 1)
    (hz : 0 < 2*w-6*h+5*x) : 1 < 4*w := by grind

end CriticalCurvature
end
