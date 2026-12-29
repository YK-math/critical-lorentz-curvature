module

public import CriticalCurvature.Basic

/-!
# Integral identities on the sphere for one-homogeneous functions

* `green_sphere`: `∫ F ΔG = ∫ G ΔF`;
* `rankOne_energy`: `2 ∫ ⟪u,e⟫ ∂_e F · ΔF ≤ ∫ F ΔF` for convex `F`;
* `power_moment`: `∫ (F^p + p a F^(p-1)) = (n+p) ∫ ⟪u,e⟫² F^p`;
* `half_moment`: `(p+1) ∫ ⟪u,e⟫₊^p = (n+p) ∫ ⟪u,e⟫ ⟪u,e⟫₊^(p+1)`.
-/

@[expose] public section

open MeasureTheory Set Metric Module Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Laplacian

namespace CriticalCurvature

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Integral over the unit sphere of a function defined on the whole space. -/
noncomputable def sInt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (G : V → ℝ) : ℝ :=
  ∫ u : sphere (0 : V) 1, G u ∂(volume : Measure V).toSphere

section lin
variable {G H : V → ℝ}

theorem sInt_add (hG : ContinuousOn G {0}ᶜ) (hH : ContinuousOn H {0}ᶜ) :
    sInt (fun x => G x + H x) = sInt G + sInt H := integral_add (sphere_int hG) (sphere_int hH)

theorem sInt_sub (hG : ContinuousOn G {0}ᶜ) (hH : ContinuousOn H {0}ᶜ) :
    sInt (fun x => G x - H x) = sInt G - sInt H := integral_sub (sphere_int hG) (sphere_int hH)

theorem sInt_const_mul (c : ℝ) (G : V → ℝ) : sInt (fun x => c * G x) = c * sInt G :=
  integral_const_mul _ _

theorem sInt_sum {ι : Type*} (s : Finset ι) {G : ι → V → ℝ}
    (h : ∀ i ∈ s, ContinuousOn (G i) {0}ᶜ) :
    sInt (fun x => ∑ i ∈ s, G i x) = ∑ i ∈ s, sInt (G i) :=
  integral_finsetSum _ fun i hi => sphere_int (h i hi)

theorem sInt_congr (h : ∀ x : V, ‖x‖ = 1 → G x = H x) : sInt G = sInt H :=
  integral_congr_ae (Eventually.of_forall fun u => h u (by simp))

theorem sInt_mono (hG : ContinuousOn G {0}ᶜ) (hH : ContinuousOn H {0}ᶜ)
    (h : ∀ x : V, ‖x‖ = 1 → G x ≤ H x) : sInt G ≤ sInt H :=
  integral_mono (sphere_int hG) (sphere_int hH) fun u => h u (by simp)

theorem sInt_nonneg (h : ∀ x : V, ‖x‖ = 1 → 0 ≤ G x) : 0 ≤ sInt G :=
  integral_nonneg fun u => h u (by simp)

end lin

theorem sInt_div [Nontrivial V] {q : ℝ} {H : V → ℝ} (hh : Homog q H) (hH : ContDiffOn ℝ 1 H {0}ᶜ)
    (e : V) : sInt (dd H e) = (finrank ℝ V + q - 1) * sInt fun x => ⟪x, e⟫ * H x :=
  sphere_div hh hH e

theorem cont_dd {H : V → ℝ} (h : ContDiffOn ℝ 1 H {0}ᶜ) (e : V) : ContinuousOn (dd H e) {0}ᶜ :=
  (cdOn_dd (k := 0) h (by norm_num) e).continuousOn

/-- Divergence of a vector field given by its components. -/
theorem sInt_divSum [Nontrivial V] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {q : ℝ}
    {H : ι → V → ℝ} (hh : ∀ i, Homog q (H i)) (hH : ∀ i, ContDiffOn ℝ 1 (H i) {0}ᶜ) :
    sInt (fun x => ∑ i, dd (H i) (b i) x)
      = (finrank ℝ V + q - 1) * sInt fun x => ∑ i, ⟪x, b i⟫ * H i x := by
  rw [sInt_sum _ fun i _ => cont_dd (hH i) _, sInt_sum, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun i _ => sInt_div (hh i) (hH i) (b i)
  · intro i _
    exact (continuous_id.inner continuous_const).continuousOn.mul (hH i).continuousOn

/-- **Green's formula on the sphere** for one-homogeneous functions. -/
theorem green_sphere [Nontrivial V] {F G : V → ℝ} (hF : Homog 1 F) (hG : Homog 1 G)
    (cF : ContDiffOn ℝ 2 F {0}ᶜ) (cG : ContDiffOn ℝ 2 G {0}ᶜ) :
    sInt (fun x => F x * Δ G x) = sInt fun x => G x * Δ F x := by
  let b := stdOrthonormalBasis ℝ V
  have c1F := cF.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have c1G := cG.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have dF := fun e => cdOn_dd (k := 1) cF (by norm_num) e
  have dG := fun e => cdOn_dd (k := 1) cG (by norm_num) e
  have h := sInt_divSum b (q := 1) (H := fun i x => F x * dd G (b i) x - G x * dd F (b i) x)
    (fun i => ((hF.mul (hG.dd (b i))).sub (hG.mul (hF.dd (b i)))).congr_deg (by ring))
    (fun i => (c1F.mul (dG (b i))).sub (c1G.mul (dF (b i))))
  rw [← sub_eq_zero, ← sInt_sub (G := fun x => F x * Δ G x) (H := fun x => G x * Δ F x)
    (cF.continuousOn.mul (cont_lap cG)) (cG.continuousOn.mul (cont_lap cF))]
  have e1 : sInt (fun x => F x * Δ G x - G x * Δ F x)
      = sInt fun x => ∑ i, dd (fun x => F x * dd G (b i) x - G x * dd F (b i) x) (b i) x := by
    refine sInt_congr fun x hx => ?_
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    rw [lap_eq b (cdOn_at cF hx0), lap_eq b (cdOn_at cG hx0), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have a1 := HasDD.of (cdOn_diff c1F (by simp) hx0) (b i)
    have a2 := HasDD.of (cdOn_diff c1G (by simp) hx0) (b i)
    have a3 := HasDD.of (cdOn_diff (dF (b i)) (by simp) hx0) (b i)
    have a4 := HasDD.of (cdOn_diff (dG (b i)) (by simp) hx0) (b i)
    rw [((a1.mul a4).sub (a2.mul a3)).eq]; ring
  rw [e1, h]
  have : sInt (fun x => ∑ i, ⟪x, b i⟫ * (F x * dd G (b i) x - G x * dd F (b i) x))
      = sInt fun _ : V => (0 : ℝ) := by
    refine sInt_congr fun x hx => ?_
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    have s1 := sum_inner_dd' b F x x
    have s2 := sum_inner_dd' b G x x
    rw [hF.euler (cdOn_diff c1F (by simp) hx0)] at s1
    rw [hG.euler (cdOn_diff c1G (by simp) hx0)] at s2
    calc _ = F x * (∑ i, ⟪x, b i⟫ * dd G (b i) x) - G x * ∑ i, ⟪x, b i⟫ * dd F (b i) x := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [s1, s2]; ring
  rw [this]; simp [sInt]

/-- The first moment of the surface function vanishes. -/
theorem sInt_inner_lap [Nontrivial V] {F : V → ℝ} (hF : Homog 1 F) (cF : ContDiffOn ℝ 2 F {0}ᶜ)
    (e : V) : sInt (fun x => ⟪x, e⟫ * Δ F x) = 0 := by
  rw [← green_sphere hF (homog_inner e) cF (cdOn_inner e)]
  have : sInt (fun x => F x * Δ (fun x : V => ⟪x, e⟫) x) = sInt fun _ : V => (0 : ℝ) := by
    refine sInt_congr fun x hx => ?_
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    rw [lap_eq (stdOrthonormalBasis ℝ V) (cdOn_at (cdOn_inner e) hx0)]
    have : ∀ a, dd (fun x : V => ⟪x, e⟫) a = fun _ => ⟪a, e⟫ := fun a => funext fun y => dd_inner _ _ _
    simp [this, dd_const]
  rw [this]; simp [sInt]

theorem sInt_comb (n : ℝ) {f1 f2 f3 f4 f5 f6 f7 : V → ℝ} (h1 : ContinuousOn f1 {0}ᶜ)
    (h2 : ContinuousOn f2 {0}ᶜ) (h3 : ContinuousOn f3 {0}ᶜ) (h4 : ContinuousOn f4 {0}ᶜ)
    (h5 : ContinuousOn f5 {0}ᶜ) (h6 : ContinuousOn f6 {0}ᶜ) (h7 : ContinuousOn f7 {0}ᶜ) :
    sInt (fun x => (f1 x - 2 * f2 x) + ((f3 x - n * f4 x) + ((f5 x - n * f6 x) + f7 x)))
      = (sInt f1 - 2 * sInt f2) + ((sInt f3 - n * sInt f4) + ((sInt f5 - n * sInt f6) + sInt f7)) := by
  have m : ∀ (c : ℝ) {f : V → ℝ}, ContinuousOn f {0}ᶜ → ContinuousOn (fun x => c * f x) {0}ᶜ :=
    fun c f h => continuousOn_const.mul h
  have a56 : ContinuousOn (fun x => f5 x - n * f6 x) {0}ᶜ := h5.sub (m n h6)
  have a34 : ContinuousOn (fun x => f3 x - n * f4 x) {0}ᶜ := h3.sub (m n h4)
  have a12 : ContinuousOn (fun x => f1 x - 2 * f2 x) {0}ᶜ := h1.sub (m 2 h2)
  have a57 : ContinuousOn (fun x => (f5 x - n * f6 x) + f7 x) {0}ᶜ := a56.add h7
  have a37 : ContinuousOn (fun x => (f3 x - n * f4 x) + ((f5 x - n * f6 x) + f7 x)) {0}ᶜ :=
    a34.add a57
  rw [sInt_add a12 a37, sInt_add a34 a57, sInt_add a56 h7, sInt_sub h1 (m 2 h2),
    sInt_sub h3 (m n h4), sInt_sub h5 (m n h6), sInt_const_mul, sInt_const_mul, sInt_const_mul]

/-- Rank-one energy inequality, using only convexity. -/
theorem rankOne_energy [Nontrivial V] {F : V → ℝ} (hF : SupportC2 F) {e : V} (he : ‖e‖ = 1) :
    2 * sInt (fun x => ⟪x, e⟫ * dd F e x * Δ F x) ≤ sInt fun x => F x * Δ F x := by
  let b := stdOrthonormalBasis ℝ V
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (finrank ℝ V : ℝ) := ⟨_, rfl⟩
  have hh := hF.hom
  have cF := hF.smooth
  have c1F := cF.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have dF := fun a => cdOn_dd (k := 1) cF (by norm_num) a
  have ci : ∀ a : V, ContDiffOn ℝ 1 (fun x : V => ⟪x, a⟫) {0}ᶜ := cdOn_inner
  have cn : ContDiffOn ℝ 1 (fun x : V => ‖x‖ ^ 2) {0}ᶜ := (contDiff_norm_sq ℝ).contDiffOn
  have hon : Homog 2 fun x : V => ‖x‖ ^ 2 := by
    intro r hr x; simp [norm_smul, mul_pow]
  have he2 : ∑ i, ⟪b i, e⟫ * ⟪b i, e⟫ = 1 := by
    have := sum_inner_sq b e
    rw [he] at this
    simpa [real_inner_comm] using this
  have hcard : ∑ _i : Fin (finrank ℝ V), (1 : ℝ) = n := by simp [hn]
  -- squared gradient
  let gs : V → ℝ := fun x => ∑ i, dd F (b i) x * dd F (b i) x
  have cgs : ContDiffOn ℝ 1 gs {0}ᶜ := ContDiffOn.sum fun i _ => (dF (b i)).mul (dF (b i))
  have hgs : Homog 0 gs := Homog.sum _ fun i _ => ((hh.dd (b i)).mul (hh.dd (b i))).congr_deg (by ring)
  -- first identity
  let P : V → ℝ := fun x => n * (⟪x, e⟫ * ⟪x, e⟫) - ‖x‖ ^ 2
  let P' : V → V → ℝ := fun a x => 2 * n * ⟪a, e⟫ * ⟪x, e⟫ - 2 * ⟪x, a⟫
  have cP : ContDiffOn ℝ 1 P {0}ᶜ := (contDiffOn_const.mul ((ci e).mul (ci e))).sub cn
  have cP' : ∀ a, ContDiffOn ℝ 1 (P' a) {0}ᶜ := fun a =>
    (contDiffOn_const.mul (ci e)).sub (contDiffOn_const.mul (ci a))
  have hP : Homog 2 P := (Homog.const_mul n (((homog_inner e).mul (homog_inner e)).congr_deg
    (by norm_num))).sub hon
  have hP' : ∀ a, Homog 1 (P' a) := fun a =>
    ((homog_inner e).const_mul _).sub ((homog_inner a).const_mul _)
  have hA := sInt_divSum b (q := 3)
    (H := fun i x => P x * (F x * dd F (b i) x) - 1 / 2 * ((F x * F x) * P' (b i) x))
    (fun i => ((hP.mul (hh.mul (hh.dd (b i)))).congr_deg (by norm_num)).sub
      ((((hh.mul hh).mul (hP' (b i))).congr_deg (by norm_num)).const_mul _))
    (fun i => (cP.mul (c1F.mul (dF (b i)))).sub
      (contDiffOn_const.mul ((c1F.mul c1F).mul (cP' (b i)))))
  have hB := sInt_div (q := 1) (H := fun x => ⟪x, e⟫ * gs x)
    (((homog_inner e).mul hgs).congr_deg (by ring)) ((ci e).mul cgs) e
  -- second identity
  have hC : ∀ i j, sInt (fun x => dd (fun x => (⟪x, e⟫ * ⟪x, e⟫) * dd F (b i) x) (b i) x
        * dd (dd F (b j)) (b j) x
        - dd (fun x => (⟪x, e⟫ * ⟪x, e⟫) * dd F (b i) x) (b j) x * dd (dd F (b j)) (b i) x)
      = n * sInt fun x => ⟪x, b i⟫ * ((⟪x, e⟫ * ⟪x, e⟫ * dd F (b i) x) * dd (dd F (b j)) (b j) x)
        - ⟪x, b j⟫ * ((⟪x, e⟫ * ⟪x, e⟫ * dd F (b i) x) * dd (dd F (b j)) (b i) x) := by
    intro i j
    have := sphere_curl (p := 2) (q := 0) (f := fun x => (⟪x, e⟫ * ⟪x, e⟫) * dd F (b i) x)
      (g := dd F (b j)) ((((homog_inner e).mul (homog_inner e)).mul (hh.dd (b i))).congr_deg
        (by norm_num)) ((hh.dd (b j)).congr_deg (by norm_num)) (((ci e).mul (ci e)).mul (dF (b i)))
      (dF (b j)) (b i) (b j)
    rw [show (finrank ℝ V : ℝ) + (2 + 0 - 1) - 1 = n by rw [hn]; ring] at this
    exact this
  -- continuity
  have k0 := cF.continuousOn
  have k1 := fun a => (dF a).continuousOn
  have k2 := fun a a' => cont_dd (dF a) a'
  have ki : ∀ a : V, ContinuousOn (fun x : V => ⟪x, a⟫) {0}ᶜ := fun a => (ci a).continuousOn
  have kL := cont_lap cF
  let ψ : V → ℝ := fun x => ⟪x, e⟫ * ⟪x, e⟫
  have cψ : ContDiffOn ℝ 1 ψ {0}ᶜ := (ci e).mul (ci e)
  have kf := fun i a => cont_dd (cψ.mul (dF (b i))) a
  have kψ := cψ.continuousOn
  have hC' : sInt (fun x => ∑ i, ∑ j, (dd (fun x => ψ x * dd F (b i) x) (b i) x
        * dd (dd F (b j)) (b j) x
        - dd (fun x => ψ x * dd F (b i) x) (b j) x * dd (dd F (b j)) (b i) x))
      = n * sInt fun x => ∑ i, ∑ j, (⟪x, b i⟫ * ((ψ x * dd F (b i) x) * dd (dd F (b j)) (b j) x)
        - ⟪x, b j⟫ * ((ψ x * dd F (b i) x) * dd (dd F (b j)) (b i) x)) := by
    have q1 : ∀ i j, ContinuousOn (fun x => dd (fun x => ψ x * dd F (b i) x) (b i) x
        * dd (dd F (b j)) (b j) x
        - dd (fun x => ψ x * dd F (b i) x) (b j) x * dd (dd F (b j)) (b i) x) {0}ᶜ := fun i j =>
      ((kf i _).mul (k2 _ _)).sub ((kf i _).mul (k2 _ _))
    have q2 : ∀ i j, ContinuousOn (fun x => ⟪x, b i⟫ * ((ψ x * dd F (b i) x)
        * dd (dd F (b j)) (b j) x)
        - ⟪x, b j⟫ * ((ψ x * dd F (b i) x) * dd (dd F (b j)) (b i) x)) {0}ᶜ := fun i j =>
      ((ki _).mul ((kψ.mul (k1 _)).mul (k2 _ _))).sub ((ki _).mul ((kψ.mul (k1 _)).mul (k2 _ _)))
    rw [sInt_sum _ fun i _ => continuousOn_finsetSum _ fun j _ => q1 i j,
      sInt_sum _ fun i _ => continuousOn_finsetSum _ fun j _ => q2 i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sInt_sum _ fun j _ => q1 i j, sInt_sum _ fun j _ => q2 i j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hC i j
  -- pointwise evaluation
  have ev : ∀ x : V, ‖x‖ = 1 → ∃ T dg : ℝ, 0 ≤ T ∧
      (∑ i, dd (fun x => P x * (F x * dd F (b i) x) - 1 / 2 * ((F x * F x) * P' (b i) x)) (b i) x
        = (n * (⟪x, e⟫ * ⟪x, e⟫) - 1) * (F x * Δ F x + gs x)) ∧
      (∑ i, ⟪x, b i⟫ * (P x * (F x * dd F (b i) x) - 1 / 2 * ((F x * F x) * P' (b i) x)) = 0) ∧
      dd (fun x => ⟪x, e⟫ * gs x) e x = gs x + ⟪x, e⟫ * dg ∧
      (∑ i, ∑ j, (dd (fun x => ψ x * dd F (b i) x) (b i) x * dd (dd F (b j)) (b j) x
        - dd (fun x => ψ x * dd F (b i) x) (b j) x * dd (dd F (b j)) (b i) x)
        = ψ x * T + 2 * (⟪x, e⟫ * dd F e x * Δ F x) - ⟪x, e⟫ * dg) ∧
      (∑ i, ∑ j, (⟪x, b i⟫ * ((ψ x * dd F (b i) x) * dd (dd F (b j)) (b j) x)
        - ⟪x, b j⟫ * ((ψ x * dd F (b i) x) * dd (dd F (b j)) (b i) x))
        = ψ x * (F x * Δ F x)) := by
    intro x hx
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    have a0 := cdOn_diff c1F (by simp) hx0
    have a1 := fun a => cdOn_diff (dF a) (by simp) hx0
    have ai : ∀ a : V, DifferentiableAt ℝ (fun x : V => ⟪x, a⟫) x := fun a =>
      cdOn_diff (ci a) (by simp) hx0
    have aP := cdOn_diff cP (by simp) hx0
    have aP' := fun a => cdOn_diff (cP' a) (by simp) hx0
    have aψ := cdOn_diff cψ (by simp) hx0
    have hs := cdOn_at cF hx0
    have L := lap_eq b hs
    have E1 : ∑ i, ⟪x, b i⟫ * dd F (b i) x = F x := by
      rw [sum_inner_dd' b F x x, hh.euler a0, one_mul]
    have dP : ∀ a, dd P a x = P' a x := by
      intro a
      have hi := HasDD.inner e a x
      refine (((hi.mul hi).cmul n).sub (HasDD.normsq a x)).eq.trans ?_
      simp only [P']; ring
    have dP' : ∀ a, dd (P' a) a x = 2 * n * (⟪a, e⟫ * ⟪a, e⟫) - 2 * ⟪a, a⟫ := by
      intro a
      refine (((HasDD.inner e a x).cmul _).sub ((HasDD.inner a a x).cmul _)).eq.trans ?_
      ring
    have dψ : ∀ a, dd ψ a x = 2 * ⟪x, e⟫ * ⟪a, e⟫ := by
      intro a
      have hi := HasDD.inner e a x
      refine (hi.mul hi).eq.trans ?_
      ring
    refine ⟨∑ i, ∑ j, (dd (dd F (b i)) (b i) x * dd (dd F (b j)) (b j) x
      - dd (dd F (b i)) (b j) x * dd (dd F (b j)) (b i) x),
      2 * ∑ i, dd F (b i) x * dd (dd F (b i)) e x, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      have := hess_sq_le hF.convex cF hx0 (b i) (b j)
      rw [dd_comm hs (b j) (b i)]; nlinarith
    · have : ∀ i, dd (fun x => P x * (F x * dd F (b i) x) - 1 / 2 * ((F x * F x) * P' (b i) x))
          (b i) x = P x * (F x * dd (dd F (b i)) (b i) x + dd F (b i) x * dd F (b i) x)
            - F x * F x * (n * (⟪b i, e⟫ * ⟪b i, e⟫) - 1) := by
        intro i
        have h0 := HasDD.of a0 (b i)
        have h1 := HasDD.of (a1 (b i)) (b i)
        have hP := HasDD.of aP (b i)
        have hP' := HasDD.of (aP' (b i)) (b i)
        refine ((hP.mul (h0.mul h1)).sub (((h0.mul h0).mul hP').cmul _)).eq.trans ?_
        rw [dP, dP', b.inner_eq_one i]
        ring
      simp only [this]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← L, Finset.sum_sub_distrib, ← Finset.mul_sum, he2, hcard]
      simp only [P, hx, gs]; ring
    · have : ∀ i, ⟪x, b i⟫ * (P x * (F x * dd F (b i) x) - 1 / 2 * ((F x * F x) * P' (b i) x))
          = P x * F x * (⟪x, b i⟫ * dd F (b i) x)
            - F x * F x * (n * ⟪x, e⟫ * (⟪x, b i⟫ * ⟪b i, e⟫) - ⟪x, b i⟫ * ⟪x, b i⟫) := by
        intro i; simp only [P']; ring
      simp only [this]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, E1, Finset.sum_sub_distrib,
        ← Finset.mul_sum, b.sum_inner_mul_inner, sum_inner_sq b x]
      simp only [P]; ring
    · have ag := cdOn_diff cgs (by simp) hx0
      rw [((HasDD.inner e e x).mul (HasDD.of ag e)).eq, real_inner_self_eq_norm_sq, he]
      have : dd gs e x = 2 * ∑ i, dd F (b i) x * dd (dd F (b i)) e x := by
        refine (HasDD.sum _ fun i _ =>
          (HasDD.of (a1 (b i)) e).mul (HasDD.of (a1 (b i)) e)).eq.trans ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this]; ring
    · have s1 : ∀ i, ∑ j, ⟪b j, e⟫ * dd (dd F (b j)) (b i) x = dd (dd F (b i)) e x := by
        intro i
        rw [← sum_inner_dd b (dd F (b i)) e x]
        exact Finset.sum_congr rfl fun j _ => by rw [dd_comm hs]
      have s2 := sum_inner_dd b F e x
      have : ∀ i j, dd (fun x => ψ x * dd F (b i) x) (b i) x * dd (dd F (b j)) (b j) x
          - dd (fun x => ψ x * dd F (b i) x) (b j) x * dd (dd F (b j)) (b i) x
          = ψ x * (dd (dd F (b i)) (b i) x * dd (dd F (b j)) (b j) x
              - dd (dd F (b i)) (b j) x * dd (dd F (b j)) (b i) x)
            + (2 * ⟪x, e⟫ * (⟪b i, e⟫ * dd F (b i) x) * dd (dd F (b j)) (b j) x
              - 2 * ⟪x, e⟫ * dd F (b i) x * (⟪b j, e⟫ * dd (dd F (b j)) (b i) x)) := by
        intro i j
        rw [dd_mul aψ (a1 _), dd_mul aψ (a1 _), dψ, dψ]; ring
      have r1 : ∀ i, ∑ j, (dd (fun x => ψ x * dd F (b i) x) (b i) x * dd (dd F (b j)) (b j) x
          - dd (fun x => ψ x * dd F (b i) x) (b j) x * dd (dd F (b j)) (b i) x)
          = ψ x * (∑ j, (dd (dd F (b i)) (b i) x * dd (dd F (b j)) (b j) x
              - dd (dd F (b i)) (b j) x * dd (dd F (b j)) (b i) x))
            + (2 * ⟪x, e⟫ * Δ F x * (⟪b i, e⟫ * dd F (b i) x)
              - 2 * ⟪x, e⟫ * (dd F (b i) x * dd (dd F (b i)) e x)) := by
        intro i
        rw [Finset.sum_congr rfl fun j _ => this i j, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← L, s1]
        ring
      rw [Finset.sum_congr rfl fun i _ => r1 i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, s2]
      ring
    · have s1 : ∀ i, ∑ j, ⟪x, b j⟫ * dd (dd F (b j)) (b i) x = 0 := by
        intro i
        rw [← hess_radial hh cF hx0 (b i), ← sum_inner_dd' b (dd F (b i)) x x]
        exact Finset.sum_congr rfl fun j _ => by rw [dd_comm hs]
      have : ∀ i j, ⟪x, b i⟫ * ((ψ x * dd F (b i) x) * dd (dd F (b j)) (b j) x)
          - ⟪x, b j⟫ * ((ψ x * dd F (b i) x) * dd (dd F (b j)) (b i) x)
          = ψ x * (⟪x, b i⟫ * dd F (b i) x) * dd (dd F (b j)) (b j) x
            - ψ x * dd F (b i) x * (⟪x, b j⟫ * dd (dd F (b j)) (b i) x) := by
        intro i j; ring
      have r1 : ∀ i, ∑ j, (⟪x, b i⟫ * ((ψ x * dd F (b i) x) * dd (dd F (b j)) (b j) x)
          - ⟪x, b j⟫ * ((ψ x * dd F (b i) x) * dd (dd F (b j)) (b i) x))
          = ψ x * Δ F x * (⟪x, b i⟫ * dd F (b i) x) := by
        intro i
        rw [Finset.sum_congr rfl fun j _ => this i j, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, ← L, s1]
        ring
      rw [Finset.sum_congr rfl fun i _ => r1 i, ← Finset.mul_sum, E1]
      ring
  -- assembly
  have kgs := cgs.continuousOn
  have kB := cont_dd (H := fun x => ⟪x, e⟫ * gs x) ((ci e).mul cgs) e
  have kFL : ContinuousOn (fun x => F x * Δ F x) {0}ᶜ := k0.mul kL
  have kaL : ContinuousOn (fun x => ⟪x, e⟫ * dd F e x * Δ F x) {0}ᶜ := ((ki e).mul (k1 e)).mul kL
  have kcc : ContinuousOn (fun x => ∑ i, ∑ j, (dd (fun x => ψ x * dd F (b i) x) (b i) x
        * dd (dd F (b j)) (b j) x
        - dd (fun x => ψ x * dd F (b i) x) (b j) x * dd (dd F (b j)) (b i) x)) {0}ᶜ :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((kf i _).mul (k2 _ _)).sub ((kf i _).mul (k2 _ _))
  have hA' : sInt (fun x => (n * (⟪x, e⟫ * ⟪x, e⟫) - 1) * (F x * Δ F x + gs x)) = 0 := by
    rw [← sInt_congr fun x hx => (ev x hx).choose_spec.choose_spec.2.1, hA,
      sInt_congr (H := fun _ => 0) fun x hx => (ev x hx).choose_spec.choose_spec.2.2.1]
    simp [sInt]
  have hC2 := hC'
  rw [sInt_congr (fun x hx => (ev x hx).choose_spec.choose_spec.2.2.2.2.2)] at hC2
  rw [show (finrank ℝ V : ℝ) + 1 - 1 = n by rw [hn]; ring] at hB
  have kA : ContinuousOn (fun x => (n * (⟪x, e⟫ * ⟪x, e⟫) - 1) * (F x * Δ F x + gs x)) {0}ᶜ :=
    ((continuousOn_const.mul ((ki e).mul (ki e))).sub continuousOn_const).mul (kFL.add kgs)
  have k5 : ContinuousOn (fun x => ψ x * (F x * Δ F x)) {0}ᶜ := kψ.mul kFL
  have k6 : ContinuousOn (fun x => ⟪x, e⟫ * (⟪x, e⟫ * gs x)) {0}ᶜ := (ki e).mul ((ki e).mul kgs)
  have fin : 0 ≤ sInt (fun x => F x * Δ F x) - 2 * sInt (fun x => ⟪x, e⟫ * dd F e x * Δ F x) := by
    have e1 : sInt (fun x => F x * Δ F x) - 2 * sInt (fun x => ⟪x, e⟫ * dd F e x * Δ F x)
        = sInt fun x => (F x * Δ F x - 2 * (⟪x, e⟫ * dd F e x * Δ F x))
          + ((∑ i, ∑ j, (dd (fun x => ψ x * dd F (b i) x) (b i) x * dd (dd F (b j)) (b j) x
            - dd (fun x => ψ x * dd F (b i) x) (b j) x * dd (dd F (b j)) (b i) x)
              - n * (ψ x * (F x * Δ F x)))
          + ((dd (fun x => ⟪x, e⟫ * gs x) e x - n * (⟪x, e⟫ * (⟪x, e⟫ * gs x)))
          + (n * (⟪x, e⟫ * ⟪x, e⟫) - 1) * (F x * Δ F x + gs x))) := by
      refine Eq.trans ?_ (sInt_comb n kFL kaL kcc k5 kB k6 kA).symm
      rw [hA', hC2, hB]
      ring
    rw [e1]
    refine sInt_nonneg fun x hx => ?_
    obtain ⟨T, dg, hT, -, -, h3, h4, -⟩ := ev x hx
    rw [h3, h4]
    have : 0 ≤ ψ x * T := mul_nonneg (mul_self_nonneg _) hT
    simp only [ψ] at this ⊢
    linarith
  linarith

/-- Weighted moment identity for powers. -/
theorem power_moment [Nontrivial V] {F : V → ℝ} (hh : Homog 1 F) (hpos : ∀ x, x ≠ 0 → 0 < F x)
    (cF : ContDiffOn ℝ 1 F {0}ᶜ) {e : V} (he : ‖e‖ = 1) (p : ℝ) :
    sInt (fun x => F x ^ p + p * (⟪x, e⟫ * dd F e x * F x ^ (p - 1)))
      = (finrank ℝ V + p) * sInt fun x => ⟪x, e⟫ ^ 2 * F x ^ p := by
  have cp : ContDiffOn ℝ 1 (fun x => F x ^ p) {0}ᶜ := cF.rpow_const_of_ne fun x hx => (hpos x hx).ne'
  have hp : Homog p fun x => F x ^ p := by
    intro r hr x
    rcases eq_or_ne x 0 with rfl | hx
    · have h0 : F 0 = 0 := by
        have := hh 2 (by norm_num) 0
        rw [smul_zero, Real.rpow_one] at this; linarith
      simp only [smul_zero, h0]
      rcases eq_or_ne p 0 with rfl | hp
      · simp
      · rw [Real.zero_rpow hp, mul_zero]
    · simp only
      rw [hh r hr x, Real.rpow_one, Real.mul_rpow hr.le (hpos x hx).le]
  have h := sInt_div (q := 1 + p) (H := fun x => ⟪x, e⟫ * F x ^ p) ((homog_inner e).mul hp)
    ((cdOn_inner e).mul cp) e
  rw [show (finrank ℝ V : ℝ) + (1 + p) - 1 = finrank ℝ V + p by ring] at h
  rw [sInt_congr (G := fun x => ⟪x, e⟫ ^ 2 * F x ^ p) (H := fun x => ⟪x, e⟫ * (⟪x, e⟫ * F x ^ p))
    (fun x _ => by ring), ← h]
  refine sInt_congr fun x hx => ?_
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  rw [dd_mul (cdOn_diff (cdOn_inner (k := 1) e) (by simp) hx0) (cdOn_diff cp (by simp) hx0),
    dd_inner, real_inner_self_eq_norm_sq, he,
    dd_comp (φ := fun t => t ^ p) (Real.hasDerivAt_rpow_const (Or.inl (hpos x hx0).ne'))
      (cdOn_diff cF (by simp) hx0)]
  ring

/-- `t ↦ (t₊)^(p+1)` is `C¹` for `p > 0`. -/
theorem hasDerivAt_posPart_rpow {p : ℝ} (hp : 0 < p) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0) ^ (p + 1)) ((p + 1) * (max t 0) ^ p) t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [max_eq_right h.le, Real.zero_rpow hp.ne', mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with s hs
    rw [max_eq_right (le_of_lt hs), Real.zero_rpow (by linarith)]
  · rw [max_self, Real.zero_rpow hp.ne', mul_zero, hasDerivAt_iff_isLittleO]
    simp only [max_self, Real.zero_rpow (show p + 1 ≠ 0 by linarith), sub_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have : ∀ᶠ s : ℝ in 𝓝 0, |s| ^ p < c := by
      have : ContinuousAt (fun s : ℝ => |s| ^ p) 0 :=
        (continuous_abs.continuousAt).rpow_const (Or.inr hp.le)
      exact this.eventually_lt continuousAt_const (by simpa [Real.zero_rpow hp.ne'] using hc)
    filter_upwards [this] with s hs
    have h0 : 0 ≤ max s 0 := le_max_right _ _
    have h1 : max s 0 ≤ |s| := max_le (le_abs_self s) (abs_nonneg s)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 _),
      Real.rpow_add_one' h0 (by linarith)]
    exact mul_le_mul ((Real.rpow_le_rpow h0 h1 hp.le).trans hs.le) h1 h0 hc.le
  · have := Real.hasDerivAt_rpow_const (x := t) (p := p + 1) (Or.inl h.ne')
    rw [max_eq_left h.le]
    rw [add_sub_cancel_right] at this
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with s hs
    rw [max_eq_left (le_of_lt hs)]

theorem half_moment [Nontrivial V] {e : V} (he : ‖e‖ = 1) {p : ℝ} (hp : 0 < p) :
    (p + 1) * sInt (fun x : V => (max ⟪x, e⟫ 0) ^ p)
      = (finrank ℝ V + p) * sInt fun x : V => ⟪x, e⟫ ^ 2 * (max ⟪x, e⟫ 0) ^ p := by
  have cφ : ContDiff ℝ 1 fun t : ℝ => (max t 0) ^ (p + 1) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hasDerivAt_posPart_rpow hp t).differentiableAt, ?_⟩
    rw [show deriv (fun t : ℝ => (max t 0) ^ (p + 1)) = fun t => (p + 1) * (max t 0) ^ p from
      funext fun t => (hasDerivAt_posPart_rpow hp t).deriv]
    exact continuous_const.mul ((continuous_id.max continuous_const).rpow_const fun _ => Or.inr hp.le)
  have hh : Homog (p + 1) fun x : V => (max ⟪x, e⟫ 0) ^ (p + 1) := by
    intro r hr x
    simp only [real_inner_smul_left]
    rw [show max (r * ⟪x, e⟫) 0 = r * max ⟪x, e⟫ 0 by rw [mul_max_of_nonneg _ _ hr.le, mul_zero],
      Real.mul_rpow hr.le (le_max_right _ _)]
  have h := sInt_div hh (cφ.comp (contDiff_id.inner ℝ contDiff_const)).contDiffOn e
  rw [show (finrank ℝ V : ℝ) + (p + 1) - 1 = finrank ℝ V + p by ring] at h
  rw [← sInt_const_mul]
  rw [sInt_congr (H := dd (fun x : V => (max ⟪x, e⟫ 0) ^ (p + 1)) e), h]
  · congr 1
    refine sInt_congr fun x _ => ?_
    rw [Real.rpow_add_one' (le_max_right _ _) (by linarith)]
    rcases le_total ⟪x, e⟫ 0 with h | h
    · rw [max_eq_right h]; ring_nf; simp [Real.zero_rpow hp.ne']
    · rw [max_eq_left h]; ring
  · intro x hx
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    rw [dd_comp (φ := fun t => (max t 0) ^ (p + 1)) (hasDerivAt_posPart_rpow hp _)
      (cdOn_diff (cdOn_inner (k := 1) e) (by simp) hx0), dd_inner, real_inner_self_eq_norm_sq, he]
    ring

end CriticalCurvature
end
