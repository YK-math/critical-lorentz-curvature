module

public import CriticalCurvature.SphereDiv
public import CriticalCurvature.Endpoint
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Support functions of class `C²` and their second-order calculus

`SupportC2 F` says that `F` is the one-homogeneous extension of a positive `C²` support function.
All second derivatives are expressed with iterated directional derivatives `dd (dd F a) b`.
-/

@[expose] public section

open MeasureTheory Set Metric Module Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Laplacian

namespace CriticalCurvature

section calculus
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem punct_open : IsOpen ({0}ᶜ : Set V) := isOpen_compl_singleton

theorem SupportC2.isGauge {F : V → ℝ} (h : SupportC2 F) : IsGauge F :=
  ⟨h.convex, h.homog, h.pos, fun x hx =>
    (h.smooth.contDiffAt (punct_open.mem_nhds hx)).differentiableAt (by simp)⟩

theorem SupportC2.hom {F : V → ℝ} (h : SupportC2 F) : Homog 1 F := by
  intro r hr x; rw [Real.rpow_one]; exact h.homog r hr x

theorem cdOn_dd {k l : ℕ∞ω} {H : V → ℝ} (h : ContDiffOn ℝ l H {0}ᶜ) (hk : k + 1 ≤ l) (e : V) :
    ContDiffOn ℝ k (dd H e) {0}ᶜ :=
  (h.fderiv_of_isOpen punct_open hk).clm_apply contDiffOn_const

theorem cdOn_at {k : ℕ∞ω} {H : V → ℝ} (h : ContDiffOn ℝ k H {0}ᶜ) {x : V} (hx : x ≠ 0) :
    ContDiffAt ℝ k H x := h.contDiffAt (punct_open.mem_nhds hx)

theorem cdOn_diff {k : ℕ∞ω} {H : V → ℝ} (h : ContDiffOn ℝ k H {0}ᶜ) (hk : k ≠ 0) {x : V}
    (hx : x ≠ 0) : DifferentiableAt ℝ H x := (cdOn_at h hx).differentiableAt hk

theorem cdOn_inner {k : ℕ∞ω} (e : V) : ContDiffOn ℝ k (fun x : V => ⟪x, e⟫) {0}ᶜ :=
  (contDiff_id.inner ℝ contDiff_const).contDiffOn

theorem dd_congr {F G : V → ℝ} {x : V} (h : F =ᶠ[𝓝 x] G) (e : V) : dd F e x = dd G e x := by
  unfold dd; rw [h.fderiv_eq]

theorem dd_eventuallyEq {F G : V → ℝ} {x : V} (h : F =ᶠ[𝓝 x] G) (e : V) :
    dd F e =ᶠ[𝓝 x] dd G e := by
  filter_upwards [h.eventuallyEq_nhds] with y hy using dd_congr hy e

theorem dd_add {f g : V → ℝ} {x : V} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (e : V) : dd (fun y => f y + g y) e x = dd f e x + dd g e x := by
  unfold dd; rw [fderiv_fun_add hf hg]; simp

theorem dd_sub {f g : V → ℝ} {x : V} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (e : V) : dd (fun y => f y - g y) e x = dd f e x - dd g e x := by
  unfold dd; rw [fderiv_fun_sub hf hg]; simp

theorem dd_const_mul {f : V → ℝ} {x : V} (hf : DifferentiableAt ℝ f x) (c : ℝ) (e : V) :
    dd (fun y => c * f y) e x = c * dd f e x := by
  unfold dd; rw [fderiv_const_mul hf]; simp

theorem dd_const (c : ℝ) (e x : V) : dd (fun _ => c) e x = 0 := by
  unfold dd; simp

theorem dd_sum {ι : Type*} (s : Finset ι) {f : ι → V → ℝ} {x : V}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (e : V) :
    dd (fun y => ∑ i ∈ s, f i y) e x = ∑ i ∈ s, dd (f i) e x := by
  unfold dd; rw [fderiv_fun_sum hf]; simp

theorem dd_inner (a e x : V) : dd (fun y : V => ⟪y, a⟫) e x = ⟪e, a⟫ := by
  unfold dd
  have : (fun y : V => ⟪y, a⟫) = innerSL ℝ a := by
    funext y; simp [real_inner_comm]
  rw [this, ContinuousLinearMap.fderiv]; simp [real_inner_comm]

theorem dd_normsq (e x : V) : dd (fun y : V => ‖y‖ ^ 2) e x = 2 * ⟪x, e⟫ := by
  unfold dd
  rw [(hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv]; simp

/-- Chain rule with a scalar outer function. -/
theorem dd_comp {φ : ℝ → ℝ} {f : V → ℝ} {x : V} {φ' : ℝ} (hφ : HasDerivAt φ φ' (f x))
    (hf : DifferentiableAt ℝ f x) (e : V) : dd (fun y => φ (f y)) e x = φ' * dd f e x := by
  unfold dd
  have := (HasDerivAt.comp_hasFDerivAt (h₂ := φ) (f := f) x hφ hf.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => φ (f y)) x = _ at this
  rw [this]; simp

theorem dd_smul_dir (F : V → ℝ) (c : ℝ) (e x : V) : dd F (c • e) x = c * dd F e x := by
  simp [dd]

theorem dd_add_dir (F : V → ℝ) (a b x : V) : dd F (a + b) x = dd F a x + dd F b x := by
  simp [dd]

theorem dd_dd_eq {F : V → ℝ} {x : V} (h : ContDiffAt ℝ 2 F x) (a b : V) :
    dd (dd F a) b x = fderiv ℝ (fderiv ℝ F) x b a := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have : dd F a = fun y => fderiv ℝ F y a := rfl
  rw [dd, this, fderiv_clm_apply hd (differentiableAt_const a)]
  simp

theorem dd_comm {F : V → ℝ} {x : V} (h : ContDiffAt ℝ 2 F x) (a b : V) :
    dd (dd F a) b x = dd (dd F b) a x := by
  rw [dd_dd_eq h, dd_dd_eq h]
  exact h.isSymmSndFDerivAt (by simp) b a

theorem dd_dd_add_left {F : V → ℝ} {x : V} (h : ContDiffAt ℝ 2 F x) (a a' b : V) :
    dd (dd F (a + a')) b x = dd (dd F a) b x + dd (dd F a') b x := by
  simp [dd_dd_eq h]

theorem dd_dd_smul_left {F : V → ℝ} {x : V} (h : ContDiffAt ℝ 2 F x) (c : ℝ) (a b : V) :
    dd (dd F (c • a)) b x = c * dd (dd F a) b x := by
  simp [dd_dd_eq h]

theorem clm_lin (S T : V →L[ℝ] ℝ) (t : ℝ) (a : V) : (S + t • T) a = S a + t * T a := rfl

theorem sum_inner_dd {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (F : V → ℝ) (e x : V) :
    ∑ i, ⟪b i, e⟫ * dd F (b i) x = dd F e x := by
  conv_rhs => rw [← b.sum_repr e]
  simp only [dd, map_sum, map_smul, smul_eq_mul, b.repr_apply_apply]

theorem sum_inner_dd' {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (F : V → ℝ) (e x : V) :
    ∑ i, ⟪e, b i⟫ * dd F (b i) x = dd F e x := by
  simp only [← sum_inner_dd b F e x, real_inner_comm]

theorem sum_inner_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (x : V) :
    ∑ i, ⟪x, b i⟫ * ⟪x, b i⟫ = ‖x‖ ^ 2 := by
  have := b.sum_inner_mul_inner x x
  rw [real_inner_self_eq_norm_sq] at this
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (b i) x]

theorem lap_eq {ι : Type*} [Fintype ι] [FiniteDimensional ℝ V] (b : OrthonormalBasis ι ℝ V)
    {F : V → ℝ} {x : V} (h : ContDiffAt ℝ 2 F x) : Δ F x = ∑ i, dd (dd F (b i)) (b i) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis F b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, dd_dd_eq h]
  simp

theorem Homog.lap [FiniteDimensional ℝ V] {q : ℝ} {F : V → ℝ} (hF : Homog q F)
    (h : ContDiffOn ℝ 2 F {0}ᶜ) {r : ℝ} (hr : 0 < r) {x : V} (hx : x ≠ 0) :
    Δ F (r • x) = r ^ (q - 1 - 1) * Δ F x := by
  let b := stdOrthonormalBasis ℝ V
  rw [lap_eq b (cdOn_at h hx), lap_eq b (cdOn_at h (smul_ne_zero hr.ne' hx)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (hF.dd _).dd _ r hr x

theorem cont_lap [FiniteDimensional ℝ V] {F : V → ℝ} (h : ContDiffOn ℝ 2 F {0}ᶜ) :
    ContinuousOn (Δ F) {0}ᶜ := by
  let b := stdOrthonormalBasis ℝ V
  have : ContinuousOn (fun x => ∑ i, dd (dd F (b i)) (b i) x) {0}ᶜ := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (cdOn_dd (k := 0) (cdOn_dd (k := 1) h (by norm_num) (b i)) (by norm_num) (b i)).continuousOn
  exact this.congr fun x hx => lap_eq b (cdOn_at h hx)

/-- For a one-homogeneous function the radial direction is in the kernel of the Hessian. -/
theorem hess_radial {F : V → ℝ} (hF : Homog 1 F) (h : ContDiffOn ℝ 2 F {0}ᶜ) {x : V} (hx : x ≠ 0)
    (a : V) : dd (dd F a) x x = 0 := by
  have := ((hF.dd a).euler (cdOn_diff (cdOn_dd (k := 1) h (by norm_num) a) (by simp) hx))
  rw [this]; ring

/-- Convexity gives a nonnegative Hessian. -/
theorem hess_nonneg {F : V → ℝ} (hc : ConvexOn ℝ univ F) (h : ContDiffOn ℝ 2 F {0}ᶜ) {x : V}
    (hx : x ≠ 0) (v : V) : 0 ≤ dd (dd F v) v x := by
  -- the restriction to the line `x + t v` has a monotone derivative near `0`
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hev : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ≠ 0 := by
    have c : ContinuousAt (fun t : ℝ => x + t • v) 0 := (hl 0).continuousAt
    exact c.eventually_ne (by simpa using hx)
  have hd : ∀ t : ℝ, x + t • v ≠ 0 →
      HasDerivAt (fun t : ℝ => F (x + t • v)) (dd F v (x + t • v)) t := fun t ht =>
    (cdOn_diff h (by simp) ht).hasFDerivAt.comp_hasDerivAt t (hl t)
  have h2 : HasDerivAt (fun t : ℝ => dd F v (x + t • v)) (dd (dd F v) v x) 0 := by
    have := (cdOn_diff (cdOn_dd (k := 1) h (by norm_num) v) (by simp) hx).hasFDerivAt
    have h3 : HasFDerivAt (dd F v) (fderiv ℝ (dd F v) x) (x + (0 : ℝ) • v) := by simpa using this
    exact h3.comp_hasDerivAt 0 (hl 0)
  have hconv : ConvexOn ℝ univ fun t : ℝ => F (x + t • v) := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
    have := hc.2 (mem_univ (x + s • v)) (mem_univ (x + t • v)) ha hb hab
    convert this using 2
    simp only [smul_eq_mul]
    have : x = (a + b) • x := by rw [hab, one_smul]
    nth_rw 1 [this]; module
  refine ge_of_tendsto (h2.tendsto_slope_zero_right) ?_
  have hev' := (hev.filter_mono nhdsWithin_le_nhds : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ≠ 0)
  filter_upwards [hev', self_mem_nhdsWithin] with t ht ht0
  have ht0' : (0 : ℝ) < t := ht0
  have m1 := hconv.le_slope_of_hasDerivAt (mem_univ (0 : ℝ)) (mem_univ t) ht0'
    (hd 0 (by simpa using hx))
  have m2 := hconv.slope_le_of_hasDerivAt (mem_univ (0 : ℝ)) (mem_univ t) ht0' (hd t ht)
  simp only [zero_add, smul_eq_mul]
  exact mul_nonneg (by positivity) (by linarith)

/-- Cauchy–Schwarz for the Hessian of a convex function. -/
theorem hess_sq_le {F : V → ℝ} (hc : ConvexOn ℝ univ F) (h : ContDiffOn ℝ 2 F {0}ᶜ) {x : V}
    (hx : x ≠ 0) (a b : V) :
    dd (dd F a) b x ^ 2 ≤ dd (dd F a) a x * dd (dd F b) b x := by
  have hs := cdOn_at h hx
  have q : ∀ t : ℝ, 0 ≤ dd (dd F b) b x * (t * t) + 2 * dd (dd F a) b x * t + dd (dd F a) a x := by
    intro t
    have := hess_nonneg hc h hx (a + t • b)
    have e : dd (dd F (a + t • b)) (a + t • b) x
        = dd (dd F b) b x * (t * t) + 2 * dd (dd F a) b x * t + dd (dd F a) a x := by
      have s := dd_comm hs a b
      simp only [dd_dd_eq hs] at s ⊢
      simp only [map_add, map_smul, clm_lin, smul_eq_mul]
      linear_combination (-t) * s
    linarith
  have := discrim_le_zero q
  unfold discrim at this
  nlinarith

/-- `f` is differentiable at `x` and its derivative in direction `e` is `d`. -/
structure HasDD {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (f : V → ℝ) (e x : V)
    (d : ℝ) : Prop where
  diff : DifferentiableAt ℝ f x
  eq : dd f e x = d

namespace HasDD
variable {f g : V → ℝ} {e x : V} {d d' : ℝ}

theorem of (h : DifferentiableAt ℝ f x) (e : V) : HasDD f e x (dd f e x) := ⟨h, rfl⟩

theorem add (hf : HasDD f e x d) (hg : HasDD g e x d') :
    HasDD (fun y => f y + g y) e x (d + d') :=
  ⟨hf.diff.fun_add hg.diff, by rw [dd_add hf.diff hg.diff, hf.eq, hg.eq]⟩

theorem sub (hf : HasDD f e x d) (hg : HasDD g e x d') :
    HasDD (fun y => f y - g y) e x (d - d') :=
  ⟨hf.diff.fun_sub hg.diff, by rw [dd_sub hf.diff hg.diff, hf.eq, hg.eq]⟩

theorem mul (hf : HasDD f e x d) (hg : HasDD g e x d') :
    HasDD (fun y => f y * g y) e x (d * g x + f x * d') :=
  ⟨hf.diff.fun_mul hg.diff, by rw [dd_mul hf.diff hg.diff, hf.eq, hg.eq]⟩

theorem cmul (c : ℝ) (hf : HasDD f e x d) : HasDD (fun y => c * f y) e x (c * d) :=
  ⟨hf.diff.const_mul c, by rw [dd_const_mul hf.diff, hf.eq]⟩

theorem const (c : ℝ) (e x : V) : HasDD (fun _ => c) e x 0 :=
  ⟨differentiableAt_const c, dd_const c e x⟩

theorem inner (a e x : V) : HasDD (fun y : V => ⟪y, a⟫) e x ⟪e, a⟫ :=
  ⟨(contDiff_id.inner ℝ contDiff_const (n := 1)).contDiffAt.differentiableAt (by simp),
    dd_inner a e x⟩

theorem normsq (e x : V) : HasDD (fun y : V => ‖y‖ ^ 2) e x (2 * ⟪x, e⟫) :=
  ⟨(contDiff_norm_sq ℝ (n := 1)).contDiffAt.differentiableAt (by simp), dd_normsq e x⟩

theorem comp {φ : ℝ → ℝ} {φ' : ℝ} (hφ : HasDerivAt φ φ' (f x)) (hf : HasDD f e x d) :
    HasDD (fun y => φ (f y)) e x (φ' * d) :=
  ⟨hφ.differentiableAt.comp x hf.diff, by rw [dd_comp hφ hf.diff, hf.eq]⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → V → ℝ} {d : ι → ℝ}
    (h : ∀ i ∈ s, HasDD (f i) e x (d i)) :
    HasDD (fun y => ∑ i ∈ s, f i y) e x (∑ i ∈ s, d i) :=
  ⟨DifferentiableAt.fun_sum fun i hi => (h i hi).diff, by
    rw [dd_sum s (fun i hi => (h i hi).diff)]
    exact Finset.sum_congr rfl fun i hi => (h i hi).eq⟩

theorem congr (hf : HasDD f e x d) (h : d = d') : HasDD f e x d' := h ▸ hf

theorem congr_fun (hf : HasDD f e x d) (h : g =ᶠ[𝓝 x] f) : HasDD g e x d :=
  ⟨hf.diff.congr_of_eventuallyEq h, by rw [dd_congr h, hf.eq]⟩

end HasDD

end calculus

section sphere
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem sphere_cont {G : V → ℝ} (h : ContinuousOn G {0}ᶜ) :
    Continuous fun u : sphere (0 : V) 1 => G u := by
  have := continuousOn_iff_continuous_domRestrict.1 h
  have c : Continuous fun u : sphere (0 : V) 1 => (⟨(u : V), sphere_ne_zero u⟩ : ({0}ᶜ : Set V)) :=
    continuous_subtypeVal.subtype_mk _
  exact this.comp c

theorem sphere_int {G : V → ℝ} (h : ContinuousOn G {0}ᶜ) :
    Integrable (fun u : sphere (0 : V) 1 => G u) (volume : Measure V).toSphere :=
  (sphere_cont h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end sphere

end CriticalCurvature
end
