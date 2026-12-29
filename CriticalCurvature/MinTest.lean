module

public import CriticalCurvature.Basic
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# Second-order calculus for the rigidity argument

Product rule for the Laplacian, commutation with directional derivatives, and the second
derivative test at a local minimum.
-/

@[expose] public section

open Set Metric Module Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Laplacian

namespace CriticalCurvature

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem cdAt_dd {k l : ℕ∞ω} {f : V → ℝ} {x : V} (h : ContDiffAt ℝ l f x) (hk : k + 1 ≤ l) (e : V) :
    ContDiffAt ℝ k (dd f e) x := (h.fderiv_right hk).clm_apply contDiffAt_const

/-- First- and second-order conditions at a local minimum. -/
theorem min_test {N : V → ℝ} {x : V} (cN : ContDiffAt ℝ 2 N x) (h : ∀ᶠ y in 𝓝 x, N x ≤ N y)
    (e : V) : dd N e x = 0 ∧ 0 ≤ dd (dd N e) e x := by
  have hm : IsLocalMin N x := h
  have h1 : dd N e x = 0 := by unfold dd; rw [hm.fderiv_eq_zero]; rfl
  refine ⟨h1, ?_⟩
  by_contra hneg
  push Not at hneg
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • e) e t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const e).const_add x
  have cl : Tendsto (fun t : ℝ => x + t • e) (𝓝 0) (𝓝 x) := by
    have := (hl 0).continuousAt.tendsto
    simpa using this
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ N y := by
    filter_upwards [(cN.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)] with y hy
    exact hy.differentiableAt (by simp)
  let f : ℝ → ℝ := fun t => -N (x + t • e)
  have e1 : deriv f =ᶠ[𝓝 0] fun t => -dd N e (x + t • e) := by
    filter_upwards [cl.eventually hd] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hl t)).neg.deriv
  have d2 : HasDerivAt (fun t : ℝ => -dd N e (x + t • e)) (-dd (dd N e) e x) 0 := by
    have := ((cdAt_dd (k := 1) cN (by norm_num) e).differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (dd N e) (fderiv ℝ (dd N e) x) (x + (0 : ℝ) • e) := by simpa using this
    exact (h3.comp_hasDerivAt 0 (hl 0)).neg
  have e2 : deriv (deriv f) 0 = -dd (dd N e) e x := by rw [e1.deriv_eq]; exact d2.deriv
  have m1 : IsLocalMin f 0 := isLocalMin_of_deriv_deriv_pos (by rw [e2]; linarith)
    (by rw [e1.self_of_nhds]; simp [h1])
    ((by simpa using hd.self_of_nhds : DifferentiableAt ℝ N (x + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt 0
      (hl 0)).neg.continuousAt
  have m2 : ∀ᶠ t : ℝ in 𝓝 0, f t = f 0 := by
    filter_upwards [m1, cl.eventually h] with t h1 h2
    refine le_antisymm ?_ h1
    simp only [f, zero_smul, add_zero]; linarith
  have : deriv (deriv f) 0 = 0 := by
    have a : deriv f =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [m2.eventually_nhds] with t ht
      have : f =ᶠ[𝓝 t] fun _ => f 0 := ht
      rw [this.deriv_eq]; simp
    rw [a.deriv_eq]; simp
  linarith

theorem dd2_mul {A B : V → ℝ} {x : V} (cA : ContDiffAt ℝ 2 A x) (cB : ContDiffAt ℝ 2 B x) (e : V) :
    dd (dd (fun y => A y * B y) e) e x
      = dd (dd A e) e x * B x + 2 * (dd A e x * dd B e x) + A x * dd (dd B e) e x := by
  have hd : ∀ {A : V → ℝ}, ContDiffAt ℝ 2 A x → ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ A y := fun cA => by
    filter_upwards [(cA.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)] with y hy
    exact hy.differentiableAt (by simp)
  have ev : dd (fun y => A y * B y) e =ᶠ[𝓝 x] fun y => dd A e y * B y + A y * dd B e y := by
    filter_upwards [hd cA, hd cB] with y h1 h2 using dd_mul h1 h2 e
  have a1 := HasDD.of (hd cA).self_of_nhds e
  have b1 := HasDD.of (hd cB).self_of_nhds e
  have a2 := HasDD.of ((cdAt_dd (k := 1) cA (by norm_num) e).differentiableAt (by simp)) e
  have b2 := HasDD.of ((cdAt_dd (k := 1) cB (by norm_num) e).differentiableAt (by simp)) e
  refine (((a2.mul b1).add (a1.mul b2)).congr_fun ev).eq.trans ?_
  ring

section fin
variable [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]

theorem lap_mul (b : OrthonormalBasis ι ℝ V) {A B : V → ℝ} {x : V} (cA : ContDiffAt ℝ 2 A x)
    (cB : ContDiffAt ℝ 2 B x) : Δ (fun y => A y * B y) x
      = Δ A x * B x + 2 * ∑ i, dd A (b i) x * dd B (b i) x + A x * Δ B x := by
  rw [lap_eq b (cA.mul cB), lap_eq b cA, lap_eq b cB,
    Finset.sum_congr rfl fun i _ => dd2_mul cA cB (b i)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]

theorem lap_add' {A B : V → ℝ} {x : V} (cA : ContDiffAt ℝ 2 A x) (cB : ContDiffAt ℝ 2 B x) :
    Δ (fun y => A y + B y) x = Δ A x + Δ B x := cA.laplacian_add cB

theorem lap_sub' {A B : V → ℝ} {x : V} (cA : ContDiffAt ℝ 2 A x) (cB : ContDiffAt ℝ 2 B x) :
    Δ (fun y => A y - B y) x = Δ A x - Δ B x := cA.laplacian_sub cB

/-- The Laplacian commutes with directional derivatives. -/
theorem lap_dd {f : V → ℝ} {x : V} (cf : ContDiffAt ℝ 3 f x) (e : V) :
    Δ (dd f e) x = dd (Δ f) e x := by
  let b := stdOrthonormalBasis ℝ V
  have c1 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 f y := cf.eventually (by simp)
  have ev : Δ f =ᶠ[𝓝 x] fun y => ∑ i, dd (dd f (b i)) (b i) y := by
    filter_upwards [c1] with y hy using lap_eq b (hy.of_le (by norm_num))
  rw [dd_congr ev, dd_sum _ fun i _ => ((cdAt_dd (k := 1) (cdAt_dd (k := 2) cf (by norm_num) _)
    (by norm_num) _).differentiableAt (by simp)), lap_eq b (cdAt_dd (k := 2) cf (by norm_num) e)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : dd (dd f e) (b i) =ᶠ[𝓝 x] dd (dd f (b i)) e := by
    filter_upwards [c1] with y hy using dd_comm (hy.of_le (by norm_num)) _ _
  rw [dd_congr e1, dd_comm (cdAt_dd (k := 2) cf (by norm_num) (b i))]

/-- Products with an affine function vanishing at the point. -/
theorem lap_aff {A : V → ℝ} {x v : V} (cA : ContDiffAt ℝ 2 A x) :
    Δ (fun y => (⟪y, v⟫ - ⟪x, v⟫) * A y) x = 2 * dd A v x := by
  let b := stdOrthonormalBasis ℝ V
  have ct : ContDiff ℝ 2 fun y : V => ⟪y, v⟫ - ⟪x, v⟫ :=
    (contDiff_id.inner ℝ contDiff_const).sub contDiff_const
  have h1 : ∀ e y, dd (fun y : V => ⟪y, v⟫ - ⟪x, v⟫) e y = ⟪e, v⟫ := fun e y => by
    have := ((HasDD.inner v e y).sub (HasDD.const ⟪x, v⟫ e y)).eq
    rw [this, sub_zero]
  have h2 : Δ (fun y : V => ⟪y, v⟫ - ⟪x, v⟫) x = 0 := by
    rw [lap_eq b ct.contDiffAt]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [show dd (fun y : V => ⟪y, v⟫ - ⟪x, v⟫) (b i) = fun _ => ⟪b i, v⟫ from funext (h1 _), dd_const]
  rw [lap_mul b ct.contDiffAt cA, h2]
  simp only [h1, sum_inner_dd]
  ring

theorem lap_aff2 {A : V → ℝ} {x v : V} (cA : ContDiffAt ℝ 2 A x) :
    Δ (fun y => (⟪y, v⟫ - ⟪x, v⟫) * ((⟪y, v⟫ - ⟪x, v⟫) * A y)) x = 2 * ‖v‖ ^ 2 * A x := by
  have ct : ContDiff ℝ 2 fun y : V => ⟪y, v⟫ - ⟪x, v⟫ :=
    (contDiff_id.inner ℝ contDiff_const).sub contDiff_const
  rw [lap_aff (ct.contDiffAt.mul cA)]
  have h1 := (HasDD.inner v v x).sub (HasDD.const ⟪x, v⟫ v x)
  rw [(h1.mul (HasDD.of (cA.differentiableAt (by simp)) v)).eq, real_inner_self_eq_norm_sq]
  ring

end fin

/-- Continuation along the connected punctured space. -/
theorem const_of_loc (hn : 1 < Module.rank ℝ V) {W : V → ℝ} (cW : ContinuousOn W {0}ᶜ) {c : ℝ}
    {x₁ : V} (h1 : x₁ ≠ 0) (hc : W x₁ = c)
    (hl : ∀ x, x ≠ 0 → W x = c → ∀ᶠ y in 𝓝 x, W y = c) {x : V} (hx : x ≠ 0) : W x = c := by
  by_contra hne
  have pc := (isConnected_compl_singleton_of_one_lt_rank hn (0 : V)).isPreconnected
  have oU : IsOpen {y | ∀ᶠ z in 𝓝 y, W z = c} := isOpen_setOfPred_eventually_nhds
  have oV : IsOpen ({0}ᶜ ∩ W ⁻¹' {c}ᶜ) := cW.isOpen_inter_preimage punct_open isOpen_compl_singleton
  obtain ⟨z, hz, h2, h3⟩ := pc _ _ oU oV (fun y hy => by
    by_cases h : W y = c
    · exact Or.inl (hl y hy h)
    · exact Or.inr ⟨hy, h⟩) ⟨x₁, h1, hl _ h1 hc⟩ ⟨x, hx, hx, hne⟩
  exact h3.2 h2.self_of_nhds

end CriticalCurvature
end
