-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Tactic
public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.InnerProductSpace.Abs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Normed.Operator.Fredholm.Open
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Sloshing

namespace Radial
open Real (sinh cosh tanh)

/-- Scaling the argument of sinh by a larger positive length increases
its value divided by that length. -/
theorem scaled_sinh {d H k : ℝ} (hd : 0 < d) (hh : d < H) (hk : 0 < k) :
    H * sinh (k * d) < d * sinh (k * H) := by
  let f := fun x : ℝ => d * sinh (x * H) - H * sinh (x * d)
  have hH := hd.trans hh
  have hmono : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (by unfold f; fun_prop)
    intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    have hdiff := ((((hasDerivAt_id' x).mul_const H).sinh.const_mul d).sub
      (((hasDerivAt_id' x).mul_const d).sinh.const_mul H))
    have hcos : cosh (x * d) < cosh (x * H) := by
      rw [Real.cosh_lt_cosh, abs_of_pos (mul_pos hx hd), abs_of_pos (mul_pos hx hH)]
      exact mul_lt_mul_of_pos_left hh hx
    change 0 < deriv (fun y => d * sinh (y * H) - H * sinh (y * d)) x
    simp only [Pi.sub_def] at hdiff
    rw [hdiff.deriv]
    linarith only [mul_pos (mul_pos hd hH) (sub_pos.mpr hcos)]
  have hp := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hk.le) hk
  simpa [f, sub_pos] using hp

private theorem tanh_deriv (k h : ℝ) :
    HasDerivAt (fun x => tanh (x*h)) (h / cosh (k*h)^2) k := by
  have hc := (Real.cosh_pos (k*h)).ne'
  have hkh := (hasDerivAt_id' k).mul_const h
  have hs := hkh.sinh.div hkh.cosh hc
  simp only [Real.tanh_eq_sinh_div_cosh]
  convert hs using 1
  congr 1
  linear_combination -h * Real.cosh_sq_sub_sinh_sq (k*h)

private theorem tanh_pos {x : ℝ} (h : 0 < x) : 0 < tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr h) (Real.cosh_pos x)

/-- In a circular cylinder the spread is largest at the smallest
nonconstant Neumann wavenumber. -/
theorem ratio_strictAnti {d H : ℝ} (hd : 0 < d) (hh : d < H) :
    StrictAntiOn (fun k => tanh (k * H) / tanh (k * d)) (Ioi 0) := by
  have hH := hd.trans hh
  have hd' : ∀ k ∈ Ioi (0 : ℝ), tanh (k*d) ≠ 0 :=
    fun k hk => (tanh_pos (mul_pos hk hd)).ne'
  apply strictAntiOn_of_deriv_neg (convex_Ioi _) (ContinuousOn.div
    (fun x _ => (tanh_deriv x H).continuousAt.continuousWithinAt)
    (fun x _ => (tanh_deriv x d).continuousAt.continuousWithinAt) hd')
  intro k hk
  rw [interior_Ioi, mem_Ioi] at hk
  have hdif := (tanh_deriv k H).div (tanh_deriv k d) (hd' k hk)
  rw [hdif.deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_ne_zero (hd' k hk))
  have h := scaled_sinh hd hh (show 0 < 2*k by positivity)
  rw [mul_assoc, mul_assoc 2 k H, Real.sinh_two_mul, Real.sinh_two_mul] at h
  have hp := Real.cosh_pos (k*H)
  have hq := Real.cosh_pos (k*d)
  simp only [Real.tanh_eq_sinh_div_cosh]
  field_simp
  simp only [mul_comm H k] at *
  linarith

/-- Restricting a slit trial function to the upper cylinder gives the
lower bound L for the rigid slit energy R. The unslit energy U is diagonal in the
same basis. Nonnegative modal weights allow arbitrary multiplicities. -/
theorem annular_comparison {ι : Type*} {d H k₁ U R : ℝ}
    (hd : 0 < d) (hh : d < H) (hk : 0 < k₁)
    (k w : ι → ℝ) (hf : ∀ i, k₁ ≤ k i) (hw : ∀ i, 0 ≤ w i)
    (hU : HasSum (fun i => k i * tanh (k i * H) * w i) U)
    {L : ℝ} (hL : HasSum (fun i => k i * tanh (k i * d) * w i) L)
    (hR : L ≤ R) :
    U ≤ tanh (k₁ * H) / tanh (k₁ * d) * R := by
  let K := tanh (k₁ * H) / tanh (k₁ * d)
  have hp : 0 < K := div_pos (tanh_pos (mul_pos hk (hd.trans hh))) (tanh_pos (mul_pos hk hd))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hR hp.le)
  refine hasSum_le (fun i => ?_) hU (hL.mul_left K)
  have hki := hk.trans_le (hf i)
  have hratio : tanh (k i * H) / tanh (k i * d) ≤ K :=
    (ratio_strictAnti hd hh).antitoneOn hk hki (hf i)
  have hx := (div_le_iff₀ (tanh_pos (mul_pos hki hd))).mp hratio
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hki.le) (hw i)]

private theorem quotient_tanh {d : ℝ} (hd : 0 < d) :
    StrictAntiOn (fun k => tanh (k*d) / k) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _) (ContinuousOn.div
    (fun x _ => (tanh_deriv x d).continuousAt.continuousWithinAt)
    continuousOn_id (fun _ hx => (mem_Ioi.mp hx).ne'))
  intro k hk
  rw [interior_Ioi, mem_Ioi] at hk
  have hdif := (tanh_deriv k d).div (hasDerivAt_id' k) hk.ne'
  simp only [Pi.div_def] at hdif
  change deriv (fun i => tanh (i*d) / i) k < 0
  rw [hdif.deriv]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have h := Real.self_lt_sinh_iff.mpr (by positivity : 0 < 2 * (k*d))
  rw [Real.sinh_two_mul] at h
  have hc := Real.cosh_pos (k*d)
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  simp only [mul_comm d k] at *
  linarith

/-- The full-disk compliance decreases with horizontal wavenumber. -/
theorem compliance_strictAnti {d H : ℝ} (hd : 0 < d) (hh : d < H) :
    StrictAntiOn (fun k => (tanh (k*d) + cosh (k*(H-d)) / sinh (k*(H-d))) / k)
      (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hs : StrictMono (fun t : ℝ => tanh (t*(H-d))) := by
    intro u v huv
    rw [← Real.artanh_lt_artanh_iff
      (show tanh (u*(H-d)) ∈ Ioo (-1) 1 from ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩)
      (show tanh (v*(H-d)) ∈ Ioo (-1) 1 from ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩)]
    simpa only [Real.artanh_tanh] using mul_lt_mul_of_pos_right huv (sub_pos.mpr hh)
  have hp := tanh_pos (mul_pos hx' (sub_pos.mpr hh))
  have hq := tanh_pos (mul_pos hy' (sub_pos.mpr hh))
  have he (u : ℝ) : cosh u / sinh u = 1 / tanh u := by
    rw [Real.tanh_eq_sinh_div_cosh, one_div, inv_div]
  dsimp only
  rw [add_div, add_div, he, he]
  refine add_lt_add (quotient_tanh hd hx hy hxy) ?_
  exact lt_of_lt_of_le
    (div_lt_div_of_pos_right (one_div_lt_one_div_of_lt hp (hs hxy)) hy')
    (div_le_div_of_nonneg_left (by positivity) hx' hxy.le)

/-- The form on a zero-extended mean-free jump bounds the second
relaxation eigenvalue from below via the codimension-one min-max test. -/
theorem second_relaxation {ι J : Type*} {C₁ γ lam₂ : ℝ}
    (_hC : 0 < C₁) (hg : 0 < γ) (C : ι → ℝ) (hc : ∀ i, 0 < C i ∧ C i ≤ C₁)
    (w : J → ι → ℝ) (hw : ∀ j i, 0 ≤ w j i)
    (N Q : J → ℝ) (hn : ∀ j, HasSum (w j) (N j))
    (he : ∀ j, ∃ b ≤ Q j, HasSum (fun i => w j i / C i) b)
    (hmin : ∀ l : ℝ, (∀ j, l * N j ≤ Q j) → l ≤ lam₂) :
    γ / C₁ ≤ γ * lam₂ := by
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ hg.le
  apply hmin
  intro j
  obtain ⟨b, hb, hs⟩ := he j
  refine le_trans (hasSum_le (fun i => ?_) ((hn j).mul_left C₁⁻¹) hs) hb
  rw [mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (hw j i) (hc i).1 (hc i).2

/-- The lower-chamber trial forces this relaxation rate to tend to zero. -/
theorem first_relaxation {r E N : ℝ → ℝ} {C c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 ≤ r e ∧ r e * N e ≤ E e ∧
      E e ≤ C * e ∧ c ≤ N e) :
    Tendsto r (𝓝[>] 0) (𝓝 0) := by
  have hz : Tendsto (fun e => C * e / c) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := C)).mul
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi 0) (a := (0 : ℝ))))).div_const c
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
  · exact h.mono fun _ he => he.1
  · filter_upwards [h] with e he
    exact (le_div_iff₀ hc).mpr ((mul_le_mul_of_nonneg_left he.2.2.2 he.1).trans
      (he.2.1.trans he.2.2.1))

end Radial

end Sloshing
