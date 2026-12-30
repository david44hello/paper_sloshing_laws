-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Schur
public import Sloshing.Coincidence
public import Sloshing.Master

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Sloshing

namespace Assembly
open Connected Disk
open scoped InnerProductSpace

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {c : Cylinder ι} {i : ι} {γ r : ℝ}

/-- The first pole separates all higher denominators from zero. -/
theorem separated (hk : ∀ j, j ≠ i → c.k i < c.k j) (hg : 0 < γ)
    (hr : -(γ / (c.mode i).C) < r) (j : ι) : 0 < r + γ / (c.mode j).C := by
  have h : (c.mode j).C ≤ (c.mode i).C := by
    by_cases h : j = i
    · rw [h]
    exact (Coincidence.compliance_lt (hk j h)).le
  linarith only [hr, div_le_div_of_nonneg_left hg.le (c.mode j).C_pos h]

/-- Kernel simplicity in a reducing harmonic. Distinct wavenumbers
give distinct resistance values at every real negative root. -/
theorem disk_kernel (e : HilbertBasis ι ℂ E)
    (hk : ∀ j, j ≠ i → c.k i < c.k j) (hg : 0 < γ)
    (hr : -(γ / (c.mode i).C) < r) (hz : diskTest (c.mode i) γ r = 0)
    {A : E →L[ℂ] E} (hs : A.toLinearMap.IsSymmetric)
    (diag : ∀ j, A (e j) = ((diskTest (c.mode j) γ r / (c.mode j).free : ℝ) : ℂ) • e j)
    (v : E) (hv : A v = 0) : ∃ a : ℂ, v = a • e i := by
  have hi : Coincidence.Root (c.mode i) γ r :=
    (div_eq_zero_iff.mp hz).resolve_right (separated hk hg hr i).ne'
  refine ⟨⟪e i,v⟫_ℂ, sub_eq_zero.mp ?_⟩
  apply Cylinder.zero_of_coefficients e
  intro j
  rw [inner_sub_right, inner_smul_right]
  by_cases hji : j = i
  · rw [hji, Master.self_pair, e.orthonormal.1 i]
    simp
  have h : ⟪A (e j),v⟫_ℂ = ⟪e j,A v⟫_ℂ := hs (e j) v
  rw [hv, inner_zero_right, diag, inner_smul_left, Complex.conj_ofReal] at h
  have hfree : 0 < (c.mode j).free := mul_pos (c.hk j)
    (Disk.tanh_pos (mul_pos (c.hk j) (c.hd.trans c.hH)))
  have hne : diskTest (c.mode j) γ r ≠ 0 :=
    div_ne_zero (Coincidence.no_common_root (hk j hji) hg hi) (separated hk hg hr j).ne'
  have hj := (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr
    (div_ne_zero hne hfree.ne'))
  rw [hj, e.orthonormal.2 hji, mul_zero, sub_self]

variable [CompleteSpace E]

/-- The one-mode reference equation and convergence give a regular
negative pole on the actual nearby pencils, without an assumption
about the existence or sign of any perturbed eigenvalue. -/
theorem nearby {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (C : Connected.Class X E) (j : ℝ → X)
    (R : E →L[ℂ] E) (G : E →L[ℂ] H) (K : ℝ → H →L[ℂ] H)
    (e : HilbertBasis ι ℂ E)
    (hk : ∀ q, q ≠ i → c.k i < c.k q) (hg : 0 < γ)
    (hr : r ∈ Ioo (-(γ / (c.mode i).C)) 0) (hz : diskTest (c.mode i) γ r = 0)
    (hd : deriv (diskTest (c.mode i) γ) r < 0)
    (hR : IsSelfAdjoint R) (hc : IsCompactOperator R)
    (hl : Tendsto K (𝓝[>] 0) (𝓝 (K 0))) (hs : ∀ ε ≥ 0, IsSelfAdjoint (K ε))
    (h0 : IsCompactOperator (K 0)) (hn : ‖K 0‖ ≤ (c.mode i).C / γ)
    (diag : ∀ᶠ s in 𝓝 r, ∀ q, Schur.operator R G c.g γ (K 0,s) (e q) =
      ((diskTest (c.mode q) γ s / (c.mode q).free : ℝ) : ℂ) • e q)
    (bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C.spread (j ε) ≤ (c.mode i).ratio)
    (matchOp : ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 r, p.2 ∈ C.regular (j p.1) γ ∧
      C.operator (j p.1) γ p.2 = Schur.operator R G c.g γ (K p.1, p.2)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), C.spread (j ε) ∈ spreads C ∧ C.spread (j ε) ≤ (c.mode i).ratio := by
  have hp : 0 < (c.mode i).free := mul_pos (c.hk i)
    (Disk.tanh_pos (mul_pos (c.hk i) (c.hd.trans c.hH)))
  have hb : |r| * ‖K 0‖ < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hn (abs_nonneg r)) ?_
    rw [abs_of_neg hr.2, ← mul_div_assoc, div_lt_iff₀ hg, one_mul]
    exact (lt_div_iff₀ (c.mode i).C_pos).mp (neg_lt.mp hr.1)
  have hker := disk_kernel e hk hg hr.1 hz
    (Schur.operator_symmetric R G c.g γ hR (hs 0 le_rfl) r) diag.self_of_nhds
  have hlim := Schur.aperture_limit R G c.g γ (e.orthonormal.1 i) hp c.hg hR hc hl hs h0
    hb hker (f := diskTest (c.mode i) γ) (diag.mono fun _ h => h i)
  have hreg : ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 r, p.2 ∈ C.regular (j p.1) γ ∧
      C.operator (j p.1) γ p.2 = Schur.operator R G c.g γ (K |p.1|, p.2) := by
    filter_upwards [matchOp, tendsto_fst.eventually
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))] with p he hp'
    rwa [abs_of_pos hp']
  exact aperture_pole C hg hr.2 hz hd (Schur.approximation C hlim hz j bound hreg)

end Assembly

end Sloshing
