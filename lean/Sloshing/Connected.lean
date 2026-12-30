-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Barrier
public import Sloshing.Persistence
public import Sloshing.Disk
public import Sloshing.Radial

public import Sloshing.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Sloshing

/-! # Negative signature and the infimum over a family of connected slits

A family is indexed by its geometry. The resistance is a separate parameter.
The derivative in the signature is taken at a fixed vector. -/

namespace Connected
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The derivative of the reduced equation gives the sign of the
fixed-vector test. Derivatives of the moving vector cancel at the root. -/
theorem Reduction.signature {T : ℝ → E →L[ℂ] E} {f : ℝ → ℝ} {x : ℝ}
    (h : Reduction T f x) (hz : f x = 0) (hd : deriv f x ≠ 0) :
    h.u x ≠ 0 ∧ T x (h.u x) = 0 ∧
      deriv (test T (h.u x)) x = deriv f x * (⟪h.u x, h.e⟫_ℂ).re := by
  have he := h.eqn.self_of_nhds
  rw [hz, Complex.ofReal_zero, zero_smul] at he
  have hv : h.u x ≠ 0 := by
    intro hzero
    have := h.pos
    simp [hzero] at this
  refine ⟨hv, he, ?_⟩
  have hs (v : E) : HasDerivAt (fun t => (⟪T t (h.u x), v⟫_ℂ).re)
      (⟪deriv (fun t => T t (h.u x)) x, v⟫_ℂ).re x := by
    have h₁ := HasDerivAt.inner ℂ h.op.hasDerivAt (hasDerivAt_const x v)
    simp only [inner_zero_right, zero_add] at h₁
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ h₁
  have fixed := hs (h.u x)
  have move := HasDerivAt.inner ℂ h.op.hasDerivAt h.vector.hasDerivAt
  simp only [he, inner_zero_left, zero_add] at move
  have hmov := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x move
  have heq : test T (h.u x) =ᶠ[𝓝 x] fun t => (⟪T t (h.u x), h.u x⟫_ℂ).re := by
    filter_upwards [h.symm] with t ht
    exact congrArg Complex.re (ht (h.u x) (h.u x)).symm
  have htest : (fun t => f t * (⟪h.u x, h.e⟫_ℂ).re) =ᶠ[𝓝 x]
      fun t => (⟪T t (h.u x), h.u t⟫_ℂ).re := by
    filter_upwards [h.symm, h.eqn] with t ht hte
    have hi : ⟪T t (h.u x), h.u t⟫_ℂ = ⟪h.u x, T t (h.u t)⟫_ℂ := ht _ _
    rw [hi, hte, inner_smul_right]
    simp
  rw [(fixed.congr_of_eventuallyEq heq).deriv]
  exact (hmov.congr_of_eventuallyEq htest).unique
    ((differentiableAt_of_deriv_ne_zero hd).hasDerivAt.mul_const _)

/-- Lower bound on the spread of any member admitting a negative direction. -/
theorem Negative.lower {T : ℝ → E →L[ℂ] E} {S : Set ℝ} {K : ℝ}
    (h : Negative T S) (ht : Tests T S K) : 9 ≤ K := by
  obtain ⟨x, hx, hx', v, hv, hker, hd⟩ := h
  obtain ⟨u, hu, rfl⟩ : ∃ u > 0, x = -u := ⟨-x, neg_pos.mpr hx', by simp⟩
  obtain ⟨a, c, d, μ, hf, ha, hc, hd', hg, hm, he⟩ := ht u hu hx v hv hker
  have hz := he.self_of_nhds
  simp only [test, hker, inner_zero_right, Complex.zero_re] at hz
  have hr := (mul_eq_zero.mp hz.symm).resolve_left hc.ne'
  have hdif := ((realPencil_deriv a hu hd' hg).2.const_mul c).congr_of_eventuallyEq he
  rw [hdif.deriv, ← (realPencil_deriv a hu hd' hg).2.deriv] at hd
  by_contra! hk
  exact hd.not_ge (mul_pos hc (positive_signature hu hd' hg hr (by nlinarith))).le

variable {X : Type*} (C : Class X E)

/-- A negative full-disk crossing persists as a negative signature
of the operator, tested at a fixed nonzero vector of the new kernel. -/
theorem aperture_pole {m : Disk.Mode} {γ r : ℝ} (hg : 0 < γ) (hr : r < 0)
    (hz : diskTest m γ r = 0) (hd : deriv (diskTest m γ) r < 0)
    (a : Approximation C m γ r) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), C.spread (a.index e) ∈ spreads C ∧
      C.spread (a.index e) ≤ m.ratio := by
  have hzero := a.limit_eq.self_of_nhds.trans hz
  have hder : deriv (a.scalar 0) r < 0 := by rwa [a.limit_eq.deriv_eq]
  obtain ⟨p, hp, q, hq, H⟩ := eventually_prod_iff.mp a.offSpectrum
  have hn : {x | q x ∧ x < 0} ∈ 𝓝 r := hq.and (eventually_lt_nhds hr)
  have hdown := Persistence.down a.convergence hzero hder hn
  filter_upwards [hp, hdown.filter_mono nhdsWithin_le_nhds, a.bound] with e he h hx
  obtain ⟨s, ⟨hs, hneg⟩, heq, hder'⟩ := h
  obtain ⟨hreg, ⟨b⟩⟩ := H he hs
  obtain ⟨hne, hk, hsg⟩ := b.signature heq hder'.ne
  refine ⟨⟨a.index e, rfl, γ, hg, s, hreg, hneg, b.u s, hne, hk, ?_⟩, hx⟩
  rw [hsg]
  exact mul_neg_of_neg_of_pos hder' b.pos

theorem close_spread {k H g ε : ℝ} (hk : 0 < k) (hh : 0 < H) (hg : 0 < g)
    (hmodel : Realizes C k H g) (hε : 0 < ε) :
    ∃ x ∈ spreads C, x < 9 + ε := by
  obtain ⟨m, hmk, hmh, hmg, ⟨h9, hupper⟩, γ, hγ, ht⟩ :=
    Disk.Mode.arbitrarily_close hk hh hg hε
  have hin := (Disk.resistance_iff m.freqSq_pos h9 m.C_pos hγ).mp ht
  obtain ⟨x, y, z, hx, hxy, hyz, hz, hfac, hd⟩ := m.middle_signature h9 hin
  have hzero : diskTest m γ y = 0 := by simp [diskTest, hfac]
  obtain ⟨a⟩ := hmodel m hmk hmh hmg h9 γ hγ y
    ⟨hx.trans hxy, hyz.trans hz⟩ hzero hd
  obtain ⟨e, he, he'⟩ := (aperture_pole C hγ (hyz.trans hz) hzero hd a).exists
  exact ⟨_, he, he'.trans_lt hupper⟩

/-- Corollary 1 at the level of an indexed family of pencils. The tested
relaxation measures give the lower bound, and local aperture convergence,
regularity and energy comparison give the opposite bound. -/
theorem sharp_infimum {k H g : ℝ} (hk : 0 < k) (hh : 0 < H) (hg : 0 < g)
    (ht : ∀ j γ, 0 < γ → Tests (C.operator j γ) (C.regular j γ) (C.spread j))
    (hm : Realizes C k H g) :
    (spreads C).Nonempty ∧ IsGLB (spreads C) 9 ∧ sInf (spreads C) = 9 := by
  obtain ⟨x, hx, -⟩ := close_spread C hk hh hg hm (show (0 : ℝ) < 1 by norm_num)
  have hn : (spreads C).Nonempty := ⟨x, hx⟩
  have hb : IsGLB (spreads C) 9 := by
    constructor
    · rintro _ ⟨j, rfl, γ, hγ, hp⟩
      exact hp.lower (ht j γ hγ)
    · intro b hb
      by_contra! h
      obtain ⟨a, ha, he⟩ := close_spread C hk hh hg hm (sub_pos.mpr h)
      linarith [show b ≤ a from hb ha]
  exact ⟨hn, hb, hb.sInf_eq⟩

end Connected

end Sloshing
