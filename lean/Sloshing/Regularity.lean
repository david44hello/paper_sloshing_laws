-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Master

@[expose] public section
noncomputable section

namespace Sloshing.Regularity

open ContinuousLinearMap Filter Topology
open Master (pencil)

/-! # Regular points of the compact Darcy pencil (Law 3, (3.2b))

At any point where I + sK is invertible, including on the negative real
axis, the pencil has a local analytic determinant. Invertible points in
the open slit plane approach every complex number, so this determinant
cannot vanish identically on a neighborhood. -/

private theorem dense_slitPlane : Dense Complex.slitPlane := by
  intro z
  by_cases hz : z.im = 0
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    refine ⟨z + ↑(ε / 2) * Complex.I, Complex.mem_slitPlane_iff.mpr (.inr ?_), ?_⟩
    · simpa [hz] using (half_pos hε).ne'
    · rw [dist_comm]
      simpa [dist_eq_norm, norm_mul, abs_of_pos hε] using half_lt_self hε
  · exact subset_closure (Complex.mem_slitPlane_iff.mpr (.inr hz))

variable {H F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {K : H →L[ℂ] H} (C : F →L[ℂ] H) {R : F →L[ℂ] F} {g : ℝ}

/-- Even at a point on the cut, every neighborhood contains a slit-plane
point at which the pencil is invertible. This step allows noncompact K. -/
theorem dense_pencil_units (hK : K.IsPositive) (hg : 0 < g) (hc : IsCompactOperator R)
    (hR : R.IsPositive) :
    Dense {t : ℂ | t ∈ Complex.slitPlane ∧ IsUnit (pencil K C R g t)} := by
  apply Dense.of_closure
  apply dense_slitPlane.mono
  intro z hz
  have ho := Complex.isOpen_slitPlane.eventually_mem hz
  have hu := Master.pencil_isolated C hK hg hc hR hz
  apply mem_closure_iff_frequently.mpr
  exact ((ho.filter_mono nhdsWithin_le_nhds).and hu).frequently.filter_mono nhdsWithin_le_nhds

/-- At a regular singular point, the finite-rank reduction of the pencil
has an analytic determinant of strictly positive finite order. -/
theorem pencil_finite_order (hK : K.IsPositive) (hk : IsCompactOperator K)
    (hg : 0 < g) (hc : IsCompactOperator R) (hR : R.IsPositive)
    {s : ℂ} (hs : IsUnit (1 + s • K)) (hn : ¬ IsUnit (pencil K C R g s)) :
    ∃ V : Submodule ℂ F, ∃ _ : FiniteDimensional ℂ V, ∃ Q : F →L[ℂ] V,
      let S := fun t => pencil K C R g t - V.subtypeL ∘L Q
      let δ := fun t => LinearMap.det (1 + Q ∘L Ring.inverse (S t) ∘L V.subtypeL).toLinearMap
      (∀ᶠ t in 𝓝 s, IsUnit (S t) ∧ (IsUnit (pencil K C R g t) ↔ δ t ≠ 0)) ∧
      AnalyticAt ℂ δ s ∧ analyticOrderAt δ s ≠ 0 ∧ analyticOrderAt δ s ≠ ⊤ := by
  have ha := ((Master.compact_continuation hK hk C hc hg s).2 hs).1
  let B := adjoint C ∘L (s • (K * Master.resolvent K s)) ∘L C
  have hb : IsCompactOperator B :=
    (((hk.comp_clm (Master.resolvent K s)).smul s).comp_clm C).clm_comp (adjoint C)
  have h₀ : IsUnit ((g : ℂ) • (1 : F →L[ℂ] F)) :=
    IsUnit.smul (Units.mk0 (g : ℂ) (by exact_mod_cast hg.ne')) isUnit_one
  have heq : pencil K C R g s = (g : ℂ) • (1 : F →L[ℂ] F) + ((g : ℂ) • B + s ^ 2 • R) := by
    rw [pencil, Master.material, smul_add, add_assoc]
  obtain ⟨V, hV, Q, hδ, he⟩ :=
    Master.local_det ha h₀ ((hb.smul (g : ℂ)).add (hc.smul _)) heq
  refine ⟨V, hV, Q, he, hδ, analyticOrderAt_ne_zero.mpr ⟨hδ, ?_⟩, ?_⟩
  · exact of_not_not (fun h => hn (he.self_of_nhds.2.mpr h))
  · intro h
    have hu := mem_closure_iff_frequently.mp (dense_pencil_units C hK hg hc hR s)
    obtain ⟨t, ht, he', hzero⟩ := (hu.and_eventually (he.and (analyticOrderAt_eq_top.mp h))).exists
    exact (he'.2.mp ht.2) hzero

/-- In the full punctured complex neighborhood of any regular point,
the pencil is invertible. In particular, regular negative roots are isolated. -/
theorem pencil_isolated (hK : K.IsPositive) (hk : IsCompactOperator K)
    (hg : 0 < g) (hc : IsCompactOperator R) (hR : R.IsPositive)
    {s : ℂ} (hs : IsUnit (1 + s • K)) :
    ∀ᶠ t in 𝓝[≠] s, IsUnit (pencil K C R g t) := by
  by_cases hu : IsUnit (pencil K C R g s)
  · exact ((Master.pencil_analytic K C R g hs).continuousAt.eventually
      (Units.isOpen.eventually_mem hu)).filter_mono nhdsWithin_le_nhds
  obtain ⟨V, hV, Q, he, hδ, _, hfin⟩ := pencil_finite_order C hK hk hg hc hR hs hu
  have hne := hδ.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (mt analyticOrderAt_eq_top.mpr hfin)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, hne] with t ht h
  exact ht.2.mpr h

end Sloshing.Regularity
