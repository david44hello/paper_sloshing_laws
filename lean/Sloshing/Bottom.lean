-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Lift
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Sloshing.Shore
public import Mathlib.Analysis.InnerProductSpace.Trace

public import Sloshing.Definitions

@[expose] public section
noncomputable section

namespace Sloshing.Bottom

open MeasureTheory Set Filter Sloshing.Lift
open scoped Topology RealInnerProductSpace InnerProductSpace InnerProduct

/-! # Law 2 (2.2). Differentiation at a moving bottom

Freeze the translated coordinate y of the reference column, so physical
height is z = y - h. V is the physical vertical derivative of the test.
First vary the surface point and a trial depth independently. This allows
differentiation under a fixed integral with local C¹ data, even when the
actual depth is differentiable only at the point in question. Rescale
only the signed interval swept out by the bottom.

* `phi_fderiv`, `directions`, `phi_gradient` and `phi_deriv` are local results.
* `physical` supplies Lift.Directions and a weak gradient from the weak
  derivatives of depth and the physical vertical test. `Weak.vector`
  gives the probe identities with the actual divergence.
* `physical_leibniz` identifies the expanded gradient for smooth columns.
* `bank_deriv` and `bank_weak` supply the scalar derivative premise of
  Admissible.physical_bank. The auxiliary functions agree by definition.

The surface in the distributional results is an open subset of a
finite-dimensional real inner product space with restricted Haar
measure. Realization in an abstract form domain is separate. -/

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local C¹ data along a compact column give both the differentiation
rule and integrability of the derivative, including for vector parameters. -/
private theorem fixed {F : E → ℝ → ℝ} {p : E} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ y ∈ Icc 0 b, ContDiffAt ℝ 1 F.uncurry (p,y)) :
    HasFDerivAt (fun q => ∫ y in (0:ℝ)..b, F q y)
      (∫ y in (0:ℝ)..b, fderiv ℝ (fun q => F q y) p) p ∧
    IntervalIntegrable (fun y => fderiv ℝ (fun q => F q y) p) volume 0 b ∧
    (∀ᶠ q in 𝓝 p, IntervalIntegrable (F q) volume 0 b) ∧
    ContDiffAt ℝ 1 (fun q => ∫ y in (0:ℝ)..b, F q y) p := by
  have hn : ∀ᶠ q in 𝓝 p, ∀ y ∈ Icc 0 b, ContDiffAt ℝ 1 F.uncurry (q,y) :=
    isCompact_Icc.eventually_forall_of_forall_eventually
      (fun y hy => (hf y hy).eventually (by simp))
  obtain ⟨U, hU, ho, hp⟩ := mem_nhds_iff.mp hn
  have hF : ContDiffOn ℝ 1 F.uncurry (U ×ˢ Icc 0 b) :=
    fun q hq => (hU hq.1 q.2 hq.2).contDiffWithinAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [intervalIntegral.integral_of_le hb]
    exact hasFDerivAt_integral_of_contDiffOn (ho.mem_nhds hp)
      isCompact_Icc (by simp) Ioc_subset_Icc_self hF
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb]
    exact (hF.fderiv_left ho (n := 0)).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ hy => ⟨hp, hy⟩)
  · filter_upwards [ho.mem_nhds hp] with q hq
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb]
    exact hF.continuousOn.uncurry_left q hq
  · simp only [intervalIntegral.integral_of_le hb]
    exact (hF.parametric_integral ho isCompact_Icc (n := 1) Ioc_subset_Icc_self
      (μ := volume) (by simp)).contDiffAt (ho.mem_nhds hp)

/-- The lower limit is `p.2 - q.2`. Its contribution has a plus sign.
Keeping it here makes the cancellation at a zero bottom value explicit. -/
theorem moving {F : E × ℝ → ℝ → ℝ} {p : E × ℝ} (hp : 0 < p.2)
    (hf : ∀ y ∈ Icc 0 p.2, ContDiffAt ℝ 1 F.uncurry (p,y)) :
    HasFDerivAt (fun q => ∫ y in (p.2 - q.2)..p.2, F q y)
      (F p 0 • ContinuousLinearMap.snd ℝ E ℝ +
        ∫ y in (0:ℝ)..p.2, fderiv ℝ (fun q => F q y) p) p ∧
    IntervalIntegrable (fun y => fderiv ℝ (fun q => F q y) p) volume 0 p.2 ∧
    ContDiffAt ℝ 1 (fun q => ∫ y in (p.2 - q.2)..p.2, F q y) p := by
  obtain ⟨hmain, hi, hm, cm⟩ := fixed hp.le hf
  let R := fun (q : E × ℝ) (t : ℝ) => F q ((p.2 - q.2) * t)
  have hr (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 1 R.uncurry (p,t) := by
    let g := fun z : (E × ℝ) × ℝ => (z.1, (p.2 - z.1.2) * z.2)
    have hfg : ContDiffAt ℝ 1 F.uncurry (g (p,t)) := by
      simpa [g] using hf 0 (left_mem_Icc.mpr hp.le)
    exact hfg.comp (p,t) (show ContDiffAt ℝ 1 g (p,t) by unfold g; fun_prop)
  obtain ⟨havg, _, ha, ca⟩ := fixed zero_le_one hr
  have hstrip : HasFDerivAt
      (fun q : E × ℝ => (q.2 - p.2) * ∫ t in (0:ℝ)..1, R q t)
      (F p 0 • ContinuousLinearMap.snd ℝ E ℝ) p := by
    have he : (∫ t in (0:ℝ)..1, R p t) = F p 0 := by simp [R]
    simpa only [he, sub_self, zero_smul, zero_add] using!
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sub_const p.2).mul havg
  have cs : ContDiffAt ℝ 1 (fun q : E × ℝ => (q.2 - p.2) * ∫ t in (0:ℝ)..1, R q t) p :=
    (contDiffAt_snd.sub contDiffAt_const).mul ca
  suffices he : (fun q => ∫ y in (p.2 - q.2)..p.2, F q y) =ᶠ[𝓝 p]
      fun q => (q.2 - p.2) * (∫ t in (0:ℝ)..1, R q t) + ∫ y in (0:ℝ)..p.2, F q y from
    ⟨(hstrip.add hmain).congr_of_eventuallyEq he, hi, (cs.add cm).congr_of_eventuallyEq he⟩
  filter_upwards [hm, ha] with q hq hrq
  have hs : IntervalIntegrable (F q) volume (p.2 - q.2) 0 := by
    by_cases hz : p.2 - q.2 = 0
    · simp [hz]
    apply IntervalIntegrable.symm
    apply (IntervalIntegrable.comp_mul_left_iff hz).mp
    simpa only [zero_div, div_self hz] using hrq
  rw [← intervalIntegral.integral_add_adjacent_intervals hs hq]
  dsimp only [R]
  rw [show q.2 - p.2 = -(p.2 - q.2) by ring, neg_mul,
    intervalIntegral.mul_integral_comp_mul_left, mul_zero, mul_one,
    intervalIntegral.integral_symm (a := p.2 - q.2) (b := 0), neg_neg]

variable {k : ℝ} {h : E → ℝ} {x : E} {V : E × ℝ → ℝ}
  {H : Type*} {v : E → Test H}

/-- The trial depth is independent of the surface variable. At a fixed
physical height `y - b` both occurrences of this trial depth must vary. -/
private def trial (k b : ℝ) (V : E × ℝ → ℝ) (q : E × ℝ) (y : ℝ) :=
  (Shore.shape k).B q.2 (y - b + q.2) * V (q.1, y - b)

private theorem trial_smooth (hk : 0 ≤ k) (hx : 0 < h x) {y : ℝ}
    (hv : ContDiffAt ℝ 1 V (x, y - h x)) :
    ContDiffAt ℝ 1 (trial k (h x) V).uncurry ((x,h x),y) := by
  change ContDiffAt ℝ 1 (fun z : (E × ℝ) × ℝ => trial k (h x) V z.1 z.2) _
  unfold trial
  apply ContDiffAt.mul
  · rcases hk.eq_or_lt with rfl | hk
    · simp only [Shore.shape, ite_true, linear]
      exact ContDiffAt.fun_div (by fun_prop) (by fun_prop) hx.ne'
    · simp only [Shore.shape, ite_eq_right hk.ne', hyperbolic, Thomson.beta]
      exact ContDiffAt.fun_div (by fun_prop) (by fun_prop)
        (Real.sinh_pos_iff.mpr (mul_pos hk hx)).ne'
  · exact hv.comp ((x,h x),y)
      (show ContDiffAt ℝ 1 (fun z : (E × ℝ) × ℝ => (z.1.1, z.2 - h x))
        ((x,h x),y) by fun_prop)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem translate {t : E} (ht : 0 < h t)
    (he : ∀ y ∈ Icc 0 (h t), (v t).vert y = V (t, y - h t)) (b : ℝ) :
    auxiliary k h v t = ∫ y in (b - h t)..b, trial k b V (t,h t) y := by
  have e := intervalIntegral.integral_comp_add_right
    (a := b - h t) (b := b)
    (fun u => (Shore.shape k).B (h t) u * V (t, u - h t)) (h t - b)
  rw [show b - h t + (h t - b) = 0 by ring, show b + (h t - b) = h t by ring] at e
  calc
    _ = ∫ y in (0:ℝ)..h t, (Shore.shape k).B (h t) y * V (t, y - h t) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le ht.le] at hy
      simp only [he y hy]
    _ = _ := by
      rw [← e]
      apply intervalIntegral.integral_congr
      intro y _
      simp only [trial, show y + (h t - b) = y - b + h t by ring, add_sub_cancel_right]

/-- Fréchet version of the moving-limit rule. The depth only needs a
derivative at x. The physical C¹ extension can be local to this column,
and it represents the test only inside nearby fluid columns. -/
theorem phi_fderiv (hk : 0 ≤ k) (hx : 0 < h x) (hd : DifferentiableAt ℝ h x)
    (hv : ∀ y ∈ Icc 0 (h x), ContDiffAt ℝ 1 V (x, y - h x))
    (he : ∀ᶠ t in 𝓝 x, ∀ y ∈ Icc 0 (h t), (v t).vert y = V (t, y - h t)) :
    DifferentiableAt ℝ (auxiliary k h v) x ∧
    ∀ e : E, fderiv ℝ (auxiliary k h v) x e =
      (Shore.shape k).B (h x) 0 * V (x, 0 - h x) * fderiv ℝ h x e +
      ∫ y in (0:ℝ)..h x, fderiv ℝ (fun t =>
        (Shore.shape k).B (h t) (y - h x + h t) * V (t, y - h x)) x e := by
  let F := trial k (h x) V
  let p := (x,h x)
  have hf : ∀ y ∈ Icc 0 p.2, ContDiffAt ℝ 1 F.uncurry (p,y) :=
    fun y hy => trial_smooth hk hx (hv y hy)
  obtain ⟨hm, hi, _⟩ := moving (p := p) hx hf
  have hdg := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk hd.hasFDerivAt
  have ha := (hm.comp x hdg).congr_of_eventuallyEq (f₁ := auxiliary k h v) (by
    filter_upwards [he, hd.continuousAt.eventually (lt_mem_nhds hx)] with t ht hp
    exact translate hp ht (h x))
  refine ⟨ha.differentiableAt, fun e => ?_⟩
  rw [ha.fderiv, ContinuousLinearMap.comp_apply]
  change F p 0 * fderiv ℝ h x e + (∫ y in (0:ℝ)..h x,
    fderiv ℝ (fun q => F q y) p) (e,fderiv ℝ h x e) = _
  congr 1
  · simp [F, p, trial]
  · rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le,
      ContinuousLinearMap.integral_apply hi.1]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    have hfy : DifferentiableAt ℝ (fun q => F q y) p :=
      DifferentiableAt.comp p (g := F.uncurry) (f := fun q => (q,y))
        ((hf y (Ioc_subset_Icc_self hy)).differentiableAt one_ne_zero)
        (differentiableAt_id.prodMk (differentiableAt_const y))
    exact (congrArg (fun L : E →L[ℝ] ℝ => L e)
      (hfy.hasFDerivAt.comp x hdg).fderiv).symm

/-- The same differentiation argument gives local Lipschitz regularity
of the actual integral, with no uniform positive depth bound. -/
theorem auxiliary_locallyLipschitzOn {U : Set E}
    (hk : 0 ≤ k) (hp : ∀ x ∈ U, 0 < h x) (hl : LocallyLipschitzOn U h)
    (hv : ∀ x ∈ U, ∀ y ∈ Icc 0 (h x), ContDiffAt ℝ 1 V (x, y - h x))
    (he : ∀ x ∈ U, ∀ y ∈ Icc 0 (h x), (v x).vert y = V (x, y - h x)) :
    LocallyLipschitzOn U (auxiliary k h v) := by
  intro x hx
  let F := trial k (h x) V
  let p := (x,h x)
  have hf : ∀ y ∈ Icc 0 p.2, ContDiffAt ℝ 1 F.uncurry (p,y) :=
    fun y hy => trial_smooth hk (hp x hx) (hv x hx y hy)
  obtain ⟨K, T, ht, hK⟩ := (moving (p := p) (hp x hx) hf).2.2.exists_lipschitzOnWith
  obtain ⟨L, W, hw, hL⟩ := hl hx
  have hg : ContinuousWithinAt (fun t => (t,h t)) U x :=
    continuousWithinAt_id.prodMk (hl.continuousOn x hx)
  refine ⟨K * max 1 L, U ∩ (W ∩ (fun t => (t,h t)) ⁻¹' T),
    inter_mem self_mem_nhdsWithin (inter_mem hw (hg ht)), LipschitzOnWith.of_dist_le_mul ?_⟩
  intro a ha b hb
  rw [translate (hp a ha.1) (he a ha.1) (h x), translate (hp b hb.1) (he b hb.1) (h x)]
  exact (hK.dist_le_mul (a,h a) ha.2.2 (b,h b) hb.2.2).trans (by
    rw [NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((LipschitzWith.id.lipschitzOnWith.prodMk hL).dist_le_mul a ha.2.1 b hb.2.1)
      (by positivity))

end Calculus

section Horizontal

variable {k : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {h : H → ℝ} {s x : H} {V : H × ℝ → ℝ} {v : H → Test H}

private theorem profile {b : ℝ} (hk : 0 ≤ k) (hb : 0 < b) : Regular (Shore.shape k) b := by
  rcases hk.eq_or_lt with rfl | hk
  · simpa [Shore.shape] using regular_linear hb
  · simpa [Shore.shape, hk.ne'] using regular_hyperbolic hk hb

omit [CompleteSpace H] in
private theorem line {u : H → ℝ} (hu : DifferentiableAt ℝ u x) (e : H) :
    HasDerivAt (fun τ : ℝ => u (x + τ • e)) (fderiv ℝ u x e) 0 := by
  have hd : HasDerivAt (fun τ : ℝ => x + τ • e) e 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const e).const_add x
  exact hu.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)

private theorem gradient_line {u : H → ℝ} (hu : HasGradientAt u s x) (e : H) :
    HasDerivAt (fun τ : ℝ => u (x + τ • e)) ⟪e, s⟫_ℝ 0 := by
  rw [real_inner_comm, ← hu.fderiv_apply]
  exact line hu.differentiableAt e

/-- The witnesses for Lift.Directions are the actual straight horizontal
paths. The gradient here is the gradient of the integral itself. -/
theorem directions (hk : 0 ≤ k) (hx : 0 < h x) (hd : HasGradientAt h s x)
    (hv : ∀ y ∈ Icc 0 (h x), ContDiffAt ℝ 1 V (x, y - h x))
    (he : ∀ᶠ t in 𝓝 x, ∀ y ∈ Icc 0 (h t), (v t).vert y = V (t, y - h t))
    (hg : ∀ y ∈ Icc 0 (h x),
      HasGradientAt (fun t => V (t, y - h x)) ((v x).mixed y) x) :
    Directions (Shore.shape k) (h x) s (v x) (gradient (auxiliary k h v) x) := by
  intro e
  refine ⟨fun τ => h (x + τ • e), fun τ y => V (x + τ • e, y - h x),
    by simp, gradient_line hd e, ?_, ?_⟩
  · intro y hy
    exact ⟨by simpa using (he.self_of_nhds y hy).symm, gradient_line (hg y hy) e⟩
  · dsimp only
    rw [real_inner_comm, inner_gradient_left,
      (phi_fderiv hk hx hd.differentiableAt hv he).2 e, (line hd.differentiableAt e).deriv,
      zero_smul, add_zero]
    congr 1
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx.le] at hy
    have hb : DifferentiableAt ℝ
        (fun t => (Shore.shape k).B (h t) (y - h x + h t)) x :=
      ((profile hk hx).depth y).differentiableAt.comp x hd.differentiableAt
    exact (line (hb.mul (hg y hy).differentiableAt) e).deriv.symm

/-- In the column notation of Lift the moving boundary term vanishes.
The two remaining summands are the fixed-height profile derivative
times the slope and the physical mixed derivative times the profile. -/
theorem phi_gradient (hk : 0 ≤ k) (hx : 0 < h x) (hd : HasGradientAt h s x)
    (hv : ∀ y ∈ Icc 0 (h x), ContDiffAt ℝ 1 V (x, y - h x))
    (he : ∀ᶠ t in 𝓝 x, ∀ y ∈ Icc 0 (h t), (v t).vert y = V (t, y - h t))
    (hg : ∀ y ∈ Icc 0 (h x),
      HasGradientAt (fun t => V (t, y - h x)) ((v x).mixed y) x)
    (hs : Smooth (v x) (h x)) :
    HasGradientAt (auxiliary k h v) (leibniz (Shore.shape k) (h x) s (v x)) x := by
  rw [← expand_leibniz hx (profile hk hx) hs (directions hk hx hd hv he hg)]
  exact (phi_fderiv hk hx hd.differentiableAt hv he).1.hasGradientAt

end Horizontal

section Bank

variable {k x s : ℝ} {h : ℝ → ℝ} {V : ℝ × ℝ → ℝ} {v : ℝ → Test ℝ}

/-- Scalar form requiring no data on the horizontal test gradient itself.
The mixed derivative is taken with physical height held fixed. -/
theorem phi_deriv (hk : 0 ≤ k) (hx : 0 < h x) (hd : HasDerivAt h s x)
    (hv : ∀ y ∈ Icc 0 (h x), ContDiffAt ℝ 1 V (x, y - h x))
    (he : ∀ᶠ t in 𝓝 x, ∀ y ∈ Icc 0 (h t), (v t).vert y = V (t, y - h t))
    (hg : ∀ y ∈ Icc 0 (h x),
      HasDerivAt (fun t => V (t, y - h x)) ((v x).mixed y) x) :
    HasDerivAt (auxiliary k h v) (leibniz (Shore.shape k) (h x) s (v x)) x := by
  obtain ⟨ha, heq⟩ := phi_fderiv hk hx hd.differentiableAt hv he
  suffices deriv (auxiliary k h v) x = leibniz (Shore.shape k) (h x) s (v x) by
    rw [← this]
    exact ha.hasDerivAt
  have r := profile hk hx
  rw [deriv, heq 1, leibniz, r.bottom, zero_mul, zero_mul, zero_mul, zero_smul, zero_add, zero_add]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hx.le] at hy
  have hb : HasDerivAt (fun t => (Shore.shape k).B (h t) (y - h x + h t))
      ((Shore.shape k).D (h x) y * s) x := (r.depth y).comp x hd
  dsimp only
  rw [← deriv, (hb.fun_mul (hg y hy)).deriv, integrand, he.self_of_nhds y hy,
    sub_add_cancel, smul_eq_mul, smul_eq_mul]
  ring

/-- Inward bank coordinate d, outward signed slope s. This is the
pointwise derivative argument of Admissible.physical_bank, with the
auxiliary test written out. No endpoint derivative is used. -/
theorem bank_deriv {p : Shore.Law} (z : Shore.Collar p)
    (hd : ∀ᵐ d ∂volume.restrict (Ioc 0 p.δ), HasDerivAt z.h (-z.s d) d)
    (hv : ContDiff ℝ 1 V)
    (he : ∀ d ∈ Ioc 0 p.δ, ∀ y ∈ Icc 0 (z.h d), (v d).vert y = V (d, y - z.h d))
    (hg : ∀ᵐ d ∂volume.restrict (Ioc 0 p.δ), ∀ y ∈ Icc 0 (z.h d),
      HasDerivAt (fun t => V (t, y - z.h d)) ((v d).mixed y) d) :
    ∀ᵐ d ∂volume.restrict (Ioc 0 p.δ),
      deriv (auxiliary p.k z.h v) d =
        leibniz (Shore.shape p.k) (z.h d) (-z.s d) (v d) := by
  have hi : ∀ᵐ d ∂volume.restrict (Ioc 0 p.δ), d ∈ Ioo 0 p.δ := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hd, hg, hi, z.bounds] with d hd' hg' hi' hb
  obtain ⟨_, _, _, _, _, hw, hwh⟩ := hb
  exact (phi_deriv p.wave (hw.trans_le hwh) hd' (fun _ _ => hv.contDiffAt)
    (eventually_of_mem (Ioo_mem_nhds hi'.1 hi'.2) fun t ht => he t (Ioo_subset_Ioc_self ht))
    hg').deriv

end Bank

section Distribution

/-! ## Identifying the weak gradient on an open surface

Use the elementary vector fields `g • e` with constant direction e and
compact support in the open surface. These test all components of a
weak gradient. Localization keeps both the depth and its reciprocal
free of any Lipschitz requirement across the shore. -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
  {U : Set H} {u : H → ℝ} {s : H → H} {μ : Measure H}

omit [BorelSpace H] [FiniteDimensional ℝ H] in
/-- A change of representative on a null set preserves the weak tests. -/
theorem Weak.congr {t : H → H} (w : Weak μ U u s) (he : s =ᵐ[μ.restrict U] t) :
    Weak μ U u t := by
  refine ⟨w.val, w.grad.congr he, fun e => ?_, ?_⟩
  · exact (w.component e).congr (he.mono fun _ h => congrArg (fun a => ⟪a, e⟫_ℝ) h)
  intro e g hg hc hu
  obtain ⟨hi, hj, hp⟩ := w.parts e g hg hc hu
  have he' : (fun x => ⟪s x, g x • e⟫_ℝ) =ᵐ[μ.restrict U] fun x => ⟪t x, g x • e⟫_ℝ :=
    he.mono fun x h => congrArg (fun a => ⟪a, g x • e⟫_ℝ) h
  exact ⟨hi, hj.congr he', by rw [hp, integral_congr_ae he']⟩

variable [μ.IsAddHaarMeasure]

/-- Local Rademacher theorem on the open surface. -/
private theorem ae_diff (ho : IsOpen U) (hl : LocallyLipschitzOn U u) :
    ∀ᵐ x ∂μ.restrict U, DifferentiableAt ℝ u x := by
  have hloc (x : H) (hx : x ∈ U) :
      ∃ T ∈ 𝓝[U] x, ∀ᵐ t ∂μ, t ∈ T → DifferentiableAt ℝ u t := by
    obtain ⟨L, W, hw, hL⟩ := hl hx
    rw [ho.nhdsWithin_eq hx] at hw
    refine ⟨interior W, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr hw), ?_⟩
    filter_upwards [hL.ae_differentiableWithinAt_of_mem] with t ht htw
    exact (ht (interior_subset htw)).differentiableAt (mem_interior_iff_mem_nhds.mp htw)
  choose! T hT ht using hloc
  obtain ⟨S, hs, hc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hT
  rw [ae_restrict_iff' ho.measurableSet]
  have ha : ∀ᵐ t ∂μ, ∀ x ∈ S, t ∈ T x → DifferentiableAt ℝ u t :=
    (ae_ball_iff hc).mpr fun x h => ht x (hs h)
  filter_upwards [ha] with t ht hu
  obtain ⟨x, hx, htx⟩ := mem_iUnion₂.mp (hcov hu)
  exact ht x hx htx

omit [MeasurableSpace H] [BorelSpace H] in
/-- A global Lipschitz extension agreeing near just the compact set of
interest suffices for both integration by parts and local integrability. -/
private theorem local_extension (ho : IsOpen U) (hl : LocallyLipschitzOn U u)
    {K : Set H} (hc : IsCompact K) (hK : K ⊆ U) :
    ∃ (f : H → ℝ) (L : NNReal), LipschitzWith L f ∧ ∀ x ∈ K, u =ᶠ[𝓝 x] f := by
  obtain ⟨T, ht, hkt, htu⟩ := exists_compact_between hc ho hK
  obtain ⟨L, hL⟩ := (hl.mono htu).exists_lipschitzOnWith_of_compact ht
  obtain ⟨f, hf, he⟩ := hL.extend_real
  exact ⟨f, L, hf, fun _ hx => he.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp (hkt hx))⟩

private theorem component_integrable (ho : IsOpen U) (hl : LocallyLipschitzOn U u) (e : H) :
    LocallyIntegrableOn (fun x => ⟪gradient u x, e⟫_ℝ) U μ := by
  rw [locallyIntegrableOn_iff ho.isLocallyClosed]
  intro K hK hc
  obtain ⟨f, L, hf, he⟩ := local_extension ho hl hc hK
  apply ((hf.locallyIntegrable_lineDeriv e).integrableOn_isCompact hc).congr
  filter_upwards [ae_restrict_of_ae hf.ae_differentiableAt, ae_restrict_mem hc.measurableSet]
    with x hx hmem
  rw [inner_gradient_left, (he x hmem).fderiv_eq, hx.lineDeriv_eq_fderiv]

/-- The classical gradient of a locally Lipschitz function is its weak
gradient. Only an extension near the support of each probe is used. -/
theorem weak_of_locallyLipschitzOn (ho : IsOpen U) (hl : LocallyLipschitzOn U u) :
    Weak μ U u (gradient u) := by
  refine ⟨hl.continuousOn.aestronglyMeasurable ho.measurableSet, ?_,
    component_integrable ho hl, ?_⟩
  · exact ((InnerProductSpace.toDual ℝ H).symm.continuous.measurable.comp
      (measurable_fderiv ℝ u)).aestronglyMeasurable
  intro e g hg hc hs
  obtain ⟨f, L, hf, he⟩ := local_extension ho hl hc.isCompact hs
  obtain ⟨M, hm⟩ := hg.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  have h₁ : (fun x => lineDeriv ℝ f x e * g x) =ᵐ[μ]
      fun x => ⟪gradient u x, g x • e⟫_ℝ := by
    filter_upwards [hf.ae_differentiableAt] with x hx
    by_cases ht : x ∈ tsupport g
    · rw [real_inner_smul_right, inner_gradient_left, (he x ht).fderiv_eq,
        hx.lineDeriv_eq_fderiv, mul_comm]
    · simp [image_eq_zero_of_notMem_tsupport ht]
  have h₂ (x : H) : lineDeriv ℝ g x (-e) * f x = -(u x * fderiv ℝ g x e) := by
    rw [((hg.differentiable one_ne_zero) x).lineDeriv_eq_fderiv, map_neg]
    by_cases ht : x ∈ tsupport g
    · rw [(he x ht).self_of_nhds, neg_mul, mul_comm]
    · simp [fderiv_of_notMem_tsupport ℝ ht]
  have hfg : Integrable (fun x => lineDeriv ℝ f x e * g x) μ :=
    (hf.locallyIntegrable_lineDeriv e).integrable_smul_right_of_hasCompactSupport
      hg.continuous hc
  have hgf : Integrable (fun x => u x * fderiv ℝ g x e) μ := by
    have hi : Integrable (fun x => f x * fderiv ℝ g x e) μ :=
      hf.continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
        ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hc.fderiv_apply ℝ e)
    apply hi.congr
    filter_upwards with x
    by_cases ht : x ∈ tsupport g
    · rw [(he x ht).self_of_nhds]
    · simp [fderiv_of_notMem_tsupport ℝ ht]
  refine ⟨hgf.integrableOn, (hfg.congr h₁).integrableOn, ?_⟩
  have hp := hf.integral_lineDeriv_mul_eq (μ := μ) hm hc e
  rw [integral_congr_ae h₁] at hp
  simp_rw [h₂, integral_neg] at hp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        simp [fderiv_of_notMem_tsupport ℝ (mt (@hs x) hx)]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)]), hp, neg_neg]

omit [μ.IsAddHaarMeasure] in
/-- Uniqueness for the elementary probes, first in each direction
and then simultaneously in a finite orthonormal basis. -/
theorem Weak.ae_eq {t : H → H} (ho : IsOpen U) (hs : Weak μ U u s) (ht : Weak μ U u t) :
    s =ᵐ[μ.restrict U] t := by
  have comp (e : H) : ∀ᵐ x ∂μ.restrict U, ⟪s x, e⟫_ℝ = ⟪t x, e⟫_ℝ := by
    rw [ae_restrict_iff' ho.measurableSet]
    suffices h : ∀ᵐ x ∂μ, x ∈ U → ⟪s x, e⟫_ℝ - ⟪t x, e⟫_ℝ = 0 from
      h.mono fun _ hx hu => sub_eq_zero.mp (hx hu)
    refine ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hs.component e).sub (ht.component e)) ?_
    intro g hg hc hu
    have hg' : ContDiff ℝ 1 g := hg.of_le (by simp)
    obtain ⟨_, hsi, hse⟩ := hs.parts e g hg' hc hu
    obtain ⟨_, hti, hte⟩ := ht.parts e g hg' hc hu
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport (mt (@hu x) hx)])]
    simp only [real_inner_smul_right] at hsi hti hse hte
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub hsi hti, neg_injective (hse.symm.trans hte), sub_self]
  let b := stdOrthonormalBasis ℝ H
  have h : ∀ᵐ x ∂μ.restrict U, ∀ i, ⟪s x, b i⟫_ℝ = ⟪t x, b i⟫_ℝ :=
    ae_all_iff.mpr fun i => comp (b i)
  filter_upwards [h] with x hx
  refine (b.sum_repr' (s x)).symm.trans (Eq.trans ?_ (b.sum_repr' (t x)))
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm, hx i, real_inner_comm]

/-- A weak depth gradient on the open surface agrees almost everywhere
with the pointwise derivative needed by the column calculation. -/
theorem Weak.ae_hasGradientAt (ho : IsOpen U) (hl : LocallyLipschitzOn U u)
    (hs : Weak μ U u s) : ∀ᵐ x ∂μ.restrict U, HasGradientAt u (s x) x := by
  filter_upwards [ae_diff ho hl, hs.ae_eq ho (weak_of_locallyLipschitzOn ho hl)] with x hx he
  rw [he]
  exact hx.hasGradientAt

variable {k : ℝ} {h : H → ℝ} {V : H × ℝ → ℝ} {G : H × ℝ → H} {v : H → Test H}

/-- Both pieces of derivative data for the auxiliary test, for local
physical extensions and a depth specified by its weak gradient. -/
theorem weak_directions (ho : IsOpen U) (hk : 0 ≤ k) (hp : ∀ x ∈ U, 0 < h x)
    (hl : LocallyLipschitzOn U h) (hd : Weak μ U h s)
    (hv : ∀ x ∈ U, ∀ y ∈ Icc 0 (h x), ContDiffAt ℝ 1 V (x, y - h x))
    (he : ∀ x ∈ U, ∀ y ∈ Icc 0 (h x), (v x).vert y = V (x, y - h x))
    (hg : ∀ᵐ x ∂μ.restrict U, ∀ y ∈ Icc 0 (h x),
      HasGradientAt (fun t => V (t, y - h x)) ((v x).mixed y) x) :
    Weak μ U (auxiliary k h v) (gradient (auxiliary k h v)) ∧
    ∀ᵐ x ∂μ.restrict U, Directions (Shore.shape k) (h x) (s x) (v x)
      (gradient (auxiliary k h v) x) := by
  refine ⟨weak_of_locallyLipschitzOn ho (auxiliary_locallyLipschitzOn hk hp hl hv he), ?_⟩
  filter_upwards [ae_restrict_mem ho.measurableSet, hd.ae_hasGradientAt ho hl, hg]
    with x hx hd' hg'
  exact directions hk (hp x hx) hd' (hv x hx) (eventually_of_mem (ho.mem_nhds hx) he) hg'

omit [MeasurableSpace H] [BorelSpace H] in
private theorem mixed_continuous (hv : ContDiff ℝ 1 V) :
    Continuous (fun p : H × ℝ => gradient (fun t => V (t,p.2)) p.1) := by
  have hf : ContDiffOn ℝ 1 (fun (x : H) (z : ℝ) => V (x,z)).uncurry
      (univ ×ˢ univ) := hv.contDiffOn
  have hc := (hf.fderiv_left isOpen_univ (n := 0)).continuousOn
  rw [univ_prod_univ, continuousOn_univ] at hc
  exact (InnerProductSpace.toDual ℝ H).symm.continuous.comp hc

/-- Weak horizontal derivatives of V on almost every physical height
slice suffice. Continuity recovers the values on each entire column,
including the two endpoints. The horizontal slice is open and contains
only the surface points where that height lies above the bottom. -/
theorem mixed_at (ho : IsOpen U) (hh : ContinuousOn h U)
    (hv : ContDiff ℝ 1 V) (hc : Continuous G)
    (hw : ∀ᵐ z ∂(volume : Measure ℝ), z < 0 →
      Weak μ {x ∈ U | -h x < z} (fun t => V (t,z)) (fun t => G (t,z)))
    {x : H} (hx : x ∈ U) (hp : 0 < h x) {y : ℝ} (hy : y ∈ Icc 0 (h x)) :
    HasGradientAt (fun t => V (t, y - h x)) (G (x, y - h x)) x := by
  have hs (z : ℝ) : ContDiff ℝ 1 (fun t => V (t,z)) :=
    hv.comp (contDiff_id.prodMk contDiff_const)
  let D := fun (t : H) (z : ℝ) => gradient (fun q => V (q,z)) t
  have ha : D x =ᵐ[volume.restrict (Icc (-h x) 0)] fun z => G (x,z) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_of_ae hw, ae_restrict_mem measurableSet_Ioo] with z hz hyz
    let A := {t ∈ U | -h t < z}
    have ha : IsOpen A := by
      apply isOpen_iff_mem_nhds.mpr
      intro t ht
      exact inter_mem (ho.mem_nhds ht.1)
        ((hh.neg.continuousAt (ho.mem_nhds ht.1)).eventually (gt_mem_nhds ht.2))
    have hl : LocallyLipschitzOn A (fun t => V (t,z)) := by
      intro t _
      obtain ⟨K, T, ht, hK⟩ := ((hs z).contDiffAt (x := t)).exists_lipschitzOnWith
      exact ⟨K, T, mem_nhdsWithin_of_mem_nhds ht, hK⟩
    have he := (weak_of_locallyLipschitzOn ha hl).ae_eq ha (hz hyz.2)
    exact Measure.eqOn_open_of_ae_eq he ha
      ((mixed_continuous hv).comp (continuous_id.prodMk continuous_const)).continuousOn
      (hc.comp (continuous_id.prodMk continuous_const)).continuousOn ⟨hx, hyz.1⟩
  have he := Measure.eqOn_Icc_of_ae_eq volume (neg_lt_zero.mpr hp).ne ha
    ((mixed_continuous hv).comp (continuous_const.prodMk continuous_id)).continuousOn
    (hc.comp (continuous_const.prodMk continuous_id)).continuousOn
  have he' : D x (y - h x) = G (x, y - h x) :=
    he (show y - h x ∈ Icc (-h x) 0 from ⟨by linarith [hy.1], sub_nonpos.mpr hy.2⟩)
  rw [← he']
  exact ((hs _).differentiable one_ne_zero x).hasGradientAt

/-- Law 2 from weak derivatives of h and V. The same actual gradient
satisfies the distributional tests and supplies the directional data.
No smoothness assumption on the horizontal test gradient is needed. -/
theorem physical (ho : IsOpen U) (hk : 0 ≤ k) (hp : ∀ x ∈ U, 0 < h x)
    (hl : LocallyLipschitzOn U h) (hd : Weak μ U h s)
    (hv : ContDiff ℝ 1 V) (hc : Continuous G)
    (hw : ∀ᵐ z ∂(volume : Measure ℝ), z < 0 →
      Weak μ {x ∈ U | -h x < z} (fun t => V (t,z)) (fun t => G (t,z)))
    (he : ∀ x ∈ U, ∀ y ∈ Icc 0 (h x),
      (v x).vert y = V (x, y - h x) ∧ (v x).mixed y = G (x, y - h x)) :
    Weak μ U (auxiliary k h v) (gradient (auxiliary k h v)) ∧
    ∀ᵐ x ∂μ.restrict U, Directions (Shore.shape k) (h x) (s x) (v x)
      (gradient (auxiliary k h v) x) := by
  refine weak_directions ho hk hp hl hd (fun _ _ _ _ => hv.contDiffAt)
    (fun t ht y hy => (he t ht y hy).1) ?_
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx y hy
  rw [(he x hx y hy).2]
  exact mixed_at ho hl.continuousOn hv hc hw hx (hp x hx) hy

/-- The gradient in the weak tests is the explicit column formula when
the remaining vertical data of Lift.Smooth are present. -/
theorem physical_leibniz (ho : IsOpen U) (hk : 0 ≤ k) (hp : ∀ x ∈ U, 0 < h x)
    (hl : LocallyLipschitzOn U h) (hd : Weak μ U h s)
    (hv : ContDiff ℝ 1 V) (hc : Continuous G)
    (hw : ∀ᵐ z ∂(volume : Measure ℝ), z < 0 →
      Weak μ {x ∈ U | -h x < z} (fun t => V (t,z)) (fun t => G (t,z)))
    (he : ∀ x ∈ U, ∀ y ∈ Icc 0 (h x),
      (v x).vert y = V (x, y - h x) ∧ (v x).mixed y = G (x, y - h x))
    (hs : ∀ᵐ x ∂μ.restrict U, Smooth (v x) (h x)) :
    Weak μ U (auxiliary k h v) (fun x => leibniz (Shore.shape k) (h x) (s x) (v x)) ∧
    ∀ᵐ x ∂μ.restrict U, HasGradientAt (auxiliary k h v)
      (leibniz (Shore.shape k) (h x) (s x) (v x)) x := by
  obtain ⟨ha, hb⟩ := physical ho hk hp hl hd hv hc hw he
  have hL := auxiliary_locallyLipschitzOn hk hp hl (V := V) (v := v)
    (fun _ _ _ _ => hv.contDiffAt) (fun t ht y hy => (he t ht y hy).1)
  have heq : gradient (auxiliary k h v) =ᵐ[μ.restrict U]
      fun x => leibniz (Shore.shape k) (h x) (s x) (v x) := by
    filter_upwards [ae_restrict_mem ho.measurableSet, hb, hs] with x hx hb' hs'
    exact expand_leibniz (hp x hx) (profile hk (hp x hx)) hs' hb'
  have hw' := ha.congr heq
  exact ⟨hw', hw'.ae_hasGradientAt ho hL⟩

omit [μ.IsAddHaarMeasure] [BorelSpace H] in
/-- Passage to arbitrary compactly supported C¹ vector probes. Their
divergence is the trace of the actual derivative. This gives the three
probe conclusions of Admissible.WeakGradient on such a family. -/
theorem Weak.vector (w : Weak μ U u s) (q : H → H) (hq : ContDiff ℝ 1 q)
    (hc : HasCompactSupport q) (hs : tsupport q ⊆ U) :
    IntegrableOn (fun x => u x * LinearMap.trace ℝ H (fderiv ℝ q x).toLinearMap) U μ ∧
    IntegrableOn (fun x => ⟪s x, q x⟫_ℝ) U μ ∧
    (∫ x in U, u x * LinearMap.trace ℝ H (fderiv ℝ q x).toLinearMap ∂μ) =
      -(∫ x in U, ⟪s x, q x⟫_ℝ ∂μ) := by
  let b := stdOrthonormalBasis ℝ H
  let g := fun i => (innerSL ℝ (b i)) ∘ q
  have hpart (i) := w.parts (b i) (g i) ((innerSL ℝ (b i)).contDiff.comp hq)
    (hc.comp_left (map_zero _)) ((tsupport_comp_subset (g := innerSL ℝ (b i))
      (map_zero _) q).trans hs)
  let A := fun i x => u x * fderiv ℝ (g i) x (b i)
  let B := fun i x => ⟪s x, g i x • b i⟫_ℝ
  have ha : (fun x => u x * LinearMap.trace ℝ H (fderiv ℝ q x).toLinearMap) =
      fun x => ∑ i, A i x := by
    funext x
    rw [LinearMap.trace_eq_sum_inner _ b, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hd := ((innerSL ℝ (b i)).hasFDerivAt.comp x
      ((hq.differentiable one_ne_zero x).hasFDerivAt)).fderiv
    dsimp only [A, g]
    rw [hd]
    rfl
  have hb : (fun x => ⟪s x, q x⟫_ℝ) = fun x => ∑ i, B i x := by
    funext x
    dsimp only [B, g, Function.comp_apply, innerSL_apply_apply]
    rw [← inner_sum, b.sum_repr']
  have hai : ∀ i ∈ Finset.univ, Integrable (A i) (μ.restrict U) := fun i _ => (hpart i).1
  have hbi : ∀ i ∈ Finset.univ, Integrable (B i) (μ.restrict U) := fun i _ => (hpart i).2.1
  rw [ha, hb]
  refine ⟨integrable_finsetSum _ hai, integrable_finsetSum _ hbi, ?_⟩
  rw [integral_finsetSum _ hai, integral_finsetSum _ hbi, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (hpart i).2.2

end Distribution

/-- Bank specialization starting with the weak signed derivative on
the open interval and the same truncated Lipschitz bounds as in
Admissible.physical_bank. The physical mixed derivative is also weak
on horizontal slices. The final equality uses the inward variable. -/
theorem bank_weak {p : Shore.Law} (z : Shore.Collar p)
    {v : ℝ → Test ℝ} {V G : ℝ × ℝ → ℝ}
    (hl : ∀ a ∈ Ioc 0 p.δ, ∃ L, LipschitzOnWith L z.h (Icc a p.δ))
    (hd : Weak volume (Ioo 0 p.δ) z.h (fun d => -z.s d))
    (hv : ContDiff ℝ 1 V) (hc : Continuous G)
    (hw : ∀ᵐ r ∂(volume : Measure ℝ), r < 0 →
      Weak volume {d ∈ Ioo 0 p.δ | -z.h d < r} (fun t => V (t,r)) (fun t => G (t,r)))
    (he : ∀ d ∈ Ioc 0 p.δ, ∀ y ∈ Icc 0 (z.h d),
      (v d).vert y = V (d, y - z.h d) ∧ (v d).mixed y = G (d, y - z.h d)) :
    ∀ᵐ d ∂volume.restrict (Ioc 0 p.δ), deriv (auxiliary p.k z.h v) d =
      leibniz (Shore.shape p.k) (z.h d) (-z.s d) (v d) := by
  have hL : LocallyLipschitzOn (Ioo 0 p.δ) z.h := by
    intro d hd
    obtain ⟨a, ha, had⟩ := exists_between hd.1
    obtain ⟨L, hL⟩ := hl a ⟨ha, (had.trans hd.2).le⟩
    exact ⟨L, Icc a p.δ, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds had hd.2), hL⟩
  have ha := hd.ae_hasGradientAt isOpen_Ioo hL
  have hi := ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := p.δ))
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at ha hi
  apply bank_deriv z (ha.mono fun _ h => h.hasDerivAt') hv
    (fun d hd y hy => (he d hd y hy).1)
  filter_upwards [hi, z.bounds] with d hd hb y hy
  obtain ⟨_, _, _, _, _, hw', hwh⟩ := hb
  rw [(he d (Ioo_subset_Ioc_self hd) y hy).2]
  exact (mixed_at isOpen_Ioo hL.continuousOn hv hc hw hd (hw'.trans_le hwh) hy).hasDerivAt'

section Check

/-- On a sloping bottom h(t) = 1 + 2t, use the physical test
(1 + t)z + z²/2. Its vertical derivative varies with both coordinates.
For the linear profile the slope and mixed terms integrate to 1/3
and 1/2, respectively. -/
example :
    HasDerivAt (fun t : ℝ => ∫ y in (0:ℝ)..(1 + 2*t),
      y / (1 + 2*t) * (1 + t + (y - (1 + 2*t)))) (5/6) 0 := by
  let h := fun t : ℝ => 1 + 2*t
  let V := fun p : ℝ × ℝ => 1 + p.1 + p.2
  let v := fun t => Test.mk (H := ℝ) (fun y => y - h t)
    (fun y => V (t, y - h t)) (fun _ => 1)
  have hd : HasDerivAt h 2 0 := by
    simpa [h] using ((hasDerivAt_id' (0:ℝ)).const_mul 2).const_add 1
  have hm (y : ℝ) : HasDerivAt (fun t => V (t, y - h 0)) ((v 0).mixed y) 0 :=
    ((hasDerivAt_id' (0:ℝ)).const_add 1).add_const (y - h 0)
  have ha := phi_deriv (k := 0) (v := v) (V := V) le_rfl (by norm_num [h]) hd
    (fun _ _ => by unfold V; fun_prop) (Eventually.of_forall fun _ _ _ => rfl) (fun y _ => hm y)
  have he : leibniz (Shore.shape 0) (h 0) 2 (v 0) = 5/6 := by
    have e : integrand linear (h 0) 2 (v 0) = fun y => 3*y - 2*y^2 := by
      funext y
      simp [integrand, linear, h, v, V]
      ring
    rw [leibniz, show Shore.shape 0 = linear by simp [Shore.shape], e,
      (regular_linear (show 0 < h 0 by norm_num [h])).bottom, zero_mul, zero_smul, zero_add,
      intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_pow]
    norm_num [h]
  rw [he] at ha
  change HasDerivAt (fun t => phi (Shore.shape 0) (h t) (v t)) (5/6) 0 at ha
  rw [show Shore.shape 0 = linear by simp [Shore.shape]] at ha
  exact ha

end Check

end Sloshing.Bottom
