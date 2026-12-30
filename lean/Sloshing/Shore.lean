-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Thomson
public import Sloshing.Lift

public import Sloshing.Definitions

@[expose] public section
noncomputable section

namespace Sloshing.Shore

/-! # Law 2, case (ii). Weak tests on a shoreline collar
Version 1.00, 2026-12-29. We use inward distance d and the outward current.
The radial Jacobian is included in both J and the signed source f. -/

open MeasureTheory Set Filter Sloshing.Thomson
open scoped Topology RealInnerProductSpace InnerProductSpace InnerProduct

section Ramps

variable {a b δ : ℝ} {J f v : ℝ → ℝ}

theorem pulse_integrable (a b δ : ℝ) : IntervalIntegrable (pulse a b) volume 0 δ := by
  rw [intervalIntegrable_iff]
  exact (intervalIntegrable_iff.mp intervalIntegrable_const).indicator measurableSet_Ioc

theorem ramp_one {t : ℝ} (ht : 0 ≤ t) (hta : t ≤ a) : ramp a b t = 1 := by
  unfold ramp primitive pulse
  rw [intervalIntegral.integral_of_le ht, setIntegral_indicator measurableSet_Ioc,
    show Ioc (0:ℝ) t ∩ Ioc a b = ∅ by ext x; simp; grind]
  simp

theorem ramp_zero {t : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbt : b ≤ t) : ramp a b t = 0 := by
  unfold ramp primitive pulse
  rw [intervalIntegral.integral_of_le (ha.trans (hab.le.trans hbt)),
    setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right (Ioc_subset_Ioc ha hbt),
    ← intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_const, smul_eq_mul,
    mul_inv_cancel₀ (sub_pos.mpr hab).ne', sub_self]

theorem ramp_deriv (a b δ : ℝ) :
    ∀ᵐ t ∂volume, t ∈ uIcc (0:ℝ) δ → -deriv (ramp a b) t = pulse a b t := by
  filter_upwards [(pulse_integrable a b δ).ae_hasDerivAt_integral] with t ht h
  have hd : HasDerivAt (ramp a b) (-pulse a b t) t :=
    (ht h 0 left_mem_uIcc).const_sub 1
  rw [hd.deriv, neg_neg]

theorem ramp_test (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ δ) : Test δ (ramp a b) := by
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => (1:ℝ)) 0 δ :=
    ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const
  refine ⟨hc.sub ((pulse_integrable a b δ).absolutelyContinuousOnInterval_intervalIntegral
    left_mem_uIcc), ramp_zero ha hab hb, ?_⟩
  have hi : IntervalIntegrable ((Ioc a b).indicator (fun _ => ((b-a)⁻¹)^2)) volume 0 δ := by
    rw [intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp intervalIntegrable_const).indicator measurableSet_Ioc
  apply hi.congr_ae
  filter_upwards [ae_restrict_of_ae (ramp_deriv a b δ),
    ae_restrict_mem measurableSet_uIoc] with t hd ht
  rw [← neg_sq (deriv _ _), hd (uIoc_subset_uIcc ht)]
  by_cases h : t ∈ Ioc a b <;> simp [pulse, h]

/-- Integration by parts uses only the known zero of the source primitive
at d = 0. No value or continuity of the current there is needed. -/
theorem parts (hf : IntervalIntegrable f volume 0 δ)
    (hv : AbsolutelyContinuousOnInterval v 0 δ) (hend : primitive f δ * v δ = 0) :
    (∫ t in (0:ℝ)..δ, primitive f t * (-deriv v t)) = ∫ t in (0:ℝ)..δ, f t * v t := by
  have hp : AbsolutelyContinuousOnInterval (primitive f) 0 δ :=
    hf.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hz : primitive f 0 = 0 := by simp [primitive]
  simp_rw [mul_neg]
  rw [intervalIntegral.integral_neg, hp.integral_mul_deriv_eq_deriv_mul hv,
    hend, hz, zero_mul, sub_zero, zero_sub, neg_neg]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hf.ae_hasDerivAt_integral] with t ht h
  exact congrArg (· * v t) (ht (uIoc_subset_uIcc h) 0 left_mem_uIcc).deriv

theorem ramp_average (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ δ) (J : ℝ → ℝ) :
    (∫ t in (0:ℝ)..δ, J t * (-deriv (ramp a b) t)) =
      (∫ t in a..b, J t) * (b-a)⁻¹ := by
  have he : (∫ t in (0:ℝ)..δ, J t * (-deriv (ramp a b) t)) =
      ∫ t in (0:ℝ)..δ, (Ioc a b).indicator (fun x => J x * (b-a)⁻¹) t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ramp_deriv a b δ] with t hd ht
    rw [hd (uIoc_subset_uIcc ht)]
    by_cases h : t ∈ Ioc a b <;> simp [pulse, h]
  rw [he, intervalIntegral.integral_of_le (ha.trans (hab.le.trans hb)),
    setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right (Ioc_subset_Ioc ha hb),
    integral_mul_const, intervalIntegral.integral_of_le hab.le]

theorem Weak.ramps (h : Weak δ J f) : RampTests δ J f :=
  fun _ _ ha hab hb => h _ (ramp_test ha.le hab hb)

theorem ramp_integral (hf : IntervalIntegrable f volume 0 δ) (hw : RampTests δ J f)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ δ) :
    (∫ t in a..b, J t) = ∫ t in a..b, primitive f t := by
  have h := ramp_test ha.le hab hb
  have he := (hw a b ha hab hb).trans (parts hf h.1 (by rw [h.2.1, mul_zero])).symm
  rw [ramp_average ha.le hab hb, ramp_average ha.le hab hb] at he
  exact mul_right_cancel₀ (inv_ne_zero (sub_pos.mpr hab).ne') he

/-- Equality of all interior ramp averages identifies the current a.e.
Differentiate the primitives with the common base point δ. -/
theorem flux_eq (hδ : 0 < δ) (hJ : IntervalIntegrable J volume 0 δ)
    (hf : IntervalIntegrable f volume 0 δ) (hw : RampTests δ J f) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 δ), J t = primitive f t := by
  have hp : IntervalIntegrable (primitive f) volume 0 δ :=
    (hf.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn.intervalIntegrable
  rw [← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hJ.ae_hasDerivAt_integral,
    ae_restrict_of_ae hp.ae_hasDerivAt_integral] with t ht hj hd
  have ht' : t ∈ uIcc (0:ℝ) δ := by
    rw [uIcc_of_le hδ.le]
    exact Ioo_subset_Icc_self ht
  have he : (fun x => ∫ s in δ..x, J s) =ᶠ[𝓝 t] fun x => ∫ s in δ..x, primitive f s := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    rw [intervalIntegral.integral_symm x δ, intervalIntegral.integral_symm x δ,
      ramp_integral hf hw hx.1 hx.2 le_rfl]
  exact ((hj ht' δ right_mem_uIcc).congr_of_eventuallyEq he.symm).unique
    (hd ht' δ right_mem_uIcc)

end Ramps

section Equation

variable {a b δ D : ℝ} {ρ A V J f v : ℝ → ℝ}

/-- Recover the equation for non-centered tests in the zero mode and canal.
The centering constant uses the whole surface, even for a single bank. -/
theorem of_centered (hρ : IntervalIntegrable ρ volume 0 D)
    (hm : (∫ t in (0:ℝ)..D, ρ t) ≠ 0)
    (hf : IntervalIntegrable f volume 0 D) (hz : (∫ t in (0:ℝ)..D, f t) = 0)
    (h : ∀ v, Admissible D ρ A 0 v → (∫ t in (0:ℝ)..D, ρ t * v t) = 0 →
      (∫ t in (0:ℝ)..D, J t * (-deriv v t)) = ∫ t in (0:ℝ)..D, f t * v t) :
    Equation D ρ A 0 J f := by
  intro v hv
  let c := (∫ t in (0:ℝ)..D, ρ t * v t) / (∫ t in (0:ℝ)..D, ρ t)
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 D :=
    ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const
  have ha : Admissible D ρ A 0 (fun t => v t - c) := by
    refine ⟨hv.1.sub hc, hρ.mul_continuousOn
      ((hv.1.continuousOn.sub continuousOn_const).pow 2), ?_, ?_⟩
    · simpa only [deriv_sub_const] using hv.2.2.1
    · simp
  have hc' : (∫ t in (0:ℝ)..D, ρ t * (v t - c)) = 0 := by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub (hρ.mul_continuousOn hv.1.continuousOn) (hρ.mul_const _),
      intervalIntegral.integral_mul_const, mul_comm _ c, div_mul_cancel₀ _ hm, sub_self]
  have he := h _ ha hc'
  simp_rw [deriv_sub_const, mul_sub] at he
  rwa [intervalIntegral.integral_sub (hf.mul_continuousOn hv.1.continuousOn) (hf.mul_const _),
    intervalIntegral.integral_mul_const, hz, zero_mul, sub_zero] at he

/-- A potential singular at the disk center need only be integrable on the collar. -/
theorem ramp_admissible (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ δ) (hD : δ ≤ D)
    (hρ : IntervalIntegrable ρ volume 0 D) (hA : IntervalIntegrable A volume 0 D)
    (hV : IntervalIntegrable V volume 0 δ) : Admissible D ρ A V (ramp a b) := by
  have hd := ha.trans (hab.le.trans hb)
  have h := (ramp_test ha hab (hb.trans hD)).1
  refine ⟨h, hρ.mul_continuousOn (h.continuousOn.pow 2), ?_, ?_⟩
  · have hi : IntervalIntegrable ((Ioc a b).indicator (fun t => A t * ((b-a)⁻¹)^2))
        volume 0 D := by
      rw [intervalIntegrable_iff]
      exact (intervalIntegrable_iff.mp (hA.mul_const _)).indicator measurableSet_Ioc
    apply hi.congr_ae
    filter_upwards [ae_restrict_of_ae (ramp_deriv a b D),
      ae_restrict_mem measurableSet_uIoc] with t hder ht
    rw [← neg_sq (deriv _ _), hder (uIoc_subset_uIcc ht)]
    by_cases h' : t ∈ Ioc a b <;> simp [pulse, h']
  · refine (hV.mul_continuousOn ((ramp_test ha hab hb).1.continuousOn.pow 2)).trans ?_
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hD]
    apply (integrableOn_zero (μ := volume) (s := Ioc δ D) (ε' := ℝ)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp [ramp_zero ha hab (hb.trans ht.1.le)]

private theorem truncate {g : ℝ → ℝ} (hd : 0 ≤ δ) (hD : δ ≤ D)
    (hz : ∀ t, δ < t → g t = 0) :
    (∫ t in (0:ℝ)..D, g t) = ∫ t in (0:ℝ)..δ, g t := by
  rw [intervalIntegral.integral_of_le (hd.trans hD), intervalIntegral.integral_of_le hd,
    ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases ht : t ≤ δ
  · simp [Set.indicator, mem_Ioc, ht, ht.trans hD]
  · simp [Set.indicator, hz t (lt_of_not_ge ht)]

theorem Equation.ramps (h : Equation D ρ A V J f) (hD : δ ≤ D)
    (hρ : IntervalIntegrable ρ volume 0 D) (hA : IntervalIntegrable A volume 0 D)
    (hV : IntervalIntegrable V volume 0 δ) : RampTests δ J f := by
  intro a b ha hab hb
  have hd := ha.le.trans (hab.le.trans hb)
  have he := h _ (ramp_admissible ha.le hab hb hD hρ hA hV)
  rw [ramp_average ha.le hab (hb.trans hD),
    truncate hd hD (fun t ht => by simp [ramp_zero ha.le hab (hb.trans ht.le)])] at he
  rw [ramp_average ha.le hab hb, he]

end Equation

namespace Law
variable (p : Law)

theorem K_pos : 0 < p.K := by
  have := p.wave
  have := p.ceiling
  have := p.depth
  unfold K
  positivity

theorem C_nonneg : 0 ≤ p.C := by
  have := p.K_pos
  have := p.jac
  unfold C
  positivity

theorem M_nonneg : 0 ≤ p.M := by
  have := p.jac
  unfold M
  positivity

theorem profile {h : ℝ} (hh : 0 < h) (hb : h ≤ p.H) :
    0 < matched p.k h ∧ h ≤ (1+p.k*p.H) * matched p.k h := by
  unfold matched
  split_ifs with hk
  · simpa [hk] using hh
  · have hk' := lt_of_le_of_ne p.wave (Ne.symm hk)
    exact ⟨weight_pos hk' hh, (weight_bounds hk' hh.le hb).2.1⟩

theorem coefficient {d h s : ℝ} (hd : 0 < d)
    (hlo : p.c * d^p.α ≤ h) (hhi : h ≤ p.H) (hs : |s| ≤ p.S * d^(p.α-1)) :
    s^2 * (A2 (p.k*h) / matched p.k h) ≤ p.S^2 * p.K * d^(p.α-2) := by
  have hc := p.depth
  have hh : 0 < h := lt_of_lt_of_le (by positivity) hlo
  obtain ⟨hw, hw'⟩ := p.profile hh hhi
  obtain ⟨hA, hA'⟩ := A2_range (mul_nonneg p.wave hh.le)
  have hK : d^p.α ≤ p.K * matched p.k h := by
    rw [K, div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
    exact hlo.trans hw'
  have he : (d^(p.α-1))^2 = d^(p.α-2) * d^p.α := by
    rw [sq, ← Real.rpow_add hd, ← Real.rpow_add hd]
    congr 1
    ring
  rw [← mul_div_assoc, div_le_iff₀ hw]
  calc
    _ ≤ s^2 * 1 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ ≤ (p.S * d^(p.α-1))^2 := by
      rw [mul_one, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hs _
    _ = p.S^2 * d^(p.α-2) * d^p.α := by rw [mul_pow, he, mul_assoc]
    _ ≤ p.S^2 * d^(p.α-2) * (p.K * matched p.k h) :=
      mul_le_mul_of_nonneg_left hK (by positivity)
    _ = _ := by ring

theorem cost_le {d ρ h s : ℝ} (hd : 0 < d) (hr : p.ℓ ≤ ρ)
    (hlo : p.c * d^p.α ≤ h) (hhi : h ≤ p.H) (hs : |s| ≤ p.S * d^(p.α-1)) (j : ℝ) :
    0 ≤ p.cost ρ h s j ∧ p.cost ρ h s j ≤ p.C * d^(p.α-2) * (ρ*j)^2 := by
  have hc := p.depth
  have hh : 0 < h := lt_of_lt_of_le (by positivity) hlo
  have hw := (p.profile hh hhi).1
  have ha := (A2_range (mul_nonneg p.wave hh.le)).1
  have hl := p.jac
  have hρ := hl.trans_le hr
  have hk := p.K_pos
  unfold cost C
  refine ⟨by positivity, ?_⟩
  calc
    _ = 2 * ρ * j^2 * (s^2 * (A2 (p.k*h) / matched p.k h)) := by ring
    _ ≤ 2 * ρ * j^2 * (p.S^2 * p.K * d^(p.α-2)) :=
      mul_le_mul_of_nonneg_left (p.coefficient hd hlo hhi hs) (by positivity)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hl]
      apply (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq
      ring

/-- Cauchy–Schwarz for the signed source, with the surface Jacobian in the norm. -/
theorem source_sq {ρ w : ℝ} (hr : p.ℓ ≤ ρ) (hr' : ρ ≤ p.U) (hw : 0 ≤ w) (hw' : w ≤ p.H)
    (ψ u : ℝ) :
    (ρ * ψ - ((p.m:ℝ)^2 * w / ρ) * u)^2 ≤ p.M * (ρ * (ψ^2 + u^2)) := by
  have hl := p.jac
  have hρ := hl.trans_le hr
  let V := (p.m:ℝ)^2 * w / ρ
  have hv : V ≤ (p.m:ℝ)^2 * p.H / p.ℓ :=
    div_le_div₀ (mul_nonneg (sq_nonneg _) p.ceiling.le)
      (mul_le_mul_of_nonneg_left hw' (sq_nonneg _)) hl hr
  calc
    _ ≤ (ρ^2 + V^2) * (ψ^2 + u^2) := by
      change (ρ * ψ - V * u)^2 ≤ _
      linarith only [sq_nonneg (ρ*u + V*ψ)]
    _ ≤ (p.M * ρ) * (ψ^2 + u^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply le_trans _ (mul_le_mul_of_nonneg_left hr p.M_nonneg)
      rw [M, div_mul_cancel₀ _ hl.ne']
      exact add_le_add (pow_le_pow_left₀ hρ.le hr' _) (pow_le_pow_left₀ (by unfold V; positivity) hv _)
    _ = _ := mul_assoc _ _ _

end Law

namespace Collar
variable {p : Law} (z : Collar p)

theorem measurable_f : Measurable z.f :=
  (z.measρ.mul z.measψ).sub (((measurable_const.mul z.measw).div z.measρ).mul z.measu)

theorem measurable_e : Measurable z.e := by
  have mA : Measurable A2 := by
    unfold A2
    exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
  have mw : Measurable (matched p.k) := by
    unfold matched weight
    by_cases hk : p.k = 0
    · simp only [hk, ite_true]
      exact measurable_id
    · simp only [ite_eq_right hk, Real.tanh_eq_sinh_div_cosh]
      fun_prop
  exact (measurable_const.mul z.measρ).mul (((z.meass.mul z.measj).pow_const 2).mul
    ((mA.comp (measurable_const.mul z.meash)).div (mw.comp z.meash)))

theorem potential : IntervalIntegrable z.V volume 0 p.δ := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le p.width.le]
  have hm : Measurable z.V := (measurable_const.mul z.measw).div z.measρ
  apply (integrableOn_const (C := (p.m:ℝ)^2 * p.H / p.ℓ)
    (s := Ioc 0 p.δ) (μ := volume) (by simp)).mono' hm.aestronglyMeasurable
  filter_upwards [z.bounds] with d hd
  obtain ⟨hr, _, _, hhi, _, hw, hw'⟩ := hd
  have hρ := p.jac.trans_le hr
  unfold V
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (p.m:ℝ)^2 * z.w d / z.ρ d)]
  exact div_le_div₀ (mul_nonneg (sq_nonneg _) p.ceiling.le)
    (mul_le_mul_of_nonneg_left (hw'.trans hhi) (sq_nonneg _)) p.jac hr

theorem Solves.ramps {z : Collar p} {D : ℝ} (h : z.Solves D) : RampTests p.δ z.J z.f :=
  h.2.2.2.ramps h.1 h.2.1 h.2.2.1 z.potential

theorem source :
    IntervalIntegrable z.f volume 0 p.δ ∧
    IntervalIntegrable (fun d => z.f d ^ 2) volume 0 p.δ ∧
    (∫ d in (0:ℝ)..p.δ, z.f d ^ 2) ≤ p.M * z.mass := by
  have he : ∀ᵐ d ∂volume.restrict (Ioc 0 p.δ),
      z.f d ^ 2 ≤ p.M * (z.ρ d * (z.ψ d ^ 2 + z.u d ^ 2)) := by
    filter_upwards [z.bounds] with d hd
    obtain ⟨hr, hr', _, hhi, _, hw, hw'⟩ := hd
    exact p.source_sq hr hr' hw.le (hw'.trans hhi) _ _
  have hi := z.surface.1.const_mul p.M
  have hs : IntegrableOn (fun d => z.f d ^ 2) (Ioc 0 p.δ) :=
    hi.mono' (z.measurable_f.pow_const 2).aestronglyMeasurable
      (he.mono fun d hd => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hd)
  have hf := (memLp_two_iff_integrable_sq z.measurable_f.aestronglyMeasurable).mpr hs
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le p.width.le,
    intervalIntegrable_iff_integrableOn_Ioc_of_le p.width.le]
  refine ⟨hf.integrable (by norm_num), hs, ?_⟩
  rw [mass, intervalIntegral.integral_of_le p.width.le,
    intervalIntegral.integral_of_le p.width.le, ← integral_const_mul]
  exact integral_mono_ae hs hi he

/-- The signed primitive gives the exact radial/canal flux, including its sign. -/
theorem identity (h : RampTests p.δ z.J z.f) :
    ∀ᵐ d ∂volume.restrict (Ioc 0 p.δ), z.ρ d * z.j d = ∫ t in (0:ℝ)..d,
      z.ρ t * z.ψ t - ((p.m:ℝ)^2 * z.w t / z.ρ t) * z.u t :=
  flux_eq p.width z.current z.source.1 h

theorem reduction (h : RampTests p.δ z.J z.f) :
    ∀ᵐ d ∂volume.restrict (Ioc 0 p.δ),
      0 ≤ z.e d ∧ z.e d ≤ p.C * d^(p.α-2) * primitive z.f d ^ 2 := by
  filter_upwards [z.bounds, z.identity h, ae_restrict_mem measurableSet_Ioc] with d hd he ht
  obtain ⟨hr, _, hlo, hhi, hs, _⟩ := hd
  have H := p.cost_le ht.1 hr hlo hhi hs (z.j d)
  rw [he] at H
  exact H

/-- Hardy with the paper's weight and constant, followed by the unweighted
estimate in the surface norms of the load and horizontal solution. -/
theorem hardy (h : RampTests p.δ z.J z.f) :
    IntegrableOn z.e (Ioc 0 p.δ) ∧
    (∫ d in Ioc 0 p.δ, z.e d) ≤
      p.C * (4 / (1-p.α)^2 * (∫ d in (0:ℝ)..p.δ, d^p.α * z.f d ^ 2)) ∧
    (∫ d in Ioc 0 p.δ, z.e d) ≤
      p.C * (4 / (1-p.α)^2 * p.δ^p.α * (p.M * z.mass)) := by
  obtain ⟨hf, hs, hm⟩ := z.source
  have hα : 0 < p.α := lt_of_lt_of_le (by norm_num) p.lower
  obtain ⟨hi, he⟩ := weightedHardy p.width hα p.upper hf hs
  have hu := hi.1.const_mul p.C
  have hr := z.reduction h
  have hz : IntegrableOn z.e (Ioc 0 p.δ) := by
    apply hu.mono' z.measurable_e.aestronglyMeasurable
    filter_upwards [hr] with d hd
    rw [Real.norm_of_nonneg hd.1, ← mul_assoc]
    exact hd.2
  have H := integral_mono_ae hz hu (hr.mono fun d hd => hd.2.trans_eq (mul_assoc _ _ _))
  rw [integral_const_mul] at H
  rw [intervalIntegral.integral_of_le p.width.le] at he
  have h₁ := H.trans (mul_le_mul_of_nonneg_left he p.C_nonneg)
  refine ⟨hz, h₁, h₁.trans (mul_le_mul_of_nonneg_left ?_ p.C_nonneg)⟩
  apply (hardyCollar p.width p.lower p.upper hf hs).2.trans
  have := p.width
  exact mul_le_mul_of_nonneg_left hm (by positivity)

end Collar

section Columns

theorem full_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k h ψ : ℝ) (s j : E) :
    (∫ y in (0:ℝ)..h, ‖Lift.flux (shape k) h s j ψ y‖^2) = full k h ‖j‖ ⟪j, s⟫_ℝ ψ := by
  simp only [full, Lift.flux_sq]

theorem full_nonneg {h : ℝ} (hh : 0 < h) (k n q ψ : ℝ) : 0 ≤ full k h n q ψ :=
  intervalIntegral.integral_nonneg hh.le (fun _ _ => by positivity)

private theorem linear_le {h : ℝ} (hh : 0 < h) (n q ψ : ℝ) :
    full 0 h n q ψ ≤ n^2 / h + h * ψ^2 + 2 * (q^2 * ((1/3)/h)) := by
  have est : full 0 h n q ψ ≤ n^2 * (1/h) + (2 * ψ^2 * (h/3) + 2 * q^2 * ((1/3)/h)) := by
    obtain ⟨hz, hb, hd⟩ := linearProfile hh
    rw [← hz, ← hb, ← hd, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    have hi {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume 0 h :=
      hf.intervalIntegrable _ _
    simp only [full, shape, ite_true, Lift.linear]
    rw [← intervalIntegral.integral_add (hi (by fun_prop)) (hi (by fun_prop)),
      ← intervalIntegral.integral_add (hi (by fun_prop)) (hi (by fun_prop))]
    apply intervalIntegral.integral_mono_on hh.le (hi (by fun_prop)) (hi (by fun_prop))
    intro y _
    have hy := young zero_lt_one (y/h * ψ) ((h-y)/h^2 * q)
    norm_num at hy
    linarith
  apply est.trans
  rw [← mul_div_assoc, mul_one]
  linarith only [mul_nonneg hh.le (sq_nonneg ψ)]

theorem full_le {h k : ℝ} (hk : 0 ≤ k) (hh : 0 < h) (n q ψ : ℝ) :
    full k h n q ψ ≤ n^2 / matched k h + h * ψ^2 +
      2 * (q^2 * (A2 (k*h) / matched k h)) := by
  rcases hk.eq_or_lt with h0 | hpos
  · subst k
    simpa [matched, A2] using linear_le hh n q ψ
  have hs : shape k = Lift.hyperbolic k := by simp [shape, hpos.ne']
  rw [matched, ite_eq_right hpos.ne']
  have he : full k h n q ψ = column k h n q ψ := by rw [full, hs]; rfl
  rw [he]
  apply (column_le hpos hh zero_lt_one _ _ _).trans
  have hw := weight_pos hpos hh
  have ha := div_le_div_of_nonneg_right (A1_range (mul_pos hpos hh).le).2 hw.le
  have hb : A0 (k*h) / k ≤ h / 2 := by
    rw [div_le_iff₀ hpos]
    exact (A0_range (mul_pos hpos hh).le).2.2.trans_eq (by ring)
  norm_num
  simp only [div_eq_mul_inv] at ha hb ⊢
  linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg n),
    mul_le_mul_of_nonneg_left hb (sq_nonneg ψ)]

namespace Collar
variable {p : Law} (z : Collar p)

theorem split (n : ℝ → ℝ) :
    ∀ᵐ d ∂volume.restrict (Ioc 0 p.δ),
      0 ≤ z.columnCost n d ∧ z.columnCost n d ≤ z.regular n d + z.e d := by
  filter_upwards [z.bounds] with d hd
  obtain ⟨hr, _, _, hhi, _, hw, hw'⟩ := hd
  have hρ := p.jac.trans_le hr
  have hh := hw.trans_le hw'
  obtain ⟨hm, hb⟩ := p.profile hh hhi
  have ha : (n d)^2 / matched p.k (z.h d) ≤ (1+p.k*p.H) * ((n d)^2 / z.w d) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hm hw]
    apply (mul_le_mul_of_nonneg_left (hw'.trans hb) (sq_nonneg _)).trans_eq
    ring
  refine ⟨mul_nonneg hρ.le (full_nonneg hh _ _ _ _), ?_⟩
  apply (mul_le_mul_of_nonneg_left (full_le p.wave hh (n d) (z.s d*z.j d) (z.ψ d)) hρ.le).trans
  apply (mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add ha (mul_le_mul_of_nonneg_right hhi (sq_nonneg _))) _) hρ.le).trans_eq
  unfold regular e Law.cost
  ring

theorem measurable_column {n : ℝ → ℝ} (hm : Measurable n) :
    AEStronglyMeasurable (z.columnCost n) (volume.restrict (Ioc 0 p.δ)) := by
  let F : ℝ × ℝ → ℝ := fun x =>
    n x.1 ^ 2 * ((shape p.k).Z (z.h x.1) x.2)^2 +
      ((shape p.k).B (z.h x.1) x.2 * z.ψ x.1 -
        (shape p.k).D (z.h x.1) x.2 * (z.s x.1 * z.j x.1))^2
  let S : Set (ℝ × ℝ) := {x | x.2 ∈ Ioc 0 (z.h x.1)}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (z.meash.comp measurable_fst))
  have hF : Measurable F := by
    have := z.meash
    have := z.measψ
    have := z.meass
    have := z.measj
    unfold F shape
    split_ifs <;> simp only [Lift.linear, Lift.hyperbolic, dz, beta, dh] <;> fun_prop
  have hi : Measurable (fun d => ∫ y, S.indicator F (d,y)) :=
    (hF.indicator hS).stronglyMeasurable.integral_prod_right'.measurable
  apply (z.measρ.mul hi).aestronglyMeasurable.congr
  filter_upwards [z.bounds] with d hd
  obtain ⟨_, _, _, _, _, hw, hw'⟩ := hd
  simp only [columnCost, full, intervalIntegral.integral_of_le (hw.le.trans hw'),
    ← integral_indicator measurableSet_Ioc]
  rfl

theorem load : IntegrableOn (fun d => z.ρ d * z.ψ d ^ 2) (Ioc 0 p.δ) := by
  apply z.surface.1.mono' (z.measρ.mul (z.measψ.pow_const 2)).aestronglyMeasurable
  filter_upwards [z.bounds] with d hd
  have hρ := p.jac.trans_le hd.1
  rw [Pi.mul_apply, Real.norm_of_nonneg (by positivity : 0 ≤ z.ρ d * z.ψ d ^ 2)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hρ.le

/-- Integrability and the cost split before applying the bulk Fubini identity. -/
theorem estimate {n : ℝ → ℝ} (h : RampTests p.δ z.J z.f) (hm : Measurable n)
    (hn : IntegrableOn (fun d => z.ρ d * (n d ^ 2 / z.w d)) (Ioc 0 p.δ)) :
    IntegrableOn (z.columnCost n) (Ioc 0 p.δ) ∧
    (∫ d in Ioc 0 p.δ, z.columnCost n d) ≤
      (∫ d in Ioc 0 p.δ, z.regular n d) + ∫ d in Ioc 0 p.δ, z.e d := by
  have hr : IntegrableOn (z.regular n) (Ioc 0 p.δ) :=
    (hn.const_mul _).add (z.load.const_mul _)
  have he := (z.hardy h).1
  have hi : IntegrableOn (z.columnCost n) (Ioc 0 p.δ) := by
    apply (hr.add he).mono' (z.measurable_column hm)
    filter_upwards [z.split n] with d hd
    rw [Real.norm_of_nonneg hd.1]
    exact hd.2
  refine ⟨hi, ?_⟩
  rw [← integral_add hr he]
  exact integral_mono_ae hi (hr.add he) ((z.split n).mono fun _ hd => hd.2)

end Collar
end Columns

theorem Law.hardyFactor_nonneg (p : Law) : 0 ≤ p.hardyFactor := by
  have := p.C_nonneg
  have := p.width
  have := p.M_nonneg
  unfold Law.hardyFactor
  positivity

namespace Bank
variable {p : Law} (b : Bank p)

theorem integrable : IntegrableOn (b.z.columnCost b.n) (Ioc 0 p.δ) :=
  (b.z.estimate b.solve.ramps b.meas b.energy).1

theorem split : b.total ≤ b.regular + ∫ d in Ioc 0 p.δ, b.z.e d :=
  (b.z.estimate b.solve.ramps b.meas b.energy).2

theorem bound : b.total ≤ b.regular + p.hardyFactor * b.z.mass := by
  apply b.split.trans
  gcongr
  exact (b.z.hardy b.solve.ramps).2.2.trans_eq (by unfold Law.hardyFactor; ring)

end Bank

section Sector
variable {F G V : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The input I is the interior energy. The bound B covers the interior
and regular collar terms. L controls the surface mass of ψ and u together. -/
theorem sector (Q : F →ₗ[ℝ] G) (p : Law) {B L : ℝ} (hb : 0 ≤ B) (hl : 0 ≤ L)
    (parts : ∀ x, ∃ (b : Bank p) (I : ℝ), ‖Q x‖^2 = I + b.total ∧
      I + b.regular ≤ B * ‖x‖^2 ∧ b.z.mass ≤ L * ‖x‖^2) :
    ∃ A : F →L[ℝ] F, A.IsPositive ∧ IsSelfAdjoint A ∧
      ∀ x, ⟪A x, x⟫_ℝ = ‖Q x‖^2 := by
  apply sectorLift Q p.width (lt_of_lt_of_le (by norm_num) p.lower) p.C_nonneg hb
    (mul_nonneg p.M_nonneg hl)
  intro x
  obtain ⟨b, I, he, hreg, hm⟩ := parts x
  obtain ⟨hf, hs, hu⟩ := b.z.source
  refine ⟨b.z.f, b.z.e, hf, hs, hu.trans ?_, b.z.measurable_e.aestronglyMeasurable,
    b.z.reduction b.solve.ramps, fun _ => ?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hm p.M_nonneg
  · linarith only [b.split, he, hreg]

/-- The two banks may have different widths, exponents and constants.
Use weighted Hardy on one and absorb it in the regular bound of the other. -/
theorem canal (Q : F →ₗ[ℝ] G) (p q : Law) {B L N : ℝ}
    (hb : 0 ≤ B) (hl : 0 ≤ L) (hn : 0 ≤ N)
    (parts : ∀ x, ∃ (a : Bank p) (b : Bank q) (I : ℝ), ‖Q x‖^2 = I + a.total + b.total ∧
      I + a.regular + b.regular ≤ B * ‖x‖^2 ∧
      a.z.mass ≤ L * ‖x‖^2 ∧ b.z.mass ≤ N * ‖x‖^2) :
    ∃ A : F →L[ℝ] F, A.IsPositive ∧ IsSelfAdjoint A ∧
      ∀ x, ⟪A x, x⟫_ℝ = ‖Q x‖^2 := by
  apply sector Q p (add_nonneg hb (mul_nonneg q.hardyFactor_nonneg hn)) hl
  intro x
  obtain ⟨a, b, I, he, hreg, ha, hm⟩ := parts x
  refine ⟨a, I + b.total, he.trans (by ring), ?_, ha⟩
  linarith only [hreg, b.bound, mul_le_mul_of_nonneg_left hm q.hardyFactor_nonneg]

omit [CompleteSpace G] in
/-- For either construction, a weak flux pairing gives form domination
and the lower bound at every supplied inverse level. -/
theorem lower {T : V →L[ℝ] F} (D : V →ₗᵢ[ℝ] G) (Q : F →ₗ[ℝ] G)
    (weak : ∀ x v, ⟪Q x, D v⟫_ℝ = ⟪x, T v⟫_ℝ)
    (rep : ∃ A : F →L[ℝ] F, A.IsPositive ∧ IsSelfAdjoint A ∧
      ∀ x, ⟪A x, x⟫_ℝ = ‖Q x‖^2) :
    ∃ A : F →L[ℝ] F, A.IsPositive ∧ IsSelfAdjoint A ∧
      (∀ x, ⟪A x, x⟫_ℝ = ‖Q x‖^2) ∧ (∀ x, energy T x ≤ ⟪A x, x⟫_ℝ) ∧
      ∀ r l, 0 < l → Level (energy T) r (1/l) →
        ∃ m, IsGLB (suprema (fun x => ⟪A x, x⟫_ℝ) r) m ∧ 0 < m ∧ 1 / m ≤ l := by
  obtain ⟨A, hp, ha, h⟩ := rep
  refine ⟨A, hp, ha, h, ?_, ?_⟩
  · intro x
    rw [h, defect D (weak x)]
    exact sub_le_self _ (sq_nonneg _)
  · intro r l hl ht
    simp_rw [h]
    exact operatorLevel D Q weak hl ht A h

end Sector

section Coordinates

variable {δ R : ℝ} {j ψ w u : ℝ → ℝ}

/-- The paper's radial formula, parametrized by d = R − r₀. -/
theorem radial (m : ℕ) (hδ : 0 < δ)
    (hj : IntervalIntegrable (fun d => (R-d) * j (R-d)) volume 0 δ)
    (hf : IntervalIntegrable
      (fun d => (R-d) * ψ (R-d) - (m:ℝ)^2 * w (R-d) / (R-d) * u (R-d)) volume 0 δ)
    (h : RampTests δ (fun d => (R-d) * j (R-d))
      (fun d => (R-d) * ψ (R-d) - (m:ℝ)^2 * w (R-d) / (R-d) * u (R-d))) :
    ∀ᵐ d ∂volume.restrict (Ioc 0 δ), (R-d) * j (R-d) =
      ∫ r in (R-d)..R, r * ψ r - (m:ℝ)^2 * w r / r * u r := by
  filter_upwards [flux_eq hδ hj hf h] with d hd
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := d)
    (fun r => r * ψ r - (m:ℝ)^2 * w r / r * u r) R
  rw [sub_zero] at he
  exact hd.trans he

theorem right_bank (hδ : 0 < δ)
    (hj : IntervalIntegrable (fun d => j (R-d)) volume 0 δ)
    (hf : IntervalIntegrable (fun d => ψ (R-d)) volume 0 δ)
    (h : RampTests δ (fun d => j (R-d)) (fun d => ψ (R-d))) :
    ∀ᵐ d ∂volume.restrict (Ioc 0 δ), j (R-d) = ∫ x in (R-d)..R, ψ x := by
  filter_upwards [flux_eq hδ hj hf h] with d hd
  exact hd.trans (by simpa only [primitive, sub_zero] using
    intervalIntegral.integral_comp_sub_left (a := 0) (b := d) ψ R)

/-- j is positive to the right, so the outward current on the left is −j. -/
theorem left_bank (hδ : 0 < δ)
    (hj : IntervalIntegrable (fun d => -j (d-R)) volume 0 δ)
    (hf : IntervalIntegrable (fun d => ψ (d-R)) volume 0 δ)
    (h : RampTests δ (fun d => -j (d-R)) (fun d => ψ (d-R))) :
    ∀ᵐ d ∂volume.restrict (Ioc 0 δ), -j (d-R) = ∫ x in (-R)..(d-R), ψ x := by
  filter_upwards [flux_eq hδ hj hf h] with d hd
  exact hd.trans (by simpa only [primitive, zero_sub] using
    intervalIntegral.integral_comp_sub_right (a := 0) (b := d) ψ R)

theorem Collar.abs_current {p : Law} (z : Collar p) (h : RampTests p.δ z.J z.f) :
    ∀ᵐ d ∂volume.restrict (Ioc 0 p.δ), |z.j d| ≤
      (∫ t in (0:ℝ)..d, |z.f t|) / p.ℓ := by
  filter_upwards [z.identity h, z.bounds, ae_restrict_mem measurableSet_Ioc] with d he hd ht
  rw [le_div_iff₀ p.jac, mul_comm]
  apply (mul_le_mul_of_nonneg_right hd.1 (abs_nonneg _)).trans
  rw [← abs_of_pos (p.jac.trans_le hd.1), ← abs_mul, he]
  exact intervalIntegral.abs_integral_le_integral_abs ht.1.le

end Coordinates

/-- A useful converse for constructing examples. The load primitive vanishes
at both ends, so the whole-interval equation allows arbitrary endpoint values. -/
theorem equation_of_primitive {D : ℝ} {J f : ℝ → ℝ} (ρ A V : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 D) (hz : J D = 0)
    (he : ∀ d ∈ uIcc 0 D, J d = primitive f d) : Equation D ρ A V J f := by
  intro v hv
  have hD : primitive f D = 0 := (he D right_mem_uIcc).symm.trans hz
  have hi : (∫ t in (0:ℝ)..D, J t * (-deriv v t)) =
      ∫ t in (0:ℝ)..D, primitive f t * (-deriv v t) :=
    intervalIntegral.integral_congr fun t ht => by rw [he t ht]
  exact hi.trans (parts hf hv.1 (by rw [hD, zero_mul]))

namespace Circle

/-! Unit circular canal, distance from the right endpoint. Take w = h,
load 2x and outward current 1 − x². The lift uses the linear profile. -/

def law : Law where
  δ := 1
  α := 1/2
  k := 0
  H := 1
  c := 1
  S := 1
  ℓ := 1
  U := 1
  m := 0
  width := by norm_num
  lower := by norm_num
  upper := by norm_num
  wave := by norm_num
  ceiling := by norm_num
  depth := by norm_num
  slope := by norm_num
  jac := by norm_num
  range := by norm_num

def j (d : ℝ) := d * (2-d)
def h (d : ℝ) := Real.sqrt (j d)
def s (d : ℝ) := (d-1) / h d
def ψ (d : ℝ) := 2 - 2*d
def u (d : ℝ) := (∫ t in (0:ℝ)..2, primitive h t) / 2 - primitive h d

theorem continuous_h : Continuous h := by unfold h j; fun_prop

theorem du (d : ℝ) : HasDerivAt u (-h d) d :=
  (intervalIntegral.integral_hasDerivAt_right (continuous_h.intervalIntegrable 0 d)
    continuous_h.aestronglyMeasurable.stronglyMeasurableAtFilter
    continuous_h.continuousAt).const_sub _

theorem continuous_u : Continuous u := continuous_iff_continuousAt.mpr fun d => (du d).continuousAt

theorem centered : (∫ t in (0:ℝ)..2, u t) = 0 := by
  have hc : Continuous (primitive h) :=
    (intervalIntegral.differentiable_integral_of_continuous continuous_h).continuous
  unfold u
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem horizontal {d : ℝ} (hd : d ∈ Ioo (0:ℝ) 2) :
    j d = h d * (-deriv u d) ∧ HasDerivAt h (-s d) d := by
  have hj : 0 < j d := mul_pos hd.1 (sub_pos.mpr hd.2)
  have hj' : HasDerivAt j (2-2*d) d := by
    convert (hasDerivAt_id' d).mul ((hasDerivAt_id' d).const_sub 2) using 1
    · rfl
    ring
  constructor
  · rw [(du d).deriv, neg_neg, ← sq, h, Real.sq_sqrt hj.le]
  · convert hj'.sqrt hj.ne' using 1
    · rfl
    unfold s h
    ring

theorem primitive_load (d : ℝ) : j d = primitive ψ d := by
  unfold j primitive ψ
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

theorem bounds {d : ℝ} (hd : d ∈ Ioc (0:ℝ) 1) :
    d^((1:ℝ)/2) ≤ h d ∧ h d ≤ 1 ∧ |s d| ≤ d^((1:ℝ)/2-1) ∧ 0 < h d := by
  have h0 := hd.1
  have h1 := hd.2
  have hj : d ≤ j d := by unfold j; nlinarith
  have hu : j d ≤ 1 := by unfold j; nlinarith [sq_nonneg (d-1)]
  have hh : 0 < h d := Real.sqrt_pos.2 (h0.trans_le hj)
  have hl : d^((1:ℝ)/2) ≤ h d := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hj
  refine ⟨hl, (Real.sqrt_le_sqrt hu).trans_eq Real.sqrt_one, ?_, hh⟩
  rw [s, abs_div, abs_of_pos hh, abs_of_nonpos (sub_nonpos.mpr h1),
    show (1:ℝ)/2-1 = -(1/2:ℝ) by ring, Real.rpow_neg h0.le, ← one_div]
  exact div_le_div₀ zero_le_one (by linarith) (by positivity) hl

def collar : Collar law where
  ρ := fun _ => 1
  h := h
  s := s
  w := h
  j := j
  ψ := ψ
  u := u
  measρ := measurable_const
  meash := continuous_h.measurable
  meass := by unfold s h j; fun_prop
  measw := continuous_h.measurable
  measj := by unfold j; fun_prop
  measψ := by unfold ψ; fun_prop
  measu := continuous_u.measurable
  bounds := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with d hd
    obtain ⟨hl, hu, hs, hp⟩ := bounds hd
    simpa only [law, one_mul] using
      And.intro (le_refl (1:ℝ)) ⟨le_refl (1:ℝ), hl, hu, hs, hp, le_rfl⟩
  current := Continuous.intervalIntegrable (by unfold j; fun_prop) _ _
  surface := Continuous.intervalIntegrable (by have := continuous_u; unfold ψ; fun_prop) _ _

theorem solved : collar.Solves 2 := by
  refine ⟨by norm_num [law], intervalIntegrable_const,
    Continuous.intervalIntegrable (continuous_const.mul continuous_h) _ _, ?_⟩
  have hJ : collar.J = j := by ext; simp [Collar.J, collar]
  have hf : collar.f = ψ := by ext; simp [Collar.f, Collar.V, collar, law]
  rw [hJ, hf]
  exact equation_of_primitive _ _ _ (Continuous.intervalIntegrable (by unfold ψ; fun_prop) _ _)
    (by norm_num [j]) (fun d _ => primitive_load d)

def bank : Bank law where
  z := collar
  D := 2
  solve := solved
  n := j
  meas := collar.measj
  energy := by
    apply ((continuous_h.pow 3).intervalIntegrable 0 1).1.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with d hd
    have hp := (bounds hd).2.2.2
    have he : h d ^ 2 = j d := Real.sq_sqrt ((Real.sqrt_pos.mp hp).le)
    change h d ^ 3 = 1 * (j d ^ 2 / h d)
    rw [one_mul, ← he, eq_div_iff hp.ne']
    ring

theorem circular_bound : IntegrableOn (collar.columnCost j) (Ioc 0 1) ∧
    bank.total ≤ bank.regular + 32 * collar.mass := by
  have hk : law.hardyFactor = 32 := by
    norm_num [Law.hardyFactor, Law.C, Law.K, Law.M, law]
  exact ⟨bank.integrable, by rw [← hk]; exact bank.bound⟩

end Circle

end Sloshing.Shore
