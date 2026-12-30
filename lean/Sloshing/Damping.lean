-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Sloshing

/-! # Bounds on modes for a finite relaxation measure

In the scalar equation obtained by testing on a unit eigenvector, a is gravity
times the rigid energy. The measure already includes the same gravity factor.
Its total mass is the excess over the rigid energy. -/

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ} {s : ℂ}

private theorem resolvent_int (hi : s.im ≠ 0) :
    Integrable (fun t : ℝ => 1 / (s + t)) μ := by
  have hne (t : ℝ) : s + t ≠ 0 := by
    intro e
    exact hi (by simpa using congrArg Complex.im e)
  refine (integrable_const (1 / |s.im|)).mono'
    (Continuous.aestronglyMeasurable (continuous_const.div₀ (by fun_prop) hne)) ?_
  filter_upwards with t
  rw [norm_div, norm_one]
  exact one_div_le_one_div_of_le (abs_pos.mpr hi)
    (by simpa using Complex.abs_im_le_norm (s + (t : ℂ)))

private theorem sq_integral_bound {w : ℝ → ℂ} (hw : Integrable w μ)
    (hq : Integrable (fun t => ‖w t‖ ^ 2) μ) :
    ‖∫ t, w t ∂μ‖ ^ 2 ≤ μ.real univ * ∫ t, ‖w t‖ ^ 2 ∂μ := by
  have hd : discrim (μ.real univ) (-2 * ∫ t, ‖w t‖ ∂μ) (∫ t, ‖w t‖ ^ 2 ∂μ) ≤ 0 := by
    apply discrim_le_zero
    intro c
    have h : 0 ≤ ∫ t, (c * c - 2 * c * ‖w t‖) + ‖w t‖ ^ 2 ∂μ :=
      integral_nonneg (show ∀ t, 0 ≤ (c * c - 2 * c * ‖w t‖) + ‖w t‖ ^ 2 from
        fun t => by nlinarith [sq_nonneg (c - ‖w t‖)])
    have hi : Integrable (fun t => c * c - 2 * c * ‖w t‖) μ :=
      (integrable_const (c*c)).sub (hw.norm.const_mul (2*c))
    rw [integral_add hi hq,
        integral_sub (integrable_const _) (hw.norm.const_mul _),
        integral_const, smul_eq_mul, integral_const_mul] at h
    linarith
  unfold discrim at hd
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm w) 2).trans
    (by linarith)

/-- The resolvent and its squared norm have linked imaginary parts.
This makes the bound valid for arbitrary finite positive measures. -/
private theorem resolvent_sq (hi : s.im ≠ 0) (t : ℝ) :
    ‖1 / (s + (t : ℂ))‖ ^ 2 = -(1 / (s + (t : ℂ))).im / s.im := by
  rw [norm_div, norm_one, div_pow, one_pow, Complex.sq_norm, Complex.div_im]
  simp only [Complex.one_im, Complex.one_re, zero_mul, zero_div, zero_sub, neg_neg,
    one_mul, Complex.add_im, Complex.ofReal_im, add_zero]
  rw [div_right_comm, div_self hi]

private theorem root_moments (hi : s.im ≠ 0) (h : modePencil μ a s = 0) :
    0 ≤ 1 - a / ‖s‖ ^ 2 ∧
    (0 ≤ᵐ[μ] (fun t : ℝ => t) → 0 < a → s.re ≤ 0) ∧
    (s.re * (1 + a / ‖s‖ ^ 2)) ^ 2 + (s.im * (1 - a / ‖s‖ ^ 2)) ^ 2 ≤
      μ.real univ * (1 - a / ‖s‖ ^ 2) := by
  let w : ℝ → ℂ := fun t => 1 / (s + t)
  have hw : Integrable w μ := resolvent_int hi
  have hs : s ≠ 0 := fun e => hi (by rw [e]; rfl)
  have he : (∫ t, w t ∂μ) = -(s + (a : ℂ) / s) := by
    apply mul_left_cancel₀ hs
    rw [← integral_const_mul]
    have e : (fun t => s * w t) = (fun t : ℝ => s / (s + t)) := by
      ext1 t
      simp [w, div_eq_mul_inv]
    rw [e, mul_neg, mul_add, mul_div_cancel₀ _ hs]
    unfold modePencil at h
    linear_combination h
  have hre : (∫ t, w t ∂μ).re = -(s.re * (1 + a / ‖s‖ ^ 2)) := by
    rw [he, Complex.neg_re, Complex.add_re, Complex.div_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.normSq_eq_norm_sq]
    ring
  have him : (∫ t, w t ∂μ).im = -(s.im * (1 - a / ‖s‖ ^ 2)) := by
    rw [he, Complex.neg_im, Complex.add_im, Complex.div_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.normSq_eq_norm_sq]
    ring
  have hm : (∫ t, (w t).im ∂μ) = (∫ t, w t ∂μ).im := integral_im hw
  have hmi : Integrable (fun t => (w t).im) μ := hw.im
  have hfun : (fun t => ‖w t‖ ^ 2) = fun t => -(w t).im / s.im :=
    funext (resolvent_sq hi)
  have hq : Integrable (fun t => ‖w t‖ ^ 2) μ := by
    rw [hfun]
    exact hmi.neg.div_const _
  have hiq : (∫ t, ‖w t‖ ^ 2 ∂μ) = 1 - a / ‖s‖ ^ 2 := by
    rw [hfun, integral_div, integral_neg, hm, him, neg_neg, mul_div_cancel_left₀ _ hi]
  refine ⟨hiq ▸ integral_nonneg (fun t => sq_nonneg ‖w t‖), ?_, ?_⟩
  · intro hp ha
    by_contra! hr
    have hrw : (∫ t, (w t).re ∂μ) = (∫ t, w t ∂μ).re := integral_re hw
    have hpos : 0 ≤ ∫ t, (w t).re ∂μ := by
      apply integral_nonneg_of_ae
      filter_upwards [hp] with t ht
      change 0 ≤ t at ht
      simp only [w, Complex.div_re, Complex.one_re, Complex.one_im, Complex.add_re,
        Complex.ofReal_re, zero_mul, zero_div, add_zero, one_mul, Complex.normSq_eq_norm_sq]
      positivity
    rw [hrw, hre] at hpos
    exact (not_le.mpr (show 0 < s.re * (1 + a / ‖s‖ ^ 2) by positivity)) (by linarith)
  · have hh := sq_integral_bound hw hq
    rw [hiq, Complex.sq_norm, Complex.normSq_apply, hre, him] at hh
    linarith

/-- The sharp quadratic moment inequality for oscillating roots, including
the undamped endpoint. The measure need not be discrete. -/
theorem oscillatory_master (hi : s.im ≠ 0)
    (h : modePencil μ a s = 0)
    {κ α ζ : ℝ} (hm : μ.real univ = (κ - 1) * a)
    (hα : α = a / ‖s‖ ^ 2) (hζ : ζ = -s.re / ‖s‖) :
    α ≤ 1 ∧ 4 * α * ζ ^ 2 ≤ (1 - α) * (κ * α - 1) := by
  obtain ⟨hq, -, hc⟩ := root_moments hi h
  have hr : 0 < ‖s‖ := norm_pos_iff.mpr (fun e => hi (by rw [e]; rfl))
  have hr2 := pow_pos hr 2
  have ha' := (eq_div_iff hr2.ne').mp hα
  have hz' := (eq_div_iff hr.ne').mp hζ
  have hs : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [← hα] at hq hc
  rw [hm, ← ha'] at hc
  have hsq : s.re ^ 2 = ζ ^ 2 * ‖s‖ ^ 2 := by rw [← mul_pow, hz', neg_sq]
  have hdiff : s.im ^ 2 = ‖s‖ ^ 2 - ζ ^ 2 * ‖s‖ ^ 2 := by linarith
  rw [mul_pow, mul_pow s.im, hsq, hdiff] at hc
  exact ⟨by linarith, (mul_le_mul_iff_left₀ hr2).mp (by linarith only [hc])⟩

/-- Optimising the moment inequality gives the square-root ceiling, with
strict modulus pinching for positive damping. -/
theorem optimise_ceiling {α κ ζ : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (hk : 1 ≤ κ)
    (hm : 4 * α * ζ ^ 2 ≤ (1 - α) * (κ * α - 1)) :
    ζ ≤ (Real.sqrt κ - 1) / 2 ∧
    (0 < ζ → α < 1 ∧ 1 < κ * α) := by
  have hk' := Real.sq_sqrt (show 0 ≤ κ by linarith)
  have hk₁ : 1 ≤ Real.sqrt κ := by
    nlinarith only [hk, hk', Real.sqrt_nonneg κ]
  have hb : α * (2 * ζ) ^ 2 ≤ α * (Real.sqrt κ - 1) ^ 2 := by
    linarith only [hm, sq_nonneg (Real.sqrt κ * α - 1),
      congrArg (fun x => x * α ^ 2) hk', congrArg (fun x => x * α) hk']
  constructor
  · have := (mul_le_mul_iff_right₀ hα).mp hb
    nlinarith
  · intro hp
    have hp' : 0 < (1 - α) * (κ * α - 1) :=
      lt_of_lt_of_le (by positivity) hm
    rcases mul_pos_iff.mp hp' with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact ⟨by linarith, by linarith⟩
    · linarith

/-- Law 3.1 and the spectral exclusion of Law 3.2(a) for the scalar pencil
of a unit mode. The lower energy and global spread can be uniform over modes. -/
theorem damping_ceiling (hp : ∀ᵐ t ∂μ, 0 ≤ t)
    (ha : 0 < a) (hi : s.im ≠ 0) (h : modePencil μ a s = 0)
    {κ K : ℝ} (hm : μ.real univ = (κ - 1) * a) (hK : κ ≤ K) :
    0 ≤ -s.re / ‖s‖ ∧ -s.re / ‖s‖ ≤ (Real.sqrt κ - 1) / 2 ∧
    (Real.sqrt κ - 1) / 2 ≤ (Real.sqrt K - 1) / 2 ∧
    a ≤ ‖s‖ ^ 2 ∧
    (s.re < 0 → a < ‖s‖ ^ 2 ∧ ‖s‖ ^ 2 < κ * a) ∧
    (K < 9 → (Real.sqrt K - 1) / 2 < 1) := by
  have hr : 0 < ‖s‖ := norm_pos_iff.mpr (fun e => hi (by rw [e]; rfl))
  have hr2 := pow_pos hr 2
  have hk : 1 ≤ κ := by
    have hnm : 0 ≤ μ.real univ := ENNReal.toReal_nonneg
    nlinarith
  have hz := div_nonneg (neg_nonneg.mpr ((root_moments hi h).2.1 hp ha)) hr.le
  obtain ⟨hα, hmaster⟩ := oscillatory_master hi h hm rfl rfl
  obtain ⟨hceil, hpinch⟩ := optimise_ceiling (div_pos ha hr2) hα hk hmaster
  refine ⟨hz, hceil, by linarith [Real.sqrt_le_sqrt hK],
    (div_le_one hr2).mp hα, ?_, ?_⟩
  · intro he
    obtain ⟨hl, hu⟩ := hpinch (div_pos (neg_pos.mpr he) hr)
    rw [← mul_div_assoc] at hu
    exact ⟨(div_lt_one hr2).mp hl, (one_lt_div hr2).mp hu⟩
  · intro h9
    have := Real.sq_sqrt (show 0 ≤ K by linarith)
    nlinarith

end Sloshing
