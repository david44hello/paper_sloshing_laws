-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Sloshing

/-! # Regular negative poles

For the real pencil, a single square gives a lower bound on the derivative at
a root. A spectral gap keeps the denominator away from zero when differentiating.
No discrete spectrum or finite-dimensional reduction is required. -/

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {a u d : ℝ}

private theorem realKernel_int (hd : 0 < d) (hg : ∀ᵐ t ∂μ, d ≤ |t - u|) :
    Integrable (fun t => -u / (-u + t)) μ := by
  refine (integrable_const (|u| / d)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [hg] with t ht
  rw [Real.norm_eq_abs, abs_div, abs_neg, add_comm, ← sub_eq_add_neg]
  exact div_le_div_of_nonneg_left (abs_nonneg u) hd ht

private theorem separated {s t : ℝ} (ht : d ≤ |t - u|)
    (hs : s ∈ Metric.ball (-u) (d / 2)) : d / 2 < |s + t| := by
  rw [Metric.mem_ball, Real.dist_eq] at hs
  have ht' : |t - u| ≤ |s + t| + |s - -u| := by
    convert abs_sub (s + t) (s - -u) using 2
    ring
  linarith

private theorem deriv_bound {s t : ℝ} (hu : 0 < u) (hd : 0 < d) (ht : d ≤ |t - u|)
    (hs : s ∈ Metric.ball (-u) (d / 2)) :
    ‖t / (s + t) ^ 2‖ ≤ 1 / (d / 2) + (u + d / 2) / (d / 2) ^ 2 := by
  have hb := separated ht hs
  have hb' : 0 < d / 2 := by positivity
  have hn : 0 < |s + t| := hb'.trans hb
  rw [Metric.mem_ball, Real.dist_eq] at hs
  have hs' : |s| ≤ u + d / 2 := by
    obtain ⟨hl, hr⟩ := abs_lt.mp hs
    apply abs_le.mpr
    constructor <;> linarith
  have ht' : |t| ≤ |s + t| + (u + d / 2) := by
    have := abs_sub (s+t) s
    rw [add_sub_cancel_left] at this
    linarith
  rw [Real.norm_eq_abs, abs_div, abs_pow]
  calc
    _ ≤ (|s + t| + (u + d / 2)) / |s + t| ^ 2 :=
        div_le_div_of_nonneg_right ht' (sq_nonneg _)
    _ = 1 / |s + t| + (u + d / 2) / |s + t| ^ 2 := by field_simp
    _ ≤ _ := add_le_add (one_div_le_one_div_of_le hb' hb.le)
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hb'.le hb.le 2))

/-- Differentiate under the integral across a gap in the relaxation spectrum. -/
theorem realPencil_deriv (a : ℝ) (hu : 0 < u) (hd : 0 < d)
    (hg : ∀ᵐ t ∂μ, d ≤ |t - u|) :
    Integrable (fun t => t / (-u + t) ^ 2) μ ∧
    HasDerivAt (realPencil μ a) (-2*u + ∫ t, t / (-u + t) ^ 2 ∂μ) (-u) := by
  have hd2 : 0 < d / 2 := by positivity
  have hdiff : ∀ᵐ t ∂μ, ∀ s ∈ Metric.ball (-u) (d / 2),
      HasDerivAt (fun x : ℝ => x / (x + t)) (t / (s + t) ^ 2) s := by
    filter_upwards [hg] with t ht
    intro s hs
    have hn := abs_pos.mp (hd2.trans (separated ht hs))
    simpa [Pi.div_def] using (hasDerivAt_id' s).div ((hasDerivAt_id' s).add_const t) hn
  have hbound : ∀ᵐ t ∂μ, ∀ s ∈ Metric.ball (-u) (d / 2),
      ‖t / (s + t)^2‖ ≤ 1 / (d/2) + (u + d/2) / (d/2)^2 := by
    filter_upwards [hg] with t ht
    exact fun s hs => deriv_bound hu hd ht hs
  obtain ⟨hint, hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun s t : ℝ => s / (s+t)) (F' := fun s t : ℝ => t / (s+t)^2)
    (Metric.ball_mem_nhds _ hd2) (Eventually.of_forall fun _ =>
      Measurable.aestronglyMeasurable (by fun_prop)) (realKernel_int hd hg)
    (Measurable.aestronglyMeasurable (by fun_prop)) hbound (integrable_const _) hdiff
  refine ⟨hint, ?_⟩
  have hp : HasDerivAt (fun x : ℝ => x^2 + a) (-2*u) (-u) := by
    convert ((hasDerivAt_id' (-u)).pow 2).add_const a using 1
    norm_num
  exact hp.add hder

/-- A quantitative form of Law 3.2(b). With total mass below eight times
the rigid stiffness, the derivative at a regular real root is strictly positive. -/
theorem signature_bound (hu : 0 < u) (hd : 0 < d) (hg : ∀ᵐ t ∂μ, d ≤ |t - u|)
    (h : realPencil μ a (-u) = 0) :
    2 * a - μ.real univ / 4 ≤ u * deriv (realPencil μ a) (-u) := by
  obtain ⟨hint, hder⟩ := realPencil_deriv a hu hd hg
  rw [hder.deriv]
  have hpoint : ∀ᵐ t ∂μ,
      -2 * (-u / (-u + t)) - 1/4 ≤ u * (t / (-u + t)^2) := by
    filter_upwards [hg] with t ht
    have hn : -u + t ≠ 0 := by rw [add_comm, ← sub_eq_add_neg]; exact abs_pos.mp (hd.trans_le ht)
    rw [← sub_nonneg]
    have eq : u * (t / (-u + t)^2) - (-2 * (-u / (-u + t)) - 1/4) =
        (u / (-u + t) - 1/2)^2 := by field_simp; ring
    rw [eq]; exact sq_nonneg _
  have hi := (realKernel_int hd hg).const_mul (-2)
  have hf : Integrable (fun t => -2 * (-u / (-u + t)) - 1/4) μ :=
    hi.sub (integrable_const _)
  have hb := integral_mono_ae hf (hint.const_mul u) hpoint
  rw [integral_sub hi (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul, integral_const_mul] at hb
  unfold realPencil at h
  linarith

theorem positive_signature (hu : 0 < u) (hd : 0 < d)
    (hg : ∀ᵐ t ∂μ, d ≤ |t - u|) (h : realPencil μ a (-u) = 0)
    (hm : μ.real univ < 8 * a) :
    0 < deriv (realPencil μ a) (-u) := by
  have hpos : 0 < u * deriv (realPencil μ a) (-u) := by
    linarith [signature_bound hu hd hg h]
  exact pos_of_mul_pos_right hpos hu.le

end Sloshing
