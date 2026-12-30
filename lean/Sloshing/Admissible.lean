-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Thomson
public import Sloshing.Lift
public import Sloshing.Shore

public import Sloshing.Definitions

@[expose] public section
noncomputable section

namespace Sloshing.Admissible

open MeasureTheory Set Filter Sloshing.Lift Sloshing.Thomson
open scoped Topology RealInnerProductSpace InnerProductSpace InnerProduct

/-! # Law 2 (2.2). The auxiliary test for the weak flux identity

The physical horizontal derivative is evaluated at fixed z. We use the
column calculus of Lift and the two profiles selected by Shore.shape.
Pointwise differentiation alone does not identify a distributional
gradient. We separate that local input from the global energy estimate
and the realization of the weighted form domain.

* column_power and bank_energy_bound give the pointwise and integral estimates.
* collar_energy allows angular dependence and a bounded Jacobian.
* physical_bank and bank_centered give one-dimensional membership results.
* tests_power and enclosure connect the estimates to the abstract lift.
* Circle.admissible checks a smooth test on a circular canal. -/

section Columns

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {v : Test H} {h k M N : ℝ} {s g : H}

theorem regular (hk : 0 ≤ k) (hh : 0 < h) : Regular (Shore.shape k) h := by
  rcases hk.eq_or_lt with rfl | hk
  · simpa [Shore.shape] using regular_linear hh
  simpa [Shore.shape, hk.ne'] using regular_hyperbolic hk hh

/-- At k = 0 the integrated depth derivative is exactly one half. -/
theorem linear_mass (hh : 0 < h) :
    (∫ y in (0:ℝ)..h, (h-y)/h^2) = 1/2 := by
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const,
    integral_id, smul_eq_mul]
  field_simp
  ring

private theorem linear_bounds (hh : 0 < h) (b : Bounds v h M N) (s : H) :
    ‖phi linear h v‖ ≤ h * M ∧
    ‖leibniz linear h s v‖ ≤ 1/2 * ‖s‖ * M + h * N := by
  have hb (y : ℝ) (hy : y ∈ Ioc 0 h) : ‖y/h‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (div_nonneg hy.1.le hh.le)]
    exact (div_le_one hh).mpr hy.2
  constructor
  · rw [show h * M = M * |h - 0| by rw [sub_zero, abs_of_pos hh, mul_comm]]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [uIoc_of_le hh.le] at hy
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb _ hy)).trans
      (b.vert y (Ioc_subset_Icc_self hy))
  · have hi : IntervalIntegrable (fun y => (h-y)/h^2 * (‖s‖ * M)) volume 0 h :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [leibniz, (regular_linear hh).bottom, zero_mul, zero_smul, zero_add]
    calc
      _ ≤ ∫ y in (0:ℝ)..h, (h-y)/h^2 * (‖s‖ * M) + N := by
        apply intervalIntegral.norm_integral_le_of_norm_le hh.le _
          (hi.add intervalIntegrable_const)
        filter_upwards with y hy
        have hd := div_nonneg (sub_nonneg.mpr hy.2) (sq_nonneg h)
        apply (norm_add_le _ _).trans
        simp only [linear, norm_smul, norm_mul, Real.norm_of_nonneg hd]
        apply add_le_add
        · rw [mul_right_comm, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (b.vert y (Ioc_subset_Icc_self hy)) (norm_nonneg _)) hd
        · exact (mul_le_of_le_one_left (norm_nonneg _) (hb _ hy)).trans
            (b.mixed y (Ioc_subset_Icc_self hy))
      _ = _ := by
        rw [intervalIntegral.integral_add hi intervalIntegrable_const,
          intervalIntegral.integral_mul_const, linear_mass hh,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_assoc (1/2 : ℝ)]

/-- The constants are uniform in k, including the linear profile. -/
theorem column_bounds (hk : 0 ≤ k) (hh : 0 < h)
    (b : Bounds v h M N) (hg : g = leibniz (Shore.shape k) h s v) :
    ‖phi (Shore.shape k) h v‖ ≤ h * M ∧
    ‖g‖ ≤ 1/2 * ‖s‖ * M + h * N := by
  rw [hg]
  rcases hk.eq_or_lt with rfl | hk
  · simpa [Shore.shape] using linear_bounds hh b s
  rw [Shore.shape, ite_eq_right hk.ne']
  exact ⟨phi_bound hk hh b.vert, leibniz_bound hk hh s b.vert b.mixed⟩

end Columns

section Power

variable {α d δ h C S M N t G : ℝ}

/-- A Lipschitz bound need only hold in the interior. The same splitting
will also apply when the unweighted slope is not square integrable. -/
theorem split_bound (hh : 0 ≤ h) (hg : |G| ≤ 1/2 * t * M + h * N) :
    h * G^2 ≤ M^2/2 * (h * t^2) + 2 * N^2 * h^3 := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) hg 2
  rw [sq_abs] at hs
  have ht := sq_nonneg (1/2 * t * M - h * N)
  linarith only [mul_le_mul_of_nonneg_left hs hh, mul_nonneg hh ht]

/-- Factor the first derivative at distance d, without normalizing δ to one. -/
theorem gradient_power (hd : 0 < d) (hdδ : d ≤ δ)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hC : 0 ≤ C)
    (hh : h ≤ C * d^α) (hs : t ≤ S * d^(α-1))
    (hg : G ≤ 1/2 * t * M + h * N) :
    G ≤ (1/2 * S * M + C * δ * N) * d^(α-1) := by
  have he : d^α = d * d^(α-1) := by
    conv_lhs => rw [show α = 1 + (α-1) by ring, Real.rpow_add hd, Real.rpow_one]
  have hh' : h ≤ C * δ * d^(α-1) := by
    rw [he, ← mul_assoc] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdδ hC) (by positivity))
  apply hg.trans
  linarith only [mul_le_mul_of_nonneg_right hs hM, mul_le_mul_of_nonneg_right hh' hN]

/-- Squaring the derivative and restoring one depth factor produces the
power 3α − 2. This also applies to the slope itself. -/
theorem weighted_power (hd : 0 < d) (hp : 0 ≤ h) (hh : h ≤ C * d^α)
    (hg : |G| ≤ S * d^(α-1)) :
    h * G^2 ≤ C * S^2 * d^(3*α-2) := by
  have he : d^α * (d^(α-1))^2 = d^(3*α-2) := by
    rw [sq, ← Real.rpow_add hd, ← Real.rpow_add hd]
    congr 1
    ring
  have hs := pow_le_pow_left₀ (abs_nonneg _) hg 2
  rw [sq_abs] at hs
  calc
    _ ≤ C * d^α * (S * d^(α-1))^2 := mul_le_mul hh hs (sq_nonneg _) (hp.trans hh)
    _ = _ := by rw [mul_pow, ← he]; ring

/-- The borderline α = 1/2 still gives exponent −1/2. -/
theorem exponent (ha : 1/2 ≤ α) : -1 < 3*α-2 := by linarith

end Power

section Surface

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  {μ ν : Measure X} {h : X → ℝ} {s g : X → H} {v : X → Test H}
  {B C S δ α k M N : ℝ}

theorem bounded_energy [IsFiniteMeasure μ] (hm : AEStronglyMeasurable h μ)
    (hg : AEStronglyMeasurable g μ)
    (hb : ∀ᵐ x ∂μ, 0 < h x ∧ h x ≤ B ∧ ‖g x‖ ≤ S) :
    Integrable (fun x => h x * ‖g x‖^2) μ := by
  apply Integrable.of_bound (hm.mul (hg.norm.pow 2)) (B * S^2)
  filter_upwards [hb] with x hx
  simp only [Pi.mul_apply, Pi.pow_apply]
  rw [Real.norm_of_nonneg (mul_nonneg hx.1.le (sq_nonneg _))]
  exact mul_le_mul hx.2.1 (pow_le_pow_left₀ (norm_nonneg _) hx.2.2 _) (sq_nonneg _)
    (hx.1.le.trans hx.2.1)

theorem Depth.bounded [IsFiniteMeasure μ] (hm : AEStronglyMeasurable h μ)
    (hs : AEStronglyMeasurable s μ) (hb : ∀ᵐ x ∂μ, 0 < h x ∧ h x ≤ B ∧ ‖s x‖ ≤ S) :
    Depth μ h s B :=
  ⟨hm, hb.mono fun _ hx => ⟨hx.1, hx.2.1⟩, bounded_energy hm hs hb⟩

/-- Surface area pushed to inward distance is bounded by K times length.
This lets a radial Jacobian or the multiplicity of canal banks be included
in the measure, independently of the fields on each level set. -/
theorem power_integrable {d : X → ℝ} {K : ℝ} (ha : 1/2 ≤ α)
    (hd : AEMeasurable d μ)
    (harea : μ.map d ≤ ENNReal.ofReal K • volume.restrict (Ioc 0 δ)) :
    Integrable (fun x => d x ^ (3*α-2)) μ := by
  have hi : Integrable (fun r : ℝ => r ^ (3*α-2)) (μ.map d) :=
    ((testPower ha δ).smul_measure ENNReal.ofReal_ne_top).mono_measure harea
  exact (integrable_map_measure hi.aestronglyMeasurable hd).mp hi

/-- Upper power control is needed here. Shore.Collar.bounds alone only
supplies a lower power bound and a constant ceiling. -/
theorem Depth.power {d : X → ℝ} {K : ℝ} (ha : 1/2 ≤ α)
    (hd : AEMeasurable d μ)
    (harea : μ.map d ≤ ENNReal.ofReal K • volume.restrict (Ioc 0 δ))
    (hm : AEStronglyMeasurable h μ) (hs : AEStronglyMeasurable s μ)
    (hb : ∀ᵐ x ∂μ, 0 < h x ∧ h x ≤ B ∧ 0 < d x ∧
      h x ≤ C * d x ^ α ∧ ‖s x‖ ≤ S * d x ^ (α-1)) :
    Depth μ h s B := by
  refine ⟨hm, hb.mono fun _ hx => ⟨hx.1, hx.2.1⟩, ?_⟩
  apply ((power_integrable ha hd harea).const_mul (C * S^2)).mono'
    (hm.mul (hs.norm.pow 2))
  filter_upwards [hb] with x hx
  obtain ⟨hp, _, hd', hh, hs'⟩ := hx
  simp only [Pi.mul_apply, Pi.pow_apply]
  rw [Real.norm_of_nonneg (mul_nonneg hp.le (sq_nonneg _))]
  exact weighted_power hd' hp.le hh (by rwa [abs_of_nonneg (norm_nonneg _)])

theorem Depth.add (p : Depth μ h s B) (q : Depth ν h s B) : Depth (μ + ν) h s B :=
  ⟨p.meas.add_measure q.meas, ae_add_measure_iff.mpr ⟨p.range, q.range⟩,
    p.slope.add_measure q.slope⟩

/-- A bounded interior and a power-law collar give global control. -/
theorem Depth.paste {E : Set X} (he : MeasurableSet E)
    (edge : Depth (μ.restrict E) h s B) (inside : Depth (μ.restrict Eᶜ) h s B) :
    Depth μ h s B := by
  simpa only [Measure.restrict_add_restrict_compl he] using edge.add inside

variable [InnerProductSpace ℝ H]

theorem estimates (p : Depth μ h s B) (hk : 0 ≤ k) (f : Formula μ k h s v g M N) :
    ∀ᵐ x ∂μ, ‖aux k h v x‖ ≤ B * M ∧
      ‖g x‖ ≤ 1/2 * ‖s x‖ * M + B * N ∧
      h x * ‖g x‖^2 ≤ M^2/2 * (h x * ‖s x‖^2) + 2 * N^2 * B^3 := by
  filter_upwards [p.range, f] with x hx hf
  obtain ⟨hu, hg⟩ := column_bounds hk hx.1 hf.1 hf.2
  have hM := (norm_nonneg _).trans (hf.1.vert _ (left_mem_Icc.mpr hx.1.le))
  have hN := (norm_nonneg _).trans (hf.1.mixed _ (left_mem_Icc.mpr hx.1.le))
  have h₁ := split_bound (G := ‖g x‖) hx.1.le (by rwa [abs_of_nonneg (norm_nonneg _)])
  exact ⟨hu.trans (mul_le_mul_of_nonneg_right hx.2 hM),
    hg.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hx.2 hN)),
    h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx.1.le hx.2 3) (by positivity)))⟩

variable [IsFiniteMeasure μ]

/-- The analytic part of admissibility on a finite surface, before
identifying the weak derivative and realizing the abstract energy space. -/
theorem finite_energy (p : Depth μ h s B) (hk : 0 ≤ k) (f : Formula μ k h s v g M N)
    (hu : AEStronglyMeasurable (aux k h v) μ) (hg : AEStronglyMeasurable g μ) :
    MemLp (aux k h v) 2 μ ∧ Integrable (fun x => h x * ‖g x‖^2) μ := by
  have he := estimates p hk f
  refine ⟨MemLp.of_bound hu (B * M) (he.mono fun _ hx => hx.1), ?_⟩
  apply ((p.slope.const_mul (M^2/2)).add (integrable_const (2 * N^2 * B^3))).mono'
    (p.meas.mul (hg.norm.pow 2))
  filter_upwards [p.range, he] with x hx ht
  simp only [Pi.mul_apply, Pi.pow_apply]
  rw [Real.norm_of_nonneg (mul_nonneg hx.1.le (sq_nonneg _))]
  exact ht.2.2

end Surface

section Area

variable {Y : Type*} [MeasurableSpace Y] {δ U : ℝ} {ρ : ℝ → ℝ}

/-- The area hypothesis in tests_power in the collar coordinates. For
ρ(d) = R − d take U = R. For a canal take ρ = 1 and U = 1. -/
theorem collar_area (ν : Measure Y) [IsFiniteMeasure ν]
    (hr : ∀ᵐ d ∂volume.restrict (Ioc 0 δ), ρ d ≤ U) :
    (collarMeasure δ ρ ν).map Prod.fst ≤
      ENNReal.ofReal ((ν univ).toReal * U) • volume.restrict (Ioc 0 δ) := by
  have hρ : (volume.restrict (Ioc 0 δ)).withDensity (fun d => ENNReal.ofReal (ρ d)) ≤
      ENNReal.ofReal U • volume.restrict (Ioc 0 δ) := by
    rw [← withDensity_const]
    exact withDensity_mono (hr.mono fun _ hd => ENNReal.ofReal_le_ofReal hd)
  apply (Measure.map_mono (Measure.prod_mono hρ (le_refl ν)) measurable_fst).trans
  rw [Measure.map_fst_prod, smul_smul, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top ν univ)]

/-- Square integrability and finite energy for arbitrary vector gradients
in the product collar. The test and gradient can depend on both variables.
All control comes from the geometric powers, Jacobian and test bounds. -/
theorem collar_energy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ν : Measure Y) [IsFiniteMeasure ν] {α C S B k M N : ℝ}
    {h : ℝ × Y → ℝ} {s g : ℝ × Y → H} {v : ℝ × Y → Test H}
    (ha : 1/2 ≤ α) (hk : 0 ≤ k)
    (hr : ∀ᵐ d ∂volume.restrict (Ioc 0 δ), ρ d ≤ U)
    (hm : AEStronglyMeasurable h (collarMeasure δ ρ ν))
    (hs : AEStronglyMeasurable s (collarMeasure δ ρ ν))
    (hb : ∀ᵐ x ∂collarMeasure δ ρ ν, 0 < h x ∧ h x ≤ B ∧ 0 < x.1 ∧
      h x ≤ C * x.1^α ∧ ‖s x‖ ≤ S * x.1^(α-1))
    (_smooth : ∀ᵐ x ∂collarMeasure δ ρ ν, Smooth (v x) (h x))
    (f : Formula (collarMeasure δ ρ ν) k h s v g M N)
    (hu : AEStronglyMeasurable (aux k h v) (collarMeasure δ ρ ν))
    (hg : AEStronglyMeasurable g (collarMeasure δ ρ ν)) :
    MemLp (aux k h v) 2 (collarMeasure δ ρ ν) ∧
    Integrable (fun x => h x * ‖g x‖^2) (collarMeasure δ ρ ν) := by
  have harea := collar_area ν hr
  have : IsFiniteMeasure (collarMeasure δ ρ ν) := by
    constructor
    have ht := harea univ
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
      smul_apply, smul_eq_mul, Measure.restrict_apply_univ] at ht
    exact ht.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp))
  exact finite_energy (Depth.power ha measurable_fst.aemeasurable harea hm hs hb) hk f hu hg

end Area

section Endpoint

/-- Continuity determines the endpoint from an almost-everywhere
estimate in the open collar. -/
private theorem vanish {u : ℝ → ℝ} {α δ A : ℝ} (hδ : 0 < δ) (ha : 0 < α)
    (hc : ContinuousOn u (uIcc 0 δ))
    (hb : ∀ᵐ d ∂volume.restrict (Ioc 0 δ), ‖u d‖ ≤ A * d^α) :
    u 0 = 0 := by
  by_contra hn
  have hu : ContinuousWithinAt u (Ioi 0) 0 := by
    apply (hc 0 left_mem_uIcc).mono_of_mem_nhdsWithin
    rw [uIcc_of_le hδ.le]
    exact Icc_mem_nhdsGT hδ
  have hp : Continuous (fun d : ℝ => A * d^α) :=
    continuous_const.mul (Real.continuous_rpow_const ha.le)
  have ht : ∀ᶠ d in 𝓝[>] (0:ℝ), A * d^α < ‖u d‖ :=
    hp.continuousWithinAt.tendsto.eventually_lt hu.norm.tendsto
      (by simpa [Real.zero_rpow ha.ne'] using norm_pos_iff.mpr hn)
  obtain ⟨b, hb', hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (ht.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT hδ)))
  have hzero : volume (Ioc 0 b) = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc, ae_iff] at hb
    refine measure_mono_null ?_ hb
    intro d hd
    obtain ⟨hlt, hmem⟩ := hs hd
    exact fun he => hlt.not_ge (he hmem)
  rw [Real.volume_Ioc, sub_zero] at hzero
  exact (ENNReal.ofReal_pos.mpr hb').ne' hzero

/-- Absolute continuity on each truncated collar suffices. The endpoint
trace and the global fundamental theorem follow from the size and
derivative estimates. No absolute continuity at the shore is presumed. -/
theorem extend_to_shore {u : ℝ → ℝ} {α δ A : ℝ} (hδ : 0 < δ) (ha : 0 < α)
    (h0 : u 0 = 0) (hloc : ∀ a ∈ Ioc 0 δ, AbsolutelyContinuousOnInterval u a δ)
    (hb : ∀ᵐ d ∂volume.restrict (Ioc 0 δ), ‖u d‖ ≤ A * d^α)
    (hi : IntervalIntegrable (deriv u) volume 0 δ) :
    AbsolutelyContinuousOnInterval u 0 δ := by
  let F := fun d => u δ + ∫ t in δ..d, deriv u t
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => u δ) 0 δ :=
    ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const
  have hf : AbsolutelyContinuousOnInterval F 0 δ :=
    hc.add (hi.absolutelyContinuousOnInterval_intervalIntegral right_mem_uIcc)
  have he (d : ℝ) (hd : d ∈ Ioc 0 δ) : F d = u d := by
    unfold F
    rw [intervalIntegral.integral_symm,
      (hloc d hd).integral_deriv_eq_sub]
    ring
  have hz : F 0 = 0 := by
    apply vanish (A := A) hδ ha hf.continuousOn
    filter_upwards [hb, ae_restrict_mem measurableSet_Ioc] with d hd hm
    rwa [he d hm]
  apply hf.congr
  rw [uIcc_of_le hδ.le]
  intro d hd
  rcases hd.1.eq_or_lt with h | h
  · subst d
    exact hz.trans h0.symm
  exact he _ ⟨h, hd.2⟩

end Endpoint

section Collar

/-- Simultaneous value, first derivative, and weighted derivative bounds.
The last exponent comes from one depth and two first derivatives. -/
theorem column_power {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {s g : H} {v : Test H} {d h α δ C S M N k : ℝ}
    (hk : 0 ≤ k) (hd : d ∈ Ioc 0 δ) (hp : 0 < h)
    (hh : h ≤ C * d^α) (hs : ‖s‖ ≤ S * d^(α-1))
    (b : Bounds v h M N) (hg : g = leibniz (Shore.shape k) h s v) :
    ‖phi (Shore.shape k) h v‖ ≤ C * M * d^α ∧
    ‖g‖ ≤ (1/2 * S * M + C * δ * N) * d^(α-1) ∧
    h * ‖g‖^2 ≤ C * (1/2 * S * M + C * δ * N)^2 * d^(3*α-2) := by
  have hM := (norm_nonneg _).trans (b.vert _ (left_mem_Icc.mpr hp.le))
  have hN := (norm_nonneg _).trans (b.mixed _ (left_mem_Icc.mpr hp.le))
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left (hp.le.trans hh) (Real.rpow_pos_of_pos hd.1 _)
  obtain ⟨hu, ht⟩ := column_bounds hk hp b hg
  have hG := gradient_power hd.1 hd.2 hM hN hC hh hs ht
  refine ⟨hu.trans ?_, hG, weighted_power hd.1 hp.le hh ?_⟩
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hh hM
  · rwa [abs_of_nonneg (norm_nonneg _)]

variable {p : Shore.Law} (z : Shore.Collar p) {v : ℝ → Test ℝ} {C M N : ℝ}

theorem bank_bounds (f : BankFormula z v C M N) :
    ∀ᵐ d ∂volume.restrict (Ioc 0 p.δ),
      ‖bankTest z v d‖ ≤ C * M * d^p.α ∧
      ‖deriv (bankTest z v) d‖ ≤ (1/2 * p.S * M + C * p.δ * N) * d^(p.α-1) ∧
      z.h d * ‖deriv (bankTest z v) d‖^2 ≤
        C * (1/2 * p.S * M + C * p.δ * N)^2 * d^(3*p.α-2) := by
  filter_upwards [f, z.bounds, ae_restrict_mem measurableSet_Ioc] with d hf hb hd
  obtain ⟨_, _, _, _, hs, hw, hwh⟩ := hb
  exact column_power p.wave hd (hw.trans_le hwh) hf.1
    (by rwa [norm_neg, Real.norm_eq_abs]) hf.2.1 hf.2.2

/-- Include the bounded Jacobian and any admissible horizontal weight. -/
theorem bank_majorant (f : BankFormula z v C M N) :
    ∀ᵐ d ∂volume.restrict (Ioc 0 p.δ),
      ‖z.ρ d * z.w d * deriv (bankTest z v) d ^ 2‖ ≤
        p.U * (C * (1/2 * p.S * M + C * p.δ * N)^2) * d^(3*p.α-2) := by
  filter_upwards [bank_bounds z f, z.bounds] with d hd hb
  obtain ⟨hr, hr', _, _, _, hw, hwh⟩ := hb
  have hp := p.jac.trans_le hr
  have ht := hd.2.2
  rw [Real.norm_eq_abs, sq_abs] at ht
  rw [Real.norm_of_nonneg (mul_nonneg (mul_pos hp hw).le (sq_nonneg _)),
    mul_assoc, mul_assoc p.U]
  exact mul_le_mul hr' ((mul_le_mul_of_nonneg_right hwh (sq_nonneg _)).trans ht)
    (mul_nonneg hw.le (sq_nonneg _)) (hp.le.trans hr')

/-- Integrate the singular terms. The Jacobian is retained even for the
unmatched horizontal weight. -/
theorem bank_integrals (f : BankFormula z v C M N) :
    IntervalIntegrable (deriv (bankTest z v)) volume 0 p.δ ∧
    IntervalIntegrable (fun d => z.ρ d * z.w d * deriv (bankTest z v) d ^ 2)
      volume 0 p.δ := by
  have he := bank_bounds z f
  have hm := measurable_deriv (bankTest z v)
  have hi : IntervalIntegrable (fun d : ℝ => d^(p.α-1)) volume 0 p.δ :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith [p.lower])
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le p.width.le,
    intervalIntegrable_iff_integrableOn_Ioc_of_le p.width.le]
  constructor
  · exact (hi.1.const_mul (1/2 * p.S * M + C * p.δ * N)).mono' hm.aestronglyMeasurable
      (he.mono fun _ hd => hd.2.1)
  · exact ((testPower p.lower p.δ).const_mul
      (p.U * (C * (1/2 * p.S * M + C * p.δ * N)^2))).mono'
      ((z.measρ.mul z.measw).mul (hm.pow_const 2)).aestronglyMeasurable (bank_majorant z f)

/-- A quantitative collar bound. The integral of the majorant vanishes
with the width for fixed constants, including at α = 1/2. -/
theorem bank_energy_bound (f : BankFormula z v C M N) :
    (∫ d in (0:ℝ)..p.δ, z.ρ d * z.w d * deriv (bankTest z v) d ^ 2) ≤
      p.U * (C * (1/2 * p.S * M + C * p.δ * N)^2) *
        (p.δ^(3*p.α-1) / (3*p.α-1)) := by
  have hi := (bank_integrals z f).2.1
  have hj := (testPower p.lower p.δ).const_mul
    (p.U * (C * (1/2 * p.S * M + C * p.δ * N)^2))
  rw [intervalIntegral.integral_of_le p.width.le]
  apply (integral_mono_ae hi hj
    ((bank_majorant z f).mono fun _ he => (Real.le_norm_self _).trans he)).trans_eq
  have ha := exponent p.lower
  rw [integral_const_mul, ← intervalIntegral.integral_of_le p.width.le,
    integral_rpow (Or.inl ha), show 3*p.α-2+1 = 3*p.α-1 by ring,
    Real.zero_rpow (by linarith : 3*p.α-1 ≠ 0), sub_zero]

/-- Actual membership in the one-dimensional test class used by Shore,
for the collar with its own Jacobian and angular potential. The constant
can be taken from the full surface in the zero mode. -/
theorem bank_admissible (f : BankFormula z v C M N) (h0 : z.h 0 = 0)
    (hloc : ∀ a ∈ Ioc 0 p.δ, AbsolutelyContinuousOnInterval (bankTest z v) a p.δ)
    (c : ℝ) :
    Shore.Admissible p.δ z.ρ (fun d => z.ρ d * z.w d) z.V (fun d => bankTest z v d - c) := by
  obtain ⟨hi, hw⟩ := bank_integrals z f
  have hz : bankTest z v 0 = 0 := by simp [bankTest, aux, phi, h0]
  have hu := extend_to_shore (A := C*M) p.width (by linarith [p.lower] : 0 < p.α)
    hz hloc ((bank_bounds z f).mono fun _ hd => hd.1) hi
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 p.δ :=
    ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const
  have hm : IntervalIntegrable z.ρ volume 0 p.δ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le p.width.le]
    apply (integrableOn_const (C := p.U) (by simp)).mono' z.measρ.aestronglyMeasurable
    filter_upwards [z.bounds] with d hd
    rw [Real.norm_of_nonneg (p.jac.le.trans hd.1)]
    exact hd.2.1
  have ht := (hu.sub hc).continuousOn.pow 2
  refine ⟨hu.sub hc, hm.mul_continuousOn ht, ?_, z.potential.mul_continuousOn ht⟩
  simpa only [deriv_sub_const] using hw

end Collar

section LocalRegularity

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {E : Set X} {k : ℝ} {h : X → ℝ} {v : X → Test H} {V : X × ℝ → ℝ}

/-- Use a fixed interval to control motion of the lower endpoint.
The pair (x,r) consists of a surface point and a trial positive depth. -/
private def rescaled (k : ℝ) (V : X × ℝ → ℝ) (p : (X × ℝ) × ℝ) :=
  p.1.2 * ((Shore.shape k).B p.1.2 (p.1.2 * p.2) *
    V (p.1.1, p.1.2 * p.2 - p.1.2))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
private theorem rescaled_eq {x : X} (hp : 0 < h x)
    (he : ∀ y ∈ Icc 0 (h x), (v x).vert y = V (x, y - h x)) :
    aux k h v x = ∫ t in (0:ℝ)..1, rescaled k V ((x,h x),t) := by
  have hi := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
    (f := fun y => (Shore.shape k).B (h x) y * (v x).vert y) (h x)
  rw [mul_zero, mul_one, ← intervalIntegral.integral_const_mul] at hi
  rw [aux, phi, ← hi]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  simp only [rescaled, he (h x * t)
    ⟨mul_nonneg hp.le ht.1, mul_le_of_le_one_right hp.le ht.2⟩]

private theorem rescaled_smooth {D : Set ((X × ℝ) × ℝ)}
    (hk : 0 ≤ k) (hv : ContDiff ℝ 1 V) (hp : ∀ p ∈ D, 0 < p.1.2) :
    ContDiffOn ℝ 1 (rescaled k V) D := by
  unfold rescaled
  apply ContDiffOn.mul (by fun_prop)
  apply ContDiffOn.mul _ (by fun_prop)
  rcases hk.eq_or_lt with rfl | hk
  · simp only [Shore.shape, ite_true, linear]
    exact ContDiffOn.fun_div (by fun_prop) (by fun_prop) fun p h => (hp p h).ne'
  · simp only [Shore.shape, ite_eq_right hk.ne', hyperbolic, beta]
    exact ContDiffOn.fun_div (by fun_prop) (by fun_prop) fun p h =>
      (Real.sinh_pos_iff.mpr (mul_pos hk (hp p h))).ne'

omit [NormedSpace ℝ X] in
private theorem unit_lipschitz {D : Set X} {F : X × ℝ → ℝ} {K : NNReal}
    (hf : LipschitzOnWith K F (D ×ˢ Icc 0 1)) :
    LipschitzOnWith K (fun x => ∫ t in (0:ℝ)..1, F (x,t)) D := by
  have hi (x : X) (hx : x ∈ D) : IntervalIntegrable (fun t => F (x,t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hf.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ ht => ⟨hx, ht⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hi x hx) (hi y hy)]
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun t => F (x,t) - F (y,t)) (C := K * dist x y)
  rw [sub_zero, abs_one, mul_one] at he
  apply he
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  rw [← dist_eq_norm]
  simpa [Prod.dist_eq] using hf.dist_le_mul (x,t) ⟨hx, Ioc_subset_Icc_self ht⟩
    (y,t) ⟨hy, Ioc_subset_Icc_self ht⟩

/-- On a compact convex subregion with positive Lipschitz depth, a C¹
extension V of the physical vertical derivative makes the auxiliary test
Lipschitz. The lower depth bound is obtained on this subregion only. -/
theorem aux_lipschitz {L : NNReal} (hk : 0 ≤ k) (hc : IsCompact E)
    (he : E.Nonempty) (hcv : Convex ℝ E) (hp : ∀ x ∈ E, 0 < h x)
    (hl : LipschitzOnWith L h E) (hv : ContDiff ℝ 1 V)
    (hvert : ∀ x ∈ E, ∀ y ∈ Icc 0 (h x), (v x).vert y = V (x, y - h x)) :
    ∃ K, LipschitzOnWith K (aux k h v) E := by
  obtain ⟨a, ha, hmin⟩ := hc.exists_isMinOn he hl.continuousOn
  obtain ⟨b, _, hmax⟩ := hc.exists_isMaxOn he hl.continuousOn
  let D := E ×ˢ Icc (h a) (h b)
  have hf : ContDiffOn ℝ 1 (rescaled k V) (D ×ˢ Icc 0 1) :=
    rescaled_smooth hk hv (fun _ ht => (hp a ha).trans_le ht.1.2.1)
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith one_ne_zero
    ((hcv.prod (convex_Icc _ _)).prod (convex_Icc _ _))
    ((hc.prod isCompact_Icc).prod isCompact_Icc)
  have hmap : MapsTo (fun x => (x, h x)) E D :=
    fun x hx => ⟨hx, hmin hx, hmax hx⟩
  have hg := (unit_lipschitz hK).comp (LipschitzWith.id.lipschitzOnWith.prodMk hl) hmap
  refine ⟨K * max 1 L, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [rescaled_eq (hp x hx) (hvert x hx), rescaled_eq (hp y hy) (hvert y hy)]
  exact hg.dist_le_mul x hx y hy

/-- For a bank the compact subregions can be taken to be all the
truncated intervals [a,δ]. This supplies the local regularity used in
bank_admissible directly from the depth and the bulk test. -/
theorem smooth_bank {p : Shore.Law} (z : Shore.Collar p) {v : ℝ → Test ℝ} {C M N : ℝ}
    (f : BankFormula z v C M N) (h0 : z.h 0 = 0)
    (hp : ∀ d ∈ Ioc 0 p.δ, 0 < z.h d)
    (hl : ∀ a ∈ Ioc 0 p.δ, ∃ L, LipschitzOnWith L z.h (Icc a p.δ))
    {V : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 1 V)
    (hvert : ∀ d ∈ Ioc 0 p.δ, ∀ y ∈ Icc 0 (z.h d), (v d).vert y = V (d, y - z.h d))
    (c : ℝ) :
    Shore.Admissible p.δ z.ρ (fun d => z.ρ d * z.w d) z.V (fun d => bankTest z v d - c) := by
  apply bank_admissible z f h0 _ c
  intro a ha
  have hsub : Icc a p.δ ⊆ Ioc 0 p.δ := fun _ hd => ⟨ha.1.trans_le hd.1, hd.2⟩
  obtain ⟨L, hL⟩ := hl a ha
  obtain ⟨K, hK⟩ := aux_lipschitz p.wave isCompact_Icc (nonempty_Icc.mpr ha.2)
    (convex_Icc _ _) (fun d hd => hp d (hsub hd)) hL hv
    (fun d hd => hvert d (hsub hd))
  rw [← uIcc_of_le ha.2] at hK
  exact hK.absolutelyContinuousOnInterval

end LocalRegularity

section SmoothBounds

/-- Continuous extensions of the physical vertical and mixed derivatives
yield the two constants in Bounds even when the columns shrink to zero. -/
theorem compact_bounds {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H]
    {E : Set X} {B : ℝ} {V : X × ℝ → ℝ} {G : X × ℝ → H}
    (hc : IsCompact E) (hv : Continuous V) (hg : Continuous G) :
    ∃ M N : ℝ, ∀ x ∈ E, ∀ r ≤ B, ∀ v : Test H,
      (∀ y ∈ Icc 0 r, v.vert y = V (x,y-r) ∧ v.mixed y = G (x,y-r)) →
      Bounds v r M N := by
  have he := hc.prod (isCompact_Icc (a := -B) (b := 0))
  obtain ⟨M, hM⟩ := he.exists_bound_of_continuousOn hv.continuousOn
  obtain ⟨N, hN⟩ := he.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨M, N, ?_⟩
  intro x hx r hr v hv'
  have hmem (y : ℝ) (hy : y ∈ Icc 0 r) : (x,y-r) ∈ E ×ˢ Icc (-B) 0 :=
    ⟨hx, by dsimp; linarith [hy.1], sub_nonpos.mpr hy.2⟩
  constructor
  · intro y hy
    rw [(hv' y hy).1]
    exact hM _ (hmem _ hy)
  · intro y hy
    rw [(hv' y hy).2]
    exact hN _ (hmem _ hy)

/-- A version requiring only physical derivative representatives, the
local depth data and the pointwise Leibniz identity. The functions V and
G represent the vertical and mixed derivatives in physical coordinates. -/
theorem physical_bank {p : Shore.Law} (z : Shore.Collar p)
    {v : ℝ → Test ℝ} {C : ℝ} (h0 : z.h 0 = 0)
    (hp : ∀ d ∈ Ioc 0 p.δ, 0 < z.h d)
    (hl : ∀ a ∈ Ioc 0 p.δ, ∃ L, LipschitzOnWith L z.h (Icc a p.δ))
    (hh : ∀ᵐ d ∂volume.restrict (Ioc 0 p.δ), z.h d ≤ C * d^p.α)
    {V G : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 1 V) (hg : Continuous G)
    (hrep : ∀ d ∈ Ioc 0 p.δ, ∀ y ∈ Icc 0 (z.h d),
      (v d).vert y = V (d, y - z.h d) ∧ (v d).mixed y = G (d, y - z.h d))
    (hd : ∀ᵐ d ∂volume.restrict (Ioc 0 p.δ),
      deriv (bankTest z v) d = leibniz (Shore.shape p.k) (z.h d) (-z.s d) (v d))
    (c : ℝ) :
    Shore.Admissible p.δ z.ρ (fun d => z.ρ d * z.w d) z.V (fun d => bankTest z v d - c) := by
  obtain ⟨M, N, hb⟩ := compact_bounds (B := p.H) (isCompact_Icc (a := (0:ℝ)) (b := p.δ))
    hv.continuous hg
  have hf : BankFormula z v C M N := by
    filter_upwards [hh, hd, z.bounds, ae_restrict_mem measurableSet_Ioc] with d hu ht hz hm
    exact ⟨hu, hb d (Ioc_subset_Icc_self hm) _ hz.2.2.2.1 _ (hrep d hm), ht⟩
  exact smooth_bank z hf h0 hp hl hv (fun d h y hy => (hrep d h y hy).1) c

end SmoothBounds

section Domain

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {μ : Measure X} {h u : X → ℝ} {s g : X → H}
  {v : X → Test H} {B M N k : ℝ}

variable {P : Set (Probe μ H)}

theorem WeakGradient.sub_const (w : WeakGradient P u g) (c : ℝ) :
    WeakGradient P (fun x => u x - c) g := by
  refine ⟨w.val.sub aestronglyMeasurable_const, w.grad, ?_⟩
  intro q hq
  obtain ⟨hi, hj, he⟩ := w.parts q hq
  simp only [sub_mul]
  exact ⟨hi.sub (q.integrable.const_mul c), hj, by
    rw [integral_sub hi (q.integrable.const_mul c), integral_const_mul, q.zero,
      mul_zero, sub_zero, he]⟩

/-- Any smaller nonnegative measurable weight also has finite energy. -/
theorem InForm.smaller (m : InForm P h u g) {w : X → ℝ}
    (hw : AEStronglyMeasurable w μ) (hb : ∀ᵐ x ∂μ, 0 ≤ w x ∧ w x ≤ h x) :
    Integrable (fun x => w x * ‖g x‖^2) μ := by
  apply m.energy.mono' (hw.mul (m.grad.norm.pow 2))
  filter_upwards [hb] with x hx
  simp only [Pi.mul_apply, Pi.pow_apply]
  rw [Real.norm_of_nonneg (mul_nonneg hx.1 (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)

variable [IsFiniteMeasure μ]

/-- The actual centered auxiliary function lies in the weighted form
domain. The weak derivative is specified locally, before centering. -/
theorem centered (p : Depth μ h s B) (hk : 0 ≤ k) (f : Formula μ k h s v g M N)
    (w : WeakGradient P (aux k h v) g) :
    InForm P h (fun x => aux k h v x - average μ (aux k h v)) g := by
  obtain ⟨hu, hg⟩ := finite_energy p hk f w.val w.grad
  exact ⟨w.sub_const _, hu.sub (memLp_const _), integral_sub_average μ _, hg⟩

end Domain

section Interval

variable {δ : ℝ} {u : ℝ → ℝ}

theorem interval_probe (hδ : 0 < δ) (hu : AbsolutelyContinuousOnInterval u 0 δ)
    (h0 : u 0 = 0) (h1 : u δ = 0) :
    ∃ q ∈ intervalProbes δ, q.field = u ∧ q.div = deriv u := by
  have hz : (∫ x in Ioc 0 δ, deriv u x) = 0 := by
    rw [← intervalIntegral.integral_of_le hδ.le, hu.integral_deriv_eq_sub, h0, h1, sub_zero]
  exact ⟨⟨u, deriv u, hu.intervalIntegrable_deriv.1, hz⟩, ⟨hu, h0, h1, rfl⟩, rfl, rfl⟩

/-- The derivative in the interval calculation is a genuine weak gradient. -/
theorem interval_gradient (hδ : 0 < δ) (hu : AbsolutelyContinuousOnInterval u 0 δ) :
    WeakGradient (intervalProbes δ) u (deriv u) := by
  refine ⟨hu.continuousOn.intervalIntegrable.aestronglyMeasurable,
    (measurable_deriv u).aestronglyMeasurable, ?_⟩
  intro q hq
  obtain ⟨hc, h0, h1, he⟩ := hq
  simp only [he, Real.inner_apply]
  refine ⟨(hc.intervalIntegrable_deriv.continuousOn_mul hu.continuousOn).1,
    (hu.intervalIntegrable_deriv.mul_continuousOn hc.continuousOn).1, ?_⟩
  simpa only [intervalIntegral.integral_of_le hδ.le, h0, h1, mul_zero, sub_zero, zero_sub]
    using hu.integral_mul_deriv_eq_deriv_mul hc

/-- In distance coordinates with Lebesgue measure, the centered integral
itself satisfies all four requirements, including the probe identities.
Here the energy uses h even when the bank solve used a smaller w. -/
theorem bank_centered {p : Shore.Law} (z : Shore.Collar p) {v : ℝ → Test ℝ} {C M N : ℝ}
    (f : BankFormula z v C M N) (h0 : z.h 0 = 0)
    (hp : ∀ d ∈ Ioc 0 p.δ, 0 < z.h d)
    (hl : ∀ a ∈ Ioc 0 p.δ, ∃ L, LipschitzOnWith L z.h (Icc a p.δ))
    {V : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 1 V)
    (hvert : ∀ d ∈ Ioc 0 p.δ, ∀ y ∈ Icc 0 (z.h d), (v d).vert y = V (d, y - z.h d)) :
    InForm (intervalProbes p.δ) z.h
      (fun d => bankTest z v d - average (volume.restrict (Ioc 0 p.δ)) (bankTest z v))
      (deriv (bankTest z v)) := by
  have hu : AbsolutelyContinuousOnInterval (bankTest z v) 0 p.δ := by
    simpa only [sub_zero] using (smooth_bank z f h0 hp hl hv hvert 0).1
  have hgeo : Depth (volume.restrict (Ioc 0 p.δ)) z.h (fun d => -z.s d) p.H := by
    apply Depth.power (d := id) (K := 1) (δ := p.δ) (C := C) (S := p.S) p.lower
      measurable_id.aemeasurable (by simp) z.meash.aestronglyMeasurable
      z.meass.aestronglyMeasurable.neg
    filter_upwards [f, z.bounds, ae_restrict_mem measurableSet_Ioc] with d hf hb hd
    obtain ⟨_, _, _, hhi, hs, hw, hwh⟩ := hb
    exact ⟨hw.trans_le hwh, hhi, hd.1, hf.1, by simpa using hs⟩
  have hformula : Formula (volume.restrict (Ioc 0 p.δ)) p.k z.h (fun d => -z.s d) v
      (deriv (bankTest z v)) M N := f.mono fun _ hd => hd.2
  exact centered hgeo p.wave hformula (interval_gradient p.width hu)

end Interval

section Realization

variable {X H F W : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {μ : Measure X} {J : W →L[ℝ] F} {w h : X → ℝ} {s g : X → H}
  {A : Surface μ J w H} {P : Set (Probe μ H)} {v : X → Test H}
  {B L k M N : ℝ}

theorem val_injective {x y : F} (he : A.val x =ᵐ[μ] A.val y) : x = y := by
  apply ext_inner_left ℝ
  intro z
  rw [← A.pair, ← A.pair]
  apply integral_congr_ae
  filter_upwards [he] with t ht
  rw [ht]

variable [IsFiniteMeasure μ]

/-- Bounded horizontal derivatives also give the required top trace
representative. Its value is the given mean-zero trace in F. -/
theorem trace (r : Realizes A P h) (p : Depth μ h s B) (x : F)
    (ht : WeakGradient P (A.val x) g) (hb : ∀ᵐ z ∂μ, ‖g z‖ ≤ L) :
    ∃ t : W, J t = x ∧ A.grad t =ᵐ[μ] g := by
  have hi : MemLp (A.val x) 2 μ := by
    apply (memLp_two_iff_integrable_sq ht.val).mpr
    simpa only [sq] using A.pair_int x x
  have he := bounded_energy (S := L) (B := B) p.meas ht.grad (by
    filter_upwards [p.range, hb] with z hz hu
    exact ⟨hz.1, hz.2, hu⟩)
  obtain ⟨t, hv, hg⟩ := r _ _ ⟨ht, hi, A.mean x, he⟩
  exact ⟨t, val_injective hv, hg⟩

variable [CompleteSpace H]

/-- Build the two horizontal test functions. All pointwise inputs are
about the smooth test and its local derivatives, with no W-valued input. -/
theorem realize (r : Realizes A P h) (p : Depth μ h s B) (hk : 0 ≤ k)
    (x : F) (top : WeakGradient P (A.val x) (fun z => (v z).grad (h z)))
    (auxiliary : WeakGradient P (aux k h v) g)
    (localData : ∀ᵐ z ∂μ, Smooth (v z) (h z) ∧ ‖(v z).grad (h z)‖ ≤ L ∧
      Bounds (v z) (h z) M N ∧ Directions (Shore.shape k) (h z) (s z) (v z) (g z)) :
    ∃ t φ : W, J t = x ∧ Lift.Admissible A (Shore.shape k) h s t φ v := by
  obtain ⟨t, ht, htop⟩ := trace r p x top (localData.mono fun _ hz => hz.2.1)
  have hf : Formula μ k h s v g M N := by
    filter_upwards [p.range, localData] with z hz hd
    exact ⟨hd.2.2.1, expand_leibniz hz.1 (regular hk hz.1) hd.1 hd.2.2.2⟩
  obtain ⟨φ, hval, hgrad⟩ := r _ _ (centered p hk hf auxiliary)
  refine ⟨t, φ, ht, average μ (aux k h v), ?_⟩
  filter_upwards [htop, hval, hgrad, localData] with z ht' hu hg hd
  rw [hg]
  exact ⟨hd.1, ht', hu, hd.2.2.2⟩

end Realization

section Lifting

variable {X H F W V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {μ : Measure X} {J : W →L[ℝ] F} {w h : X → ℝ} {s : X → H}
  {A : Surface μ J w H} {P : Set (Probe μ H)} {T : V →L[ℝ] F}
  {D : V →ₗᵢ[ℝ] Bulk μ (Lift.Vector H)} {smooth : Set V}
  {B k a b S : ℝ}

variable [IsFiniteMeasure μ] [CompleteSpace H]

/-- This also supplies the test argument of Lift.fromCost for a
nonuniform slope or for the zero-wave-number profile. -/
theorem tests (r : Realizes A P h) (p : Depth μ h s B) (hk : 0 ≤ k)
    (data : LocalTests A P k h s T D smooth) :
    Lift.Tests A (Shore.shape k) h s T D smooth := by
  intro y hy
  obtain ⟨v, g, L, M, N, hv, ht, hu, hl⟩ := data y hy
  obtain ⟨t, φ, he, ha⟩ := realize r p hk _ ht hu hl
  exact ⟨t, φ, v, he, hv, ha⟩

/-- Full surface with a power-law edge and a bounded interior. The
edge may cover both canal banks when they have common bounds. -/
theorem tests_power {E : Set X} {d : X → ℝ} {K C α δ R : ℝ}
    (r : Realizes A P h) (hk : 0 ≤ k) (data : LocalTests A P k h s T D smooth)
    (hm : Measurable h) (hs : AEStronglyMeasurable s μ)
    (he : MeasurableSet E) (ha : 1/2 ≤ α) (hd : AEMeasurable d (μ.restrict E))
    (harea : (μ.restrict E).map d ≤ ENNReal.ofReal K • volume.restrict (Ioc 0 δ))
    (edge : ∀ᵐ x ∂μ.restrict E, 0 < h x ∧ h x ≤ B ∧ 0 < d x ∧
      h x ≤ C * d x ^ α ∧ ‖s x‖ ≤ S * d x ^ (α-1))
    (inside : ∀ᵐ x ∂μ.restrict Eᶜ, 0 < h x ∧ h x ≤ B ∧ ‖s x‖ ≤ R) :
    Lift.Tests A (Shore.shape k) h s T D smooth :=
  tests r (Depth.paste he
    (Depth.power ha hd harea hm.aestronglyMeasurable hs.restrict edge)
    (Depth.bounded hm.aestronglyMeasurable hs.restrict inside)) hk data

variable [CompleteSpace F] [CompleteSpace W] [CompleteSpace V]

/-- The matched enclosure with the test hypothesis discharged by local
derivative data and realization of the full horizontal form domain. -/
theorem enclosure (r : Realizes A P h) (geo : Geometry A h s k a b S 1)
    (hk : 0 < k) (ha : 0 ≤ a) (hab : a ≤ b) {ε : ℝ} (he : 0 < ε)
    (dense : Dense smooth) (data : LocalTests A P k h s T D smooth)
    {n : ℕ} {l σ : ℝ} (hl : 0 < l) (hσ : 0 < σ) (ht : Level (energy T) n (1/l)) (hj : Level (energy J) n (1/σ)) :
    1/l ≤ peak k a b S ε / σ + offset k b ε := by
  have hp : Depth μ h s b := Depth.bounded (S := S) geo.depth.aestronglyMeasurable geo.slope
    (geo.bounds.mono fun _ hz => ⟨hz.1, hz.2.1.2, hz.2.2.1⟩)
  have ht' := tests r hp hk.le data
  rw [Shore.shape, ite_eq_right hk.ne'] at ht'
  exact Lift.enclosure A geo hk ha hab he dense ht' hl hσ ht hj

end Lifting

namespace Circle

open Shore.Circle

/-! At the square-root endpoint of the circular canal, take the smooth
physical test (1+d)z. Both terms of the Leibniz expression are active. -/

def test (d : ℝ) : Test ℝ :=
  ⟨fun y => y - h d, fun _ => 1+d, fun _ => 1⟩

theorem smooth (d : ℝ) : Smooth (test d) (h d) :=
  ⟨continuousOn_id.sub continuousOn_const, continuousOn_const, continuousOn_const,
    fun y _ => (hasDerivAt_id' y).sub_const _⟩

private theorem linear_integral (r : ℝ) : (∫ y in (0:ℝ)..r, y/r) = r/2 := by
  rw [intervalIntegral.integral_div, integral_id]
  by_cases hr : r = 0
  · simp [hr]
  field_simp
  ring

theorem value (d : ℝ) : bankTest collar test d = h d / 2 * (1 + d) := by
  change phi (Shore.shape 0) (h d) (test d) = _
  simp only [Shore.shape, ite_true, phi, linear, test]
  rw [intervalIntegral.integral_mul_const, linear_integral]

theorem derivative {d : ℝ} (hd : d ∈ Ioc (0:ℝ) 1) :
    deriv (bankTest collar test) d = leibniz linear (h d) (-s d) (test d) := by
  have hh := (Shore.Circle.bounds hd).2.2.2
  have hd' := (horizontal (d := d) ⟨hd.1, hd.2.trans_lt (by norm_num)⟩).2
  have hv := (hd'.div_const 2).fun_mul ((hasDerivAt_id' d).const_add 1)
  rw [show bankTest collar test = fun x => h x / 2 * (1+x) from funext value,
    hv.deriv, leibniz, (regular_linear hh).bottom, zero_mul, zero_smul, zero_add]
  simp only [integrand, linear, test, smul_eq_mul, mul_one]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, linear_mass hh, linear_integral]
  ring

theorem upper {d : ℝ} (hd : d ∈ Ioc (0:ℝ) 1) : h d ≤ 2 * d^((1:ℝ)/2) := by
  have hp := hd.1
  have hj : 0 ≤ j d := mul_nonneg hp.le (by linarith [hd.2])
  rw [← Real.sqrt_eq_rpow, h]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hp.le, Real.sq_sqrt hj]
  unfold j
  nlinarith

theorem lipschitz (a : ℝ) (ha : a ∈ Ioc (0:ℝ) 1) :
    ∃ L, LipschitzOnWith L h (Icc a 1) := by
  have hc : ContDiffOn ℝ 1 h (Icc a 1) := by
    apply ContDiffOn.sqrt (f := j) (by unfold j; fun_prop)
    intro d hd
    exact (mul_pos (ha.1.trans_le hd.1) (by linarith [hd.2] : 0 < 2-d)).ne'
  exact hc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc

/-- No regularity or integrability inputs. This is a test on the right
bank in the coordinates of Shore.Circle, with any centering constant. -/
theorem admissible (c : ℝ) :
    Shore.Admissible 1 (fun _ => 1) h 0 (fun d => h d / 2 * (1 + d) - c) := by
  have hp : ∀ d ∈ Ioc (0:ℝ) 1, 0 < h d := fun _ hd => (Shore.Circle.bounds hd).2.2.2
  have hu : ∀ᵐ d ∂volume.restrict (Ioc (0:ℝ) 1), h d ≤ 2 * d^((1:ℝ)/2) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hd => upper hd
  have ht := physical_bank collar (v := test) (C := 2)
    (by change h 0 = 0; simp [h, j]) hp lipschitz hu
    (V := fun q : ℝ × ℝ => 1 + q.1) (G := fun _ => 1)
    (by fun_prop) continuous_const (fun _ _ _ _ => ⟨rfl, rfl⟩) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with d hd
      change _ = leibniz (Shore.shape 0) (h d) (-s d) (test d)
      simpa only [Shore.shape, ite_true] using derivative hd) c
  have hV : collar.V = 0 := by
    funext d
    simp [Shore.Collar.V, collar, law]
  rw [hV, show bankTest collar test = fun x => h x / 2 * (1+x) from funext value] at ht
  simpa only [collar, law, one_mul] using ht

end Circle

end Sloshing.Admissible
