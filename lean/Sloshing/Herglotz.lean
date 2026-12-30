-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Dissipation
public import Sloshing.Dark
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral

public import Sloshing.Definitions

@[expose] public section

noncomputable section

namespace Sloshing.Herglotz

open Filter MeasureTheory Set Real
open scoped Topology ENNReal

/-! # Law 5. From Herglotz data to the frequency spectrum

The spectral variable x is squared frequency. F t means the value at -t.
The measure can have infinite mass. In particular the two terms of the
subtracted kernel must stay together until the high-frequency limit is used.
-/

variable {μ ν : Measure ℝ} {F : ℝ → ℝ} {a b B M : ℝ}

theorem Subtracted.difference (h : Subtracted μ F a b) {t u : ℝ}
    (ht : 0 < t) (hu : 0 < u) :
    Integrable (fun x => (x + t)⁻¹ - (x + u)⁻¹) μ ∧
    (∫ x, (x + t)⁻¹ - (x + u)⁻¹ ∂μ) = F t - F u - b * (u - t) := by
  have e : (fun x : ℝ => (x + t)⁻¹ - (x + u)⁻¹) =
      fun x => ((x + t)⁻¹ - subtraction x) - ((x + u)⁻¹ - subtraction x) := by
    ext
    ring
  rw [e, integral_sub (h.integrable t ht) (h.integrable u hu), h.formula t ht, h.formula u hu]
  exact ⟨(h.integrable t ht).sub (h.integrable u hu), by ring⟩

theorem Subtracted.slope_zero (h : Subtracted μ F a b) (hi : Tendsto F atTop (𝓝 B)) :
    b = 0 := by
  refine le_antisymm (le_of_not_gt fun hb => ?_) h.nonneg
  obtain ⟨u, hu, hl, hg⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    ((hi.eventually (lt_mem_nhds (sub_lt_self B one_pos))).and
      (eventually_gt_atTop ((F 1 - (B - 1)) / b + 1)))).exists
  have hn : 0 ≤ ∫ x, (x + 1)⁻¹ - (x + u)⁻¹ ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [h.support] with x hx
    exact sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith))
  rw [(h.difference one_pos (one_pos.trans hu)).2] at hn
  have hh := (div_lt_iff₀ hb).mp (show (F 1 - (B - 1)) / b < u - 1 by linarith)
  linarith

/-- Send the second evaluation point to infinity. Monotone convergence
gives finiteness as well as equality, without any prior first moment. -/
theorem Subtracted.stieltjes (h : Subtracted μ F a b) (hi : Tendsto F atTop (𝓝 B)) :
    Stieltjes μ F B := by
  have eq (t : ℝ) (ht : 0 < t) : Integrable (fun x => (x + t)⁻¹) μ ∧
      (∫ x, (x + t)⁻¹ ∂μ) = F t - B := by
    let u (n : ℕ) := t + n
    let k (n : ℕ) (x : ℝ) := (x + t)⁻¹ - (x + u n)⁻¹
    have hu : Tendsto u atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    have hd (n) := h.difference ht (show 0 < u n by unfold u; positivity)
    have hn (n) : 0 ≤ᵐ[μ] k n := by
      filter_upwards [h.support] with x hx
      exact sub_nonneg.mpr (inv_anti₀ (by positivity)
        (add_le_add_right (le_add_of_nonneg_right (Nat.cast_nonneg n)) x))
    have hl : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (k n x) ∂μ) atTop
        (𝓝 (ENNReal.ofReal (F t - B))) := by
      refine (ENNReal.tendsto_ofReal ((hi.comp hu).const_sub (F t))).congr fun n => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hd n).1 (hn n), (hd n).2,
        h.slope_zero hi, zero_mul, sub_zero]
      rfl
    have hm : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (k n x) ∂μ) atTop
        (𝓝 (∫⁻ x, ENNReal.ofReal (x + t)⁻¹ ∂μ)) := by
      refine lintegral_tendsto_of_tendsto_of_monotone
        (fun n => (hd n).1.aemeasurable.ennreal_ofReal) ?_ ?_
      · filter_upwards [h.support] with x hx
        intro i j hij
        apply ENNReal.ofReal_le_ofReal
        exact sub_le_sub_left (inv_anti₀ (by unfold u; positivity)
          (by unfold u; gcongr)) _
      · filter_upwards with x
        have hv := (tendsto_atTop_add_const_left _ x hu).inv_tendsto_atTop
        have hp := ENNReal.tendsto_ofReal (hv.const_sub (x + t)⁻¹)
        rw [sub_zero] at hp
        exact hp
    have e := tendsto_nhds_unique hm hl
    have hp : 0 ≤ᵐ[μ] fun x => (x + t)⁻¹ := h.support.mono fun x hx => by positivity
    have hs : AEStronglyMeasurable (fun x : ℝ => (x + t)⁻¹) μ := by fun_prop
    have hB : B ≤ F t := by
      apply le_of_tendsto (hi.comp hu)
      filter_upwards with n
      have hle := integral_nonneg_of_ae (hn n)
      rw [(hd n).2, h.slope_zero hi, zero_mul, sub_zero] at hle
      exact sub_nonneg.mp hle
    refine ⟨⟨hs, (hasFiniteIntegral_iff_ofReal hp).mpr ?_⟩, ?_⟩
    · rw [e]
      exact ENNReal.ofReal_lt_top
    · rw [integral_eq_lintegral_of_nonneg_ae hp hs, e, ENNReal.toReal_ofReal (sub_nonneg.mpr hB)]
  exact ⟨h.support, fun t ht => (eq t ht).1, fun t ht => by rw [(eq t ht).2]; ring⟩

theorem Subtracted.offset (h : Subtracted μ F a b) (hi : Tendsto F atTop (𝓝 B)) :
    Integrable subtraction μ ∧ B = a - ∫ x, subtraction x ∂μ := by
  have s := h.stieltjes hi
  have he : (fun x : ℝ => (x + 1)⁻¹ - ((x + 1)⁻¹ - subtraction x)) = subtraction := by
    ext
    ring
  have hk : Integrable subtraction μ := he ▸
    (show Integrable (fun x => (x + 1)⁻¹ - ((x + 1)⁻¹ - subtraction x)) μ from
      (s.integrable 1 one_pos).sub (h.integrable 1 one_pos))
  have e := (h.formula 1 one_pos).symm.trans (s.formula 1 one_pos)
  rw [integral_sub (s.integrable 1 one_pos) hk, h.slope_zero hi] at e
  exact ⟨hk, by linarith⟩

theorem Stieltjes.no_zero_atom (s : Stieltjes μ F B)
    (lo : Tendsto F (𝓝[>] 0) (𝓝 M)) : μ {0} = 0 := by
  refine Dissipation.no_zero_atom s.support s.integrable (M := M - B)
    ((lo.sub_const B).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [s.formula t ht, add_sub_cancel_left]

theorem Stieltjes.positive (s : Stieltjes μ F B)
    (lo : Tendsto F (𝓝[>] 0) (𝓝 M)) : ∀ᵐ x ∂μ, 0 < x := by
  have hn : ∀ᵐ x ∂μ, x ≠ (0 : ℝ) := by simpa [ae_iff] using s.no_zero_atom lo
  filter_upwards [s.support, hn] with x hx he
  exact lt_of_le_of_ne hx he.symm

/-! ## The change from squared frequency to frequency -/

theorem frequency_positive (hp : ∀ᵐ x ∂μ, 0 < x) : ∀ᵐ w ∂frequency μ, 0 < w := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  change ∀ᵐ w ∂μ.map Real.sqrt, 0 < w
  rw [ae_map_iff (by fun_prop) measurableSet_Ioi]
  exact hp.mono fun x hx => Real.sqrt_pos.mpr hx

private theorem cancel_weight (hp : ∀ᵐ w ∂ν, 0 < w) :
    (ν.withDensity (fun w => ENNReal.ofReal w⁻¹)).withDensity (fun w => ENNReal.ofReal w) = ν := by
  rw [← withDensity_mul _ (by fun_prop) (by fun_prop)]
  have e : (fun w : ℝ => ENNReal.ofReal w⁻¹) * (fun w => ENNReal.ofReal w) =ᵐ[ν] 1 := by
    filter_upwards [hp] with w hw
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (inv_pos.mpr hw).le, inv_mul_cancel₀ hw.ne']
    simp
  rw [withDensity_congr_ae e, withDensity_one]

/-- Equality of Borel measures, including singular parts. A unit atom at
r > 0 thus has weight r at r² in the Herglotz measure. -/
theorem squared_frequency (hp : ∀ᵐ x ∂μ, 0 < x) : squared (frequency μ) = μ := by
  have hs : ∀ᵐ w ∂μ.map Real.sqrt, 0 < w := by
    rw [ae_map_iff (by fun_prop) measurableSet_Ioi]
    exact hp.mono fun x hx => Real.sqrt_pos.mpr hx
  rw [squared, frequency, cancel_weight hs, Measure.map_map (by fun_prop) (by fun_prop)]
  exact (Measure.map_congr (g := id) (hp.mono fun x hx => Real.sq_sqrt hx.le)).trans
    Measure.map_id

theorem transport (hp : ∀ᵐ w ∂ν, 0 < w) {p : ℝ → ℝ} (hm : Measurable p) :
    (Integrable p (squared ν) ↔ Integrable (fun w => w * p (w ^ 2)) ν) ∧
    (∫ x, p x ∂squared ν) = ∫ w, w * p (w ^ 2) ∂ν := by
  have hf : ∀ᵐ w ∂ν, ENNReal.ofReal w < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he : (fun w : ℝ => (ENNReal.ofReal w).toReal • p (w ^ 2)) =ᵐ[ν]
      fun w => w * p (w ^ 2) := by
    filter_upwards [hp] with w hw
    rw [ENNReal.toReal_ofReal hw.le, smul_eq_mul]
  rw [squared, integrable_map_measure hm.aestronglyMeasurable (by fun_prop),
    integrable_withDensity_iff_integrable_smul' (by fun_prop) hf,
    integral_map (by fun_prop) hm.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) hf]
  exact ⟨integrable_congr he, integral_congr_ae he⟩

theorem Stieltjes.spectrum (s : Stieltjes μ F B) (lo : Tendsto F (𝓝[>] 0) (𝓝 M)) :
    Dissipation.Spectrum (frequency μ) F B := by
  have hp := s.positive lo
  have hn := frequency_positive hp
  have e (t : ℝ) := transport hn (p := fun x => (x + t)⁻¹) (by fun_prop)
  simp only [squared_frequency hp, ← div_eq_mul_inv] at e
  exact ⟨hn, fun t ht => (e t).1.mp (s.integrable t ht),
    fun t ht => by rw [s.formula t ht, (e t).2]⟩

/-- Both endpoints suffice. The static slope plays no role in constructing
the spectrum or in removing a possible atom at zero. -/
theorem Subtracted.spectrum (h : Subtracted μ F a b) (hi : Tendsto F atTop (𝓝 B))
    (lo : Tendsto F (𝓝[>] 0) (𝓝 M)) :
    Dissipation.Spectrum (frequency μ) F B ∧ squared (frequency μ) = μ :=
  ⟨(h.stieltjes hi).spectrum lo, squared_frequency ((h.stieltjes hi).positive lo)⟩

/-! ## Restricting the general representation to the negative axis -/

variable {G : ℂ → ℂ}

private theorem kernel_bound {x C d : ℝ} {z : ℂ} (hd : 0 < d)
    (h : d ≤ ‖(x : ℂ) - z‖) (hc : ‖z‖ ≤ C) :
    ‖kernel z x‖ ≤ (C + (1 + C ^ 2) / d) * (1 + x ^ 2)⁻¹ := by
  have hx : (x : ℂ) - z ≠ 0 := norm_pos_iff.mp (hd.trans_le h)
  have he : (1 : ℂ) + (x : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) + x ^ 2 ≠ 0 by positivity)
  have eq : kernel z x =
      (z + (1 + z ^ 2) / ((x : ℂ) - z)) * (↑((1 + x ^ 2)⁻¹ : ℝ) : ℂ) := by
    unfold kernel subtraction
    push_cast
    field_simp
    ring
  rw [eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add hc ?_)) (by positivity)
  rw [norm_div]
  refine div_le_div₀ (by positivity) ?_ hd h
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_pow]
  gcongr

private theorem kernel_measurable (z : ℂ) : Measurable (kernel z) := by
  unfold kernel subtraction
  fun_prop

theorem Representation.integrable (h : Representation μ G a b) {z : ℂ} (hz : 0 < z.im) :
    Integrable (kernel z) μ := by
  refine (h.weighted.const_mul (‖z‖ + (1 + ‖z‖ ^ 2) / z.im)).mono'
    (kernel_measurable z).aestronglyMeasurable (ae_of_all _ fun x => kernel_bound hz ?_ le_rfl)
  simpa [abs_of_pos hz] using Complex.abs_im_le_norm ((x : ℂ) - z)

/-- Dominated convergence at each -t. The bound stays uniform up to the
real axis since x ≥ 0 keeps the denominator at least t away from zero. -/
theorem Representation.subtracted (h : Representation μ G a b)
    (hp : ∀ᵐ x ∂μ, 0 ≤ x) (tr : Trace G F) : Subtracted μ F a b := by
  have step (t : ℝ) (ht : 0 < t) :
      Integrable (fun x => (x + t)⁻¹ - subtraction x) μ ∧
      F t = a - b * t + ∫ x, (x + t)⁻¹ - subtraction x ∂μ := by
    let z (y : ℝ) := -(t : ℂ) + Complex.I * y
    let C := ‖z 0‖ + 1
    let d := C + (1 + C ^ 2) / t
    have hz : Continuous z := by unfold z; fun_prop
    have bound (y : ℝ) (hy : ‖z y‖ ≤ C) :
        ∀ᵐ x ∂μ, ‖kernel (z y) x‖ ≤ d * (1 + x ^ 2)⁻¹ := by
      filter_upwards [hp] with x hx
      refine kernel_bound ht ?_ hy
      refine le_trans ?_ (Complex.re_le_norm ((x : ℂ) - z y))
      simpa [z] using (show t ≤ x + t from le_add_of_nonneg_left hx)
    have hi := h.weighted.const_mul d
    have h0 : Integrable (kernel (z 0)) μ := hi.mono'
      (kernel_measurable _).aestronglyMeasurable
      (bound 0 (le_add_of_nonneg_right one_pos.le))
    have e : kernel (z 0) = fun x => (↑((x + t)⁻¹ - subtraction x) : ℂ) := by
      ext1 x
      simp [kernel, z]
    rw [e] at h0
    have htend : Tendsto (fun y : ℝ => ∫ x, kernel (z y) x ∂μ) (𝓝[>] 0)
        (𝓝 (∫ x, kernel (z 0) x ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence _
        (.of_forall fun y => (kernel_measurable _).aestronglyMeasurable) ?_ hi ?_
      · have he : ∀ᶠ y in 𝓝 (0 : ℝ), ‖z y‖ < C :=
          hz.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
        exact (he.filter_mono nhdsWithin_le_nhds).mono fun y hy => bound y hy.le
      · filter_upwards [hp] with x hx
        have hn : (x : ℂ) - z 0 ≠ 0 := by
          simp only [z, Complex.ofReal_zero, mul_zero, add_zero, sub_neg_eq_add]
          exact_mod_cast (show x + t ≠ 0 by positivity)
        exact (show ContinuousAt (fun y => kernel (z y) x) 0 from
          ((continuousAt_const.sub hz.continuousAt).inv₀ hn).sub continuousAt_const).continuousWithinAt
    rw [e, integral_complex_ofReal] at htend
    have hl := (Complex.continuous_re.tendsto _).comp
      (((continuous_const.add (continuous_const.mul hz) :
        Continuous (fun y => (a : ℂ) + b * z y)).continuousWithinAt
        (s := Ioi 0) (x := 0)).tendsto.add htend)
    refine ⟨?_, tendsto_nhds_unique (tr t ht) ?_⟩
    · exact h0.re
    · have he := hl.congr' (f₂ := fun y => (G (z y)).re) (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [h.formula (z y) (by simpa [z] using (show 0 < y from hy))]
        rfl)
      simpa [z, sub_eq_add_neg] using he
  exact ⟨hp, h.nonneg, fun t ht => (step t ht).1, fun t ht => (step t ht).2⟩

/-! ## Poisson inversion for measures of possibly infinite mass -/

private def poisson (ε r x : ℝ) := ε / ((x - r) ^ 2 + ε ^ 2)

private theorem poisson_mass {ε : ℝ} (he : 0 < ε) (r : ℝ) :
    Integrable (poisson ε r) ∧ (∫ x, poisson ε r x) = π := by
  have eq : (∫ t, poisson ε r (r + ε * t)) = ε⁻¹ * ∫ x, poisson ε r x := by
    rw [Measure.integral_comp_mul_left (fun y => poisson ε r (r + y)), integral_add_left_eq_self,
      abs_of_pos (inv_pos.mpr he), smul_eq_mul]
  have H : (∫ x, poisson ε r x) = π := by
    rw [← mul_inv_cancel_left₀ he.ne' (∫ x, poisson ε r x), ← eq,
      ← integral_const_mul, ← integral_univ_inv_one_add_sq]
    apply integral_congr_ae
    filter_upwards with t
    simp only [poisson, add_sub_cancel_left]
    have h1 : 0 < 1 + t ^ 2 := by positivity
    have h2 : 0 < (ε * t) ^ 2 + ε ^ 2 := by positivity
    field_simp
    ring
  refine ⟨?_, H⟩
  by_contra hn
  rw [integral_undef hn] at H
  exact pi_pos.ne H

variable {g : ℝ → ℝ}

private theorem poisson_limit (hg : Continuous g) (hk : IsCompact (tsupport g)) (r : ℝ) :
    Tendsto (fun ε => ∫ x, g x * poisson ε r x) (𝓝[>] 0) (𝓝 (g r * π)) := by
  obtain ⟨C, hC⟩ := HasCompactSupport.exists_bound_of_continuous hk hg
  let d := C + 1
  have hd : 0 < d := by unfold d; linarith [norm_nonneg (g 0), hC 0]
  have hb (x : ℝ) : ‖g x / d‖ ≤ 1 := by
    rw [norm_div, Real.norm_of_nonneg hd.le, div_le_iff₀ hd]
    unfold d
    linarith [hC x]
  have h := (Dark.poisson_limit (hg.div_const d) hb r).const_mul d
  simp only [← integral_const_mul, ← mul_assoc, mul_div_cancel₀ _ hd.ne'] at h
  exact h

private theorem weighted_sigmaFinite (hi : Integrable (fun x => (1 + x ^ 2)⁻¹) μ) :
    SigmaFinite μ := by
  have := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  have e : (μ.withDensity (fun x => ENNReal.ofReal (1 + x ^ 2)⁻¹)).withDensity
      (fun x => ENNReal.ofReal (1 + x ^ 2)) = μ := by
    rw [← withDensity_mul _ (by fun_prop) (by fun_prop)]
    have h : (fun x : ℝ => ENNReal.ofReal (1 + x ^ 2)⁻¹) *
        (fun x => ENNReal.ofReal (1 + x ^ 2)) = 1 := by
      ext x
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity)]
      simp
    rw [h, withDensity_one]
  rw [← e]
  infer_instance

private theorem test_bound (hg : Continuous g) (hk : IsCompact (tsupport g)) :
    ∃ C : ℝ, ∀ x : ℝ, (1 + 2 * x ^ 2) * ‖g x‖ ≤ C := by
  obtain ⟨D, hD⟩ := hk.exists_bound_of_continuousOn
    (show Continuous (fun x => (1 + 2 * x ^ 2) * g x) by fun_prop).continuousOn
  refine ⟨max D 0, fun x => ?_⟩
  by_cases hx : x ∈ tsupport g
  · simpa only [norm_mul, Real.norm_of_nonneg (show 0 ≤ 1 + 2 * x ^ 2 by positivity)]
      using (hD x hx).trans (le_max_left D 0)
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- The key tail estimate for Fubini and dominated convergence. Multiplying
by 1 + r² costs a bounded compactly supported test and a multiple of |g|,
because (x-r)² times the Poisson kernel is at most ε. -/
private theorem poisson_bound (hg : Continuous g) (hk : IsCompact (tsupport g))
    {C ε : ℝ} (hc : ∀ x : ℝ, (1 + 2 * x ^ 2) * ‖g x‖ ≤ C)
    (he : 0 < ε) (he' : ε ≤ 1) (r : ℝ) :
    (∫ x, ‖g x * poisson ε r x‖) ≤
      (C * π + 2 * ∫ x, ‖g x‖) * (1 + r ^ 2)⁻¹ := by
  have h1 := poisson_mass he r
  have h2 : Integrable g := hg.integrable_of_hasCompactSupport hk
  have hc' : Continuous (fun x => g x * poisson ε r x) := by
    unfold poisson
    fun_prop (disch := intro x; positivity)
  have h3 := hc'.integrable_of_hasCompactSupport (μ := volume)
    (hk.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm,
    ← integral_const_mul, ← h1.2, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h1.1.const_mul C) (h2.norm.const_mul 2)]
  apply integral_mono ((h3.norm).const_mul _) ((h1.1.const_mul C).add (h2.norm.const_mul 2))
  intro x
  have hp : 0 ≤ poisson ε r x := by unfold poisson; positivity
  have hu : (x - r) ^ 2 * poisson ε r x ≤ 1 := by
    unfold poisson
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left he' (sq_nonneg (x - r))]
  simp only [Pi.add_apply, norm_mul, Real.norm_of_nonneg hp]
  have hx : 1 + r ^ 2 ≤ (1 + 2 * x ^ 2) + 2 * (x - r) ^ 2 := by
    nlinarith [sq_nonneg (2 * x - r)]
  linarith only [mul_le_mul_of_nonneg_right hx (mul_nonneg (norm_nonneg (g x)) hp),
    mul_le_mul_of_nonneg_right (hc x) hp, mul_le_mul_of_nonneg_left hu (norm_nonneg (g x))]

/-- The same estimate works at the poles w and -w. The first conclusion
records the absolute integrability needed when subtracting their profiles. -/
private theorem poisson_inversion (hi : Integrable (fun w => (1 + w ^ 2)⁻¹) ν)
    (hg : Continuous g) (hk : IsCompact (tsupport g))
    {p : ℝ → ℝ} (hp : Continuous p) (hs : ∀ w, p w ^ 2 = w ^ 2) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable
      (Function.uncurry (fun w x => g x * poisson ε (p w) x)) (ν.prod volume)) ∧
    Tendsto (fun ε => ∫ x, ∫ w, g x * poisson ε (p w) x ∂ν)
      (𝓝[>] 0) (𝓝 ((∫ w, g (p w) ∂ν) * π)) := by
  have := weighted_sigmaFinite hi
  obtain ⟨C, hc⟩ := test_bound hg hk
  let d := C * π + 2 * ∫ x, ‖g x‖
  let K (ε w x : ℝ) := g x * poisson ε (p w) x
  have hm (ε) : StronglyMeasurable (Function.uncurry (K ε)) := by
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry K poisson
    fun_prop
  have hB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w,
      (∫ x, ‖K ε w x‖) ≤ d * (1 + w ^ 2)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε hε hε'
    intro w
    have e := poisson_bound hg hk hc hε (le_of_lt hε') (p w)
    rw [hs w] at e
    exact e
  have hK : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (Function.uncurry (K ε)) (ν.prod volume) := by
    filter_upwards [self_mem_nhdsWithin, hB] with ε hε h
    refine (integrable_prod_iff (hm ε).aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards with w
      change 0 < ε at hε
      have hcont : Continuous (K ε w) := by
        unfold K poisson
        fun_prop (disch := intro x; positivity)
      exact hcont.integrable_of_hasCompactSupport
        (hk.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left)
    · refine (hi.const_mul d).mono' (hm ε).norm.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards with w
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact h w
  refine ⟨hK, ?_⟩
  have hh : Tendsto (fun ε => ∫ w, (∫ x, K ε w x) ∂ν) (𝓝[>] 0)
      (𝓝 (∫ w, g (p w) * π ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun ε => (hm ε).integral_prod_right.aestronglyMeasurable) ?_
      (hi.const_mul d) (ae_of_all _ fun w => poisson_limit hg hk (p w))
    filter_upwards [hB] with ε h
    exact ae_of_all _ fun w => (norm_integral_le_integral_norm _).trans (h w)
  rw [integral_mul_const] at hh
  exact hh.congr' (hK.mono fun _ h => integral_integral_swap h)

private theorem test_integrable (hi : Integrable (fun w => (1 + w ^ 2)⁻¹) ν)
    (hg : Continuous g) (hk : IsCompact (tsupport g)) : Integrable g ν := by
  obtain ⟨C, hc⟩ := test_bound hg hk
  apply (hi.const_mul C).mono' hg.aestronglyMeasurable
  filter_upwards with w
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg w]) (norm_nonneg _)).trans (hc w)

theorem Representation.imag (h : Representation μ G a b) {z : ℂ} (hz : 0 < z.im) :
    (G z).im = b * z.im + ∫ x, (kernel z x).im ∂μ := by
  have e : (∫ x, (kernel z x).im ∂μ) = (∫ x, kernel z x ∂μ).im :=
    integral_im (h.integrable hz)
  rw [e, h.formula z hz]
  simp

/-- Standard inversion on test functions, with the normalization for
squared frequency. It does not require a support restriction. -/
theorem Representation.inversion (h : Representation μ G a b)
    (hg : Continuous g) (hk : IsCompact (tsupport g)) :
    let L := fun y x : ℝ => g x * (G (x + Complex.I * y)).im
    (∀ᶠ y in 𝓝[>] 0, Integrable (L y)) ∧
    Tendsto (fun y => ∫ x, L y x) (𝓝[>] 0) (𝓝 ((∫ x, g x ∂μ) * π)) := by
  have := weighted_sigmaFinite h.weighted
  obtain ⟨hi, hl⟩ := poisson_inversion h.weighted hg hk continuous_id (fun _ => rfl)
  let P (y x : ℝ) := ∫ r, g x * poisson y r x ∂μ
  let Q (y x : ℝ) := g x * (b * y)
  have he (y : ℝ) (hy : 0 < y) :
      (fun x : ℝ => g x * (G (x + Complex.I * y)).im) = Q y + P y := by
    ext1 x
    let z := (x : ℂ) + Complex.I * y
    have hz : 0 < z.im := by simpa [z]
    have e (r : ℝ) : (kernel z r).im = poisson y r x := by
      simp [kernel, z, Complex.inv_im, Complex.normSq_apply, poisson]
      ring
    change g x * (G z).im = g x * (b * y) + ∫ r, g x * poisson y r x ∂μ
    rw [h.imag hz, mul_add, ← integral_const_mul]
    simp only [e, z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
  have hq (y : ℝ) : Integrable (Q y) :=
    (hg.integrable_of_hasCompactSupport hk).mul_const _
  have hP : ∀ᶠ y in 𝓝[>] (0 : ℝ), Integrable (P y) :=
    hi.mono fun _ h' => h'.integral_prod_right
  have hQ : Tendsto (fun y => ∫ x, Q y x) (𝓝[>] 0) (𝓝 0) := by
    simp only [Q, integral_mul_const]
    simpa using (show Continuous (fun y => (∫ x, g x) * (b * y)) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  constructor
  · filter_upwards [self_mem_nhdsWithin, hP] with y hy hp
    rw [he y hy]
    exact (hq y).add hp
  · have ht := hQ.add hl
    rw [zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hP] with y hy hp
    rw [he y hy]
    exact (integral_add (hq y) hp).symm

/-- Real continuation through the negative ray excludes spectral mass
there. Continuity at those points suffices. No regularity at zero is used. -/
theorem Representation.support (h : Representation μ G a b)
    (hc : ∀ x : ℝ, x < 0 → ContinuousAt G x ∧ (G x).im = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  have vanish (g : ℝ → ℝ) (hg : Continuous g) (hk : IsCompact (tsupport g))
      (hs : tsupport g ⊆ Iio 0) : (∫ x, g x ∂μ) = 0 := by
    let f (p : ℝ × ℝ) := (G (p.2 + Complex.I * p.1)).im
    have cont (x : ℝ) (hx : x ∈ tsupport g) : ContinuousAt f (0, x) := by
      have hG := (hc x (hs hx)).1
      exact Complex.continuous_im.continuousAt.comp (ContinuousAt.comp
        (f := fun p : ℝ × ℝ => (p.2 : ℂ) + Complex.I * p.1) (by simpa using hG) (by fun_prop))
    have zero (x : ℝ) (hx : x ∈ tsupport g) : f (0, x) = 0 := by
      simp [f, (hc x (hs hx)).2]
    have hall : ({0} : Set ℝ) ×ˢ tsupport g ⊆ interior {p | ‖f p‖ < 1} := by
      rintro ⟨y, x⟩ ⟨hy, hx⟩
      change y = 0 at hy
      subst y
      exact mem_interior_iff_mem_nhds.mpr ((cont x hx).norm.eventually
        (gt_mem_nhds (by simp [zero x hx])))
    obtain ⟨U, W, ho, _, hU, hW, hUW⟩ :=
      generalized_tube_lemma isCompact_singleton hk isOpen_interior hall
    obtain ⟨hi, hl⟩ := h.inversion hg hk
    have ht : Tendsto (fun y => ∫ x, g x * f (y, x)) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence _
        (hi.mono fun _ hv => hv.aestronglyMeasurable) ?_
        ((hg.integrable_of_hasCompactSupport hk).norm) ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (hU (mem_singleton 0)))]
          with y hy
        filter_upwards with x
        change ‖g x * f (y, x)‖ ≤ ‖g x‖
        by_cases hx : x ∈ tsupport g
        · have hu : ‖f (y, x)‖ < 1 := interior_subset (hUW ⟨hy, hW hx⟩)
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) hu.le
        · simp [image_eq_zero_of_notMem_tsupport hx]
      · filter_upwards with x
        by_cases hx : x ∈ tsupport g
        · have hlim := ((cont x hx).tendsto.comp
            (show Tendsto (fun y => (y, x)) (𝓝[>] (0 : ℝ)) (𝓝 (0, x)) from
              (show Tendsto (fun y => y) (𝓝[>] (0 : ℝ)) (𝓝 0) from
                nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)).const_mul (g x)
          rw [zero x hx, mul_zero] at hlim
          exact hlim
        · simp [image_eq_zero_of_notMem_tsupport hx]
    rw [integral_zero] at ht
    exact (mul_eq_zero.mp (tendsto_nhds_unique hl ht)).resolve_right pi_ne_zero
  have null (K : Set ℝ) (hk : IsCompact K) (hs : K ⊆ Iio 0) : μ K = 0 := by
    obtain ⟨g, he, ht, hg, hn⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hk isOpen_Iio hs
    have hz := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all μ fun x => (hn x).1) (test_integrable h.weighted g.continuous ht)).mp
        (vanish g g.continuous ht hg)
    have ha : ∀ᵐ x ∂μ, x ∉ K := by
      filter_upwards [hz] with x hx hK
      exact one_ne_zero ((he hK).symm.trans hx)
    simpa [ae_iff] using ha
  have : LocallyCompactSpace (Iio (0 : ℝ)) := isOpen_Iio.locallyCompactSpace
  obtain ⟨K, hK, he⟩ := isSigmaCompact_iff_sigmaCompactSpace.mpr
    (inferInstance : SigmaCompactSpace (Iio (0 : ℝ)))
  have hz : μ (Iio 0) = 0 := by
    rw [← he]
    exact measure_iUnion_null fun n => null _ (hK n) (by rw [← he]; exact subset_iUnion K n)
  simpa [ae_iff, Iio] using hz

/-! ## The same measure gives the distributional boundary values -/

/-- The finite static endpoint also controls the first inverse moment.
This is useful at arbitrarily small positive frequencies in the inversion. -/
theorem first_of_endpoint (s : Dissipation.Spectrum ν F B)
    (lo : Tendsto F (𝓝[>] 0) (𝓝 M)) :
    Integrable (fun w => w⁻¹) ν ∧ (∫ w, w⁻¹ ∂ν) = M - B := by
  have e : (fun w : ℝ => w / w ^ 2) = fun w => w⁻¹ := by
    ext w
    by_cases hw : w = 0
    · simp [hw]
    · field_simp
  rw [← e]
  refine Dissipation.moment_of_limit s.positive (s.positive.mono fun _ hw => hw.le)
    measurable_id s.finiteKernel ((lo.sub_const B).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [s.formula t ht, add_sub_cancel_left]

private theorem split_kernel (x w : ℝ) {ε : ℝ} (he : 0 < ε) :
    2 * (w * (kernel (((x : ℂ) + Complex.I * ε) ^ 2) (w ^ 2)).im) =
      poisson ε w x - poisson ε (-w) x := by
  let z := (x : ℂ) + Complex.I * ε
  have h₁ : 0 < (x - w) ^ 2 + ε ^ 2 := by positivity
  have h₂ : 0 < (x - -w) ^ 2 + ε ^ 2 := by positivity
  have hd : Complex.normSq (↑(w ^ 2) - z ^ 2) =
      ((x - w) ^ 2 + ε ^ 2) * ((x - -w) ^ 2 + ε ^ 2) := by
    simp [z, Complex.normSq_apply, sq]
    ring
  change 2 * (w * (kernel (z ^ 2) (w ^ 2)).im) = _
  rw [kernel, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.inv_im, hd]
  simp only [poisson, z, Complex.sub_im, Complex.ofReal_im, sq, Complex.mul_im, Complex.mul_re,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.I_re, Complex.I_im]
  field_simp
  ring

variable {f : ℂ → ℂ}

private theorem Representation.profile (h : Representation μ G a b) (hb : b = 0)
    (hm : Matches G f) (hp : ∀ᵐ w ∂ν, 0 < w) (hs : squared ν = μ)
    {x ε : ℝ} (hx : 0 < x) (he : 0 < ε) :
    2 * (f (x + Complex.I * ε)).im =
      ∫ w, poisson ε w x - poisson ε (-w) x ∂ν := by
  let z := (x : ℂ) + Complex.I * ε
  have hr : 0 < z.re := by simpa [z]
  have hi : 0 < z.im := by simpa [z]
  have hz : 0 < (z ^ 2).im := by rw [sq, Complex.mul_im]; positivity
  have ht := (transport hp (p := fun u => (kernel (z ^ 2) u).im)
    (Complex.continuous_im.measurable.comp (kernel_measurable _))).2
  rw [hs] at ht
  change 2 * (f z).im = _
  rw [hm z hr hi, h.imag hz, hb, zero_mul, zero_add, ht, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun w => split_kernel x w he)

/-- The signed pair of Poisson kernels at w and -w contributes just
the positive pole when tested inside the open positive ray. -/
theorem Representation.boundary (h : Representation μ G a b)
    (hb : b = 0) (hm : Matches G f) (hp : ∀ᵐ w ∂ν, 0 < w)
    (hs : squared ν = μ) (hi : Integrable (fun w => w⁻¹) ν) :
    Dark.Boundary ν f := by
  have hw : Integrable (fun w => (1 + w ^ 2)⁻¹) ν := by
    refine hi.mono' (by fun_prop) ?_
    filter_upwards [hp] with w hpos
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ hpos (by nlinarith [sq_nonneg (w - 1)])
  have := weighted_sigmaFinite hw
  refine ⟨hp, fun g hg hk ht => ⟨test_integrable hw hg hk, ?_⟩⟩
  obtain ⟨h₁, hl₁⟩ := poisson_inversion hw hg hk (p := id) continuous_id (fun _ => rfl)
  obtain ⟨h₂, hl₂⟩ := poisson_inversion hw hg hk (p := fun w => -w) continuous_neg
    (fun w => neg_sq w)
  have hz : (∫ w, g (-w) ∂ν) = 0 := by
    rw [← integral_zero ℝ ℝ (μ := ν)]
    apply integral_congr_ae
    filter_upwards [hp] with w hw'
    exact image_eq_zero_of_notMem_tsupport (fun hx => (not_lt.mpr (neg_nonpos.mpr hw'.le)) (ht hx))
  rw [hz, zero_mul] at hl₂
  have hl := (hl₁.sub hl₂).div_const π
  simp only [id_eq, sub_zero, mul_div_cancel_right₀ _ pi_ne_zero] at hl
  refine hl.congr' ?_
  filter_upwards [h₁, h₂, self_mem_nhdsWithin] with ε ha hb' he
  have i₁ := ha.integral_prod_right
  have i₂ := hb'.integral_prod_right
  simp only [Function.uncurry, id_eq] at i₁ i₂
  rw [← integral_sub i₁ i₂, ← integral_div]
  apply integral_congr_ae
  filter_upwards [ha.prod_left_ae, hb'.prod_left_ae] with x hu hv
  simp only [Function.uncurry, id_eq] at hu hv
  rw [← integral_sub hu hv]
  by_cases hx : x ∈ tsupport g
  · have hq := h.profile hb hm hp hs (show 0 < x from ht hx) he
    simp only [← mul_sub, integral_const_mul, ← hq]
    ring
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- Starting from the usual upper half-plane representation and supplied
support, both laws use the same spectrum, including atoms. -/
theorem Representation.identify (h : Representation μ G a b)
    (hp : ∀ᵐ x ∂μ, 0 ≤ x) (tr : Trace G F) (hm : Matches G f)
    (hi : Tendsto F atTop (𝓝 B)) (lo : Tendsto F (𝓝[>] 0) (𝓝 M)) :
    Dissipation.Spectrum (frequency μ) F B ∧ Dark.Boundary (frequency μ) f ∧
      squared (frequency μ) = μ := by
  have sub := h.subtracted hp tr
  obtain ⟨s, hs⟩ := sub.spectrum hi lo
  exact ⟨s, h.boundary (sub.slope_zero hi) hm s.positive hs (first_of_endpoint s lo).1, hs⟩

theorem Continuation.trace (hc : Continuation G F) : Trace G F := by
  intro t ht
  have hz : Tendsto (fun y : ℝ => - (t : ℂ) + Complex.I * y) (𝓝[>] 0) (𝓝 (-↑t)) := by
    simpa using (show Continuous (fun y : ℝ => - (t : ℂ) + Complex.I * y) by fun_prop).continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  have he := (Complex.continuous_re.tendsto _).comp ((hc t ht).1.tendsto.comp hz)
  rw [(hc t ht).2, Complex.ofReal_re] at he
  exact he

theorem Continuation.support (hc : Continuation G F) (h : Representation μ G a b) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  apply h.support
  intro x hx
  obtain ⟨h₁, h₂⟩ := hc (-x) (neg_pos.mpr hx)
  simp only [Complex.ofReal_neg, neg_neg] at h₁ h₂
  exact ⟨h₁, by rw [h₂, Complex.ofReal_im]⟩

/-- A form with no separate support or inversion assumptions. -/
theorem Representation.of_continuation (h : Representation μ G a b)
    (hc : Continuation G F) (hm : Matches G f)
    (hi : Tendsto F atTop (𝓝 B)) (lo : Tendsto F (𝓝[>] 0) (𝓝 M)) :
    Dissipation.Spectrum (frequency μ) F B ∧ Dark.Boundary (frequency μ) f ∧
      squared (frequency μ) = μ :=
  h.identify (hc.support h) hc.trace hm hi lo

/-! ## The actual response and its branch -/

section Operators

open ContinuousLinearMap Master
open scoped InnerProductSpace

variable {E H V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

variable {ρ grav : ℝ} {L : ℂ → E →L[ℂ] E} {ψ : E}

omit [CompleteSpace E] in
theorem physical_matches (M ρ g : ℝ) (L : ℂ → E →L[ℂ] E) (ψ : E) :
    Matches (physical M ρ g L ψ) (Dark.frequency M ρ g L ψ) := by
  intro w _ hi
  have hr : 0 < (Dark.laplace w).re := by simpa [Dark.laplace]
  have he : Complex.sqrt (-(w ^ 2)) = Dark.laplace w := by
    rw [← Dark.laplace_sq, Complex.sqrt, Complex.sq_cpow_two_inv hr]
  rw [physical, he, Dark.frequency]

private theorem physical_regular (M ρ : ℝ) (hg : 0 < grav) (ψ : E) {u : ℝ} (hu : 0 < u)
    (hc : ContinuousAt L u) (hp : (L u).IsPositive) :
    ContinuousAt (Dissipation.mass M ρ grav L ψ) (u : ℂ) ∧
      (Dissipation.mass M ρ grav L ψ u).im = 0 := by
  let A := Dissipation.shifted L grav
  have hq : IsUnit (A u) := by
    unfold A Dissipation.shifted
    rw [← Complex.ofReal_pow, ← Complex.ofReal_div]
    exact resolvent_unit hp (Complex.ofReal_mem_slitPlane.mpr (by positivity))
  constructor
  · have hA : ContinuousAt A (u : ℂ) := by
      unfold A Dissipation.shifted
      exact continuousAt_const.add (((continuousAt_id.pow 2).div_const _).smul hc)
    have hinv : ContinuousAt Ring.inverse (A u) :=
      (analyticAt_inverse (𝕜 := ℂ) hq.unit).continuousAt
    have hy : ContinuousAt (Dissipation.response L grav ψ) (u : ℂ) :=
      (ContinuousLinearMap.apply ℂ E ψ).continuous.continuousAt.comp (hinv.comp hA)
    unfold Dissipation.mass
    exact continuousAt_const.sub ((continuousAt_const.mul
      ((continuousAt_id.pow 2).div_const _)).mul (continuousAt_const.inner hy))
  · let y := Ring.inverse (A u) ψ
    have hy : y + ((u : ℂ) ^ 2 / grav) • L u y = ψ :=
      congrArg (fun T : E →L[ℂ] E => T ψ) (Ring.mul_inverse_cancel _ hq)
    obtain ⟨d, _, hd⟩ := positive_pair hp y
    have hr : ⟪ψ, y⟫_ℂ = ↑(‖y‖ ^ 2 + (u ^ 2 / grav) * d) := by
      rw [← hy, inner_add_left, inner_smul_left, hp.inner_left_eq_inner_right, hd, self_pair]
      simp
    change ((M : ℂ) - (ρ : ℂ) * ((u : ℂ) ^ 2 / grav) * ⟪ψ, y⟫_ℂ).im = 0
    rw [hr, ← Complex.ofReal_pow, ← Complex.ofReal_div, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_im]

/-- Positivity and continuity on the positive Laplace axis provide real
continuation. No Fredholm assumption on the frequency axis is needed. -/
theorem physical_continuation (M ρ : ℝ) (hg : 0 < grav) (ψ : E)
    (h : ∀ u : ℝ, 0 < u → ContinuousAt L u ∧ (L u).IsPositive) :
    Continuation (physical M ρ grav L ψ)
      (fun t => (Dissipation.mass M ρ grav L ψ (Real.sqrt t)).re) := by
  intro t ht
  have hu := Real.sqrt_pos.mpr ht
  have hL := h _ hu
  obtain ⟨hc, hi⟩ := physical_regular M ρ hg ψ hu hL.1 hL.2
  have hs : Complex.sqrt (- -(t : ℂ)) = Real.sqrt t := by
    rw [neg_neg, show (t : ℂ) = (↑(Real.sqrt t) : ℂ) ^ 2 by
      rw [← Complex.ofReal_pow, Real.sq_sqrt ht.le]]
    exact Complex.sq_cpow_two_inv (by simpa using hu)
  constructor
  · have hsq : ContinuousAt (fun z : ℂ => Complex.sqrt (-z)) (-↑t) :=
      (Complex.continuousAt_sqrt (z := - -(t : ℂ)) (.inl (by simpa using ht.le))).comp
        continuousAt_id.neg
    exact hc.comp_of_eq hsq hs
  · rw [physical, hs]
    exact Complex.ext rfl (by rw [hi, Complex.ofReal_im])

variable (K : H →L[ℂ] H) (C : V →L[ℂ] H) (T : V →L[ℂ] E) (S : H →L[ℂ] H)

theorem scaled_continuation (hK : K.IsPositive) (hT : Function.Injective T)
    (M ρ : ℝ) (hg : 0 < grav) {α : ℝ} (ha : 0 < α) (ψ : E) :
    Continuation (physical M ρ grav (Response.surface (Response.scaled K α) C T) ψ)
      (Response.axis (Response.scaled K α) C T M ρ grav ψ) := by
  apply physical_continuation M ρ hg ψ
  intro u hu
  have hv := div_pos hu ha
  have hz := Complex.ofReal_mem_slitPlane.mpr hv
  have he : Response.surface (Response.scaled K α) C T =
      fun s => Response.surface K C T (s / α) := funext (Response.surface_scale K C T α)
  rw [he]
  constructor
  · exact (Response.surface_at_regular K C T hK hz).continuousAt.comp_of_eq
      (continuousAt_id.div_const (α : ℂ)) (Complex.ofReal_div _ _).symm
  · dsimp only
    rw [← Complex.ofReal_div]
    obtain ⟨P, _, _, e, _⟩ := Response.factor T hT
      (Response.material_positive K C hK hv) (material_unit K C hK hz) 0
    rw [Response.surface, ← e]
    exact compliance_pos P

private theorem high_of_square (hi : Tendsto (fun s : ℝ => F (s ^ 2)) atTop (𝓝 B)) :
    Tendsto F atTop (𝓝 B) := by
  refine (hi.comp Real.tendsto_sqrt_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply, Real.sq_sqrt hx]

variable {v : V} {α : ℝ}

/-- At every positive scaling, the normalized operator gives both endpoints
and the continuation. Only general upper half-plane data are supplied. -/
theorem scaled_response (hK : K.IsPositive) (hT : Function.Injective T)
    (hS : IsSelfAdjoint S) (hsq : S ∘L S = K) (hg : 0 < grav) (ha : 0 < α)
    (h : Representation μ
      (physical M ρ grav (Response.surface (Response.scaled K α) C T) (T v)) a b) :
    Dissipation.Spectrum (frequency μ)
      (Response.axis (Response.scaled K α) C T M ρ grav (T v))
      (M - ρ * (‖v‖ ^ 2 + energy S (C v))) ∧
    Dark.Boundary (frequency μ)
      (Dark.frequency M ρ grav (Response.surface (Response.scaled K α) C T) (T v)) ∧
    squared (frequency μ) = μ :=
  h.of_continuation (scaled_continuation K C T hK hT M ρ hg ha (T v))
    (physical_matches _ _ _ _ _)
    (high_of_square (Response.high_limit K C T S hK hT hS hsq M ρ hg ha v))
    (Response.slope _ _ _ _ _ _ _).endpoint

/-- The rigid limit follows directly from the master flux for the trace.
There is no uniform lower bound on its singular values in the hypotheses. -/
theorem rigid_high (M ρ : ℝ) (hg : 0 < grav) (v : V) :
    Tendsto (Response.rigid T M ρ grav (T v)) atTop (𝓝 (M - ρ * energy T v)) := by
  have ht : Tendsto (fun t : ℝ => t / grav) atTop atTop := by
    simpa only [div_eq_mul_inv, id_eq] using tendsto_id.atTop_mul_const (inv_pos.mpr hg)
  have hl := (Complex.continuous_re.tendsto _).comp ((response_limit T v).comp ht)
  rw [Complex.ofReal_re] at hl
  refine (tendsto_const_nhds.sub (hl.const_mul ρ)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht'
  unfold Response.rigid Dissipation.mass Dissipation.response Dissipation.shifted flux Master.resolvent
  simp only [Function.comp_apply, ← Complex.ofReal_pow, Real.sq_sqrt ht', ← Complex.ofReal_div,
    inner_smul_right, mul_assoc, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero]

theorem rigid_response (hg : 0 < grav)
    (h : Representation μ (physical M ρ grav (fun _ => compliance T) (T v)) a b) :
    Dissipation.Spectrum (frequency μ) (Response.rigid T M ρ grav (T v))
      (M - ρ * energy T v) ∧
    Dark.Boundary (frequency μ) (Dark.frequency M ρ grav (fun _ => compliance T) (T v)) ∧
    squared (frequency μ) = μ := by
  have hc := physical_continuation M ρ hg (T v) (L := fun _ => compliance T)
    (fun _ _ => ⟨continuousAt_const, compliance_pos T⟩)
  have hl : Dissipation.StaticSlope (Response.rigid T M ρ grav (T v)) M (ρ * ‖T v‖ ^ 2 / grav) :=
    Dissipation.mass_slope (L := fun _ => compliance T) analyticAt_const
      grav M ρ (T v) (.of_forall fun _ => rfl)
  exact h.of_continuation hc (physical_matches _ _ _ _ _) (rigid_high T M ρ hg v) hl.endpoint

/-- Simultaneous inputs to the fixed-cutoff and migrating-spectrum results.
The Herglotz constants and measures may depend arbitrarily on the scale. -/
theorem scaled_family (hK : K.IsPositive) (hT : Function.Injective T)
    (hS : IsSelfAdjoint S) (hsq : S ∘L S = K) (hg : 0 < grav)
    {P : ℝ → Measure ℝ}
    (h : ∀ α : ℝ, 0 < α → ∃ a b, Representation (P α)
      (physical M ρ grav (Response.surface (Response.scaled K α) C T) (T v)) a b) :
    Dissipation.DarcyFamily (fun α => frequency (P α))
      (fun α => Response.axis (Response.scaled K α) C T M ρ grav (T v))
      (M - ρ * (‖v‖ ^ 2 + energy S (C v))) M (ρ * ‖T v‖ ^ 2 / grav) ∧
    ∀ α : ℝ, 0 < α → Dark.Boundary (frequency (P α))
      (Dark.frequency M ρ grav (Response.surface (Response.scaled K α) C T) (T v)) ∧
        squared (frequency (P α)) = P α := by
  have e (α : ℝ) (ha : 0 < α) :=
    scaled_response K C T S hK hT hS hsq hg ha (h α ha).choose_spec.choose_spec
  exact ⟨Response.family K C T (fun α ha => (e α ha).1), fun α ha => (e α ha).2⟩

/-! ## Connection with the interior passivity theorem -/

private theorem laplace_sq (z : ℂ) : Complex.sqrt (-z) ^ 2 = -z :=
  Complex.cpow_ofNat_inv_pow _ 2

private theorem branch_re {z : ℂ} (hz : 0 < z.im) :
    0 < (Complex.I * Complex.sqrt (-z)).re := by
  have hn : 0 ≤ (Complex.sqrt (-z)).re := by
    rw [Complex.sqrt, Complex.cpow_inv_two_re]
    exact Real.sqrt_nonneg _
  have he := congrArg Complex.im (laplace_sq z)
  rw [sq, Complex.mul_im, Complex.neg_im] at he
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    neg_pos]
  by_contra! hp
  linarith [mul_nonneg hn hp]

omit [CompleteSpace E] in
/-- The inverse-pencil expression used for interior passivity is the
same mass as the Laplace regularization on the physical branch. -/
theorem physical_eq_interior (M ρ : ℝ) (hg : 0 < grav) {z : ℂ} (hz : 0 < z.im)
    (hu : IsUnit (Dissipation.pencil (fun t => L (Complex.sqrt (-t))) grav z)) :
    physical M ρ grav L ψ z =
      Dissipation.interiorMass M ρ grav (fun t => L (Complex.sqrt (-t))) ψ z := by
  let s := Complex.sqrt (-z)
  have hs : s ≠ 0 := by
    intro h
    have he : s ^ 2 = -z := laplace_sq z
    rw [h, zero_pow (by decide : 2 ≠ 0)] at he
    exact hz.ne' (by simpa using congrArg Complex.im he)
  have he : Dissipation.pencil (fun t => L (Complex.sqrt (-t))) grav z =
      L s + ((grav : ℂ) / s ^ 2) • (1 : E →L[ℂ] E) := by
    unfold Dissipation.pencil s
    rw [laplace_sq, div_neg, neg_smul, sub_eq_add_neg]
  rw [he] at hu
  have hq : IsUnit (Dissipation.shifted L grav s) := by
    let c := s ^ 2 / (grav : ℂ)
    have hn : (grav : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
    have hc : c ≠ 0 := div_ne_zero (pow_ne_zero _ hs) hn
    have e : Dissipation.shifted L grav s =
        c • (L s + ((grav : ℂ) / s ^ 2) • (1 : E →L[ℂ] E)) := by
      rw [smul_add, smul_smul, show c * ((grav : ℂ) / s ^ 2) = 1 by unfold c; field_simp,
        one_smul, add_comm]
      rfl
    rw [e]
    exact IsUnit.smul (Units.mk0 c hc) hu
  rw [Dissipation.interiorMass, he]
  exact Dissipation.mass_eq_resolvent M ρ ψ hs hg hq hu

/-- Passivity of the precise function to which the general representation
theorem is applied. The scalar spectral data here belong to K alone. -/
theorem physical_herglotz (hK : K.IsPositive) (hS : IsSelfAdjoint S) (hsq : S ∘L S = K)
    (spec : ∀ y : V, ∃ η, ScalarMeasure K (S (C y)) η)
    (hψ : ψ ≠ 0) (M : ℝ) (hρ : 0 < ρ) (hg : 0 < grav) :
    ∀ z : ℂ, 0 < z.im →
      AnalyticAt ℂ (physical M ρ grav (Response.surface K C T) ψ) z ∧
      0 < (physical M ρ grav (Response.surface K C T) ψ z).im := by
  let ω (z : ℂ) := Complex.I * Complex.sqrt (-z)
  let A (z : ℂ) := Response.surface K C T (Complex.sqrt (-z))
  have e : (fun t => Response.surface K C T (-Complex.I * ω t)) = A := by
    ext1 t
    simp [ω, A, ← mul_assoc]
  have interior (z : ℂ) (hz : 0 < z.im) :
      IsUnit (Dissipation.pencil A grav z) ∧
      AnalyticAt ℂ (Dissipation.interiorMass M ρ grav A ψ) z ∧
      0 < (Dissipation.interiorMass M ρ grav A ψ z).im := by
    have hs : -z ∈ Complex.slitPlane := .inr (by simpa using hz.ne')
    have hw : AnalyticAt ℂ ω z := analyticAt_const.mul
      ((Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds hs)).comp
        analyticAt_id.neg)
    rw [← e]
    exact Response.interior K C T S hK hS hsq spec hw (branch_re hz) hz hψ M hρ hg
  have eq (z : ℂ) (hz : 0 < z.im) : Dissipation.interiorMass M ρ grav A ψ z =
      physical M ρ grav (Response.surface K C T) ψ z :=
    (physical_eq_interior M ρ hg hz (interior z hz).1).symm
  intro z hz
  refine ⟨(interior z hz).2.1.congr ?_, by rw [← eq z hz]; exact (interior z hz).2.2⟩
  filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with t ht
  exact eq t ht

/-- The unscaled response uses the same measure in the representation
and in the distributional boundary limit. -/
theorem response (hK : K.IsPositive) (hT : Function.Injective T)
    (hS : IsSelfAdjoint S) (hsq : S ∘L S = K) (hg : 0 < grav)
    (h : Representation μ (physical M ρ grav (Response.surface K C T) (T v)) a b) :
    Dissipation.Spectrum (frequency μ) (Response.axis K C T M ρ grav (T v))
      (M - ρ * (‖v‖ ^ 2 + energy S (C v))) ∧
    Dark.Boundary (frequency μ) (Dark.frequency M ρ grav (Response.surface K C T) (T v)) ∧
    squared (frequency μ) = μ := by
  have h' : Representation μ
      (physical M ρ grav (Response.surface (Response.scaled K 1) C T) (T v)) a b := by
    simpa [Response.scaled] using h
  simpa [Response.scaled] using scaled_response K C T S hK hT hS hsq hg one_pos h'

/-- Law 5.2 conditional on the classical general representation theorem
and the scalar spectral theorem for the material. Neither external input
mentions a frequency measure, negative-axis formula, or boundary value. -/
theorem exists_spectrum
    (standard : ∀ G : ℂ → ℂ, (∀ z : ℂ, 0 < z.im → AnalyticAt ℂ G z ∧ 0 < (G z).im) →
      ∃ (η : Measure ℝ) (a b : ℝ), Representation η G a b)
    (hK : K.IsPositive) (hT : Function.Injective T)
    (hS : IsSelfAdjoint S) (hsq : S ∘L S = K)
    (spec : ∀ y : V, ∃ η, ScalarMeasure K (S (C y)) η)
    (hv : T v ≠ 0) (M : ℝ) (hρ : 0 < ρ) (hg : 0 < grav) :
    ∃ μ : Measure ℝ,
      Dissipation.Spectrum (frequency μ) (Response.axis K C T M ρ grav (T v))
        (M - ρ * (‖v‖ ^ 2 + energy S (C v))) ∧
      Dark.Boundary (frequency μ) (Dark.frequency M ρ grav (Response.surface K C T) (T v)) ∧
      squared (frequency μ) = μ ∧
      (∫ w, w⁻¹ ∂frequency μ) = ρ * (‖v‖ ^ 2 + energy S (C v)) ∧
      (∫ w, (w ^ 3)⁻¹ ∂frequency μ) = ρ * ‖T v‖ ^ 2 / grav := by
  obtain ⟨μ, a, b, h⟩ := standard _ (physical_herglotz K C T S hK hS hsq spec hv M hρ hg)
  obtain ⟨sp, bd, he⟩ := response K C T S hK hT hS hsq hg h
  have hl := Response.slope K C T M ρ grav (T v)
  exact ⟨μ, sp, bd, he, (sp.first hl).2.trans (sub_sub_cancel _ _), (sp.third hl).2⟩

/-- Law 5.3 at a fixed cutoff, with the rigid and scaled measures both
constructed from general subtracted data. -/
theorem fixed_cutoff (hK : K.IsPositive) (hT : Function.Injective T)
    (hS : IsSelfAdjoint S) (hsq : S ∘L S = K) (hg : 0 < grav)
    {P : ℝ → Measure ℝ}
    (h : ∀ α : ℝ, 0 < α → ∃ a b, Representation (P α)
      (physical M ρ grav (Response.surface (Response.scaled K α) C T) (T v)) a b)
    (hr : Representation μ (physical M ρ grav (fun _ => compliance T) (T v)) a b)
    {c : ℝ} (hc : 0 < c) :
    limsup (fun α => ∫ w in Iic c, w⁻¹ ∂frequency (P α)) atTop ≤
      (∫ w in Iic c, w⁻¹ ∂frequency μ) ∧
    (∫ w in Iic c, w⁻¹ ∂frequency μ) ≤ ρ * ‖v‖ ^ 2 := by
  have hf := (scaled_family K C T S hK hT hS hsq hg h).1
  have hs := (rigid_response T hg hr).1
  have eq : energy T v = ‖v‖ ^ 2 := by
    have hk : T.ker = ⊥ := LinearMap.ker_eq_bot.mpr hT
    rw [energy, (harmonic_fixed T).mpr (by simp [hk])]
  have hl : Dissipation.StaticSlope (Response.rigid T M ρ grav (T v)) M (ρ * ‖T v‖ ^ 2 / grav) :=
    Dissipation.mass_slope (L := fun _ => compliance T) analyticAt_const
      grav M ρ (T v) (.of_forall fun _ => rfl)
  simpa only [sub_sub_cancel, eq] using
    hf.fixed_cutoff hs hl (Response.rigid_axis_limit K C T M ρ hg (T v)) hc

end Operators

/-! ## Uniqueness on the open frequency ray -/

/-- If another argument supplies the boundary measure independently, it
must agree even on singular sets. Cutoffs make the compared measures finite
without any assumption about total mass or local finiteness at zero. -/
theorem boundary_unique (h : Dark.Boundary μ f) (k : Dark.Boundary ν f) : μ = ν := by
  have compact (K : Set ℝ) (hk : IsCompact K) (hs : K ⊆ Ioi 0) :
      μ.restrict K = ν.restrict K := by
    obtain ⟨g, he, ht, hg, hn⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hk isOpen_Ioi hs
    have := isFiniteMeasure_withDensity_ofReal
      (h.test g g.continuous ht hg).1.hasFiniteIntegral
    have := isFiniteMeasure_withDensity_ofReal
      (k.test g g.continuous ht hg).1.hasFiniteIntegral
    let d := fun x => ENNReal.ofReal (g x)
    have eq : μ.withDensity d = ν.withDensity d := by
      apply ext_of_forall_integral_eq_of_IsFiniteMeasure
      intro p
      have hgp : tsupport (fun x => g x * p x) ⊆ tsupport g := tsupport_mul_subset_left
      have hc := g.continuous.mul p.continuous
      have hkp := ht.of_isClosed_subset (isClosed_tsupport _) hgp
      have hsp := hgp.trans hg
      unfold d
      rw [integral_withDensity_eq_integral_toReal_smul g.continuous.measurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
        integral_withDensity_eq_integral_toReal_smul g.continuous.measurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (hn _).1, smul_eq_mul]
      exact tendsto_nhds_unique (h.test _ hc hkp hsp).2 (k.test _ hc hkp hsp).2
    have restrict (σ : Measure ℝ) : (σ.withDensity d).restrict K = σ.restrict K := by
      have ha : d =ᵐ[σ.restrict K] 1 := by
        filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
        simp [d, he hx]
      rw [restrict_withDensity hk.measurableSet, withDensity_congr_ae ha, withDensity_one]
    exact (restrict μ).symm.trans (eq ▸ restrict ν)
  have : LocallyCompactSpace (Ioi (0 : ℝ)) := isOpen_Ioi.locallyCompactSpace
  obtain ⟨K, hK, he⟩ := isSigmaCompact_iff_sigmaCompactSpace.mpr
    (inferInstance : SigmaCompactSpace (Ioi (0 : ℝ)))
  have ep : μ.restrict (Ioi 0) = μ := Measure.restrict_eq_self_of_ae_mem h.positive
  have en : ν.restrict (Ioi 0) = ν := Measure.restrict_eq_self_of_ae_mem k.positive
  refine ep.symm.trans (Eq.trans ?_ en)
  rw [← he, Measure.restrict_iUnion_congr]
  exact fun n => compact _ (hK n) (by rw [← he]; exact subset_iUnion K n)

/-- A pre-existing boundary measure (for example in a dark-mode argument)
can be used verbatim in the sum rules. -/
theorem Representation.spectrum_of_boundary (h : Representation μ G a b)
    (hc : Continuation G F) (hm : Matches G f) (hi : Tendsto F atTop (𝓝 B))
    (lo : Tendsto F (𝓝[>] 0) (𝓝 M)) (bd : Dark.Boundary ν f) :
    ν = frequency μ ∧ Dissipation.Spectrum ν F B ∧ squared ν = μ := by
  obtain ⟨s, k, e⟩ := h.of_continuation hc hm hi lo
  rw [boundary_unique bd k]
  exact ⟨rfl, s, e⟩

/-- Point-mass normalization in the original variable. This equality is
in extended nonnegative reals and needs no finiteness assumption. -/
theorem squared_atom (hp : ∀ᵐ w ∂ν, 0 < w) {r : ℝ} (hr : 0 < r) :
    squared ν {r ^ 2} = ENNReal.ofReal r * ν {r} := by
  let σ := ν.withDensity (fun w => ENNReal.ofReal w)
  have he : (fun w : ℝ => w ^ 2) ⁻¹' {r ^ 2} =ᵐ[σ] ({r} : Set ℝ) := by
    filter_upwards [(withDensity_absolutelyContinuous ν (fun w => ENNReal.ofReal w)).ae_le hp]
      with w hw
    exact sq_eq_sq₀ hw.le hr.le
  rw [squared, Measure.map_apply (by fun_prop) (measurableSet_singleton _),
    measure_congr he, withDensity_apply _ (measurableSet_singleton _), lintegral_singleton]

end Sloshing.Herglotz
