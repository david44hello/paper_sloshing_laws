-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Definitions

@[expose] public section

noncomputable section
namespace Sloshing.Master

open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace ComplexConjugate NNReal

variable {E H F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-!
## Minimum Dirichlet energy

A datum in the trace range is specified by any representative. This avoids
a surjectivity assumption onto the ambient boundary space. With the jump
map in place of the trace, the same construction gives the jump form.
Inner products here are linear in the second slot.
-/

section Traces
variable (T : E →L[ℂ] H)
section
omit [CompleteSpace H]

theorem harmonic_eq (x : E) : harmonic T x = x - T.ker.starProjection x :=
  T.ker.starProjection_orthogonal_val x

theorem harmonic_mem (x : E) : harmonic T x ∈ T.kerᗮ :=
  T.kerᗮ.starProjection_apply_mem x

theorem harmonic_fixed {x : E} : harmonic T x = x ↔ x ∈ T.kerᗮ :=
  Submodule.starProjection_eq_self_iff

@[simp] theorem trace_harmonic (x : E) : T (harmonic T x) = T x := by
  have h : T (T.ker.starProjection x) = 0 := T.ker.starProjection_apply_mem x
  rw [harmonic_eq, map_sub, h, sub_zero]

/-- Traces agree exactly when the harmonic parts agree. -/
theorem harmonic_eq_iff {x y : E} : harmonic T x = harmonic T y ↔ T x = T y := by
  refine ⟨fun h => by simpa using congrArg T h, fun h => ?_⟩
  rw [← sub_eq_zero, ← map_sub, harmonic_eq, sub_eq_zero, eq_comm,
    Submodule.starProjection_eq_self_iff]
  change T (x - y) = 0
  rw [map_sub, h, sub_self]

theorem orthogonal_split (x : E) :
    IsCompl T.ker T.kerᗮ ∧ x = T.ker.starProjection x + harmonic T x ∧
    ⟪T.ker.starProjection x, harmonic T x⟫_ℂ = 0 ∧
    ‖x‖ ^ 2 = ‖T.ker.starProjection x‖ ^ 2 + ‖harmonic T x‖ ^ 2 := by
  have h : x = T.ker.starProjection x + harmonic T x := by rw [harmonic_eq, add_sub_cancel]
  have ho := harmonic_mem T x _ (T.ker.starProjection_apply_mem x)
  exact ⟨T.ker.isCompl_orthogonal, h, ho, (congrArg (fun v => ‖v‖ ^ 2) h).trans
    (by simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho)⟩

theorem energy_min {x y : E} (h : T x = T y) : energy T x ≤ ‖y‖ ^ 2 := by
  rw [energy, (harmonic_eq_iff T).mpr h]
  linarith [(orthogonal_split T y).2.2.2, sq_nonneg ‖T.ker.starProjection y‖]

theorem energy_lt_iff (x : E) :
    energy T x < ‖x‖ ^ 2 ↔ ∃ w, T w = 0 ∧ ⟪w, x⟫_ℂ ≠ 0 := by
  have he : energy T x = ‖x‖ ^ 2 ↔ x ∈ T.kerᗮ := by
    rw [← harmonic_fixed, harmonic_eq T x, sub_eq_self]
    unfold energy
    constructor
    · intro h
      have h0 : ‖T.ker.starProjection x‖ ^ 2 = 0 := by
        linarith [(orthogonal_split T x).2.2.2]
      simpa using h0
    · intro h
      rw [harmonic_eq, h, sub_zero]
  rw [lt_iff_le_and_ne, and_iff_right (energy_min T rfl), Ne, he,
    Submodule.mem_orthogonal]
  simp only [not_forall, exists_prop]
  rfl

theorem trace_coercivity (x : E) : ‖T x‖ ^ 2 ≤ ‖T‖ ^ 2 * energy T x := by
  have h := T.le_opNorm (harmonic T x)
  rw [trace_harmonic] at h
  rw [energy, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h _

end

theorem compliance_pos : (compliance T).IsPositive :=
  isPositive_self_comp_adjoint T

theorem compliance_compact (hc : IsCompactOperator T) : IsCompactOperator (compliance T) :=
  hc.comp_clm (adjoint T)

theorem compliance_inner (q : H) :
    ⟪q, compliance T q⟫_ℂ = (‖adjoint T q‖ : ℂ) ^ 2 := by
  rw [compliance, comp_apply, ← adjoint_inner_left, inner_self_eq_norm_sq_to_K]
  simp

theorem compliance_strict (hd : T.range.topologicalClosure = ⊤) {q : H} (hq : q ≠ 0) :
    0 < (⟪q, compliance T q⟫_ℂ).re := by
  have hker := Submodule.topologicalClosure_eq_top_iff.mp hd
  rw [T.orthogonal_range, LinearMap.ker_eq_bot] at hker
  have hn : adjoint T q ≠ 0 := fun e => hq (hker (e.trans (map_zero _).symm))
  rw [compliance_inner, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact sq_pos_of_pos (norm_pos_iff.mpr hn)

/-- Weak flux data determine the unique minimum-energy extension. -/
theorem flux_representation (q : H) :
    harmonic T (adjoint T q) = adjoint T q ∧
    (∀ w : E, ⟪w, adjoint T q⟫_ℂ = ⟪T w, q⟫_ℂ) ∧
    energy T (adjoint T q) = (⟪q, compliance T q⟫_ℂ).re := by
  have h : harmonic T (adjoint T q) = adjoint T q := by
    apply (harmonic_fixed T).mpr
    intro w hw
    rw [adjoint_inner_right, show T w = 0 from hw, inner_zero_left]
  refine ⟨h, fun w => adjoint_inner_right _ _ _, ?_⟩
  rw [energy, h, compliance_inner, ← Complex.ofReal_pow, Complex.ofReal_re]

end Traces

/-! ## Resolvent and weak transmission in resistance-normalized variables -/

section Resolvent
variable {K L : H →L[ℂ] H} {s : ℂ}

/-- A separating real functional for the rays through 1 and through s. -/
theorem sector (hs : s ∈ Complex.slitPlane) :
    ∃ p : ℂ, p.re = 1 ∧ 0 < (p * s).re := by
  rcases Complex.mem_slitPlane_iff.mp hs with h | h
  · exact ⟨1, rfl, by simpa⟩
  · refine ⟨⟨1, (s.re - 1) / s.im⟩, rfl, ?_⟩
    rw [Complex.mul_re]
    change 0 < 1 * s.re - (s.re - 1) / s.im * s.im
    rw [div_mul_cancel₀ _ h]
    linarith

/-- Rotated coercivity suffices for a bounded two-sided inverse. -/
theorem unit_of_sector (A : H →L[ℂ] H) (p : ℂ) (hp : p.re = 1)
    (h : ∀ v, ‖v‖ ^ 2 ≤ (p * ⟪v, A v⟫_ℂ).re) : IsUnit A := by
  have hn : 0 < ‖p‖ := by linarith [Complex.re_le_norm p]
  apply A.isUnit_of_forall_le_norm_inner_map (c := ⟨‖p‖⁻¹, by positivity⟩)
    (show 0 < ‖p‖⁻¹ by positivity)
  intro v
  have he := (h v).trans (Complex.re_le_norm _)
  rw [norm_mul] at he
  rw [norm_inner_symm]
  change ‖v‖ ^ 2 * ‖p‖⁻¹ ≤ _
  rwa [← div_eq_mul_inv, div_le_iff₀ hn, mul_comm _ ‖p‖]

omit [CompleteSpace H] in
theorem positive_pair (hK : K.IsPositive) (v : H) :
    ∃ a : ℝ, 0 ≤ a ∧ ⟪v, K v⟫_ℂ = a := by
  rw [← hK.inner_left_eq_inner_right]
  obtain ⟨he, hn⟩ := (isPositive_iff_complex K).mp hK v
  exact ⟨_, hn, he.symm⟩

omit [CompleteSpace H] in
theorem self_pair (v : H) : ⟪v, v⟫_ℂ = (↑(‖v‖ ^ 2) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]
  simp

theorem resolvent_unit (hK : K.IsPositive) (hs : s ∈ Complex.slitPlane) :
    IsUnit (1 + s • K) := by
  obtain ⟨p, hp, hps⟩ := sector hs
  apply unit_of_sector _ p hp
  intro v
  obtain ⟨a, ha, he⟩ := positive_pair hK v
  change ‖v‖ ^ 2 ≤ (p * ⟪v, v + s • K v⟫_ℂ).re
  rw [inner_add_right, self_pair, inner_smul_right, he, mul_add, ← mul_assoc,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re (p * s), Complex.ofReal_re, Complex.ofReal_im, hp]
  linarith [mul_nonneg hps.le ha]

theorem resolvent_analytic (hu : IsUnit (1 + s • K)) :
    AnalyticAt ℂ (resolvent K) s := by
  have h : AnalyticAt ℂ (fun z : ℂ => 1 + z • K) s :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  exact (analyticAt_inverse (𝕜 := ℂ) hu.unit).comp_of_eq h rfl

omit [CompleteSpace H] in
theorem resolvent_eq (hu : IsUnit (1 + s • K)) (x : H) :
    resolvent K s x + s • K (resolvent K s x) = x :=
  congrArg (fun A : H →L[ℂ] H => A x) (Ring.mul_inverse_cancel _ hu)

omit [CompleteSpace H] in
theorem flux_eq (hu : IsUnit (1 + s • K)) (x : H) :
    flux K s x + s • K (flux K s x) = s • x := by
  simp only [flux, map_smul, ← smul_add, resolvent_eq hu x]

theorem flux_analytic (hu : IsUnit (1 + s • K)) (x : H) :
    AnalyticAt ℂ (fun z => flux K z x) s := by
  have h : AnalyticAt ℂ (fun z => resolvent K z x) s :=
    ((ContinuousLinearMap.apply ℂ H x).analyticAt _).comp (resolvent_analytic hu)
  exact analyticAt_id.smul h

variable (J : E →L[ℂ] H)

theorem weak_iff (hu : IsUnit (1 + s • (compliance J + L))) (x : H) (w : E) (q : H) :
    Weak J L s x w q ↔
      w = -(adjoint J q) ∧ q = flux (compliance J + L) s x := by
  have hw : (∀ v, ⟪v, w⟫_ℂ + ⟪J v, q⟫_ℂ = 0) ↔ w = -(adjoint J q) := by
    simp_rw [← adjoint_inner_right J, ← inner_add_right]
    rw [← add_eq_zero_iff_eq_neg]
    exact ⟨fun h => inner_self_eq_zero.mp (h _), fun h v => by rw [h, inner_zero_right]⟩
  unfold Weak
  rw [hw]
  refine and_congr_right fun he => ?_
  rw [he, map_neg, smul_add, smul_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq,
    add_assoc, add_comm (s • L q), ← smul_add]
  change (1 + s • (compliance J + L)) q = s • x ↔ _
  have hinj := (ContinuousLinearMap.isUnit_iff_bijective.mp hu).injective
  exact ⟨fun h => hinj (h.trans (flux_eq hu x).symm), fun h => by rw [h]; exact flux_eq hu x⟩

/-- Unique solvability and holomorphic dependence of both unknowns. -/
theorem weak_solution (hL : L.IsPositive) (x : H) :
    ∃ w : ℂ → E, ∃ q : ℂ → H,
      AnalyticOnNhd ℂ w Complex.slitPlane ∧ AnalyticOnNhd ℂ q Complex.slitPlane ∧
      ∀ z ∈ Complex.slitPlane, ∀ v r, Weak J L z x v r ↔ v = w z ∧ r = q z := by
  let q := fun z => flux (compliance J + L) z x
  have hu := fun z (hz : z ∈ Complex.slitPlane) =>
    resolvent_unit ((compliance_pos J).add hL) hz
  have hq : AnalyticOnNhd ℂ q Complex.slitPlane := fun z hz => flux_analytic (hu z hz) x
  refine ⟨fun z => -(adjoint J (q z)), q, fun z hz => ?_, hq, ?_⟩
  · exact (((adjoint J).analyticAt _).comp (hq z hz)).neg
  · intro z hz v r
    rw [weak_iff J (hu z hz)]
    exact and_congr_left fun h => by rw [h]

/-- Testing the weak equation by the correction cancels its bulk energy.
Adding the rigid energy to both sides gives the DtN form. -/
theorem weak_energy (hu : IsUnit (1 + s • (compliance J + L))) {x q : H} {w : E}
    (hw : Weak J L s x w q) :
    (↑(‖w‖ ^ 2) : ℂ) + ⟪x + J w, q⟫_ℂ =
      s * ⟪x, resolvent (compliance J + L) s x⟫_ℂ := by
  have he := hw.1 w
  rw [self_pair] at he
  rw [inner_add_left, ← inner_smul_right, ← show q = s • _ from
    ((weak_iff J hu x w q).mp hw).2]
  linear_combination he

end Resolvent

/-! ## High-frequency limit without an inverse bounded below -/

section Limit
variable (T : E →L[ℂ] H)

/-- The resolvent solves a regularized least squares problem in the dual
variable. The two nonnegative remainders give both sides of the limit. -/
theorem dual_identity {r : ℝ} {v : E} {q : H}
    (he : T v = compliance T q + (r : ℂ) • q) (y : H) :
    ‖v - adjoint T y‖ ^ 2 + r * ‖y‖ ^ 2 =
      ‖v‖ ^ 2 - (⟪T v, q⟫_ℂ).re +
      ‖adjoint T q - adjoint T y‖ ^ 2 + r * ‖q - y‖ ^ 2 := by
  have hn (z : H) : (⟪v, adjoint T z⟫_ℂ).re =
      (⟪adjoint T q, adjoint T z⟫_ℂ).re + r * (⟪q, z⟫_ℂ).re := by
    rw [adjoint_inner_right, he, inner_add_left, inner_smul_left, Complex.conj_ofReal,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      adjoint_inner_right]
    rfl
  have hq := hn q
  rw [adjoint_inner_right, self_pair, self_pair, Complex.ofReal_re, Complex.ofReal_re] at hq
  simp only [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, hn, hq]
  ring

theorem normal_eq {σ : ℝ} (hσ : 0 < σ) (x : H) :
    x = compliance T (flux (compliance T) σ x) +
      (↑σ⁻¹ : ℂ) • flux (compliance T) σ x := by
  have hu := resolvent_unit (compliance_pos T) (Complex.ofReal_mem_slitPlane.mpr hσ)
  apply smul_right_injective H (show (σ : ℂ) ≠ 0 by exact_mod_cast hσ.ne')
  dsimp only
  rw [smul_add, Complex.ofReal_inv, smul_inv_smul₀ (by exact_mod_cast hσ.ne'), add_comm]
  exact (flux_eq hu x).symm

/-- Convergence of the complex response to the exact least lifting cost.
Only membership of x in the actual trace range is needed. -/
theorem response_limit (v : E) :
    Tendsto (fun σ : ℝ => ⟪T v, flux (compliance T) σ (T v)⟫_ℂ)
      atTop (𝓝 (energy T v : ℂ)) := by
  let u := harmonic T v
  let q := fun σ : ℝ => flux (compliance T) σ (T v)
  let f := fun σ : ℝ => (⟪T v, q σ⟫_ℂ).re
  have htu : T u = T v := trace_harmonic T v
  have hdual (σ : ℝ) (hσ : 0 < σ) (y : H) :
      ‖u - adjoint T y‖ ^ 2 + σ⁻¹ * ‖y‖ ^ 2 =
        energy T v - f σ + ‖adjoint T (q σ) - adjoint T y‖ ^ 2 + σ⁻¹ * ‖q σ - y‖ ^ 2 := by
    have he := dual_identity T (htu.trans (normal_eq T hσ (T v))) y
    rw [htu] at he
    exact he
  have hf : Tendsto f atTop (𝓝 (energy T v)) := by
    apply tendsto_order.mpr
    constructor
    · intro b hb
      have hu : u ∈ (adjoint T).range.topologicalClosure := by
        rw [← T.orthogonal_ker]
        exact harmonic_mem T v
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp
        (show u ∈ closure (Set.range (adjoint T)) from hu)
        (Real.sqrt (energy T v - b)) (Real.sqrt_pos.mpr (sub_pos.mpr hb))
      rw [dist_eq_norm, Real.lt_sqrt (norm_nonneg _)] at hy
      have ht : Tendsto (fun σ : ℝ => σ⁻¹ * ‖y‖ ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const (‖y‖ ^ 2)
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        ht.eventually (gt_mem_nhds (sub_pos.mpr hy))] with σ hσ hs
      change σ⁻¹ * ‖y‖ ^ 2 < _ at hs
      linarith [hdual σ hσ y, sq_nonneg ‖adjoint T (q σ) - adjoint T y‖,
        mul_nonneg (inv_pos.mpr hσ).le (sq_nonneg ‖q σ - y‖)]
    · intro b hb
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
      have he := hdual σ hσ (q σ)
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, add_zero] at he
      linarith [sq_nonneg ‖u - adjoint T (q σ)‖,
        mul_nonneg (inv_pos.mpr hσ).le (sq_nonneg ‖q σ‖)]
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp hf).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
  change (↑(⟪T v, q σ⟫_ℂ).re : ℂ) = ⟪T v, q σ⟫_ℂ
  have he : T v = compliance T (q σ) + (↑σ⁻¹ : ℂ) • q σ := normal_eq T hσ _
  rw [he, inner_add_left, (compliance_pos T).inner_left_eq_inner_right,
    compliance_inner, inner_smul_left, self_pair, Complex.conj_ofReal]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.ofReal_re]

end Limit

/-! ## Inertial comparison

Writing the jump as D y encodes a finite penalty ‖y‖², with D the
square root of inertia. Minimization automatically removes any component
in the kernel of D. No closed range hypothesis on D is required.
-/

section Inertia
variable (J : E →L[ℂ] H) (D : H →L[ℂ] H)

omit [CompleteSpace H] [CompleteSpace E] in
theorem augmented_apply (v : WithLp 2 (E × H)) :
    augmented J D v = J v.fst + D v.snd := rfl

theorem augmented_adjoint (q : H) : adjoint (augmented J D) q =
    WithLp.toLp 2 (adjoint J q, adjoint D q) := by
  apply ext_inner_left ℂ
  intro v
  rw [adjoint_inner_right, augmented_apply, inner_add_left]
  change _ = ⟪v.fst, adjoint J q⟫_ℂ + ⟪v.snd, adjoint D q⟫_ℂ
  rw [adjoint_inner_right, adjoint_inner_right]

theorem augmented_compliance :
    compliance (augmented J D) = compliance J + compliance D := by
  ext q
  rw [compliance, comp_apply, augmented_adjoint]
  rfl

theorem excess_limit (d : E) :
    Tendsto (fun σ : ℝ => ⟪J d, flux (compliance J + compliance D) σ (J d)⟫_ℂ)
      atTop (𝓝 (excess J D d : ℂ)) := by
  have h := response_limit (augmented J D) (WithLp.toLp 2 (d, 0))
  have e : augmented J D (WithLp.toLp 2 (d, 0)) = J d := by
    change J d + D 0 = _
    rw [map_zero, add_zero]
  rw [augmented_compliance, e] at h
  exact h

/-- A change of resistance does not change the limiting cost. -/
theorem weighted_limit (W : H →L[ℂ] H) (hi : Function.Injective W)
    (v : WithLp 2 (E × H)) :
    Tendsto (fun σ : ℝ => ⟪W (augmented J D v),
      flux (W ∘L (compliance J + compliance D) ∘L adjoint W) σ (W (augmented J D v))⟫_ℂ)
      atTop (𝓝 (energy (augmented J D) v : ℂ)) := by
  let A := augmented J D
  have h := response_limit (W ∘L A) v
  have he : (W ∘L A).ker = A.ker := by
    ext x
    change W (A x) = 0 ↔ A x = 0
    rw [← map_zero W, hi.eq_iff, map_zero]
  have hc : compliance (W ∘L A) = W ∘L (compliance J + compliance D) ∘L adjoint W := by
    rw [← augmented_compliance, compliance, adjoint_comp]
    rfl
  have hh : harmonic (W ∘L A) v = harmonic A v := by
    have hm := harmonic_mem A v
    rw [← he] at hm
    refine ((harmonic_eq_iff (W ∘L A)).mpr ?_).trans ((harmonic_fixed _).mpr hm)
    rw [comp_apply, comp_apply, trace_harmonic]
  rw [hc, energy, hh] at h
  exact h

theorem excess_min (d w : E) (y : H) (he : J d = J w + D y) :
    excess J D d ≤ ‖w‖ ^ 2 + ‖y‖ ^ 2 := by
  have h : augmented J D (WithLp.toLp 2 (d, 0)) = augmented J D (WithLp.toLp 2 (w, y)) := by
    change J d + D 0 = J w + D y
    rw [map_zero, add_zero, he]
  have hm := energy_min _ h
  rw [WithLp.prod_norm_sq_eq_of_L2] at hm
  exact hm

theorem excess_le (d : E) : excess J D d ≤ ‖d‖ ^ 2 := by
  simpa using excess_min J D d d 0 (by simp)

/-- Strict decrease is equivalent to nonzero weak flux on some
perturbation whose jump has finite inertial penalty. -/
theorem excess_lt_iff (d : E) :
    excess J D d < ‖d‖ ^ 2 ↔ ∃ w : E, J w ∈ D.range ∧ ⟪w, d⟫_ℂ ≠ 0 := by
  have h := energy_lt_iff (augmented J D) (WithLp.toLp 2 (d, 0))
  have hn : ‖WithLp.toLp 2 (d, (0 : H))‖ ^ 2 = ‖d‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖d‖ ^ 2 + ‖(0 : H)‖ ^ 2 = _
    simp
  rw [hn] at h
  rw [excess, h]
  constructor
  · rintro ⟨v, hv, hi⟩
    rw [augmented_apply, add_eq_zero_iff_eq_neg] at hv
    refine ⟨v.fst, ⟨-v.snd, by rw [map_neg, hv]; rfl⟩, ?_⟩
    change ⟪v.fst, d⟫_ℂ + ⟪v.snd, 0⟫_ℂ ≠ 0 at hi
    simpa using hi
  · rintro ⟨w, ⟨y, hy⟩, hw⟩
    refine ⟨WithLp.toLp 2 (w, -y), ?_, ?_⟩
    · change J w + D (-y) = 0
      change D y = J w at hy
      rw [map_neg, hy, add_neg_cancel]
    · change ⟪w, d⟫_ℂ + ⟪-y, 0⟫_ℂ ≠ 0
      simpa using hw

theorem zero_inertia {d : E} (hd : d ∈ J.kerᗮ) :
    excess J 0 d = ‖d‖ ^ 2 := by
  refine (excess_le _ _ _).eq_or_lt.resolve_right fun h => ?_
  obtain ⟨w, ⟨y, hy⟩, hw⟩ := (excess_lt_iff _ _ _).mp h
  exact hw (hd w (show J w = 0 from hy.symm))

/-- The first tightening estimate, by an explicit competing lift. -/
theorem tightening {l c : ℝ} (hl : UniformInertia D l) (hc : 0 < c)
    (d : E) (hd : c * ‖J d‖ ^ 2 ≤ ‖d‖ ^ 2) :
    excess J D d ≤ ‖d‖ ^ 2 / (1 + l * c) := by
  obtain ⟨hl, h⟩ := hl
  obtain ⟨y, hy, hb⟩ := h (J d)
  let a := l * c
  have ha : 0 < a := mul_pos hl hc
  have hab : a * ‖y‖ ^ 2 ≤ ‖d‖ ^ 2 := by
    unfold a
    nlinarith [mul_le_mul_of_nonneg_left hb hc.le]
  let t := (1 + a)⁻¹
  have he : J d = J ((t : ℂ) • d) + D (((t * a : ℝ) : ℂ) • y) := by
    rw [map_smul, map_smul, hy, ← add_smul, ← Complex.ofReal_add,
      show t + t * a = 1 by unfold t; field_simp, Complex.ofReal_one, one_smul]
  apply (excess_min J D _ _ _ he).trans
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  change _ ≤ ‖d‖ ^ 2 / (1 + a)
  unfold t
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hab ha.le]

/-- The second bound needs no jump lift through J. The variable x can
therefore come from the larger slit trace space. -/
theorem slit_tightening {l C A : ℝ} (hl : UniformInertia D l)
    (v : WithLp 2 (E × H)) (hb : ‖augmented J D v‖ ^ 2 ≤ C ^ 2 * A) :
    energy (augmented J D) v ≤ C ^ 2 / l * A := by
  obtain ⟨hl, h⟩ := hl
  obtain ⟨y, hy, hn⟩ := h (augmented J D v)
  have he : augmented J D v = augmented J D (WithLp.toLp 2 (0, y)) := by
    change _ = J 0 + D y
    rw [map_zero, zero_add, hy]
  apply (energy_min _ he).trans
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(0 : E)‖ ^ 2 + ‖y‖ ^ 2 ≤ _
  rw [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, div_mul_eq_mul_div,
    le_div_iff₀ hl, mul_comm]
  exact hn.trans hb

omit [CompleteSpace H] [CompleteSpace E] in
/-- Every slit jump is admissible under a uniform lower bound. -/
theorem slit_lift {l : ℝ} (hl : UniformInertia D l) (x : H) :
    ∃ v, augmented J D v = x := by
  obtain ⟨y, hy, _⟩ := hl.2 x
  refine ⟨WithLp.toLp 2 (0, y), ?_⟩
  change J 0 + D y = x
  rw [map_zero, zero_add, hy]

end Inertia

/-! ## Square root ranges and boundary data -/

/-- The minimum lifting cost is the squared norm of an inverse square
root, even for nonclosed ranges. The square root of T T* is |T*|. -/
theorem sqrt_lift (T : E →L[ℂ] H) (v : E) :
    ∃ y : H, (adjoint T).abs y = T v ∧ ‖y‖ ^ 2 = energy T v := by
  let u := harmonic T v
  have hu : u ∈ (adjoint T).range.topologicalClosure := by
    rw [← T.orthogonal_ker]
    exact harmonic_mem T v
  obtain ⟨a, ha, ht⟩ := mem_closure_iff_seq_limit.mp
    (show u ∈ closure (Set.range (adjoint T)) from hu)
  choose z hz using ha
  let b := fun n => (adjoint T).abs (z n)
  have hdist (m n) : dist (b m) (b n) = dist (a m) (a n) := by
    rw [dist_eq_norm, dist_eq_norm, ← hz m, ← hz n]
    unfold b
    rw [← map_sub, ← map_sub, norm_abs_apply]
  have hb : CauchySeq b := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simp_rw [hdist]
    exact cauchySeq_iff_tendsto_dist_atTop_0.mp ht.cauchySeq
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hb
  refine ⟨y, ?_, ?_⟩
  · have h := ((adjoint T).abs.continuous.tendsto _).comp hy
    have h' := (T.continuous.tendsto _).comp ht
    have he : (adjoint T).abs ∘ b = T ∘ a := by
      funext n
      change ((adjoint T).abs ∘L (adjoint T).abs) (z n) = T (a n)
      rw [abs_comp_abs, adjoint_adjoint, comp_apply, hz]
    rw [he] at h
    exact (tendsto_nhds_unique h h').trans (trace_harmonic T v)
  · have he : ‖y‖ = ‖u‖ := tendsto_nhds_unique hy.norm
      (ht.norm.congr (fun n => by simp [b, hz]))
    rw [he]
    rfl

omit [CompleteSpace H] [CompleteSpace F] in
/-- The excess for a common trace is the energy of the difference
between the rigid and unbaffled extensions. The flux pairing has the
sign obtained by subtracting the unbaffled lift from the rigid one. -/
theorem common_trace (T : E →L[ℂ] F) (J : E →L[ℂ] H) (u : E)
    (hu : J u = 0) (hmin : ∀ w : E, T w = 0 → J w = 0 → ⟪w, u⟫_ℂ = 0) :
    ∃ d : T.ker, (J.domRestrict T.ker) d = J (harmonic T u) ∧
      d ∈ (J.domRestrict T.ker).kerᗮ ∧ ‖u‖ ^ 2 = energy T u + ‖d‖ ^ 2 ∧
      ∀ w : T.ker, ⟪w, d⟫_ℂ = -⟪(w : E), u⟫_ℂ := by
  let d : T.ker := ⟨harmonic T u - u, by
    change T (harmonic T u - u) = 0
    rw [map_sub, trace_harmonic, sub_self]⟩
  have hp (w : T.ker) : ⟪w, d⟫_ℂ = -⟪(w : E), u⟫_ℂ := by
    change ⟪(w : E), harmonic T u - u⟫_ℂ = _
    rw [inner_sub_right, harmonic_mem T u _ w.property, zero_sub]
  refine ⟨d, ?_, ?_, ?_, hp⟩
  · change J (harmonic T u - u) = _
    rw [map_sub, hu, sub_zero]
  · intro w hw
    rw [hp, hmin w w.property hw, neg_zero]
  · have hd : (d : E) = -(T.ker.starProjection u) := by
      change harmonic T u - u = _
      rw [harmonic_eq]
      abel
    change ‖u‖ ^ 2 = energy T u + ‖(d : E)‖ ^ 2
    rw [hd, norm_neg, add_comm]
    exact (orthogonal_split T u).2.2.2

/-! ## The normalized pencil on the slit plane -/

section Pencil
variable (K : H →L[ℂ] H) (C : F →L[ℂ] H) (R : F →L[ℂ] F) (g : ℝ)

theorem material_analytic {s : ℂ} (hu : IsUnit (1 + s • K)) :
    AnalyticAt ℂ (material K C) s := by
  have h : AnalyticAt ℂ (fun z : ℂ => z • (K * resolvent K z)) s :=
    analyticAt_id.smul (analyticAt_const.mul (resolvent_analytic hu))
  have h' : AnalyticAt ℂ (fun z : ℂ => (z • (K * resolvent K z)) ∘L C) s :=
    (((compL ℂ F H H).flip C).analyticAt _).comp h
  exact analyticAt_const.add (((compL ℂ F H F (adjoint C)).analyticAt _).comp h')

theorem pencil_analytic {s : ℂ} (hu : IsUnit (1 + s • K)) :
    AnalyticAt ℂ (pencil K C R g) s :=
  ((analyticAt_const (v := (g : ℂ))).smul (material_analytic K C hu)).add
    ((analyticAt_id.pow 2).smul (analyticAt_const (v := R)))

/-- The rescaling identity when the normalized jump is S C and S² = K. -/
theorem material_pair (S : H →L[ℂ] H) (hs : IsSelfAdjoint S) (hsq : S ∘L S = K)
    {s : ℂ} (hu : IsUnit (1 + s • K)) (u v : F) :
    ⟪u, material K C s v⟫_ℂ = ⟪u, v⟫_ℂ + ⟪S (C u), flux K s (S (C v))⟫_ℂ := by
  have hc : resolvent K s (S (C v)) = S (resolvent K s (C v)) := by
    apply (ContinuousLinearMap.isUnit_iff_bijective.mp hu).injective
    change resolvent K s (S (C v)) + s • K (resolvent K s (S (C v))) =
      S (resolvent K s (C v)) + s • K (S (resolvent K s (C v)))
    rw [resolvent_eq hu]
    exact (congrArg S (resolvent_eq hu (C v)) |>.symm).trans (by
      rw [map_add, map_smul, ← hsq]
      rfl)
  change ⟪u, v + adjoint C (s • K (resolvent K s (C v)))⟫_ℂ = _
  rw [inner_add_right, adjoint_inner_right, flux, hc, ← adjoint_inner_right S,
    hs.adjoint_eq, map_smul, ← hsq]
  rfl

/-- Sectoriality follows directly by testing against y = (I + sK)⁻¹ C v,
without requiring a discrete spectrum. -/
theorem material_sector (hK : K.IsPositive) {s p : ℂ} (hs : s ∈ Complex.slitPlane)
    (hp : p.re = 1) (hps : 0 < (p * s).re) (v : F) :
    ‖v‖ ^ 2 ≤ (p * ⟪v, material K C s v⟫_ℂ).re := by
  let y := resolvent K s (C v)
  have hy : y + s • K y = C v := resolvent_eq (resolvent_unit hK hs) _
  obtain ⟨a, ha, he⟩ := positive_pair hK y
  change ‖v‖ ^ 2 ≤ (p * ⟪v, v + adjoint C (s • K y)⟫_ℂ).re
  rw [inner_add_right, adjoint_inner_right, ← hy, inner_add_left, self_pair, self_pair,
    inner_smul_right, he, norm_smul, mul_pow, mul_add, mul_add, ← mul_assoc p s]
  simp only [Complex.add_re, Complex.mul_re p (↑(_ : ℝ)), Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, hp, one_mul,
    Complex.mul_re (p * s) (a : ℂ)]
  linarith [mul_nonneg hps.le ha, mul_nonneg (sq_nonneg ‖s‖) (sq_nonneg ‖K y‖)]

theorem material_unit (hK : K.IsPositive) {s : ℂ} (hs : s ∈ Complex.slitPlane) :
    IsUnit (material K C s) := by
  obtain ⟨p, hp, hps⟩ := sector hs
  exact unit_of_sector _ _ hp (material_sector K C hK hs hp hps)

/-- Positive gravity and positive rigid compliance give a regular base point. -/
theorem pencil_one (hK : K.IsPositive) (hR : R.IsPositive) (hg : 0 < g) :
    IsUnit (pencil K C R g 1) := by
  apply isUnit_of_forall_le_norm_inner_map _ (c := ⟨g, hg.le⟩) hg
  intro v
  rw [norm_inner_symm]
  apply le_trans _ (Complex.re_le_norm _)
  have hm := material_sector K C hK Complex.one_mem_slitPlane
    (p := 1) rfl (by simp) v
  rw [one_mul] at hm
  obtain ⟨a, ha, he⟩ := positive_pair hR v
  simp only [pencil, one_pow, one_smul, add_apply, smul_apply, inner_add_right,
    inner_smul_right, he, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  change ‖v‖ ^ 2 * g ≤ _
  nlinarith

/-- Analytic Fredholm factorization, with the compact term exhibited. -/
theorem pencil_factor (hK : K.IsPositive) (hg : 0 < g)
    (hR : IsCompactOperator R) {s : ℂ} (hs : s ∈ Complex.slitPlane) :
    let A := (g : ℂ) • material K C s
    let B := Ring.inverse A * (s ^ 2 • R)
    IsUnit A ∧ IsCompactOperator B ∧ pencil K C R g s = A * (1 + B) := by
  intro A B
  have hu : IsUnit A := by
    exact IsUnit.smul (Units.mk0 (g : ℂ) (by exact_mod_cast hg.ne'))
      (material_unit K C hK hs)
  refine ⟨hu, (hR.smul (s ^ 2)).clm_comp (Ring.inverse A), ?_⟩
  unfold B
  rw [mul_add, mul_one, ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]
  rfl

end Pencil

/-! ## Compact perturbations in arbitrary Hilbert dimension -/

section Compact
variable {A B : F →L[ℂ] F}

omit [CompleteSpace F] in
/-- A finite net for the image of the unit ball yields a finite-rank
approximation. In particular this does not assume separability. -/
theorem finite_approx (hB : IsCompactOperator B) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Submodule ℂ F, ∃ _ : FiniteDimensional ℂ P,
      ∃ Q : F →L[ℂ] P, ‖B - P.subtypeL ∘L Q‖ < ε := by
  obtain ⟨S, hS, hsub⟩ := hB.image_closedBall_subset_compact (1 : ℝ)
  obtain ⟨N, _, hN, hc⟩ := hS.finite_cover_balls (half_pos hε)
  let P := Submodule.span ℂ N
  let : FiniteDimensional ℂ P := FiniteDimensional.span_of_finite ℂ hN
  refine ⟨P, inferInstance, P.orthogonalProjectionOnto ∘L B,
    lt_of_le_of_lt (opNorm_le_of_unit_norm (half_pos hε).le ?_) (half_lt_self hε)⟩
  intro x hx
  have h : B x ∈ S := hsub ⟨x, by simpa [Metric.mem_closedBall] using hx.le, rfl⟩
  obtain ⟨y, hy, hd⟩ := Set.mem_iUnion₂.mp (hc h)
  change ‖B x - P.starProjection (B x)‖ ≤ _
  rw [← dist_eq_norm, P.dist_starProjection_eq_infDist]
  exact (Metric.infDist_le_dist_of_mem (show y ∈ (P : Set F) from
    Submodule.subset_span hy)).trans hd.le

/-- Approximate the compact summand closely enough to leave a unit plus a
finite-rank map. -/
theorem unit_add_compact_fredholm (hA : IsUnit A) (hB : IsCompactOperator B) :
    (A + B).IsFredholm := by
  obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.mp Units.isOpen A hA
  obtain ⟨P, hP, Q, hQ⟩ := finite_approx hB he
  let D := P.subtypeL ∘L Q
  have hu : IsUnit (A + (B - D)) := by
    apply hb
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hQ
  have hf : (A + (B - D)).IsFredholm :=
    (ContinuousLinearEquiv.ofUnit hu.unit).isFredholm
  have hd : D.toLinearMap.HasFiniteRange :=
    (LinearMap.HasFiniteRange.of_isNoetherian_rng (f := Q.toLinearMap)).comp_left _
  simpa only [add_assoc, sub_add_cancel] using hf.add_hasFiniteRange hd

/-- Local constancy of the index along the compact perturbation path. -/
theorem unit_add_compact_index (hA : IsUnit A) (hB : IsCompactOperator B) :
    (A + B).index = 0 := by
  let f := fun t : ℝ => A + (t : ℂ) • B
  have hc : Continuous f := by unfold f; fun_prop
  have hi : Continuous (fun t => (f t).index) :=
    continuous_iff_continuousAt.mpr fun t => by
      have hf : (f t).IsFredholm :=
        unit_add_compact_fredholm (B := (t : ℂ) • B) hA (hB.smul (t : ℂ))
      exact hf.index_continuousAt.comp (hc.continuousAt (x := t))
  have h := hi.isConst_of_preconnectedSpace 1 0
  simpa [f, LinearMap.index_of_bijective
    (show Function.Bijective A.toLinearMap from isUnit_iff_bijective.mp hA)] using h

end Compact

/-! ## Local characteristic determinants -/

section Determinants

omit [CompleteSpace E] [CompleteSpace F] in
theorem swap_bijective (P : E →L[ℂ] F) (Q : F →L[ℂ] E)
    (h : Function.Bijective (fun x => x + P (Q x))) :
    Function.Bijective (fun y => y + Q (P y)) := by
  constructor
  · intro x y he
    have hp : P x = P y := h.1 (by simpa only [map_add] using congrArg P he)
    dsimp at he
    rw [hp] at he
    exact add_right_cancel he
  · intro y
    obtain ⟨x, hx⟩ := h.2 (P y)
    refine ⟨y - Q x, ?_⟩
    dsimp at hx ⊢
    rw [map_sub, ← hx, add_sub_cancel_right, sub_add_cancel]

theorem swap_unit (P : E →L[ℂ] F) (Q : F →L[ℂ] E) :
    IsUnit (1 + P ∘L Q) ↔ IsUnit (1 + Q ∘L P) := by
  rw [isUnit_iff_bijective, isUnit_iff_bijective]
  exact ⟨swap_bijective P Q, swap_bijective Q P⟩

theorem det_analytic [FiniteDimensional ℂ E] {T : ℂ → E →L[ℂ] E} {z : ℂ}
    (h : AnalyticAt ℂ T z) :
    AnalyticAt ℂ (fun t => LinearMap.det (T t).toLinearMap) z := by
  classical
  let b := Module.finBasis ℂ E
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_prod
  intro i _
  have he : AnalyticAt ℂ (fun t => T t (b i)) z :=
    ((ContinuousLinearMap.apply ℂ E (b i)).analyticAt _).comp h
  simp only [LinearMap.toMatrix_apply, coe_coe]
  exact ((b.coord (σ i)).toContinuousLinearMap.analyticAt _).comp he

omit [CompleteSpace E] in
theorem precompose_analytic {T : ℂ → F →L[ℂ] F} {z : ℂ} (h : AnalyticAt ℂ T z)
    (P : E →L[ℂ] F) : AnalyticAt ℂ (fun t => T t ∘L P) z :=
  (((compL ℂ E F F).flip P).analyticAt _).comp h

omit [CompleteSpace F] in
theorem postcompose_analytic {T : ℂ → E →L[ℂ] F} {z : ℂ} (h : AnalyticAt ℂ T z)
    (Q : F →L[ℂ] E) : AnalyticAt ℂ (fun t => Q ∘L T t) z :=
  ((compL ℂ E F E Q).analyticAt _).comp h

/-- A local finite-dimensional characteristic determinant. The space V
and the correction Q are fixed across the entire neighborhood. -/
theorem local_det {T : ℂ → F →L[ℂ] F} {z : ℂ} (h : AnalyticAt ℂ T z)
    {A B : F →L[ℂ] F} (ha : IsUnit A) (hb : IsCompactOperator B) (he : T z = A + B) :
    ∃ V : Submodule ℂ F, ∃ _ : FiniteDimensional ℂ V, ∃ Q : F →L[ℂ] V,
      let S := fun t => T t - V.subtypeL ∘L Q
      let D := fun t => 1 + Q ∘L Ring.inverse (S t) ∘L V.subtypeL
      AnalyticAt ℂ (fun t => LinearMap.det (D t).toLinearMap) z ∧
      ∀ᶠ t in 𝓝 z, IsUnit (S t) ∧ (IsUnit (T t) ↔ LinearMap.det (D t).toLinearMap ≠ 0) := by
  obtain ⟨ε, heps, hu⟩ := Metric.isOpen_iff.mp Units.isOpen A ha
  obtain ⟨V, hV, Q, hQ⟩ := finite_approx hb heps
  refine ⟨V, hV, Q, ?_⟩
  intro S D
  have hs : IsUnit (S z) := by
    apply hu
    unfold S
    rw [Metric.mem_ball, dist_eq_norm, he, add_sub_assoc, add_sub_cancel_left]
    exact hQ
  have hS : AnalyticAt ℂ S z := h.sub analyticAt_const
  have hi : AnalyticAt ℂ (fun t => Ring.inverse (S t)) z :=
    (analyticAt_inverse (𝕜 := ℂ) hs.unit).comp_of_eq hS rfl
  constructor
  · apply det_analytic
    have hj : AnalyticAt ℂ (fun t => Ring.inverse (S t) ∘L V.subtypeL) z :=
      precompose_analytic hi V.subtypeL
    exact analyticAt_const.add (postcompose_analytic hj Q)
  · filter_upwards [hS.continuousAt.eventually (Units.isOpen.eventually_mem hs)] with t ht
    change IsUnit (S t) at ht
    refine ⟨ht, ?_⟩
    have hmul : T t = S t * (1 + (Ring.inverse (S t) ∘L V.subtypeL) ∘L Q) := by
      change T t = S t * (1 + Ring.inverse (S t) * (V.subtypeL ∘L Q))
      rw [mul_add, mul_one, ← mul_assoc, Ring.mul_inverse_cancel _ ht, one_mul]
      exact (sub_add_cancel _ _).symm
    have hiff : IsUnit (T t) ↔ IsUnit (D t) := by
      rw [hmul]
      exact (Units.isUnit_units_mul ht.unit _).trans (swap_unit _ _)
    rw [hiff, isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

end Determinants

/-- Local determinants and a regular point rule out a whole neighborhood
of singular points anywhere in a connected domain. -/
theorem isolated_units {T : ℂ → F →L[ℂ] F} {U : Set ℂ} (hc : IsPreconnected U)
    (ht : ∀ z ∈ U, AnalyticAt ℂ T z)
    (hp : ∀ z ∈ U, ∃ A B : F →L[ℂ] F, IsUnit A ∧ IsCompactOperator B ∧ T z = A + B)
    {a : ℂ} (ha : a ∈ U) (hu : IsUnit (T a)) {z : ℂ} (hz : z ∈ U) :
    ∀ᶠ t in 𝓝[≠] z, IsUnit (T t) := by
  let bad := fun x => ∀ᶠ t in 𝓝 x, ¬ IsUnit (T t)
  have hd (x : ℂ) (hx : x ∈ U) : bad x ∨ ∀ᶠ t in 𝓝[≠] x, IsUnit (T t) := by
    obtain ⟨A, B, hA, hB, he⟩ := hp x hx
    obtain ⟨V, _, Q, hD, hloc⟩ := local_det (ht x hx) hA hB he
    rcases hD.eventually_eq_zero_or_eventually_ne_zero with h | h
    · left
      filter_upwards [hloc, h] with t h' h0
      exact fun hh => (h'.2.mp hh) h0
    · right
      filter_upwards [hloc.filter_mono nhdsWithin_le_nhds, h] with t h' h0
      exact h'.2.mpr h0
  have heq : bad a ↔ bad z := by
    apply hc.induction₂ (fun x y => bad x ↔ bad y) ?_
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ha hz
    intro x hx
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    rcases hd x hx with h | h
    · exact (eventually_eventually_nhds.mpr h).mono fun _ hy => iff_of_true h hy
    · have hn : ¬ bad x := by
        intro hb
        obtain ⟨_, h₁, h₂⟩ := (h.and (hb.filter_mono nhdsWithin_le_nhds)).exists
        exact h₂ h₁
      filter_upwards [eventually_nhdsWithin_iff.mp h] with y hy
      by_cases he : y = x
      · rw [he]
      · exact iff_of_false hn (fun hb => hb.self_of_nhds (hy he))
  exact (hd z hz).resolve_left (fun h => (heq.mpr h).self_of_nhds hu)

section Spectrum
variable {K : H →L[ℂ] H} (C : F →L[ℂ] H) {R : F →L[ℂ] F} {g : ℝ}

theorem pencil_fredholm (hK : K.IsPositive) (hg : 0 < g) (hc : IsCompactOperator R)
    {s : ℂ} (hs : s ∈ Complex.slitPlane) :
    AnalyticAt ℂ (pencil K C R g) s ∧ (pencil K C R g s).IsFredholm ∧
      (pencil K C R g s).index = 0 := by
  have hu := (pencil_factor K C R g hK hg hc hs).1
  have hr : IsCompactOperator (s ^ 2 • R) := hc.smul _
  exact ⟨pencil_analytic K C R g (resolvent_unit hK hs),
    unit_add_compact_fredholm hu hr, unit_add_compact_index hu hr⟩

theorem pencil_isolated (hK : K.IsPositive) (hg : 0 < g) (hc : IsCompactOperator R)
    (hR : R.IsPositive) {s : ℂ} (hs : s ∈ Complex.slitPlane) :
    ∀ᶠ t in 𝓝[≠] s, IsUnit (pencil K C R g t) := by
  have hconn := (Complex.starConvex_one_slitPlane.isPathConnected
    Complex.one_mem_slitPlane).isConnected.isPreconnected
  apply isolated_units hconn (fun z hz => (pencil_fredholm C hK hg hc hz).1)
    _ Complex.one_mem_slitPlane (pencil_one K C R g hK hR hg) hs
  intro z hz
  exact ⟨(g : ℂ) • material K C z, z ^ 2 • R, (pencil_factor K C R g hK hg hc hz).1,
    hc.smul _, rfl⟩

/-- Each exceptional point has a nontrivial finite-dimensional kernel. -/
theorem pencil_eigen (hK : K.IsPositive) (hg : 0 < g) (hc : IsCompactOperator R)
    {s : ℂ} (hs : s ∈ Complex.slitPlane) (hn : ¬ IsUnit (pencil K C R g s)) :
    FiniteDimensional ℂ (pencil K C R g s).ker ∧
      ∃ v : F, v ≠ 0 ∧ pencil K C R g s v = 0 := by
  refine ⟨(pencil_fredholm C hK hg hc hs).2.1.finite_ker, ?_⟩
  let A := (g : ℂ) • material K C s
  let B := Ring.inverse A * (s ^ 2 • R)
  obtain ⟨hA, hB, he⟩ : IsUnit A ∧ IsCompactOperator B ∧
      pencil K C R g s = A * (1 + B) := pencil_factor K C R g hK hg hc hs
  have hne : ¬ IsUnit (1 + B) := fun h => hn (he ▸ hA.mul h)
  have hev : Module.End.HasEigenvalue ((-B).toLinearMap) 1 := by
    have hneg : IsCompactOperator (-B) := hB.neg
    rw [hneg.hasEigenvalue_iff_mem_spectrum one_ne_zero, spectrum.mem_iff,
      Algebra.algebraMap_eq_smul_one, one_smul, sub_neg_eq_add]
    exact hne
  obtain ⟨v, hv, hne⟩ := hev.exists_hasEigenvector
  have hv' : -B v = v := by simpa using Module.End.mem_eigenspace_iff.mp hv
  refine ⟨v, hne, ?_⟩
  rw [he]
  change A (v + B v) = 0
  rw [neg_eq_iff_eq_neg.mp hv', add_neg_cancel, map_zero]

/-- Finite algebraic order in the local finite-rank reduction. The
determinant is that of I + Q S⁻¹ ι, where S is an analytic unit obtained
by subtracting the fixed finite-rank correction ι Q. -/
theorem pencil_finite_order (hK : K.IsPositive) (hg : 0 < g) (hc : IsCompactOperator R)
    (hR : R.IsPositive) {s : ℂ} (hs : s ∈ Complex.slitPlane)
    (hn : ¬ IsUnit (pencil K C R g s)) :
    ∃ V : Submodule ℂ F, ∃ _ : FiniteDimensional ℂ V, ∃ Q : F →L[ℂ] V,
      let S := fun t => pencil K C R g t - V.subtypeL ∘L Q
      let δ := fun t => LinearMap.det (1 + Q ∘L Ring.inverse (S t) ∘L V.subtypeL).toLinearMap
      (∀ᶠ t in 𝓝 s, IsUnit (S t) ∧ (IsUnit (pencil K C R g t) ↔ δ t ≠ 0)) ∧
      AnalyticAt ℂ δ s ∧ analyticOrderAt δ s ≠ 0 ∧ analyticOrderAt δ s ≠ ⊤ := by
  obtain ⟨V, hV, Q, hδ, he⟩ := local_det (pencil_fredholm C hK hg hc hs).1
    (B := s ^ 2 • R) (pencil_factor K C R g hK hg hc hs).1 (hc.smul _) rfl
  refine ⟨V, hV, Q, he, hδ, analyticOrderAt_ne_zero.mpr ⟨hδ, ?_⟩, ?_⟩
  · exact of_not_not (fun h => hn (he.self_of_nhds.2.mpr h))
  · intro h
    have hall := analyticOrderAt_eq_top.mp h
    obtain ⟨t, hu, ht, h0⟩ := ((pencil_isolated C hK hg hc hR hs).and
      ((he.and hall).filter_mono nhdsWithin_le_nhds)).exists
    exact (ht.2.mp hu) h0

end Spectrum

/-! ## Scalar spectral measures and the Stieltjes transform -/

open MeasureTheory
open scoped ENNReal

theorem stieltjes_apply (μ : Measure ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    stieltjes μ S = ∫⁻ t in (fun t : ℝ => t⁻¹) ⁻¹' S, ENNReal.ofReal t⁻¹ ∂μ := by
  have hm : Measurable (fun t : ℝ => t⁻¹) := by fun_prop
  rw [stieltjes, Measure.map_apply hm hS, withDensity_apply _ (hm hS)]

section Measure
variable {K : H →L[ℂ] H} {x : H} {μ : Measure ℝ} {s : ℂ}

theorem stieltjes_support (h : ScalarMeasure K x μ) :
    ∀ᵐ τ ∂stieltjes μ, 0 < τ ∧ ‖K‖⁻¹ ≤ τ := by
  have hm : Measurable (fun t : ℝ => t⁻¹) := by fun_prop
  have hs : MeasurableSet {τ : ℝ | 0 < τ ∧ ‖K‖⁻¹ ≤ τ} :=
    measurableSet_Ioi.inter measurableSet_Ici
  rw [stieltjes, ae_map_iff (p := fun τ => 0 < τ ∧ ‖K‖⁻¹ ≤ τ) hm.aemeasurable hs]
  filter_upwards [h.support.filter_mono (withDensity_absolutelyContinuous μ _).ae_le] with t ht
  exact ⟨inv_pos.mpr ht.1, by simpa using one_div_le_one_div_of_le ht.1 ht.2⟩

theorem resolvent_cfc (hK : K.IsPositive) (hs : s ∈ Complex.slitPlane) :
    ContinuousOn (fun t : ℂ => (1 + s * t)⁻¹) (spectrum ℂ K) ∧
    cfc (fun t : ℂ => (1 + s * t)⁻¹) K = resolvent K s := by
  have hn : IsStarNormal K := hK.isSelfAdjoint.isStarNormal
  have hc : ContinuousOn (fun t : ℂ => 1 + s * t) (spectrum ℂ K) := by fun_prop
  have he : cfc (fun t : ℂ => 1 + s * t) K = 1 + s • K := by
    rw [cfc_add .., cfc_const_one .., cfc_const_mul_id ..]
  have hne : ∀ t ∈ spectrum ℂ K, 1 + s * t ≠ 0 := by
    apply (isUnit_cfc_iff _ K hc hn).mp
    rw [he]
    exact resolvent_unit hK hs
  exact ⟨hc.inv₀ hne, (cfc_inv _ K hne hc hn).trans (congrArg Ring.inverse he)⟩

/-- The complete-Bernstein integral, with integrability and no finiteness
assumption on the transformed measure. -/
theorem stieltjes_formula (hK : K.IsPositive) (h : ScalarMeasure K x μ)
    (hs : s ∈ Complex.slitPlane) :
    Integrable (fun τ : ℝ => s / (s + τ)) (stieltjes μ) ∧
    ⟪x, flux K s x⟫_ℂ = ∫ τ : ℝ, s / (s + τ) ∂stieltjes μ := by
  obtain ⟨hc, he⟩ := resolvent_cfc hK hs
  obtain ⟨hi, hv⟩ := h.calculus _ hc
  have hm : Measurable (fun t : ℝ => t⁻¹) := by fun_prop
  have hw : Measurable (fun t : ℝ => ENNReal.ofReal t⁻¹) := by fun_prop
  have hf : ∀ᵐ t ∂μ, ENNReal.ofReal t⁻¹ < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hg : Measurable (fun τ : ℝ => s / (s + τ)) := by fun_prop
  have ha : (fun t : ℝ => (ENNReal.ofReal t⁻¹).toReal • (s / (s + ↑t⁻¹))) =ᵐ[μ]
      fun t : ℝ => s * (1 + s * t)⁻¹ := by
    filter_upwards [h.support] with t ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    rw [ENNReal.toReal_ofReal (inv_pos.mpr ht.1).le, Complex.real_smul, Complex.ofReal_inv,
      div_eq_mul_inv, show s + (t : ℂ)⁻¹ = (1 + s * t) * (t : ℂ)⁻¹ by field_simp; ring,
      mul_inv_rev, inv_inv]
    field_simp
  constructor
  · rw [stieltjes, integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable,
      integrable_withDensity_iff_integrable_smul' hw hf]
    exact (hi.const_mul s).congr ha.symm
  · rw [flux, inner_smul_right, ← he, hv, stieltjes,
      integral_map hm.aemeasurable hg.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hw hf, integral_congr_ae ha,
      integral_const_mul]

/-- Monotone convergence for the Stieltjes kernel. The conclusion is in
the extended nonnegative reals, so it also proves finiteness of the mass. -/
theorem stieltjes_mass (hK : K.IsPositive) (h : ScalarMeasure K x μ) {a : ℝ}
    (ha : Tendsto (fun σ : ℝ => ⟪x, flux K σ x⟫_ℂ) atTop (𝓝 (a : ℂ))) :
    stieltjes μ Set.univ = ENNReal.ofReal a := by
  let σ := fun n : ℕ => (n : ℝ) + 1
  have hp (n : ℕ) : 0 < σ n := by unfold σ; positivity
  have hσ : Tendsto σ atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  let f := fun n τ => σ n / (σ n + τ)
  have ht : Tendsto (fun n => ∫⁻ τ, ENNReal.ofReal (f n τ) ∂stieltjes μ)
      atTop (𝓝 (∫⁻ _τ, (1 : ℝ≥0∞) ∂stieltjes μ)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · intro n
      unfold f
      fun_prop
    · filter_upwards [stieltjes_support h] with τ hτ
      intro i j hij
      have hi := hp i
      have hj := hp j
      have ht := hτ.1
      have hs : σ i ≤ σ j := by unfold σ; gcongr
      apply ENNReal.ofReal_le_ofReal
      exact (div_le_div_iff₀ (by linarith : 0 < σ i + τ) (by linarith : 0 < σ j + τ)).mpr
        (by nlinarith)
    · filter_upwards [stieltjes_support h] with τ hτ
      have h0 : Tendsto (fun n => τ / (σ n + τ)) atTop (𝓝 0) :=
        hσ.atTop_add tendsto_const_nhds |>.const_div_atTop τ
      have h1 : Tendsto (fun n => f n τ) atTop (𝓝 1) := by
        rw [← sub_zero (1 : ℝ)]
        apply (tendsto_const_nhds.sub h0).congr
        intro n
        have hn := (add_pos (hp n) hτ.1).ne'
        unfold f
        field_simp
        ring
      simpa using ENNReal.tendsto_ofReal h1
  rw [lintegral_const, one_mul] at ht
  have he (n : ℕ) :
      ENNReal.ofReal (⟪x, flux K (σ n) x⟫_ℂ).re =
        ∫⁻ τ, ENNReal.ofReal (f n τ) ∂stieltjes μ := by
    obtain ⟨hi, he⟩ := stieltjes_formula hK h (Complex.ofReal_mem_slitPlane.mpr (hp n))
    have hreal : (fun τ : ℝ => RCLike.re ((σ n : ℂ) / (σ n + (τ : ℂ)))) = f n := by
      funext τ
      rw [← Complex.ofReal_add, ← Complex.ofReal_div, RCLike.re_to_complex, Complex.ofReal_re]
    rw [he, ← RCLike.re_to_complex, ← integral_re hi, hreal]
    apply ofReal_integral_eq_lintegral_ofReal
    · change Integrable (f n) (stieltjes μ)
      rw [← hreal]
      exact hi.re
    · filter_upwards [stieltjes_support h] with τ hτ
      exact (div_pos (hp n) (add_pos (hp n) hτ.1)).le
  have ht' := ENNReal.tendsto_ofReal (Complex.continuous_re.continuousAt.tendsto.comp (ha.comp hσ))
  rw [Complex.ofReal_re] at ht'
  exact tendsto_nhds_unique ht (ht'.congr he)

end Measure

/-! ## Assembly of the energy, flux, measure and strictness formulas -/

section Assembly
variable (J : E →L[ℂ] H) (D W : H →L[ℂ] H)

theorem relaxation_eq :
    relaxation J D W = W ∘L (compliance J + compliance D) ∘L adjoint W := by
  rw [← augmented_compliance, relaxation, compliance, adjoint_comp]
  rfl

theorem relaxation_add :
    relaxation J D W = compliance (W ∘L J) + compliance (W ∘L D) := by
  rw [relaxation_eq]
  ext x
  simp only [comp_apply, add_apply, map_add, compliance, adjoint_comp]

theorem relaxation_norm :
    ‖relaxation J D W‖ ≤ ‖W‖ ^ 2 * (‖J‖ ^ 2 + ‖D‖ ^ 2) := by
  have h (T : E →L[ℂ] H) : ‖compliance T‖ ≤ ‖T‖ ^ 2 := by
    simpa [sq, compliance] using T.opNorm_comp_le (adjoint T)
  have hD : ‖compliance D‖ ≤ ‖D‖ ^ 2 := by
    simpa [sq, compliance] using D.opNorm_comp_le (adjoint D)
  rw [relaxation_eq]
  apply (opNorm_comp_le _ _).trans
  calc
    _ ≤ ‖W‖ * ((‖J‖ ^ 2 + ‖D‖ ^ 2) * ‖adjoint W‖) := by
      gcongr
      apply (opNorm_comp_le _ _).trans
      gcongr
      exact (norm_add_le _ _).trans (add_le_add (h J) hD)
    _ = _ := by rw [adjoint.norm_map]; ring

theorem relaxation_strict (hd : J.range.topologicalClosure = ⊤)
    (hw : Function.Injective (adjoint W)) {v : H} (hv : v ≠ 0) :
    0 < (⟪v, relaxation J D W v⟫_ℂ).re := by
  have hn : adjoint W v ≠ 0 := fun h => hv (hw (h.trans (map_zero _).symm))
  rw [relaxation_eq, comp_apply, ← adjoint_inner_left, comp_apply, add_apply, inner_add_right,
    Complex.add_re]
  exact add_pos_of_pos_of_nonneg (compliance_strict J hd hn)
    ((compliance_pos D).re_inner_nonneg_right _)

theorem relaxation_compact (hc : IsCompactOperator J) :
    IsCompactOperator (relaxation J 0 W) := by
  rw [relaxation_eq, show compliance (0 : H →L[ℂ] H) = 0 by ext; simp [compliance], add_zero]
  exact ((compliance_compact J hc).comp_clm (adjoint W)).clm_comp W

/-- A single admissible lift suffices for the mass and inverse square root
formulas. The limit holds for the entire positive real ray. -/
theorem mass_of_lift (hw : Function.Injective W) (v : WithLp 2 (E × H))
    {μ : Measure ℝ} (hm : ScalarMeasure (relaxation J D W) (W (augmented J D v)) μ) :
    let x := W (augmented J D v)
    let a := energy (augmented J D) v
    Tendsto (fun σ : ℝ => ⟪x, flux (relaxation J D W) σ x⟫_ℂ) atTop (𝓝 (a : ℂ)) ∧
    stieltjes μ Set.univ = ENNReal.ofReal a ∧
    ∃ y, (adjoint (augmented J D)).abs y = augmented J D v ∧ ‖y‖ ^ 2 = a := by
  intro x a
  have ht : Tendsto (fun σ : ℝ => ⟪x, flux (relaxation J D W) σ x⟫_ℂ)
      atTop (𝓝 (a : ℂ)) := by
    rw [relaxation_eq]
    exact weighted_limit J D W hw v
  exact ⟨ht, stieltjes_mass (compliance_pos _) hm ht, sqrt_lift _ _⟩

/-- For a difference d as in common_trace, a is the excess over the
rigid form. This combines the weak solution, both response formulas,
the mass, the variational bound and the exact strictness criterion. -/
theorem master_jump (hw : Function.Injective W) (d : E) {μ : Measure ℝ}
    (hm : ScalarMeasure (relaxation J D W) (W (J d)) μ) :
    let K := relaxation J D W
    let x := W (J d)
    let a := excess J D d
    (∀ s ∈ Complex.slitPlane, ∀ w q,
      Weak (W ∘L J) (compliance (W ∘L D)) s x w q →
      (↑(‖w‖ ^ 2) : ℂ) + ⟪x + W (J w), q⟫_ℂ = s * ⟪x, resolvent K s x⟫_ℂ ∧
      s * ⟪x, resolvent K s x⟫_ℂ = ∫ τ : ℝ, s / (s + τ) ∂stieltjes μ) ∧
    Tendsto (fun σ : ℝ => ⟪x, flux K σ x⟫_ℂ) atTop (𝓝 (a : ℂ)) ∧
    stieltjes μ Set.univ = ENNReal.ofReal a ∧
    (∃ y, (adjoint (augmented J D)).abs y = J d ∧ ‖y‖ ^ 2 = a) ∧
    a ≤ ‖d‖ ^ 2 ∧ (a < ‖d‖ ^ 2 ↔ ∃ w : E, J w ∈ D.range ∧ ⟪w, d⟫_ℂ ≠ 0) := by
  intro K x a
  let v := WithLp.toLp 2 (d, (0 : H))
  have he : augmented J D v = J d := by
    change J d + D 0 = J d
    simp
  have h := mass_of_lift J D W hw v (μ := μ)
  dsimp only at h
  rw [he] at h
  obtain ⟨ht, hmass, hy⟩ := h hm
  refine ⟨?_, ht, hmass, hy, excess_le _ _ _, excess_lt_iff _ _ _⟩
  intro s hs w q hq
  have hK : K.IsPositive := compliance_pos _
  constructor
  · have hu := resolvent_unit hK hs
    unfold K at hu ⊢
    rw [relaxation_add] at hu ⊢
    exact weak_energy _ hu hq
  · rw [← inner_smul_right]
    exact (stieltjes_formula hK hm hs).2

end Assembly

/-! ## Coercivity and bounded coupling from lift estimates -/

omit [CompleteSpace E] in
/-- Sectorial coercivity of the divided form on zero-trace perturbations.
The multiplier p is any separating functional normalized by Re p = 1. -/
theorem transmission_coercive (J : E →L[ℂ] H) {L : H →L[ℂ] H} (hL : L.IsPositive)
    {s p : ℂ} (hs : s ∈ Complex.slitPlane) (hp : p.re = 1) (hps : 0 < (p * s).re)
    (w : E) :
    ‖w‖ ^ 2 ≤ (p * (⟪w, w⟫_ℂ + ⟪J w, flux L s (J w)⟫_ℂ)).re := by
  let y := resolvent L s (J w)
  have hy : y + s • L y = J w := resolvent_eq (resolvent_unit hL hs) _
  obtain ⟨a, ha, he⟩ := positive_pair hL y
  change ‖w‖ ^ 2 ≤ (p * (⟪w, w⟫_ℂ + ⟪J w, s • y⟫_ℂ)).re
  rw [← hy, inner_add_left, inner_smul_right, inner_smul_left, inner_smul_right,
    hL.inner_left_eq_inner_right, he, ← mul_assoc (conj s) s, Complex.conj_mul',
    self_pair, self_pair, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    mul_add, mul_add, ← mul_assoc p s]
  simp only [Complex.add_re, Complex.mul_re p (↑(_ : ℝ)), Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, hp, one_mul,
    Complex.mul_re (p * s) (↑(_ : ℝ))]
  linarith [mul_nonneg hps.le (sq_nonneg ‖y‖), mul_nonneg (sq_nonneg ‖s‖) ha]

omit [CompleteSpace H] in
theorem weighted_energy (T : E →L[ℂ] H) (W : H →L[ℂ] H) (hi : Function.Injective W)
    (v : E) : energy (W ∘L T) v = energy T v := by
  have he : (W ∘L T).ker = T.ker := by
    ext x
    change W (T x) = 0 ↔ T x = 0
    rw [← map_zero W, hi.eq_iff, map_zero]
  have hm := harmonic_mem T v
  rw [← he] at hm
  have hh : harmonic (W ∘L T) v = harmonic T v := by
    refine ((harmonic_eq_iff (W ∘L T)).mpr ?_).trans ((harmonic_fixed _).mpr hm)
    rw [comp_apply, comp_apply, trace_harmonic]
  rw [energy, hh]
  rfl

omit [CompleteSpace F] in
/-- A uniform estimate on the cost of lifting the surface jump X v
produces the bounded coupling used in the Fredholm factorization. -/
theorem bounded_coupling (T : E →L[ℂ] H) (W : H →L[ℂ] H) (X : F →L[ℂ] H)
    (hw : Function.Injective W) (hd : (W ∘L T).range.topologicalClosure = ⊤)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ v, ∃ u, T u = X v ∧ energy T u ≤ b * ‖v‖ ^ 2) :
    ∃ C : F →L[ℂ] H, ‖C‖ ^ 2 ≤ b ∧
      ∀ v, (adjoint (W ∘L T)).abs (C v) = W (X v) := by
  let S := (adjoint (W ∘L T)).abs
  have hin : Function.Injective S := by
    have hk := Submodule.topologicalClosure_eq_top_iff.mp hd
    rw [orthogonal_range] at hk
    exact LinearMap.ker_eq_bot.mp ((ker_abs _).trans hk)
  have hl (v : F) : ∃ y, S y = W (X v) ∧ ‖y‖ ≤ Real.sqrt b * ‖v‖ := by
    obtain ⟨u, hu, ha⟩ := h v
    obtain ⟨y, hy, he⟩ := sqrt_lift (W ∘L T) u
    rw [comp_apply, hu] at hy
    rw [weighted_energy T W hw] at he
    refine ⟨y, hy, (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
    rw [he, mul_pow, Real.sq_sqrt hb]
    exact ha
  choose c hc hn using hl
  let L : F →ₗ[ℂ] H :=
    { toFun := c
      map_add' := fun x y => hin (by rw [map_add, hc, hc, hc, map_add, map_add])
      map_smul' := fun a x => hin (by simp only [RingHom.id_apply, map_smul, hc]) }
  let C := L.mkContinuous (Real.sqrt b) hn
  refine ⟨C, ?_, hc⟩
  have he := C.opNorm_le_bound (Real.sqrt_nonneg b) hn
  exact (pow_le_pow_left₀ (norm_nonneg C) he 2).trans_eq (Real.sq_sqrt hb)

/-- The compact inverse R is the Gram operator of the trace. -/
theorem gram_fredholm (K : H →L[ℂ] H) (hK : K.IsPositive)
    (C : F →L[ℂ] H) (T : E →L[ℂ] F) (hc : IsCompactOperator T)
    {g : ℝ} (hg : 0 < g) {s : ℂ} (hs : s ∈ Complex.slitPlane) :
    let P := pencil K C (compliance T) g
    AnalyticAt ℂ P s ∧ (P s).IsFredholm ∧ (P s).index = 0 ∧
      ∀ᶠ z in 𝓝[≠] s, IsUnit (P z) := by
  obtain ⟨h₁, h₂, h₃⟩ := pencil_fredholm C hK hg (compliance_compact T hc) hs
  exact ⟨h₁, h₂, h₃, pencil_isolated C hK hg (compliance_compact T hc) (compliance_pos T) hs⟩

/-! ## Compact relaxation operator and meromorphic continuation -/

section Continuation
variable {K : H →L[ℂ] H}

/-- At a singular point of an identity plus compact map a kernel vector exists. -/
theorem compact_kernel (hc : IsCompactOperator K) (hn : ¬ IsUnit (1 + K)) :
    ∃ v : H, v ≠ 0 ∧ (1 + K) v = 0 := by
  have hm : IsCompactOperator (-K) := hc.neg
  have he : Module.End.HasEigenvalue (-K).toLinearMap 1 := by
    rw [hm.hasEigenvalue_iff_mem_spectrum one_ne_zero, spectrum.mem_iff,
      Algebra.algebraMap_eq_smul_one, one_smul, sub_neg_eq_add]
    exact hn
  obtain ⟨v, hv, hv0⟩ := he.exists_hasEigenvector
  have hv' : -K v = v := by simpa using Module.End.mem_eigenspace_iff.mp hv
  exact ⟨v, hv0, show v + K v = 0 by rw [neg_eq_iff_eq_neg.mp hv', add_neg_cancel]⟩

/-- Adding the kernel projection repairs a normal identity plus compact map. -/
theorem repair_unit (hc : IsCompactOperator K) (hn : IsStarNormal (1 + K)) :
    IsUnit ((1 + K) + (1 + K).ker.starProjection) := by
  let A := 1 + K
  have hfin : FiniteDimensional ℂ A.ker :=
    (unit_add_compact_fredholm isUnit_one hc).finite_ker
  have hP : IsCompactOperator A.ker.starProjection :=
    (isCompactOperator_of_locallyCompactSpace_dom A.ker.orthogonalProjectionOnto).clm_comp
      A.ker.subtypeL
  by_contra hu
  rw [add_assoc] at hu
  obtain ⟨v, hv, he⟩ := compact_kernel (K := K + A.ker.starProjection) (hc.add hP) hu
  rw [← add_assoc] at he
  change A v + A.ker.starProjection v = 0 at he
  have hm : A.ker.starProjection v ∈ A.rangeᗮ :=
    (show A.rangeᗮ = A.ker from hn.orthogonal_range).symm ▸ A.ker.starProjection_apply_mem v
  have ho : ⟪A v, A.ker.starProjection v⟫_ℂ = 0 := hm (A v) ⟨v, rfl⟩
  rw [add_eq_zero_iff_eq_neg.mp he, inner_neg_left, neg_eq_zero, inner_self_eq_zero] at ho
  rw [ho, add_zero] at he
  exact hv ((Submodule.starProjection_eq_self_iff.mpr (show v ∈ A.ker from he)).symm.trans ho)

theorem relaxation_isolated (hc : IsCompactOperator K) (s : ℂ) :
    ∀ᶠ t in 𝓝[≠] s, IsUnit (1 + t • K) := by
  apply isolated_units (T := fun t : ℂ => 1 + t • K) isPreconnected_univ
    (fun _ _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const))
    (fun t _ => ⟨1, t • K, isUnit_one, hc.smul t, rfl⟩)
    (Set.mem_univ (0 : ℂ)) (by simp) (Set.mem_univ s)

/-- A finite-rank correction removes each possible singularity of
I + sK. The inverse has at most a simple pole there. -/
theorem resolvent_meromorphic (hc : IsCompactOperator K) (hK : K.IsPositive)
    (s : ℂ) : MeromorphicAt (resolvent K) s := by
  let P := (1 + s • K).ker.starProjection
  let A := fun z : ℂ => (1 + z • K) + P
  have hn : IsStarNormal (s • K) := by
    rw [isStarNormal_iff, commute_iff_eq, star_smul, hK.isSelfAdjoint.star_eq,
      smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_comm]
  have hu : IsUnit (A s) := repair_unit (K := s • K) (hc.smul _) inferInstance
  have ha : AnalyticAt ℂ A s :=
    (analyticAt_const.add (analyticAt_id.smul analyticAt_const)).add analyticAt_const
  have hi : AnalyticAt ℂ (fun z => Ring.inverse (A z)) s :=
    (analyticAt_inverse (𝕜 := ℂ) hu.unit).comp_of_eq ha rfl
  have hp : P + s • (K * P) = 0 := by
    ext x
    exact (1 + s • K).ker.starProjection_apply_mem x
  have he (z : ℂ) : (1 + z • K) * ((s - z) • (1 : H →L[ℂ] H) + s • P) =
      (s - z) • A z := by
    have hz : s • ((1 + z • K) * P) = (s - z) • P := by
      rw [add_mul, one_mul, smul_mul_assoc, smul_add, smul_comm s z,
        show s • (K * P) = -P from eq_neg_of_add_eq_zero_left (add_comm .. |>.trans hp),
        sub_smul, smul_neg, sub_eq_add_neg]
    rw [mul_add, mul_smul_comm, mul_one, mul_smul_comm, hz, ← smul_add]
  let G := fun z : ℂ => ((s - z) • (1 : H →L[ℂ] H) + s • P) * Ring.inverse (A z)
  have hG : AnalyticAt ℂ G s :=
    (((analyticAt_const.sub analyticAt_id).smul analyticAt_const).add analyticAt_const).mul hi
  have hM : MeromorphicAt (fun z : ℂ => (s - z)⁻¹ • G z) s :=
    (analyticAt_const.sub analyticAt_id).meromorphicAt.inv.smul hG.meromorphicAt
  apply hM.congr
  filter_upwards [relaxation_isolated hc s, self_mem_nhdsWithin,
    (ha.continuousAt.eventually (Units.isOpen.eventually_mem hu)).filter_mono
      nhdsWithin_le_nhds] with z hreg hz hunit
  have hsz : s - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  apply hreg.mul_right_inj.mp
  unfold G resolvent
  rw [mul_smul_comm, ← mul_assoc, he, smul_mul_assoc, Ring.mul_inverse_cancel _ hunit,
    inv_smul_smul₀ hsz, Ring.mul_inverse_cancel _ hreg]

theorem meromorphic_linear {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (L : V →L[ℂ] Y) {f : ℂ → V} {s : ℂ} (h : MeromorphicAt f s) :
    MeromorphicAt (fun z => L (f z)) s := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by simp only [← map_smul]; exact (L.analyticAt _).comp hn⟩

/-- For compact K the full pencil is meromorphic, and Fredholm of index
zero wherever I + sK is a unit, including regular negative real points. -/
theorem compact_continuation (hK : K.IsPositive) (hc : IsCompactOperator K)
    (C : F →L[ℂ] H) {R : F →L[ℂ] F} (hR : IsCompactOperator R) {g : ℝ} (hg : 0 < g)
    (s : ℂ) :
    MeromorphicAt (pencil K C R g) s ∧
    (IsUnit (1 + s • K) → AnalyticAt ℂ (pencil K C R g) s ∧
      (pencil K C R g s).IsFredholm ∧ (pencil K C R g s).index = 0) := by
  constructor
  · have h := resolvent_meromorphic hc hK s
    have ha : MeromorphicAt (fun z => K * resolvent K z) s :=
      meromorphic_linear (compL ℂ H H H K) h
    have hb : MeromorphicAt (fun z => (z • (K * resolvent K z)) ∘L C) s :=
      meromorphic_linear ((compL ℂ F H H).flip C) ((MeromorphicAt.id s).smul ha)
    have hm : MeromorphicAt (material K C) s :=
      (MeromorphicAt.const 1 s).add (meromorphic_linear (compL ℂ F H F (adjoint C)) hb)
    exact ((MeromorphicAt.const (g : ℂ) s).smul hm).add
      ((analyticAt_id.pow 2).meromorphicAt.smul (MeromorphicAt.const R s))
  · intro hu
    refine ⟨pencil_analytic K C R g hu, ?_⟩
    let B := adjoint C ∘L (s • (K * resolvent K s)) ∘L C
    have hb : IsCompactOperator B := by
      have h₁ : IsCompactOperator (s • (K * resolvent K s)) :=
        (hc.comp_clm (resolvent K s)).smul s
      exact (h₁.comp_clm C).clm_comp (adjoint C)
    have h₀ : IsUnit ((g : ℂ) • (1 : F →L[ℂ] F)) :=
      IsUnit.smul (Units.mk0 (g : ℂ) (by exact_mod_cast hg.ne')) isUnit_one
    have h₂ : IsCompactOperator ((g : ℂ) • B + s ^ 2 • R) :=
      (hb.smul (g : ℂ)).add (hR.smul _)
    change ((g : ℂ) • (1 + B) + s ^ 2 • R).IsFredholm ∧
      ((g : ℂ) • (1 + B) + s ^ 2 • R).index = 0
    rw [smul_add, add_assoc]
    exact ⟨unit_add_compact_fredholm h₀ h₂, unit_add_compact_index h₀ h₂⟩

end Continuation

/-- With an L² flux g, admissible jumps dense in the inertia range
suffice for the familiar square-root strictness test. -/
theorem strict_flux (J : E →L[ℂ] H) (D : H →L[ℂ] H) {d : E} {g : H}
    (hg : ∀ w, ⟪w, d⟫_ℂ = ⟪J w, g⟫_ℂ)
    (hd : D.range ≤ (J.range ⊓ D.range).topologicalClosure) :
    excess J D d < ‖d‖ ^ 2 ↔ adjoint D g ≠ 0 := by
  rw [excess_lt_iff]
  constructor
  · rintro ⟨w, ⟨y, hy⟩, hw⟩ h0
    change D y = J w at hy
    exact hw (by rw [hg, ← hy, ← adjoint_inner_right, h0, inner_zero_right])
  · contrapose!
    intro h
    have hc : IsClosed {y : H | ⟪y, g⟫_ℂ = 0} :=
      isClosed_eq (by fun_prop) continuous_const
    have hs : ((J.range ⊓ D.range : Submodule ℂ H) : Set H) ⊆ {y | ⟪y, g⟫_ℂ = 0} := by
      rintro y ⟨⟨w, rfl⟩, hw⟩
      exact (hg w).symm.trans (h w hw)
    apply ext_inner_left ℂ
    intro y
    rw [adjoint_inner_right, inner_zero_right]
    exact closure_minimal hs hc (hd (show D y ∈ D.range from ⟨y, rfl⟩))

/-- The only possible singularities of the compact continuation are
negative reciprocals of positive eigenvalues. -/
theorem relaxation_pole_location {K : H →L[ℂ] H} (hc : IsCompactOperator K)
    (hK : K.IsPositive) {s : ℂ} (hn : ¬ IsUnit (1 + s • K)) :
    ∃ t : ℝ, 0 < t ∧ s = -(t : ℂ)⁻¹ ∧ ∃ v : H, v ≠ 0 ∧ K v = (t : ℂ) • v := by
  have hs : s ≠ 0 := fun h => hn (by simp [h])
  have hneg : ¬ (0 < s.re ∨ s.im ≠ 0) :=
    fun h => hn (resolvent_unit hK (Complex.mem_slitPlane_iff.mpr h))
  push Not at hneg
  have he : (s.re : ℂ) = s := Complex.ext rfl (by simp [hneg.2])
  have hl : s.re < 0 := hneg.1.lt_of_ne fun h => hs (by rw [← he, h, Complex.ofReal_zero])
  obtain ⟨v, hv, h⟩ := compact_kernel (K := s • K) (hc.smul _) hn
  change v + s • K v = 0 at h
  refine ⟨-(s.re)⁻¹, by rw [← inv_neg]; exact inv_pos.mpr (neg_pos.mpr hl), ?_, v, hv, ?_⟩
  · rw [Complex.ofReal_neg, Complex.ofReal_inv, he, inv_neg, inv_inv, neg_neg]
  · have hv' : s • K v = -v := eq_neg_of_add_eq_zero_left (add_comm .. |>.trans h)
    rw [Complex.ofReal_neg, Complex.ofReal_inv, he, neg_smul, ← smul_neg, ← hv',
      inv_smul_smul₀ hs]

omit [CompleteSpace F] in
/-- The two routes to a uniform lift estimate. The submerged route
uses an energy bound for common-trace differences. The slit route only
uses a jump bound for the rigid extension and uniform inertia. -/
theorem lift_bound (J : E →L[ℂ] H) (D : H →L[ℂ] H) (X : F →L[ℂ] H) {b : ℝ}
    (hb : (∀ v, ∃ d, J d = X v ∧ ‖d‖ ^ 2 ≤ b * ‖v‖ ^ 2) ∨
      ∃ l c : ℝ, UniformInertia D l ∧ c ^ 2 / l ≤ b ∧
        ∀ v, ‖X v‖ ^ 2 ≤ c ^ 2 * ‖v‖ ^ 2) :
    ∀ v, ∃ u, augmented J D u = X v ∧ energy (augmented J D) u ≤ b * ‖v‖ ^ 2 := by
  intro v
  rcases hb with h | ⟨l, c, h, hc, ht⟩
  · obtain ⟨d, he, hd⟩ := h v
    refine ⟨WithLp.toLp 2 (d, 0), ?_, (excess_le J D d).trans hd⟩
    change J d + D 0 = X v
    rw [map_zero, add_zero, he]
  · obtain ⟨u, he⟩ := slit_lift J D h (X v)
    exact ⟨u, he, (slit_tightening J D h (C := c) (A := ‖v‖ ^ 2) u
      (by rw [he]; exact ht v)).trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))⟩

/-- From a normalized jump X and a uniform lift estimate to a single
bounded coupling, the rescaled form identity and analytic Fredholmness. -/
theorem coupled_pencil (T : E →L[ℂ] H) (W : H →L[ℂ] H) (X : F →L[ℂ] H)
    (hw : Function.Injective W) (hd : (W ∘L T).range.topologicalClosure = ⊤)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ v, ∃ u, T u = X v ∧ energy T u ≤ b * ‖v‖ ^ 2)
    {R : F →L[ℂ] F} (hc : IsCompactOperator R) (hR : R.IsPositive)
    {g : ℝ} (hg : 0 < g) :
    let K := compliance (W ∘L T)
    ∃ C : F →L[ℂ] H, ‖C‖ ^ 2 ≤ b ∧ ∀ s ∈ Complex.slitPlane,
      (∀ u v, ⟪u, pencil K C R g s v⟫_ℂ =
        g * (⟪u, v⟫_ℂ + ⟪W (X u), flux K s (W (X v))⟫_ℂ) + s ^ 2 * ⟪u, R v⟫_ℂ) ∧
      AnalyticAt ℂ (pencil K C R g) s ∧ (pencil K C R g s).IsFredholm ∧
      (pencil K C R g s).index = 0 ∧ ∀ᶠ z in 𝓝[≠] s, IsUnit (pencil K C R g z) := by
  intro K
  obtain ⟨C, hC, he⟩ := bounded_coupling T W X hw hd hb h
  refine ⟨C, hC, fun s hs => ?_⟩
  have hk : K.IsPositive := compliance_pos _
  obtain ⟨ha, hf, hi⟩ := pencil_fredholm C hk hg hc hs
  refine ⟨?_, ha, hf, hi, pencil_isolated C hk hg hc hR hs⟩
  intro u v
  have hsq : (adjoint (W ∘L T)).abs ∘L (adjoint (W ∘L T)).abs = K := by
    rw [abs_comp_abs, adjoint_adjoint]
    rfl
  rw [pencil, add_apply, smul_apply, smul_apply, inner_add_right, inner_smul_right,
    inner_smul_right, material_pair K C _ (isSelfAdjoint_abs _) hsq (resolvent_unit hk hs), he, he]

omit [CompleteSpace F] in
/-- In the common trace domain the total inertial energy lies below
the unbaffled energy, with strictness tested against the unbaffled flux.
The mass is finite before passing to its real value. -/
theorem inertial_energy (T : E →L[ℂ] F) (J : E →L[ℂ] H) (D W : H →L[ℂ] H)
    (hw : Function.Injective W) (u : E) (hu : J u = 0)
    (hmin : ∀ w : E, T w = 0 → J w = 0 → ⟪w, u⟫_ℂ = 0)
    {μ : Measure ℝ} (hm : ScalarMeasure (relaxation (J.domRestrict T.ker) D W)
      (W (J (harmonic T u))) μ) :
    let a := energy T u + (stieltjes μ Set.univ).toReal
    IsFiniteMeasure (stieltjes μ) ∧ a ≤ ‖u‖ ^ 2 ∧
      (a < ‖u‖ ^ 2 ↔ ∃ w : E, T w = 0 ∧ J w ∈ D.range ∧ ⟪w, u⟫_ℂ ≠ 0) ∧
      (D = 0 → a = ‖u‖ ^ 2) := by
  intro a
  obtain ⟨d, hd, ho, he, hp⟩ := common_trace T J u hu hmin
  rw [← hd] at hm
  obtain ⟨_, _, hmass, _, hle, hlt⟩ := master_jump _ D W hw d hm
  have ha : a = energy T u + excess (J.domRestrict T.ker) D d := by
    unfold a
    rw [hmass, ENNReal.toReal_ofReal (by unfold excess energy; positivity)]
  refine ⟨⟨by rw [hmass]; exact ENNReal.ofReal_lt_top⟩, ?_, ?_, ?_⟩
  · rw [he, ha]
    exact add_le_add_right hle _
  · rw [he, ha, add_lt_add_iff_left, hlt]
    constructor
    · rintro ⟨w, hw', hne⟩
      rw [hp, neg_ne_zero] at hne
      exact ⟨w, w.property, hw', hne⟩
    · rintro ⟨w, ht, hw', hne⟩
      exact ⟨⟨w, ht⟩, hw', by rw [hp, neg_ne_zero]; exact hne⟩
  · intro h
    rw [ha, h, zero_inertia _ ho, ← he]

/-! ## Concrete checks -/

section Examples

/-- A nonzero pore datum with both compliance and inertia present. -/
theorem scalar_example :
    let J := (1 : ℂ →L[ℂ] ℂ)
    let μ := Measure.dirac (2 : ℝ)
    ScalarMeasure (relaxation J J J) (J (J 1)) μ ∧
      stieltjes μ Set.univ = ENNReal.ofReal (excess J J 1) ∧
      excess J J 1 < 1 ∧ excess J J 1 ≤ 1 / 2 := by
  intro J μ
  have hJ : Function.Injective J := Function.injective_id
  have hK : relaxation J J J = algebraMap ℂ (ℂ →L[ℂ] ℂ) (↑(2 : ℝ)) := by
    rw [relaxation_add]
    simp [J, compliance, Algebra.algebraMap_eq_smul_one, two_smul]
    rfl
  have hm : ScalarMeasure (relaxation J J J) (J (J 1)) μ := by
    rw [hK]
    constructor
    · simp [μ, ae_dirac_eq, Algebra.algebraMap_eq_smul_one, norm_smul]
    · intro f _
      refine ⟨integrable_dirac (by finiteness), ?_⟩
      change ⟪(1 : ℂ), cfc f (algebraMap ℂ (ℂ →L[ℂ] ℂ) (↑(2 : ℝ))) 1⟫_ℂ =
        ∫ t : ℝ, f t ∂Measure.dirac (2 : ℝ)
      rw [integral_dirac, cfc_algebraMap, Algebra.algebraMap_eq_smul_one]
      simp
  have h := master_jump J J J hJ 1 hm
  have hi : UniformInertia J 1 := ⟨one_pos, fun x => ⟨x, rfl, by simp⟩⟩
  have ht := tightening J J hi (c := 1) one_pos 1 (by simp [J])
  have hle : excess J J 1 ≤ 1 / 2 := by norm_num at ht; exact ht
  exact ⟨hm, h.2.2.1, by linarith, hle⟩

/-- The rigid pencil on a single surface mode has an actual isolated
singular point at i. -/
theorem mode_example :
    let P := pencil (1 : ℂ →L[ℂ] ℂ) 0 (1 : ℂ →L[ℂ] ℂ) 1
    P Complex.I 1 = 0 ∧ (P Complex.I).IsFredholm ∧
    (P Complex.I).index = 0 ∧ ∀ᶠ z in 𝓝[≠] Complex.I, IsUnit (P z) := by
  intro P
  have hs : Complex.I ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
  have hc : IsCompactOperator (1 : ℂ →L[ℂ] ℂ) := isCompactOperator_of_locallyCompactSpace_dom _
  have h := pencil_fredholm (0 : ℂ →L[ℂ] ℂ) (K := 1) isPositive_one one_pos hc hs
  refine ⟨?_, h.2.1, h.2.2, pencil_isolated _ isPositive_one one_pos hc isPositive_one hs⟩
  simp [P, pencil, material]

/-- An infinite-dimensional instance with identity coupling and a
nonzero rank-one rigid compliance whenever u is nonzero. -/
theorem arbitrary_dimension_example (u : H) :
    let I : H →L[ℂ] H := 1
    let R := compliance (ContinuousLinearMap.toSpanSingleton ℂ u)
    ∀ s ∈ Complex.slitPlane, (pencil I I R 1 s).IsFredholm ∧
      (pencil I I R 1 s).index = 0 ∧ ∀ᶠ z in 𝓝[≠] s, IsUnit (pencil I I R 1 z) := by
  intro I R s hs
  exact (gram_fredholm I isPositive_one I (ContinuousLinearMap.toSpanSingleton ℂ u)
    (isCompactOperator_of_locallyCompactSpace_rng _) one_pos hs).2

example (u : lp (fun _ : ℕ => ℂ) 2) :
    let I : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 := 1
    let R := compliance (ContinuousLinearMap.toSpanSingleton ℂ u)
    (pencil I I R 1 Complex.I).index = 0 :=
  (arbitrary_dimension_example u Complex.I (by simp [Complex.mem_slitPlane_iff])).2.1

end Examples

end Sloshing.Master
