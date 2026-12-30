-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Coincidence
public import Sloshing.Master

public import Sloshing.Definitions

@[expose] public section
noncomputable section
namespace Sloshing.Gap

/-! # Corollary 1, full-space relaxation gap
Version 1.00, 20261229. The jump operator acts on the Hilbert space with
Dirichlet norm. No azimuthal restriction is made on either Hilbert space. -/

open Filter Topology Set MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ComplexOrder CStarAlgebra NNReal

variable {E H D V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

variable {J : E →L[ℂ] H} {c : Disk.Cylinder ι} {i₁ : ι} {γ t u : ℝ}

namespace Comparison
omit [CompleteSpace E] [CompleteSpace H]
variable (P : Comparison J c D V)

def mean : H →ₗ[ℂ] ℂ :=
  (innerₛₗ ℂ (P.basis none)).comp P.extend.toLinearMap

def weight (w : E) (i : ι) : ℝ := ‖⟪P.basis (some i), P.extend (J w)⟫_ℂ‖ ^ 2

theorem parseval (w : E) (h : P.mean (J w) = 0) :
    HasSum (P.weight w) (‖J w‖ ^ 2) := by
  have hs := P.basis.hasSum_norm_inner_sq (P.extend (J w))
  rw [P.extend.norm_map] at hs
  change ⟪P.basis none, P.extend (J w)⟫_ℂ = 0 at h
  exact (Option.some_injective ι |>.hasSum_iff (fun j hj => by
    cases j with
    | none => simp [h]
    | some i => exact (hj ⟨i, rfl⟩).elim)).mpr hs

/-- Bessel's inequality supplies the full-disk energy comparison even for
a non-minimal slit representative. -/
theorem energy (w : E) :
    ∃ b ≤ ‖w‖ ^ 2, HasSum (fun i => P.weight w i / (c.mode i).C) b := by
  have hb := P.ortho.tsum_inner_products_le (P.inclusion w)
  rw [P.inclusion.norm_map] at hb
  refine ⟨_, hb, ?_⟩
  refine (P.ortho.inner_products_summable (P.inclusion w)).hasSum.congr_fun ?_
  intro i
  have hp := (c.mode i).C_pos
  rw [weight, P.mode, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt hp.le]
  field_simp

end Comparison

/-- Weak eigenvector in Dirichlet coordinates, parameterized by compliance. -/
def Eigen (J : E →L[ℂ] H) (t : ℝ) (x : E) : Prop :=
  x ≠ 0 ∧ adjoint J (J x) = (t : ℂ) • x

variable {x y : E}

omit [CompleteSpace E] [CompleteSpace H] in
theorem first_bound (J : E →L[ℂ] H) (w : E) :
    first J * ‖J w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  rcases eq_zero_or_norm_pos J with h|h
  · simp [h, first]
  rw [first, inv_mul_le_iff₀ (pow_pos h 2), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (J.le_opNorm w) _

theorem lift_eigen {v : H} (ht : 0 < t) (hv : v ≠ 0)
    (he : Master.compliance J v = (t : ℂ) • v) : Eigen J t (adjoint J v) := by
  change J (adjoint J v) = _ at he
  refine ⟨fun h => ?_, by rw [he, map_smul]⟩
  rw [h, map_zero] at he
  exact smul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') hv he.symm

theorem top_vector (hc : IsCompactOperator J) (hn : J ≠ 0) :
    ∃ v : H, v ≠ 0 ∧ Master.compliance J v = ((‖J‖ ^ 2 : ℝ) : ℂ) • v := by
  have : Nontrivial H := by
    by_contra! h
    exact hn (Subsingleton.elim _ _)
  have hnorm : ‖Master.compliance J‖ = ‖J‖ ^ 2 := by
    simpa [Master.compliance, sq] using norm_adjoint_comp_self (adjoint J)
  have hs := CStarAlgebra.norm_mem_spectrum_of_nonneg (Master.compliance J)
    (Master.compliance_pos J).nonneg
  rw [hnorm] at hs
  have hm : ((‖J‖ ^ 2 : ℝ) : ℂ) ∈ spectrum ℂ (Master.compliance J) :=
    spectrum.algebraMap_mem ℂ hs
  have he := ((Master.compliance_compact J hc).hasEigenvalue_iff_mem_spectrum
    (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)))).mpr hm
  obtain ⟨v, hv, hne⟩ := he.exists_hasEigenvector
  exact ⟨v, hne, Module.End.mem_eigenspace_iff.mp hv⟩

theorem Eigen.mass (hx : Eigen J t x) : ‖J x‖ ^ 2 = t * ‖x‖ ^ 2 := by
  rw [apply_norm_sq_eq_inner_adjoint_left, comp_apply, hx.2,
    inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]
  change ((t : ℂ) * (‖x‖ : ℂ) ^ 2).re = _
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem Eigen.orthogonal (hx : Eigen J t x) (hy : Eigen J u y) (hne : t ≠ u) :
    ⟪x, y⟫_ℂ = 0 := by
  have he : ⟪adjoint J (J x), y⟫_ℂ = ⟪x, adjoint J (J y)⟫_ℂ := by
    rw [adjoint_inner_left, adjoint_inner_right]
  rw [hx.2, hy.2, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at he
  exact (mul_eq_mul_right_iff.mp he).resolve_left (Complex.ofReal_injective.ne hne)

/-- Codimension-one min-max in the two-dimensional trial space. The
orthogonality hypothesis allows equality of the two compliances. -/
theorem minmax (mean : H →ₗ[ℂ] ℂ) (hx : Eigen J t x) (hy : Eigen J u y)
    (ho : ⟪x, y⟫_ℂ = 0) (hu : 0 < u) (hle : u ≤ t) (l : ℝ)
    (hb : ∀ w, mean (J w) = 0 → l * ‖J w‖ ^ 2 ≤ ‖w‖ ^ 2) : l ≤ u⁻¹ := by
  by_contra! h
  have hl := (inv_pos.mpr hu).trans h
  have hlt : 1 < l * u := (inv_lt_iff_one_lt_mul₀ hu).mp h
  have hxlt : ‖x‖ ^ 2 < l * ‖J x‖ ^ 2 := by
    rw [hx.mass, ← mul_assoc]
    exact lt_mul_of_one_lt_left (pow_pos (norm_pos_iff.mpr hx.1) _)
      (hlt.trans_le (mul_le_mul_of_nonneg_left hle hl.le))
  by_cases hm : mean (J x) = 0
  · exact hxlt.not_ge (hb x hm)
  let a := -(mean (J y) / mean (J x))
  have hm' : mean (J (a • x + y)) = 0 := by
    rw [map_add, map_smul, map_add, map_smul, smul_eq_mul]
    simp [a, hm]
  have ho' : ⟪J x, J y⟫_ℂ = 0 := by
    rw [← adjoint_inner_left, hx.2, inner_smul_left, ho, mul_zero]
  have hh := hb _ hm'
  rw [map_add, map_smul, sq, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (by
      rw [inner_smul_left, ho', mul_zero] : ⟪a • J x, J y⟫_ℂ = 0),
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (by
      rw [inner_smul_left, ho, mul_zero] : ⟪a • x, y⟫_ℂ = 0),
    ← sq, ← sq, ← sq, ← sq, norm_smul, norm_smul, mul_pow, mul_pow,
    mul_add, mul_left_comm l] at hh
  have hylt : ‖y‖ ^ 2 < l * ‖J y‖ ^ 2 := by
    rw [hy.mass, ← mul_assoc]
    exact lt_mul_of_one_lt_left (pow_pos (norm_pos_iff.mpr hy.1) _) hlt
  exact (add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left hxlt.le (sq_nonneg ‖a‖)) hylt).not_ge hh

omit [CompleteSpace E] [CompleteSpace H] in
theorem compliance_bound (hk : ∀ i, c.k i₁ ≤ c.k i) (i : ι) :
    0 < (c.mode i).C ∧ (c.mode i).C ≤ (c.mode i₁).C := by
  refine ⟨(c.mode i).C_pos, ?_⟩
  rcases (hk i).eq_or_lt with he|hl
  · simp only [Disk.Mode.C, Disk.Mode.a, Disk.Mode.l, Disk.Cylinder.mode, he, le_refl]
  exact (Coincidence.compliance_lt hl).le

/-- In particular take x and y to be eigenvectors one and two, counted
with multiplicity. The result also bounds every later mode. -/
theorem second_relaxation (P : Comparison J c D V) (hk : ∀ i, c.k i₁ ≤ c.k i)
    (hg : 0 < γ) (hx : Eigen J t x) (hy : Eigen J u y) (ho : ⟪x, y⟫_ℂ = 0)
    (hu : 0 < u) (hle : u ≤ t) :
    γ / (c.mode i₁).C ≤ γ * u⁻¹ := by
  refine Radial.second_relaxation (J := {w : E // P.mean (J w) = 0})
    (c.mode i₁).C_pos hg (fun i => (c.mode i).C) (compliance_bound hk)
    (fun w => P.weight w.val) (fun _ _ => sq_nonneg _)
    (fun w => ‖J w.val‖ ^ 2) (fun w => ‖w.val‖ ^ 2)
    (fun w => P.parseval w.val w.property) (fun w => P.energy w.val) ?_
  exact fun l hb => minmax P.mean hx hy ho hu hle l fun w hm => hb ⟨w, hm⟩

section CourantFischer

open Submodule

/-- Remove one top direction in Dirichlet coordinates. -/
def restriction (J : E →L[ℂ] H) (x : E) : (ℂ ∙ x)ᗮ →L[ℂ] H :=
  J.comp (ℂ ∙ x)ᗮ.subtypeL

/-- Lower bounds for the Rayleigh quotient after one homogeneous linear
condition on the jumps. Allowing a redundant condition does not change the maximum. -/
def levels (J : E →L[ℂ] H) : Set ℝ :=
  {l | ∃ m : H →ₗ[ℂ] ℂ, ∀ w, m (J w) = 0 → l * ‖J w‖ ^ 2 ≤ ‖w‖ ^ 2}

theorem Eigen.of_restriction (hx : Eigen J t x)
    {z : (ℂ ∙ x)ᗮ} (hz : Eigen (restriction J x) u z) : Eigen J u (z : E) := by
  have hm : adjoint J (J z) ∈ (ℂ ∙ x)ᗮ := by
    rw [mem_orthogonal_singleton_iff_inner_right, adjoint_inner_right, ← adjoint_inner_left,
      hx.2, inner_smul_left, mem_orthogonal_singleton_iff_inner_right.mp z.property, mul_zero]
  refine ⟨fun he => hz.1 (Subtype.ext he), ?_⟩
  have he := hz.2
  rw [restriction, adjoint_comp, adjoint_subtypeL, comp_apply] at he
  have he' := congrArg (fun v : (ℂ ∙ x)ᗮ => (v : E)) he
  change (ℂ ∙ x)ᗮ.starProjection (adjoint J (J z)) = (u : ℂ) • (z : E) at he'
  rwa [starProjection_eq_self_iff.mpr hm] at he'

/-- A nonzero restricted operator is precisely the additional rank
needed for a second mode. Compactness attains the maximum again. -/
theorem second_vector (hc : IsCompactOperator J) (hx : Eigen J (‖J‖ ^ 2) x)
    (hr : restriction J x ≠ 0) :
    ∃ y : E, Eigen J (‖restriction J x‖ ^ 2) y ∧ ⟪x, y⟫_ℂ = 0 := by
  have hc' : IsCompactOperator (restriction J x) := hc.comp_clm (ℂ ∙ x)ᗮ.subtypeL
  obtain ⟨v, hv, he⟩ := top_vector hc' hr
  have hz := lift_eigen (pow_pos (norm_pos_iff.mpr hr) 2) hv he
  exact ⟨_, hx.of_restriction hz,
    mem_orthogonal_singleton_iff_inner_right.mp (adjoint (restriction J x) v).property⟩

omit [CompleteSpace E] [CompleteSpace H] in
theorem norm_restriction_le (J : E →L[ℂ] H) (x : E) : ‖restriction J x‖ ≤ ‖J‖ :=
  (restriction J x).opNorm_le_bound (norm_nonneg _) fun z => J.le_opNorm z

omit [CompleteSpace E] [CompleteSpace H] in
private theorem jump_pos (L : E →L[ℂ] H) (hn : L ≠ 0) : 0 < ‖L‖ :=
  norm_pos_iff.mpr hn

/-- Actual second Courant–Fischer value. Both the variational maximum and
the eigenvector realizing the reciprocal restricted norm are attained. -/
theorem courant_fischer (hc : IsCompactOperator J) (hx : Eigen J (‖J‖ ^ 2) x)
    (hr : restriction J x ≠ 0) :
    IsGreatest (levels J) (first (restriction J x)) := by
  obtain ⟨y, hy, ho⟩ := second_vector hc hx hr
  have hrpos := jump_pos (restriction J x) hr
  constructor
  · refine ⟨innerₛₗ ℂ (J x), fun w hw => ?_⟩
    change ⟪J x, J w⟫_ℂ = 0 at hw
    rw [← adjoint_inner_left, hx.2, inner_smul_left, Complex.conj_ofReal] at hw
    have hp := hrpos.trans_le (norm_restriction_le J x)
    have ho' := (mul_eq_zero.mp hw).resolve_left
      (Complex.ofReal_ne_zero.mpr (pow_pos hp 2).ne')
    exact first_bound (restriction J x) ⟨w, mem_orthogonal_singleton_iff_inner_right.mpr ho'⟩
  · rintro l ⟨m, hb⟩
    exact minmax m hx hy ho (pow_pos hrpos 2)
      (pow_le_pow_left₀ (norm_nonneg (restriction J x)) (norm_restriction_le J x) 2) l hb

theorem second_bound (P : Comparison J c D V) (hk : ∀ i, c.k i₁ ≤ c.k i)
    (hc : IsCompactOperator J) (hx : Eigen J (‖J‖ ^ 2) x)
    (hr : restriction J x ≠ 0) (hg : 0 < γ) :
    γ / (c.mode i₁).C ≤ γ * first (restriction J x) := by
  obtain ⟨y, hy, ho⟩ := second_vector hc hx hr
  exact second_relaxation P hk hg hx hy ho (pow_pos (norm_pos_iff.mpr hr) 2)
    (pow_le_pow_left₀ (norm_nonneg (restriction J x)) (norm_restriction_le J x) 2)

end CourantFischer

/-- The Fredholm alternative accounts for every point, including any
putative non-eigenvalue obstruction to invertibility. -/
theorem spectrum_vector (hc : IsCompactOperator J) {s : ℝ} (hg : 0 < γ)
    (hs : s ∈ fullSpectrum J γ) :
    ∃ t : ℝ, 0 < t ∧ s = -(γ * t⁻¹) ∧ ∃ x, Eigen J t x := by
  change ¬ IsUnit (1 + (s : ℂ) • ((γ : ℂ)⁻¹ • Master.compliance J)) at hs
  rw [smul_smul, ← div_eq_mul_inv, ← Complex.ofReal_div] at hs
  obtain ⟨t, ht, he, v, hv, hev⟩ := Master.relaxation_pole_location
    (Master.compliance_compact J hc) (Master.compliance_pos J) hs
  refine ⟨t, ht, ?_, _, lift_eigen ht hv hev⟩
  have he' : s / γ = -t⁻¹ := by exact_mod_cast he
  rw [(div_eq_iff hg.ne').mp he']
  ring

theorem first_mem (hc : IsCompactOperator J) (hn : J ≠ 0) (hg : 0 < γ) :
    -(γ * first J) ∈ fullSpectrum J γ := by
  obtain ⟨v, hv, he⟩ := top_vector hc hn
  intro h
  have hinj := (ContinuousLinearMap.isUnit_iff_bijective.mp h).injective
  apply hv
  apply hinj
  rw [map_zero]
  simp only [add_apply, smul_apply, he, smul_smul, first,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_inv]
  have h₁ : (γ : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have h₂ : ((‖J‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))
  rw [show -(↑γ * ((↑(‖J‖ ^ 2 : ℝ) : ℂ))⁻¹) * (↑γ)⁻¹ * (↑(‖J‖ ^ 2 : ℝ) : ℂ) =
    (-1 : ℂ) by field_simp]
  simp

/-- No enumeration of the spectrum or simplicity assumption is needed. -/
theorem exclusion (P : Comparison J c D V) (hk : ∀ i, c.k i₁ ≤ c.k i)
    (hc : IsCompactOperator J) (hn : J ≠ 0) (hg : 0 < γ) :
    Disjoint (Ioo (-(γ / (c.mode i₁).C)) (-(γ * first J))) (fullSpectrum J γ) := by
  obtain ⟨v, hv, he⟩ := top_vector hc hn
  have ht := pow_pos (norm_pos_iff.mpr hn) 2
  have hx := lift_eigen ht hv he
  refine Set.disjoint_left.mpr fun s hs hspec => ?_
  obtain ⟨u, hu, rfl, y, hy⟩ := spectrum_vector hc hg hspec
  obtain ⟨ha, hb⟩ := hs
  have hlt : u < ‖J‖ ^ 2 := (inv_lt_inv₀ ht hu).mp
    ((mul_lt_mul_iff_right₀ hg).mp (neg_lt_neg_iff.mp hb))
  exact (neg_lt_neg_iff.mp ha).not_ge
    (second_relaxation P hk hg hx hy (hx.orthogonal hy hlt.ne') hu hlt.le)

/-- Identifies the bounded resolvent test with the reciprocal of the
ordinary complex spectrum. Zero in the compact spectrum gives no finite rate. -/
theorem fullSpectrum_iff {s : ℝ} (hs : s ≠ 0) :
    s ∈ fullSpectrum J γ ↔
      (-(s : ℂ))⁻¹ ∈ spectrum ℂ ((γ : ℂ)⁻¹ • Master.compliance J) := by
  let K := (γ : ℂ)⁻¹ • Master.compliance J
  have hn : -(s : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hs)
  change ¬ IsUnit (1 + (s : ℂ) • K) ↔ (-(s : ℂ))⁻¹ ∈ spectrum ℂ K
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    ← isUnit_smul_iff (Units.mk0 (-(s : ℂ)) hn) ((-(s : ℂ))⁻¹ • 1 - K),
    Units.smul_def, Units.val_mk0, smul_sub, smul_inv_smul₀ hn, neg_smul, sub_neg_eq_add]

/-- There are no slower rates than the first one. -/
theorem slowest (hc : IsCompactOperator J) (hg : 0 < γ)
    {s : ℝ} (h : s ∈ fullSpectrum J γ) : s ≤ -(γ * first J) := by
  obtain ⟨t, ht, rfl, x, hx⟩ := spectrum_vector hc hg h
  have hb := first_bound J x
  rw [hx.mass, ← mul_assoc] at hb
  apply neg_le_neg
  apply mul_le_mul_of_nonneg_left _ hg.le
  rw [← one_div, le_div_iff₀ ht]
  exact (mul_le_mul_iff_left₀ (pow_pos (norm_pos_iff.mpr hx.1) 2)).mp
    (by rw [one_mul]; exact hb)

/-! ## Lower-chamber trial in coordinates centered at the aperture -/

open Metric
open scoped ContDiff

theorem smooth (e : ℝ) : ContDiff ℝ ∞ (cutoff e) := by
  unfold cutoff
  fun_prop

variable {e R : ℝ} {p : Space}

theorem inside (he : 0 < e) (hp : ‖p‖ ≤ e) : cutoff e p = 0 := by
  have h : e⁻¹ • p ∈ closedBall (0 : Space) bump.rIn := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr he).le,
      inv_mul_le_iff₀ he]
    simpa [bump] using hp
  exact sub_eq_zero.mpr (bump.one_of_mem_closedBall h).symm

theorem outside (he : 0 < e) (hp : 2 * e ≤ ‖p‖) : cutoff e p = 1 := by
  have h : bump.rOut ≤ dist (e⁻¹ • p) 0 := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr he).le,
      le_inv_mul_iff₀ he, mul_comm]
    exact hp
  rw [cutoff, bump.zero_of_le_dist h, sub_zero]

theorem density_support (he : 0 < e) {p : Space} (hp : p ∉ closedBall (0 : Space) (2 * e)) :
    density e p = 0 := by
  rw [mem_closedBall_zero_iff, not_le] at hp
  have heq : cutoff e =ᶠ[𝓝 p] fun _ => 1 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hp)] with q hq
    exact outside he (le_of_lt hq)
  rw [density, heq.fderiv_eq]
  simp

theorem density_integrable (he : 0 < e) : Integrable (density e) := by
  have hc : Continuous (density e) :=
    ((smooth e).continuous_fderiv (by simp)).norm.pow 2
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * e)) ?_)
  exact fun _ hp => by_contra fun h => hp (density_support he h)

/-- The derivative estimate is uniform in the rescaled coordinate. -/
theorem gradient_bound :
    ∃ L : ℝ, 0 < L ∧ ∀ e : ℝ, 0 < e → ∀ p, density e p ≤ (L / e) ^ 2 := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport bump.hasCompactSupport
    (bump.contDiff (n := 1)) one_ne_zero
  refine ⟨L + 1, by positivity, fun e he p => ?_⟩
  have hlip : LipschitzWith (L * ‖e⁻¹‖₊) (cutoff e) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [cutoff, cutoff, dist_sub_left]
    exact (hL.comp (lipschitzWith_smul e⁻¹)).dist_le_mul x y
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_fderiv_le_of_lipschitz ℝ hlip).trans ?_) _
  simp only [NNReal.coe_mul, coe_nnNorm, Real.norm_of_nonneg (inv_pos.mpr he).le,
    div_eq_mul_inv]
  gcongr
  linarith

theorem volume_three (he : 0 < e) :
    volume.real (closedBall (0 : Space) (2 * e)) = (2 * e) ^ 3 * (Real.pi * 4 / 3) := by
  rw [Measure.real, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]

/-- Energy in any lower chamber is bounded by the integral over the
entire three-dimensional ball of radius 2ε. -/
theorem trial_energy_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ e : ℝ, 0 < e → ∀ Ω, trialEnergy Ω e ≤ A * e := by
  obtain ⟨L, hL, h⟩ := gradient_bound
  refine ⟨32 * Real.pi / 3 * L ^ 2, by positivity, fun e he Ω => ?_⟩
  have hi := density_integrable he
  have hs : (∫ p in (univ : Set Space), density e p) =
      ∫ p in closedBall (0 : Space) (2 * e), density e p :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _)
      fun _ hp => density_support he hp.2
  rw [setIntegral_univ] at hs
  refine (setIntegral_le_integral (s := Ω) hi (.of_forall fun _ => sq_nonneg _)).trans ?_
  rw [hs]
  refine (setIntegral_mono hi.integrableOn (integrableOn_const measure_closedBall_lt_top.ne)
    (h e he)).trans ?_
  rw [setIntegral_const, smul_eq_mul, volume_three he]
  field_simp
  linarith

theorem plane_norm (q : Face) : ‖plane q‖ = ‖q‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [plane, Fin.sum_univ_succ]

theorem plane_continuous : Continuous plane := by
  unfold plane
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem area (hR : 0 < R) :
    volume.real (ball (0 : Face) R) = R ^ 2 * Real.pi := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal Real.pi_pos.le]

/-- The jump is one on the fixed outer annulus and at most one everywhere. -/
theorem jump_bounds (hR : 0 < R) (he : 0 < e) (hsmall : e ≤ R / 4) :
    3 * R ^ 2 * Real.pi / 4 ≤ jumpMass R e ∧ jumpMass R e ≤ R ^ 2 * Real.pi := by
  have hc : Continuous (fun q => cutoff e (plane q) ^ 2) :=
    ((smooth e).continuous.comp plane_continuous).pow 2
  have hi := (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
    (μ := volume)).mono_set ball_subset_closedBall
  have hm (a : ℝ) : MeasurableSet (screen R a) := measurableSet_ball.diff measurableSet_ball
  have hi' := hi.mono_set (show screen R e ⊆ ball 0 R from sdiff_subset)
  have hp : 0 ≤ᵐ[volume.restrict (screen R e)] (fun q => cutoff e (plane q) ^ 2) :=
    .of_forall fun _ => sq_nonneg _
  constructor
  · have hsub : screen R (R/2) ⊆ screen R e :=
      fun _ hq => ⟨hq.1, fun h => hq.2 (ball_subset_ball (by linarith : e ≤ R/2) h)⟩
    refine le_trans ?_ (setIntegral_mono_set hi' hp (.of_forall hsub))
    have hconst : (∫ q in screen R (R/2), cutoff e (plane q) ^ 2) =
        ∫ _q in screen R (R/2), (1 : ℝ) := by
      apply setIntegral_congr_fun (hm _)
      intro q hq
      have hq' := hq.2
      rw [mem_ball_zero_iff, not_lt] at hq'
      simp [outside he (show 2 * e ≤ ‖plane q‖ by rw [plane_norm]; linarith)]
    rw [hconst, setIntegral_const, smul_eq_mul, mul_one, screen,
      measureReal_sdiff (ball_subset_ball (by linarith)) measurableSet_ball,
      area hR, area (by positivity : 0 < R/2)]
    exact le_of_eq (by ring)
  · have hp' : 0 ≤ᵐ[volume.restrict (ball (0 : Face) R)] (fun q => cutoff e (plane q) ^ 2) :=
      .of_forall fun _ => sq_nonneg _
    refine (setIntegral_mono_set hi hp' (.of_forall (show screen R e ⊆ ball 0 R from
      sdiff_subset))).trans ?_
    have hle (q : Face) : cutoff e (plane q) ^ 2 ≤ (1 : ℝ) := by
      unfold cutoff
      exact pow_le_one₀ (sub_nonneg.mpr bump.le_one) (sub_le_self _ bump.nonneg)
    refine (setIntegral_mono hi (integrableOn_const measure_ball_lt_top.ne) hle).trans ?_
    rw [setIntegral_const, smul_eq_mul, mul_one, area hR]

omit [CompleteSpace E] [CompleteSpace H] in
theorem trial {Ω : Set Space} (h : Gluing J Ω R e) (he : 0 < e) :
    ∃ w, ‖w‖ ^ 2 = trialEnergy Ω e ∧ ‖J w‖ ^ 2 = jumpMass R e :=
  h.2 (cutoff e) (smooth e) fun q hq => inside he ((plane_norm q).trans_le hq)

/-! ## The full gap as the aperture shrinks -/

section Family

/- Each ε may have its own energy and screen spaces. Only the comparison
disk and the lower chamber stay fixed. -/
variable {A B : ℝ → Type*}
  [∀ r, NormedAddCommGroup (A r)] [∀ r, InnerProductSpace ℂ (A r)]
  [∀ r, CompleteSpace (A r)]
  [∀ r, NormedAddCommGroup (B r)] [∀ r, InnerProductSpace ℂ (B r)]
  [∀ r, CompleteSpace (B r)]
  {T : ∀ r, A r →L[ℂ] B r} {Ω : Set Space}

open Asymptotics

omit [∀ r, CompleteSpace (A r)] [∀ r, CompleteSpace (B r)] in
theorem first_relaxation (hR : 0 < R)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), Gluing (T r) Ω R r) (hg : 0 < γ) :
    (fun r => γ * first (T r)) =O[𝓝[>] (0 : ℝ)] (fun r => r) ∧
    Tendsto (fun r => γ * first (T r)) (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ r in 𝓝[>] (0 : ℝ), T r ≠ 0 ∧ 0 < γ * first (T r) := by
  obtain ⟨L, _, hL⟩ := trial_energy_bound
  let m := 3 * R ^ 2 * Real.pi / 4
  have hm : 0 < m := by unfold m; positivity
  have hh : ∀ᶠ r in 𝓝[>] (0 : ℝ), T r ≠ 0 ∧ 0 < γ * first (T r) ∧
      γ * first (T r) * jumpMass R r ≤ γ * trialEnergy Ω r ∧
      γ * trialEnergy Ω r ≤ γ * L * r ∧ m ≤ jumpMass R r := by
    filter_upwards [h, self_mem_nhdsWithin,
      (gt_mem_nhds (show 0 < R / 4 by positivity)).filter_mono nhdsWithin_le_nhds]
      with r hr hr₀ hr₁
    obtain ⟨w, hw, he⟩ := trial hr hr₀
    have hb := (jump_bounds hR hr₀ (le_of_lt hr₁)).1
    have hn : T r ≠ 0 := by
      intro hz
      have hp := hm.trans_le hb
      simp [← he, hz] at hp
    refine ⟨hn, mul_pos hg (inv_pos.mpr (pow_pos (norm_pos_iff.mpr hn) 2)), ?_, ?_, hb⟩
    · rw [mul_assoc, ← he, ← hw]
      exact mul_le_mul_of_nonneg_left (first_bound _ w) hg.le
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hL r hr₀ Ω) hg.le
  refine ⟨isBigO_iff.mpr ⟨γ * L / m, ?_⟩,
    Radial.first_relaxation (E := fun r => γ * trialEnergy Ω r) (N := jumpMass R)
      (C := γ * L) hm (hh.mono fun _ hr => ⟨hr.2.1.le, hr.2.2⟩),
    hh.mono fun _ hr => ⟨hr.1, hr.2.1⟩⟩
  filter_upwards [hh, self_mem_nhdsWithin] with r hr hr₀
  rw [Real.norm_of_nonneg hr.2.1.le, Real.norm_of_nonneg (le_of_lt hr₀), div_mul_eq_mul_div]
  exact (le_div_iff₀ hm).mpr ((mul_le_mul_of_nonneg_left hr.2.2.2.2 hr.2.1.le).trans
    (hr.2.2.1.trans hr.2.2.2.1))

/-- For small apertures a single threshold works for all γ > 0.
The right endpoint is the largest point of the full negative spectrum. -/
theorem full_gap (hk : ∀ i, c.k i₁ ≤ c.k i) (hR : 0 < R)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), Gluing (T r) Ω R r)
    (hc : ∀ᶠ r in 𝓝[>] (0 : ℝ), IsCompactOperator (T r) ∧
      Nonempty (Comparison (T r) c D V)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ, 0 < γ →
      0 < γ * first (T r) ∧ γ * first (T r) < γ / (c.mode i₁).C ∧
      IsGreatest (fullSpectrum (T r) γ) (-(γ * first (T r))) ∧
      Disjoint (Ioo (-(γ / (c.mode i₁).C)) (-(γ * first (T r)))) (fullSpectrum (T r) γ) := by
  obtain ⟨_, ht, hn⟩ := first_relaxation hR h zero_lt_one
  filter_upwards [hc, hn, ht.eventually (gt_mem_nhds (inv_pos.mpr (c.mode i₁).C_pos))]
    with r hr hp hlt γ hg
  rw [one_mul] at hp hlt
  refine ⟨mul_pos hg hp.2, ?_, ⟨first_mem hr.1 hp.1 hg, fun _ => slowest hr.1 hg⟩, ?_⟩
  · rw [div_eq_mul_inv]
    exact mul_lt_mul_of_pos_left hlt hg
  exact exclusion hr.2.some hk hr.1 hp.1 hg

theorem regular_near_root (hk : ∀ i, c.k i₁ ≤ c.k i) (hR : 0 < R)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), Gluing (T r) Ω R r)
    (hc : ∀ᶠ r in 𝓝[>] (0 : ℝ), IsCompactOperator (T r) ∧
      Nonempty (Comparison (T r) c D V))
    (hg : 0 < γ) {s : ℝ} (hs : Coincidence.Root (c.mode i₁) γ s) :
    ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 s, p.2 ∉ fullSpectrum (T p.1) γ := by
  obtain ⟨hl, hu⟩ := hs.mem hg
  obtain ⟨b, hb, hb'⟩ := exists_between hu
  have ht := (first_relaxation hR h hg).2.1
  refine eventually_prod_iff.mpr
    ⟨_, (full_gap hk hR h hc).and (ht.eventually (gt_mem_nhds (neg_pos.mpr hb'))),
      _, Ioo_mem_nhds hl hb, ?_⟩
  intro r hr z hz
  exact Set.disjoint_left.mp (hr.1 γ hg).2.2.2
    ⟨hz.1, hz.2.trans (by linarith only [hr.2])⟩

/-- All real zeros of the fundamental disk cubic fit simultaneously.
The aperture threshold is independent of resistance. -/
theorem roots_uniform (hk : ∀ i, c.k i₁ ≤ c.k i) (hR : 0 < R)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), Gluing (T r) Ω R r)
    (hc : ∀ᶠ r in 𝓝[>] (0 : ℝ), IsCompactOperator (T r) ∧
      Nonempty (Comparison (T r) c D V)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ, 0 < γ → ∀ s,
      Coincidence.Root (c.mode i₁) γ s → s ∉ fullSpectrum (T r) γ := by
  have ht := (first_relaxation hR h zero_lt_one).2.1
  have hp := div_pos (inv_pos.mpr (c.mode i₁).C_pos)
    (zero_lt_one.trans (c.mode i₁).ratio_gt)
  filter_upwards [full_gap hk hR h hc, ht.eventually (gt_mem_nhds hp)] with r hr hr' γ hg s hs
  rw [one_mul] at hr'
  have hb := mul_lt_mul_of_pos_left hr' hg
  rw [← mul_div_assoc, ← div_eq_mul_inv] at hb
  exact Set.disjoint_left.mp (hr γ hg).2.2.2
    ⟨(hs.mem hg).1, by linarith only [hb, hs.lower hg]⟩

end Family

/-! ## Concrete checks -/

example : 3 * Real.pi / 4 ≤ jumpMass 1 (1/8) ∧ jumpMass 1 (1/8) ≤ Real.pi := by
  simpa using jump_bounds (R := 1) (e := 1/8) (by norm_num) (by norm_num) (by norm_num)

example (n : ℕ) : 0 < (Disk.sample.mode n).C ∧
    (Disk.sample.mode n).C ≤ (Disk.sample.mode 0).C :=
  compliance_bound (fun i => by simp [Disk.sample]) n

namespace TwoModes

/-- A two-coordinate model with one disk mode and one constant. -/
abbrev X := EuclideanSpace ℂ (Option Unit)

def cyl : Disk.Cylinder Unit :=
  ⟨fun _ => 1, 3, 1, 1, fun _ => by norm_num, by norm_num, by norm_num, by norm_num⟩

def basis : HilbertBasis (Option Unit) ℂ X :=
  (EuclideanSpace.basisFun _ ℂ).toHilbertBasis

def scale := Real.sqrt (cyl.mode ()).C

def jump : X →L[ℂ] X :=
  (scale : ℂ) • (ContinuousLinearMap.id ℂ X +
    (innerSL ℂ (basis none)).smulRight (basis none))

theorem apply_jump (z : X) : jump z =
    (scale : ℂ) • (z + ⟪basis none, z⟫_ℂ • basis none) := rfl

def comparison : Comparison jump cyl X X where
  extend := LinearIsometry.id
  basis := basis
  inclusion := LinearIsometry.id
  tests i := basis (some i)
  ortho := basis.orthonormal.comp some (Option.some_injective _)
  mode z i := by
    cases i
    change ⟪basis (some ()), jump z⟫_ℂ = (scale : ℂ) * ⟪basis (some ()), z⟫_ℂ
    rw [apply_jump, inner_smul_right, inner_add_right, inner_smul_right,
      basis.orthonormal.inner_eq_zero (by decide : some () ≠ none), mul_zero, add_zero]

theorem norm_jump : ‖jump‖ = 2 * scale := by
  have hs := Real.sqrt_pos.mpr (cyl.mode ()).C_pos
  change 0 < scale at hs
  have hn := basis.orthonormal.1 none
  have hsc : ‖(scale : ℂ)‖ = scale := by simp [Real.norm_of_nonneg hs.le]
  apply le_antisymm
  · apply jump.opNorm_le_bound (by positivity)
    intro z
    rw [apply_jump, norm_smul, hsc]
    have h := norm_add_le z (⟪basis none, z⟫_ℂ • basis none)
    have h' := norm_inner_le_norm (𝕜 := ℂ) (basis none) z
    rw [norm_smul, hn, mul_one] at h
    rw [hn, one_mul] at h'
    refine (mul_le_mul_of_nonneg_left h hs.le).trans ?_
    linarith [mul_le_mul_of_nonneg_left h' hs.le]
  · have h := jump.le_opNorm (basis none)
    rw [apply_jump, inner_self_eq_norm_sq_to_K, hn] at h
    simp only [RCLike.ofReal_one, one_pow, one_smul, ← two_smul ℂ, norm_smul, hn, hsc,
      mul_one] at h
    simpa [mul_comm] using h

/-- The computed first rate is strictly below the disk rate. -/
example :
    first jump = (4 * (cyl.mode ()).C)⁻¹ ∧
    first jump < ((cyl.mode ()).C)⁻¹ ∧
    Disjoint (Ioo (-((cyl.mode ()).C)⁻¹) (-(first jump))) (fullSpectrum jump 1) := by
  have hp := (cyl.mode ()).C_pos
  have he : first jump = (4 * (cyl.mode ()).C)⁻¹ := by
    rw [first, norm_jump, mul_pow, scale, Real.sq_sqrt hp.le]
    norm_num
  have hn : jump ≠ 0 := norm_pos_iff.mp (by rw [norm_jump, scale]; positivity)
  refine ⟨he, ?_, ?_⟩
  · rw [he, inv_lt_inv₀ (by positivity) hp]
    linarith
  simpa [one_div] using exclusion comparison (i₁ := ()) (fun _ => le_rfl)
    (isCompactOperator_of_locallyCompactSpace_dom jump) hn zero_lt_one

end TwoModes

end Sloshing.Gap
