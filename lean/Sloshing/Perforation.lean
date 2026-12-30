-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Aperture
public import Sloshing.Annulus

public import Sloshing.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff InnerProductSpace ComplexOrder CStarAlgebra

namespace Sloshing.Perforation

/-! # Corollary 1, approximation across a shrinking aperture

Coordinates are centered at the hole as in `Gap`. Use separate smooth
extensions in the upper and lower chambers. The resulting compliance
is unscaled, since `Uniform.pencil` divides by the resistance. -/

open Gap (Space Face plane)

/-! ## A smooth radial multiplier

The abstract bump in `Gap` is enough for the lower constant. Here we
use a function of squared distance to preserve each angular harmonic. -/

private theorem smooth_bump : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

private theorem bump_zero {p : Space} (h : 2 ≤ ‖p‖) : bump p = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

theorem smooth (ε : ℝ) : ContDiff ℝ ∞ (eta ε) :=
  contDiff_const.sub (smooth_bump.comp (contDiff_id.const_smul ε⁻¹))

theorem radial (ε : ℝ) {p q : Space} (h : ‖p‖ = ‖q‖) : eta ε p = eta ε q := by
  simp only [eta, bump, norm_smul, h]

variable {ε : ℝ} {p : Space}

theorem inside (hε : 0 < ε) (hp : ‖p‖ ≤ ε) : eta ε p = 0 := by
  have h : ‖ε⁻¹ • p‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hε).le, inv_mul_le_iff₀ hε, mul_one]
    exact hp
  exact sub_eq_zero.mpr (Real.smoothTransition.one_of_one_le
    (show 1 ≤ (4 - ‖ε⁻¹ • p‖ ^ 2) / 3 by nlinarith [norm_nonneg (ε⁻¹ • p)])).symm

theorem outside (hε : 0 < ε) (hp : 2 * ε ≤ ‖p‖) : eta ε p = 1 := by
  have h : 2 ≤ ‖ε⁻¹ • p‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hε).le, le_inv_mul_iff₀ hε, mul_comm]
    exact hp
  rw [eta, bump_zero h, sub_zero]

open scoped NNReal in
theorem gradient_bound :
    ∃ L : ℝ, 0 < L ∧ ∀ ε : ℝ, 0 < ε → ∀ p, ‖fderiv ℝ (eta ε) p‖ ≤ L / ε := by
  have hs : HasCompactSupport bump := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) ?_
    intro p hp
    rw [mem_closedBall_zero_iff]
    exact le_of_not_gt (fun h => hp (bump_zero h.le))
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs smooth_bump (by simp)
  refine ⟨L + 1, by positivity, fun ε hε p => ?_⟩
  have hlip : LipschitzWith (L * ‖ε⁻¹‖₊) (eta ε) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [eta, eta, dist_sub_left]
    exact (hL.comp (lipschitzWith_smul ε⁻¹)).dist_le_mul x y
  refine (norm_fderiv_le_of_lipschitz ℝ hlip).trans ?_
  simp only [NNReal.coe_mul, coe_nnNorm, Real.norm_of_nonneg (inv_pos.mpr hε).le,
    div_eq_mul_inv]
  gcongr
  linarith

/-! ## Complex Dirichlet energy on one chamber -/

variable {w : Space → ℂ}

theorem density_le (w : Space → ℂ) (p : Space) :
    density w p ≤ 3 * ‖fderiv ℝ w p‖ ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  calc
    _ ≤ ∑ _j : Fin 3, ‖fderiv ℝ w p‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      simpa only [b.norm_eq_one, mul_one] using (fderiv ℝ w p).le_opNorm (b j)
    _ = _ := by simp

theorem density_support (w : Space → ℂ) (hε : 0 < ε)
    (hp : p ∉ closedBall (0 : Space) (2 * ε)) :
    density (eta ε • w - w) p = 0 := by
  rw [mem_closedBall_zero_iff, not_le] at hp
  have heq : eta ε • w - w =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hp)] with q hq
    change eta ε q • w q - w q = 0
    rw [outside hε (le_of_lt hq), one_smul, sub_self]
  simp [density, heq.fderiv_eq]

theorem density_integrable (hw : ContDiff ℝ ∞ w) (hε : 0 < ε) :
    Integrable (density (eta ε • w - w)) := by
  have hd := (((smooth ε).smul hw).sub hw).continuous_fderiv (by simp)
  have hc : Continuous (density (eta ε • w - w)) :=
    continuous_finsetSum _ fun _ _ => (hd.clm_apply continuous_const).norm.pow 2
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * ε)) ?_)
  exact fun _ hp => by_contra fun h => hp (density_support w hε h)

/-- The two terms are the derivative of the test and the derivative of
the multiplier, respectively. -/
theorem product_bound (hw : ContDiff ℝ ∞ w) (ε : ℝ) (p : Space) :
    ‖fderiv ℝ (eta ε • w - w) p‖ ≤
      ‖fderiv ℝ w p‖ + ‖fderiv ℝ (eta ε) p‖ * ‖w p‖ := by
  have he := (smooth ε).differentiable (by simp) p
  have hd := hw.differentiable (by simp) p
  have hb : ‖eta ε p - 1‖ ≤ 1 := by
    rw [eta, sub_right_comm, sub_self, zero_sub, norm_neg, Real.norm_of_nonneg]
    · exact Real.smoothTransition.le_one _
    · exact Real.smoothTransition.nonneg _
  rw [fderiv_sub (he.smul hd) hd, fderiv_smul he hd, add_sub_right_comm,
    show eta ε p • fderiv ℝ w p - fderiv ℝ w p = (eta ε p - 1) • fderiv ℝ w p by
      simpa only [one_smul] using (sub_smul (eta ε p) (1 : ℝ) (fderiv ℝ w p)).symm]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smulRight_apply]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hb) le_rfl

/-- The error is supported on the ball. Integrability of its density
was proved on the entire space, so Ω may be either chamber. -/
theorem local_energy_bound (hw : ContDiff ℝ ∞ w) (hε : 0 < ε) {M : ℝ}
    (hm : ∀ p ∈ closedBall (0 : Space) (2 * ε), ‖fderiv ℝ (eta ε • w - w) p‖ ≤ M)
    (Ω : Set Space) :
    energy Ω (eta ε • w - w) ≤ 32 * Real.pi * ε ^ 3 * M ^ 2 := by
  have hi := density_integrable hw hε
  let f := density (eta ε • w - w)
  have hs : (∫ p in (univ : Set Space), f p) = ∫ p in closedBall 0 (2 * ε), f p :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _)
      fun _ hp => density_support w hε hp.2
  rw [setIntegral_univ] at hs
  have hn : 0 ≤ᵐ[volume] f := .of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine (setIntegral_le_integral (s := Ω) hi hn).trans ?_
  rw [hs]
  have hle (p) (hp : p ∈ closedBall (0 : Space) (2 * ε)) : f p ≤ 3 * M ^ 2 :=
    (density_le _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hm p hp) _) (by norm_num))
  refine (setIntegral_mono_on hi.integrableOn (integrableOn_const measure_closedBall_lt_top.ne)
    measurableSet_closedBall hle).trans ?_
  rw [setIntegral_const, smul_eq_mul, Gap.volume_three hε]
  exact le_of_eq (by ring)

/-- For a fixed regular field the constants are independent of the
chamber and aperture. The term involving the center value disappears
for either m = 1 harmonic. -/
theorem energy_estimate (hw : ContDiff ℝ ∞ w) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ Ω : Set Space,
      energy Ω (eta ε • w - w) ≤ 32 * Real.pi * ε * (A * ε + B * ‖w 0‖) ^ 2 := by
  obtain ⟨L, hL, hgrad⟩ := gradient_bound
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : Space) 2).exists_bound_of_continuousOn
    (hw.continuous_fderiv (by simp)).continuousOn
  have h0 : (0 : Space) ∈ closedBall (0 : Space) 2 := by simp
  have hd := (norm_nonneg _).trans (hD 0 h0)
  let A := D * (1 + 2 * L) + 1
  refine ⟨A, L, by unfold A; positivity, hL, ?_⟩
  rintro ε ⟨hε, hsmall⟩ Ω
  have hb (p : Space) (hp : p ∈ closedBall (0 : Space) (2 * ε)) :
      ‖fderiv ℝ (eta ε • w - w) p‖ ≤ (A * ε + L * ‖w 0‖) / ε := by
    have hp' := closedBall_subset_closedBall (by linarith : 2 * ε ≤ 2) hp
    have hmv := (convex_closedBall (0 : Space) 2).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hw.differentiable (by simp) x) hD h0 hp'
    rw [sub_zero] at hmv
    have hv : ‖w p‖ ≤ D * (2 * ε) + ‖w 0‖ :=
      (norm_le_norm_sub_add (w p) (w 0)).trans (add_le_add
        (hmv.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hp) hd)) le_rfl)
    refine (product_bound hw ε p).trans ((add_le_add (hD p hp')
      (mul_le_mul (hgrad ε hε p) hv (norm_nonneg _) (by positivity))).trans ?_)
    unfold A
    field_simp
    linarith
  refine (local_energy_bound hw hε hb Ω).trans ?_
  exact le_of_eq (by field_simp)

/-- Linear energy cost for general smooth fields, including constants. -/
theorem energy_linear (hw : ContDiff ℝ ∞ w) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ Ω : Set Space,
      energy Ω (eta ε • w - w) ≤ C * ε := by
  obtain ⟨A, B, hA, hB, h⟩ := energy_estimate hw
  refine ⟨32 * Real.pi * (A + B * ‖w 0‖) ^ 2, by positivity, fun ε hε Ω => ?_⟩
  rw [mul_right_comm _ _ ε]
  have he := hε.1
  refine (h ε hε Ω).trans ?_
  gcongr
  exact mul_le_of_le_one_right hA.le hε.2

/-- Vanishing at the axis improves the squared energy error to O(ε³). -/
theorem energy_cubic (hw : ContDiff ℝ ∞ w) (hz : w 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ Ω : Set Space, MeasurableSet Ω →
      energy Ω (eta ε • w - w) ≤ C * ε ^ 3 := by
  obtain ⟨A, B, hA, -, h⟩ := energy_estimate hw
  refine ⟨32 * Real.pi * A ^ 2, by positivity, fun ε hε Ω _ => ?_⟩
  refine (h ε hε Ω).trans (le_of_eq ?_)
  rw [hz, norm_zero]
  ring

/-! ## Smooth tests in a reducing harmonic

The angular factor is x or y. Its coefficient is constant on each
horizontal circle, since height and distance from the origin determine
the horizontal radius. Only the product has to be smooth. -/

variable {i : Fin 2} {F : Set Space}

theorem center_zero (u : sector i F) : u.val 0 = 0 := by
  obtain ⟨a, -, h⟩ := u.property.2.2
  simpa using h 0

/-- Multiplication preserves the angular character and free-surface condition. -/
def cutField (ε : ℝ) (u : sector i F) : sector i F := by
  refine ⟨eta ε • u.val, (smooth ε).smul u.property.1, ?_, ?_⟩
  · intro p hp
    change eta ε p • u.val p = 0
    rw [u.property.2.1 _ hp, smul_zero]
  · obtain ⟨a, ha, hu⟩ := u.property.2.2
    refine ⟨fun p => eta ε p • a p, ?_, ?_⟩
    · intro p q hr hz
      simp only [radial ε hr, ha p q hr hz]
    · intro p
      change eta ε p • u.val p = _
      rw [hu, smul_comm]

def cut (ε : ℝ) (u : Tests i F) : Tests i F := (cutField ε u.1, cutField ε u.2)

theorem cut_matches (hε : 0 < ε) (u : Tests i F) : Matches ε (cut ε u) := by
  intro q hq
  change eta ε (plane q) • u.1.val (plane q) = eta ε (plane q) • u.2.val (plane q)
  rw [inside hε ((Gap.plane_norm q).trans_le hq), zero_smul, zero_smul]

/-! ## From the smooth core to the whole energy space -/

variable {upper lower : Set Space} {X : Type*} [NormedAddCommGroup X]

section Energy
variable [NormedSpace ℂ X] (P : Core i F upper lower X)

theorem cutoff_energy (u : Tests i F) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1,
      dist (P.realize (cut ε u)) (P.realize u) ^ 2 ≤ C * ε ^ 3 := by
  obtain ⟨A, hA, ha⟩ := energy_cubic u.1.property.1 (center_zero u.1)
  obtain ⟨B, hB, hb⟩ := energy_cubic u.2.property.1 (center_zero u.2)
  refine ⟨A + B, add_pos hA hB, fun ε hε => ?_⟩
  rw [dist_eq_norm, ← map_sub, P.norm_sq, add_mul]
  exact add_le_add (ha ε hε upper P.top_meas) (hb ε hε lower P.bottom_meas)

theorem cutoff_limit (u : Tests i F) :
    Tendsto (fun ε => P.realize (cut ε u)) (𝓝[>] 0) (𝓝 (P.realize u)) := by
  obtain ⟨C, -, h⟩ := cutoff_energy P u
  have ht : Tendsto (fun ε : ℝ => C * ε ^ 3) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      ((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (tendsto_id (α := ℝ) (x := 𝓝 0))).pow 3)
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    ht.eventually (gt_mem_nhds (pow_pos hδ 2))] with ε hε hsmall
  exact lt_of_pow_lt_pow_left₀ 2 hδ.le ((h ε ⟨hε.1, hε.2.le⟩).trans_lt hsmall)

theorem approximation {S : ℝ → Submodule ℂ X}
    (hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Gluing P (S ε) ε) :
    ∀ y : X, ∀ δ > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ z ∈ S ε, dist y z < δ := by
  intro y δ hδ
  obtain ⟨u, hu⟩ := P.dense.exists_dist_lt y (half_pos hδ)
  filter_upwards [hg, self_mem_nhdsWithin,
    Metric.tendsto_nhds.mp (cutoff_limit P u) _ (half_pos hδ)] with ε he hε hcut
  refine ⟨P.realize (cut ε u), he _ (cut_matches hε u), ?_⟩
  rw [dist_comm] at hcut
  exact (dist_triangle _ (P.realize u) _).trans_lt
    ((add_lt_add hu hcut).trans_eq (add_halves δ))

end Energy

/-! ## Compliance on the fixed disk jump space -/

variable [InnerProductSpace ℂ X] [CompleteSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : Core i F upper lower X) (J : X →L[ℂ] H)

section Operator

/-- Compressing before taking the jump is exactly the compliance of
the jump map restricted to the admissible energy space. -/
theorem compression_restrict (U : Submodule ℂ X) [CompleteSpace U] :
    Aperture.compliance J U = Master.compliance (J.domRestrict U) := by
  change Aperture.compliance J U = Master.compliance (J ∘L U.subtypeL)
  rw [Master.compliance, adjoint_comp, Submodule.adjoint_subtypeL]
  rfl

/-- In slit coordinates let T be the jump and Z the zero extension to
the disk. Testing the trace identity on admissible fields recovers the
paper's operator Z (T T*) Z*. -/
theorem zero_extension (U : Submodule ℂ X) [CompleteSpace U]
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (T : U →L[ℂ] Y) (Z : Y →L[ℂ] H) (h : ∀ u : U, J u = Z (T u)) :
    Aperture.compliance J U = Z ∘L Master.compliance T ∘L adjoint Z := by
  have he : J.domRestrict U = Z ∘L T := by ext u; exact h u
  rw [compression_restrict, he, Master.compliance, adjoint_comp]
  rfl

variable {S : ℝ → Submodule ℂ X} [∀ ε, (S ε).HasOrthogonalProjection]

/-- At zero aperture there is no matching constraint on the split disk. -/
theorem compression_zero (hS : S 0 = ⊤) :
    Aperture.compliance J (S 0) = Master.compliance J := by
  ext x
  have h : (S 0).starProjection (adjoint J x) = adjoint J x :=
    Submodule.starProjection_eq_self_iff.mpr (by rw [hS]; trivial)
  exact congrArg J h

/-- Operator norm convergence in the reducing sector. The only
compactness needed is that of the disk compliance. -/
theorem compression_limit (hc : IsCompactOperator (Master.compliance J))
    (hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Gluing P (S ε) ε) :
    Tendsto (fun ε => Aperture.compliance J (S ε)) (𝓝[>] 0) (𝓝 (Master.compliance J)) :=
  Aperture.compression_limit J hc S (approximation P hg)

/-- Fixed resistance, with the normalization used in the paper. -/
theorem scaled_limit (hc : IsCompactOperator (Master.compliance J))
    (hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Gluing P (S ε) ε) (γ : ℝ) :
    Tendsto (fun ε => γ⁻¹ • Aperture.compliance J (S ε)) (𝓝[>] 0)
      (𝓝 (γ⁻¹ • Master.compliance J)) :=
  tendsto_const_nhds.smul (compression_limit P J hc hg)

end Operator

/-! ## Matching as a closed condition on L² jumps

Take μ to be area restricted to the disk and I the inclusion of the
reducing jump harmonic. The aperture is open in the screen plane. -/

section Matching
variable {μ : Measure Face}

theorem onHole_eq_zero (ε : ℝ) (f : Lp ℂ 2 μ) :
    onHole ε f = 0 ↔ ∀ᵐ q ∂μ, ‖q‖ < ε → f q = 0 := by
  have h : ⇑(onHole ε f) =ᵐ[μ.restrict (ball 0 ε)] f :=
    (Lp.memLp f |>.restrict (ball 0 ε)).coeFn_toLp
  rw [Lp.eq_zero_iff_ae_eq_zero, h.congr_left]
  simp only [EventuallyEq, ae_restrict_iff' measurableSet_ball, mem_ball_zero_iff, Pi.zero_apply]

variable (I : H →ₗᵢ[ℂ] Lp ℂ 2 μ)

omit [CompleteSpace X] [CompleteSpace H] in
theorem mem_admissible (ε : ℝ) (x : X) :
    x ∈ admissible J I ε ↔ ∀ᵐ q ∂μ, ‖q‖ < ε → I (J x) q = 0 :=
  onHole_eq_zero ε (I (J x))

omit [CompleteSpace X] [CompleteSpace H] in
theorem admissible_zero : admissible J I 0 = ⊤ := by
  refine top_unique fun x _ => (mem_admissible J I 0 x).mpr ?_
  exact .of_forall fun q h => ((norm_nonneg q).not_gt h).elim

omit [CompleteSpace X] [CompleteSpace H] in
theorem admissible_antitone : Antitone (admissible J I) := by
  intro r t h x hx
  exact (mem_admissible J I r x).mpr
    (((mem_admissible J I t x).mp hx).mono fun _ he hq => he (hq.trans_le h))

omit [CompleteSpace X] [CompleteSpace H] in
theorem gluing_of_trace (h : Trace P J I) (ε : ℝ) : Gluing P (admissible J I ε) ε := by
  intro u hu
  apply (mem_admissible J I ε _).mpr
  filter_upwards [h u] with q hq hε
  exact hq.trans (sub_eq_zero.mpr (hu q hε.le))

/-- The closed kernel above has an orthogonal projection automatically. -/
theorem trace_limit (hc : IsCompactOperator (Master.compliance J)) (h : Trace P J I) :
    Tendsto (fun ε => Aperture.compliance J (admissible J I ε)) (𝓝[>] 0)
      (𝓝 (Master.compliance J)) :=
  compression_limit P J hc (Eventually.of_forall (gluing_of_trace P J I h))

omit [CompleteSpace H] in
theorem restriction_ae (ε : ℝ) (v : H) :
    ⇑(restriction I ε v) =ᵐ[μ.restrict (ball 0 ε)ᶜ] I v :=
  (Lp.memLp (I v) |>.restrict (ball 0 ε)ᶜ).coeFn_toLp

theorem screen_measure (radius ε : ℝ) :
    (volume.restrict (ball (0 : Face) radius)).restrict (ball 0 ε)ᶜ =
      volume.restrict (Gap.screen radius ε) := by
  rw [Measure.restrict_restrict measurableSet_ball.compl, inter_comm]
  rfl

/-- On jumps supported outside the hole, the adjoint undoes restriction.
This uses only the L² pairing, even for a proper reducing subspace. -/
theorem restriction_fixed (ε : ℝ) (v : H) (hv : v ∈ screenSpace I ε) :
    adjoint (restriction I ε) (restriction I ε v) = v := by
  have hz := (onHole_eq_zero ε (I v)).mp hv
  apply ext_inner_left ℂ
  intro u
  rw [adjoint_inner_right, ← I.inner_map_map u v, L2.inner_def, L2.inner_def]
  calc
    _ = ∫ q in (ball 0 ε)ᶜ, ⟪I u q, I v q⟫_ℂ ∂μ := by
      apply integral_congr_ae
      filter_upwards [restriction_ae I ε u, restriction_ae I ε v] with q hu hv
      rw [hu, hv]
    _ = _ := by
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [hz] with q hq h
      have hmem : q ∈ ball (0 : Face) ε := by simpa using h
      rw [hq (mem_ball_zero_iff.mp hmem), inner_zero_right]

omit [CompleteSpace X] in
theorem extend_jump (ε : ℝ) (u : admissible J I ε) :
    adjoint (restriction I ε) (annularJump J I ε u) = J u :=
  restriction_fixed I ε (J u) u.property

omit [CompleteSpace X] in
theorem annularJump_norm (ε : ℝ) (u : admissible J I ε) :
    ‖annularJump J I ε u‖ = ‖J u‖ := by
  change ‖restriction I ε (J u)‖ = _
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), apply_norm_sq_eq_inner_adjoint_left,
    comp_apply, restriction_fixed I ε (J u) u.property, inner_self_eq_norm_sq_to_K]
  change ((‖J u‖ : ℂ) ^ 2).re = ‖J u‖ ^ 2
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

omit [CompleteSpace X] in
/-- After zero extension the slit jumps are precisely the disk jumps
supported on the annulus. -/
theorem slit_range (ε : ℝ) :
    (adjoint (restriction I ε) ∘L annularJump J I ε).range = J.range ⊓ screenSpace I ε := by
  ext v
  constructor
  · rintro ⟨u, hu⟩
    change adjoint (restriction I ε) (annularJump J I ε u) = v at hu
    rw [extend_jump] at hu
    subst v
    exact ⟨⟨u.val, rfl⟩, u.property⟩
  · rintro ⟨⟨u, hu⟩, hv⟩
    change J u = v at hu
    subst v
    exact ⟨⟨u, hv⟩, extend_jump J I ε ⟨u, hv⟩⟩

/-- Fixing a supported jump already imposes matching. The minimum
energy of this jump is unchanged when computed on the split disk. -/
theorem slit_energy (ε : ℝ) (u : admissible J I ε) :
    Master.energy (annularJump J I ε) u = Master.energy J (u : X) := by
  let T := annularJump J I ε
  apply le_antisymm
  · have hu : Master.harmonic J (u : X) ∈ admissible J I ε := by
      change J (Master.harmonic J (u : X)) ∈ screenSpace I ε
      rw [Master.trace_harmonic]
      exact u.property
    let v : admissible J I ε := ⟨Master.harmonic J (u : X), hu⟩
    have he : T u = T v :=
      congrArg (restriction I ε) (Master.trace_harmonic J (u : X)).symm
    exact Master.energy_min T he
  · have he : J (u : X) = J (Master.harmonic T u).val := by
      rw [← extend_jump J I ε u, ← extend_jump J I ε (Master.harmonic T u)]
      exact congrArg (adjoint (restriction I ε)) (Master.trace_harmonic T u).symm
    exact Master.energy_min J he

/-- The paper's unscaled slit compliance in disk coordinates. -/
theorem annular_compliance (ε : ℝ) :
    Aperture.compliance J (admissible J I ε) =
      adjoint (restriction I ε) ∘L Master.compliance (annularJump J I ε) ∘L
        restriction I ε := by
  have he := zero_extension J (admissible J I ε) (annularJump J I ε)
    (adjoint (restriction I ε)) fun u => (extend_jump J I ε u).symm
  rwa [adjoint_adjoint] at he

/-- Operator norm convergence of the zero-extended slit compliance,
including the fixed resistance factor. -/
theorem slit_limit (hc : IsCompactOperator (Master.compliance J)) (h : Trace P J I) (γ : ℝ) (_hγ : 0 < γ) :
    Tendsto (fun ε => γ⁻¹ • (adjoint (restriction I ε) ∘L
      Master.compliance (annularJump J I ε) ∘L restriction I ε))
      (𝓝[>] 0) (𝓝 (γ⁻¹ • Master.compliance J)) := by
  simp_rw [← annular_compliance]
  exact tendsto_const_nhds.smul (trace_limit P J I hc h)

end Matching

/-! ## Uniform annular crossings with the actual compression -/

open Disk Connected

variable {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : ℝ → Submodule ℂ X} [∀ ε, (S ε).HasOrthogonalProjection]
    {c : Cylinder ι} {k : ι} (e : HilbertBasis ι ℂ E)
    {R : E →L[ℂ] E} {G : E →L[ℂ] H} {a b : ℝ}
    {A B : ℝ → Type*}
    [∀ r, NormedAddCommGroup (A r)] [∀ r, InnerProductSpace ℂ (A r)] [∀ r, CompleteSpace (A r)]
    [∀ r, NormedAddCommGroup (B r)] [∀ r, InnerProductSpace ℂ (B r)] [∀ r, CompleteSpace (B r)]
    {T : ∀ r, A r →L[ℂ] B r}
    {D V : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The same lower chamber enters both gluing hypotheses. The
compressed sector pencil uses J and S, while the full-space spectral
exclusion uses the unrestricted jump T. Neither norm convergence nor
self-adjointness of the perturbed compliance is an input. -/
theorem interval {full : Cylinder κ} {j : κ} {radius : ℝ}
    (hS : S 0 = ⊤) (hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Gluing P (S ε) ε)
    (hk : ∀ q, q ≠ k → c.k k < c.k q)
    (h9 : 9 < (c.mode k).ratio)
    (ha : low (c.mode k).freqSq (c.mode k).ratio (c.mode k).C < a)
    (hab : a < b)
    (hb : b < high (c.mode k).freqSq (c.mode k).ratio (c.mode k).C)
    (hR : IsSelfAdjoint R) (hc : IsCompactOperator R)
    (h0 : IsCompactOperator (Master.compliance J)) (hn : ‖Master.compliance J‖ ≤ (c.mode k).C)
    (hdiag : ∀ q, R (e q) = (c.mode q).free⁻¹ • e q)
    (hw : ∀ q, Master.compliance J (G (e q)) = (c.mode q).C • G (e q))
    (hf : ∀ q, adjoint G (G (e q)) = Uniform.fluxSq (c.mode q) • e q)
    (hk' : ∀ q, full.k j ≤ full.k q) (hm : (full.mode j).C = (c.mode k).C)
    (hrad : 0 < radius) (ht : ∀ᶠ r in 𝓝[>] (0 : ℝ), Gap.Gluing (T r) lower radius r)
    (hj : ∀ᶠ r in 𝓝[>] (0 : ℝ), IsCompactOperator (T r) ∧
      Nonempty (Gap.Comparison (T r) full D V)) :
    (Ioo a b).Nonempty ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ γ ∈ Icc a b,
      Uniform.Ordered (fun s d => s ∉ Gap.fullSpectrum (T ε) γ ∧
        Uniform.Simple (Uniform.pencil R G c.g
          (fun r => Aperture.compliance J (S r)) (γ,ε)) s d)
        (γ / (c.mode k).C) (γ * Gap.first (T ε)) := by
  have hzero := compression_zero J hS
  refine Annulus.interval e (K := fun r => Aperture.compliance J (S r))
    hk h9 ha hab hb hR hc ?_ ?_ ?_ ?_ hdiag ?_ hf hk' hm hrad ht hj
  · rw [hzero]
    exact compression_limit P J h0 hg
  · exact fun r _ => (Aperture.compression_order J (S r)).1.isSelfAdjoint
  · rwa [hzero]
  · rwa [hzero]
  · rwa [hzero]

/-- Disk area realization of `interval`. The pencil now acts through
the zero-extended compliance of the annular jump. In addition to the
compact disk data, full jump compactness is used for small apertures. -/
theorem trace_interval {full : Cylinder κ} {j : κ} {radius : ℝ}
    (I : H →ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (ball (0 : Face) radius))) (h : Trace P J I)
    (hk : ∀ q, q ≠ k → c.k k < c.k q)
    (h9 : 9 < (c.mode k).ratio)
    (ha : low (c.mode k).freqSq (c.mode k).ratio (c.mode k).C < a)
    (hab : a < b)
    (hb : b < high (c.mode k).freqSq (c.mode k).ratio (c.mode k).C)
    (hR : IsSelfAdjoint R) (hc : IsCompactOperator R)
    (h0 : IsCompactOperator (Master.compliance J)) (hn : ‖Master.compliance J‖ ≤ (c.mode k).C)
    (hdiag : ∀ q, R (e q) = (c.mode q).free⁻¹ • e q)
    (hw : ∀ q, Master.compliance J (G (e q)) = (c.mode q).C • G (e q))
    (hf : ∀ q, adjoint G (G (e q)) = Uniform.fluxSq (c.mode q) • e q)
    (hk' : ∀ q, full.k j ≤ full.k q) (hm : (full.mode j).C = (c.mode k).C)
    (hrad : 0 < radius) (ht : ∀ᶠ r in 𝓝[>] (0 : ℝ), Gap.Gluing (T r) lower radius r)
    (hj : ∀ᶠ r in 𝓝[>] (0 : ℝ), IsCompactOperator (T r) ∧
      Nonempty (Gap.Comparison (T r) full D V)) :
    (Ioo a b).Nonempty ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ γ ∈ Icc a b,
      Uniform.Ordered (fun s d => s ∉ Gap.fullSpectrum (T ε) γ ∧
        Uniform.Simple (Uniform.pencil R G c.g (fun r =>
          adjoint (restriction I r) ∘L Master.compliance (annularJump J I r) ∘L
            restriction I r) (γ,ε)) s d)
        (γ / (c.mode k).C) (γ * Gap.first (T ε)) := by
  simp_rw [← annular_compliance]
  exact interval P J e (admissible_zero J I) (Eventually.of_forall (gluing_of_trace P J I h))
    hk h9 ha hab hb hR hc h0 hn hdiag hw hf hk' hm hrad ht hj

end Sloshing.Perforation
