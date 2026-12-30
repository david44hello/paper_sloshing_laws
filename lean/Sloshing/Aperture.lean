-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Sloshing

/-! # Convergence of the aperture operators

The compactness argument below uses a finite net of the compact image of
the unit ball. It does not need a preselected sequence of spectral cutoffs. -/

namespace Aperture

open scoped InnerProductSpace ComplexOrder CStarAlgebra
open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} {l : Filter ι} {D : ι → H →L[ℂ] H} {K : H →L[ℂ] H}

omit [CompleteSpace H] in
/-- A strongly null family, bounded in norm, is uniformly small on the
image of the unit ball under a compact operator. -/
theorem compact_right (hc : IsCompactOperator K)
    {B : ℝ} (hb : 0 ≤ B) (hd : ∀ᶠ i in l, ‖D i‖ ≤ B)
    (hs : ∀ x, Tendsto (fun i => D i x) l (𝓝 0)) :
    Tendsto (fun i => D i * K) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨S, hS, him⟩ := hc.image_closedBall_subset_compact 1
  have hpos : 0 < ε/4/(B+1) := by positivity
  obtain ⟨T, -, hT, hcov⟩ := hS.finite_cover_balls hpos
  have hsmall : ∀ᶠ i in l, ∀ y ∈ T, ‖D i y‖ < ε / 4 := by
    apply hT.eventually_all.mpr
    intro y _
    simpa using (hs y).norm.eventually (gt_mem_nhds (show ‖(0 : H)‖ < ε/4 by
      rw [norm_zero]; positivity))
  filter_upwards [hsmall, hd] with i hi hdi
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt (opNorm_le_of_unit_norm (by positivity : 0 ≤ ε / 2) ?_) (by linarith)
  intro x hx
  have hx' : K x ∈ S := him ⟨x, by simp [Metric.mem_closedBall, hx], rfl⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcov hx')
  rw [Metric.mem_ball, dist_eq_norm] at hxy
  have hprod := (lt_div_iff₀ (by positivity : 0 < B + 1)).mp hxy
  have hnorm := (D i).le_opNorm (K x - y)
  have hmul := mul_le_mul_of_nonneg_right hdi (norm_nonneg (K x - y))
  rw [map_sub] at hnorm
  change ‖D i (K x)‖ ≤ ε / 2
  linarith [norm_le_norm_sub_add (D i (K x)) (D i y), hi y hy, norm_nonneg (K x - y)]

/-- The order sandwich gives a useful bound on the norm of a single
positive difference, even when the two operators do not commute. -/
theorem square_le {A : H →L[ℂ] H} (ha : 0 ≤ A) (hle : A ≤ K) :
    ‖A‖ ^ 2 ≤ ‖A * K‖ := by
  have hs := ha.isSelfAdjoint
  have hcomp : A * A * A ≤ A * K * A :=
    IsSelfAdjoint.conjugate_le_conjugate hle hs
  have hn : 0 ≤ A * A * A := by
    simpa using IsSelfAdjoint.conjugate_le_conjugate ha hs
  have hh : ‖A‖ ^ 4 ≤ ‖A * K‖ * ‖A‖ * ‖A‖ := by
    calc
      _ = ‖A * A * A * A‖ := by
        simpa [pow_succ, mul_assoc] using (hs.norm_pow_two_pow 2).symm
      _ ≤ ‖A * A * A‖ * ‖A‖ := norm_mul_le _ _
      _ ≤ ‖A * K * A‖ * ‖A‖ :=
        mul_le_mul_of_nonneg_right (CStarAlgebra.norm_le_norm_of_le_of_nonneg hcomp hn)
          (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
  rcases eq_zero_or_norm_pos A with he | hp
  · simp [he]
  exact (mul_le_mul_iff_left₀ (pow_pos hp 2)).mp (by linarith only [hh])

/-- For compact K and 0 ≤ Kᵢ ≤ K, strong convergence implies norm convergence. -/
theorem dominated_norm_limit (hc : IsCompactOperator K)
    (hd : ∀ᶠ i in l, 0 ≤ D i ∧ D i ≤ K)
    (hs : ∀ x, Tendsto (fun i => D i x) l (𝓝 (K x))) :
    Tendsto D l (𝓝 K) := by
  let A := fun i => K - D i
  have ha : ∀ᶠ i in l, 0 ≤ A i ∧ A i ≤ K :=
    hd.mono fun _ h => ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
  have hn : ∀ᶠ i in l, ‖A i‖ ≤ ‖K‖ :=
    ha.mono fun _ h => CStarAlgebra.norm_le_norm_of_le_of_nonneg h.2 h.1
  have hstrong : ∀ x, Tendsto (fun i => A i x) l (𝓝 0) := by
    intro x
    simpa [A] using (tendsto_const_nhds (x := K x)).sub (hs x)
  have hlim := compact_right hc (norm_nonneg _) hn hstrong
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ha, hlim.eventually (Metric.ball_mem_nhds _ (pow_pos hε 2))] with i hi h
  rw [dist_zero_right] at h
  rw [dist_comm, dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le ((square_le hi.1 hi.2).trans_lt h)

section Jump
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The compressed solution is characterised by the weak jump equation. -/
theorem weak_jump (J : E →L[ℂ] H) (V : Submodule ℂ E) [V.HasOrthogonalProjection]
    (f : H) :
    ∃! u : E, u ∈ V ∧ ∀ w ∈ V, ⟪w, u⟫_ℂ = ⟪J w, f⟫_ℂ := by
  let u := V.starProjection (adjoint J f)
  have he (w : E) (hw : w ∈ V) : ⟪w, u⟫_ℂ = ⟪J w, f⟫_ℂ := by
    have h := V.sub_starProjection_mem_orthogonal (adjoint J f) w hw
    rw [inner_sub_right, sub_eq_zero] at h
    rw [adjoint_inner_right] at h
    exact h.symm
  refine ⟨u, ⟨V.starProjection_apply_mem _, he⟩, ?_⟩
  rintro y ⟨hy, hy'⟩
  have hd : y-u ∈ V := V.sub_mem hy (V.starProjection_apply_mem _)
  apply sub_eq_zero.mp
  refine inner_self_eq_zero.mp (show ⟪y-u, y-u⟫_ℂ = 0 from ?_)
  rw [inner_sub_right, hy' _ hd, he _ hd, sub_self]

theorem compression_order (J : E →L[ℂ] H) (V : Submodule ℂ E) [V.HasOrthogonalProjection] :
    0 ≤ compliance J V ∧ compliance J V ≤ J ∘L adjoint J := by
  have hp (U : Submodule ℂ E) [U.HasOrthogonalProjection] : 0 ≤ compliance J U :=
    ((IsPositive.of_isStarProjection isStarProjection_starProjection).conj_adjoint J).nonneg
  refine ⟨hp V, sub_nonneg.mp ?_⟩
  have he : J ∘L adjoint J - compliance J V = compliance J Vᗮ := by
    ext x
    simp [compliance, Submodule.starProjection_orthogonal_val]
  rw [he]; exact hp Vᗮ

/-- Approximation by admissible cutoffs in the energy norm suffices for
operator-norm convergence of the compressed compliance. -/
theorem compression_limit (J : E →L[ℂ] H) (hc : IsCompactOperator (J ∘L adjoint J))
    (V : ι → Submodule ℂ E) [∀ i, (V i).HasOrthogonalProjection]
    (hd : ∀ y : E, ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∃ z ∈ V i, dist y z < ε) :
    Tendsto (fun i => compliance J (V i)) l (𝓝 (J ∘L adjoint J)) := by
  apply dominated_norm_limit hc (Eventually.of_forall fun i => compression_order J (V i))
  intro x
  have hl : Tendsto (fun i => (V i).starProjection (adjoint J x)) l (𝓝 (adjoint J x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hd (adjoint J x) ε hε] with i hi
    obtain ⟨z, hz, hx⟩ := hi
    rw [dist_comm, Submodule.dist_starProjection_eq_infDist]
    exact (Metric.infDist_le_dist_of_mem hz).trans_lt hx
  exact (J.continuous.tendsto _).comp hl

end Jump

omit [CompleteSpace H] in
/-- An inverse identity for the response map K ↦ K (1+sK)⁻¹. -/
theorem response_difference (A B : H →L[ℂ] H) (s : ℂ)
    (ha : IsUnit (1 + s • A)) (hb : IsUnit (1 + s • B)) :
    A * Ring.inverse (1 + s • A) - B * Ring.inverse (1 + s • B) =
      Ring.inverse (1 + s • A) * (A - B) * Ring.inverse (1 + s • B) := by
  have hcomm : (1 + s • A) * A = A * (1 + s • A) := by
    rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  have h1 : (1 + s • A) * (A * Ring.inverse (1 + s • A)) = A := by
    rw [← mul_assoc, hcomm, mul_assoc, Ring.mul_inverse_cancel _ ha, mul_one]
  apply ha.mul_left_cancel
  rw [mul_sub, h1, ← mul_assoc (1 + s • A) (Ring.inverse _ * (A - B)) (Ring.inverse _),
    ← mul_assoc (1 + s • A) (Ring.inverse _) _, Ring.mul_inverse_cancel _ ha, one_mul]
  apply hb.mul_right_cancel
  simp only [sub_mul, mul_assoc, Ring.inverse_mul_cancel _ hb, mul_one]
  rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]; abel

omit [CompleteSpace H] in
private theorem inverse_norm {A : H →L[ℂ] H} {b : ℝ} (hb : b < 1)
    (hl : ‖A‖ ≤ b) (hu : IsUnit (1 + A)) :
    ‖Ring.inverse (1+A)‖ ≤ 1 / (1-b) := by
  let R := Ring.inverse (1 + A)
  have h : (1+A) * R = 1 := Ring.mul_inverse_cancel _ hu
  rw [add_mul, one_mul] at h
  have he : R = 1 - A * R := eq_sub_of_add_eq h
  have ht : ‖R‖ ≤ 1 + b * ‖R‖ := by
    calc
      _ = ‖1 - A * R‖ := congrArg norm he
      _ ≤ ‖(1 : H →L[ℂ] H)‖ + ‖A * R‖ := norm_sub_le ..
      _ ≤ _ := add_le_add norm_id_le ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right hl (norm_nonneg R)))
  change ‖R‖ ≤ _
  rw [le_div_iff₀ (by linarith : 0 < 1-b)]
  linarith

/-- Uniform resolvent control on each smaller disk. -/
theorem response_bound {A B : H →L[ℂ] H} {s : ℂ} {b : ℝ} (hb : b < 1)
    (ha : ‖s‖ * ‖A‖ ≤ b) (hc : ‖s‖ * ‖B‖ ≤ b) :
    ‖A * Ring.inverse (1 + s • A) - B * Ring.inverse (1 + s • B)‖ ≤
      (1 / (1-b)) ^ 2 * ‖A-B‖ := by
  have hu (X : H →L[ℂ] H) (hx : ‖s‖ * ‖X‖ ≤ b) : IsUnit (1 + s • X) := by
    have h : ‖-(s • X)‖ < 1 := by rw [norm_neg, norm_smul]; exact hx.trans_lt hb
    simpa using (Units.oneSub _ h).isUnit
  have hA := hu A ha
  have hB := hu B hc
  rw [response_difference A B s hA hB]
  have hap := inverse_norm hb (by rwa [norm_smul]) hA
  have hbp := inverse_norm hb (by rwa [norm_smul]) hB
  calc
    _ ≤ ‖Ring.inverse (1+s • A)‖ * ‖A-B‖ * ‖Ring.inverse (1+s • B)‖ := norm_mul₃_le ..
    _ ≤ (1/(1-b)) * ‖A-B‖ * (1/(1-b)) := by gcongr
    _ = _ := by ring

end Aperture

end Sloshing
