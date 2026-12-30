-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Sloshing.Modal
public import Sloshing.Infinite

public import Sloshing.Definitions

@[expose] public section
noncomputable section
namespace Sloshing.Coordinates

/-! # Vehicle coordinates and surface moments

The energy inner product is the Dirichlet integral without density. The
target of the trace is the *mean-zero* surface space. We use the same weak
Steklov system as Law 1. Its energy basis and expansion are derived in Modal.
The vehicle axes are ordered (X,Y,yaw) and (Z,roll,pitch).

For the integral definitions, start with SurfaceModel.three_inputs,
SurfaceModel.six_inputs and SurfaceModel.shear_inputs. The corresponding
abstract results are moments, inertia_cross, static and complex_static.
Theorems cyclic and restored apply the real infinite-pencil results.
The synthesis results below them identify the kinetic and potential
forms, including the normalization of the displacement shear.
-/

open Sloshing.Modal Sloshing.Vehicle Sloshing.Infinite Filter Topology Matrix
open scoped RealInnerProductSpace Real

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : E →L[ℝ] H}
  {I : Type} {ρ g : ℝ}

section Spectrum

variable (S : Steklov T)

theorem freqSq_pos (hg : 0 < g) (n : ℕ) : 0 < freqSq S g n := mul_pos hg (S.pos n)

theorem freqSq_mono (hg : 0 < g) : Monotone (freqSq S g) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (S.mono h) hg.le

theorem omega_pos (hg : 0 < g) (n : ℕ) : 0 < omega S g n :=
  Real.sqrt_pos.mpr (freqSq_pos S hg n)

theorem omega_sq (hg : 0 < g) (n : ℕ) : omega S g n ^ 2 = freqSq S g n :=
  Real.sq_sqrt (freqSq_pos S hg n).le

/-- Compact trace rules out bounded rates. Otherwise all surface modes
lie in the image of one bounded ball, but no two are closer than one. -/
theorem freqSq_tendsto (hg : 0 < g) (hc : IsCompactOperator T) :
    Tendsto (freqSq S g) atTop atTop := by
  apply Tendsto.const_mul_atTop hg
  apply S.mono.tendsto_atTop_atTop
  intro b
  by_contra! h
  obtain ⟨K, hK, he⟩ := hc.image_closedBall_subset_compact (√b)
  have hin (n : ℕ) : S.basis n ∈ K := by
    refine he ⟨S.lift n, ?_, S.boundary n⟩
    have en : ‖S.lift n‖ ^ 2 = S.rate n := by
      rw [← real_inner_self_eq_norm_sq, S.weak, S.boundary,
        orthonormal_iff_ite.mp S.basis.orthonormal, ite_eq_left rfl, mul_one]
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Real.le_sqrt_of_sq_le (en.le.trans (h n).le)
  obtain ⟨_, _, φ, hφ, ht⟩ := hK.tendsto_subseq hin
  obtain ⟨n, hn⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq 1 one_pos
  have hd := hn n le_rfl (n+1) (Nat.le_succ n)
  have hne := (hφ (Nat.lt_succ_self n)).ne
  simp only [Function.comp_apply, dist_eq_norm] at hd
  have heq : ‖S.basis (φ n) - S.basis (φ (n+1))‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    norm_num [orthonormal_iff_ite.mp S.basis.orthonormal, S.basis.orthonormal.norm_eq_one,
      hne, hne.symm]
  nlinarith [norm_nonneg (S.basis (φ n) - S.basis (φ (n+1)))]

end Spectrum

theorem inertia_nonneg (J : I → E) (hρ : 0 < ρ) : (inertia ρ J).PosSemidef :=
  (Matrix.posSemidef_gram ℝ J).smul hρ.le

section Surface

variable (S : Steklov T) (J : I → E)

private theorem kinetic_mul (hρ : 0 < ρ) (n : ℕ) (i j : I) :
    kinetic S ρ J n i * kinetic S ρ J n j =
      ρ * (S.rate n * ⟪S.basis n, T (J i)⟫ * ⟪S.basis n, T (J j)⟫) := by
  unfold kinetic
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (mul_pos hρ (S.pos n)).le]
  ring

/-- The inverse moment uses surface Parseval, without any regularity
of the traces beyond membership in the surface space. -/
theorem surface_cross (hρ : 0 < ρ) (hg : 0 < g) (i j : I) :
    HasSum (fun n => (freqSq S g n)⁻¹ * (kinetic S ρ J n i * kinetic S ρ J n j))
      ((ρ / g) * surface T J i j) := by
  refine ((S.basis.hasSum_inner_mul_inner (T (J i)) (T (J j))).mul_left (ρ / g)).congr_fun
    (fun n => ?_)
  rw [kinetic_mul S J hρ, freqSq, real_inner_comm _ (T (J i))]
  have := S.pos n
  field_simp

theorem weighted_cross (hρ : 0 < ρ) (hg : 0 < g) (i j : I) :
    HasSum (fun n => g^2 / freqSq S g n * (kinetic S ρ J n i * kinetic S ρ J n j))
      (ρ * g * surface T J i j) := by
  have h := (surface_cross S J hρ hg i j).mul_left (g^2)
  rw [← mul_assoc, show g^2 * (ρ / g) = ρ * g by field_simp] at h
  simpa only [div_eq_mul_inv, mul_assoc] using h

end Surface

variable [CompleteSpace E]

/-- Equal work of the two wall loads on zero-trace tests identifies an
independently given family of impulsive potentials. -/
theorem impulsive_unique (J U : I → E) (hz : ∀ i, T (U i) = 0)
    (hw : ∀ i v, T v = 0 → ⟪v, U i⟫ = ⟪v, J i⟫) : U = impulsive T J := by
  funext i
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal (hz i : U i ∈ T.ker)
  intro v hv
  rw [inner_sub_right, hw i v hv, sub_self]

section Energy

variable (S : Steklov T) (J : I → E)

theorem energy_cross (hρ : 0 < ρ) (i j : I) :
    HasSum (fun n => kinetic S ρ J n i * kinetic S ρ J n j)
      (ρ * ⟪conv T (J i), conv T (J j)⟫) :=
  ((S.expansion (J i) (J j)).mul_left ρ).congr_fun (fun n => kinetic_mul S J hρ n i j)

theorem kinetic_sq (hρ : 0 < ρ) : RowsSq (kinetic S ρ J) := by
  intro i
  simpa only [Sq, sq] using (energy_cross S J hρ i i).summable

/-- Full cross Gram, including off-diagonal cyclic--restored entries. -/
theorem inertia_cross (hρ : 0 < ρ) (i j : I) :
    HasSum (fun n => kinetic S ρ J n i * kinetic S ρ J n j)
      (inertia ρ J i j - inertia ρ (impulsive T J) i j) := by
  have h₁ := T.ker.starProjection_inner_eq_zero (J i) _
    (T.ker.starProjection_apply_mem (J j))
  have h₂ := T.ker.starProjection_inner_eq_zero (J j) _
    (T.ker.starProjection_apply_mem (J i))
  rw [real_inner_comm] at h₂
  have e : ⟪conv T (J i), conv T (J j)⟫ =
      ⟪J i, J j⟫ - ⟪impulsive T J i, impulsive T J j⟫ := by
    change ⟪J i - T.ker.starProjection (J i), J j - T.ker.starProjection (J j)⟫ = _
    rw [inner_sub_right, h₁, sub_zero, inner_sub_left]
    rw [inner_sub_right, sub_eq_zero] at h₂
    rw [h₂]
    rfl
  simpa only [e, mul_sub, inertia, Matrix.of_apply] using energy_cross S J hρ i j

/-- Direct input to the cyclic three-axis pencil, also valid for any
family of rigid potentials. -/
theorem moments (hρ : 0 < ρ) (hg : 0 < g) (dry : Square I) :
    Moments (dry + inertia ρ (impulsive T J)) (dry + inertia ρ J)
      ((ρ / g) • surface T J) (kinetic S ρ J) (freqSq S g) where
  total i j := by simpa only [Matrix.add_apply, add_sub_add_left_eq_sub] using inertia_cross S J hρ i j
  surface := surface_cross S J hρ hg

end Energy

section Axes

/-! Use the surge and sway potentials themselves as energy extensions of
the centered coordinates. The vertical velocities on the surface are
0,0,0,1,y,-x. Only their mean-zero parts pair with the Steklov modes.
The constant heave velocity is treated explicitly in the surface realization
below. No pointwise regularity of the rotational potentials is required. -/

variable (S : Steklov T) (J : Six → E)

omit [CompleteSpace E] in
theorem displacement_cyclic (ρ : ℝ) (n : ℕ) (j : Three) :
    displacement S ρ J n (.inl j) = 0 := by
  simp [displacement, kinetic, vertical]

omit [CompleteSpace E] in
theorem displacement_heave (ρ : ℝ) (n : ℕ) : displacement S ρ J n (.inr 0) = 0 := by
  simp [displacement, kinetic, vertical]

omit [CompleteSpace E] in
theorem kinetic_heave (hz : T (J (.inr 0)) = 0) (ρ : ℝ) (n : ℕ) :
    kinetic S ρ J n (.inr 0) = 0 := by
  simp [kinetic, hz]

omit [CompleteSpace E] in
theorem displacement_roll (ρ : ℝ) (n : ℕ) :
    displacement S ρ J n (.inr 1) = kinetic S ρ J n (.inl 1) := rfl

omit [CompleteSpace E] in
theorem displacement_pitch (ρ : ℝ) (n : ℕ) :
    displacement S ρ J n (.inr 2) = -kinetic S ρ J n (.inl 0) := by
  simp [displacement, kinetic, vertical]

theorem displacement_sq (hρ : 0 < ρ) : RowsSq (displacement S ρ J) :=
  kinetic_sq S (vertical J) hρ

/-- Exact sum of the squared Euclidean row lengths, with the two form
energies evaluated on the harmonic components of the coordinate lifts. -/
theorem displacement_total (hρ : 0 < ρ) :
    HasSum (fun n => ∑ j, displacement S ρ J n j ^ 2)
      (ρ * (‖conv T (J (.inl 0))‖^2 + ‖conv T (J (.inl 1))‖^2)) := by
  have h := (energy_cross S J hρ (.inl 0) (.inl 0)).add
    (energy_cross S J hρ (.inl 1) (.inl 1))
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_add] at h
  refine h.congr_fun (fun n => ?_)
  simp [Fintype.sum_sum_type, Fin.sum_univ_three, displacement_cyclic,
    displacement_heave, displacement_roll, displacement_pitch, sq, add_comm]

omit [CompleteSpace E] in
theorem vertical_surface (hxy : ⟪T (J (.inl 0)), T (J (.inl 1))⟫ = 0) :
    surface T (vertical J) = restoring (rotation T J) := by
  have hyx := (real_inner_comm (T (J (.inl 0))) (T (J (.inl 1)))).trans hxy
  ext i j
  cases i with
  | inl i => cases j <;> simp [surface, vertical, restoring]
  | inr i =>
    cases j with
    | inl j => simp [surface, vertical, restoring]
    | inr j =>
      fin_cases i <;> fin_cases j <;>
        simp [surface, vertical, restoring, rotation, hxy, hyx]

omit [CompleteSpace E] in
/-- The entrywise correction in the original strong pencil. -/
theorem static (hρ : 0 < ρ) (hg : 0 < g)
    (hxy : ⟪T (J (.inl 0)), T (J (.inl 1))⟫ = 0) (K : Square Three) :
    Static (restoring K) (restoring (effective T ρ g J K)) (freqSq S g) g
      (displacement S ρ J) := by
  intro i j
  have h := weighted_cross S (vertical J) hρ hg i j
  rw [vertical_surface J hxy] at h
  have he : restoring K i j - restoring (effective T ρ g J K) i j =
      ρ * g * restoring (rotation T J) i j := by
    cases i <;> cases j <;> simp [restoring, effective]
  rw [he]
  exact h

theorem cyclic_cross (hρ : 0 < ρ) (i j : Three) :
    HasSum (fun n => kinetic S ρ J n (.inl i) * kinetic S ρ J n (.inl j))
      (cyclicBlock (inertia ρ J) i j - cyclicBlock (inertia ρ (impulsive T J)) i j) :=
  inertia_cross S J hρ (.inl i) (.inl j)

theorem corrected_cyclic_cross (hρ : 0 < ρ) (g : ℝ) (i j : Three) :
    let c := corrected (freqSq S g) g (kinetic S ρ J) (displacement S ρ J)
    HasSum (fun n => c n (.inl i) * c n (.inl j))
      (cyclicBlock (inertia ρ J) i j - cyclicBlock (inertia ρ (impulsive T J)) i j) := by
  simpa only [corrected_cyclic (displacement_cyclic S J ρ)] using cyclic_cross S J hρ i j

theorem sheared_sq (hρ : 0 < ρ) (hg : 0 < g) :
    RowsSq (corrected (freqSq S g) g (kinetic S ρ J) (displacement S ρ J)) :=
  corrected_sq (kinetic_sq S J hρ) (displacement_sq S J hρ)
    (freqSq_pos S hg) (freqSq_mono S hg) g

end Axes

section SurfaceRealization

open MeasureTheory

namespace SurfaceModel

variable {J : Six → E} {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν] (F : SurfaceModel T J ν)
include F

omit [CompleteSpace E] in
theorem centered : (∫ p, p.1 ∂ν) = 0 ∧ (∫ p, p.2 ∂ν) = 0 :=
  ⟨(integral_congr_ae F.surge).symm.trans (F.mean _),
    (integral_congr_ae F.sway).symm.trans (F.mean _)⟩

omit [CompleteSpace E] in
theorem orthogonal : ⟪T (J (.inl 0)), T (J (.inl 1))⟫ = 0 := by
  rw [F.pair, ← F.principal]
  apply integral_congr_ae
  filter_upwards [F.surge, F.sway] with p hx hy
  rw [hx, hy]

omit [CompleteSpace E] in
theorem heave_zero : T (J (.inr 0)) = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℝ), F.pair]
  apply integral_eq_zero_of_ae
  filter_upwards [F.heave] with p hp
  simp [hp]

omit [CompleteSpace E] in
theorem norm_sq (u : H) (f : ℝ × ℝ → ℝ) (hf : ∀ᵐ p ∂ν, F.r u p = f p) :
    ‖u‖^2 = ∫ p, f p ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, F.pair]
  exact integral_congr_ae (hf.mono fun p hp => by simp only [hp, sq])

omit [CompleteSpace E] in
theorem rotation_eq :
    rotation T J = diagonal ![0, (∫ p, p.2 ^ 2 ∂ν), (∫ p, p.1 ^ 2 ∂ν)] := by
  rw [rotation, F.norm_sq _ Prod.fst F.surge, F.norm_sq _ Prod.snd F.sway]

omit [CompleteSpace E] in
theorem kinetic_integral (S : Steklov T) (ρ : ℝ) (n : ℕ) (j : Six) :
    kinetic S ρ J n j =
      √(ρ * S.rate n) * ∫ p, F.r (T (J j)) p * F.r (S.basis n) p ∂ν := by
  rw [kinetic, real_inner_comm, F.pair]

omit [CompleteSpace E] in
/-- The heave column vanishes because the modes integrate to zero. The
pitch column uses -x even if the surface is not symmetric under reflection. -/
theorem vertical_pair (u : H) (j : Six) :
    ⟪u, T (vertical J j)⟫ = ∫ p, verticalVelocity p j * F.r u p ∂ν := by
  cases j with
  | inl j => simp [vertical, verticalVelocity]
  | inr j =>
    fin_cases j
    · simp [vertical, verticalVelocity, F.mean]
    · change ⟪u, T (J (.inl 1))⟫ = ∫ p, p.2 * F.r u p ∂ν
      rw [real_inner_comm, F.pair]
      exact integral_congr_ae (F.sway.mono fun p hp => congrArg (· * F.r u p) hp)
    · change ⟪u, T (-J (.inl 0))⟫ = ∫ p, -p.1 * F.r u p ∂ν
      rw [map_neg, inner_neg_right, real_inner_comm, F.pair]
      simp only [neg_mul, integral_neg]
      exact congrArg Neg.neg (integral_congr_ae
        (F.surge.mono fun p hp => congrArg (· * F.r u p) hp))

omit [CompleteSpace E] in
theorem displacement_integral (S : Steklov T) (ρ : ℝ) (n : ℕ) (j : Six) :
    displacement S ρ J n j =
      √(ρ * S.rate n) * ∫ p, verticalVelocity p j * F.r (S.basis n) p ∂ν := by
  rw [displacement, kinetic, F.vertical_pair]

omit [CompleteSpace E] in
theorem static_integral (S : Steklov T) (hρ : 0 < ρ) (hg : 0 < g) (K : Square Three) :
    Static (restoring K) (restoring (K - (ρ * g) •
      diagonal ![0, (∫ p, p.2 ^ 2 ∂ν), (∫ p, p.1 ^ 2 ∂ν)]))
      (freqSq S g) g (displacement S ρ J) := by
  rw [← F.rotation_eq]
  exact static S J hρ hg F.orthogonal K

end SurfaceModel

end SurfaceRealization

section ComplexRows

private theorem re_sq_le (z : ℂ) : z.re ^ 2 ≤ ‖z‖^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

private theorem im_sq_le (z : ℂ) : z.im ^ 2 ≤ ‖z‖^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq]
  exact le_add_of_nonneg_left (mul_self_nonneg _)

omit [CompleteSpace E] in
theorem act_sq [Fintype I] {b : ℕ → I → ℝ} (hb : RowsSq b) (q : I → ℂ) :
    Summable (fun n => ‖act b q n‖^2) := by
  have h := Summable.add (hb.eval (fun i => (q i).re)) (hb.eval (fun i => (q i).im))
  refine h.congr (fun n => ?_)
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [act, Complex.re_sum, Complex.im_sum, dotProduct, sq]

omit [CompleteSpace E] in
/-- Evaluation commutes with the real shear. The right side is the
normalized complex kinetic coupling used in Shear. -/
theorem act_corrected [Fintype I] (S : Steklov T) (hg : 0 < g)
    (b d : ℕ → I → ℝ) (q : I → ℂ) (n : ℕ) :
    act (corrected (freqSq S g) g b d) q n =
      ((omega S g n : ℂ) * act b q n - ((g / omega S g n : ℝ) : ℂ) * act d q n) /
        (omega S g n : ℂ) := by
  have hw : (omega S g n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (omega_pos S hg n).ne'
  simp only [act, corrected, Pi.sub_apply, shiftRows, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_sub, Complex.ofReal_mul, sub_mul, mul_assoc, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← omega_sq S hg n]
  push_cast
  field_simp

variable (S : Steklov T) (J : Six → E)

omit [CompleteSpace E] in
theorem act_displacement (ρ : ℝ) (q : Six → ℂ) (n : ℕ) :
    act (displacement S ρ J) q n =
      (kinetic S ρ J n (.inl 1) : ℂ) * q (.inr 1) -
      (kinetic S ρ J n (.inl 0) : ℂ) * q (.inr 2) := by
  simp [act, Fin.sum_univ_three, Fintype.sum_sum_type, displacement_cyclic, displacement_heave,
    displacement_roll, displacement_pitch, sub_eq_add_neg]

omit [CompleteSpace E] in
/-- Exact HasSum hypothesis of Shear.potential for every complex Q,
including independent phases of the two rotations. -/
theorem complex_static (hρ : 0 < ρ) (hg : 0 < g)
    (hxy : ⟪T (J (.inl 0)), T (J (.inl 1))⟫ = 0) (q : Six → ℂ) :
    HasSum (fun n => g^2 / (omega S g n)^2 * ‖act (displacement S ρ J) q n‖^2)
      (correction T ρ g J q) := by
  have hx := weighted_cross S J hρ hg (.inl 0) (.inl 0)
  have hy := weighted_cross S J hρ hg (.inl 1) (.inl 1)
  have h := weighted_cross S J hρ hg (.inl 0) (.inl 1)
  have he := ((hy.mul_right (‖q (.inr 1)‖^2)).add
    (hx.mul_right (‖q (.inr 2)‖^2))).sub
    (h.mul_right (2 * ((q (.inr 1)).re * (q (.inr 2)).re +
      (q (.inr 1)).im * (q (.inr 2)).im)))
  simp only [surface, Matrix.of_apply, real_inner_self_eq_norm_sq, hxy, mul_zero,
    zero_mul, sub_zero, mul_assoc, ← mul_add] at he
  rw [correction, mul_assoc]
  refine he.congr_fun (fun n => ?_)
  rw [omega_sq S hg, act_displacement]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem complex_summable (hρ : 0 < ρ) (hg : 0 < g) (q : Six → ℂ) :
    let b := act (kinetic S ρ J) q
    let d := act (displacement S ρ J) q
    let w := omega S g
    Summable (fun n => ‖b n‖^2) ∧ Summable (fun n => ‖d n‖^2) ∧
    Summable (fun n => ‖((w n : ℂ) * b n - ((g / w n : ℝ) : ℂ) * d n) / (w n : ℂ)‖^2) := by
  refine ⟨act_sq (kinetic_sq S J hρ) q, act_sq (displacement_sq S J hρ) q, ?_⟩
  simpa only [act_corrected S hg] using act_sq (sheared_sq S J hρ hg) q

end ComplexRows

section Mechanical

/-! The basis below belongs to the *coupled* real pencil. It is distinct
from the fixed-tank Steklov basis. The results use the lower-level Infinite
interface, so a Mechanical.Basis can be passed via its toSpectrum map. -/

variable (S : Steklov T) (hρ : 0 < ρ) (hg : 0 < g)

include hg in
/-- Law 4.2 with both physical matrices and the surface moment obtained
from the potential family. Compact trace gives the required divergence. -/
theorem cyclic (J : Three → E) (hc : IsCompactOperator T)
    {dry : Square Three} (hdry : dry.PosDef)
    (s : SpectralBasis (dry + inertia ρ (impulsive T J)) 0
      (kinetic_sq S J hρ) (freqSq S g)) :
    (∀ j : Three, s.value j = 0) ∧ (∀ i, freqSq S g i ≤ s.value (3+i)) ∧
    HasProd (fun i => s.value (3+i) / freqSq S g i)
      ((dry + inertia ρ J).det / (dry + inertia ρ (impulsive T J)).det) ∧
    HasSum (fun i => (freqSq S g i)⁻¹ - (s.value (3+i))⁻¹)
      (ρ / g * ((dry + inertia ρ J)⁻¹ * surface T J).trace) :=
  cyclic_laws hg s (hdry.add_posSemidef (inertia_nonneg _ hρ))
    (freqSq_pos S hg) (freqSq_mono S hg) (freqSq_tendsto S hg hc) (moments S J hρ hg dry)

/-- Law 4.3. Only the given dry inertia and the *effective* restoring
block need be positive definite. No moment, column, or series hypothesis
on the prescribed rigid potentials remains. -/
theorem restored (J : Six → E) (hc : IsCompactOperator T)
    (hxy : ⟪T (J (.inl 0)), T (J (.inl 1))⟫ = 0)
    {dry : Square Six}
    (hdry : dry.PosDef) (frozen : Square Three)
    (hk : (effective T ρ g J frozen).PosDef)
    (s : SpectralBasis (dry + inertia ρ (impulsive T J))
      (restoring (effective T ρ g J frozen)) (sheared_sq S J hρ hg) (freqSq S g)) :
    let A := dry + inertia ρ (impulsive T J)
    let law := Original A (restoring frozen) (kinetic S ρ J) (displacement S ρ J) (freqSq S g) g
    (∀ p, law 0 p ↔ ∃ q : Three → ℝ, p = (Sum.elim q 0, 0)) ∧
    (∀ z, (∃ p ≠ 0, law z p) ↔ ∃ i, s.value i = z) ∧
    (∀ j : Three, s.value j = 0) ∧ (∀ i, 0 < s.value (3+i)) ∧
    Tendsto s.value atTop atTop ∧ (∀ i, freqSq S g i ≤ s.value (6+i)) ∧
    ∃ p, HasProd (fun i => s.value (6+i) / freqSq S g i) p ∧
      (∏ j : Three, s.value (3+j.val)) * p =
        (cyclicBlock dry + cyclicBlock (inertia ρ J)).det * (effective T ρ g J frozen).det /
        A.det := by
  have ha := hdry.add_posSemidef (inertia_nonneg (impulsive T J) hρ)
  have hb := kinetic_sq S J hρ
  have hd := displacement_sq S J hρ
  have hx := freqSq_pos S hg
  have ho := freqSq_mono S hg
  have hs := static S J hρ hg hxy frozen
  exact ⟨original_zero hb hd hx ho hk hs (displacement_cyclic S J ρ),
    original_spectrum hb hd hx ho ha hk hs s,
    restored_laws s ha hk hx ho (freqSq_tendsto S hg hc) (corrected_cyclic_cross S J hρ g)⟩

end Mechanical

section Synthesis

/-- Realization of a square summable sequence in a real Hilbert basis.
This also gives a convergent series, not just formal coefficients. -/
private theorem synthesize (B : HilbertBasis ℕ ℝ H) {a : ℕ → ℝ} (ha : Sq a) :
    ∃ u : H, (∀ n, ⟪B n, u⟫ = a n) ∧ HasSum (fun n => a n • B n) u := by
  let c : lp (fun _ : ℕ => ℝ) 2 := ⟨a, by
    apply memℓp_gen
    simpa [Real.norm_eq_abs, Sq] using ha⟩
  refine ⟨B.repr.symm c, fun n => ?_, (B.hasSum_repr (B.repr.symm c)).congr_fun (fun n => ?_)⟩
  · rw [← B.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    rfl
  · rw [LinearIsometryEquiv.apply_symm_apply]
    rfl

omit [CompleteSpace E] in
theorem kinetic_dot [Fintype I] (S : Steklov T) (ρ : ℝ) (J : I → E) (q : I → ℝ) (n : ℕ) :
    kinetic S ρ J n ⬝ᵥ q = √(ρ * S.rate n) * ⟪S.basis n, T (assemble J q)⟫ := by
  simp only [dotProduct, kinetic, assemble, map_sum, map_smul, inner_sum, real_inner_smul_right,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [CompleteSpace E] in
theorem inertia_form [Fintype I] (ρ : ℝ) (J : I → E) (q : I → ℝ) :
    q ⬝ᵥ inertia ρ J *ᵥ q = ρ * ‖assemble J q‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [mulVec, dotProduct, inertia, Matrix.of_apply, assemble, sum_inner,
    real_inner_smul_left, inner_sum, real_inner_smul_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm (J i) (J j)]; ring

theorem velocity_synthesis (S : Steklov T) (hρ : 0 < ρ) {β : ℕ → ℝ} (hb : Sq β) :
    ∃ u : T.kerᗮ,
      HasSum (fun n => (β n / √(ρ * S.rate n)) • S.lift n) (u : E) ∧
      ∀ n, √(ρ * S.rate n) * ⟪S.basis n, T u⟫ = β n := by
  have ha : Sq (fun n => β n / √ρ) := by
    simpa only [Sq, div_eq_mul_inv, mul_pow] using hb.mul_right ((√ρ)⁻¹ ^ 2)
  obtain ⟨u, hu, hs⟩ := synthesize S.energyBasis ha
  refine ⟨u, ?_, fun n => ?_⟩
  · refine (hs.mapL T.kerᗮ.subtypeL).congr_fun (fun n => ?_)
    simp only [Steklov.energyBasis, HilbertBasis.coe_mkOfOrthogonalEqBot, Steklov.unitLift,
      Submodule.subtypeL_apply, Submodule.coe_smul_of_tower, smul_smul, Real.sqrt_mul hρ.le,
      div_eq_mul_inv, mul_inv, mul_assoc]
  · have he := hu n
    simp only [Steklov.energyBasis, HilbertBasis.coe_mkOfOrthogonalEqBot, S.coefficient] at he
    rw [Real.sqrt_mul hρ.le, mul_assoc, he, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hρ).ne']

/-- Twice the kinetic energy in the original variables. The absolute
potential is the sum of the rigid solution and the converging normalized
lift series. There is no cutoff of the modal velocity or the wall data. -/
theorem kinetic_energy [Fintype I] (S : Steklov T) (hρ : 0 < ρ) (J : I → E)
    (dry : Square I) (q : I → ℝ) {β : ℕ → ℝ} (hb : Sq β) :
    ∃ u : T.kerᗮ,
      HasSum (fun n => (β n / √(ρ * S.rate n)) • S.lift n) (u : E) ∧
      massPair (dry + inertia ρ (impulsive T J)) (kinetic S ρ J) (q, β) (q, β) =
        q ⬝ᵥ dry *ᵥ q + ρ * ‖assemble J q + (u : E)‖^2 := by
  obtain ⟨u, hs, hu⟩ := velocity_synthesis S hρ hb
  refine ⟨u, hs, ?_⟩
  let v := assemble J q + (u : E)
  have hp : T.ker.starProjection v = assemble (impulsive T J) q := by
    have hz : T.ker.starProjection (u : E) = 0 := by
      apply Submodule.eq_starProjection_of_mem_orthogonal T.ker.zero_mem
      rw [sub_zero]
      exact u.property
    rw [show v = assemble J q + (u : E) from rfl, map_add, hz, add_zero]
    simp only [assemble, impulsive, map_sum, map_smul]
  have hv (n : ℕ) :
      velocity (kinetic S ρ J) (q, β) n = kinetic S ρ (fun _ : Unit => v) n () := by
    change kinetic S ρ J n ⬝ᵥ q + β n = √(ρ * S.rate n) * ⟪S.basis n, T v⟫
    rw [kinetic_dot, show v = assemble J q + (u : E) from rfl, map_add, inner_add_right,
      mul_add, hu]
  have h := energy_cross S (fun _ : Unit => v) hρ () ()
  rw [real_inner_self_eq_norm_sq] at h
  have he := energy_split T v
  rw [hp] at he
  change q ⬝ᵥ (dry + inertia ρ (impulsive T J)) *ᵥ q +
    (∑' n, velocity (kinetic S ρ J) (q, β) n * velocity (kinetic S ρ J) (q, β) n) =
      q ⬝ᵥ dry *ᵥ q + ρ * ‖v‖^2
  simp only [hv, h.tsum_eq, add_mulVec, dotProduct_add, inertia_form, he]
  ring

private theorem velocity_norm [Fintype I] (S : Steklov T) (hρ : 0 < ρ)
    (J : I → E) (q : I → ℝ) {β : ℕ → ℝ} (hb : Sq β) :
    ∃ u : T.kerᗮ,
      HasSum (fun n => (β n / √(ρ * S.rate n)) • S.lift n) (u : E) ∧
      HasSum (fun n => (velocity (kinetic S ρ J) (q, β) n)^2)
        (ρ * ‖assemble J q + (u : E)‖^2 - q ⬝ᵥ inertia ρ (impulsive T J) *ᵥ q) := by
  obtain ⟨u, hu, he⟩ := kinetic_energy S hρ J 0 q hb
  have hv : Sq (velocity (kinetic S ρ J) (q, β)) := Sq.add ((kinetic_sq S J hρ).eval q) hb
  refine ⟨u, hu, ?_⟩
  simp only [massPair, zero_add, zero_mulVec, dotProduct_zero] at he
  rw [← he, add_sub_cancel_left]
  simpa only [sq] using hv.hasSum

omit [CompleteSpace E] in
theorem elevation_weight (S : Steklov T) (hρ : 0 < ρ) (hg : 0 < g) (β : ℕ → ℝ) (n : ℕ) :
    ρ * g * elevationCoeff S ρ β n ^ 2 = |freqSq S g n| * β n ^ 2 := by
  rw [elevationCoeff, mul_pow, Real.sq_sqrt (div_pos (S.pos n) hρ).le,
    abs_of_pos (freqSq_pos S hg n), freqSq]
  field_simp

omit [CompleteSpace E] in
/-- The weighted energy domain is precisely square summability of the
physical surface coefficients. -/
theorem elevation_iff (S : Steklov T) (hρ : 0 < ρ) (hg : 0 < g) (β : ℕ → ℝ) :
    Weighted (freqSq S g) β ↔ Sq (elevationCoeff S ρ β) := by
  constructor
  · intro h
    refine (h.mul_left (ρ * g)⁻¹).congr (fun n => ?_)
    rw [← elevation_weight S hρ hg, inv_mul_cancel_left₀ (mul_pos hρ hg).ne']
  · intro h
    exact (h.mul_left (ρ * g)).congr (elevation_weight S hρ hg β)

omit [CompleteSpace E] in
theorem elevation_synthesis (S : Steklov T) (hρ : 0 < ρ) (hg : 0 < g)
    {β : ℕ → ℝ} (hb : Weighted (freqSq S g) β) :
    ∃ η : H, (∀ n, ⟪S.basis n, η⟫ = elevationCoeff S ρ β n) ∧
      HasSum (fun n => elevationCoeff S ρ β n • S.basis n) η :=
  synthesize S.basis ((elevation_iff S hρ hg β).mp hb)

end Synthesis

section Gravity

variable (S : Steklov T) (J : Six → E)

omit [CompleteSpace E] in
theorem tilt_eq (T : E →L[ℝ] H) (q : Six → ℝ) :
    tilt T J q = q (.inr 1) • T (J (.inl 1)) - q (.inr 2) • T (J (.inl 0)) := by
  simp [tilt, assemble, Fintype.sum_sum_type, Fin.sum_univ_three, vertical, sub_eq_add_neg]

omit [CompleteSpace E] in
theorem static_form (hxy : ⟪T (J (.inl 0)), T (J (.inl 1))⟫ = 0)
    (ρ g : ℝ) (K : Square Three) (q : Six → ℝ) :
    q ⬝ᵥ restoring (effective T ρ g J K) *ᵥ q =
      q ⬝ᵥ restoring K *ᵥ q - ρ * g * ‖tilt T J q‖^2 := by
  have he : restoring (effective T ρ g J K) =
      restoring K - inertia (ρ * g) (fun j => T (vertical J j)) := by
    change _ = restoring K - (ρ * g) • surface T (vertical J)
    rw [vertical_surface J hxy]
    ext i j
    cases i <;> cases j <;> simp [restoring, effective]
  rw [he, sub_mulVec, dotProduct_sub, inertia_form]
  simp only [assemble, tilt, map_sum, map_smul]

omit [CompleteSpace E] in
private theorem root_identity (hρ : 0 < ρ) (n : ℕ) :
    ρ * √(S.rate n / ρ) = √(ρ * S.rate n) := by
  rw [Real.sqrt_div (S.pos n).le, Real.sqrt_mul hρ.le, ← mul_div_assoc,
    div_eq_iff (Real.sqrt_pos.mpr hρ).ne']
  linear_combination -√(S.rate n) * Real.sq_sqrt hρ.le

omit [CompleteSpace E] in
/-- The gravitational mixed term before completing the square. -/
theorem elevation_cross (hρ : 0 < ρ) (g : ℝ) {β : ℕ → ℝ} {η : H}
    (he : ∀ n, ⟪S.basis n, η⟫ = elevationCoeff S ρ β n) (q : Six → ℝ) :
    HasSum (fun n => g * β n * (displacement S ρ J n ⬝ᵥ q))
      (ρ * g * ⟪η, tilt T J q⟫) := by
  refine ((S.basis.hasSum_inner_mul_inner η (tilt T J q)).mul_left (ρ * g)).congr_fun
    (fun n => ?_)
  rw [real_inner_comm _ η, he, elevationCoeff, displacement, kinetic_dot, tilt,
    ← root_identity S hρ]
  ring

omit [CompleteSpace E] in
/-- In surface coordinates, the shear is simply addition of the tilt. -/
theorem elevation_shear (hρ : 0 < ρ) (hg : 0 < g) {β : ℕ → ℝ} {η : H}
    (he : ∀ n, ⟪S.basis n, η⟫ = elevationCoeff S ρ β n) (q : Six → ℝ) (n : ℕ) :
    ⟪S.basis n, η + tilt T J q⟫ =
      elevationCoeff S ρ (shear (freqSq S g) g (displacement S ρ J) (q, β)).2 n := by
  rw [inner_add_right, he]
  change √(S.rate n / ρ) * β n + ⟪S.basis n, tilt T J q⟫ =
    √(S.rate n / ρ) * (β n + shiftRows (freqSq S g) g (displacement S ρ J) n ⬝ᵥ q)
  rw [mul_add, shiftRows, smul_dotProduct, smul_eq_mul, displacement, kinetic_dot,
    ← root_identity S hρ, freqSq, tilt]
  have hp := S.pos n
  have h := (eq_div_iff hρ.ne').mp (Real.sq_sqrt (div_pos hp hρ).le)
  field_simp
  linear_combination -⟪S.basis n, T (assemble (vertical J) q)⟫ * h

omit [CompleteSpace E] in
theorem elevation_energy (hρ : 0 < ρ) (hg : 0 < g) {β : ℕ → ℝ} {η : H}
    (he : ∀ n, ⟪S.basis n, η⟫ = elevationCoeff S ρ β n) :
    HasSum (fun n => freqSq S g n * β n * β n) (ρ * g * ‖η‖^2) := by
  refine ((S.basis.hasSum_norm_inner_sq η).mul_left (ρ * g)).congr_fun (fun n => ?_)
  rw [Real.norm_eq_abs, sq_abs, he, elevation_weight S hρ hg, abs_of_pos (freqSq_pos S hg n)]
  ring

omit [CompleteSpace E] in
/-- Twice the potential energy, from an arbitrary displacement in the
form domain. The normalized series yields the tank-relative elevation η. -/
theorem potential_energy (hρ : 0 < ρ) (hg : 0 < g)
    (hxy : ⟪T (J (.inl 0)), T (J (.inl 1))⟫ = 0) (K : Square Three) (q : Six → ℝ)
    {β : ℕ → ℝ} (hb : Weighted (freqSq S g) β) :
    ∃ η : H, HasSum (fun n => (√(S.rate n / ρ) * β n) • S.basis n) η ∧
      HasSum (fun n => g * β n * (displacement S ρ J n ⬝ᵥ q))
        (ρ * g * ⟪η, tilt T J q⟫) ∧
      let p := shear (freqSq S g) g (displacement S ρ J) (q, β)
      stiffPair (restoring (effective T ρ g J K)) (freqSq S g) p p =
        q ⬝ᵥ restoring K *ᵥ q + ρ * g * (‖η‖^2 + 2 * ⟪η, tilt T J q⟫) := by
  obtain ⟨η, he, hs⟩ := elevation_synthesis S hρ hg hb
  refine ⟨η, hs, elevation_cross S J hρ g he q, ?_⟩
  have h := elevation_energy S hρ hg (elevation_shear S J hρ hg he q)
  dsimp only [stiffPair]
  rw [h.tsum_eq, norm_add_sq_real]
  change q ⬝ᵥ restoring (effective T ρ g J K) *ᵥ q + _ = _
  rw [static_form J hxy]
  ring

end Gravity

section Wall

/-! The corrected coupling itself has a Dirichlet interpretation. Remove
the work on F from the weak Stokes--Joukowski data. In the mean-zero
space the work of the constant heave velocity is already zero. -/

variable (S : Steklov T) (J : Six → E)

theorem wall_pair (T : E →L[ℝ] H) (j : Six) (u : E) :
    ⟪wall T J j, u⟫ = ⟪J j, u⟫ - ⟪T (vertical J j), T u⟫ := by
  change InnerProductSpace.toDual ℝ E (wall T J j) u = _
  rw [wall, LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem wall_impulsive (T : E →L[ℝ] H) :
    impulsive T (wall T J) = impulsive T J := by
  apply impulsive_unique
  · exact fun i => T.ker.starProjection_apply_mem _
  · intro i v hv
    have hp := T.ker.starProjection_inner_eq_zero (wall T J i) v hv
    rw [inner_sub_left, sub_eq_zero, wall_pair, hv, inner_zero_right, sub_zero] at hp
    rw [real_inner_comm, real_inner_comm (J i), hp]
    rfl

/-- The effective row c/ω is exactly the kinetic row of the wall load.
In particular it is independent of gravity. -/
theorem corrected_eq_wall (ρ : ℝ) (hg : 0 < g) :
    corrected (freqSq S g) g (kinetic S ρ J) (displacement S ρ J) =
      kinetic S ρ (wall T J) := by
  funext n i
  have he := wall_pair J T i (S.lift n)
  rw [real_inner_comm _ (wall T J i), real_inner_comm _ (J i), S.weak, S.weak, S.boundary,
    real_inner_comm (S.basis n)] at he
  have hp := S.pos n
  simp only [corrected, Pi.sub_apply, shiftRows, Pi.smul_apply, smul_eq_mul, displacement,
    kinetic, freqSq]
  field_simp
  linear_combination -√(ρ * S.rate n) * he

theorem sheared_cross (hρ : 0 < ρ) (hg : 0 < g) (i j : Six) :
    let a := corrected (freqSq S g) g (kinetic S ρ J) (displacement S ρ J)
    HasSum (fun n => a n i * a n j)
      (inertia ρ (wall T J) i j - inertia ρ (impulsive T J) i j) := by
  rw [corrected_eq_wall S J ρ hg]
  simpa only [wall_impulsive] using inertia_cross S (wall T J) hρ i j

omit [CompleteSpace E] in
theorem normalized (ρ : ℝ) (hg : 0 < g) (n : ℕ) (i : Six) :
    coupling S ρ g J n i / omega S g n =
      corrected (freqSq S g) g (kinetic S ρ J) (displacement S ρ J) n i := by
  have := omega_pos S hg n
  simp only [coupling, corrected, shiftRows, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    ← omega_sq S hg n]
  field_simp

/-- The squared Hilbert--Schmidt norm of the effective coupling.
The sum over the six axes is the Euclidean squared length. -/
theorem coupling_total (hρ : 0 < ρ) (hg : 0 < g) :
    HasSum (fun n => (omega S g n ^ 2)⁻¹ * ∑ i, coupling S ρ g J n i ^ 2)
      (inertia ρ (wall T J) - inertia ρ (impulsive T J)).trace := by
  let a := corrected (freqSq S g) g (kinetic S ρ J) (displacement S ρ J)
  have hs : HasSum (fun n => ∑ i, a n i * a n i)
      (∑ i, (inertia ρ (wall T J) i i - inertia ρ (impulsive T J) i i)) :=
    hasSum_sum fun i _ => sheared_cross S J hρ hg i i
  refine hs.congr_fun (fun n => ?_)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sq, show a n i = _ from (normalized S J ρ hg n i).symm, div_pow, div_eq_inv_mul]

end Wall

section Physical
open MeasureTheory
namespace SurfaceModel

variable {J : Six → E} {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν] (F : SurfaceModel T J ν)
include F

theorem wall_work (i : Six) (u : E) :
    ⟪wall T J i, u⟫ + (∫ p, verticalVelocity p i * F.r (T u) p ∂ν) = ⟪J i, u⟫ := by
  rw [wall_pair, ← F.vertical_pair, real_inner_comm (T u), sub_add_cancel]

omit [CompleteSpace E] in
theorem tilt_integral (q : Six → ℝ) (η : H) :
    ⟪η, tilt T J q⟫ =
      ∫ p, F.r η p * (p.2 * q (.inr 1) - p.1 * q (.inr 2)) ∂ν := by
  have hi (i : Three) : Integrable (fun p => F.r η p * F.r (T (J (.inl i))) p) ν :=
    (F.mem η).integrable_mul (F.mem (T (J (.inl i))))
  rw [tilt_eq, inner_sub_right, real_inner_smul_right, real_inner_smul_right, F.pair, F.pair,
    ← integral_const_mul, ← integral_const_mul, ← integral_sub
      ((hi 1).const_mul _) ((hi 0).const_mul _)]
  apply integral_congr_ae
  filter_upwards [F.surge, F.sway] with p hx hy
  rw [hx, hy]
  ring

omit [CompleteSpace E] in
theorem b_eq (S : Steklov T) (ρ : ℝ) : F.b S ρ = kinetic S ρ J :=
  funext fun n => funext fun i => (F.kinetic_integral S ρ n i).symm

omit [CompleteSpace E] in
theorem d_eq (S : Steklov T) (ρ : ℝ) : F.d S ρ = displacement S ρ J :=
  funext fun n => funext fun i => (F.displacement_integral S ρ n i).symm

/-- Input to Mechanical.cyclic, using the cyclic restriction of the very
same six potentials. U is an independently specified impulsive solution. -/
theorem three_inputs (S : Steklov T) (hρ : 0 < ρ) (hg : 0 < g)
    (U : Six → E) (hz : ∀ i, T (U i) = 0)
    (hw : ∀ i v, T v = 0 → ⟪v, U i⟫ = ⟪v, J i⟫) (dry : Square Three) :
    Moments (dry + cyclicBlock (inertia ρ U)) (dry + cyclicBlock (inertia ρ J))
      ((ρ / g) • F.gramF) (fun n i => F.b S ρ n (.inl i)) (freqSq S g) := by
  rw [impulsive_unique J U hz hw, F.b_eq]
  constructor
  · intro i j
    simpa only [Matrix.add_apply, add_sub_add_left_eq_sub] using cyclic_cross S J hρ i j
  · intro i j
    simpa only [surface, Matrix.of_apply, F.pair, Matrix.smul_apply, smul_eq_mul, gramF]
      using surface_cross S J hρ hg (.inl i) (.inl j)

/-- All six-axis row, column and static hypotheses of Mechanical.restored,
with the Gram identity on the entire matrix. -/
theorem six_inputs (S : Steklov T) (hρ : 0 < ρ) (hg : 0 < g)
    (U : Six → E) (hz : ∀ i, T (U i) = 0)
    (hw : ∀ i v, T v = 0 → ⟪v, U i⟫ = ⟪v, J i⟫) (K : Square Three) :
    RowsSq (F.b S ρ) ∧ RowsSq (F.d S ρ) ∧
    (∀ n (j : Three), F.d S ρ n (.inl j) = 0) ∧
    (∀ n, F.d S ρ n (.inr 0) = 0 ∧ F.b S ρ n (.inr 0) = 0) ∧
    (∀ i j, HasSum (fun n => F.b S ρ n i * F.b S ρ n j)
      (inertia ρ J i j - inertia ρ U i j)) ∧
    Static (restoring K) (restoring (K - (ρ * g) •
      diagonal ![0, (∫ p, p.2 ^ 2 ∂ν), (∫ p, p.1 ^ 2 ∂ν)]))
      (freqSq S g) g (F.d S ρ) := by
  rw [impulsive_unique J U hz hw, F.b_eq, F.d_eq]
  exact ⟨kinetic_sq S J hρ, displacement_sq S J hρ, displacement_cyclic S J ρ,
    fun n => ⟨displacement_heave S J ρ n, kinetic_heave S J F.heave_zero ρ n⟩,
    inertia_cross S J hρ, F.static_integral S hρ hg K⟩

/-- Inputs for the complex shear on each rigid displacement Q. The
weighted sum includes the physical moments in principal axes. -/
theorem shear_inputs (S : Steklov T) (hρ : 0 < ρ) (hg : 0 < g) (q : Six → ℂ) :
    let w := omega S g
    let B := act (F.b S ρ) q
    let D := act (F.d S ρ) q
    (∀ n, 0 < w n) ∧ (∀ n, w 0 ≤ w n) ∧
    Summable (fun n => ‖B n‖^2) ∧ Summable (fun n => ‖D n‖^2) ∧
    HasSum (fun n => g^2 / (w n)^2 * ‖D n‖^2)
      (ρ * g * ((∫ p, p.2 ^ 2 ∂ν) * ‖q (.inr 1)‖^2 +
        (∫ p, p.1 ^ 2 ∂ν) * ‖q (.inr 2)‖^2)) := by
  rw [F.b_eq, F.d_eq]
  refine ⟨omega_pos S hg, fun n => Real.sqrt_le_sqrt (freqSq_mono S hg (Nat.zero_le n)),
    act_sq (kinetic_sq S J hρ) q, act_sq (displacement_sq S J hρ) q, ?_⟩
  simpa only [correction, F.norm_sq _ Prod.fst F.surge, F.norm_sq _ Prod.snd F.sway] using
    complex_static S J hρ hg F.orthogonal q

omit [CompleteSpace E] in
private theorem tilt_integrable (η : H) (q : Six → ℝ) :
    Integrable (fun p => F.r η p * (p.2 * q (.inr 1) - p.1 * q (.inr 2))) ν := by
  have hi (i : Three) : Integrable (fun p => F.r η p * F.r (T (J (.inl i))) p) ν :=
    (F.mem η).integrable_mul (F.mem (T (J (.inl i))))
  refine (((hi 1).const_mul (q (.inr 1))).sub ((hi 0).const_mul (q (.inr 2)))).congr ?_
  filter_upwards [F.surge, F.sway] with p hx hy
  simp only [Pi.sub_apply, hx, hy]
  ring

open scoped ComplexConjugate

omit [CompleteSpace E] in
private theorem wave_norm (u v : H) :
    (∫ p, ‖F.wave u v p‖^2 ∂ν) = ‖u‖^2 + ‖v‖^2 := by
  rw [F.norm_sq u (F.r u) (ae_of_all _ fun _ => rfl),
    F.norm_sq v (F.r v) (ae_of_all _ fun _ => rfl),
    ← integral_add (F.mem u).integrable_sq (F.mem v).integrable_sq]
  simp only [Complex.sq_norm, Complex.normSq_apply, wave]
  simp only [sq]

omit [CompleteSpace E] in
private theorem wave_tilt (u v : H) (q : Six → ℂ) :
    (∫ p, (F.wave u v p * conj ((p.2 : ℂ) * q (.inr 1) - (p.1 : ℂ) * q (.inr 2))).re ∂ν) =
      ⟪u, tilt T J (fun i => (q i).re)⟫ + ⟪v, tilt T J (fun i => (q i).im)⟫ := by
  rw [F.tilt_integral, F.tilt_integral, ← integral_add
    (F.tilt_integrable u (fun i => (q i).re)) (F.tilt_integrable v (fun i => (q i).im))]
  apply integral_congr_ae
  filter_upwards [] with p
  simp [wave]
  ring

omit [CompleteSpace E] in
/-- Both terms of the complex gravitational increment in the frozen
paper, before completion of the square. The input on β is exactly the
finite-energy condition used in Shear. -/
theorem complex_increment (S : Steklov T) (hρ : 0 < ρ) (hg : 0 < g) (q : Six → ℂ)
    {β : ℕ → ℂ} (hb : Summable (fun n => omega S g n ^ 2 * ‖β n‖^2)) :
    ∃ u v : H,
      HasSum (fun n => (√(S.rate n / ρ) * (β n).re) • S.basis n) u ∧
      HasSum (fun n => (√(S.rate n / ρ) * (β n).im) • S.basis n) v ∧
      HasSum (fun n => omega S g n ^ 2 * ‖β n‖^2)
        (ρ * g * ∫ p, ‖F.wave u v p‖^2 ∂ν) ∧
      HasSum (fun n => 2 * g * (β n * conj (act (F.d S ρ) q n)).re)
        (2 * ρ * g * ∫ p, (F.wave u v p *
          conj ((p.2 : ℂ) * q (.inr 1) - (p.1 : ℂ) * q (.inr 2))).re ∂ν) := by
  have part (f : ℂ → ℝ) (hf : ∀ z, (f z)^2 ≤ ‖z‖^2) :
      Weighted (freqSq S g) (fun n => f (β n)) := by
    apply hb.of_nonneg_of_le (fun _ => by positivity)
    intro n
    rw [omega_sq S hg, abs_of_pos (freqSq_pos S hg n)]
    exact mul_le_mul_of_nonneg_left (hf _) (freqSq_pos S hg n).le
  obtain ⟨u, hu, su⟩ := elevation_synthesis S hρ hg (part Complex.re re_sq_le)
  obtain ⟨v, hv, sv⟩ := elevation_synthesis S hρ hg (part Complex.im im_sq_le)
  refine ⟨u, v, su, sv, ?_, ?_⟩
  · rw [F.wave_norm, mul_add]
    refine ((elevation_energy S hρ hg hu).add (elevation_energy S hρ hg hv)).congr_fun
      (fun n => ?_)
    rw [omega_sq S hg, Complex.sq_norm, Complex.normSq_apply]
    ring
  · rw [F.wave_tilt, F.d_eq, mul_assoc 2 ρ g, mul_assoc 2, mul_add (ρ * g)]
    have hr := elevation_cross S J hρ g hu (fun i => (q i).re)
    have hi := elevation_cross S J hρ g hv (fun i => (q i).im)
    refine ((hr.add hi).mul_left 2).congr_fun (fun n => ?_)
    simp [act, dotProduct, Complex.re_sum, Complex.im_sum]
    ring

/-- Complex kinetic energy with the physical integral rows. The two
convergent lift series are the real and imaginary sloshing potentials.
Adding the impulsive energy to the modal sum gives the absolute fluid
energy. Dry inertia can be added to both sides. -/
theorem complex_kinetic (S : Steklov T) (hρ : 0 < ρ) (q : Six → ℂ)
    {β : ℕ → ℂ} (hb : Summable (fun n => ‖β n‖^2)) :
    let x := fun i => (q i).re
    let y := fun i => (q i).im
    let P := inertia ρ (impulsive T J)
    ∃ u v : T.kerᗮ,
      HasSum (fun n => ((β n).re / √(ρ * S.rate n)) • S.lift n) (u : E) ∧
      HasSum (fun n => ((β n).im / √(ρ * S.rate n)) • S.lift n) (v : E) ∧
      HasSum (fun n => ‖β n + act (F.b S ρ) q n‖^2)
        (ρ * (‖assemble J x + (u : E)‖^2 + ‖assemble J y + (v : E)‖^2) -
          (x ⬝ᵥ P *ᵥ x + y ⬝ᵥ P *ᵥ y)) := by
  intro x y P
  have hr : Sq (fun n => (β n).re) :=
    hb.of_nonneg_of_le (fun _ => sq_nonneg _) fun n => re_sq_le (β n)
  have hi : Sq (fun n => (β n).im) :=
    hb.of_nonneg_of_le (fun _ => sq_nonneg _) fun n => im_sq_le (β n)
  obtain ⟨u, hu, su⟩ := velocity_norm S hρ J x hr
  obtain ⟨v, hv, sv⟩ := velocity_norm S hρ J y hi
  refine ⟨u, v, hu, hv, ?_⟩
  rw [F.b_eq, mul_add, ← sub_add_sub_comm]
  refine (su.add sv).congr_fun (fun n => ?_)
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [act, velocity, dotProduct, Complex.re_sum, Complex.im_sum, x, y, sq, add_comm]

end SurfaceModel
end Physical

end Sloshing.Coordinates
