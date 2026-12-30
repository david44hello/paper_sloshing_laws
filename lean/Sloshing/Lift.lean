-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Thomson

public import Sloshing.Definitions

@[expose] public section
noncomputable section

namespace Sloshing.Lift

open Sloshing.Thomson Real Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace InnerProductSpace InnerProduct Topology

/-! # Weak lifting in graph coordinates

Use y = z + h in each vertical integral. Horizontal derivatives in the
Leibniz formula are taken at fixed physical height z. Fields are extended
by zero outside the interval (0,h] to use a product measure. -/

theorem Regular.continuousB {P : Shape} {h : ℝ} (r : Regular P h) : Continuous (P.B h) :=
  continuous_iff_continuousAt.mpr fun y => (r.vertical y).continuousAt

theorem regular_hyperbolic {k h : ℝ} (hk : 0 < k) (hh : 0 < h) :
    Regular (hyperbolic k) h := by
  have ht := profile_bounds hk hh (left_mem_Icc.mpr hh.le)
  exact ⟨ht.1, ht.2.1, fun y => (beta_derivatives hk hh y).1,
    fun y => (beta_derivatives hk hh y).2, by simp only [hyperbolic]; unfold dz; fun_prop,
    by simp only [hyperbolic]; unfold dh; fun_prop⟩

theorem regular_linear {h : ℝ} (hh : 0 < h) : Regular linear h := by
  refine ⟨zero_div _, div_self hh.ne', fun y => (hasDerivAt_id' y).div_const _, ?_,
    continuous_const, by simp only [linear]; fun_prop⟩
  intro y
  have d := ((hasDerivAt_id' h).const_add (y-h)).fun_div (hasDerivAt_id' h) hh.ne'
  simpa [linear] using d

section Column

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : Shape} {h : ℝ}

theorem flux_pair (s j : H) (u y : ℝ) (v : Test H) :
    ⟪flux P h s j u y, v.gradient y⟫_ℝ =
      P.Z h y * ⟪j, v.grad y⟫_ℝ + (P.B h y * u - P.D h y * ⟪j, s⟫_ℝ) * v.vert y := by
  simp [flux, Test.gradient, real_inner_smul_left, mul_comm]

theorem flux_sq (s j : H) (u y : ℝ) :
    ‖flux P h s j u y‖^2 =
      ‖j‖^2 * (P.Z h y)^2 + (P.B h y * u - P.D h y * ⟪j, s⟫_ℝ)^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [flux, norm_smul, mul_pow, mul_comm]

/-- The column formula uses the full norm of the vector field. -/
theorem column_eq (k h : ℝ) (s j : H) (u : ℝ) :
    (∫ y in (0:ℝ)..h, ‖flux (hyperbolic k) h s j u y‖^2) =
      column k h ‖j‖ ⟪j, s⟫_ℝ u := by
  simp only [flux_sq]
  rfl

private theorem int_of_cont {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hh : 0 < h) (hc : ContinuousOn f (Icc 0 h)) : IntervalIntegrable f volume 0 h :=
  ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hh.le])

theorem integrand_continuous (r : Regular P h) (s : H) {v : Test H} (hv : Smooth v h) :
    ContinuousOn (integrand P h s v) (Icc 0 h) :=
  ((r.continuousD.continuousOn.mul hv.vert).smul continuousOn_const).add
    (r.continuousB.continuousOn.smul hv.mixed)

/-- Vertical integration by parts, including both endpoints. -/
theorem vertical_parts (hh : 0 < h) (r : Regular P h) (j : H)
    {v : Test H} (hv : Smooth v h) :
    (∫ y in (0:ℝ)..h, P.Z h y * ⟪j, v.grad y⟫_ℝ + P.B h y * ⟪j, v.mixed y⟫_ℝ) =
    ⟪j, v.grad h⟫_ℝ := by
  have hd (y : ℝ) (hy : y ∈ Ioo (min 0 h) (max 0 h)) :
      HasDerivAt (fun t => ⟪j, v.grad t⟫_ℝ) ⟪j, v.mixed y⟫_ℝ y := by
    rw [min_eq_left hh.le, max_eq_right hh.le] at hy
    simpa using (hasDerivAt_const y j).inner ℝ (hv.cross y hy)
  rw [intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    r.continuousB.continuousOn (by rw [uIcc_of_le hh.le]; exact continuousOn_const.inner hv.grad)
    (fun y _ => r.vertical y) hd (r.continuousZ.intervalIntegrable _ _)
    (int_of_cont hh (continuousOn_const.inner hv.mixed)), r.top, r.bottom]
  ring

variable [CompleteSpace H]

/-- Local weak identity. The depth derivative terms cancel, including
the contribution from differentiating the vertical factor of the flux. -/
theorem column_parts (hh : 0 < h) (r : Regular P h) (s j : H) (u : ℝ)
    {v : Test H} (hv : Smooth v h) :
    (∫ y in (0:ℝ)..h, ⟪flux P h s j u y, v.gradient y⟫_ℝ) =
      ⟪j, v.grad h⟫_ℝ + u * phi P h v - ⟪j, leibniz P h s v⟫_ℝ := by
  have hi := int_of_cont hh (integrand_continuous r s hv)
  have hc := r.continuousB.continuousOn (s := Icc 0 h)
  have he : ⟪j, leibniz P h s v⟫_ℝ =
      ∫ y in (0:ℝ)..h, ⟪j, integrand P h s v y⟫_ℝ := by
    rw [leibniz, r.bottom, zero_mul, zero_smul, zero_add]
    exact ((innerSL ℝ j).intervalIntegral_comp_comm hi).symm
  have h₁ : IntervalIntegrable (fun y => P.Z h y * ⟪j, v.grad y⟫_ℝ +
      P.B h y * ⟪j, v.mixed y⟫_ℝ) volume 0 h := int_of_cont hh
    ((r.continuousZ.continuousOn.mul (continuousOn_const.inner hv.grad)).add
      (hc.mul (continuousOn_const.inner hv.mixed)))
  have h₂ : IntervalIntegrable (fun y => u * (P.B h y * v.vert y)) volume 0 h :=
    int_of_cont hh (continuousOn_const.mul (hc.mul hv.vert))
  have h₃ : IntervalIntegrable (fun y => ⟪j, integrand P h s v y⟫_ℝ) volume 0 h :=
    int_of_cont hh (continuousOn_const.inner (integrand_continuous r s hv))
  rw [he, ← vertical_parts hh r j hv, phi, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add h₁ h₂, ← intervalIntegral.integral_sub
      (h₁.add h₂) h₃]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only
  rw [flux_pair, integrand, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  ring

/-- Recover the vector gradient from the directional Leibniz rule. -/
theorem expand_leibniz (hh : 0 < h) (r : Regular P h) {s g : H} {v : Test H}
    (hv : Smooth v h) (paths : Directions P h s v g) : g = leibniz P h s v := by
  apply ext_inner_left ℝ
  intro e
  obtain ⟨d, f, h₀, hd, hf, hg⟩ := paths e
  have hi := int_of_cont hh (integrand_continuous r s hv)
  have he : ⟪e, ∫ y in (0:ℝ)..h, integrand P h s v y⟫_ℝ =
      ∫ y in (0:ℝ)..h, ⟪e, integrand P h s v y⟫_ℝ :=
    ((innerSL ℝ e).intervalIntegral_comp_comm hi).symm
  rw [hg, leibniz, inner_add_right, he, r.bottom]
  simp only [zero_mul, zero_smul, inner_zero_right, zero_add]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hh.le] at hy
  have hp : HasDerivAt (fun τ => P.B (d τ) (y - h + d τ))
      (P.D h y * ⟪e, s⟫_ℝ) 0 := by
    have hb : HasDerivAt (fun t => P.B t (y-h+t)) (P.D h y) (d 0) := by
      rw [h₀]
      exact r.depth y
    exact hb.comp 0 hd
  dsimp only
  rw [(hp.fun_mul (hf y hy).2).deriv, h₀, sub_add_cancel, (hf y hy).1,
    integrand, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  ring

end Column

section Product

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {μ : Measure X} {h : X → ℝ}

omit [MeasurableSpace X] in
theorem slice_inner {x : X} (hx : 0 ≤ h x) (q v : X → ℝ → E) :
    (∫ y : ℝ, ⟪extend h q (x,y), extend h v (x,y)⟫_ℝ) =
      ∫ y in (0:ℝ)..h x, ⟪q x y, v x y⟫_ℝ := by
  rw [intervalIntegral.integral_of_le hx, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ Ioc 0 (h x) <;> simp [extend, hy]

omit [MeasurableSpace X] in
theorem slice_norm {x : X} (hx : 0 ≤ h x) (q : X → ℝ → E) :
    (∫ y : ℝ, ‖extend h q (x,y)‖^2) = ∫ y in (0:ℝ)..h x, ‖q x y‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using slice_inner hx q q

/-- Integrability of the scalar column energies is sufficient to build
an actual square-integrable vector field on the product. -/
theorem memLp_extend {q : X → ℝ → E}
    (hm : AEStronglyMeasurable (extend h q) (μ.prod volume))
    (hf : ∀ᵐ x ∂μ, IntervalIntegrable (fun y => ‖q x y‖^2) volume 0 (h x))
    (hh : ∀ᵐ x ∂μ, 0 ≤ h x)
    (hi : Integrable (fun x => ∫ y in (0:ℝ)..h x, ‖q x y‖^2) μ) :
    MemLp (extend h q) 2 (μ.prod volume) := by
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply (integrable_prod_iff (hm.norm.pow 2)).mpr
  constructor
  · filter_upwards [hf] with x hx
    have he : (fun y => ‖extend h q (x,y)‖^2) =
        (Ioc 0 (h x)).indicator (fun y => ‖q x y‖^2) := by
      funext y
      by_cases hy : y ∈ Ioc 0 (h x) <;> simp [extend, hy]
    change Integrable (fun y => ‖extend h q (x,y)‖^2) volume
    rw [he]
    exact hx.1.integrable_indicator measurableSet_Ioc
  · apply hi.congr
    filter_upwards [hh] with x hx
    simp only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), slice_norm hx]

variable [SFinite μ]

/-- Fubini for vector fields represented by the prescribed components. -/
theorem bulk_inner {Q V : Bulk μ E} {q v : X → ℝ → E}
    (hq : ⇑Q =ᵐ[μ.prod volume] extend h q) (hv : ⇑V =ᵐ[μ.prod volume] extend h v)
    (hh : ∀ᵐ x ∂μ, 0 ≤ h x) :
    ⟪Q, V⟫_ℝ = ∫ x, (∫ y in (0:ℝ)..h x, ⟪q x y, v x y⟫_ℝ) ∂μ := by
  rw [L2.inner_def, integral_prod _ (L2.integrable_inner (𝕜 := ℝ) Q V)]
  apply integral_congr_ae
  filter_upwards [hh, Measure.ae_ae_of_ae_prod hq, Measure.ae_ae_of_ae_prod hv] with x hx h₁ h₂
  rw [← slice_inner hx]
  apply integral_congr_ae
  filter_upwards [h₁, h₂] with y hy hz
  rw [hy, hz]

theorem bulk_norm {Q : Bulk μ E} {q : X → ℝ → E} (hq : ⇑Q =ᵐ[μ.prod volume] extend h q)
    (hh : ∀ᵐ x ∂μ, 0 ≤ h x) :
    ‖Q‖^2 = ∫ x, (∫ y in (0:ℝ)..h x, ‖q x y‖^2) ∂μ := by
  simpa only [real_inner_self_eq_norm_sq] using bulk_inner hq hq hh

end Product

section Surface

variable {X F W H V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {μ : Measure X} {J : W →L[ℝ] F} {w h : X → ℝ}
  (A : Surface μ J w H) {s : X → H} {P : Shape}

/-- Removing a constant from the auxiliary test does not change its pairing. -/
theorem center (x y : F) (c : ℝ) :
    Integrable (fun z => A.val x z * (A.val y z + c)) μ ∧
    (∫ z, A.val x z * (A.val y z + c) ∂μ) = ⟪x, y⟫_ℝ := by
  simp only [mul_add]
  refine ⟨(A.pair_int x y).add ((A.val_int x).mul_const _), ?_⟩
  rw [integral_add (A.pair_int x y) ((A.val_int x).mul_const _),
    A.pair, integral_mul_const, A.mean, zero_mul, add_zero]

variable [CompleteSpace F] [CompleteSpace W]

def work (A : Surface μ J w H) (x : F) (v : W) :=
  ∫ z, ⟪current A x z, A.grad v z⟫_ℝ ∂μ

/-- The adjoint of the embedding solves the horizontal weak equation. -/
theorem horizontal (x : F) (v : W) : work A x v = ⟪x, J v⟫_ℝ := by
  unfold work current
  rw [A.dir, adjoint_inner_left]

variable [CompleteSpace H] [SFinite μ]

/-- Integrated weak lifting formula on smooth tests. Fubini is applied to
the actual product-space inner product, then each column is integrated by
parts and the constant in the auxiliary representative is removed. -/
theorem integrated_parts (x : F) {Q Y : Bulk μ (Vector H)} {v : X → Test H} {t φ : W}
    (hr : ∀ᵐ z ∂μ, 0 < h z ∧ Regular P (h z))
    (hq : ⇑Q =ᵐ[μ.prod volume] extend h (field A P h s x))
    (hy : ⇑Y =ᵐ[μ.prod volume] extend h (fun z => (v z).gradient))
    (ht : Admissible A P h s t φ v) :
    ⟪Q, Y⟫_ℝ = work A x t + ⟪x, J φ⟫_ℝ - work A x φ := by
  obtain ⟨c, hc⟩ := ht
  obtain ⟨hi, he⟩ := center A x (J φ) c
  have hu : Integrable (fun z => ⟪current A x z, A.grad t z⟫_ℝ) μ := A.dir_int _ _
  have hv : Integrable (fun z => ⟪current A x z, A.grad φ z⟫_ℝ) μ := A.dir_int _ _
  rw [bulk_inner hq hy (hr.mono fun _ hz => hz.1.le), ← he, work, work,
    ← integral_add hu hi, ← integral_sub (hu.fun_add hi) hv]
  apply integral_congr_ae
  filter_upwards [hr, hc] with z hz htest
  obtain ⟨hs, htop, hval, hgrad⟩ := htest
  unfold field
  rw [column_parts hz.1 hz.2 _ _ _ hs, htop, hval,
    expand_leibniz hz.1 hz.2 hs hgrad, sub_add_cancel]

/-- Weak identity for all finite energy tests by density. -/
theorem weak {T : V →L[ℝ] F} {D : V →ₗᵢ[ℝ] Bulk μ (Vector H)} {smooth : Set V}
    (dense : Dense smooth) (tests : Tests A P h s T D smooth)
    (hr : ∀ᵐ z ∂μ, 0 < h z ∧ Regular P (h z))
    (x : F) {Q : Bulk μ (Vector H)}
    (hq : ⇑Q =ᵐ[μ.prod volume] extend h (field A P h s x)) :
    ∀ v, ⟪Q, D v⟫_ℝ = ⟪x, T v⟫_ℝ := by
  apply weak_of_dense dense J (work A x) (horizontal A x)
  intro v hv
  obtain ⟨t, φ, b, htop, hy, ht⟩ := tests v hv
  exact ⟨t, φ, htop, integrated_parts A x hr hq hy ht⟩

end Surface

section Construction

variable {X F W H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure X} {J : W →L[ℝ] F} {w h : X → ℝ} {s : X → H} {k a b S R : ℝ}

/-- Joint measurability follows from measurable depth, current and slope. -/
theorem measurable_flux (k : ℝ) (hh : Measurable h) (hs : AEStronglyMeasurable s μ)
    {j : X → H} {u : X → ℝ} (hj : AEStronglyMeasurable j μ)
    (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (extend h (fun z => flux (hyperbolic k) (h z) (s z) (j z) (u z)))
      (μ.prod volume) := by
  let C := {p : X × ℝ | 0 < p.2 ∧ p.2 ≤ h p.1}
  have hc : MeasurableSet C := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (hh.comp measurable_fst))
  let q := fun p : X × ℝ => flux (hyperbolic k) (h p.1) (s p.1) (j p.1) (u p.1) p.2
  have he : extend h (fun z => flux (hyperbolic k) (h z) (s z) (j z) (u z)) = C.indicator q := by
    funext p
    by_cases ht : p.2 ∈ Ioc 0 (h p.1)
    · have hp : p ∈ C := ht
      simp [extend, ht, hp, q]
    · have hp : p ∉ C := ht
      simp [extend, ht, hp]
  have h₀ : Measurable (fun p : X × ℝ => beta k (h p.1) p.2) := by
    unfold beta
    fun_prop
  have h₁ : Measurable (fun p : X × ℝ => dz k (h p.1) p.2) := by
    unfold dz
    fun_prop
  have h₂ : Measurable (fun p : X × ℝ => dh k (h p.1) p.2) := by
    unfold dh
    fun_prop
  rw [he]
  apply AEStronglyMeasurable.indicator _ hc
  exact (WithLp.prod_continuous_toLp 2 H ℝ).comp_aestronglyMeasurable
    ((h₁.aestronglyMeasurable.smul hj.comp_fst).prodMk
      ((h₀.aestronglyMeasurable.mul hu.comp_fst).sub
        (h₂.aestronglyMeasurable.mul (hj.inner (𝕜 := ℝ) hs).comp_fst)))

theorem slope_bound {s : H} (j : H) (hs : ‖s‖ ≤ S) :
    ⟪j, s⟫_ℝ^2 ≤ S^2 * ‖j‖^2 := by
  have h := real_inner_mul_inner_self_le j s
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← sq, mul_comm (‖j‖^2)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hs 2)
    (sq_nonneg _))

variable (A : Surface μ J w H)

/-- Weighted energy identity for the horizontal solution. -/
theorem current_energy (x : F) (hw : ∀ᵐ z ∂μ, 0 < w z) :
    Integrable (fun z => ‖current A x z‖^2 / w z) μ ∧
    (∫ z, ‖current A x z‖^2 / w z ∂μ) = energy J x := by
  let u := (J†) x
  have he : (fun z => ‖current A x z‖^2 / w z) =ᵐ[μ]
      fun z => ⟪w z • A.grad u z, A.grad u z⟫_ℝ := by
    filter_upwards [hw] with z hz
    dsimp only [current, u]
    rw [norm_smul, Real.norm_of_nonneg hz.le, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    field_simp
  exact ⟨(A.dir_int u u).congr he.symm, by
    rw [integral_congr_ae he, A.dir, real_inner_self_eq_norm_sq]; rfl⟩

def cost (A : Surface μ J w H) (k : ℝ) (h : X → ℝ) (s : X → H) (x : F) (z : X) :=
  column k (h z) ‖current A x z‖ ⟪current A x z, s z⟫_ℝ (A.val x z)

omit [CompleteSpace F] [CompleteSpace W] in
theorem load_mass (x : F) : Integrable (fun z => A.val x z ^ 2) μ ∧
    (∫ z, A.val x z ^ 2 ∂μ) = ‖x‖^2 := by
  simp only [sq]
  exact ⟨A.pair_int _ _, (A.pair x x).trans (real_inner_self_eq_norm_mul_norm x)⟩

theorem field_measurable (g : Geometry A h s k a b S R) (x : F) :
    AEStronglyMeasurable (extend h (field A (hyperbolic k) h s x)) (μ.prod volume) :=
  measurable_flux k g.depth g.slope (g.weightMeas.smul (g.gradient _))
    (A.val_int x).aestronglyMeasurable

theorem cost_measurable (g : Geometry A h s k a b S R) (x : F) :
    AEStronglyMeasurable (cost A k h s x) μ := by
  have hm := (field_measurable A g x).norm.pow 2
  apply hm.integral_prod_right'.congr
  filter_upwards [g.bounds] with z hz
  simp only [Pi.pow_apply, slice_norm hz.1.le, field, column_eq, cost]

/-- Establish square integrability for either horizontal weight and
retain the normalized current bound needed by the min-max estimate. -/
theorem cost_integrable (g : Geometry A h s k a b S R) (hk : 0 < k) (ha : 0 ≤ a) (x : F) :
    Integrable (cost A k h s x) μ ∧
    Integrable (fun z => ‖current A x z‖^2 / weight k (h z)) μ ∧
    (∫ z, ‖current A x z‖^2 / weight k (h z) ∂μ) ≤ R * energy J x := by
  obtain ⟨hi, he⟩ := current_energy A x (g.bounds.mono fun _ hz => hz.2.2.2.1)
  have ratio : ∀ᵐ z ∂μ, ‖‖current A x z‖^2 / weight k (h z)‖ ≤ R * (‖current A x z‖^2 / w z) := by
    filter_upwards [g.bounds] with z hz
    have hp := weight_pos hk hz.1
    have hw := hz.2.2.2.1
    rw [Real.norm_of_nonneg (by positivity)]
    field_simp
    linarith [mul_le_mul_of_nonneg_left hz.2.2.2.2 (sq_nonneg ‖current A x z‖)]
  have hj : AEStronglyMeasurable (current A x) μ := g.weightMeas.smul (g.gradient _)
  have hm : Measurable (fun z => weight k (h z)) := by
    simp only [weight, tanh_eq_sinh_div_cosh]
    have := g.depth
    fun_prop
  have hn : Integrable (fun z => ‖current A x z‖^2 / weight k (h z)) μ :=
    (hi.const_mul R).mono' ((hj.norm.pow 2).aemeasurable.div hm.aemeasurable).aestronglyMeasurable
      ratio
  refine ⟨?_, hn, ?_⟩
  · apply ((hn.const_mul (peak k a b S 1)).add
      ((load_mass A x).1.const_mul (offset k b 1))).mono' (cost_measurable A g x)
    filter_upwards [g.bounds] with z hz
    have hc : 0 ≤ cost A k h s x z :=
      intervalIntegral.integral_nonneg hz.1.le (fun _ _ => by positivity)
    rw [Real.norm_of_nonneg hc]
    exact column_uniform hk ha hz.1 hz.2.1 zero_lt_one (slope_bound _ hz.2.2.1) _
  · rw [← he, ← integral_const_mul]
    exact integral_mono_ae hn (hi.const_mul _)
      (ratio.mono fun _ ht => (le_norm_self _).trans ht)

end Construction

section Assembly

variable {X F W H V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {μ : Measure X} [SFinite μ] {J : W →L[ℝ] F} {w h : X → ℝ} {s : X → H}
  {k a b S R : ℝ} (A : Surface μ J w H)

/-- A load produces a genuine bulk field with the prescribed representative
and the normalized column data. Neither its existence nor the integration
of its squared norm is assumed. -/
theorem construct (g : Geometry A h s k a b S R) (hk : 0 < k) (ha : 0 ≤ a) (x : F) :
    ∃ Q : Bulk μ (Vector H),
      ⇑Q =ᵐ[μ.prod volume] extend h (field A (hyperbolic k) h s x) ∧
      Columns μ k a b S R (energy J x) (‖x‖^2) (‖Q‖^2) := by
  obtain ⟨hc, hj, he⟩ := cost_integrable A g hk ha x
  let q := field A (hyperbolic k) h s x
  have hh : ∀ᵐ z ∂μ, 0 ≤ h z := g.bounds.mono fun _ hz => hz.1.le
  have hi : MemLp (extend h q) 2 (μ.prod volume) := by
    apply memLp_extend (field_measurable A g x) _ hh
    · simpa only [field, column_eq] using! hc
    · filter_upwards [g.bounds] with z hz
      simp only [field, flux_sq, hyperbolic]
      apply Continuous.intervalIntegrable
      unfold beta dz dh
      fun_prop
  let Q := hi.toLp (extend h q)
  have hq : ⇑Q =ᵐ[μ.prod volume] extend h q := hi.coeFn_toLp
  obtain ⟨hu, hm⟩ := load_mass A x
  refine ⟨Q, hq, h, (fun z => ‖current A x z‖), (fun z => ⟪current A x z, s z⟫_ℝ),
    A.val x, ?_, hj, hu, hc, he, hm, ?_⟩
  · filter_upwards [g.bounds] with z hz
    exact ⟨hz.1, hz.2.1, slope_bound _ hz.2.2.1⟩
  · rw [bulk_norm hq hh]
    simp only [q, field, column_eq]

variable [CompleteSpace H] {T : V →L[ℝ] F} {D : V →ₗᵢ[ℝ] Bulk μ (Vector H)}
  {smooth : Set V}

omit [CompleteSpace V] in
/-- The lifting and its weak and energy identities for every load. -/
theorem lifting (g : Geometry A h s k a b S R) (hk : 0 < k) (ha : 0 ≤ a)
    (dense : Dense smooth) (tests : Tests A (hyperbolic k) h s T D smooth) :
    ∃ Q : F → Bulk μ (Vector H),
      (∀ x v, ⟪Q x, D v⟫_ℝ = ⟪x, T v⟫_ℝ) ∧
      (∀ x, Columns μ k a b S R (energy J x) (‖x‖^2) (‖Q x‖^2)) ∧
      ∀ x, ⇑(Q x) =ᵐ[μ.prod volume] extend h (field A (hyperbolic k) h s x) := by
  choose Q hq hc using construct A g hk ha
  refine ⟨Q, fun x => weak A dense tests ?_ x (hq x), hc, hq⟩
  exact g.bounds.mono fun _ hz => ⟨hz.1, regular_hyperbolic hk hz.1⟩

/-- All-depth enclosure from the horizontal Dirichlet form, geometry,
smooth derivative data and spectral levels. The current, bulk field,
weak pairing, Fubini formula and column bounds are all derived. -/
theorem enclosure (g : Geometry A h s k a b S 1) (hk : 0 < k)
    (ha : 0 ≤ a) (hab : a ≤ b) {ε : ℝ} (he : 0 < ε)
    (dense : Dense smooth) (tests : Tests A (hyperbolic k) h s T D smooth)
    {r : ℕ} {l σ : ℝ} (hl : 0 < l) (hσ : 0 < σ) (ht : Level (energy T) r (1/l)) (hj : Level (energy J) r (1/σ)) :
    1/l ≤ peak k a b S ε / σ + offset k b ε := by
  obtain ⟨Q, hw, hc, _⟩ := lifting A g hk ha dense tests
  exact allDepth D Q hw hc hk ha hab he hl hσ ht hj

omit [CompleteSpace V] in
/-- A separate energy estimate, for instance on a shoreline sector,
also gives a weak lift. This version requires no uniform slope bound and
covers the linear profile. -/
theorem fromCost {P : Shape} (x : F) (dense : Dense smooth) (tests : Tests A P h s T D smooth)
    (hr : ∀ᵐ z ∂μ, 0 < h z ∧ Regular P (h z))
    (hm : AEStronglyMeasurable (extend h (field A P h s x)) (μ.prod volume))
    (hc : Integrable (fun z => ∫ y in (0:ℝ)..h z, ‖field A P h s x z y‖^2) μ) :
    ∃ Q : Bulk μ (Vector H), (∀ v, ⟪Q, D v⟫_ℝ = ⟪x, T v⟫_ℝ) ∧
      ⇑Q =ᵐ[μ.prod volume] extend h (field A P h s x) ∧
      ‖Q‖^2 = ∫ z, (∫ y in (0:ℝ)..h z, ‖field A P h s x z y‖^2) ∂μ := by
  have hh := hr.mono (fun _ hz => hz.1.le)
  have hi : MemLp (extend h (field A P h s x)) 2 (μ.prod volume) := by
    apply memLp_extend hm _ hh hc
    filter_upwards [hr] with z hz
    have hb := hz.2.continuousB
    have hd := hz.2.continuousD
    have hu := hz.2.continuousZ
    simp only [field, flux_sq]
    apply Continuous.intervalIntegrable
    fun_prop
  exact ⟨hi.toLp _, weak A dense tests hr x hi.coeFn_toLp, hi.coeFn_toLp, bulk_norm hi.coeFn_toLp hh⟩

end Assembly

section Bounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {k h M N : ℝ} {v : Test H}

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- Size of the auxiliary test on a column. -/
theorem phi_bound (hk : 0 < k) (hh : 0 < h)
    (hm : ∀ y ∈ Icc 0 h, ‖v.vert y‖ ≤ M) :
    ‖phi (hyperbolic k) h v‖ ≤ h * M := by
  have hl := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h)
    (f := fun y => beta k h y * v.vert y) (C := M)
  rw [show h * M = M * |h - 0| by rw [sub_zero, abs_of_pos hh, mul_comm]]
  apply hl
  intro y hy
  have ht : y ∈ Icc 0 h := by rw [uIoc_of_le hh.le] at hy; exact Ioc_subset_Icc_self hy
  have hb := (profile_bounds hk hh ht).2.2.1
  rw [norm_mul, Real.norm_of_nonneg hb.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hb.2).trans (hm _ ht)

/-- Pointwise gradient estimate, with the integrated factor one half
on the slope term. -/
theorem leibniz_bound (hk : 0 < k) (hh : 0 < h) (s : H)
    (hm : ∀ y ∈ Icc 0 h, ‖v.vert y‖ ≤ M)
    (hn : ∀ y ∈ Icc 0 h, ‖v.mixed y‖ ≤ N) :
    ‖leibniz (hyperbolic k) h s v‖ ≤ 1/2 * ‖s‖ * M + h * N := by
  have r := regular_hyperbolic hk hh
  have hM := (norm_nonneg _).trans (hm _ (left_mem_Icc.mpr hh.le))
  have hi : IntervalIntegrable (fun y => dh k h y * (‖s‖ * M)) volume 0 h := by
    apply Continuous.intervalIntegrable
    unfold dh
    fun_prop
  rw [leibniz, r.bottom, zero_mul, zero_smul, zero_add]
  calc
    _ ≤ ∫ y in (0:ℝ)..h, dh k h y * (‖s‖ * M) + N := by
      apply intervalIntegral.norm_integral_le_of_norm_le hh.le _
        (hi.add intervalIntegrable_const)
      filter_upwards with y hy
      have ht := Ioc_subset_Icc_self hy
      obtain ⟨_, _, hb, hd⟩ := profile_bounds hk hh ht
      apply (norm_add_le _ _).trans
      simp only [hyperbolic, norm_smul, norm_mul, Real.norm_of_nonneg hd, Real.norm_of_nonneg hb.1]
      apply add_le_add
      · rw [mul_right_comm, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hm y ht) (norm_nonneg _)) hd
      · exact (mul_le_of_le_one_left (norm_nonneg _) hb.2).trans (hn y ht)
    _ ≤ _ := by
      rw [intervalIntegral.integral_add hi intervalIntegrable_const,
        intervalIntegral.integral_mul_const, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, (integral_dh_first hk hh).1, mul_assoc (1/2 : ℝ)]
      exact add_le_add (mul_le_mul_of_nonneg_right (integral_dh_first hk hh).2 (by positivity)) le_rfl

end Bounds

namespace Example

/-- Two equal surface masses with opposite values for mean-zero data. -/
def μ : Measure ℝ := ENNReal.ofReal (1/2) • (Measure.dirac 1 + Measure.dirac (-1))

instance : IsFiniteMeasure μ where
  measure_univ_lt_top := by
    simp [μ]

theorem int (f : ℝ → ℝ) : Integrable f μ := by
  unfold μ
  exact ((integrable_dirac (by simp)).add_measure
    (integrable_dirac (by simp))).smul_measure ENNReal.ofReal_ne_top

theorem avg (f : ℝ → ℝ) : (∫ z, f z ∂μ) = (f 1 + f (-1))/2 := by
  rw [μ, integral_smul_measure, integral_add_measure
    (integrable_dirac (by simp)) (integrable_dirac (by simp)), integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
  ring

def c := √(tanh 1)
theorem c_pos : 0 < c := Real.sqrt_pos.mpr (tanh_pos zero_lt_one)
theorem c_sq : c^2 = tanh 1 := Real.sq_sqrt (tanh_pos zero_lt_one).le

def J := ContinuousLinearMap.id ℝ ℝ
def T := c • J

def A : Surface μ J (fun _ => tanh 1) ℝ where
  val x z := x*z
  grad u _ := u/c
  val_int _ := int _
  mean x := by rw [avg]; ring
  pair_int _ _ := int _
  pair x y := by rw [avg]; simp; ring
  dir_int _ _ := int _
  dir u v := by
    rw [avg, ← c_sq]
    simp only [Real.inner_apply, smul_eq_mul]
    have := c_pos
    field_simp
    ring

theorem geometry : Geometry A (fun _ => 1) (fun _ => 0) 1 1 1 0 1 := by
  refine ⟨measurable_const, aestronglyMeasurable_const, aestronglyMeasurable_const,
    fun _ => aestronglyMeasurable_const, ?_⟩
  filter_upwards with z
  simp [weight, tanh_pos zero_lt_one]

/-- A constant horizontal gradient on the unit column. -/
def unitVec : Vector ℝ := WithLp.toLp 2 (1, 0)
def unitField := extend (fun _ : ℝ => 1) (fun _ _ => unitVec)

theorem unitVec_sq : ‖unitVec‖^2 = 1 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [unitVec]

theorem unitMem : MemLp unitField 2 (μ.prod volume) := by
  apply memLp_extend
  · have he : unitField = {p : ℝ × ℝ | p.2 ∈ Ioc 0 1}.indicator (fun _ => unitVec) := by
      funext p
      simp only [unitField, extend, Set.indicator, Set.mem_ofPred_eq]
    change AEStronglyMeasurable unitField _
    rw [he]
    exact aestronglyMeasurable_const.indicator (measurable_snd measurableSet_Ioc)
  · exact Eventually.of_forall fun _ => intervalIntegrable_const
  · exact Eventually.of_forall fun _ => zero_le_one
  · exact int _

def U : Bulk μ (Vector ℝ) := unitMem.toLp unitField

theorem unit_norm : ‖U‖ = 1 := by
  have hu : ⇑U =ᵐ[μ.prod volume] unitField := unitMem.coeFn_toLp
  have he := bulk_norm (h := fun _ : ℝ => 1) (q := fun _ _ => unitVec) hu
    (Eventually.of_forall fun _ => zero_le_one)
  rw [avg] at he
  norm_num [unitVec_sq] at he
  exact he.resolve_right (by linarith [norm_nonneg U])

def D : ℝ →ₗᵢ[ℝ] Bulk μ (Vector ℝ) where
  toLinearMap := LinearMap.toSpanSingleton ℝ _ U
  norm_map' x := by
    change ‖x • U‖ = ‖x‖
    rw [norm_smul, unit_norm, mul_one]

def test (x : ℝ) : Test ℝ := ⟨fun _ => x, fun _ => 0, fun _ => 0⟩

theorem gradient (x : ℝ) :
    ⇑(D x) =ᵐ[μ.prod volume] extend (fun _ => 1) (fun _ => (test x).gradient) := by
  have hu : ⇑U =ᵐ[μ.prod volume] unitField := unitMem.coeFn_toLp
  change ⇑(x • U) =ᵐ[μ.prod volume] _
  filter_upwards [Lp.coeFn_smul x U, hu] with p hp ht
  rw [hp, Pi.smul_apply, ht]
  by_cases hy : p.2 ∈ Ioc (0:ℝ) 1
  · simp only [unitField, extend, hy, indicator_of_mem]
    apply WithLp.ofLp_injective 2
    simp [Test.gradient, test, unitVec]
  · simp [unitField, extend, hy]

theorem tests : Tests A (hyperbolic 1) (fun _ => 1) (fun _ => 0) T D univ := by
  intro x _
  refine ⟨c*x, 0, fun _ => test x, rfl, gradient x, 0, ?_⟩
  filter_upwards with z
  refine ⟨⟨continuousOn_const, continuousOn_const, continuousOn_const,
    fun y _ => hasDerivAt_const y x⟩, ?_, ?_, ?_⟩
  · change c * x / c = x
    have := c_pos
    field_simp
  · simp [A, J, phi, test]
  · intro e
    refine ⟨fun _ => 1, fun _ _ => 0, rfl, ?_, ?_, ?_⟩
    · simpa using hasDerivAt_const (0:ℝ) (1:ℝ)
    · intro y _
      exact ⟨rfl, by simpa [test] using hasDerivAt_const (0:ℝ) (0:ℝ)⟩
    · simp [A]

/-- A nonzero instance of the full construction and all-depth theorem. -/
example {ε : ℝ} (he : 0 < ε) :
    1 / (1 / tanh 1) ≤ peak 1 1 1 0 ε / 1 + offset 1 1 ε := by
  have ht (x : ℝ) : energy T x = 1 / (1 / tanh 1) * ‖x‖^2 := by
    simp [energy, T, J, adjoint_id, mul_pow, c_sq]
  have hj (x : ℝ) : energy J x = 1 / 1 * ‖x‖^2 := by simp [energy, J, adjoint_id]
  exact enclosure A geometry zero_lt_one zero_le_one le_rfl he dense_univ tests
    (one_div_pos.mpr (tanh_pos zero_lt_one)) zero_lt_one
    (firstLevel one_ne_zero (fun x => (ht x).le) (ht 1))
    (firstLevel one_ne_zero (fun x => (hj x).le) (hj 1))

end Example

/-- A sloping column with nonzero vertical and mixed derivatives.
The auxiliary value is one half and its gradient is three halves. -/
example :
    (∫ y in (0:ℝ)..1, ⟪flux linear 1 (2:ℝ) 3 5 y,
      (Test.mk (fun r => r) (fun _ => 1) (fun _ => 1)).gradient y⟫_ℝ) = 1 := by
  let v : Test ℝ := ⟨fun r => r, fun _ => 1, fun _ => 1⟩
  have hv : Smooth v 1 :=
    ⟨continuousOn_id, continuousOn_const, continuousOn_const, fun y _ => hasDerivAt_id' y⟩
  have hp : phi linear 1 v = 1/2 := by
    simp [phi, linear, v, integral_id]
  have hg : leibniz linear 1 2 v = 3/2 := by
    have eq : integrand linear 1 2 v = fun y => 2 - y := by
      funext y
      simp [integrand, linear, v]
      ring
    rw [leibniz, (regular_linear zero_lt_one).bottom, zero_mul, zero_smul, zero_add,
      eq, intervalIntegral.integral_sub intervalIntegrable_const
        (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const,
        integral_id]
    norm_num
  change (∫ y in (0:ℝ)..1, ⟪flux linear 1 (2:ℝ) 3 5 y, v.gradient y⟫_ℝ) = 1
  rw [column_parts zero_lt_one (regular_linear zero_lt_one) _ _ _ hv, hp, hg]
  norm_num [v]

end Sloshing.Lift
