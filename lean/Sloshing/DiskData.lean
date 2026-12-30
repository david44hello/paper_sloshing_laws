-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Disk
public import Sloshing.Master
public import Sloshing.Gap
public import Sloshing.Uniform
public import Sloshing.Annulus

public import Sloshing.Definitions

@[expose] public section
noncomputable section

open ContinuousLinearMap Filter Topology Set
open scoped InnerProductSpace ComplexConjugate

namespace Sloshing.DiskData
open Disk

/-!
# The two chamber calculations in Corollary 1

Take the jump to be the upper trace minus the lower trace. Height increases
upwards in both chambers. The scalar state in `Disk.Flow` is potential and
upward derivative divided by k.

The full comparison retains a constant jump coordinate, even though the
lower constant costs no energy. In a nonconstant harmonic, the same Green
calculation gives the action of the compliance on a complete jump basis.

* `Slit.ofTraces` and `Slit.comparison` construct the full comparison.
  `Chambers.quotient` gives the exact minimum on the split disk.
* `Sector.norm_eq` requires only a smallest wavenumber. `Free.flux` uses
  solid-bottom transfer. `Fields.free` accepts full-height harmonic fields.
* With finite wavenumber sublevels, `Sector.threshold_data` and
  `Slit.compare_of_growth` supply the disk operator and comparison fields
  of `Threshold.Disks`. The last theorem applies `Annulus.interval`.
-/

/-- The separated solutions with zero surface potential, impermeable
bottom and outward derivatives +1 above and -1 below the interface.
Their trace difference is computed before any energy normalization. -/
theorem unit_load (m : Mode) :
    ∃ u v p q : ℝ → ℂ,
      Flow m.k m.d u v ∧ u m.d = 0 ∧ -(m.k * v 0) = 1 ∧
      Flow m.k (m.H - m.d) p q ∧ q 0 = 0 ∧ m.k * q (m.H - m.d) = -1 ∧
      u 0 - p (m.H - m.d) = m.C := by
  let B : ℂ := -1 / m.k
  let A := -(B * sh m.k m.d) / ch m.k m.d
  let D := B / sh m.k (m.H - m.d)
  have hk : m.k * B = (-1 : ℂ) := mul_div_cancel₀ _ m.k_ne
  have ha : A * ch m.k m.d = -(B * sh m.k m.d) := div_mul_cancel₀ _ m.ch_ne
  have hd : B = D * sh m.k (m.H - m.d) := (div_mul_cancel₀ _ m.sh_ne).symm
  refine ⟨_, _, _, _, wave_flow _ _ A B, ?_, ?_, wave_flow _ _ D 0,
    wave_zero .., ?_, ?_⟩
  · rw [wave, ha, neg_add_cancel]
  · rw [wave_zero, hk, neg_neg]
  · rw [wave, zero_mul, zero_add, ← hd, hk]
  · rw [wave_zero, wave, zero_mul, add_zero]
    apply mul_right_cancel₀ m.ch_ne
    have h := m.jump_term hd
    rw [mul_assoc _ (m.k : ℂ) B, hk] at h
    rw [sub_mul, ha]
    linear_combination h

variable {ι D V : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {c : Cylinder ι} {b : ι → D}

namespace Chambers
variable (P : Chambers c b V)

/-- The two boundary terms give the Riesz identity for the jump. -/
theorem exists_lift (i : ι) :
    ∃ z : V, P.jump z = ((c.mode i).C : ℂ) • b i ∧
      ∀ w, ⟪z, w⟫_ℂ = ⟪b i, P.jump w⟫_ℂ := by
  obtain ⟨u, v, p, q, hu, ht, hv, hp, hb, hq, hC⟩ := unit_load (c.mode i)
  obtain ⟨x, hxu, hxl, hx⟩ := P.above i u v hu ht
  obtain ⟨y, hyu, hyl, hy⟩ := P.below i p q hp hb
  change -(c.k i * v 0) = (1 : ℂ) at hv
  change c.k i * q (c.H - c.d) = (-1 : ℂ) at hq
  change u 0 - p (c.H - c.d) = ((c.mode i).C : ℂ) at hC
  refine ⟨x + y, ?_, fun w => ?_⟩
  · change P.upper (x + y) - P.lower (x + y) = _
    rw [map_add, map_add, hxu, hxl, hyu, hyl, add_zero, zero_add, ← sub_smul, hC]
  · change _ = ⟪b i, P.upper w - P.lower w⟫_ℂ
    rw [inner_add_left, hx, hy, hv, hq, one_smul, neg_one_smul,
      inner_neg_left, inner_sub_right, sub_eq_add_neg]

/-- The field corresponding to a single unit load. -/
def lift (i : ι) : V := (P.exists_lift i).choose

theorem jump_lift (i : ι) : P.jump (P.lift i) = ((c.mode i).C : ℂ) • b i :=
  (P.exists_lift i).choose_spec.1

theorem green (i : ι) (w : V) : ⟪P.lift i, w⟫_ℂ = ⟪b i, P.jump w⟫_ℂ :=
  (P.exists_lift i).choose_spec.2 w

theorem gram (i j : ι) :
    ⟪P.lift i, P.lift j⟫_ℂ = ((c.mode j).C : ℂ) * ⟪b i, b j⟫_ℂ := by
  rw [P.green, P.jump_lift, inner_smul_right]

/-- Normalize in the Dirichlet norm, using the computed compliance. -/
def test (i : ι) : V := (Real.sqrt (c.mode i).C : ℂ)⁻¹ • P.lift i

private theorem sqrt_ne (i : ι) : (Real.sqrt (c.mode i).C : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (c.mode i).C_pos).ne'

theorem ortho (hb : Orthonormal ℂ b) : Orthonormal ℂ P.test := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [test, test, inner_smul_left, map_inv₀, Complex.conj_ofReal,
    inner_smul_right, P.gram, orthonormal_iff_ite.mp hb]
  split
  · subst j
    have h : (Real.sqrt (c.mode i).C : ℂ) ^ 2 = (c.mode i).C := by
      exact_mod_cast Real.sq_sqrt (c.mode i).C_pos.le
    rw [mul_one, ← h]
    field_simp [sqrt_ne (c := c) i]
  · simp

/-- This pairing holds for every field, including non-minimizers. -/
theorem pairing (i : ι) (w : V) :
    ⟪b i, P.jump w⟫_ℂ = (Real.sqrt (c.mode i).C : ℂ) * ⟪P.test i, w⟫_ℂ := by
  rw [test, inner_smul_left, map_inv₀, Complex.conj_ofReal, ← mul_assoc,
    mul_inv_cancel₀ (sqrt_ne (c := c) i), one_mul, P.green]

end Chambers

section Full

variable {E B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    {d : HilbertBasis (Option ι) ℂ D} {T : E →L[ℂ] B}
    {P : Chambers c (fun i => d (some i)) V}

/-- Full-space comparison, retaining the exceptional constant coordinate. -/
def Slit.comparison (S : Slit d P T) : Gap.Comparison T c D V where
  extend := S.extend
  basis := d
  inclusion := S.inclusion
  tests := P.test
  ortho := P.ortho (d.orthonormal.comp some (Option.some_injective _))
  mode w i := by
    obtain ⟨z, hz⟩ := S.trace w
    rw [hz, inner_add_right, inner_smul_right,
      d.orthonormal.inner_eq_zero (by simp : some i ≠ none), mul_zero, add_zero]
    exact P.pairing i (S.inclusion w)

variable {A B' : ℝ → Type*}
    [∀ r, NormedAddCommGroup (A r)] [∀ r, InnerProductSpace ℂ (A r)]
    [∀ r, NormedAddCommGroup (B' r)] [∀ r, InnerProductSpace ℂ (B' r)]

/-- Supply the comparison field of the disk family from one fixed
pair of chambers and the restriction maps for each small slit. -/
theorem Slit.compare {L : ∀ r, A r →L[ℂ] B' r}
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), IsCompactOperator (L r) ∧ Nonempty (Slit d P (L r))) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsCompactOperator (L r) ∧ Nonempty (Gap.Comparison (L r) c D V) :=
  h.mono fun _ hr => ⟨hr.1, hr.2.map Slit.comparison⟩

end Full

section Extension
open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}

theorem indicator_mem (hs : MeasurableSet s) (u : Lp ℂ 2 (μ.restrict s)) :
    MemLp (s.indicator u) 2 μ :=
  (memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (Lp.memLp u)

/-- Zero extension of a jump from the screen to the full disk, on L²
equivalence classes. -/
def zeroExtend (hs : MeasurableSet s) : Lp ℂ 2 (μ.restrict s) →ₗᵢ[ℂ] Lp ℂ 2 μ := by
  let Z := fun u : Lp ℂ 2 (μ.restrict s) => (indicator_mem hs u).toLp (s.indicator u)
  have hZ (u) : ⇑(Z u) =ᵐ[μ] s.indicator u := (indicator_mem hs u).coeFn_toLp
  refine { toFun := Z, map_add' := ?_, map_smul' := ?_, norm_map' := ?_ }
  · intro u v
    apply Lp.ext
    filter_upwards [hZ (u + v), Lp.coeFn_add (Z u) (Z v), hZ u, hZ v,
      (ae_restrict_iff' hs).mp (Lp.coeFn_add u v)] with x hz ha hu hv h
    by_cases hx : x ∈ s
    · simp only [hz, ha, Pi.add_apply, hu, hv, indicator_of_mem hx, h hx]
    · simp only [hz, ha, Pi.add_apply, hu, hv, indicator_of_notMem hx, add_zero]
  · intro a u
    apply Lp.ext
    filter_upwards [hZ (a • u), Lp.coeFn_smul a (Z u), hZ u,
      (ae_restrict_iff' hs).mp (Lp.coeFn_smul a u)] with x hz ha hu h
    by_cases hx : x ∈ s
    · simp only [RingHom.id_apply, hz, ha, Pi.smul_apply, hu, indicator_of_mem hx, h hx]
    · simp only [RingHom.id_apply, hz, ha, Pi.smul_apply, hu, indicator_of_notMem hx, smul_zero]
  · intro u
    change ‖(indicator_mem hs u).toLp (s.indicator u)‖ = ‖u‖
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet, Lp.norm_def]

theorem zeroExtend_ae (hs : MeasurableSet s) (u : Lp ℂ 2 (μ.restrict s)) :
    ⇑(zeroExtend hs u) =ᵐ[μ] s.indicator u :=
  (indicator_mem hs u).coeFn_toLp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Reconstruct the full comparison geometry from the two face traces.
Here `μ` is disk area and `ν` is its restriction to the screen. For a hole
of radius ε use the complement of the open ε-ball as `s`. The scalar
`a w` restores the true lower trace from the chosen representative.
Only matching across the hole and the jump on the screen are required. -/
def Slit.ofTraces {ν : Measure α} {d : HilbertBasis (Option ι) ℂ (Lp ℂ 2 μ)}
    {P : Chambers c (fun i => d (some i)) V} {T : E →L[ℂ] Lp ℂ 2 ν}
    (hs : MeasurableSet s) (hν : μ.restrict s = ν)
    (cut : E →ₗ[ℂ] V) (hE : ∀ w, ‖cut w‖ ^ 2 = ‖w‖ ^ 2) (a : E → ℂ)
    (hT : ∀ w, ∀ᵐ x ∂ν, T w x =
      P.upper (cut w) x - (P.lower (cut w) x + a w * d none x))
    (hm : ∀ w, ∀ᵐ x ∂μ, x ∉ s →
      P.upper (cut w) x = P.lower (cut w) x + a w * d none x) :
    Slit d P T := by
  subst ν
  let I : E →ₗᵢ[ℂ] V :=
    { toLinearMap := cut
      norm_map' := fun w => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hE w) }
  refine ⟨zeroExtend hs, I, fun w => ⟨-a w, ?_⟩⟩
  change zeroExtend hs (T w) = P.upper (cut w) - P.lower (cut w) + (-a w) • d none
  apply Lp.ext
  filter_upwards [zeroExtend_ae hs (T w), (ae_restrict_iff' hs).mp (hT w), hm w,
    Lp.coeFn_add (P.upper (cut w) - P.lower (cut w)) ((-a w) • d none),
    Lp.coeFn_sub (P.upper (cut w)) (P.lower (cut w)), Lp.coeFn_smul (-a w) (d none)]
    with x hz ht he h₁ h₂ h₃
  simp only [hz, h₁, Pi.add_apply, h₂, Pi.sub_apply, h₃, Pi.smul_apply, smul_eq_mul]
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, ht hx]
    ring
  · rw [indicator_of_notMem hx, he hx]
    ring

end Extension

section Quotient

/-! ## The exact disk form

For the comparison only Bessel's inequality is needed. In a complete
energy space one can also sum the lifts to attain the minimum. -/

private theorem synthesize [CompleteSpace V] {v : ι → V} (hv : Orthonormal ℂ v)
    {a : ι → ℂ} {t : ℝ} (hs : HasSum (fun i => ‖a i‖ ^ 2) t) :
    ∃ w : V, (∀ i, ⟪v i, w⟫_ℂ = a i) ∧ ‖w‖ ^ 2 = t := by
  classical
  obtain ⟨w, hw⟩ := (hv.orthogonalFamily.summable_iff_norm_sq_summable a).mpr hs.summable
  change Tendsto (fun s : Finset ι => ∑ i ∈ s, a i • v i) atTop (𝓝 w) at hw
  refine ⟨w, fun i => ?_, ?_⟩
  · apply tendsto_nhds_unique ((tendsto_const_nhds (x := v i)).inner (𝕜 := ℂ) hw)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s h
    exact (hv.inner_right_sum a (h (Finset.mem_singleton_self i))).symm
  · change Tendsto (fun s : Finset ι => ∑ i ∈ s, ‖a i‖ ^ 2) atTop (𝓝 t) at hs
    exact tendsto_nhds_unique (hw.norm.pow 2)
      (hs.congr' (.of_forall fun s => (hv.orthogonalFamily.norm_sum a s).symm))

variable {d : HilbertBasis (Option ι) ℂ D} (P : Chambers c (fun i => d (some i)) V)

/-- Attainable energies at fixed jump, with a freely adjustable
constant in the lower chamber. -/
def Chambers.energies (y : D) : Set ℝ :=
  {r | ∃ w : V, (∃ z : ℂ, y = P.jump w + z • d none) ∧ ‖w‖ ^ 2 = r}

private theorem trace_iff (y : D) (w : V) :
    (∃ z : ℂ, y = P.jump w + z • d none) ↔
      ∀ i, ⟪P.test i, w⟫_ℂ = (Real.sqrt (c.mode i).C : ℂ)⁻¹ * ⟪d (some i), y⟫_ℂ := by
  have h := Chambers.sqrt_ne (c := c)
  constructor
  · rintro ⟨z, rfl⟩ i
    rw [inner_add_right, inner_smul_right,
      d.orthonormal.inner_eq_zero (by simp : some i ≠ none), mul_zero, add_zero,
      P.pairing, inv_mul_cancel_left₀ (h i)]
  · intro he
    refine ⟨⟪d none, y⟫_ℂ - ⟪d none, P.jump w⟫_ℂ, sub_eq_zero.mp ?_⟩
    apply Cylinder.zero_of_coefficients d
    rintro (_ | i)
    · rw [inner_sub_right, inner_add_right, inner_smul_right, Master.self_pair,
        d.orthonormal.1 none]
      simp
    · rw [inner_sub_right, inner_add_right, inner_smul_right,
        d.orthonormal.inner_eq_zero (by simp : some i ≠ none), mul_zero, add_zero,
        P.pairing, he, mul_inv_cancel_left₀ (h i), sub_self]

private theorem scaled_cost (c : Cylinder ι) (d : HilbertBasis (Option ι) ℂ D) (y : D) :
    (fun i => ‖⟪d (some i), y⟫_ℂ‖ ^ 2 / (c.mode i).C) =
      fun i => ‖(Real.sqrt (c.mode i).C : ℂ)⁻¹ * ⟪d (some i), y⟫_ℂ‖ ^ 2 := by
  funext i
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, inv_pow, Real.sq_sqrt (c.mode i).C_pos.le, div_eq_mul_inv, mul_comm]

/-- The full quotient identity. No constant coefficient enters the sum. -/
theorem Chambers.quotient [CompleteSpace V] (y : D) (t : ℝ) :
    IsLeast (P.energies y) t ↔
      HasSum (fun i => ‖⟪d (some i), y⟫_ℂ‖ ^ 2 / (c.mode i).C) t := by
  let a := fun i => (Real.sqrt (c.mode i).C : ℂ)⁻¹ * ⟪d (some i), y⟫_ℂ
  have hv := P.ortho (d.orthonormal.comp some (Option.some_injective _))
  rw [scaled_cost]
  have bound (r : ℝ) (hr : r ∈ P.energies y) :
      Summable (fun i => ‖a i‖ ^ 2) ∧ (∑' i, ‖a i‖ ^ 2) ≤ r := by
    obtain ⟨w, hw, rfl⟩ := hr
    have ha : (fun i => ⟪P.test i, w⟫_ℂ) = a := funext ((trace_iff P y w).mp hw)
    rw [← ha]
    exact ⟨hv.inner_products_summable w, hv.tsum_inner_products_le w⟩
  have attain (r : ℝ) (hr : HasSum (fun i => ‖a i‖ ^ 2) r) : r ∈ P.energies y := by
    obtain ⟨w, hw, he⟩ := synthesize hv hr
    exact ⟨w, (trace_iff P y w).mpr hw, he⟩
  constructor
  · intro ht
    obtain ⟨hs, hl⟩ := bound t ht.1
    exact (le_antisymm hl (ht.2 (attain _ hs.hasSum))) ▸ hs.hasSum
  · intro ht
    exact ⟨attain t ht, fun r hr => ht.tsum_eq ▸ (bound r hr).2⟩

/-- The form domain consists exactly of the jumps of finite weighted cost. -/
theorem Chambers.form_domain [CompleteSpace V] (y : D) :
    (P.energies y).Nonempty ↔
      Summable (fun i => ‖⟪d (some i), y⟫_ℂ‖ ^ 2 / (c.mode i).C) := by
  constructor
  · rintro ⟨_, w, hw, _⟩
    have hv := P.ortho (d.orthonormal.comp some (Option.some_injective _))
    rw [scaled_cost]
    exact (hv.inner_products_summable w).congr fun i =>
      congrArg (fun z : ℂ => ‖z‖ ^ 2) ((trace_iff P y w).mp hw i)
  · rintro ⟨t, ht⟩
    exact ⟨t, ((P.quotient y t).mpr ht).1⟩

/-- Restoring a pure lower constant takes no Dirichlet energy. -/
theorem Chambers.constant (z : ℂ) : IsLeast (P.energies (z • d none)) 0 := by
  refine ⟨⟨0, ⟨z, by rw [map_zero, zero_add]⟩, by simp⟩, ?_⟩
  rintro _ ⟨w, _, rfl⟩
  exact sq_nonneg _

/-- The energy of an arbitrary slit field bounds the attained minimum
for its zero-extended jump on the split disk. -/
theorem Slit.disk_minimum [CompleteSpace V] {E B : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] {T : E →L[ℂ] B}
    {P : Chambers c (fun i => d (some i)) V} (S : Slit d P T) (w : E) :
    ∃ t ≤ ‖w‖ ^ 2, IsLeast (P.energies (S.extend (T w))) t ∧
      HasSum (fun i => ‖⟪d (some i), S.extend (T w)⟫_ℂ‖ ^ 2 / (c.mode i).C) t := by
  obtain ⟨t, hle, ht⟩ := S.comparison.energy w
  exact ⟨t, hle, (P.quotient _ t).mpr ht, ht⟩

end Quotient

section Nonconstant

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {J : X →L[ℂ] H} {i : ι}

variable [CompleteSpace H] [CompleteSpace X]

namespace Sector
variable (S : Sector c J)

theorem adjoint_lift (q : ι) : adjoint J (S.basis q) = S.chambers.lift q := by
  apply ext_inner_right ℂ
  intro w
  rw [adjoint_inner_left, S.trace, S.chambers.green]

/-- The compliance eigenvectors exhaust the jump sector. -/
theorem action (q : ι) :
    Master.compliance J (S.basis q) = (c.mode q).C • S.basis q := by
  rw [Master.compliance, comp_apply, S.adjoint_lift, S.trace,
    S.chambers.jump_lift, Complex.coe_smul]

theorem coefficient (q : ι) (x : H) :
    ⟪S.basis q, Master.compliance J x⟫_ℂ =
      ((c.mode q).C : ℂ) * ⟪S.basis q, x⟫_ℂ := by
  have h : ⟪S.basis q, Master.compliance J x⟫_ℂ =
      ⟪Master.compliance J (S.basis q), x⟫_ℂ := by
    rw [Master.compliance, comp_apply, comp_apply,
      ← adjoint_inner_left J, adjoint_inner_right J]
  rw [h, S.action, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal]

include S

/-- Parseval on H rules out any larger eigenvalue or extra summand.
The minimizing wavenumber may have multiplicity greater than one. -/
theorem norm (hk : ∀ q, c.k i ≤ c.k q) : ‖Master.compliance J‖ ≤ (c.mode i).C := by
  have hp := (c.mode i).C_pos
  apply (Master.compliance J).opNorm_le_bound hp.le
  intro x
  apply le_of_sq_le_sq _ (mul_nonneg hp.le (norm_nonneg _))
  rw [mul_pow]
  refine hasSum_le (fun q => ?_) (S.basis.hasSum_norm_inner_sq (Master.compliance J x))
    ((S.basis.hasSum_norm_inner_sq x).mul_left ((c.mode i).C ^ 2))
  obtain ⟨hq, hle⟩ := Gap.compliance_bound hk q
  rw [S.coefficient, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq.le, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.le hle 2) (sq_nonneg _)

theorem norm_eq (hk : ∀ q, c.k i ≤ c.k q) : ‖Master.compliance J‖ = (c.mode i).C := by
  refine le_antisymm (S.norm hk) ?_
  have h := (Master.compliance J).le_opNorm (S.basis i)
  rwa [S.action, norm_smul, Real.norm_of_nonneg (c.mode i).C_pos.le,
    S.basis.orthonormal.1 i, mul_one, mul_one] at h

/-- Resistance scaling in the convention of `Assembly.nearby`. -/
theorem scaled_norm (hk : ∀ q, c.k i ≤ c.k q) {γ : ℝ} (hg : 0 < γ) :
    ‖γ⁻¹ • Master.compliance J‖ = (c.mode i).C / γ := by
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hg).le, S.norm_eq hk,
    div_eq_mul_inv, mul_comm]

end Sector

end Nonconstant

section Vertical

variable (m : Mode) {u v : ℝ → ℂ}

/-- A solid-bottom mode normalized by its boundary energy has the
required trace mass. The phase of its surface amplitude is immaterial. -/
theorem trace_sq (h : Flow m.k m.H u v) (hb : v 0 = 0)
    (he : ⟪u m.H, m.k * v m.H⟫_ℂ = 1) :
    ‖u m.H‖ ^ 2 = m.free⁻¹ := by
  have hn : m.k * v m.H = (m.free : ℂ) * u m.H :=
    (solid_bottom (m.hd.trans m.hH) _ _).mp ⟨u, v, h, hb, rfl, rfl⟩
  rw [hn, ← smul_eq_mul, inner_smul_right, Master.self_pair,
    ← Complex.ofReal_mul] at he
  have hr : m.free * ‖u m.H‖ ^ 2 = 1 := by exact_mod_cast he
  exact eq_inv_of_mul_eq_one_right hr

/-- Transfer all the way from the impermeable bottom. The derivative at
the disk and the top potential are related without dividing by the
potential, so this identity also covers the zero solution. -/
theorem free_transfer (h : Flow m.k m.H u v) (hb : v 0 = 0) :
    (m.C : ℂ) * (m.k * v (m.H - m.d)) * ch m.k m.d = u m.H := by
  have ht : m.H ∈ Icc 0 m.H := right_mem_Icc.mpr (m.hd.trans m.hH).le
  have hd : m.H - m.d ∈ Icc 0 m.H :=
    ⟨sub_nonneg.mpr m.hH.le, sub_le_self _ m.hd.le⟩
  have ha : ch m.k m.H =
      sh m.k (m.H - m.d) * sh m.k m.d + ch m.k (m.H - m.d) * ch m.k m.d := by
    have hs : m.k * m.H = m.k * (m.H - m.d) + m.k * m.d := by ring
    unfold ch sh
    rw [hs, Real.cosh_add, add_comm, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
  have hc := m.jump_term (B := sh m.k (m.H - m.d)) (D := 1) (one_mul _).symm
  rw [h.transfer ht, h.swap.transfer hd, hb, wave, wave,
    zero_mul, zero_mul, zero_add, add_zero, ha]
  linear_combination u 0 * hc

/-- Squared normal derivative at the disk of a unit-energy free mode. -/
theorem fluxSq (h : Flow m.k m.H u v) (hb : v 0 = 0)
    (he : ⟪u m.H, m.k * v m.H⟫_ℂ = 1) :
    ‖m.k * v (m.H - m.d)‖ ^ 2 = Uniform.fluxSq m := by
  have hc := m.C_pos
  have hf := Uniform.free_pos m
  have ha := Real.cosh_pos m.a
  have ht := congrArg (fun z : ℂ => ‖z‖ ^ 2) (free_transfer m h hb)
  change ‖(m.C : ℂ) * (m.k * v (m.H - m.d)) * (Real.cosh m.a : ℂ)‖ ^ 2 = ‖u m.H‖ ^ 2 at ht
  rw [trace_sq m h hb he, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hc.le, Real.norm_of_nonneg ha.le, mul_pow, mul_pow] at ht
  have hs : m.free - m.rigid = (1 / Real.cosh m.a ^ 2) / m.C := by
    linarith only [m.stiffness_jump]
  rw [Uniform.fluxSq, hs]
  field_simp
  field_simp at ht
  linarith only [ht]

end Vertical

section Surface

variable {E H X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {e : HilbertBasis ι ℂ E} {f : HilbertBasis ι ℂ H}
    {G : E →L[ℂ] H} {J : X →L[ℂ] H} {R : E →L[ℂ] E}

/-- Identify an operator from matrix elements of a family of orthogonal
vectors. The coefficients may have arbitrary complex phases. -/
private theorem gram_action (e : HilbertBasis ι ℂ E) (f : HilbertBasis ι ℂ H)
    (a : ι → ℂ) (h : ∀ j i, ⟪e j, R (e i)⟫_ℂ = ⟪a j • f j, a i • f i⟫_ℂ) (i : ι) :
    R (e i) = ‖a i‖ ^ 2 • e i := by
  classical
  apply sub_eq_zero.mp
  apply Cylinder.zero_of_coefficients e
  intro j
  rw [inner_sub_right, h, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
    inner_smul_right, orthonormal_iff_ite.mp e.orthonormal, orthonormal_iff_ite.mp f.orthonormal]
  split
  · subst j
    rw [mul_one, mul_one, Complex.conj_mul', Complex.ofReal_pow, sub_self]
  · simp

namespace Free
variable (F : Free c e f G)

theorem reference (hR : F.Mass R) (i : ι) : R (e i) = (c.mode i).free⁻¹ • e i := by
  have h := gram_action e e (fun j => F.u j c.H) (R := R) hR i
  have hs : ‖F.u i c.H‖ ^ 2 = (c.mode i).free⁻¹ :=
    trace_sq (c.mode i) (F.flow i) (F.bottom i) (F.energy i)
  exact h.trans (by rw [hs])

theorem selfAdjoint [CompleteSpace E] (hR : F.Mass R) : IsSelfAdjoint R := by
  change adjoint R = R
  apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr e.dense_span)
  rintro _ ⟨i, rfl⟩
  apply sub_eq_zero.mp
  apply Cylinder.zero_of_coefficients e
  intro j
  rw [inner_sub_right, adjoint_inner_right, ← inner_conj_symm, hR, hR, inner_conj_symm,
    sub_self]

include F in
theorem flux [CompleteSpace E] [CompleteSpace H] (i : ι) :
    adjoint G (G (e i)) = Uniform.fluxSq (c.mode i) • e i := by
  have h := gram_action e f (fun j => c.k j * F.v j (c.H - c.d))
    (R := adjoint G ∘L G) (fun j q => by
      rw [comp_apply, adjoint_inner_right, F.normal, F.normal]) i
  have hs : ‖c.k i * F.v i (c.H - c.d)‖ ^ 2 = Uniform.fluxSq (c.mode i) :=
    fluxSq (c.mode i) (F.flow i) (F.bottom i) (F.energy i)
  exact h.trans (by rw [hs])

end Free

/-- A version of the free data before separating the vertical variables.
The top trace points along its horizontal mode and is energy normalized.
At the interior disk only the physical trace of the velocity is supplied,
tested on the same horizontal eigenfunctions in the two spaces. -/
structure Fields (c : Cylinder ι) (e : HilbertBasis ι ℂ E)
    (f : HilbertBasis ι ℂ H) (G : E →L[ℂ] H) where
  U : ι → ℝ → E
  W : ι → ℝ → E
  harmonic : ∀ i, c.Harmonic e c.H (U i) (W i)
  bottom : ∀ i, W i 0 = 0
  top : ∀ i, ∃ a : ℂ, U i c.H = a • e i
  energy : ∀ i, ⟪U i c.H, W i c.H⟫_ℂ = 1
  normal : ∀ i j, ⟪f j, G (e i)⟫_ℂ = ⟪e j, W i (c.H - c.d)⟫_ℂ

namespace Fields
variable (L : Fields c e f G)

theorem top_eq (i : ι) : ⟪e i, L.U i c.H⟫_ℂ • e i = L.U i c.H := by
  obtain ⟨a, ha⟩ := L.top i
  rw [ha, inner_smul_right, Master.self_pair, e.orthonormal.1 i]
  simp

/-- Each disk coefficient is determined by the corresponding surface
coefficient. In particular, an absent mode cannot appear in the flux. -/
theorem transfer (i j : ι) :
    ((c.mode j).C : ℂ) * ⟪f j, G (e i)⟫_ℂ * ch (c.k j) c.d = ⟪e j, L.U i c.H⟫_ℂ := by
  have h := free_transfer (c.mode j) (c.project_layer e (L.harmonic i) j)
    (by simp [L.bottom])
  have hk : (c.k j : ℂ) ≠ 0 := (c.mode j).k_ne
  rw [L.normal]
  simpa only [Cylinder.mode, mul_div_cancel₀ _ hk] using h

/-- Separation follows by projection and completeness of the jump basis. -/
def free : Free c e f G where
  u i z := ⟪e i, L.U i z⟫_ℂ
  v i z := ⟪e i, L.W i z⟫_ℂ / c.k i
  flow i := c.project_layer e (L.harmonic i) i
  bottom i := by simp [L.bottom]
  energy i := by
    have hk : (c.k i : ℂ) ≠ 0 := (c.mode i).k_ne
    rw [mul_div_cancel₀ _ hk, RCLike.inner_apply', ← inner_smul_left, L.top_eq, L.energy]
  normal i := by
    have hk : (c.k i : ℂ) ≠ 0 := (c.mode i).k_ne
    rw [mul_div_cancel₀ _ hk]
    apply sub_eq_zero.mp
    apply Cylinder.zero_of_coefficients f
    intro j
    rw [inner_sub_right, inner_smul_right]
    by_cases h : j = i
    · subst j
      rw [L.normal, Master.self_pair, f.orthonormal.1 i]
      simp
    · have ht := L.transfer i j
      obtain ⟨a, ha⟩ := L.top i
      rw [ha, inner_smul_right, e.orthonormal.2 h, mul_zero] at ht
      have hz := (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right
        (c.mode j).ch_ne)).resolve_left (c.mode j).C_ne
      rw [hz, f.orthonormal.2 h, mul_zero, sub_self]

theorem mass (h : ∀ j i, ⟪e j, R (e i)⟫_ℂ = ⟪L.U j c.H, L.U i c.H⟫_ℂ) :
    L.free.Mass R := by
  intro j i
  simp only [free, L.top_eq, h]

end Fields

variable [CompleteSpace H] [CompleteSpace X]

theorem Sector.jump (S : Sector c J) (F : Free c e S.basis G) (i : ι) :
    Master.compliance J (G (e i)) = (c.mode i).C • G (e i) := by
  rw [F.normal, map_smul, S.action, smul_comm]

end Surface

section Compactness

/-! ## Compactness from finite wavenumber sublevels

One finite-rank approximation works for both kinds of jumps. In the
full problem it always includes the exceptional constant coefficient. -/

variable {E H X κ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]

private theorem compact_modes [CompleteSpace D] (L : E →L[ℂ] D)
    (d : HilbertBasis κ ℂ D) (u : ι → κ) (hu : Function.Injective u)
    (hf : (Set.range u)ᶜ.Finite) {v : ι → V} (hv : Orthonormal ℂ v)
    (I : E →ₗᵢ[ℂ] V) {a : ι → ℝ} (ha : Tendsto a cofinite (𝓝 0))
    (h : ∀ x i, ⟪d (u i), L x⟫_ℂ = (a i : ℂ) * ⟪v i, I x⟫_ℂ) :
    IsCompactOperator L := by
  classical
  have hc : IsClosed {A : E →L[ℂ] D | IsCompactOperator A} := isClosed_setOfPred_isCompactOperator
  change L ∈ {A : E →L[ℂ] D | IsCompactOperator A}
  rw [← hc.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have he := half_pos hε
  have hs : {i | ¬ ‖a i‖ < ε / 2}.Finite :=
    eventually_cofinite.mp (ha.norm.eventually_lt_const (by simpa using he))
  let F := (hf.union (hs.image u)).toFinset
  let Q : E →L[ℂ] D := ∑ j ∈ F, toSpanSingleton ℂ (d j) ∘L innerSL ℂ (d j) ∘L L
  refine ⟨Q, ?_, ?_⟩
  · apply (compactOperator (RingHom.id ℂ) E D).sum_mem
    intro j _
    exact (isCompactOperator_of_locallyCompactSpace_dom
      (innerSL ℂ (d j) ∘L L)).clm_comp (toSpanSingleton ℂ (d j))
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((L - Q).opNorm_le_bound he.le ?_) (half_lt_self hε)
  intro x
  have hQ : Q x = ∑ j ∈ F, ⟪d j, L x⟫_ℂ • d j := by
    simp [Q, sum_apply]
  have hz (j) (hj : j ∈ F) : ⟪d j, (L - Q) x⟫_ℂ = 0 := by
    rw [sub_apply, hQ, inner_sub_right, d.orthonormal.inner_right_sum _ hj, sub_self]
  have hp : HasSum (fun i => ‖⟪d (u i), (L - Q) x⟫_ℂ‖ ^ 2) (‖(L - Q) x‖ ^ 2) := by
    refine (hu.hasSum_iff (f := fun j => ‖⟪d j, (L - Q) x⟫_ℂ‖ ^ 2) ?_).mpr
      (d.hasSum_norm_inner_sq _)
    intro j hj
    have hm : j ∈ F := (hf.union (hs.image u)).mem_toFinset.mpr (Or.inl hj)
    rw [hz _ hm, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  apply le_of_sq_le_sq _ (mul_nonneg he.le (norm_nonneg _))
  rw [mul_pow, ← I.norm_map x]
  refine le_trans (hasSum_le (fun i => ?_) hp
    ((hv.inner_products_summable (I x)).hasSum.mul_left ((ε / 2) ^ 2)))
    (mul_le_mul_of_nonneg_left (hv.tsum_inner_products_le (I x)) (sq_nonneg _))
  by_cases hi : u i ∈ F
  · rw [hz _ hi, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsmall : ‖a i‖ < ε / 2 := by
    by_contra hn
    exact hi ((hf.union (hs.image u)).mem_toFinset.mpr (Or.inr ⟨i, hn, rfl⟩))
  have hzero : ⟪d (u i), Q x⟫_ℂ = 0 := by
    rw [hQ, inner_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [inner_smul_right, d.orthonormal.2 (show u i ≠ j by rintro rfl; contradiction), mul_zero]
  rw [sub_apply, inner_sub_right, hzero, sub_zero, h, norm_mul, Complex.norm_real, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hsmall.le 2) (sq_nonneg _)

private theorem coth_bound {x : ℝ} (hx : 0 < x) {k : ℝ} (hk : 1 ≤ k) :
    (Real.tanh (k * x))⁻¹ ≤ (Real.tanh x)⁻¹ := by
  have he := tanh_strict.monotone (le_mul_of_one_le_left hx.le hk)
  simpa only [one_div] using one_div_le_one_div_of_le (tanh_pos hx) he

private theorem sqrt_decay (hk : Tendsto c.k cofinite atTop) :
    Tendsto (fun i => Real.sqrt (c.mode i).C) cofinite (𝓝 0) := by
  let l := c.H - c.d
  have hl : 0 < l := sub_pos.mpr c.hH
  let f := fun i => Real.tanh (c.k i * c.d) + (Real.tanh (c.k i * l))⁻¹
  have h₁ : ∀ᶠ i in cofinite, 0 ≤ f i := .of_forall fun i =>
    (add_pos (tanh_pos (mul_pos (c.hk i) c.hd)) (inv_pos.mpr (tanh_pos (mul_pos (c.hk i) hl)))).le
  have h₂ : ∀ᶠ i in cofinite, f i ≤ 1 + (Real.tanh l)⁻¹ :=
    (hk.eventually (eventually_ge_atTop 1)).mono fun i hi =>
      add_le_add (Real.tanh_lt_one _).le (coth_bound hl hi)
  have h := tendsto_bdd_div_atTop_nhds_zero h₁ h₂ hk
  simpa only [Mode.C_eq, Cylinder.mode, Real.coth_eq_inv_tanh, l, f, Real.sqrt_zero] using h.sqrt

/-- Compactness of the unrestricted slit jump follows even with a free
constant coordinate. The codomain can be the actual slit L² space. -/
theorem Slit.compact [CompleteSpace H]
    {d : HilbertBasis (Option ι) ℂ D} {P : Chambers c (fun i => d (some i)) V}
    {T : E →L[ℂ] H} (S : Slit d P T) (hk : Tendsto c.k cofinite atTop) :
    IsCompactOperator T := by
  let : CompleteSpace D := d.repr.toIsometryEquiv.completeSpace_iff.mpr inferInstance
  have hf : (Set.range (@some ι))ᶜ.Finite := by
    apply (Set.finite_singleton none).subset
    rintro (_ | i) h
    · rfl
    exact (h ⟨i, rfl⟩).elim
  let Z := S.extend.toContinuousLinearMap
  have hc : IsCompactOperator (Z ∘L T) :=
    compact_modes _ d some (Option.some_injective _) hf S.comparison.ortho S.inclusion
      (sqrt_decay hk) S.comparison.mode
  have he : adjoint Z ∘L (Z ∘L T) = T := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [comp_apply, comp_apply, adjoint_inner_right]
    exact S.extend.inner_map_map y (T x)
  rw [← he]
  exact hc.clm_comp (adjoint Z)

/-- Both fields required of the full jump family in the interval and
threshold arguments now follow from the slit geometry. -/
theorem Slit.compare_of_growth {A B : ℝ → Type*}
    [∀ r, NormedAddCommGroup (A r)] [∀ r, InnerProductSpace ℂ (A r)]
    [∀ r, NormedAddCommGroup (B r)] [∀ r, InnerProductSpace ℂ (B r)] [∀ r, CompleteSpace (B r)]
    {d : HilbertBasis (Option ι) ℂ D} {P : Chambers c (fun i => d (some i)) V}
    {T : ∀ r, A r →L[ℂ] B r} (hk : Tendsto c.k cofinite atTop)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), Nonempty (Slit d P (T r))) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsCompactOperator (T r) ∧ Nonempty (Gap.Comparison (T r) c D V) := by
  filter_upwards [h] with r hr
  obtain ⟨S⟩ := hr
  exact ⟨S.compact hk, ⟨S.comparison⟩⟩

theorem Sector.compact [CompleteSpace H] [CompleteSpace X] {J : X →L[ℂ] H}
    (S : Sector c J) (hk : Tendsto c.k cofinite atTop) :
    IsCompactOperator (Master.compliance J) := by
  apply Master.compliance_compact
  refine compact_modes J S.basis _root_.id Function.injective_id (by simp)
    (S.chambers.ortho S.basis.orthonormal) LinearIsometry.id (sqrt_decay hk) ?_
  intro x i
  rw [S.trace]
  exact S.chambers.pairing i x

theorem Free.compact [CompleteSpace E] {e : HilbertBasis ι ℂ E} {f : HilbertBasis ι ℂ H}
    {G : E →L[ℂ] H} {R : E →L[ℂ] E} (F : Free c e f G) (hR : F.Mass R)
    (hk : Tendsto c.k cofinite atTop) : IsCompactOperator R := by
  have hH := c.hd.trans c.hH
  let g := fun i => (Real.tanh (c.k i * c.H))⁻¹
  have h₁ : ∀ᶠ i in cofinite, 0 ≤ g i :=
    .of_forall fun i => (inv_pos.mpr (tanh_pos (mul_pos (c.hk i) hH))).le
  have h₂ : ∀ᶠ i in cofinite, g i ≤ (Real.tanh c.H)⁻¹ :=
    (hk.eventually (eventually_ge_atTop 1)).mono fun _ hi => coth_bound hH hi
  have h : Tendsto (fun i => (c.mode i).free⁻¹) cofinite (𝓝 0) := by
    simpa only [Mode.free, Cylinder.mode, mul_inv_rev, div_eq_mul_inv, g] using
      tendsto_bdd_div_atTop_nhds_zero h₁ h₂ hk
  refine compact_modes R e _root_.id Function.injective_id (by simp) e.orthonormal
    LinearIsometry.id h ?_
  intro x i
  have hadj : adjoint R = R := F.selfAdjoint hR
  change ⟪e i, R x⟫_ℂ = (↑((c.mode i).free⁻¹) : ℂ) * ⟪e i, x⟫_ℂ
  rw [← adjoint_inner_left R, hadj, F.reference hR, ← Complex.coe_smul, inner_smul_left,
    Complex.conj_ofReal]

end Compactness

section Application
open Connected

variable {E H X κ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {e : HilbertBasis ι ℂ E} {G : E →L[ℂ] H} {J : X →L[ℂ] H} {R : E →L[ℂ] E}
    {i : ι} {γ r : ℝ}

private theorem minimum (hk : ∀ q, q ≠ i → c.k i < c.k q) (q : ι) : c.k i ≤ c.k q := by
  by_cases h : q = i
  · rw [h]
  exact (hk q h).le

/-- The norm bound and the local Schur diagonal law for
`Assembly.nearby`, with resistance included in the reference operator. -/
theorem Sector.nearby_data (S : Sector c J) (F : Free c e S.basis G) (hR : F.Mass R)
    (hk : ∀ q, q ≠ i → c.k i < c.k q) (hg : 0 < γ)
    (hr : r ∈ Ioo (-(γ / (c.mode i).C)) 0) :
    ‖γ⁻¹ • Master.compliance J‖ ≤ (c.mode i).C / γ ∧
    ∀ᶠ s in 𝓝 r, ∀ q, Schur.operator R G c.g γ (γ⁻¹ • Master.compliance J, s) (e q) =
      ((diskTest (c.mode q) γ s / (c.mode q).free : ℝ) : ℂ) • e q := by
  refine ⟨(S.scaled_norm (minimum hk) hg).le, ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
  exact Annulus.diagonal e (K := fun _ => Master.compliance J)
    hk (S.norm (minimum hk)) (F.reference hR) (S.jump F) F.flux hg hs

/-- The seven consecutive operator fields from `adj` through `flux` in
`Threshold.Disks`. The full-space field `compare` is independent. -/
theorem Sector.threshold_data {m : Mode} (S : Sector c J) (F : Free c e S.basis G)
    (hR : F.Mass R) (main : c.mode i = m) (hk : ∀ q, q ≠ i → c.k i < c.k q)
    (growth : Tendsto c.k cofinite atTop) :
    IsSelfAdjoint R ∧ IsCompactOperator R ∧ IsCompactOperator (Master.compliance J) ∧
    ‖Master.compliance J‖ ≤ m.C ∧
    (∀ q, R (e q) = (c.mode q).free⁻¹ • e q) ∧
    (∀ q, Master.compliance J (G (e q)) = (c.mode q).C • G (e q)) ∧
    (∀ q, adjoint G (G (e q)) = Uniform.fluxSq (c.mode q) • e q) := by
  subst m
  exact ⟨F.selfAdjoint hR, F.compact hR growth, S.compact growth, S.norm (minimum hk),
    F.reference hR, S.jump F, F.flux⟩

variable {A B : ℝ → Type*}
    [∀ r, NormedAddCommGroup (A r)] [∀ r, InnerProductSpace ℂ (A r)] [∀ r, CompleteSpace (A r)]
    [∀ r, NormedAddCommGroup (B r)] [∀ r, InnerProductSpace ℂ (B r)] [∀ r, CompleteSpace (B r)]
    {T : ∀ r, A r →L[ℂ] B r} {K : ℝ → H →L[ℂ] H}

/-- Use the two Green calculations in the annulus theorem. The sector
and the full jump space have separate bases and may have different
multiplicities at their common first mode. -/
theorem interval {full : Cylinder κ} {j : κ} {Ω : Set Gap.Space} {radius a b : ℝ}
    {d : HilbertBasis (Option κ) ℂ D} {P : Chambers full (fun q => d (some q)) V}
    (S : Sector c J) (F : Free c e S.basis G) (hR : F.Mass R)
    (hk : ∀ q, q ≠ i → c.k i < c.k q)
    (h9 : 9 < (c.mode i).ratio)
    (ha : low (c.mode i).freqSq (c.mode i).ratio (c.mode i).C < a)
    (hab : a < b)
    (hb : b < high (c.mode i).freqSq (c.mode i).ratio (c.mode i).C)
    (growth : Tendsto c.k cofinite atTop) (growth' : Tendsto full.k cofinite atTop)
    (hK : K 0 = Master.compliance J)
    (hl : Tendsto K (𝓝[>] 0) (𝓝 (K 0))) (hs : ∀ ε ≥ 0, IsSelfAdjoint (K ε))
    (hk' : ∀ q, full.k j ≤ full.k q) (hm : full.mode j = c.mode i)
    (hrad : 0 < radius) (ht : ∀ᶠ r in 𝓝[>] (0 : ℝ), Gap.Gluing (T r) Ω radius r)
    (hj : ∀ᶠ r in 𝓝[>] (0 : ℝ), Nonempty (Slit d P (T r))) :
    (Ioo a b).Nonempty ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ γ ∈ Icc a b,
      Uniform.Ordered (fun s t => s ∉ Gap.fullSpectrum (T ε) γ ∧
        Uniform.Simple (Uniform.pencil R G c.g K (γ,ε)) s t)
        (γ / (c.mode i).C) (γ * Gap.first (T ε)) := by
  obtain ⟨hadj, hc, h0, hn, href, hw, hf⟩ := S.threshold_data F hR rfl hk growth
  rw [← hK] at h0 hn hw
  exact Annulus.interval e hk h9 ha hab hb hadj hc hl hs h0 hn href hw hf hk'
    (congrArg Mode.C hm) hrad ht (Slit.compare_of_growth growth' hj)

end Application

end Sloshing.DiskData
