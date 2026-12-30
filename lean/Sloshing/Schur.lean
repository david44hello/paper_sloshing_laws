-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Connected
public import Sloshing.Aperture
public import Sloshing.Master

public import Sloshing.Definitions

@[expose] public section
noncomputable section

open Filter Topology Set ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

namespace Sloshing.Schur

/-!
## Elimination near a simple kernel

For a unit vector e let P be projection onto its span. Replace the first
row of T by the normalization condition, keeping the complementary rows.
Inverting P + (I - P) T then solves just the complementary equations.
All operators act on a fixed complex Hilbert space. The spectral parameter
is real when testing symmetry and taking the crossing derivative.
-/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {e : E} {T : E →L[ℂ] E}

/-- Identity in the first row and the original equation in the other rows. -/
def block (e : E) (T : E →L[ℂ] E) : E →L[ℂ] E :=
  rankOne ℂ e e + (1 - rankOne ℂ e e) * T

/-- The normalized solution of the complementary equations. -/
def lift (e : E) (T : E →L[ℂ] E) : E := Ring.inverse (block e T) e

/-- The complex Schur complement. -/
def entry (e : E) (T : E →L[ℂ] E) : ℂ := ⟪e, T (lift e T)⟫_ℂ

/-- The positive scale b converts the normalized disk eigenvalue back
to the physical disk scalar function. -/
def scalar (e : E) (b : ℝ) (T : E →L[ℂ] E) : ℝ := b * (entry e T).re

section Algebra
omit [CompleteSpace E]

theorem unit_inner (he : ‖e‖ = 1) : ⟪e, e⟫_ℂ = 1 := by
  simp [inner_self_eq_norm_sq_to_K, he]

theorem block_apply (e : E) (T : E →L[ℂ] E) (v : E) :
    block e T v = ⟪e, v⟫_ℂ • e + (T v - ⟪e, T v⟫_ℂ • e) := rfl

theorem block_inner (he : ‖e‖ = 1) (T : E →L[ℂ] E) (v : E) :
    ⟪e, block e T v⟫_ℂ = ⟪e, v⟫_ℂ := by
  simp [block_apply, inner_add_right, inner_sub_right, inner_smul_right, he]

theorem solve (hu : IsUnit (block e T)) : block e T (lift e T) = e :=
  congrArg (fun A : E →L[ℂ] E => A e) (Ring.mul_inverse_cancel _ hu)

theorem normalized (he : ‖e‖ = 1) (hu : IsUnit (block e T)) :
    ⟪e, lift e T⟫_ℂ = 1 := by
  rw [← block_inner he T, solve hu, unit_inner he]

theorem residual (he : ‖e‖ = 1) (hu : IsUnit (block e T)) :
    T (lift e T) = entry e T • e := by
  have h := solve hu
  rw [block_apply, normalized he hu, one_smul, add_eq_left, sub_eq_zero] at h
  exact h

theorem entry_real (he : ‖e‖ = 1) (hu : IsUnit (block e T))
    (hs : T.toLinearMap.IsSymmetric) : ((entry e T).re : ℂ) = entry e T := by
  have h : ⟪lift e T, T (lift e T)⟫_ℂ = entry e T := by
    rw [residual he hu, inner_smul_right, ← inner_conj_symm, normalized he hu]
    simp
  rw [← h]
  exact hs.coe_re_inner_self_apply _

end Algebra

/-- Symmetry, closed range and the exact one-dimensional kernel suffice
to invert the complementary block. No inverse or gap size is supplied. -/
theorem block_unit (he : ‖e‖ = 1) (hs : T.toLinearMap.IsSymmetric)
    (hc : IsClosed (T.range : Set E)) (hz : T e = 0)
    (hk : ∀ v, T v = 0 → ∃ a : ℂ, v = a • e) :
    IsUnit (block e T) := by
  have hb (x : E) : block e T x = ⟪e, x⟫_ℂ • e + T x := by
    rw [block_apply, ← hs.apply_clm, hz, inner_zero_left, zero_smul, sub_zero]
  have hm : T.rangeᗮ = T.ker := by rw [T.orthogonal_range, hs.clm_adjoint_eq]
  rw [isUnit_iff_bijective]
  constructor
  · intro x y hxy
    have h : block e T (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h0 : ⟪e, x - y⟫_ℂ = 0 := by rw [← block_inner he T, h, inner_zero_right]
    rw [hb, h0, zero_smul, zero_add] at h
    obtain ⟨a, ha⟩ := hk _ h
    rw [ha, inner_smul_right, unit_inner he, mul_one] at h0
    exact sub_eq_zero.mp (by rw [ha, h0, zero_smul])
  · intro y
    have : CompleteSpace T.range := hc.completeSpace_coe
    have hr : y - ⟪e, y⟫_ℂ • e ∈ T.range := by
      rw [← T.range.orthogonal_orthogonal, hm]
      intro v hv
      obtain ⟨a, rfl⟩ := hk v hv
      rw [inner_smul_left, inner_sub_right, inner_smul_right, unit_inner he, mul_one,
        sub_self, mul_zero]
    obtain ⟨x, hx⟩ := hr
    change T x = _ at hx
    refine ⟨x + (⟪e, y⟫_ℂ - ⟪e, x⟫_ℂ) • e, ?_⟩
    rw [hb, inner_add_right, inner_smul_right, unit_inner he, mul_one, add_sub_cancel,
      map_add, map_smul, hz, smul_zero, add_zero, hx, add_sub_cancel]

/-- A diagonal reference mode gives the exact scalar normalization. -/
theorem diagonal (he : ‖e‖ = 1) (hu : IsUnit (block e T))
    {a : ℝ} (ha : T e = (a : ℂ) • e) (b : ℝ) :
    lift e T = e ∧ scalar e b T = b * a := by
  have hl : lift e T = e := by
    apply (isUnit_iff_bijective.mp hu).injective
    rw [solve hu, block_apply, ha, unit_inner he, inner_smul_right, unit_inner he, mul_one,
      one_smul, sub_self, add_zero]
  exact ⟨hl, by rw [scalar, entry, hl, ha, inner_smul_right, unit_inner he, mul_one,
    Complex.ofReal_re]⟩

/-- A kernel vector is determined by its first component, and a zero of
the Schur complement is exactly a nontrivial kernel. -/
theorem kernel_iff (he : ‖e‖ = 1) (hu : IsUnit (block e T)) (v : E) :
    T v = 0 ↔ v = ⟪e, v⟫_ℂ • lift e T ∧ ⟪e, v⟫_ℂ * entry e T = 0 := by
  have hv : v = ⟪e, v⟫_ℂ • lift e T → T v = (⟪e, v⟫_ℂ * entry e T) • e := by
    intro h
    calc
      T v = T (⟪e, v⟫_ℂ • lift e T) := congrArg T h
      _ = _ := by rw [map_smul, residual he hu, mul_smul]
  constructor
  · intro h
    have heq : v = ⟪e, v⟫_ℂ • lift e T := by
      apply (isUnit_iff_bijective.mp hu).injective
      rw [map_smul, solve hu, block_apply, h, inner_zero_right, zero_smul, sub_zero, add_zero]
    have h0 := (hv heq).symm.trans h
    exact ⟨heq, (smul_eq_zero.mp h0).resolve_right (norm_ne_zero_iff.mp (by simp [he]))⟩
  · rintro ⟨h, h0⟩
    rw [hv h, h0, zero_smul]

/-! ## Analytic dependence on the operator -/

theorem block_analytic (e : E) (T : E →L[ℂ] E) : AnalyticAt ℂ (block e) T :=
  analyticAt_const.add (analyticAt_const.mul analyticAt_id)

theorem inverse_analytic (hu : IsUnit (block e T)) :
    AnalyticAt ℂ (fun A => Ring.inverse (block e A)) T :=
  (analyticAt_inverse (𝕜 := ℂ) hu.unit).comp_of_eq (block_analytic e T) rfl

theorem lift_analytic (hu : IsUnit (block e T)) : AnalyticAt ℂ (lift e) T :=
  ((ContinuousLinearMap.apply ℂ E e).analyticAt _).comp (inverse_analytic hu)

theorem entry_analytic (hu : IsUnit (block e T)) : AnalyticAt ℂ (entry e) T := by
  have h : AnalyticAt ℂ (fun A => A * Ring.inverse (block e A)) T :=
    analyticAt_id.mul (inverse_analytic hu)
  have ha : AnalyticAt ℂ (fun A => A (lift e A)) T :=
    ((ContinuousLinearMap.apply ℂ E e).analyticAt _).comp h
  exact ((innerSL ℂ e).analyticAt _).comp ha

theorem scalar_analytic (hu : IsUnit (block e T)) (b : ℝ) :
    AnalyticAt ℝ (scalar e b) T := by
  have ha : AnalyticAt ℝ (entry e) T := (entry_analytic hu).restrictScalars
  exact (analyticAt_const (v := b)).mul ((Complex.reCLM.analyticAt _).comp ha)

/-- Exact kernel test at a symmetric point of the real family. -/
theorem scalar_zero_iff (he : ‖e‖ = 1) (hu : IsUnit (block e T))
    (hs : T.toLinearMap.IsSymmetric) {b : ℝ} (hb : 0 < b) :
    scalar e b T = 0 ↔ ∃ v ≠ 0, T v = 0 := by
  constructor
  · intro h
    have hz := (mul_eq_zero.mp h).resolve_left hb.ne'
    refine ⟨lift e T, ?_, ?_⟩
    · intro h0
      have h1 := normalized he hu
      simp [h0] at h1
    · rw [residual he hu, ← entry_real he hu hs, hz, Complex.ofReal_zero, zero_smul]
  · rintro ⟨v, hv, hk⟩
    obtain ⟨h, h0⟩ := (kernel_iff he hu v).mp hk
    have hn : ⟪e, v⟫_ℂ ≠ 0 := fun z => hv (h.trans (by rw [z, zero_smul]))
    rw [scalar, (mul_eq_zero.mp h0).resolve_left hn, Complex.zero_re, mul_zero]

/-- The same elimination gives a holomorphic scalar when the spectral
variable is complex, with no symmetry required away from the real axis. -/
theorem holomorphic {B : ℂ → E →L[ℂ] E} {z : ℂ} (hB : AnalyticAt ℂ B z)
    (hu : IsUnit (block e (B z))) :
    AnalyticAt ℂ (fun w => entry e (B w)) z ∧ AnalyticAt ℂ (fun w => lift e (B w)) z :=
  ⟨(entry_analytic hu).comp hB, (lift_analytic hu).comp hB⟩

/-! ## Joint continuity without an aperture derivative -/

section Regularity
variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {r : ℝ} {A : ℝ → ℝ → V}

theorem Regular.of_joint
    (hc : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, r), ContinuousAt (fun q : ℝ × ℝ => A q.1 q.2) p)
    (hd : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, r), DifferentiableAt ℝ (A p.1) p.2)
    (hs : ContinuousAt (fun p : ℝ × ℝ => deriv (A p.1) p.2) (0, r)) :
    Regular A r := by
  refine ⟨hc.self_of_nhds, ?_, hd, hs⟩
  have ht : Tendsto (fun s => ((0 : ℝ), s)) (𝓝 r) (𝓝 (0, r)) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [ht.eventually hc] with s h
  exact h.comp (f := fun ε : ℝ => (ε, s)) (continuousAt_id.prodMk_nhds continuousAt_const)

/-- Composition propagates the slope limit by the Fréchet chain rule. -/
theorem Regular.comp (h : Regular A r) {F : V → Y} (hf : AnalyticAt ℝ F (A 0 r)) :
    Regular (fun ε s => F (A ε s)) r := by
  have hl : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, r), DifferentiableAt ℝ F (A p.1 p.2) :=
    (h.joint.eventually hf.eventually_analyticAt).mono fun _ hp => hp.differentiableAt
  refine ⟨hf.continuousAt.comp (f := fun p : ℝ × ℝ => A p.1 p.2) h.joint, ?_, ?_, ?_⟩
  · have ht : Tendsto (fun s => ((0 : ℝ), s)) (𝓝 r) (𝓝 (0, r)) :=
      continuousAt_const.prodMk_nhds continuousAt_id
    filter_upwards [h.fixed, ht.eventually hl] with s hs hF
    exact hF.continuousAt.comp (f := fun ε => A ε s) hs
  · filter_upwards [hl, h.diff] with p hp hd
    exact hp.comp _ hd
  · have hc : ContinuousAt (fderiv ℝ F) (A 0 r) :=
      (hf.contDiffAt (n := 1)).continuousAt_fderiv one_ne_zero
    apply ((hc.comp (f := fun p : ℝ × ℝ => A p.1 p.2) h.joint).clm_apply h.slope).congr
    filter_upwards [hl, h.diff] with p hp hd
    exact (fderiv_comp_deriv _ hp hd).symm

theorem Regular.localFamily {f : ℝ → ℝ → ℝ} (h : Regular f r) :
    Persistence.LocalFamily f r := ⟨h.fixed, h.slope⟩

end Regularity

/-! ## The real crossing and the connected-slit interface -/

variable {A : ℝ → ℝ → E →L[ℂ] E} {r b : ℝ}

/-- Reduced scalar family in physical units. -/
def reduced (e : E) (b : ℝ) (A : ℝ → ℝ → E →L[ℂ] E) (ε s : ℝ) : ℝ :=
  scalar e b (A ε s)

/-- Invertibility persists in a full product neighborhood. -/
theorem block_near (h : Regular A r) (hu : IsUnit (block e (A 0 r))) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, r), IsUnit (block e (A p.1 p.2)) := by
  have ha : AnalyticAt ℝ (block e) (A 0 r) := (block_analytic e _).restrictScalars
  exact h.joint.eventually (ha.continuousAt.eventually (Units.isOpen.eventually_mem hu))

theorem persistence (h : Regular A r) (hu : IsUnit (block e (A 0 r))) (b : ℝ) :
    Persistence.LocalFamily (reduced e b A) r :=
  (h.comp (scalar_analytic hu b)).localFamily

/-- Pointwise construction of the moving vector, including at nonroots.
The incoming operator B only has to match the local family as a germ. -/
theorem reduction_at (he : ‖e‖ = 1) (hb : 0 < b) {ε s : ℝ}
    (hd : DifferentiableAt ℝ (A ε) s) (hu : IsUnit (block e (A ε s)))
    (hs : ∀ᶠ t in 𝓝 s, (A ε t).toLinearMap.IsSymmetric)
    {B : ℝ → E →L[ℂ] E} (hB : B =ᶠ[𝓝 s] A ε) :
    Nonempty (Connected.Reduction B (reduced e b A ε) s) := by
  let u := fun t => (b : ℂ) • lift e (A ε t)
  have hl : AnalyticAt ℝ (lift e) (A ε s) := (lift_analytic hu).restrictScalars
  have ha : AnalyticAt ℝ (block e) (A ε s) := (block_analytic e _).restrictScalars
  have hn : ∀ᶠ t in 𝓝 s, IsUnit (block e (A ε t)) :=
    hd.continuousAt.eventually (ha.continuousAt.eventually (Units.isOpen.eventually_mem hu))
  refine ⟨⟨u, e, ?_, ?_, ?_, ?_, ?_⟩⟩
  · unfold u
    rw [inner_smul_left, ← inner_conj_symm, normalized he hu]
    simpa using hb
  · exact (hl.differentiableAt.comp s hd).const_smul (b : ℂ)
  · have hfix : AnalyticAt ℝ (fun M : E →L[ℂ] E => M (u s)) (A ε s) :=
      ((ContinuousLinearMap.apply ℂ E (u s)).analyticAt _).restrictScalars
    apply (hfix.differentiableAt.comp s hd).congr_of_eventuallyEq
    exact hB.mono fun t ht => congrArg (fun M : E →L[ℂ] E => M (u s)) ht
  · filter_upwards [hs, hB] with t ht heq
    rwa [heq]
  · filter_upwards [hs, hn, hB] with t ht hi heq
    unfold u reduced scalar
    rw [heq, map_smul, residual he hi, ← mul_smul, Complex.ofReal_mul, entry_real he hi ht]

theorem reductions (he : ‖e‖ = 1) (hb : 0 < b) (h : Regular A r)
    (hu : IsUnit (block e (A 0 r)))
    (hs : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, r), (A p.1 p.2).toLinearMap.IsSymmetric) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, r),
      ∀ B : ℝ → E →L[ℂ] E, B =ᶠ[𝓝 p.2] A p.1 →
        Nonempty (Connected.Reduction B (reduced e b A p.1) p.2) := by
  filter_upwards [h.diff, block_near h hu, eventually_eventually_nhds.mpr hs]
    with p hd hi hsym
  intro B hB
  have ht : Tendsto (fun t => (p.1, t)) (𝓝 p.2) (𝓝 p) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  exact reduction_at he hb hd hi (ht.eventually hsym) hB

theorem DiskLimit.invertible {f : ℝ → ℝ} (h : DiskLimit A e b r f) (hz : f r = 0) :
    IsUnit (block e (A 0 r)) :=
  block_unit h.unit h.symmetric.self_of_nhds h.closed
    (by simpa [hz] using h.diagonal.self_of_nhds) h.simple

theorem DiskLimit.limit_eq {f : ℝ → ℝ} (h : DiskLimit A e b r f) (hz : f r = 0) :
    reduced e b A 0 =ᶠ[𝓝 r] f := by
  have ht : Tendsto (fun s => ((0 : ℝ), s)) (𝓝 r) (𝓝 (0, r)) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [h.diagonal, ht.eventually (block_near h.regular (h.invertible hz))]
    with s hd hu
  exact (Sloshing.Schur.diagonal h.unit hu hd b).2.trans (mul_div_cancel₀ _ h.pos.ne')

/-- Transport to the exact geometry interface. The data at ε = 0 need
not themselves represent a connected geometry. -/
def approximation {X : Type*} (C : Connected.Class X E) {m : Disk.Mode} {γ : ℝ}
    (h : DiskLimit A e b r (Connected.diskTest m γ)) (hz : Connected.diskTest m γ r = 0)
    (j : ℝ → X)
    (bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C.spread (j ε) ≤ m.ratio)
    (reg : ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 r, p.2 ∈ C.regular (j p.1) γ ∧
      C.operator (j p.1) γ p.2 = A p.1 p.2) :
    Connected.Approximation C m γ r where
  index := j
  scalar := reduced e b A
  limit_eq := h.limit_eq hz
  convergence := persistence h.regular (h.invertible hz) b
  bound := bound
  offSpectrum := by
    have hn := reductions h.unit h.pos h.regular (h.invertible hz) h.symmetric
    rw [nhds_prod_eq] at hn
    obtain ⟨P, hP, Q, hQ, hmatch⟩ := eventually_prod_iff.mp reg
    have hloc : ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 r, P p.1 ∧ ∀ᶠ t in 𝓝 p.2, Q t :=
      eventually_prod_iff.mpr ⟨P, hP, _, eventually_eventually_nhds.mpr hQ,
        fun {_} hp {_} hq => ⟨hp, hq⟩⟩
    filter_upwards [hloc, hn.filter_mono (Filter.prod_mono nhdsWithin_le_nhds le_rfl)]
      with p hp hred
    exact ⟨(hmatch hp.1 hp.2.self_of_nhds).1,
      hred _ (hp.2.mono fun _ ht => (hmatch hp.1 ht).2)⟩

/-! ## The aperture resolvent pencil -/

section Aperture
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R : E →L[ℂ] E) (G : E →L[ℂ] H) (g γ : ℝ)

theorem operator_analytic {K : H →L[ℂ] H} (hu : IsUnit (1 + r • K)) :
    AnalyticAt ℝ (operator R G g γ) (K, r) := by
  have ha : AnalyticAt ℝ (fun p : (H →L[ℂ] H) × ℝ => 1 + p.2 • p.1) (K, r) :=
    analyticAt_const.add (analyticAt_snd.smul analyticAt_fst)
  have hi : AnalyticAt ℝ (fun p : (H →L[ℂ] H) × ℝ =>
      Ring.inverse (1 + p.2 • p.1)) (K, r) :=
    (analyticAt_inverse (𝕜 := ℝ) hu.unit).comp_of_eq ha rfl
  let L := (compL ℂ E H E (adjoint G)) ∘L ((compL ℂ E H H).flip G)
  have hL : AnalyticAt ℝ L (K * Ring.inverse (1 + r • K)) :=
    (L.analyticAt _).restrictScalars
  have hq := hL.comp_of_eq (analyticAt_fst.mul hi) rfl
  exact ((analyticAt_const (v := g • (1 : E →L[ℂ] E))).add
    ((analyticAt_snd.pow 2).smul (analyticAt_const (v := R)))).sub
      ((analyticAt_const (v := g * γ)).smul hq)

theorem operator_symmetric {K : H →L[ℂ] H} (hR : IsSelfAdjoint R)
    (hK : IsSelfAdjoint K) (s : ℝ) :
    (operator R G g γ (K, s)).toLinearMap.IsSymmetric := by
  let L := 1 + s • K
  have hL : IsSelfAdjoint L := (IsSelfAdjoint.one _).add ((IsSelfAdjoint.all s).smul hK)
  have hcomm : Ring.inverse L * K = K * Ring.inverse L := by
    by_cases hu : IsUnit L
    · have he : L * K = K * L := by
        unfold L
        rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      apply hu.mul_right_inj.mp
      rw [← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul, ← mul_assoc, he, mul_assoc,
        Ring.mul_inverse_cancel _ hu, mul_one]
    · rw [Ring.inverse_non_unit _ hu, zero_mul, mul_zero]
  have hs : IsSelfAdjoint (K * Ring.inverse L) := by
    rw [isSelfAdjoint_iff, star_mul, hL.ringInverse.star_eq, hK.star_eq, hcomm]
  exact (((IsSelfAdjoint.all g).smul (IsSelfAdjoint.one (E →L[ℂ] E))).add
    ((IsSelfAdjoint.all (s ^ 2)).smul hR) |>.sub
      ((IsSelfAdjoint.all (g * γ)).smul (hs.adjoint_conj G))).isSymmetric

/-- The full disk operator has closed range by compact perturbation.
Bounded G suffices when the disk compliance is compact. -/
theorem operator_fredholm {K : H →L[ℂ] H} (hg : 0 < g)
    (hR : IsCompactOperator R) (hK : IsCompactOperator K) (s : ℝ) :
    (operator R G g γ (K, s)).IsFredholm := by
  have hu : IsUnit (g • (1 : E →L[ℂ] E)) := IsUnit.smul (Units.mk0 g hg.ne') isUnit_one
  have ha : IsCompactOperator (K * Ring.inverse (1 + s • K)) :=
    hK.comp_clm (Ring.inverse (1 + s • K))
  unfold operator
  rw [add_sub_assoc]
  apply Master.unit_add_compact_fredholm hu
  exact (hR.smul _).sub (((ha.comp_clm G).clm_comp (adjoint G)).smul _)

variable {K : ℝ → H →L[ℂ] H}

/-- Only operator-norm convergence of the compliance at aperture zero is
required. A cusp or a slower rate of convergence causes no difficulty. -/
theorem operator_regular (hk : ContinuousAt K 0) (hu : IsUnit (1 + r • K 0)) :
    Regular (fun ε s => operator R G g γ (K ε, s)) r := by
  have hp : Regular (fun ε s => (K ε, s)) r := by
    constructor
    · exact (hk.comp (f := Prod.fst) continuousAt_fst).prodMk_nhds continuousAt_snd
    · exact Eventually.of_forall fun s => hk.prodMk_nhds continuousAt_const
    · exact Eventually.of_forall fun p => (differentiableAt_const (K p.1)).prodMk differentiableAt_id
    · have he : (fun p : ℝ × ℝ => deriv (fun s => (K p.1, s)) p.2) =
          fun _ => (0, (1 : ℝ)) := by
        funext p
        exact ((hasDerivAt_const p.2 (K p.1)).prodMk (hasDerivAt_id' p.2)).deriv
      rw [he]
      exact continuousAt_const
  exact hp.comp (operator_analytic R G g γ hu)

omit [CompleteSpace H] in
/-- Extend a one-sided family evenly so that the persistence theorem
can use ordinary neighborhoods of zero. -/
theorem even_continuous (hk : Tendsto K (𝓝[>] 0) (𝓝 (K 0))) :
    ContinuousAt (fun ε => K |ε|) 0 := by
  have hi : ContinuousWithinAt K (Ici 0) 0 := continuousWithinAt_Ioi_iff_Ici.mp hk
  have ha : Tendsto (fun ε : ℝ => |ε|) (𝓝 0) (𝓝[≥] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using (continuous_abs.tendsto (0 : ℝ)),
      Eventually.of_forall abs_nonneg⟩
  simpa [ContinuousAt, Function.comp_def] using hi.tendsto.comp ha

/-- Assemble the reference data for the aperture pencil from one-sided
norm convergence, compactness at zero and the isolated disk mode. -/
theorem aperture_limit {f : ℝ → ℝ} (he : ‖e‖ = 1) (hb : 0 < b) (hg : 0 < g)
    (hR : IsSelfAdjoint R) (hc : IsCompactOperator R)
    (hk : Tendsto K (𝓝[>] 0) (𝓝 (K 0))) (hs : ∀ ε ≥ 0, IsSelfAdjoint (K ε))
    (h0 : IsCompactOperator (K 0)) (hr : |r| * ‖K 0‖ < 1)
    (hker : ∀ v, operator R G g γ (K 0, r) v = 0 → ∃ a : ℂ, v = a • e)
    (hdiag : ∀ᶠ s in 𝓝 r, operator R G g γ (K 0, s) e = ((f s / b : ℝ) : ℂ) • e) :
    DiskLimit (fun ε s => operator R G g γ (K |ε|, s)) e b r f := by
  have hu : IsUnit (1 + r • K 0) := by
    have hn : ‖-(r • K 0)‖ < 1 := by rw [norm_neg, norm_smul, Real.norm_eq_abs]; exact hr
    simpa only [Units.val_oneSub, sub_neg_eq_add] using (Units.oneSub _ hn).isUnit
  refine ⟨he, hb, operator_regular R G g γ (even_continuous hk) (by simpa using hu),
    Eventually.of_forall (fun p => operator_symmetric R G g γ hR (hs _ (abs_nonneg _)) _),
    ?_, ?_, ?_⟩
  · rw [abs_zero]
    exact (operator_fredholm R G g γ hg hc h0 r).isClosed_range
  · simpa only [abs_zero] using hker
  · simpa only [abs_zero] using hdiag

end Aperture

/-! ## A simple negative crossing with nonsmooth aperture dependence -/

def exampleFamily (ε s : ℝ) : ℂ →L[ℂ] ℂ := (|ε| - s) • (1 : ℂ →L[ℂ] ℂ)

theorem example_limit : DiskLimit exampleFamily 1 1 0 (fun s => -s) := by
  have hd (ε s : ℝ) : HasDerivAt (exampleFamily ε) (-1) s := by
    have hh := ((hasDerivAt_const s |ε|).sub (hasDerivAt_id' s)).smul_const (1 : ℂ →L[ℂ] ℂ)
    simp only [zero_sub, neg_smul, one_smul] at hh
    exact hh
  constructor
  · exact norm_one
  · exact one_pos
  · apply Regular.of_joint
    · exact Eventually.of_forall fun p => by unfold exampleFamily; fun_prop
    · exact Eventually.of_forall fun p => (hd _ _).differentiableAt
    · simp_rw [(hd _ _).deriv]
      exact continuousAt_const
  · refine Eventually.of_forall fun p x y => ?_
    change ⟪(|p.1| - p.2) • x, y⟫_ℂ = ⟪x, (|p.1| - p.2) • y⟫_ℂ
    simp [Complex.real_smul, mul_comm, mul_assoc]
  · exact Submodule.isClosed_of_finiteDimensional _
  · exact fun v _ => ⟨v, by simp⟩
  · exact Eventually.of_forall fun s => by simp [exampleFamily]

theorem example_crossing :
    Persistence.LocalFamily (reduced 1 1 exampleFamily) 0 ∧
    (∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), Nonempty (Connected.Reduction (exampleFamily p.1)
      (reduced 1 1 exampleFamily p.1) p.2)) ∧
    deriv (reduced 1 1 exampleFamily 0) 0 < 0 := by
  have h := example_limit
  have hu := h.invertible (by simp)
  refine ⟨persistence h.regular hu _, ?_, ?_⟩
  · filter_upwards [reductions h.unit h.pos h.regular hu h.symmetric] with p hp
    exact hp _ EventuallyEq.rfl
  · rw [(h.limit_eq (by simp)).deriv_eq]
    simp

end Sloshing.Schur
