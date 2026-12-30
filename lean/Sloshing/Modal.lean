-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Definitions

@[expose] public section
noncomputable section
namespace Sloshing.Modal

open scoped RealInnerProductSpace Real
open MeasureTheory

/-! ## Active spectral levels and infinite sums

Mode zero in the enumeration is the global fundamental. A level may occur
more than once. No bound on the number of excited levels is imposed.
-/

private theorem compare_series {f g : ℕ → ℝ} {s t : ℝ} (hf : HasSum f s)
    (hg : HasSum g t) (h : ∀ n, f n ≤ g n) :
    s ≤ t ∧ (s = t ↔ ∀ n, f n = g n) := by
  refine ⟨hasSum_le h hf hg, ?_, ?_⟩
  · intro e n
    exact (h n).eq_of_not_lt fun lt => (hasSum_lt h lt hf hg).ne e
  · intro e
    exact hf.unique ((funext e).symm ▸ hg : HasSum f t)

namespace Modes
variable (D : Modes)

theorem weight_nn (n : ℕ) : 0 ≤ D.weight n := div_nonneg (D.nn n) (D.positive n).le

theorem weight_pos (n : ℕ) (h : 0 < D.mass n) : 0 < D.weight n :=
  div_pos h (D.positive n)

theorem cancel (n : ℕ) : D.rate n * D.weight n = D.mass n :=
  mul_div_cancel₀ _ (D.positive n).ne'

theorem summable_weight : Summable D.weight := by
  refine .of_nonneg_of_le D.weight_nn (fun n => ?_) (D.finiteMass.div_const (D.rate 0))
  exact div_le_div_of_nonneg_left (D.nn n) (D.positive 0) (D.ordered (Nat.zero_le n))

theorem compliance_pos : 0 < D.compliance := by
  obtain ⟨n, hn⟩ := D.excited
  exact (D.weight_pos n hn).trans_le (D.summable_weight.le_tsum n fun k _ => D.weight_nn k)

theorem first_active : ∃ n, 0 < D.mass n ∧ D.rate n = D.first := by
  classical
  exact ⟨_, Nat.find_spec D.excited, rfl⟩

theorem first_le (n : ℕ) (h : 0 < D.mass n) : D.first ≤ D.rate n := by
  classical
  exact D.ordered (Nat.find_min' D.excited h)

theorem global_le : D.rate 0 ≤ D.first := by
  obtain ⟨n, _, hn⟩ := D.first_active
  exact hn ▸ D.ordered (Nat.zero_le n)

theorem first_pos : 0 < D.first := (D.positive 0).trans_le D.global_le

theorem first_least : IsLeast {a | ∃ n, 0 < D.mass n ∧ D.rate n = a} D.first := by
  refine ⟨D.first_active, ?_⟩
  rintro _ ⟨n, h, rfl⟩
  exact D.first_le n h

theorem global_eq_iff : D.rate 0 = D.first ↔ ∃ n, 0 < D.mass n ∧ D.rate n = D.rate 0 := by
  constructor
  · intro h
    rw [h]
    exact D.first_active
  · rintro ⟨n, hn, e⟩
    exact D.global_le.antisymm (e ▸ D.first_le n hn)

theorem second_top : D.second = ⊤ ↔ D.Single := by
  classical
  unfold second
  split
  next h =>
    obtain ⟨n, hn, gt⟩ := h
    exact iff_of_false WithTop.coe_ne_top (fun s => gt.ne (s n hn).symm)
  next h =>
    exact iff_of_true rfl fun n hn => (D.first_le n hn).eq_of_not_lt
      (fun lt => h ⟨n, hn, lt⟩) |>.symm

theorem second_least {b : ℝ} (hb : D.second = ↑b) :
    IsLeast {a | ∃ n, D.higher n ∧ D.rate n = a} b := by
  classical
  unfold second at hb
  split at hb
  next h =>
    obtain rfl := WithTop.coe_injective hb
    refine ⟨⟨_, Nat.find_spec h, rfl⟩, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    exact D.ordered (Nat.find_min' h hn)
  next => exact absurd hb WithTop.top_ne_coe

theorem gap {b : ℝ} (hb : D.second = ↑b) : D.first < b := by
  obtain ⟨n, hn, rfl⟩ := (D.second_least hb).1
  exact hn.2

theorem sum_part (a : ℝ) : HasSum (D.part a) (D.block a) := by
  apply Summable.hasSum
  refine .of_nonneg_of_le (fun n => ?_) (fun n => ?_) D.finiteMass <;>
    unfold part <;> split <;> first | exact D.nn n | exact le_rfl

theorem block_pos (a : ℝ) : 0 < D.block a ↔ ∃ n, 0 < D.mass n ∧ D.rate n = a := by
  constructor
  · intro h
    by_contra! h'
    have z : D.part a = fun _ => 0 := by
      funext n
      unfold part
      split
      next e => exact (D.nn n).eq_of_not_lt (fun hn => h' n hn e) |>.symm
      next => rfl
    simp [block, z] at h
  · rintro ⟨n, hn, rfl⟩
    apply lt_of_lt_of_le _ ((D.sum_part _).summable.le_tsum n ?_)
    · simp [part, hn]
    · intro k _
      unfold part
      split <;> first | exact D.nn k | exact le_rfl

/-- The right inequality and its equality criterion. -/
theorem weighted :
    D.first * D.compliance ≤ D.total ∧ (D.first * D.compliance = D.total ↔ D.Single) := by
  have h := compare_series (D.summable_weight.hasSum.mul_left D.first) D.finiteMass.hasSum
    (fun n => show D.first * D.weight n ≤ D.mass n by
      rcases (D.nn n).eq_or_lt with e | hn
      · simp [weight, ← e]
      exact (mul_le_mul_of_nonneg_right (D.first_le n hn) (D.weight_nn n)).trans_eq (D.cancel n))
  refine ⟨h.1, h.2.trans ⟨?_, ?_⟩⟩
  · intro e n hn
    exact mul_right_cancel₀ (D.weight_pos n hn).ne' ((D.cancel n).trans (e n).symm)
  · intro s n
    rcases (D.nn n).eq_or_lt with e | hn
    · simp [weight, ← e]
    rw [← s n hn, D.cancel]

/-- The left inequality for the entire first active eigenspace. -/
theorem enclosure :
    D.fundamental ≤ D.first * D.compliance ∧
    (D.fundamental = D.first * D.compliance ↔ D.Single) := by
  have h := compare_series (D.sum_part D.first) (D.summable_weight.hasSum.mul_left D.first)
    (fun n => show D.part D.first n ≤ D.first * D.weight n by
      unfold part
      split
      next e => rw [← e, D.cancel]
      next => exact mul_nonneg D.first_pos.le (D.weight_nn n))
  refine ⟨h.1, h.2.trans ⟨?_, ?_⟩⟩
  · intro e n hn
    by_contra ne
    exact (mul_pos D.first_pos (D.weight_pos n hn)).ne
      (by simpa [part, ne] using e n)
  · intro s n
    rcases (D.nn n).eq_or_lt with e | hn
    · simp [weight, part, ← e]
    simp only [part, ite_eq_left (s n hn)]
    exact (D.cancel n).symm.trans (by rw [s n hn])

/-- Sharp lower enclosure. The comparison uses an affine majorant of
the compliance, with contact precisely at the first two active levels. -/
theorem lower {b : ℝ} (hb : D.second = ↑b) :
    D.first * (b * D.compliance - D.total) / (b - D.first) ≤ D.fundamental ∧
    (D.first * (b * D.compliance - D.total) / (b - D.first) = D.fundamental ↔
      ∀ n, b < D.rate n → D.mass n = 0) := by
  have gap := sub_pos.mpr (D.gap hb)
  let f := fun n => D.first * (b * D.weight n - D.mass n)
  let g := fun n => (b - D.first) * D.part D.first n
  have hf : HasSum f (D.first * (b * D.compliance - D.total)) :=
    ((D.summable_weight.hasSum.mul_left b).sub D.finiteMass.hasSum).mul_left _
  have hg : HasSum g ((b - D.first) * D.fundamental) := (D.sum_part _).mul_left _
  have term (n : ℕ) : f n ≤ g n ∧ (f n = g n ↔ (b < D.rate n → D.mass n = 0)) := by
    dsimp only [f, g, part]
    rcases (D.nn n).eq_or_lt with z | hn
    · simp [weight, ← z]
    by_cases e : D.rate n = D.first
    · rw [ite_eq_left e]
      have he := D.cancel n
      rw [e] at he
      rw [← he]
      constructor
      · exact le_of_eq (by ring)
      · exact iff_of_true (by ring) fun gt => absurd (e ▸ gt) (D.gap hb).not_gt
    rw [ite_eq_right e, mul_zero]
    have hle : b ≤ D.rate n :=
      (D.second_least hb).2 ⟨n, ⟨hn, (D.first_le n hn).lt_of_ne (Ne.symm e)⟩, rfl⟩
    have hp := D.weight_pos n hn
    have hm := D.cancel n
    rcases hle.eq_or_lt with eq | lt
    · rw [eq, hm, sub_self, mul_zero]
      simp
    have neg := mul_neg_of_pos_of_neg D.first_pos
      (sub_neg.mpr ((mul_lt_mul_of_pos_right lt hp).trans_eq hm))
    exact ⟨neg.le, iff_of_false neg.ne (fun h => hn.ne' (h lt))⟩
  have c := compare_series hf hg fun n => (term n).1
  rw [div_le_iff₀ gap, div_eq_iff gap.ne', mul_comm D.fundamental]
  exact ⟨c.1, c.2.trans (forall_congr' fun n => (term n).2)⟩

/-- The intermediate compliance split at a finite second level. -/
theorem split_compliance {b : ℝ} (hb : D.second = ↑b) :
    D.compliance ≤ D.fundamental / D.first + (D.total - D.fundamental) / b ∧
    (D.compliance = D.fundamental / D.first + (D.total - D.fundamental) / b ↔
      ∀ n, b < D.rate n → D.mass n = 0) := by
  have h := D.lower hb
  have ha := D.first_pos
  have hgap := sub_pos.mpr (D.gap hb)
  have hpos := ha.trans (D.gap hb)
  rw [div_le_iff₀ hgap, div_eq_iff hgap.ne'] at h
  refine ⟨?_, Iff.trans ?_ h.2⟩
  · field_simp
    linarith only [h.1]
  · field_simp
    constructor <;> intro e <;> linarith only [e]

end Modes

/-! ## Derivation from a trace map and weak Steklov eigenpairs -/

open Submodule

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {T : E →L[ℝ] H}

def conv (T : E →L[ℝ] H) (x : E) : T.kerᗮ :=
  ⟨x - T.ker.starProjection x, T.ker.sub_starProjection_mem_orthogonal x⟩

theorem trace_conv (x : E) : T (conv T x) = T x := by
  change T (x - _) = _
  rw [map_sub, show T (T.ker.starProjection x) = 0 from T.ker.starProjection_apply_mem x, sub_zero]

theorem energy_split (T : E →L[ℝ] H) (x : E) :
    ‖x‖ ^ 2 = ‖conv T x‖ ^ 2 + ‖T.ker.starProjection x‖ ^ 2 := by
  have e := norm_add_sq_eq_norm_sq_add_norm_sq_real
    (T.ker.starProjection_inner_eq_zero x _ (T.ker.starProjection_apply_mem x))
  rw [sub_add_cancel] at e
  simp only [sq]
  exact e

/-- A zero-trace test detects a nonzero impulsive component. -/
theorem impulse_pos {x v : E} (hv : T v = 0) (hp : ⟪x, v⟫ ≠ 0) :
    0 < ‖T.ker.starProjection x‖ ^ 2 := by
  refine sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ?_)
  intro hz
  have h := T.ker.starProjection_inner_eq_zero x v hv
  exact hp (by simpa [hz] using h)

namespace Steklov

variable (S : Steklov T)

def unitLift (n : ℕ) : T.kerᗮ := by
  refine ⟨(√(S.rate n))⁻¹ • S.lift n, ?_⟩
  apply Submodule.smul_mem
  rw [mem_orthogonal']
  intro v hv
  rw [S.weak, show T v = 0 from hv, inner_zero_right, mul_zero]

omit [CompleteSpace E] in
theorem coefficient (n : ℕ) (u : T.kerᗮ) :
    ⟪S.unitLift n, u⟫ = √(S.rate n) * ⟪S.basis n, T u⟫ := by
  change ⟪(√(S.rate n))⁻¹ • S.lift n, (u : E)⟫ = _
  rw [real_inner_smul_left, S.weak, ← mul_assoc, inv_mul_eq_div]
  congr 1
  rw [div_eq_iff (Real.sqrt_pos.mpr (S.pos n)).ne', ← sq, Real.sq_sqrt (S.pos n).le]

omit [CompleteSpace E] in
theorem orthonormal : Orthonormal ℝ S.unitLift := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [S.coefficient]
  change √(S.rate i) * ⟪S.basis i, T ((√(S.rate j))⁻¹ • S.lift j)⟫ = _
  rw [map_smul, S.boundary, real_inner_smul_right, orthonormal_iff_ite.mp S.basis.orthonormal]
  split
  next h => simp [h, (Real.sqrt_pos.mpr (S.pos j)).ne']
  next => simp

omit [CompleteSpace E] in
theorem complete :
    (span ℝ (Set.range S.unitLift))ᗮ = ⊥ := by
  refine eq_bot_iff.mpr ?_
  intro u hu
  have hz : T u = 0 := by
    apply S.basis.repr.injective
    ext n
    rw [map_zero, S.basis.repr_apply_apply]
    have h := inner_right_of_mem_orthogonal
      (subset_span (Set.mem_range_self (f := S.unitLift) n)) hu
    rw [S.coefficient] at h
    exact (mul_eq_zero.mp h).resolve_left (Real.sqrt_pos.mpr (S.pos n)).ne'
  rw [Submodule.mem_bot]
  exact (Subtype.ext (Submodule.disjoint_def.mp
    T.ker.orthogonal_disjoint (u : E) hz u.property))

def energyBasis : HilbertBasis ℕ ℝ T.kerᗮ :=
  HilbertBasis.mkOfOrthogonalEqBot S.orthonormal S.complete

theorem expansion (x y : E) :
    HasSum (fun n => S.rate n * ⟪S.basis n, T x⟫ * ⟪S.basis n, T y⟫)
      ⟪conv T x, conv T y⟫ := by
  have h := S.energyBasis.hasSum_inner_mul_inner (conv T x) (conv T y)
  refine h.congr_fun (fun n => ?_)
  rw [real_inner_comm _ (conv T x)]
  simp only [energyBasis, HilbertBasis.coe_mkOfOrthogonalEqBot, S.coefficient, trace_conv]
  linear_combination -⟪S.basis n, T x⟫ * ⟪S.basis n, T y⟫ * Real.sq_sqrt (S.pos n).le

theorem mass_sum (x : E) (ρ : ℝ) :
    HasSum (S.modalMass x ρ) (ρ * ‖conv T x‖ ^ 2) := by
  have h := (S.expansion x x).mul_left ρ
  rw [real_inner_self_eq_norm_sq] at h
  refine h.congr_fun (fun n => ?_)
  unfold modalMass
  ring

omit [CompleteSpace E] in
theorem compliance_sum (x : E) (ρ : ℝ) :
    HasSum (fun n => S.modalMass x ρ n / S.rate n) (ρ * ‖T x‖ ^ 2) := by
  refine ((S.basis.hasSum_norm_inner_sq (T x)).mul_left ρ).congr_fun (fun n => ?_)
  rw [Real.norm_eq_abs, sq_abs]
  unfold modalMass
  have := S.pos n
  field_simp

omit [CompleteSpace E] in
theorem active {x : E} {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    0 < S.modalMass x ρ n ↔ ⟪S.basis n, T x⟫ ≠ 0 := by
  unfold modalMass
  rw [mul_pos_iff_of_pos_left (mul_pos hρ (S.pos n)), sq_pos_iff]

def modes {x : E} {ρ : ℝ} (hx : T x ≠ 0) (hρ : 0 < ρ) : Modes where
  rate := S.rate
  mass := S.modalMass x ρ
  positive := S.pos
  ordered := S.mono
  nn n := mul_nonneg (mul_pos hρ (S.pos n)).le (sq_nonneg _)
  finiteMass := (S.mass_sum x ρ).summable
  excited := by
    by_contra! h
    apply hx
    apply S.basis.repr.injective
    ext n
    rw [map_zero, S.basis.repr_apply_apply]
    exact not_not.mp (fun hn => (h n).not_gt ((S.active hρ n).mpr hn))

variable {x : E} {ρ : ℝ} (hx : T x ≠ 0) (hρ : 0 < ρ)

theorem total_eq : (S.modes hx hρ).total = ρ * ‖conv T x‖ ^ 2 :=
  (S.mass_sum x ρ).tsum_eq

theorem compliance_eq : (S.modes hx hρ).compliance = ρ * ‖T x‖ ^ 2 :=
  (S.compliance_sum x ρ).tsum_eq

/-- A weak eigenfunction is exactly a nonzero trace supported on one level.
No operator-domain assumption on an arbitrary input trace is needed. -/
theorem eigen_iff (a : ℝ) : TraceEigen T x a ↔
    ∀ n, 0 < (S.modes hx hρ).mass n → S.rate n = a := by
  constructor
  · rintro ⟨_, u, hu, e⟩ n hn
    have h := e (S.lift n)
    rw [real_inner_comm _ u, S.weak, hu, S.boundary, real_inner_comm _ (T x)] at h
    exact mul_right_cancel₀ ((S.active hρ n).mp hn) h
  · intro hs
    refine ⟨hx, conv T x, trace_conv x, fun y => ?_⟩
    have horth := inner_left_of_mem_orthogonal (T.ker.starProjection_apply_mem y)
      (conv T x).property
    have e : ⟪conv T x, conv T y⟫ = ⟪(conv T x : E), y⟫ := by
      change ⟪(conv T x : E), y - _⟫ = _
      rw [inner_sub_right, horth, sub_zero]
    rw [← e]
    refine (S.expansion x y).unique
      (((S.basis.hasSum_inner_mul_inner (T x) (T y)).mul_left a).congr_fun (fun n => ?_))
    rw [real_inner_comm _ (T x)]
    by_cases hn : ⟪S.basis n, T x⟫ = 0
    · simp [hn]
    rw [hs n ((S.active hρ n).mpr hn), mul_assoc]

theorem single_iff : (S.modes hx hρ).Single ↔ TraceEigen T x (S.modes hx hρ).first :=
  (S.eigen_iff hx hρ _).symm

/-- The first listed rate is least even among weak eigenfunctions that
were not used in choosing the basis. -/
theorem global_min : IsLeast {a | ∃ y, TraceEigen T y a} (S.rate 0) := by
  refine ⟨⟨S.lift 0, ?_, S.lift 0, rfl, ?_⟩, ?_⟩
  · rw [S.boundary]
    exact S.basis.orthonormal.ne_zero 0
  · intro v
    rw [S.weak, S.boundary]
  · rintro a ⟨y, hy⟩
    obtain ⟨n, hn⟩ := (S.modes hy.1 one_pos).excited
    exact (S.mono (Nat.zero_le n)).trans_eq ((S.eigen_iff hy.1 one_pos a).mp hy n hn)

end Steklov

/-- Weak eigenspace in the energy space, including the zero vector. -/
def weakSpace (T : E →L[ℝ] H) (a : ℝ) : Submodule ℝ E where
  carrier := {u | ∀ v, ⟪u, v⟫ = a * ⟪T u, T v⟫}
  zero_mem' := by simp
  add_mem' := by
    intro u w hu hw v
    rw [inner_add_left, hu v, hw v, map_add, inner_add_left, mul_add]
  smul_mem' := by
    intro r u hu v
    rw [real_inner_smul_left, hu v, map_smul, real_inner_smul_left, mul_left_comm]

def levelProjection (T : E →L[ℝ] H) (a : ℝ) (x : E) :=
  x - (weakSpace T a)ᗮ.starProjection x

namespace Steklov
variable (S : Steklov T) {x : E} {ρ : ℝ} (hx : T x ≠ 0) (hρ : 0 < ρ)

/-- A basis-free formula for every block, including dark levels. -/
theorem block_eq (a : ℝ) :
    (S.modes hx hρ).block a = ρ * ‖conv T (levelProjection T a x)‖ ^ 2 := by
  let W := weakSpace T a
  let p := Wᗮ.starProjection x
  have hp : p ∈ Wᗮ := Wᗮ.starProjection_apply_mem _
  apply HasSum.tsum_eq
  refine (S.mass_sum (levelProjection T a x) ρ).congr_fun (fun n => ?_)
  change (if S.rate n = a then S.modalMass x ρ n else 0) = S.modalMass (x - p) ρ n
  split
  next e =>
    have hm : S.lift n ∈ W := by
      intro v
      rw [S.weak, S.boundary, e]
    have h := inner_right_of_mem_orthogonal hm hp
    rw [S.weak] at h
    have hz := (mul_eq_zero.mp h).resolve_left (S.pos n).ne'
    simp [modalMass, map_sub, inner_sub_right, hz]
  next e =>
    have hm : S.lift n ∈ Wᗮ := by
      rw [mem_orthogonal]
      intro u hu
      have h : ⟪u, S.lift n⟫ = a * ⟪T u, T (S.lift n)⟫ := hu _
      rw [S.boundary, real_inner_comm _ u, S.weak, real_inner_comm _ (T u)] at h
      have hz := (mul_eq_mul_right_iff.mp h).resolve_left e
      rw [real_inner_comm _ u, S.weak, hz, mul_zero]
    have h : ⟪S.lift n, x - p⟫ = 0 := inner_right_of_mem_orthogonal hm
      (Wᗮ.sub_starProjection_mem_orthogonal x)
    rw [S.weak] at h
    rw [modalMass, (mul_eq_zero.mp h).resolve_left (S.pos n).ne']
    ring

theorem first_invariant (U : Steklov T) :
    (S.modes hx hρ).first = (U.modes hx hρ).first := by
  suffices le : ∀ A B : Steklov T, (A.modes hx hρ).first ≤ (B.modes hx hρ).first from
    le_antisymm (le S U) (le U S)
  intro A B
  apply (A.modes hx hρ).first_least.2
  rw [Set.mem_ofPred_eq, ← Modes.block_pos, A.block_eq, ← B.block_eq hx hρ, Modes.block_pos]
  exact (B.modes hx hρ).first_active

theorem fundamental_invariant (U : Steklov T) :
    (S.modes hx hρ).fundamental = (U.modes hx hρ).fundamental := by
  rw [Modes.fundamental, S.block_eq, S.first_invariant hx hρ U, Modes.fundamental, U.block_eq]

/-- Physical normalization of the two series. Here the squared energy
norm of the horizontal coordinate is volume. -/
theorem sum_rules (V : ℝ) (hV : ‖x‖ ^ 2 = V) :
    (S.modes hx hρ).total = ρ * V - ρ * ‖T.ker.starProjection x‖ ^ 2 ∧
    (S.modes hx hρ).compliance = ρ * ‖T x‖ ^ 2 := by
  rw [S.total_eq, ← hV, energy_split T x, S.compliance_eq]
  exact ⟨by ring, rfl⟩

/-- The strict discount and both equality tests in (1.1). -/
theorem ceilings (V : ℝ) (hV : ‖x‖ ^ 2 = V) {v : E} (hv : T v = 0) (hp : ⟪x, v⟫ ≠ 0) :
    let D := S.modes hx hρ
    let I := ‖T x‖ ^ 2
    let M := ρ * V
    let P := ρ * ‖T.ker.starProjection x‖ ^ 2
    0 < P ∧ S.rate 0 ≤ D.first ∧ D.first ≤ (M - P) / (ρ * I) ∧
    (M - P) / (ρ * I) < V / I ∧ P ≤ M - D.first * (ρ * I) ∧
    (D.first = (M - P) / (ρ * I) ↔ TraceEigen T x D.first) ∧
    (P = M - D.first * (ρ * I) ↔ TraceEigen T x D.first) := by
  let D := S.modes hx hρ
  have hi := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
  have hc := mul_pos hρ hi
  have hP := mul_pos hρ (impulse_pos hv hp)
  have ht := D.weighted
  rw [(S.sum_rules hx hρ V hV).1, S.compliance_eq, S.single_iff] at ht
  refine ⟨hP, D.global_le, (le_div_iff₀ hc).mpr ht.1, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hc]
    calc
      _ < ρ * V := sub_lt_self _ hP
      _ = _ := by field_simp
  · linarith only [ht.1]
  · rw [eq_div_iff hc.ne']
    exact ht.2
  · rw [← ht.2]
    constructor <;> intro h <;> linarith only [h]

/-- Both upper contacts, and the convention at an empty second level. -/
theorem contacts :
    let D := S.modes hx hρ
    D.fundamental ≤ D.first * (ρ * ‖T x‖ ^ 2) ∧
    D.first * (ρ * ‖T x‖ ^ 2) ≤ ρ * ‖conv T x‖ ^ 2 ∧
    (D.fundamental = D.first * (ρ * ‖T x‖ ^ 2) ↔ TraceEigen T x D.first) ∧
    (D.first * (ρ * ‖T x‖ ^ 2) = ρ * ‖conv T x‖ ^ 2 ↔ TraceEigen T x D.first) ∧
    (D.second = ⊤ ↔ TraceEigen T x D.first) := by
  let D := S.modes hx hρ
  rw [← S.compliance_eq hx hρ, ← S.total_eq hx hρ]
  exact ⟨D.enclosure.1, D.weighted.1, D.enclosure.2.trans (S.single_iff hx hρ),
    D.weighted.2.trans (S.single_iff hx hρ), D.second_top.trans (S.single_iff hx hρ)⟩

end Steklov

private theorem integral_pos_of_pos {A : Type*} [MeasurableSpace A] {μ : Measure A}
    (hm : μ ≠ 0) {f : A → ℝ} (hi : Integrable f μ) (h : ∀ᵐ p ∂μ, 0 < f p) :
    0 < ∫ p, f p ∂μ := by
  have := ae_neBot.mpr hm
  have hnn : 0 ≤ᵐ[μ] f := h.mono fun _ hp => hp.le
  refine (integral_nonneg_of_ae hnn).lt_of_ne fun he => ?_
  obtain ⟨p, hp, hz⟩ := (h.and ((integral_eq_zero_iff_of_nonneg_ae hnn hi).mp he.symm)).exists
  exact hp.ne' hz

/-- For the test potential given by depth times horizontal coordinate,
the directional derivative is depth. This argument also works on a slit. -/
theorem depth_test {A : Type*} [MeasurableSpace A] {μ : Measure A} (hm : μ ≠ 0)
    {d : A → ℝ} (hi : Integrable d μ) (hd : ∀ᵐ p ∂μ, 0 < d p)
    {x v : E} (hv : T v = 0) (he : ⟪x, v⟫ = ∫ p, d p ∂μ) :
    0 < ‖T.ker.starProjection x‖ ^ 2 :=
  impulse_pos hv (ne_of_eq_of_ne he (integral_pos_of_pos hm hi hd).ne')

omit [CompleteSpace E] in
theorem equal_of_overlap {x y : E} {a b : ℝ} (hx : TraceEigen T x a)
    (hy : TraceEigen T y b) (h : ⟪T x, T y⟫ ≠ 0) : a = b := by
  obtain ⟨_, u, hu, eu⟩ := hx
  obtain ⟨_, v, hv, ev⟩ := hy
  apply mul_right_cancel₀ h
  rw [← hv, ← eu v, real_inner_comm, ev, hu, hv, real_inner_comm]

/-- Saturation holds for any eigenfunction, including a higher mode. -/
theorem Steklov.saturation (S : Steklov T) {x : E} {a ρ : ℝ}
    (hρ : 0 < ρ) (hx : TraceEigen T x a) :
    let D := S.modes hx.1 hρ
    D.first = a ∧ D.second = ⊤ ∧
    D.fundamental = D.total ∧ D.total = a * (ρ * ‖T x‖ ^ 2) := by
  let D := S.modes hx.1 hρ
  obtain ⟨n, hn, hfirst⟩ := D.first_active
  have he : D.first = a := hfirst.symm.trans ((S.eigen_iff hx.1 hρ a).mp hx n hn)
  have hs : D.Single := (S.single_iff hx.1 hρ).mpr (he.symm ▸ hx)
  refine ⟨he, D.second_top.mpr hs,
    (D.enclosure.2.mpr hs).trans (D.weighted.2.mpr hs), ?_⟩
  exact (D.weighted.2.mpr hs).symm.trans (congrArg₂ (· * ·) he (S.compliance_eq hx.1 hρ))

/-! ## The inverse hyperboloids -/

namespace Troesch

theorem axisymmetric (a R x y z θ : ℝ) :
    (x * Real.cos θ - y * Real.sin θ, x * Real.sin θ + y * Real.cos θ, z) ∈ tank a R ↔
    (x,y,z) ∈ tank a R := by
  have hr : (x * Real.cos θ - y * Real.sin θ) ^ 2 + (x * Real.sin θ + y * Real.cos θ) ^ 2 =
      x ^ 2 + y ^ 2 := by
    linear_combination (x ^ 2 + y ^ 2) * Real.sin_sq_add_cos_sq θ
  simp only [tank, Set.mem_ofPred_eq, wall, hr]

theorem isOpen_tank (a R : ℝ) : IsOpen (tank a R) := by
  unfold tank wall
  simp only [Set.ofPred_and]
  exact (isOpen_lt (by fun_prop) (by fun_prop)).inter
    ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop)))

theorem section_iff {a R r x y z : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hmax : a * R ≤ 1) (hr : 0 ≤ r) (hr2 : r ^ 2 = x ^ 2 + y ^ 2) :
    (x, y, z) ∈ tank a R ↔ r < R ∧ -depth a R r < z ∧ z < 0 := by
  have h0 : 0 ≤ 1 - a ^ 2 * R ^ 2 := by nlinarith [mul_pos ha hR]
  have hn : 0 ≤ 1 - a ^ 2 * (R ^ 2 - r ^ 2) := by nlinarith [sq_nonneg (a * r)]
  have hd : -depth a R r < z ↔ √(1 - a ^ 2 * (R ^ 2 - r ^ 2)) < 1 + a * z := by
    rw [depth, ← neg_div, div_lt_iff₀ ha]
    constructor <;> intro h <;> linarith
  change z < 0 ∧ 0 < 1 + a * z ∧ 1 - a ^ 2 * R ^ 2 < wall a x y z ↔ _
  rw [hd, wall, ← hr2]
  constructor
  · rintro ⟨hz, hp, hw⟩
    have hs : 1 + a * z < 1 := by linarith [mul_neg_of_pos_of_neg ha hz]
    have hlt : r ^ 2 < R ^ 2 := by
      apply lt_of_mul_lt_mul_left _ (sq_nonneg a)
      nlinarith
    exact ⟨by nlinarith, (Real.sqrt_lt hn hp.le).mpr (by linarith), hz⟩
  · rintro ⟨_, h, hz⟩
    have hp := (Real.sqrt_nonneg _).trans_lt h
    exact ⟨hz, hp, by linarith [(Real.sqrt_lt hn hp.le).mp h]⟩

theorem aspect {t : ℝ} (ht : 0 < t) (hm : t ≤ 1) :
    0 < (1 - √(1 - t ^ 2)) / t ∧ (1 - √(1 - t ^ 2)) / t ≤ 1 ∧
    ((1 - √(1 - t ^ 2)) / t = 1 ↔ t = 1) := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 - t ^ 2 by nlinarith)
  have hn := Real.sqrt_nonneg (1 - t ^ 2)
  rw [div_le_iff₀ ht, div_eq_iff ht.ne']
  refine ⟨div_pos (by nlinarith) ht, by nlinarith, ?_⟩
  constructor
  · intro h
    have h0 : t * (1 - t) = 0 := by
      rw [show √(1 - t ^ 2) = 1 - t by linarith] at hs
      nlinarith
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left ht.ne')).symm
  · rintro rfl
    norm_num

theorem depth_ratio {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    depth a R 0 / R = (1 - √(1 - (a * R) ^ 2)) / (a * R) := by
  simp [depth, mul_pow]
  field_simp

theorem nonempty {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hm : a * R ≤ 1) :
    (tank a R).Nonempty := by
  have hd := (aspect (mul_pos ha hR) hm).1
  rw [← depth_ratio ha hR, lt_div_iff₀ hR] at hd
  refine ⟨(0, 0, -depth a R 0 / 2), ?_⟩
  rw [section_iff ha hR hm (le_refl (0 : ℝ)) (by norm_num)]
  exact ⟨hR, by linarith, by linarith⟩

/-- Every prescribed positive aspect ratio at most one is attained. -/
theorem aspect_onto {s : ℝ} (hs : 0 < s) (hm : s ≤ 1) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ (1 - √(1 - t ^ 2)) / t = s := by
  have hd : 0 < 1 + s ^ 2 := by positivity
  have he : 1 - (2 * s / (1 + s ^ 2)) ^ 2 = ((1 - s ^ 2) / (1 + s ^ 2)) ^ 2 := by
    field_simp
    ring
  refine ⟨2 * s / (1 + s ^ 2), by positivity, (div_le_iff₀ hd).mpr (by nlinarith), ?_⟩
  rw [he, Real.sqrt_sq (div_nonneg (by nlinarith) hd.le)]
  field_simp
  ring

open Filter Topology in
/-- The shallow limit after rescaling the vertical coordinate. -/
theorem shallow (R r : ℝ) :
    Tendsto (fun a => depth a R r / a) (𝓝[>] (0 : ℝ)) (𝓝 ((R ^ 2 - r ^ 2) / 2)) := by
  let q := R ^ 2 - r ^ 2
  have hc : ContinuousAt (fun a : ℝ => 1 - a ^ 2 * q) 0 := by fun_prop
  have hp : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < 1 - a ^ 2 * q :=
    (hc.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 - 0 ^ 2 * q))).filter_mono
      nhdsWithin_le_nhds
  have h : ContinuousAt (fun a : ℝ => q / (1 + √(1 - a ^ 2 * q))) 0 := by
    fun_prop (disch := positivity)
  have hlim : Tendsto (fun a : ℝ => q / (1 + √(1 - a ^ 2 * q))) (𝓝[>] 0) (𝓝 (q / 2)) := by
    simpa [one_add_one_eq_two] using h.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  apply hlim.congr'
  filter_upwards [hp, self_mem_nhdsWithin] with a ha hpos
  have ha' : 0 < a := hpos
  change q / (1 + √(1 - a ^ 2 * q)) = (1 - √(1 - a ^ 2 * q)) / a / a
  field_simp
  rw [mul_comm (a ^ 2) q] at ha
  linarith [Real.sq_sqrt ha.le]

theorem cone_profile {a R r : ℝ} (ha : 0 < a) (h : a * R = 1) (hr : 0 ≤ r) :
    depth a R r = R - r := by
  have he : 1 - a ^ 2 * (R ^ 2 - r ^ 2) = (a * r) ^ 2 := by
    nlinarith [congrArg (fun x : ℝ => x ^ 2) h]
  rw [depth, he, Real.sqrt_sq (mul_nonneg ha.le hr), div_eq_iff ha.ne']
  linarith

theorem depth_antitone {a R : ℝ} (ha : 0 < a) :
    AntitoneOn (depth a R) (Set.Ici 0) := by
  intro r hr s _ hrs
  have h : r ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hr hrs _
  unfold depth
  exact div_le_div_of_nonneg_right
    (sub_le_sub_left (Real.sqrt_le_sqrt (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (sq_nonneg a)) _)) _) ha.le

private def vec (a R x y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[a * x, a * y, √(1 - a ^ 2 * R ^ 2)]

private theorem vec_sq {a R : ℝ} (hm : 0 ≤ 1 - a ^ 2 * R ^ 2) (x y : ℝ) :
    ‖vec a R x y‖ ^ 2 = 1 - a ^ 2 * (R ^ 2 - (x ^ 2 + y ^ 2)) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [vec, Fin.sum_univ_succ, Real.sq_sqrt hm]
  ring

private theorem vec_mix (a R x y X Y : ℝ) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (h : t + s = 1) :
    ‖vec a R (t * x + s * X) (t * y + s * Y)‖ ≤
      t * ‖vec a R x y‖ + s * ‖vec a R X Y‖ := by
  have e : vec a R (t * x + s * X) (t * y + s * Y) =
      t • vec a R x y + s • vec a R X Y := by
    ext i
    fin_cases i <;> simp [vec] <;> ring_nf
    linear_combination -√(1 - a ^ 2 * R ^ 2) * h
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht, abs_of_nonneg hs]

theorem depth_concave {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hm : a * R ≤ 1) :
    ConcaveOn ℝ Set.univ (depth a R) := by
  have hc : 0 ≤ 1 - a ^ 2 * R ^ 2 := by nlinarith [mul_pos ha hR]
  have eq (r : ℝ) : depth a R r = (1 - ‖vec a R r 0‖) / a := by
    have e := vec_sq hc r 0
    simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero] at e
    rw [depth, ← e, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ t s ht hs h
  have hv := vec_mix a R x 0 y 0 ht hs h
  simp only [mul_zero, add_zero] at hv
  simp only [eq, smul_eq_mul]
  field_simp
  linarith

private theorem tank_iff {a R : ℝ} (hc : 0 ≤ 1 - a ^ 2 * R ^ 2) (x y z : ℝ) :
    (x, y, z) ∈ tank a R ↔ z < 0 ∧ ‖vec a R x y‖ < 1 + a * z := by
  change z < 0 ∧ 0 < 1 + a * z ∧ 1 - a ^ 2 * R ^ 2 < wall a x y z ↔ _
  rw [wall]
  have e := vec_sq hc x y
  have hn := norm_nonneg (vec a R x y)
  constructor
  · rintro ⟨hz, hp, hw⟩
    exact ⟨hz, (sq_lt_sq₀ hn hp.le).mp (by linarith)⟩
  · rintro ⟨hz, ht⟩
    exact ⟨hz, hn.trans_lt ht, by linarith [(sq_lt_sq₀ hn (hn.trans ht.le)).mpr ht]⟩

theorem convex {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hm : a * R ≤ 1) :
    Convex ℝ (tank a R) := by
  have hc : 0 ≤ 1 - a ^ 2 * R ^ 2 := by nlinarith [mul_pos ha hR]
  rintro ⟨x,y,z⟩ hp ⟨X,Y,Z⟩ hq t s ht hs he
  obtain ⟨hz, h⟩ := (tank_iff hc _ _ _).mp hp
  obtain ⟨hZ, k⟩ := (tank_iff hc _ _ _).mp hq
  have mix {u v U V : ℝ} (hu : u < U) (hv : v < V) :
      t * u + s * v < t * U + s * V := by
    rcases ht.eq_or_lt with e | h'
    · rw [← e, show s = 1 by linarith]
      simpa
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu h') (mul_le_mul_of_nonneg_left hv.le hs)
  change (t * x + s * X, t * y + s * Y, t * z + s * Z) ∈ tank a R
  rw [tank_iff hc]
  refine ⟨by simpa using mix hz hZ, (vec_mix a R x y X Y ht hs he).trans_lt ?_⟩
  linarith [mix h k]

theorem bounded {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hm : a * R ≤ 1) :
    Bornology.IsBounded (tank a R) := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨max R (1 / a), ?_⟩
  rintro ⟨x, y, z⟩ hp
  have hz : 0 < 1 + a * z := hp.2.1
  have h := (section_iff ha hR hm (Real.sqrt_nonneg _)
    (Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y)))).mp hp
  have hxy := (Real.sqrt_lt' hR).mp h.1
  have hx : |x| ≤ R := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg y]
  have hy : |y| ≤ R := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
  have hz' : |z| ≤ 1 / a := by
    rw [abs_of_neg h.2.2, le_div_iff₀ ha]
    linarith
  simp only [Prod.norm_def, Real.norm_eq_abs]
  exact max_le (hx.trans (le_max_left _ _)) (max_le (hy.trans (le_max_left _ _))
    (hz'.trans (le_max_right _ _)))

theorem dx_phi (a u v x y z : ℝ) : dx (phi a u v) x y z = u * (1 + a * z) := by
  unfold dx phi
  convert! ((((hasDerivAt_id' x).const_mul u).add_const (v * y)).mul_const (1 + a * z)).deriv
    using 1
  ring

theorem dy_phi (a u v x y z : ℝ) : dy (phi a u v) x y z = v * (1 + a * z) := by
  unfold dy phi
  convert! ((((hasDerivAt_id' y).const_mul v).const_add (u * x)).mul_const (1 + a * z)).deriv
    using 1
  ring

theorem dz_phi (a u v x y z : ℝ) : dz (phi a u v) x y z = (u * x + v * y) * a := by
  unfold dz phi
  convert! ((((hasDerivAt_id' z).const_mul a).const_add 1).const_mul (u * x + v * y)).deriv
    using 1
  ring

theorem harmonic (a u v x y z : ℝ) : laplace (phi a u v) x y z = 0 := by
  unfold laplace
  rw [dx, dy, dz]
  simp only [dx_phi, dy_phi, dz_phi, deriv_const', add_zero]

theorem free (a u v x y : ℝ) :
    phi a u v x y 0 = u * x + v * y ∧ dz (phi a u v) x y 0 = a * phi a u v x y 0 := by
  rw [dz_phi]
  simp [phi, mul_comm]

theorem tangent (a u v x y z : ℝ) : flux (phi a u v) (wall a) x y z = 0 := by
  have hx := ((((hasDerivAt_id' x).pow 2).add_const (y ^ 2)).const_mul
    (a ^ 2)).const_sub ((1 + a * z) ^ 2)
  have hy := ((((hasDerivAt_id' y).pow 2).const_add (x ^ 2)).const_mul
    (a ^ 2)).const_sub ((1 + a * z) ^ 2)
  have hz := ((((hasDerivAt_id' z).const_mul a).const_add 1).pow 2).sub_const
    (a ^ 2 * (x ^ 2 + y ^ 2))
  rw [flux, dx_phi, dy_phi, dz_phi]
  unfold dx dy dz wall
  simp only [Pi.pow_apply] at hx hy hz
  rw [hx.deriv, hy.deriv, hz.deriv]
  norm_num
  ring

theorem half_positive {a R x y z u v : ℝ} (hp : (x,y,z) ∈ tank a R)
    (hh : 0 < u * x + v * y) : 0 < phi a u v x y z := mul_pos hh hp.2.1

omit [CompleteSpace E] in
theorem eigen {X U : E} {a u v : ℝ} (G : Green T X U a u v) (hx : T X ≠ 0) :
    TraceEigen T X a := by
  refine ⟨hx, U, G.trace, fun w => ?_⟩
  rw [G.green, G.pairing]
  simp only [tangent, harmonic, zero_mul, integral_zero, add_zero, sub_zero, dz_phi]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  ring

omit [CompleteSpace E] in
theorem OddFundamental.overlap {S : Steklov T} {X : E} {u v : ℝ}
    (K : OddFundamental S X u v) : 0 < ⟪T X, T K.Y⟫ := by
  rw [K.reflection]
  exact mul_pos (by norm_num) (integral_pos_of_pos K.nonzero K.integrable
    (K.pos.mono fun _ h => mul_pos h.1 h.2))

omit [CompleteSpace E] in
theorem OddFundamental.trace_ne {S : Steklov T} {X : E} {u v : ℝ}
    (K : OddFundamental S X u v) : T X ≠ 0 := by
  intro h
  have := K.overlap
  simp [h] at this

theorem moment_eq (R : ℝ) : moment R = π * R ^ 4 / 4 := by
  rw [moment, integral_cos_sq, integral_pow]
  norm_num
  ring

theorem cone_volume {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (h : a * R = 1) :
    vol a R = π * R ^ 3 / 3 := by
  have eq : (∫ r in (0 : ℝ)..R, r * depth a R r) = ∫ r in (0 : ℝ)..R, r * R - r ^ 2 := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hR.le]
    intro r hr
    dsimp only
    rw [cone_profile ha h hr.1]
    ring
  rw [vol, eq, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_mul_const,
    integral_id, integral_pow]
  norm_num
  ring

/-- Strictness from the volume integral, independent of a wall test. -/
theorem slack {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hm : a * R ≤ 1) :
    a * moment R < vol a R := by
  have hc : 0 ≤ 1 - a ^ 2 * R ^ 2 := by nlinarith [mul_pos ha hR]
  have hd (r : ℝ) : 2 * depth a R r - a * (R ^ 2 - r ^ 2) =
      (1 - √(1 - a ^ 2 * (R ^ 2 - r ^ 2))) ^ 2 / a := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 - a ^ 2 * (R ^ 2 - r ^ 2) by
      nlinarith [sq_nonneg (a * r)])
    unfold depth
    field_simp
    linarith
  let f := fun r : ℝ => a / 2 * (R ^ 2 * r - r ^ 3)
  have low : 2 * π * (∫ r in (0 : ℝ)..R, f r) = a * moment R := by
    unfold f
    rw [moment_eq, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable
        (by fun_prop) _ _), intervalIntegral.integral_const_mul, integral_id, integral_pow]
    norm_num
    ring
  rw [← low, vol]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hR
  · unfold f
    fun_prop
  · unfold depth
    fun_prop
  · intro r hr
    have hn : 0 ≤ 2 * depth a R r - a * (R ^ 2 - r ^ 2) := by
      rw [hd]
      positivity
    unfold f
    nlinarith [mul_nonneg hr.1.le hn]
  · obtain ⟨r, hr, hr'⟩ := exists_between hR
    refine ⟨r, ⟨hr.le, hr'.le⟩, ?_⟩
    have hlt : √(1 - a ^ 2 * (R ^ 2 - r ^ 2)) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      linarith [mul_pos (sq_pos_of_pos ha) (sub_pos.mpr ((sq_lt_sq₀ hr.le hR.le).mpr hr'))]
    have hp : 0 < 2 * depth a R r - a * (R ^ 2 - r ^ 2) := by
      rw [hd]
      exact div_pos (sq_pos_of_pos (sub_pos.mpr hlt)) ha
    unfold f
    nlinarith [mul_pos hr hp]

omit [CompleteSpace E] in
theorem trace_of_moment {R : ℝ} (hR : 0 < R) {X : E}
    (hI : ‖T X‖ ^ 2 = moment R) : T X ≠ 0 := by
  intro hz
  have hi : 0 < moment R := by rw [moment_eq]; positivity
  rw [← hI, hz] at hi
  norm_num at hi

/-- Discounted saturation and the cone fraction require no identification
of the global fundamental. -/
theorem discounted (S : Steklov T) {X U : E} {a R u v ρ : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hm : a * R ≤ 1) (hρ : 0 < ρ)
    (G : Green T X U a u v)
    (hV : ‖X‖ ^ 2 = vol a R) (hI : ‖T X‖ ^ 2 = moment R) :
    let D := S.modes (trace_of_moment hR hI) hρ
    let P := ρ * ‖T.ker.starProjection X‖ ^ 2
    D.first = a ∧ D.second = ⊤ ∧ D.fundamental = D.total ∧
    D.total = a * (ρ * moment R) ∧ 0 < P ∧ a < vol a R / moment R ∧
    (a * R = 1 → P / (ρ * vol a R) = 1 / 4 ∧
      vol a R / moment R = 4 / (3 * R) ∧ a = 1 / R) := by
  have hx := trace_of_moment hR hI
  obtain ⟨hf, ht, he, hsum⟩ := S.saturation hρ (eigen G hx)
  rw [hI] at hsum
  have hi : 0 < moment R := by rw [moment_eq]; positivity
  have hl := slack ha hR hm
  have hP : ρ * ‖T.ker.starProjection X‖ ^ 2 = ρ * (vol a R - a * moment R) := by
    rw [(S.sum_rules hx hρ _ hV).1] at hsum
    linarith only [hsum]
  refine ⟨hf, ht, he, hsum, hP.symm ▸ mul_pos hρ (sub_pos.mpr hl),
    (lt_div_iff₀ hi).mpr hl, ?_⟩
  intro hc
  have h := (eq_div_iff hR.ne').mpr hc
  rw [hP, cone_volume ha hR hc, moment_eq, h]
  have := Real.pi_pos
  refine ⟨?_, ?_, rfl⟩ <;> field_simp
  ring

/-- The positive odd fundamental supplies the remaining global identification. -/
theorem family (S : Steklov T) {X U : E} {a R u v ρ : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hm : a * R ≤ 1) (hρ : 0 < ρ)
    (G : Green T X U a u v) (K : OddFundamental S X u v)
    (hV : ‖X‖ ^ 2 = vol a R) (hI : ‖T X‖ ^ 2 = moment R) :
    let D := S.modes K.trace_ne hρ
    let P := ρ * ‖T.ker.starProjection X‖ ^ 2
    S.rate 0 = a ∧ D.first = a ∧ D.second = ⊤ ∧ D.fundamental = D.total ∧
    D.total = a * (ρ * moment R) ∧ 0 < P ∧ a < vol a R / moment R ∧
    (a * R = 1 → P / (ρ * vol a R) = 1 / 4 ∧
      vol a R / moment R = 4 / (3 * R) ∧ a = 1 / R) :=
  ⟨(equal_of_overlap (eigen G K.trace_ne) K.eig K.overlap.ne').symm,
    discounted S ha hR hm hρ G hV hI⟩

end Troesch

/-! ## Sealed compartments -/

namespace Compartments

variable {A : Type*} [MeasurableSpace A]

variable {μ : Measure A} [IsFiniteMeasure μ] {f : A → ℝ}

theorem shift (hf : MemLp f 2 μ) [NeZero μ] (b : ℝ) :
    inertia μ f b = inertia μ f (center μ f) + μ.real Set.univ * (center μ f - b) ^ 2 := by
  let c := center μ f
  have hi : Integrable (fun x => f x - c) μ :=
    (hf.integrable (by norm_num)).sub (integrable_const c)
  have hi2 : Integrable (fun x => (f x - c) ^ 2) μ :=
    (hf.sub (memLp_const c)).integrable_sq
  have hz : (∫ x, (f x - c) ∂μ) = 0 := by
    rw [integral_sub (hf.integrable (by norm_num)) (integrable_const _),
      integral_const, smul_eq_mul]
    unfold c center
    rw [mul_div_cancel₀ _ (measureReal_univ_pos (μ := μ)).ne', sub_self]
  have e : (fun x => (f x - b) ^ 2) =
      fun x => (f x - c) ^ 2 + (2 * (c - b)) * (f x - c) + (c - b) ^ 2 := by
    funext x
    ring
  have hi3 : Integrable (fun x => (f x - c) ^ 2 + (2 * (c - b)) * (f x - c)) μ :=
    hi2.add (hi.const_mul _)
  rw [inertia, e, integral_add hi3 (integrable_const _),
    integral_add hi2 (hi.const_mul _), integral_const_mul, hz, mul_zero, add_zero,
    integral_const, smul_eq_mul]
  rfl

theorem center_lt [NeZero μ] (hf : MemLp f 2 μ) {b : ℝ} (h : ∀ᵐ x ∂μ, f x < b) :
    center μ f < b := by
  have hi := hf.integrable (by norm_num)
  have hp := integral_pos_of_pos (NeZero.ne μ)
    ((integrable_const b).sub hi) (h.mono fun _ hx => sub_pos.mpr hx)
  simp only [Pi.sub_apply, integral_sub (integrable_const _) hi, integral_const, smul_eq_mul] at hp
  rw [center, div_lt_iff₀ measureReal_univ_pos, mul_comm b]
  exact sub_pos.mp hp

theorem lt_center [NeZero μ] (hf : MemLp f 2 μ) {b : ℝ} (h : ∀ᵐ x ∂μ, b < f x) :
    b < center μ f := by
  have hi := hf.integrable (by norm_num)
  have hp := integral_pos_of_pos (NeZero.ne μ)
    (hi.sub (integrable_const b)) (h.mono fun _ hx => sub_pos.mpr hx)
  simp only [Pi.sub_apply, integral_sub hi (integrable_const _), integral_const, smul_eq_mul] at hp
  rw [center, lt_div_iff₀ measureReal_univ_pos, mul_comm b]
  exact sub_pos.mp hp

variable {J : Type*} [Fintype J] (m : J → Measure A)
    [∀ j, IsFiniteMeasure (m j)] [∀ j, NeZero (m j)]

/-- For disjoint pieces the total measure is the sum of the restrictions.
A single separating bulkhead suffices for strict loss about any axis. -/
theorem parallel_axis (hf : ∀ j, MemLp f 2 (m j)) (b : ℝ)
    {i j : J} {t : ℝ} (hl : ∀ᵐ x ∂m i, f x < t) (hr : ∀ᵐ x ∂m j, t < f x) :
    localSum m f = inertia (∑ k, m k) f b -
      (∑ k, (m k).real Set.univ * (center (m k) f - b) ^ 2) ∧
    localSum m f < inertia (∑ k, m k) f b := by
  have he : inertia (∑ k, m k) f b = localSum m f +
      ∑ k, (m k).real Set.univ * (center (m k) f - b) ^ 2 := by
    unfold inertia localSum
    rw [integral_finsetSum_measure (f := fun x => (f x - b) ^ 2)
      (fun k _ => ((hf k).sub (memLp_const b)).integrable_sq),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => shift (hf k) b
  have hne := ((center_lt (hf i) hl).trans (lt_center (hf j) hr)).ne
  have hex : ∃ k, center (m k) f ≠ b := by
    by_contra! hz
    exact hne ((hz i).trans (hz j).symm)
  obtain ⟨k, hk⟩ := hex
  rw [he]
  refine ⟨(add_sub_cancel_right _ _).symm, lt_add_of_pos_right _ ?_⟩
  exact Finset.sum_pos' (fun _ _ => mul_nonneg measureReal_univ_pos.le (sq_nonneg _))
    ⟨k, Finset.mem_univ k, mul_pos measureReal_univ_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))⟩

omit [∀ j, IsFiniteMeasure (m j)] [∀ j, NeZero (m j)] in
/-- Each compartment may have its own pair of infinite-dimensional spaces
and its own spectrum. Only the density and horizontal coordinate are shared. -/
theorem spectral {ρ : ℝ} (hρ : 0 < ρ)
    {V F : J → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, InnerProductSpace ℝ (V j)]
    [∀ j, CompleteSpace (V j)] [∀ j, NormedAddCommGroup (F j)] [∀ j, InnerProductSpace ℝ (F j)]
    {L : ∀ j, V j →L[ℝ] F j} (B : ∀ j, Steklov (L j)) (X : ∀ j, V j)
    (hx : ∀ j, L j (X j) ≠ 0)
    (hi : ∀ j, ‖L j (X j)‖ ^ 2 = inertia (m j) f (center (m j) f)) :
    let D := fun j => (B j).modes (hx j) hρ
    (∑ j, ∑' n, (D j).mass n / (D j).rate n) = ρ * localSum m f ∧
    (∑ j, (D j).fundamental / (D j).first) ≤ ρ * localSum m f := by
  let D := fun j => (B j).modes (hx j) hρ
  have hc : (∑ j, (D j).compliance) = ρ * localSum m f := by
    rw [localSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact ((B j).compliance_eq (hx j) hρ).trans (congrArg (ρ * ·) (hi j))
  refine ⟨hc, le_trans ?_ hc.le⟩
  apply Finset.sum_le_sum
  intro j _
  rw [div_le_iff₀ (D j).first_pos, mul_comm]
  exact (D j).enclosure.1

theorem rectangle (w l : ℝ) : rect w l = l * w ^ 3 / 12 := by
  rw [rect, integral_pow]
  norm_num
  ring

theorem strips (w l : ℝ) (N : ℕ) (hN : 0 < N) :
    rect (w / N) l = rect w l / (N : ℝ) ^ 3 ∧
    ∑ _ : Fin N, rect (w / N) l = rect w l / (N : ℝ) ^ 2 := by
  rw [rectangle, rectangle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  constructor <;> field_simp

theorem semicircles {R : ℝ} (hr : 0 < R) :
    halfArea R = π * R ^ 2 / 2 ∧
    rightFirst R / halfArea R = 4 * R / (3 * π) ∧
    leftFirst R / halfArea R = -(4 * R / (3 * π)) := by
  rw [halfArea, rightFirst, leftFirst, integral_id, integral_cos, integral_pow, integral_cos,
    show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_neg, Real.sin_pi_div_two]
  have := Real.pi_pos
  norm_num
  refine ⟨by ring, ?_, ?_⟩ <;> field_simp <;> ring

/-- Parallel-axis loss for the two semicircles. -/
theorem bisected_disk {R : ℝ} (hr : 0 < R) :
    (Troesch.moment R - (halfArea R * (rightFirst R / halfArea R) ^ 2 +
      halfArea R * (leftFirst R / halfArea R) ^ 2)) / Troesch.moment R =
      1 - 64 / (9 * π ^ 2) := by
  obtain ⟨ha, hp, hn⟩ := semicircles hr
  rw [hp, hn, ha, Troesch.moment_eq]
  have := Real.pi_pos
  field_simp
  ring

theorem rounded_ratio :
    0.279485 < 1 - 64 / (9 * π ^ 2) ∧ 1 - 64 / (9 * π ^ 2) < 0.279495 := by
  have hp : 0 < 9 * π ^ 2 := by positivity
  have h1 := (sq_lt_sq₀ (by norm_num) Real.pi_pos.le).mpr Real.pi_gt_d6
  have h2 := (sq_lt_sq₀ Real.pi_pos.le (by norm_num)).mpr Real.pi_lt_d6
  rw [lt_sub_comm, div_lt_iff₀ hp, sub_lt_comm, lt_div_iff₀ hp]
  constructor <;> linarith

end Compartments

/-! ## A diagonal trace with an impulsive direction

The surface is real ℓ². Dividing coordinate n by n + 1 produces rates
(n + 1)². The extra scalar coordinate is invisible to the trace.
-/
namespace Model

theorem bound (x : Surface) (n : ℕ) : ‖x n / (n + 1 : ℝ)‖ ≤ ‖x n‖ := by
  rw [norm_div, Real.norm_eq_abs (n + 1 : ℝ), abs_of_pos (by positivity)]
  exact div_le_self (norm_nonneg _) (by simp)

def diagonal : Surface →ₗ[ℝ] Surface where
  toFun x := ⟨fun n => x n / (n + 1 : ℝ), x.memℓp.mono' (bound x)⟩
  map_add' x y := by
    ext n
    change (x n + y n) / (n + 1 : ℝ) = x n / _ + y n / _
    rw [add_div]
  map_smul' c x := by
    ext n
    change (c * x n) / (n + 1 : ℝ) = c * (x n / _)
    rw [mul_div_assoc]

def traceMap : Energy →L[ℝ] Surface :=
  (diagonal.mkContinuous 1 (fun x => by
    rw [one_mul]
    exact lp.norm_mono (by norm_num) (bound x))).comp (WithLp.sndL 2 ℝ ℝ Surface)

theorem coord (x : Energy) (n : ℕ) : traceMap x n = x.ofLp.2 n / (n + 1 : ℝ) := rfl

def basis : HilbertBasis ℕ ℝ Surface :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)

theorem basis_apply (n : ℕ) : basis n = lp.single 2 n 1 := by
  exact (basis.repr_symm_single n).symm

theorem read (n : ℕ) (x : Surface) : ⟪basis n, x⟫ = x n :=
  (basis.repr_apply_apply x n).symm

def system : Steklov traceMap where
  rate n := (n + 1 : ℝ) ^ 2
  pos n := by positivity
  mono := by intro n k h; dsimp only; gcongr
  basis := basis
  lift n := WithLp.toLp 2 (0, (n + 1 : ℝ) • basis n)
  boundary n := by
    ext k
    rw [coord]
    change ((n + 1 : ℝ) * basis n k) / (k + 1 : ℝ) = basis n k
    by_cases h : k = n
    · subst k
      field_simp
    rw [basis_apply, lp.single_apply_ne _ _ _ h]
    ring
  weak n v := by
    rw [WithLp.prod_inner_apply]
    change ⟪(0 : ℝ), v.ofLp.1⟫ + ⟪(n + 1 : ℝ) • basis n, v.ofLp.2⟫ = _
    rw [inner_zero_left, zero_add, real_inner_smul_left, read, read, coord]
    field_simp

def input (y : Surface) : Energy := WithLp.toLp 2 (1, y)

theorem trace_ne {y : Surface} (hy : y 0 ≠ 0) : traceMap (input y) ≠ 0 := by
  intro h
  have h0 := congrArg (fun z : Surface => z 0) h
  change y 0 / (↑(0 : ℕ) + 1 : ℝ) = 0 at h0
  exact hy (by simpa using h0)

def data {y : Surface} (hy : y 0 ≠ 0) := system.modes (trace_ne hy) one_pos

theorem rate {y : Surface} (hy : y 0 ≠ 0) (n : ℕ) :
    (data hy).rate n = (n + 1 : ℝ) ^ 2 := rfl

theorem mass {y : Surface} (hy : y 0 ≠ 0) (n : ℕ) : (data hy).mass n = y n ^ 2 := by
  change 1 * (n + 1 : ℝ) ^ 2 * ⟪basis n, traceMap (input y)⟫ ^ 2 = _
  rw [read, coord]
  change 1 * (n + 1 : ℝ) ^ 2 * (y n / (n + 1 : ℝ)) ^ 2 = _
  field_simp

theorem first {y : Surface} (hy : y 0 ≠ 0) : (data hy).first = 1 := by
  have e := ((data hy).global_eq_iff.mpr
    ⟨0, by rw [mass]; exact sq_pos_of_ne_zero hy, rfl⟩).symm
  simpa [rate] using e

theorem second {y : Surface} (hy : y 0 ≠ 0) (hy' : y 1 ≠ 0) :
    (data hy).second = ↑(4 : ℝ) := by
  classical
  have h1 : (data hy).higher 1 :=
    ⟨by rw [mass]; exact sq_pos_of_ne_zero hy', by norm_num [first, rate]⟩
  have h4 : (data hy).rate 1 = 4 := by norm_num [rate]
  have he : ∃ n, (data hy).higher n := ⟨1, h1⟩
  unfold Modes.second
  rw [dite_eq_left he]
  congr 1
  apply le_antisymm
  · exact ((data hy).ordered (Nat.find_min' he h1)).trans_eq h4
  · apply h4.symm.trans_le
    apply (data hy).ordered
    apply Nat.one_le_iff_ne_zero.mpr
    intro hz
    have h := (Nat.find_spec he).2
    norm_num [hz, rate, first] at h

theorem positive_impulse (y : Surface) :
    0 < ‖traceMap.ker.starProjection (input y)‖ ^ 2 := by
  let v := input 0
  apply impulse_pos (v := v)
  · ext n
    rw [coord]
    change (0 : ℝ) / _ = 0
    rw [zero_div]
  · rw [WithLp.prod_inner_apply]
    change ⟪(1 : ℝ), (1 : ℝ)⟫ + ⟪y, (0 : Surface)⟫ ≠ 0
    simp

theorem unit_zero : basis 0 0 ≠ 0 := by simp [basis_apply]

/-- One active level with an infinite spectrum and a genuine discount. -/
theorem single_example :
    let D := data unit_zero
    D.second = ⊤ ∧ D.fundamental = D.total ∧
    TraceEigen traceMap (input (basis 0)) 1 ∧
    0 < ‖traceMap.ker.starProjection (input (basis 0))‖ ^ 2 := by
  let D := data unit_zero
  have hs : D.Single := by
    intro n hn
    by_cases h : n = 0
    · subst n
      norm_num [D, first, rate]
    · rw [mass, basis_apply, lp.single_apply_ne _ _ _ h] at hn
      norm_num at hn
  have eig := (system.single_iff (trace_ne unit_zero) one_pos).mp hs
  rw [show (system.modes (trace_ne unit_zero) one_pos).first = 1 from first unit_zero] at eig
  exact ⟨D.second_top.mpr hs, (D.enclosure.2.mpr hs).trans (D.weighted.2.mpr hs),
    eig, positive_impulse _⟩

def pair : Surface := basis 0 + basis 1

theorem pair_zero : pair 0 ≠ 0 := by simp [pair, basis_apply]
theorem pair_one : pair 1 ≠ 0 := by simp [pair, basis_apply]

/-- Two distinct levels give equality in the lower enclosure only. -/
theorem pair_example :
    let D := data pair_zero
    D.second = ↑(4 : ℝ) ∧ D.fundamental < D.first * D.compliance ∧
    D.first * D.compliance < D.total ∧
    D.first * (4 * D.compliance - D.total) / (4 - D.first) = D.fundamental := by
  let D := data pair_zero
  have hb := second pair_zero pair_one
  have hn : ¬D.Single := fun h => WithTop.coe_ne_top (hb.symm.trans (D.second_top.mpr h))
  refine ⟨hb, D.enclosure.1.lt_of_ne (mt D.enclosure.2.mp hn),
    D.weighted.1.lt_of_ne (mt D.weighted.2.mp hn), (D.lower hb).2.mpr ?_⟩
  intro n h
  have h0 : n ≠ 0 := by intro he; norm_num [he, D, rate] at h
  have h1 : n ≠ 1 := by intro he; norm_num [he, D, rate] at h
  rw [mass]
  change (basis 0 n + basis 1 n) ^ 2 = 0
  rw [basis_apply, basis_apply, lp.single_apply_ne _ _ _ h0, lp.single_apply_ne _ _ _ h1]
  norm_num

def geometric : Surface := by
  refine ⟨fun n => (1 / 2 : ℝ) ^ n, ?_⟩
  apply Memℓp.of_exponent_ge (q := 1) _ (by norm_num)
  apply memℓp_gen
  simpa [Real.norm_eq_abs, abs_of_nonneg] using
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))

theorem geometric_ne (n : ℕ) : geometric n ≠ 0 := by
  change (1 / 2 : ℝ) ^ n ≠ 0
  positivity

/-- Infinitely many positive terms. The third level witnesses strictness. -/
theorem infinite_example :
    let D := data (geometric_ne 0)
    (∀ n, 0 < D.mass n) ∧ D.second = ↑(4 : ℝ) ∧
    D.first * (4 * D.compliance - D.total) / (4 - D.first) < D.fundamental ∧
    D.fundamental < D.first * D.compliance ∧ D.first * D.compliance < D.total := by
  let D := data (geometric_ne 0)
  have hm (n : ℕ) : 0 < D.mass n := by rw [mass]; exact sq_pos_of_ne_zero (geometric_ne n)
  have hb := second (geometric_ne 0) (geometric_ne 1)
  have hn : ¬D.Single := fun h => WithTop.coe_ne_top (hb.symm.trans (D.second_top.mpr h))
  refine ⟨hm, hb, (D.lower hb).1.lt_of_ne ?_, D.enclosure.1.lt_of_ne (mt D.enclosure.2.mp hn),
    D.weighted.1.lt_of_ne (mt D.weighted.2.mp hn)⟩
  intro he
  exact (hm 2).ne' ((D.lower hb).2.mp he 2 (by norm_num [D, rate]))

/-- A dark global fundamental. Exciting only mode one gives an active
frequency strictly above the global minimum. -/
theorem dark_example :
    ∃ D : Modes, D.rate 0 = 1 ∧ D.first = 4 ∧ D.second = ⊤ ∧
      TraceEigen traceMap (input (basis 1)) 4 ∧
      D.fundamental = D.total ∧ 0 < ‖traceMap.ker.starProjection (input (basis 1))‖ ^ 2 := by
  have hx : traceMap (input (basis 1)) ≠ 0 := by
    intro h
    have h1 := congrArg (fun z : Surface => z 1) h
    change basis 1 1 / (↑(1 : ℕ) + 1 : ℝ) = 0 at h1
    norm_num [basis_apply] at h1
  let D := system.modes hx one_pos
  have he (n : ℕ) (hn : 0 < D.mass n) : system.rate n = 4 := by
    have h : ⟪basis n, traceMap (input (basis 1))⟫ ≠ 0 := (system.active one_pos n).mp hn
    rw [read, coord] at h
    change basis 1 n / (n + 1 : ℝ) ≠ 0 at h
    by_cases e : n = 1
    · change (n + 1 : ℝ) ^ 2 = 4
      norm_num [e]
    · rw [basis_apply, lp.single_apply_ne _ _ _ e, zero_div] at h
      exact absurd rfl h
  obtain ⟨k, hk, ek⟩ := D.first_active
  have hf : D.first = 4 := ek.symm.trans (he k hk)
  have hs : D.Single := fun n hn => (he n hn).trans hf.symm
  refine ⟨D, ?_, hf, D.second_top.mpr hs, (system.eigen_iff hx one_pos _).mpr he,
    (D.enclosure.2.mpr hs).trans (D.weighted.2.mpr hs), positive_impulse _⟩
  change (↑(0 : ℕ) + 1 : ℝ) ^ 2 = 1
  norm_num

end Model

end Sloshing.Modal
