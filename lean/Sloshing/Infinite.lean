-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Sloshing.Vehicle
public import Sloshing.Galerkin

public import Sloshing.Definitions

@[expose] public section
noncomputable section
namespace Sloshing.Infinite

/-! # The real modal pencil and its finite sections. -/

open Sloshing.Vehicle Sloshing.Galerkin Matrix Filter Topology Finset

variable {I : Type} {x : ℕ → ℝ} {n k r : ℕ}

section Domains

variable {u v w : ℕ → ℝ}

theorem Weighted.cross (hu : Weighted w u) (hv : Weighted w v) :
    Summable fun i => w i * u i * v i := by
  apply (Summable.add hu hv).of_norm_bounded
  intro i
  simp only [Real.norm_eq_abs, abs_mul, ← mul_add]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← abs_mul, abs_le]
  constructor <;> nlinarith [sq_nonneg (u i + v i), sq_nonneg (u i - v i),
    sq_nonneg (u i), sq_nonneg (v i)]

theorem Weighted.add (hu : Weighted w u) (hv : Weighted w v) : Weighted w (u + v) := by
  apply ((Summable.add hu hv).mul_left 2).of_nonneg_of_le
  · exact fun i => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  intro i
  simp only [Pi.add_apply, ← mul_add, mul_left_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u i - v i)]) (abs_nonneg _)

theorem Weighted.smul (hu : Weighted w u) (a : ℝ) : Weighted w (a • u) := by
  apply (Summable.mul_left (a^2) hu).congr
  intro i
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  ring

@[simp] theorem weighted_one : Weighted 1 u ↔ Sq u := by simp [Weighted, Sq]

theorem Sq.add (hu : Sq u) (hv : Sq v) : Sq (u + v) :=
  weighted_one.mp ((weighted_one.mpr hu).add (weighted_one.mpr hv))

theorem Sq.smul (hu : Sq u) (a : ℝ) : Sq (a • u) :=
  weighted_one.mp ((weighted_one.mpr hu).smul a)

theorem Sq.cross (hu : Sq u) (hv : Sq v) : Summable (fun i => u i * v i) := by
  simpa using (weighted_one.mpr hu).cross (weighted_one.mpr hv)

/-- X and the form domain in real modal coordinates. -/
def space (I : Type) (x : ℕ → ℝ) : Submodule ℝ (State I) where
  carrier := {p | Sq p.2 ∧ Weighted x p.2}
  zero_mem' := by simp [Sq, Weighted]
  add_mem' := fun hp hq => ⟨Sq.add hp.1 hq.1, Weighted.add hp.2 hq.2⟩
  smul_mem' := fun a _ hp => ⟨Sq.smul hp.1 a, Weighted.smul hp.2 a⟩

theorem OperatorDom.form {p : State I} (hp : OperatorDom x p) : p ∈ space I x := by
  refine ⟨hp.1, ?_⟩
  apply (Sq.cross hp.2 hp.1).norm.congr
  intro i
  rw [Real.norm_eq_abs, mul_assoc, ← sq, abs_mul, abs_of_nonneg (sq_nonneg (p.2 i))]

theorem finite_mem {p : State I} (hn : ∀ i ≥ n, p.2 i = 0) : p ∈ space I x := by
  constructor
  · exact summable_of_ne_finset_zero (s := range n) fun i hi => by
      simp [hn i (le_of_not_gt (mt mem_range.mpr hi))]
  · exact summable_of_ne_finset_zero (s := range n) fun i hi => by
      simp [hn i (le_of_not_gt (mt mem_range.mpr hi))]

variable [Fintype I] {b : ℕ → I → ℝ}

theorem RowsSq.eval (hb : RowsSq b) (q : I → ℝ) : Sq (fun i => b i ⬝ᵥ q) := by
  have hs : Summable (fun i => ∑ j, (b i j)^2) := summable_sum fun j _ => hb j
  apply (hs.mul_right (∑ j, (q j)^2)).of_nonneg_of_le (fun _ => sq_nonneg _)
  exact fun i => sum_mul_sq_le_sq_mul_sq univ (b i) q

theorem RowsSq.velocity (hb : RowsSq b) (p : space I x) :
    Sq (Infinite.velocity b p.val) := Sq.add (hb.eval _) p.property.1

end Domains

variable [Fintype I] {A R : Square I} {b : ℕ → I → ℝ}

def stiffPair (R : Square I) (x : ℕ → ℝ) (p q : State I) : ℝ :=
  p.1 ⬝ᵥ R *ᵥ q.1 + ∑' i, x i * p.2 i * q.2 i

section Approximation

def sample (n : ℕ) : space I x →ₗ[ℝ] Coord I n where
  toFun p := Sum.elim p.val.1 (cut p.val.2 n)
  map_add' p q := by ext j; cases j <;> rfl
  map_smul' a p := by ext j; cases j <;> rfl

def lift (x : ℕ → ℝ) (n : ℕ) : Coord I n →ₗ[ℝ] space I x where
  toFun v := ⟨(v ∘ Sum.inl, fun i => if h : i < n then v (.inr ⟨i,h⟩) else 0),
    finite_mem (n := n) (fun i hi => by simp [hi.not_gt])⟩
  map_add' u v := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i
      by_cases h : i < n <;> simp [h]
  map_smul' a u := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i
      by_cases h : i < n <;> simp [h]

omit [Fintype I] in
theorem sample_lift (v : Coord I n) : sample n (lift x n v) = v := by
  ext j
  cases j with
  | inl => rfl
  | inr i => simp [sample, lift, cut, i.isLt]

omit [Fintype I] in
private theorem finite_cross {a c : ℕ → ℝ} (h : Summable (fun i => a i * c i)) :
    Tendsto (fun n => ∑ i : Fin n, a i * c i) atTop (𝓝 (∑' i, a i * c i)) := by
  simpa only [← Fin.sum_univ_eq_sum_range] using h.hasSum.tendsto_sum_nat

theorem mass_limit (hb : RowsSq b) (p q : space I x) :
    Tendsto (fun n => sample n p ⬝ᵥ mass A (rows b n) *ᵥ sample n q) atTop
      (𝓝 (massPair A b p.val q.val)) := by
  have h := (finite_cross (Sq.cross (hb.velocity p) (hb.velocity q))).const_add
    (p.val.1 ⬝ᵥ A *ᵥ q.val.1)
  refine h.congr' (Eventually.of_forall fun n => ?_)
  let B := rows b n
  change _ = Sum.elim p.val.1 (cut p.val.2 n) ⬝ᵥ
    (fromBlocks (A + Bᵀ * B) Bᵀ B 1) *ᵥ Sum.elim q.val.1 (cut q.val.2 n)
  rw [fromBlocks_mulVec, add_mulVec, one_mulVec, ← mulVec_mulVec,
    sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_add, dotProduct_add,
    dotProduct_mulVec _ Bᵀ, vecMul_transpose, dotProduct_mulVec _ Bᵀ, vecMul_transpose,
    add_assoc, add_assoc]
  congr 1
  simp only [dotProduct, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change (_ + _) * (_ + _) = (b i ⬝ᵥ p.val.1) * (b i ⬝ᵥ q.val.1) +
    ((b i ⬝ᵥ p.val.1) * q.val.2 i +
      (p.val.2 i * (b i ⬝ᵥ q.val.1) + p.val.2 i * q.val.2 i))
  ring

theorem stiff_limit (p q : space I x) :
    Tendsto (fun n => sample n p ⬝ᵥ stiffness R (cut x n) *ᵥ sample n q) atTop
      (𝓝 (stiffPair R x p.val q.val)) := by
  have h := (finite_cross (Weighted.cross p.property.2 q.property.2)).const_add
    (p.val.1 ⬝ᵥ R *ᵥ q.val.1)
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change _ = Sum.elim p.val.1 (cut p.val.2 n) ⬝ᵥ
    (stiffness R (cut x n)) *ᵥ Sum.elim q.val.1 (cut q.val.2 n)
  rw [stiffness, fromBlocks_mulVec, zero_mulVec, zero_mulVec, zero_add, add_zero,
    sumElim_dotProduct_sumElim]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [mulVec_diagonal]
  simp only [cut, Function.comp_apply, Sum.elim_inr]
  ring

end Approximation

section Limits

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Bundle the limit of bilinear forms. This also proves linearity of all
the series on their correct domain. -/
def limitForm (B : ℕ → LinearMap.BilinForm ℝ E) (P : E → E → ℝ)
    (h : ∀ p q, Tendsto (fun n => B n p q) atTop (𝓝 (P p q))) :
    LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ P
    (fun p q v => tendsto_nhds_unique (h (p+q) v) (by
      simpa using (h p v).add (h q v)))
    (fun a p v => tendsto_nhds_unique (h (a • p) v) (by
      simpa using (h p v).const_mul a))
    (fun p u v => tendsto_nhds_unique (h p (u+v)) (by
      simpa using (h p u).add (h p v)))
    (fun a p v => tendsto_nhds_unique (h p (a • v)) (by
      simpa using (h p v).const_mul a))

def sectionForm (M : Square (I ⊕ Fin n)) : LinearMap.BilinForm ℝ (space I x) :=
  LinearMap.mk₂ ℝ (fun p q => sample n p ⬝ᵥ M *ᵥ sample n q)
    (by intros; simp [add_dotProduct])
    (by intros; simp [smul_dotProduct])
    (by intros; simp [mulVec_add, dotProduct_add])
    (by intros; simp [mulVec_smul, dotProduct_smul])

def Mform (A : Square I) (hb : RowsSq b) (x : ℕ → ℝ) : LinearMap.BilinForm ℝ (space I x) :=
  limitForm (fun n => sectionForm (mass A (rows b n)))
    (fun p q => massPair A b p.val q.val) (mass_limit hb)

def Kform (R : Square I) (x : ℕ → ℝ) : LinearMap.BilinForm ℝ (space I x) :=
  limitForm (fun n => sectionForm (stiffness R (cut x n)))
    (fun p q => stiffPair R x p.val q.val) stiff_limit

omit [Fintype I] in
private theorem expand (B : LinearMap.BilinForm ℝ E) (F : (Fin k → ℝ) →ₗ[ℝ] E)
    (u : Fin k → ℝ) :
    B (F u) (F u) = ∑ i, ∑ j, u i * (u j * B (F (fun a => if i = a then 1 else 0))
      (F (fun a => if j = a then 1 else 0))) := by
  conv_lhs => rw [pi_eq_sum_univ u]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

omit [Fintype I] in
/-- Pointwise convergence of bilinear forms suffices for moving directions
on any fixed finite-dimensional trial space. -/
private theorem moving (B : ℕ → LinearMap.BilinForm ℝ E) (P : LinearMap.BilinForm ℝ E)
    (h : ∀ p q, Tendsto (fun n => B n p q) atTop (𝓝 (P p q)))
    (F : (Fin k → ℝ) →ₗ[ℝ] E) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {u : ℕ → Fin k → ℝ} {v : Fin k → ℝ} (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => B (φ n) (F (u n)) (F (u n))) atTop (𝓝 (P (F v) (F v))) := by
  simp only [expand]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact (tendsto_pi_nhds.mp hu i).mul ((tendsto_pi_nhds.mp hu j).mul ((h _ _).comp hφ))

omit [Fintype I] in
private theorem uniform_strict (B : ℕ → LinearMap.BilinForm ℝ E) (P : LinearMap.BilinForm ℝ E)
    (h : ∀ p q, Tendsto (fun n => B n p q) atTop (𝓝 (P p q)))
    (F : (Fin k → ℝ) →ₗ[ℝ] E) (hF : ∀ u, u ≠ 0 → P (F u) (F u) < 0) (m : ℕ) :
    ∃ n ≥ m, ∀ u, u ≠ 0 → B n (F u) (F u) < 0 := by
  by_contra! hbad
  choose u hne hge using fun n => hbad (n + m) (Nat.le_add_left m n)
  let w := fun n => ‖u n‖⁻¹ • u n
  have hw (n : ℕ) : w n ∈ Metric.sphere (0 : Fin k → ℝ) 1 := by
    unfold w
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne n))]
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_sphere _ _).tendsto_subseq hw
  have hv' : v ≠ 0 := by rintro rfl; simp at hv
  apply (hF v hv').not_ge
  have hm : Tendsto (fun n => φ n + m) atTop atTop :=
    (tendsto_add_atTop_nat m).comp hφ.tendsto_atTop
  apply ge_of_tendsto' (moving B P h F hm hlim)
  intro n
  simp only [Function.comp_apply, w, map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc,
    ← sq]
  exact mul_nonneg (sq_nonneg _) (hge (φ n))

end Limits

section Rayleigh

theorem mass_pos (hb : RowsSq b) (ha : A.PosDef) {p : space I x} (hp : p ≠ 0) :
    0 < Mform A hb x p p := by
  change 0 < p.val.1 ⬝ᵥ A *ᵥ p.val.1 + ∑' i, velocity b p.val i * velocity b p.val i
  by_cases h : p.val.1 = 0
  · have hn : p.val.2 ≠ 0 := fun he => hp (Subtype.ext (Prod.ext h he))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    have hv : velocity b p.val i ≠ 0 := by simpa [velocity, h] using hi
    rw [h, zero_dotProduct, zero_add]
    exact lt_of_lt_of_le (mul_self_pos.mpr hv)
      ((Sq.cross (hb.velocity p) (hb.velocity p)).le_tsum i (fun _ _ => mul_self_nonneg _))
  · exact add_pos_of_pos_of_nonneg (by simpa using ha.dotProduct_mulVec_pos h)
      (tsum_nonneg fun _ => mul_self_nonneg _)

theorem mass_nonneg (hb : RowsSq b) (ha : A.PosDef) (p : space I x) :
    0 ≤ Mform A hb x p p := by
  by_cases h : p = 0
  · simp [h]
  · exact (mass_pos hb ha h).le

theorem stiff_nonneg (hr : R.PosSemidef) (hx : ∀ i, 0 < x i) (p : space I x) :
    0 ≤ Kform R x p p := by
  apply add_nonneg (show 0 ≤ p.val.1 ⬝ᵥ R *ᵥ p.val.1 by
    simpa using hr.dotProduct_mulVec_nonneg p.val.1)
  exact tsum_nonneg fun i => by rw [mul_assoc]; exact mul_nonneg (hx i).le (mul_self_nonneg _)

/-- A zero-padded displacement retains the tail of the rigid kinetic energy. -/
theorem lift_mass (hb : RowsSq b) (v : Coord I n) :
    energy (mass A (rows b n)) v ≤ Mform A hb x (lift x n v) (lift x n v) := by
  let p := lift x n v
  rw [mass_energy]
  apply add_le_add le_rfl
  have he := (Sq.cross (hb.velocity p) (hb.velocity p)).sum_le_tsum (range n)
    (fun _ _ => mul_self_nonneg _)
  refine le_trans (le_of_eq ?_) he
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp [p, velocity, lift, i.isLt, sq]

theorem lift_stiff (v : Coord I n) :
    energy (stiffness R (cut x n)) v = Kform R x (lift x n v) (lift x n v) := by
  rw [stiffness_energy]
  let p := lift x n v
  change _ = _ + ∑' i, x i * p.val.2 i * p.val.2 i
  rw [tsum_eq_sum (s := range n) (fun i hi => by
    simp [p, lift, show ¬ i < n from mt mem_range.mpr hi]), ← Fin.sum_univ_eq_sum_range]
  congr 1
  apply sum_congr rfl
  intro i _
  simp [p, lift, i.isLt, sq, mul_assoc]

/-- A (k+1)-dimensional strict Rayleigh test on the entire form domain.
Positive mass makes the strict inequality imply injectivity. -/
def Below (A R : Square I) (hb : RowsSq b) (x : ℕ → ℝ) (k : ℕ) (t : ℝ) : Prop :=
  ∃ F : (Fin (k+1) → ℝ) →ₗ[ℝ] space I x, ∀ u, u ≠ 0 →
    Kform R x (F u) (F u) < t * Mform A hb x (F u) (F u)

/-- One common cutoff works for all directions, arbitrarily far out. -/
theorem truncate_strict (hb : RowsSq b) {t : ℝ}
    (F : (Fin k → ℝ) →ₗ[ℝ] space I x)
    (hF : ∀ u, u ≠ 0 → Kform R x (F u) (F u) < t * Mform A hb x (F u) (F u)) (m : ℕ) :
    ∃ n ≥ m, ∀ u, u ≠ 0 → energy (stiffness R (cut x n)) (sample n (F u)) <
      t * energy (mass A (rows b n)) (sample n (F u)) := by
  let B : ℕ → LinearMap.BilinForm ℝ (space I x) := fun n =>
    sectionForm (stiffness R (cut x n)) - t • sectionForm (mass A (rows b n))
  obtain ⟨n, hn, h⟩ := uniform_strict B (Kform R x - t • Mform A hb x)
    (fun p q => (stiff_limit p q).sub ((mass_limit hb p q).const_mul t))
    F (fun u hu => sub_neg.mpr (hF u hu)) m
  exact ⟨n, hn, fun u hu => sub_neg.mp (h u hu)⟩

/-- No spectral input is used in the variational characterization. -/
theorem endpoint_rayleigh (f : ∀ n, Model A R b x r n) (hb : RowsSq b) (k : ℕ) (t : ℝ) :
    endpoint f k < t ↔ Below A R hb x k t := by
  constructor
  · intro he
    have ht := (show 0 ≤ endpoint f k from
      ge_of_tendsto' (endpoint_limit f k) (fun n => (f n).nonneg k)).trans he.le
    obtain ⟨n, _, F, hF⟩ := (endpoint_lt_iff f k t).mp he
    refine ⟨(lift x n).comp F, fun u hu => ?_⟩
    rw [LinearMap.comp_apply, ← lift_stiff]
    exact (hF u hu).trans_le (mul_le_mul_of_nonneg_left (lift_mass hb _) ht)
  · rintro ⟨F, hF⟩
    obtain ⟨n, hn, h⟩ := truncate_strict hb F hF (k+1)
    exact (endpoint_lt_iff f k t).mpr ⟨n, by omega, (sample n).comp F, h⟩

end Rayleigh

section Pencil

/-- A passive row gives an exact mode of the infinite coupled equations,
with the vehicle stationary. -/
theorem passive (A R : Square I) (b : ℕ → I → ℝ) (x : ℕ → ℝ)
    (n : ℕ) (hb : b n = 0) :
    ∃ q : State I, q ≠ 0 ∧ q.1 = 0 ∧ q.2 n = 1 ∧ Pencil A R b x (x n) q := by
  let q : State I := (0, fun i => if i = n then 1 else 0)
  have hm : rigidMass A b q = 0 := by
    ext j
    have hs (i : ℕ) : b i j * velocity b q i = 0 := by
      by_cases he : i = n
      · simp [he, hb]
      simp [velocity, q, he]
    simp [rigidMass, hs, q, Matrix.mulVec_zero]
  refine ⟨q, ?_, rfl, by simp [q], ⟨?_,?_⟩, ?_, ?_⟩
  · intro he
    have h := congrArg (fun z : State I => z.2 n) he
    simp [q] at h
  · exact summable_of_ne_finset_zero (s := {n}) fun i hi => by
      simp [q, show i ≠ n by simpa using hi]
  · exact summable_of_ne_finset_zero (s := {n}) fun i hi => by
      simp [q, show i ≠ n by simpa using hi]
  · rw [hm]
    simp [q]
  · intro i
    by_cases hi : i = n <;> simp [velocity, q, hi]

def Weak (A R : Square I) (hb : RowsSq b) (x : ℕ → ℝ) (z : ℝ) (q : space I x) : Prop :=
  ∀ p, Kform R x p q = z * Mform A hb x p q

theorem mass_action (hb : RowsSq b) (p q : space I x) :
    Mform A hb x p q = p.val.1 ⬝ᵥ rigidMass A b q.val +
      ∑' i, p.val.2 i * velocity b q.val i := by
  let v := velocity b q.val
  have h₁ := Sq.cross (hb.eval p.val.1) (hb.velocity q)
  have h₂ := Sq.cross p.property.1 (hb.velocity q)
  change p.val.1 ⬝ᵥ A *ᵥ q.val.1 + ∑' i, (b i ⬝ᵥ p.val.1 + p.val.2 i) * v i = _
  simp_rw [add_mul]
  rw [Summable.tsum_add h₁ h₂, ← add_assoc]
  congr 1
  change _ = p.val.1 ⬝ᵥ (A *ᵥ q.val.1 + fun j => ∑' i, b i j * v i)
  rw [dotProduct_add]
  congr 1
  have hs (j : I) : Summable (fun i => p.val.1 j * (b i j * v i)) :=
    (Sq.cross (hb j) (hb.velocity q)).mul_left _
  rw [← show ∑' i, ∑ j, p.val.1 j * (b i j * v i) =
      p.val.1 ⬝ᵥ (fun j => ∑' i, b i j * v i) by
    rw [Summable.tsum_finsetSum (fun j _ => hs j)]
    simp [dotProduct, tsum_mul_left]]
  apply tsum_congr
  intro i
  rw [dotProduct, Finset.sum_mul]
  exact sum_congr rfl fun j _ => by dsimp [v]; ring

theorem weak_iff (hb : RowsSq b) (q : space I x) (z : ℝ) :
    Weak A R hb x z q ↔ Pencil A R b x z q.val := by
  classical
  constructor
  · intro h
    have hm (i : ℕ) : x i * q.val.2 i = z * velocity b q.val i := by
      let p : space I x := ⟨(0, Pi.single i 1), finite_mem (n := i+1) fun j hj => by
        simp [Pi.single_eq_of_ne (show j ≠ i by omega)]⟩
      have he := h p
      rw [mass_action] at he
      change stiffPair R x p.val q.val = _ at he
      simp only [stiffPair, p, zero_dotProduct, zero_add] at he
      rw [tsum_eq_single i (fun j hj => by simp [Pi.single_eq_of_ne hj]),
        tsum_eq_single i (fun j hj => by simp [Pi.single_eq_of_ne hj])] at he
      simpa using he
    refine ⟨⟨q.property.1, ?_⟩, ?_, hm⟩
    · simpa only [hm] using (show Sq (fun i => z * velocity b q.val i) from
        Sq.smul (hb.velocity q) z)
    · funext j
      let p : space I x := ⟨(Pi.single j 1, 0), finite_mem (n := 0) fun _ _ => rfl⟩
      have he := h p
      rw [mass_action] at he
      change stiffPair R x p.val q.val = _ at he
      simpa [stiffPair, p, single_dotProduct] using he
  · rintro ⟨_, hr, hm⟩ p
    rw [mass_action, mul_add, ← tsum_mul_left]
    change stiffPair R x p.val q.val = _
    unfold stiffPair
    rw [hr, dotProduct_smul, smul_eq_mul]
    congr 1
    apply tsum_congr
    intro i
    calc
      _ = p.val.2 i * (x i * q.val.2 i) := by ring
      _ = _ := by rw [hm]; ring

private theorem flip_matrix (ha : A.IsHermitian) (p q : I → ℝ) :
    p ⬝ᵥ A *ᵥ q = q ⬝ᵥ A *ᵥ p := by
  have ht : Aᵀ = A := by simpa using ha.eq
  calc
    _ = p ⬝ᵥ Aᵀ *ᵥ q := by rw [ht]
    _ = _ := by rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

theorem mass_symm (ha : A.PosDef) (hb : RowsSq b) (p q : space I x) :
    Mform A hb x p q = Mform A hb x q p := by
  change massPair A b p.val q.val = massPair A b q.val p.val
  unfold massPair
  rw [flip_matrix ha.isHermitian]
  exact congrArg (_ + ·) (tsum_congr fun i => mul_comm _ _)

theorem stiff_symm (hr : R.PosSemidef) (p q : space I x) :
    Kform R x p q = Kform R x q p := by
  change stiffPair R x p.val q.val = stiffPair R x q.val p.val
  unfold stiffPair
  rw [flip_matrix hr.isHermitian]
  exact congrArg (_ + ·) (tsum_congr fun i => by ring)

/-- A generalized eigenvector cannot map to a nonzero eigenvector. -/
theorem no_chain (ha : A.PosDef) (hr : R.PosSemidef) (hb : RowsSq b) {z : ℝ}
    {p : space I x} (hp : Pencil A R b x z p.val) (q : space I x)
    (h : ∀ v, Kform R x v q - z * Mform A hb x v q = Mform A hb x v p) : p = 0 := by
  by_contra hn
  have he := h p
  rw [stiff_symm hr, mass_symm ha hb p q, (weak_iff hb p z).mpr hp q, sub_self] at he
  exact (mass_pos hb ha hn).ne he

theorem zero_iff {K : Square Three} {A : Square Six} {b : ℕ → Six → ℝ}
    (hk : K.PosDef) (hx : ∀ i, 0 < x i) (q : State Six) :
    Pencil A (restoring K) b x 0 q ↔ ∃ c : Three → ℝ, q = (Sum.elim c 0, 0) := by
  simp only [Pencil, zero_smul, zero_mul, zero_modes hk.det_pos.ne' hx]
  constructor
  · rintro ⟨_, c, h, g⟩
    exact ⟨c, Prod.ext h g⟩
  · rintro ⟨c, rfl⟩
    exact ⟨by simp [OperatorDom, Sq], c, rfl, rfl⟩

end Pencil

section Spectrum

/-- External compact spectral theorem input, in real coordinates. Only mass
Parseval on the form domain is needed. No stiffness expansion, variational
principle, ordering relative to x, or convergence of sections is assumed. -/
structure SpectralBasis (A R : Square I) (hb : RowsSq b) (x : ℕ → ℝ) where
  value : ℕ → ℝ
  sorted : Monotone value
  e : ℕ → space I x
  mode : ∀ i, Pencil A R b x (value i) (e i).val
  ortho : ∀ i j, Mform A hb x (e i) (e j) = if i = j then 1 else 0
  parseval : ∀ p, HasSum (fun i => (Mform A hb x p (e i))^2) (Mform A hb x p p)

namespace SpectralBasis

variable {hb : RowsSq b} (s : SpectralBasis A R hb x)

theorem weak (i : ℕ) : Weak A R hb x (s.value i) (s.e i) :=
  (weak_iff hb _ _).mpr (s.mode i)

theorem ne_zero (i : ℕ) : s.e i ≠ 0 := by
  intro h
  simpa [h] using s.ortho i i

/-- Finite spectral synthesis, with no cutoff in the physical coordinates. -/
def synth (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] space I x :=
  ∑ i : Fin n, (LinearMap.proj i).smulRight (s.e i)

theorem synth_apply (u : Fin n → ℝ) : s.synth n u = ∑ i : Fin n, u i • s.e i := by
  simp [synth, LinearMap.sum_apply]

theorem coeff_synth (u : Fin n → ℝ) (i : Fin n) :
    Mform A hb x (s.synth n u) (s.e i) = u i := by
  rw [s.synth_apply]
  simp [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, s.ortho, Fin.val_inj]

theorem kinetic (p : space I x) (u : Fin n → ℝ) :
    Mform A hb x p (s.synth n u) = ∑ i : Fin n, u i * Mform A hb x p (s.e i) := by
  rw [s.synth_apply]
  simp

theorem potential (p : space I x) (u : Fin n → ℝ) :
    Kform R x p (s.synth n u) = ∑ i : Fin n, u i * (s.value i * Mform A hb x p (s.e i)) := by
  rw [s.synth_apply]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact sum_congr rfl fun i _ => congrArg (u i * ·) (s.weak i p)

theorem strict_low {t : ℝ} (h : s.value k < t) : Below A R hb x k t := by
  refine ⟨s.synth (k+1), fun u hu => ?_⟩
  rw [s.potential, s.kinetic, Finset.mul_sum]
  simp only [s.coeff_synth]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  apply Finset.sum_lt_sum
  · intro j _
    rw [mul_left_comm (u j)]
    exact mul_le_mul_of_nonneg_right
      ((s.sorted (Nat.le_of_lt_succ j.isLt)).trans h.le) (mul_self_nonneg _)
  · refine ⟨i, mem_univ _, ?_⟩
    rw [mul_left_comm (u i)]
    exact mul_lt_mul_of_pos_right ((s.sorted (Nat.le_of_lt_succ i.isLt)).trans_lt h)
      (mul_self_pos.mpr hi)

/-- Stiffness Bessel inequality from the actual eigen-equations by
subtracting a finite spectral projection. -/
theorem bessel (hr : R.PosSemidef) (hx : ∀ i, 0 < x i) (p : space I x) (n : ℕ) :
    ∑ i ∈ range n, s.value i * (Mform A hb x p (s.e i))^2 ≤ Kform R x p p := by
  let u : Fin n → ℝ := fun j => Mform A hb x p (s.e j)
  let v := s.synth n u
  have h := stiff_nonneg hr hx (p - v)
  have he : Kform R x v v = Kform R x p v := by
    unfold v
    rw [s.potential, s.potential p]
    simp only [s.coeff_synth, u]
  simp only [map_sub, LinearMap.sub_apply, he, stiff_symm hr v p] at h
  have hle : Kform R x p v ≤ Kform R x p p := by linarith
  refine le_trans (le_of_eq ?_) hle
  rw [← Fin.sum_univ_eq_sum_range, s.potential]
  exact sum_congr rfl fun i _ => by unfold u; ring

theorem high (hr : R.PosSemidef) (hx : ∀ i, 0 < x i) (p : space I x)
    (hz : ∀ j < k, Mform A hb x p (s.e j) = 0) :
    s.value k * Mform A hb x p p ≤ Kform R x p p := by
  apply le_of_tendsto' ((s.parseval p).tendsto_sum_nat.const_mul (s.value k))
  intro n
  rw [Finset.mul_sum]
  refine le_trans (sum_le_sum fun i _ => ?_) (s.bessel hr hx p n)
  rcases lt_or_ge i k with hi | hi
  · simp [hz i hi]
  · exact mul_le_mul_of_nonneg_right (s.sorted hi) (sq_nonneg _)

/-- Infinite min-max via the first k mass coefficients and the dimension
bound. Repeated frequencies are counted as separate orthogonal directions. -/
theorem rayleigh (ha : A.PosDef) (hr : R.PosSemidef) (hx : ∀ i, 0 < x i) (k : ℕ) (t : ℝ) :
    s.value k < t ↔ Below A R hb x k t := by
  refine ⟨s.strict_low, ?_⟩
  rintro ⟨F, hF⟩
  by_contra! he
  let L : (Fin (k+1) → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    LinearMap.pi fun i => ((Mform A hb x).flip (s.e i)).comp F
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro u hu
    by_contra hn
    apply (hF u hn).not_ge
    refine (mul_le_mul_of_nonneg_right he (mass_nonneg hb ha _)).trans
      (s.high hr hx _ fun j hj => ?_)
    exact congrFun hu ⟨j, hj⟩
  have hf := LinearMap.finrank_le_finrank_of_injective hi
  simp at hf

theorem endpoint_eq (ha : A.PosDef) (hr : R.PosSemidef) (hx : ∀ i, 0 < x i)
    (f : ∀ n, Model A R b x r n) : endpoint f = s.value := by
  funext k
  exact eq_of_forall_gt_iff fun t => (endpoint_rayleigh f hb k t).trans
    (s.rayleigh ha hr hx k t).symm

theorem convergence (ha : A.PosDef) (hr : R.PosSemidef) (hx : ∀ i, 0 < x i)
    (f : ∀ n, Model A R b x r n) (k : ℕ) :
    Tendsto (fun n => (f n).value k) atTop (𝓝 (s.value k)) := by
  rw [← s.endpoint_eq ha hr hx f]
  exact endpoint_limit f k

end SpectralBasis
end Spectrum

section Multiplicity

/-- The form kernel. By weak_iff every member lies in the operator domain. -/
def eigenspace (A R : Square I) (hb : RowsSq b) (x : ℕ → ℝ) (z : ℝ) :
    Submodule ℝ (space I x) :=
  LinearMap.ker (Kform R x - z • Mform A hb x).flip

theorem mem_eigenspace (hb : RowsSq b) (p : space I x) (z : ℝ) :
    p ∈ eigenspace A R hb x z ↔ Pencil A R b x z p.val := by
  rw [← weak_iff hb, eigenspace, LinearMap.mem_ker, LinearMap.ext_iff]
  change (∀ v, Kform R x v p - z * Mform A hb x v p = 0) ↔ _
  simp only [sub_eq_zero, Weak]

namespace SpectralBasis

variable {hb : RowsSq b} (s : SpectralBasis A R hb x)

theorem sections [DecidableEq I] (ha : A.PosDef) (hr : R.PosSemidef) (hx : ∀ i, 0 < x i)
    (ho : Monotone x) (hu : Tendsto x atTop atTop)
    (a : I ≃ Fin r) (f : ∀ n, Model A R b x r n) :
    Sections A R b x (fun i => s.value (r+i)) (fun n j => (f n).value (a j))
      (fun n i => (f n).value (r+i)) (fun j => s.value (a j)) := by
  rw [← s.endpoint_eq ha hr hx f]
  exact sections_of_models a f ha hx ho hu (gram_summable hb)

/-- Discreteness follows from interlacing. No growth hypothesis on the
coupled frequencies is needed in the spectral theorem input. -/
theorem diverges (ha : A.PosDef) (hr : R.PosSemidef) (hx : ∀ i, 0 < x i)
    (ho : Monotone x) (hu : Tendsto x atTop atTop) : Tendsto s.value atTop atTop := by
  classical
  let a := Fintype.equivFin I
  let f := fun n => (model_exists a ha hr hx b n).some
  apply (tendsto_add_atTop_iff_nat (Fintype.card I)).mp
  simpa only [Nat.add_comm (Fintype.card I)] using
    (s.sections ha hr hx ho hu a f).interlace.2.2

theorem finite_level (hu : Tendsto s.value atTop atTop) (z : ℝ) :
    Set.Finite {i | s.value i = z} := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hu.eventually (eventually_gt_atTop z))
  exact (range n).finite_toSet.subset fun i hi => mem_range.mpr
    (lt_of_not_ge fun h => (hn i h).ne (show s.value i = z from hi).symm)

theorem detect (ha : A.PosDef) {p : space I x}
    (h : ∀ i, Mform A hb x p (s.e i) = 0) : p = 0 := by
  by_contra hn
  have he := s.parseval p
  simp [h] at he
  exact (mass_pos hb ha hn).ne' (he.unique hasSum_zero)

theorem orthogonal (ha : A.PosDef) (hr : R.PosSemidef)
    {z : ℝ} {p : space I x} (hp : Pencil A R b x z p.val) {i : ℕ} (hi : s.value i ≠ z) :
    Mform A hb x p (s.e i) = 0 := by
  have he := (weak_iff hb p z).mpr hp (s.e i)
  rw [stiff_symm hr, mass_symm ha hb, s.weak i p] at he
  exact (mul_eq_mul_right_iff.mp he).resolve_left hi

/-- No additional strong eigenvalues. -/
theorem eigenvalue_iff (ha : A.PosDef) (hr : R.PosSemidef) (z : ℝ) :
    (∃ q : State I, q ≠ 0 ∧ Pencil A R b x z q) ↔ ∃ i, s.value i = z := by
  constructor
  · rintro ⟨q, hn, hq⟩
    by_contra! h
    let p : space I x := ⟨q, hq.1.form⟩
    exact hn (congrArg Subtype.val (s.detect ha (p := p)
      (fun i => s.orthogonal ha hr (p := p) (i := i) hq (h i))))
  · rintro ⟨i, rfl⟩
    exact ⟨_, fun h => s.ne_zero i (Subtype.ext h), s.mode i⟩

/-- In particular a repeated value contributes exactly its count to the
geometric multiplicity. The no_chain theorem excludes a Jordan correction. -/
def coordinates (ha : A.PosDef) (hr : R.PosSemidef) (z : ℝ)
    [Fintype {i // s.value i = z}] :
    eigenspace A R hb x z ≃ₗ[ℝ] ({i // s.value i = z} → ℝ) := by
  let L : eigenspace A R hb x z →ₗ[ℝ] ({i // s.value i = z} → ℝ) :=
    LinearMap.pi fun i => ((Mform A hb x).flip (s.e i)).comp (eigenspace A R hb x z).subtype
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro p q hp
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply s.detect ha
    intro i
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    by_cases h : s.value i = z
    · exact congrFun hp ⟨i, h⟩
    · have he (v : eigenspace A R hb x z) : Mform A hb x v.val (s.e i) = 0 :=
        s.orthogonal ha hr (p := v.val) ((mem_eigenspace hb v.val z).mp v.property) h
      exact (he p).trans (he q).symm
  · intro u
    have h (i : {i // s.value i = z}) : s.e i ∈ eigenspace A R hb x z := by
      rw [mem_eigenspace]
      have he := s.mode i
      rw [i.property] at he
      exact he
    refine ⟨⟨∑ i, u i • s.e i, Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (h i)⟩, ?_⟩
    funext j
    change Mform A hb x (∑ i, u i • s.e i) (s.e j) = u j
    simp [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, s.ortho, Subtype.val_inj]

theorem multiplicity (ha : A.PosDef) (hr : R.PosSemidef) (hx : ∀ i, 0 < x i)
    (ho : Monotone x) (hu : Tendsto x atTop atTop) (z : ℝ) :
    Module.finrank ℝ (eigenspace A R hb x z) = Nat.card {i // s.value i = z} := by
  let := (s.finite_level (s.diverges ha hr hx ho hu) z).fintype
  simpa [Nat.card_eq_fintype_card] using (s.coordinates ha hr z).finrank_eq

end SpectralBasis
end Multiplicity

section Consequences

/-- The three cyclic zeros, with the positive coupled tail in its actual order. -/
theorem cyclic_sections {A : Square Three} {b : ℕ → Three → ℝ} {hb : RowsSq b}
    (s : SpectralBasis A 0 hb x) (ha : A.PosDef) (hx : ∀ i, 0 < x i)
    (ho : Monotone x) (hu : Tendsto x atTop atTop) :
    (∀ j : Three, s.value j = 0) ∧ ∃ Z, Sections A 0 b x (fun i => s.value (3+i)) 0 Z 0 := by
  let f := fun n => (model_exists (Equiv.refl Three) ha PosSemidef.zero hx b n).some
  have he := s.sections ha PosSemidef.zero hx ho hu (Equiv.refl Three) f
  have hz (n : ℕ) (j : Three) : (f n).value j = 0 :=
    vehicle_zeros (f n) ha (LinearMap.id : (Three → ℝ) →ₗ[ℝ] (Three → ℝ))
      Function.injective_id (by simp) j.isLt le_rfl
  have ht (j : Three) : s.value j = 0 :=
    tendsto_nhds_unique_of_eventuallyEq (he.headLimit j) tendsto_const_nhds
      (Eventually.of_forall fun n => hz n j)
  have hw : (fun n j => (f n).value ((Equiv.refl Three) j)) = 0 :=
    funext fun n => funext (hz n)
  have hw' : (fun j => s.value ((Equiv.refl Three) j)) = 0 := funext ht
  rw [hw, hw'] at he
  exact ⟨ht, _, he⟩

theorem cyclic_laws {dry impulse zhuk surface : Square Three} {ρ g : ℝ} (hg : 0 < g)
    {b : ℕ → Three → ℝ} {hb : RowsSq b}
    (s : SpectralBasis (dry + impulse) 0 hb x) (ha : (dry + impulse).PosDef)
    (hx : ∀ i, 0 < x i) (ho : Monotone x) (hu : Tendsto x atTop atTop)
    (hm : Moments (dry + impulse) (dry + zhuk) ((ρ / g) • surface) b x) :
    (∀ j : Three, s.value j = 0) ∧ (∀ i, x i ≤ s.value (3+i)) ∧
    HasProd (fun i => s.value (3+i) / x i) ((dry + zhuk).det / (dry + impulse).det) ∧
    HasSum (fun i => (x i)⁻¹ - (s.value (3+i))⁻¹) (ρ / g * ((dry + zhuk)⁻¹ * surface).trace) := by
  obtain ⟨hz, Z, he⟩ := cyclic_sections s ha hx ho hu
  have hd := ha.add_posSemidef (gram_nonneg hm.total)
  rw [add_sub_cancel] at hd
  exact ⟨hz, law42 hg he hm (div_pos hd.det_pos ha.det_pos)⟩

theorem restored_sections {A : Square Six} {K : Square Three} {b : ℕ → Six → ℝ} {hb : RowsSq b}
    (s : SpectralBasis A (restoring K) hb x) (ha : A.PosDef) (hk : K.PosDef)
    (hx : ∀ i, 0 < x i) (ho : Monotone x) (hu : Tendsto x atTop atTop) :
    (∀ j : Three, s.value j = 0) ∧ ∃ (V : ℕ → Three → ℝ) (Z : ℕ → ℕ → ℝ),
      (∀ n, Monotone (V n)) ∧
      Sections A (restoring K) b x (fun i => s.value (6+i)) (fun n => head6 (V n))
        Z (head6 fun j => s.value (3+j.val)) := by
  let a : Six ≃ Fin 6 := finSumFinEquiv
  let f := fun n => (model_exists a ha (restoring_nonneg hk) hx b n).some
  have he := s.sections ha (restoring_nonneg hk) hx ho hu a f
  let E : (Three → ℝ) →ₗ[ℝ] (Six → ℝ) :=
    LinearMap.pi (Sum.elim (fun j => LinearMap.proj j) (fun _ => 0))
  have hi : Function.Injective E := fun _ _ h => funext fun j => congrFun h (.inl j)
  have hker (u : Three → ℝ) : restoring K *ᵥ E u = 0 := by
    ext j
    cases j <;> simp [E, restoring, mulVec, dotProduct, Fintype.sum_sum_type]
  have hz (n : ℕ) (j : Three) : (f n).value j = 0 :=
    vehicle_zeros (f n) ha E hi hker j.isLt (by decide)
  have ht (j : Three) : s.value j = 0 :=
    tendsto_nhds_unique_of_eventuallyEq (he.headLimit (.inl j)) tendsto_const_nhds
      (Eventually.of_forall fun n => hz n j)
  let V := fun n (j : Three) => (f n).value (3 + j.val)
  have hw : (fun n j => (f n).value (a j)) = fun n => head6 (V n) := by
    funext n j
    cases j with
    | inl i => exact hz n i
    | inr i => rfl
  have hw' : (fun j => s.value (a j)) = head6 (fun j => s.value (3+j.val)) := by
    funext j
    cases j with
    | inl i => exact ht i
    | inr i => rfl
  rw [hw, hw'] at he
  refine ⟨ht, V, _, ?_, he⟩
  intro n i j hij
  exact (f n).order (show (⟨3+i.val, by omega⟩ : Fin (6+n)) ≤
    ⟨3+j.val, by omega⟩ from Nat.add_le_add_left hij 3)

theorem restored_laws {dry impulse : Square Six} {K zhuk : Square Three}
    {b : ℕ → Six → ℝ} {hb : RowsSq b} (s : SpectralBasis (dry + impulse) (restoring K) hb x)
    (ha : (dry + impulse).PosDef) (hk : K.PosDef)
    (hx : ∀ i, 0 < x i) (ho : Monotone x) (hu : Tendsto x atTop atTop)
    (hm : ∀ i j : Three, HasSum (fun k => b k (.inl i) * b k (.inl j))
      (zhuk i j - cyclicBlock impulse i j)) :
    (∀ j : Three, s.value j = 0) ∧ (∀ i, 0 < s.value (3+i)) ∧
    Tendsto s.value atTop atTop ∧ (∀ i, x i ≤ s.value (6+i)) ∧
    ∃ p, HasProd (fun i => s.value (6+i) / x i) p ∧
      (∏ j : Three, s.value (3+j.val)) * p =
        (cyclicBlock dry + zhuk).det * K.det / (dry + impulse).det := by
  obtain ⟨hz, V, Z, _, he⟩ := restored_sections s ha hk hx ho hu
  have hd : (cyclicBlock dry + cyclicBlock impulse).PosDef := ha.submatrix Sum.inl_injective
  have ht := hd.add_posSemidef (gram_nonneg (b := fun k j => b k (.inl j)) hm)
  rw [add_assoc, add_sub_cancel] at ht
  obtain ⟨hp, _, hl, _, _, hprod⟩ := law43 he hm (div_pos (mul_pos ht.det_pos hk.det_pos) ha.det_pos)
  exact ⟨hz, fun i => (hp 0).trans_le (s.sorted (Nat.add_le_add_left (Nat.zero_le i) 3)),
    s.diverges ha (restoring_nonneg hk) hx ho hu, hl, hprod⟩

end Consequences

section Shear

variable {d : ℕ → I → ℝ} {g : ℝ}

/-- β ↦ β + g d Q / x, with inverse given by changing the sign of g. -/
def shear (x : ℕ → ℝ) (g : ℝ) (d : ℕ → I → ℝ) : State I ≃ₗ[ℝ] State I where
  toFun p := (p.1, fun i => p.2 i + shiftRows x g d i ⬝ᵥ p.1)
  invFun p := (p.1, fun i => p.2 i - shiftRows x g d i ⬝ᵥ p.1)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by ext i <;> simp [dotProduct_add]; ring
  map_smul' a p := by ext i <;> simp [dotProduct_smul]; ring

theorem shear_inverse (p : State I) : (shear x g d).symm p = shear x (-g) d p := by
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  change p.2 i - shiftRows x g d i ⬝ᵥ p.1 = p.2 i + shiftRows x (-g) d i ⬝ᵥ p.1
  simp [shiftRows, neg_div, neg_dotProduct, sub_eq_add_neg]

omit [Fintype I] in
theorem shift_sq (hd : RowsSq d) (hx : ∀ i, 0 < x i) (ho : Monotone x)
    (g : ℝ) : RowsSq (shiftRows x g d) := by
  intro j
  apply ((hd j).mul_left (g^2 / (x 0)^2)).of_nonneg_of_le (fun _ => sq_nonneg _)
  intro i
  simp only [shiftRows, Pi.smul_apply, smul_eq_mul, mul_pow, div_pow]
  have h := ho (Nat.zero_le i)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg _)
    (sq_pos_of_pos (hx 0)) (pow_le_pow_left₀ (hx 0).le h _)) (sq_nonneg _)

omit [Fintype I] in
theorem corrected_sq (hb : RowsSq b) (hd : RowsSq d) (hx : ∀ i, 0 < x i) (ho : Monotone x)
    (g : ℝ) : RowsSq (corrected x g b d) := by
  intro j
  simpa only [corrected, Pi.sub_apply, sub_eq_add_neg, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, neg_one_mul, Sq] using
      Sq.add (hb j) (Sq.smul (shift_sq hd hx ho g j) (-1))

theorem shift_weight (hx : ∀ i, 0 < x i) (q : I → ℝ) (i : ℕ) :
    x i * (shiftRows x g d i ⬝ᵥ q) = g * (d i ⬝ᵥ q) := by
  rw [shiftRows, smul_dotProduct, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ (hx i).ne']

theorem shift_dom (hd : RowsSq d) (hx : ∀ i, 0 < x i) (ho : Monotone x)
    (g : ℝ) (q : I → ℝ) : OperatorDom x (q, fun i => shiftRows x g d i ⬝ᵥ q) := by
  refine ⟨(shift_sq hd hx ho g).eval q, ?_⟩
  simp only [shift_weight hx]
  exact Sq.smul (hd.eval q) g

theorem ambient_iff (hd : RowsSq d) (hx : ∀ i, 0 < x i) (ho : Monotone x)
    (g : ℝ) (p : State I) : Sq (shear x g d p).2 ↔ Sq p.2 := by
  have h (a : ℝ) (q : State I) (hq : Sq q.2) : Sq (shear x a d q).2 :=
    Sq.add hq (shift_dom hd hx ho a q.1).1
  exact ⟨fun hp => by simpa [← shear_inverse] using h (-g) _ hp, h g p⟩

theorem form_iff (hd : RowsSq d) (hx : ∀ i, 0 < x i) (ho : Monotone x)
    (g : ℝ) (p : State I) : shear x g d p ∈ space I x ↔ p ∈ space I x := by
  have h (a : ℝ) (q : State I) (hq : q ∈ space I x) : shear x a d q ∈ space I x :=
    ⟨(ambient_iff hd hx ho a q).mpr hq.1,
      Weighted.add hq.2 (shift_dom hd hx ho a q.1).form.2⟩
  exact ⟨fun hp => by simpa [← shear_inverse] using h (-g) _ hp, h g p⟩

theorem operator_iff (hd : RowsSq d) (hx : ∀ i, 0 < x i) (ho : Monotone x)
    (g : ℝ) (p : State I) : OperatorDom x (shear x g d p) ↔ OperatorDom x p := by
  have h (a : ℝ) (q : State I) (hq : OperatorDom x q) : OperatorDom x (shear x a d q) := by
    refine ⟨(ambient_iff hd hx ho a q).mpr hq.1, ?_⟩
    simpa only [Sq, shear, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      mul_add, Pi.add_apply] using Sq.add hq.2 (shift_dom hd hx ho a q.1).2
  exact ⟨fun hp => by simpa [← shear_inverse] using h (-g) _ hp, h g p⟩

/-- Uniform squared-norm estimate for the finite-rank displacement added by
the shear. It applies also to the inverse and to graph norms. -/
theorem displacement_bound {a : ℕ → I → ℝ} {w : ℕ → ℝ}
    (ha : ∀ j, Weighted w (fun i => a i j)) (q : I → ℝ) :
    (∑' i, |w i| * (a i ⬝ᵥ q)^2) ≤
      (∑ j, ∑' i, |w i| * (a i j)^2) * ∑ j, (q j)^2 := by
  have hs : Summable (fun i => ∑ j, |w i| * (a i j)^2) := summable_sum fun j _ => ha j
  have h (i : ℕ) : |w i| * (a i ⬝ᵥ q)^2 ≤
      (∑ j, |w i| * (a i j)^2) * ∑ j, (q j)^2 := by
    rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq univ _ _) (abs_nonneg _)
  have ht := hs.mul_right (∑ j, (q j)^2)
  have hl := ht.of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _) (sq_nonneg _)) h
  simpa only [tsum_mul_right, Summable.tsum_finsetSum (fun j _ => ha j)] using
    hl.tsum_le_tsum h ht

theorem shear_velocity (b d : ℕ → I → ℝ) (p : State I) (i : ℕ) :
    velocity (corrected x g b d) (shear x g d p) i = velocity b p i := by
  change (b i - shiftRows x g d i) ⬝ᵥ p.1 + (p.2 i + shiftRows x g d i ⬝ᵥ p.1) = _
  rw [sub_dotProduct, velocity]
  ring

theorem shear_mass (A : Square I) (b d : ℕ → I → ℝ) (p q : State I) :
    massPair A (corrected x g b d) (shear x g d p) (shear x g d q) = massPair A b p q := by
  simp only [massPair, shear_velocity]
  rfl

end Shear

section Original

variable {D : Square I} {d : ℕ → I → ℝ} {g z : ℝ}

theorem Static.action (h : Static D R x g d) (q : I → ℝ) (j : I) :
    HasSum (fun i => g * d i j * (shiftRows x g d i ⬝ᵥ q)) ((D *ᵥ q) j - (R *ᵥ q) j) := by
  have hs (k : I) := (h j k).mul_right (q k)
  have he : HasSum (fun i => ∑ k, g^2 / x i * (d i j * d i k) * q k)
      (∑ k, (D j k - R j k) * q k) := hasSum_sum fun k _ => hs k
  simp only [sub_mul, sum_sub_distrib] at he
  convert he using 1
  · funext i
    rw [dotProduct, Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [shiftRows, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  · rfl

private theorem correction_sum (hd : RowsSq d) (hx : ∀ i, 0 < x i)
    (hs : Static D R x g d) {p : State I} (hp : OperatorDom x p)
    (hm : ∀ i, x i * p.2 i + g * (d i ⬝ᵥ p.1) = z * velocity b p i) (j : I) :
    (∑' i, g * d i j * p.2 i) + ((D *ᵥ p.1) j - (R *ᵥ p.1) j) =
      z * ∑' i, shiftRows x g d i j * velocity b p i := by
  have he := (Sq.cross (Sq.smul (hd j) g) hp.1).hasSum.add (hs.action p.1 j)
  have hl := he.tsum_eq.symm
  refine hl.trans ?_
  rw [← tsum_mul_left]
  apply tsum_congr
  intro i
  change g * d i j * p.2 i + _ = _
  rw [mul_left_comm z, ← hm, ← mul_add]
  have hw := shift_weight (d := d) (g := g) hx p.1 i
  rw [← hw, ← mul_add]
  change _ = (g / x i * d i j) * _
  field_simp [(hx i).ne']

theorem shear_pencil (hb : RowsSq b) (hd : RowsSq d) (hx : ∀ i, 0 < x i) (ho : Monotone x)
    (hs : Static D R x g d) (p : State I) (z : ℝ) :
    Pencil A R (corrected x g b d) x z (shear x g d p) ↔ Original A D b d x g z p := by
  have hmode : (∀ i, x i * (shear x g d p).2 i =
      z * velocity (corrected x g b d) (shear x g d p) i) ↔
      ∀ i, x i * p.2 i + g * (d i ⬝ᵥ p.1) = z * velocity b p i := by
    simp only [shear_velocity]
    change (∀ i, x i * (p.2 i + shiftRows x g d i ⬝ᵥ p.1) = _) ↔ _
    simp only [mul_add, shift_weight hx]
  rw [Pencil, Original, operator_iff hd hx ho, hmode]
  apply and_congr_right
  intro hp
  apply and_congr_left
  intro hm
  rw [funext_iff]
  apply forall_congr'
  intro j
  have hv : Sq (velocity b p) := Sq.add (hb.eval p.1) hp.1
  have hc := correction_sum hd hx hs hp hm j
  simp only [Pi.smul_apply, smul_eq_mul, rigidMass, shear_velocity]
  change (R *ᵥ p.1) j = z * ((A *ᵥ p.1) j +
    ∑' i, (b i j - shiftRows x g d i j) * velocity b p i) ↔ _
  simp_rw [sub_mul]
  rw [Summable.tsum_sub (Sq.cross (hb j) hv) (Sq.cross (shift_sq hd hx ho g j) hv)]
  constructor <;> intro h <;> linarith

end Original

section Physical

variable {A D : Square Six} {K : Square Three} {b d : ℕ → Six → ℝ} {g : ℝ}

theorem corrected_cyclic (hc : ∀ i (j : Three), d i (.inl j) = 0) (i : ℕ) (j : Three) :
    corrected x g b d i (.inl j) = b i (.inl j) := by
  simp [corrected, shiftRows, hc]

theorem original_zero (hb : RowsSq b) (hd : RowsSq d) (hx : ∀ i, 0 < x i)
    (ho : Monotone x) (hk : K.PosDef) (hs : Static D (restoring K) x g d)
    (hc : ∀ i (j : Three), d i (.inl j) = 0) (p : State Six) :
    Original A D b d x g 0 p ↔ ∃ c : Three → ℝ, p = (Sum.elim c 0, 0) := by
  rw [← shear_pencil hb hd hx ho hs, zero_iff hk hx]
  apply exists_congr
  intro c
  have hfix : shear x g d (Sum.elim c 0, 0) = (Sum.elim c 0, 0) := by
    refine Prod.ext ?_ ?_
    · rfl
    funext i
    simp [shear, shiftRows, dotProduct, Fintype.sum_sum_type, hc]
  exact (shear x g d).injective.eq_iff' hfix

theorem original_spectrum (hb : RowsSq b) (hd : RowsSq d) (hx : ∀ i, 0 < x i)
    (ho : Monotone x) (ha : A.PosDef) (hk : K.PosDef) (hs : Static D (restoring K) x g d)
    (s : SpectralBasis A (restoring K) (corrected_sq hb hd hx ho g) x) (z : ℝ) :
    (∃ p : State Six, p ≠ 0 ∧ Original A D b d x g z p) ↔ ∃ i, s.value i = z := by
  rw [← s.eigenvalue_iff ha (restoring_nonneg hk)]
  constructor
  · rintro ⟨p, hn, hp⟩
    exact ⟨_, (map_ne_zero_iff (shear x g d) (shear x g d).injective).mpr hn,
      (shear_pencil hb hd hx ho hs p z).mpr hp⟩
  · rintro ⟨p, hn, hp⟩
    refine ⟨(shear x g d).symm p, (map_ne_zero_iff _ (shear x g d).symm.injective).mpr hn, ?_⟩
    rw [← shear_pencil hb hd hx ho hs, LinearEquiv.apply_symm_apply]
    exact hp

end Physical

end Sloshing.Infinite
