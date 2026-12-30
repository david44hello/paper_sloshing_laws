-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Sloshing.Vehicle

@[expose] public section
noncomputable section
namespace Sloshing.Galerkin

/-!
# Nested vehicle pencils

We diagonalize the finite mass and stiffness forms simultaneously. Adding a
sloshing coordinate adds a square to the kinetic energy even when the new
displacement is zero. The two directions of interlacing use different
subspaces, to account for that extra square.
-/

open Sloshing.Vehicle Matrix Filter Topology Finset

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {n r : ℕ} {A R : Square I} {b : ℕ → I → ℝ} {x : ℕ → ℝ}

/-- Ordered normal coordinates. Only indices below n are used. -/
structure Frame (M K : Square I) (n : ℕ) where
  value : ℕ → ℝ
  order : Monotone (cut value n)
  nonneg : ∀ i, 0 ≤ value i
  U : Matrix (Fin n) I ℝ
  T : Matrix I (Fin n) ℝ
  right : U * T = 1
  kinetic : M = Uᵀ * U
  potential : K = Uᵀ * diagonal (cut value n) * U

section Spectral

open scoped MatrixOrder

private theorem gram {A : Square I} (ha : A.PosDef) :
    ∃ H : Square I, Hᵀ * H = A := by
  refine ⟨CFC.sqrt A, ?_⟩
  have hs : star (CFC.sqrt A) = CFC.sqrt A :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hs
  rw [hs, ← sq, CFC.sq_sqrt A ha.posSemidef.nonneg]

/-- The square root is needed only for the fixed-size vehicle inertia. -/
theorem mass_factor (ha : A.PosDef) (B : Matrix (Fin n) I ℝ) :
    ∃ S : Square (I ⊕ Fin n), Sᵀ * S = mass A B ∧ S.det ≠ 0 := by
  obtain ⟨H, hh⟩ := gram ha
  let S : Square (I ⊕ Fin n) := fromBlocks H 0 B 1
  have he : Sᵀ * S = mass A B := by
    simp [S, fromBlocks_transpose, fromBlocks_multiply, mass, hh]
  refine ⟨S, he, ?_⟩
  have hd := det_mass A B
  rw [← he, det_mul, det_transpose] at hd
  exact left_ne_zero_of_mul (hd.trans_ne ha.det_pos.ne')

omit [Fintype I] [DecidableEq I] in
private theorem stiffness_nonneg (hr : R.PosSemidef) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    (stiffness R a).PosSemidef := by
  have hd := PosDef.diagonal ha
  let _ := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hd.det_pos.ne')
  simpa [stiffness] using (PosDef.fromBlocks₂₂ (A := R) 0 hd).mpr (by simpa using hr)

private theorem normalized {S K : Square I} (hs : S.det ≠ 0) (hk : K.PosSemidef) :
    ∃ (V : Square I) (d : I → ℝ), Sᵀ * S = Vᵀ * V ∧
      K = Vᵀ * diagonal d * V ∧ (∀ j, 0 ≤ d j) := by
  have hd : (S⁻¹ᵀ * K * S⁻¹).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hk.conjTranspose_mul_mul_same S⁻¹
  let U := hd.isHermitian.eigenvectorUnitary
  let Q : Square I := U
  have hu : Q * Qᵀ = 1 := by
    have hh : Q * star Q = 1 := U.property.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hh
  have he : S⁻¹ᵀ * K * S⁻¹ = Q * diagonal hd.isHermitian.eigenvalues * Qᵀ := by
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Q, U, Function.comp_def] using
      hd.isHermitian.spectral_theorem
  refine ⟨Qᵀ * S, hd.isHermitian.eigenvalues, ?_, ?_, hd.eigenvalues_nonneg⟩
  · rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Q,
      hu, Matrix.one_mul]
  · have hl := congrArg (fun X => Sᵀ * X * S) he
    have hsi := nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hs)
    have ht' : Sᵀ * S⁻¹ᵀ = 1 := by rw [← transpose_mul, hsi, transpose_one]
    simp only [← Matrix.mul_assoc, ht', Matrix.one_mul] at hl
    rw [Matrix.mul_assoc K, hsi, Matrix.mul_one] at hl
    rw [transpose_mul, transpose_transpose]
    simpa only [Matrix.mul_assoc] using hl

/-- Simultaneous diagonalization with repeated eigenvalues kept in increasing order. -/
theorem frame_exists {S K : Square I} (hs : S.det ≠ 0) (hk : K.PosSemidef)
    (e : Fin n ≃ I) : Nonempty (Frame (Sᵀ * S) K n) := by
  obtain ⟨V, d, hm, hp, hd⟩ := normalized hs hk
  have hv : V.det ≠ 0 := by
    have h := congrArg Matrix.det hm
    rw [det_mul, det_mul, det_transpose, det_transpose] at h
    exact left_ne_zero_of_mul (h.symm.trans_ne (mul_ne_zero hs hs))
  let f := d ∘ e
  let P := (Tuple.sort f).trans e
  let vals := fun i : ℕ => if hi : i < n then d (P ⟨i, hi⟩) else 0
  have he : cut vals n = d ∘ P := by
    funext i
    simp [cut, vals, i.isLt]
  refine ⟨⟨vals, ?_, ?_, V.submatrix P id, V⁻¹.submatrix id P, ?_, ?_, ?_⟩⟩
  · rw [he]
    exact Tuple.monotone_sort f
  · intro i
    unfold vals
    split
    · exact hd _
    · exact le_rfl
  · rw [← submatrix_mul V V⁻¹ P id P Function.bijective_id,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hv)]
    simp
  · rw [transpose_submatrix, submatrix_mul_equiv, hm]
    rfl
  · rw [he, ← submatrix_diagonal_equiv, transpose_submatrix,
      submatrix_mul_equiv, submatrix_mul_equiv, hp]
    rfl

end Spectral

abbrev Model (A R : Square I) (b : ℕ → I → ℝ) (x : ℕ → ℝ) (r n : ℕ) :=
  Frame (mass A (rows b n)) (stiffness R (cut x n)) (r+n)

/-- Enumerate the joined spectrum using the vehicle indices first. -/
def positions (e : I ≃ Fin r) (n : ℕ) : (I ⊕ Fin n) ≃ Fin (r+n) :=
  (Equiv.sumCongr e (Equiv.refl _)).trans finSumFinEquiv

theorem model_exists (e : I ≃ Fin r) (ha : A.PosDef) (hr : R.PosSemidef)
    (hx : ∀ i, 0 < x i) (b : ℕ → I → ℝ) (n : ℕ) :
    Nonempty (Model A R b x r n) := by
  obtain ⟨S, hS, hs⟩ := mass_factor ha (rows b n)
  unfold Model
  rw [← hS]
  exact frame_exists hs (stiffness_nonneg hr fun i => hx i) (positions e n).symm

/-- The quadratic form associated to a real matrix. -/
def energy (M : Square I) (q : I → ℝ) : ℝ := q ⬝ᵥ M *ᵥ q

section Comparison

variable {M K : Square I} {k l q : ℕ}

omit [DecidableEq I] in
theorem Frame.diagonal_energy (f : Frame M K n) (v : I → ℝ) (t : ℝ) :
    energy K v - t * energy M v =
      ∑ j : Fin n, (f.value j - t) * ((f.U *ᵥ v) j)^2 := by
  have hM : energy M v = (f.U *ᵥ v) ⬝ᵥ (f.U *ᵥ v) := by
    unfold energy
    conv_lhs => rw [f.kinetic]
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hK : energy K v = (f.U *ᵥ v) ⬝ᵥ diagonal (cut f.value n) *ᵥ (f.U *ᵥ v) := by
    unfold energy
    conv_lhs => rw [f.potential]
    rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec]
  rw [hM, hK]
  simp only [dotProduct, mulVec_diagonal, cut, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

def pad (n : ℕ) (l : ℕ) : (Fin l → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.pi fun i => if h : i.val < l then LinearMap.proj ⟨i.val, h⟩ else 0

private theorem pad_apply (u : Fin l → ℝ) (i : Fin n) :
    pad n l u i = if h : i.val < l then u ⟨i.val, h⟩ else 0 := by
  by_cases h : i.val < l <;> simp [pad, h]

/-- Span of the first l mass-normalized vectors, expressed in physical coordinates. -/
def Frame.low (f : Frame M K n) (l : ℕ) : (Fin l → ℝ) →ₗ[ℝ] (I → ℝ) :=
  f.T.mulVecLin.comp (pad n l)

omit [DecidableEq I] in
theorem Frame.low_lt (f : Frame M K n) (hl : l ≤ n) {t : ℝ}
    (ht : ∀ j, j < l → f.value j < t) {u : Fin l → ℝ} (hu : u ≠ 0) :
    energy K (f.low l u) < t * energy M (f.low l u) := by
  have he : f.U *ᵥ (f.low l u) = pad n l u := by
    simp [Frame.low, mulVec_mulVec, f.right]
  rw [← sub_neg, f.diagonal_energy, he]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  apply sum_neg'
  · intro j _
    rw [pad_apply]
    split
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ht _ (by assumption)).le)
        (sq_nonneg _)
    · simp
  · refine ⟨⟨i.val, i.isLt.trans_le hl⟩, mem_univ _, ?_⟩
    rw [pad_apply, dite_eq_left i.isLt]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (ht _ i.isLt)) (sq_pos_of_ne_zero hi)

omit [DecidableEq I] in
/-- At the kth eigenvalue a strictly negative subspace for K - tM has dimension
at most k. Each imposed linear constraint costs at most one dimension. -/
theorem Frame.bound (f : Frame M K n) (hk : k < n)
    (F : (Fin l → ℝ) →ₗ[ℝ] (I → ℝ)) (C : (Fin l → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    (h : ∀ u, u ≠ 0 → C u = 0 → energy K (F u) < f.value k * energy M (F u)) :
    l ≤ k + q := by
  let P : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ) := LinearMap.pi fun j =>
    LinearMap.proj ⟨j.val, j.isLt.trans hk⟩
  let L := (P.comp (f.U.mulVecLin.comp F)).prod C
  suffices Function.Injective L by
    simpa [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective this
  apply (injective_iff_map_eq_zero L).mpr
  intro u hu
  by_contra hn
  have he := sub_neg.mpr (h u hn (congrArg Prod.snd hu))
  rw [f.diagonal_energy] at he
  apply he.not_ge
  apply sum_nonneg
  intro i _
  by_cases hi : i.val < k
  · have hz : (f.U *ᵥ F u) i = 0 := congrFun (congrArg Prod.fst hu) ⟨i.val, hi⟩
    simp [hz]
  · have hle : f.value k ≤ f.value i :=
      f.order (show (⟨k, hk⟩ : Fin n) ≤ i from le_of_not_gt hi)
    exact mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg _)

end Comparison

section Extension

abbrev Coord (I : Type) (n : ℕ) := (I ⊕ Fin n) → ℝ

omit [DecidableEq I] in
/-- Kinetic energy includes the complete Gram term, even on old coordinates. -/
theorem mass_energy (A : Square I) (b : ℕ → I → ℝ) (v : Coord I n) :
    energy (mass A (rows b n)) v = energy A (v ∘ Sum.inl) +
      ∑ i : Fin n, (b i ⬝ᵥ (v ∘ Sum.inl) + v (.inr i)) ^ 2 := by
  let B := rows b n
  let u := v ∘ Sum.inl
  let w := v ∘ Sum.inr
  have h : v = Sum.elim u w := by ext i; cases i <;> rfl
  change v ⬝ᵥ (fromBlocks (A + Bᵀ * B) Bᵀ B 1) *ᵥ v = _
  rw [fromBlocks_mulVec, add_mulVec, one_mulVec, ← mulVec_mulVec]
  conv_lhs => lhs; rw [h]
  rw [sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_add, dotProduct_add,
    dotProduct_mulVec _ Bᵀ, vecMul_transpose, dotProduct_mulVec _ Bᵀ, vecMul_transpose]
  rw [add_assoc, add_assoc]
  congr 1
  simp only [dotProduct, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change (b i ⬝ᵥ u) * (b i ⬝ᵥ u) + ((b i ⬝ᵥ u) * w i +
    (w i * (b i ⬝ᵥ u) + w i * w i)) = (b i ⬝ᵥ u + w i)^2
  ring

omit [DecidableEq I] in
theorem stiffness_energy (R : Square I) (x : ℕ → ℝ) (v : Coord I n) :
    energy (stiffness R (cut x n)) v = energy R (v ∘ Sum.inl) +
      ∑ i : Fin n, x i * (v (.inr i))^2 := by
  have h : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by ext i; cases i <;> rfl
  unfold energy stiffness
  rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, zero_add, add_zero]
  conv_lhs => lhs; rw [h]
  rw [sumElim_dotProduct_sumElim]
  congr 1
  simp only [dotProduct, mulVec_diagonal, cut, Function.comp_apply]
  exact sum_congr rfl fun i _ => by ring

/-- Drop the newest fluid coordinate. -/
def truncate (I : Type) (n : ℕ) : Coord I (n+1) →ₗ[ℝ] Coord I n :=
  LinearMap.pi fun i => LinearMap.proj (Sum.map id Fin.castSucc i)

/-- Embed a displacement by setting the new fluid displacement to zero. -/
def extend (I : Type) (n : ℕ) : Coord I n →ₗ[ℝ] Coord I (n+1) :=
  LinearMap.pi (Sum.elim (fun j => LinearMap.proj (.inl j))
    (fun i => if h : i.val < n then LinearMap.proj (.inr ⟨i.val, h⟩) else 0))

omit [Fintype I] [DecidableEq I] in
theorem truncate_extend (v : Coord I n) : truncate I n (extend I n v) = v := by
  ext i
  cases i with
  | inl => rfl
  | inr j => simp [truncate, extend, j.isLt]

/-- The linear constraint which cancels the new kinetic square. -/
def extra (b : ℕ → I → ℝ) (n : ℕ) : Coord I (n+1) →ₗ[ℝ] (Fin 1 → ℝ) :=
  LinearMap.pi fun _ =>
    (∑ j, b n j • LinearMap.proj (.inl j)) + LinearMap.proj (.inr (Fin.last n))

omit [DecidableEq I] in
theorem extra_apply (v : Coord I (n+1)) :
    extra b n v 0 = b n ⬝ᵥ (v ∘ Sum.inl) + v (.inr (Fin.last n)) := by
  simp [extra, LinearMap.sum_apply, dotProduct]

omit [DecidableEq I] in
theorem mass_step (A : Square I) (b : ℕ → I → ℝ) (v : Coord I (n+1)) :
    energy (mass A (rows b (n+1))) v =
      energy (mass A (rows b n)) (truncate I n v) + (extra b n v 0)^2 := by
  rw [mass_energy, mass_energy, extra_apply, Fin.sum_univ_castSucc, ← add_assoc]
  rfl

omit [DecidableEq I] in
theorem stiffness_step (R : Square I) (x : ℕ → ℝ) (v : Coord I (n+1)) :
    energy (stiffness R (cut x (n+1))) v =
      energy (stiffness R (cut x n)) (truncate I n v) + x n * v (.inr (Fin.last n))^2 := by
  rw [stiffness_energy, stiffness_energy, Fin.sum_univ_castSucc, ← add_assoc]
  rfl

end Extension

section Interlacing

omit [DecidableEq I]

/-- The mass gain is nonnegative and the stiffness on the zero extension is unchanged. -/
theorem downward (f : Model A R b x r n) (g : Model A R b x r (n+1))
    {k : ℕ} (hk : k < r+n) : g.value k ≤ f.value k := by
  by_contra! hl
  have hlt (j : ℕ) (hj : j < k+1) : f.value j < g.value k :=
    lt_of_le_of_lt (f.order (show (⟨j, by omega⟩ : Fin (r+n)) ≤ ⟨k, hk⟩ by
      exact Nat.le_of_lt_succ hj)) hl
  have h := g.bound (k := k) (by omega) ((extend I n).comp (f.low (k+1)))
    (q := 0) 0 (by
      intro u hu _
      have he := f.low_lt hk hlt hu
      rw [LinearMap.comp_apply, stiffness_step, mass_step, truncate_extend]
      have hz : extend I n (f.low (k+1) u) (.inr (Fin.last n)) = 0 := by
        simp [extend]
      rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
      exact he.trans_le (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (sq_nonneg _)) (g.nonneg k)))
  omega

/-- On the kernel of the one new kinetic coordinate, dropping the last fluid
coordinate preserves mass and cannot increase stiffness. -/
theorem upward (f : Model A R b x r n) (g : Model A R b x r (n+1))
    (hx : 0 ≤ x n) {k : ℕ} (hk : k < r+n) : f.value k ≤ g.value (k+1) := by
  by_contra! hl
  have hlt (j : ℕ) (hj : j < k+2) : g.value j < f.value k :=
    lt_of_le_of_lt (g.order (show (⟨j, by omega⟩ : Fin (r+(n+1))) ≤ ⟨k+1, by omega⟩ by
      exact Nat.le_of_lt_succ hj)) hl
  have h := f.bound hk ((truncate I n).comp (g.low (k+2)))
    ((extra b n).comp (g.low (k+2))) (by
      intro u hu hc
      have he := g.low_lt (l := k+2) (by omega) hlt hu
      have hz : extra b n (g.low (k+2) u) 0 = 0 := congrFun hc 0
      rw [mass_step, stiffness_step, hz, zero_pow (by decide : 2 ≠ 0), add_zero] at he
      exact lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg hx (sq_nonneg _))) he)
  omega

theorem interlace (f : Model A R b x r n) (g : Model A R b x r (n+1))
    (hx : 0 ≤ x n) {k : ℕ} (hk : k < r+n) :
    g.value k ≤ f.value k ∧ f.value k ≤ g.value (k+1) :=
  ⟨downward f g hk, upward f g hx hk⟩

end Interlacing

section Limits

omit [DecidableEq I]

/-- A precise endpoint for the kth frequency. The offset discards the initial
cutoffs where the kth frequency might not yet exist. -/
def endpoint (f : ∀ n, Model A R b x r n) (k : ℕ) : ℝ :=
  ⨅ n, (f (n + (k+1))).value k

theorem endpoint_limit (f : ∀ n, Model A R b x r n) (k : ℕ) :
    Tendsto (fun n => (f n).value k) atTop (𝓝 (endpoint f k)) := by
  apply (tendsto_add_atTop_iff_nat (k+1)).mp
  apply tendsto_atTop_ciInf
  · apply antitone_nat_of_succ_le
    intro n
    rw [Nat.add_right_comm n 1]
    exact downward _ _ (by omega)
  · refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (f _).nonneg k

theorem endpoint_le (f : ∀ n, Model A R b x r n) {k n : ℕ} (hk : k < r+n) :
    endpoint f k ≤ (f n).value k := by
  apply le_of_tendsto (endpoint_limit f k)
  filter_upwards [eventually_ge_atTop n] with m hm
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact le_trans (downward _ _ (by omega)) ih

theorem ordered_limit (f : ∀ n, Model A R b x r n) : Monotone (endpoint f) := by
  intro i j hij
  apply le_of_tendsto_of_tendsto (endpoint_limit f i) (endpoint_limit f j)
  filter_upwards [eventually_gt_atTop j] with n hn
  exact (f n).order (show (⟨i, by omega⟩ : Fin (r+n)) ≤ ⟨j, by omega⟩ from hij)

end Limits

section Assembly

/-- Reindex the normalized coordinates back to the vehicle and tank blocks. -/
theorem model_modes (e : I ≃ Fin r) (f : Model A R b x r n) :
    Modes A R (rows b n) (cut x n) (fun i => f.value (e i))
      (cut (fun j => f.value (r+j)) n) := by
  let P := positions e n
  have hd : Sum.elim (fun i => f.value (e i)) (cut (fun j => f.value (r+j)) n) =
      cut f.value (r+n) ∘ P := by
    funext i
    cases i <;> simp [P, positions, cut]
  refine ⟨f.U.submatrix P id, ?_, ?_⟩
  · rw [transpose_submatrix, submatrix_mul_equiv]
    exact f.kinetic
  · rw [hd, ← submatrix_diagonal_equiv, transpose_submatrix,
      submatrix_mul_equiv, submatrix_mul_equiv]
    exact f.potential

/-- Every choice of finite ordered diagonalizations supplies the hypotheses
for the infinite product and shift arguments. -/
theorem sections_of_models (e : I ≃ Fin r) (f : ∀ n, Model A R b x r n)
    (ha : A.PosDef) (hx : ∀ i, 0 < x i) (ho : Monotone x) (hu : Tendsto x atTop atTop)
    (hb : ∀ i j, Summable (fun k => b k i * b k j)) :
    Sections A R b x (fun i => endpoint f (r+i)) (fun n j => (f n).value (e j))
      (fun n i => (f n).value (r+i)) (fun j => endpoint f (e j)) where
  pos := hx
  mono := ho
  unbounded := hu
  inertia := ha.det_pos.ne'
  gram := hb
  modes n := model_modes e (f n)
  order n := by
    intro i j hij
    exact (f n).order (show (⟨r+i.val, by omega⟩ : Fin (r+n)) ≤
      ⟨r+j.val, by omega⟩ from Nat.add_le_add_left hij _)
  before n j i := (f n).order (show (⟨(e j).val, by omega⟩ : Fin (r+n)) ≤
      ⟨r+i.val, by omega⟩ from Nat.le_trans (e j).isLt.le (Nat.le_add_right _ _))
  nonneg n _ := (f n).nonneg _
  headLimit _ := endpoint_limit f _
  limit _ := endpoint_limit f _

end Assembly

omit [DecidableEq I] in
/-- A rigid kernel forces the first c entries to vanish. -/
theorem vehicle_zeros (f : Model A R b x r n) (ha : A.PosDef) {c : ℕ}
    (E : (Fin c → ℝ) →ₗ[ℝ] (I → ℝ)) (hinj : Function.Injective E)
    (hker : ∀ u, R *ᵥ E u = 0) {k : ℕ} (hk : k < c) (hc : c ≤ r) :
    f.value k = 0 := by
  apply le_antisymm _ (f.nonneg _)
  by_contra! hp
  let F : (Fin c → ℝ) →ₗ[ℝ] Coord I n :=
    LinearMap.pi (Sum.elim (fun j => (LinearMap.proj j).comp E) (fun _ => 0))
  have he (u : Fin c → ℝ) : F u ∘ Sum.inl = E u := rfl
  have h := f.bound (k := k) (by omega) F (q := 0) 0 (by
    intro u hu _
    have hn : E u ≠ 0 := fun e => hu (hinj (e.trans (map_zero E).symm))
    have hA : 0 < energy A (E u) := by
      simpa [energy] using ha.dotProduct_mulVec_pos hn
    have hR : energy R (E u) = 0 := by rw [energy, hker, dotProduct_zero]
    rw [stiffness_energy, mass_energy, he, hR]
    have h0 : ∀ i : Fin n, F u (.inr i) = 0 := fun _ => rfl
    simp only [h0, zero_pow (by decide : 2 ≠ 0), mul_zero, sum_const_zero, add_zero]
    exact mul_pos hp (add_pos_of_pos_of_nonneg hA (sum_nonneg fun _ _ => sq_nonneg _)))
  omega

omit [Fintype I] [DecidableEq I] in
/-- Square summability suffices for every cross entry. -/
theorem gram_summable (hb : ∀ i, Summable (fun k => (b k i)^2)) (i j : I) :
    Summable (fun k => b k i * b k j) := by
  apply ((hb i).add (hb j)).of_norm_bounded
  intro k
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (b k i + b k j), sq_nonneg (b k i - b k j),
    sq_nonneg (b k i), sq_nonneg (b k j)]

omit [Fintype I] [DecidableEq I] in
/-- The limiting Gram matrix is positive semidefinite. -/
theorem gram_nonneg {D : Square I} (hd : ∀ i j,
    HasSum (fun k => b k i * b k j) (D i j - A i j)) : (D - A).PosSemidef := by
  have ht : Tendsto (fun n => (rows b n)ᵀ * rows b n) atTop (𝓝 (D - A)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    refine (hd i j).tendsto_sum_nat.congr fun n => ?_
    rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]
    rfl
  apply isClosed_setOfPred_posSemidef.mem_of_tendsto ht
  exact Eventually.of_forall fun n => by
    simpa only [Set.mem_ofPred_eq, conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (rows b n)

/-- Three cyclic directions. No spectral data enter the construction. -/
theorem sections_three {A : Square Three} {b : ℕ → Three → ℝ}
    (ha : A.PosDef) (hx : ∀ i, 0 < x i) (ho : Monotone x) (hu : Tendsto x atTop atTop)
    (hb : ∀ i, Summable (fun k => (b k i)^2)) :
    ∃ z Z, Sections A 0 b x z 0 Z 0 := by
  let f : ∀ n, Model A 0 b x 3 n := fun n =>
    (model_exists (Equiv.refl Three) ha PosSemidef.zero hx b n).some
  have he := sections_of_models (Equiv.refl Three) f ha hx ho hu (gram_summable hb)
  have hz (n : ℕ) (j : Three) : (f n).value j = 0 :=
    vehicle_zeros (f n) ha (LinearMap.id : (Three → ℝ) →ₗ[ℝ] (Three → ℝ))
      Function.injective_id (by simp) j.isLt le_rfl
  have hn (j : Three) : endpoint f j = 0 :=
    tendsto_nhds_unique_of_eventuallyEq (endpoint_limit f j) tendsto_const_nhds
      (Eventually.of_forall fun n => hz n j)
  have hw : (fun n (j : Three) => (f n).value ((Equiv.refl Three) j)) = 0 :=
    funext fun n => funext (hz n)
  have hw' : (fun j : Three => endpoint f ((Equiv.refl Three) j)) = 0 := funext hn
  rw [hw, hw'] at he
  exact ⟨_, _, he⟩

theorem restoring_nonneg {K : Square Three} (hk : K.PosDef) :
    (restoring K).PosSemidef := by
  let _ := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hk.det_pos.ne')
  simpa [restoring] using (PosDef.fromBlocks₂₂ (A := (0 : Square Three)) 0 hk).mpr
    (by simpa using (PosSemidef.zero : (0 : Square Three).PosSemidef))

/-- Six directions, with three cyclic zeros, the three restored modes and
the infinite tail. No cyclic-restored mass block is set to zero. -/
theorem sections_six {A : Square Six} {K : Square Three} {b : ℕ → Six → ℝ}
    (ha : A.PosDef) (hk : K.PosDef) (hx : ∀ i, 0 < x i) (ho : Monotone x)
    (hu : Tendsto x atTop atTop) (hb : ∀ i, Summable (fun k => (b k i)^2)) :
    ∃ (v : Three → ℝ) (V : ℕ → Three → ℝ) (z : ℕ → ℝ) (Z : ℕ → ℕ → ℝ),
      (∀ n, Monotone (V n)) ∧
      Sections A (restoring K) b x z (fun n => head6 (V n)) Z (head6 v) := by
  let e : Six ≃ Fin 6 := finSumFinEquiv
  let f : ∀ n, Model A (restoring K) b x 6 n := fun n =>
    (model_exists e ha (restoring_nonneg hk) hx b n).some
  have he := sections_of_models e f ha hx ho hu (gram_summable hb)
  let E : (Three → ℝ) →ₗ[ℝ] (Six → ℝ) :=
    LinearMap.pi (Sum.elim (fun j => LinearMap.proj j) (fun _ => 0))
  have hi : Function.Injective E := fun _ _ h => funext fun j => congrFun h (.inl j)
  have hker (u : Three → ℝ) : restoring K *ᵥ E u = 0 := by
    ext j
    cases j <;> simp [E, restoring, mulVec, dotProduct, Fintype.sum_sum_type]
  have hz (n : ℕ) (j : Three) : (f n).value j = 0 :=
    vehicle_zeros (f n) ha E hi hker j.isLt (by decide)
  have hn (j : Three) : endpoint f j = 0 :=
    tendsto_nhds_unique_of_eventuallyEq (endpoint_limit f j) tendsto_const_nhds
      (Eventually.of_forall fun n => hz n j)
  let V := fun n (j : Three) => (f n).value (3 + j.val)
  let v := fun j : Three => endpoint f (3 + j.val)
  have hw : (fun n j => (f n).value (e j)) = fun n => head6 (V n) := by
    funext n j
    cases j with
    | inl i => exact hz n i
    | inr i => rfl
  have hw' : (fun j => endpoint f (e j)) = head6 v := by
    funext j
    cases j with
    | inl i => exact hn i
    | inr i => rfl
  rw [hw, hw'] at he
  refine ⟨v, V, _, _, ?_, he⟩
  intro n i j hij
  exact (f n).order (show (⟨3+i.val, by omega⟩ : Fin (6+n)) ≤
    ⟨3+j.val, by omega⟩ from Nat.add_le_add_left hij _)

section Consequences

/-- No prior determinant sign or finite modal witnesses are required for Law 4.2. -/
theorem cyclic_rules {dry impulse zhuk surface : Square Three} {ρ g : ℝ} (hg : 0 < g)
    {b : ℕ → Three → ℝ} (ha : (dry + impulse).PosDef)
    (hx : ∀ i, 0 < x i) (ho : Monotone x) (hu : Tendsto x atTop atTop)
    (hm : Moments (dry + impulse) (dry + zhuk) ((ρ / g) • surface) b x) :
    ∃ z Z, Sections (dry + impulse) 0 b x z 0 Z 0 ∧
      (∀ i, x i ≤ z i) ∧
      HasProd (fun i => z i / x i) ((dry + zhuk).det / (dry + impulse).det) ∧
      HasSum (fun i => (x i)⁻¹ - (z i)⁻¹) (ρ / g * ((dry + zhuk)⁻¹ * surface).trace) := by
  obtain ⟨z, Z, he⟩ := sections_three (b := b) ha hx ho hu (fun i => by
    simpa only [sq] using (hm.total i i).summable)
  have hd := ha.add_posSemidef (gram_nonneg hm.total)
  rw [add_sub_cancel] at hd
  exact ⟨z, Z, he, law42 hg he hm (div_pos hd.det_pos ha.det_pos)⟩

/-- Law 4.3 from the full inertia and the effective stiffness. The cyclic Gram
identity already supplies square summability on the cyclic coordinates. -/
theorem restored_rules {dry impulse : Square Six} {K zhuk : Square Three} {b : ℕ → Six → ℝ}
    (ha : (dry + impulse).PosDef) (hk : K.PosDef)
    (hx : ∀ i, 0 < x i) (ho : Monotone x) (hu : Tendsto x atTop atTop)
    (hb : ∀ j : Three, Summable (fun i => (b i (.inr j))^2))
    (hm : ∀ i j : Three, HasSum (fun k => b k (.inl i) * b k (.inl j))
      (zhuk i j - cyclicBlock impulse i j)) :
    ∃ (v : Three → ℝ) (V : ℕ → Three → ℝ) (z : ℕ → ℝ) (Z : ℕ → ℕ → ℝ),
      Sections (dry + impulse) (restoring K) b x z (fun n => head6 (V n)) Z (head6 v) ∧
      (∀ n, Monotone (V n)) ∧ Monotone v ∧ (∀ j, 0 < v j) ∧ (∀ j i, v j ≤ z i) ∧
      (∀ i, x i ≤ z i) ∧ Monotone z ∧ Tendsto z atTop atTop ∧
      ∃ p, HasProd (fun i => z i / x i) p ∧ (∏ j, v j) * p =
        (cyclicBlock dry + zhuk).det * K.det / (dry + impulse).det := by
  have hg : ∀ j, Summable fun i => b i j ^ 2 := by
    rintro (j|j)
    · simpa only [sq] using (hm j j).summable
    · exact hb j
  obtain ⟨v, V, z, Z, hV, he⟩ := sections_six ha hk hx ho hu hg
  have hd : (cyclicBlock dry + cyclicBlock impulse).PosDef := ha.submatrix Sum.inl_injective
  have ht := hd.add_posSemidef (gram_nonneg (b := fun k j => b k (.inl j)) hm)
  rw [add_assoc, add_sub_cancel] at ht
  refine ⟨v, V, z, Z, he, hV, ?_, law43 he hm
    (div_pos (mul_pos ht.det_pos hk.det_pos) ha.det_pos)⟩
  intro i j hij
  exact le_of_tendsto_of_tendsto' (he.headLimit (.inr i)) (he.headLimit (.inr j))
    (fun n => hV n hij)

end Consequences

omit [DecidableEq I] in
/-- For a fixed size, sorted frequencies are independent of the diagonalizer,
including at multiple eigenvalues. -/
theorem same_values (f g : Model A R b x r n) {k : ℕ} (hk : k < r+n) :
    f.value k = g.value k := by
  suffices ∀ a b' : Model A R b x r n, a.value k ≤ b'.value k from
    le_antisymm (this f g) (this g f)
  intro a b'
  by_contra! he
  have h := a.bound hk (b'.low (k+1)) (q := 0) 0 (by
    intro u hu _
    refine b'.low_lt hk ?_ hu
    intro i hi
    exact lt_of_le_of_lt (b'.order (show (⟨i, by omega⟩ : Fin (r+n)) ≤ ⟨k, hk⟩
      from Nat.le_of_lt_succ hi)) he)
  omega

omit [DecidableEq I] in
theorem endpoint_unique (f g : ∀ n, Model A R b x r n) :
    endpoint f = endpoint g := by
  funext k
  apply tendsto_nhds_unique_of_eventuallyEq (endpoint_limit f k) (endpoint_limit g k)
  filter_upwards [eventually_gt_atTop k] with n hn
  exact same_values _ _ (by omega)

omit [DecidableEq I] in
/-- A strict variational characterization independent of sorted coordinates.
The limiting kth value is below t precisely when some finite section
has a (k+1)-dimensional family with stiffness strictly below t times mass. -/
theorem endpoint_lt_iff (f : ∀ n, Model A R b x r n) (k : ℕ) (t : ℝ) :
    endpoint f k < t ↔
      ∃ n, k < r+n ∧ ∃ F : (Fin (k+1) → ℝ) →ₗ[ℝ] Coord I n,
        ∀ u, u ≠ 0 → energy (stiffness R (cut x n)) (F u) <
          t * energy (mass A (rows b n)) (F u) := by
  constructor
  · intro h
    obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop k).and
      ((endpoint_limit f k).eventually (gt_mem_nhds h))).exists
    have hk : k < r+n := by omega
    refine ⟨n, hk, (f n).low (k+1), fun u hu => (f n).low_lt hk ?_ hu⟩
    intro j hj
    exact lt_of_le_of_lt ((f n).order (show (⟨j, by omega⟩ : Fin (r+n)) ≤ ⟨k, hk⟩
      from Nat.le_of_lt_succ hj)) he
  · rintro ⟨n, hk, F, hF⟩
    apply lt_of_le_of_lt (endpoint_le f hk)
    by_contra! h
    have hi := (f n).bound hk F (q := 0) 0 (by
      intro u hu _
      have hmass : 0 ≤ energy (mass A (rows b n)) (F u) := by
        unfold energy
        conv_rhs => rw [(f n).kinetic]
        rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        exact sum_nonneg fun _ _ => mul_self_nonneg _
      exact (hF u hu).trans_le (mul_le_mul_of_nonneg_right h hmass))
    omega

namespace Tests

/-- A geometric family with no zero coupling rows. -/
def pole (i : ℕ) : ℝ := 2^i
def amp (i : ℕ) : ℝ := (1/2)^i
def uniform (a : ℝ) : Square Three := Matrix.of fun _ _ => a

private theorem pole_pos (i : ℕ) : 0 < pole i := by unfold pole; positivity
private theorem pole_mono : Monotone pole := (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).monotone
private theorem pole_limit : Tendsto pole atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

private theorem mass_sum : HasSum (fun i => amp i * amp i) (4/3) := by
  convert hasSum_geometric_of_lt_one (r := 1/4) (by norm_num) (by norm_num) using 1
  · funext i
    simp only [amp, ← mul_pow]
    norm_num
  · norm_num

private theorem moment_sum : HasSum (fun i => (pole i)⁻¹ * (amp i * amp i)) (8/7) := by
  convert hasSum_geometric_of_lt_one (r := 1/8) (by norm_num) (by norm_num) using 1
  · funext i
    unfold amp pole
    rw [← inv_pow, ← mul_pow, ← mul_pow]
    norm_num
  · norm_num

private theorem total_det : (1 + uniform (4/3)).det = 5 := by
  norm_num [det_fin_three, uniform, Matrix.one_apply]

private theorem total_trace :
    ((1 + uniform (4/3))⁻¹ * uniform (8/7)).trace = 24/35 := by
  have he : (1 + uniform (4/3)) * uniform (8/35) = uniform (8/7) := by
    rw [Matrix.add_mul, Matrix.one_mul]
    ext i j
    norm_num [Matrix.mul_apply, uniform, Three]
  rw [← he, ← Matrix.mul_assoc, nonsing_inv_mul _ (by rw [total_det]; norm_num),
    Matrix.one_mul]
  norm_num [Matrix.trace, uniform, Three]

/-- Every line is coupled. Both the unshifted product and reciprocal sum are nontrivial. -/
theorem cyclic :
    ∃ z Z, Sections 1 0 (fun i (_ : Three) => amp i) pole z 0 Z 0 ∧
      HasProd (fun i => z i / pole i) 5 ∧
      HasSum (fun i => (pole i)⁻¹ - (z i)⁻¹) (24/35) := by
  have hm : Moments 1 (1 + uniform (4/3)) (uniform (8/7)) (fun i _ => amp i) pole := by
    constructor
    · intro i j
      rw [Matrix.add_apply, add_sub_cancel_left]
      exact mass_sum
    · exact fun _ _ => moment_sum
  obtain ⟨z, Z, s, _, hp, ht⟩ := cyclic_rules (dry := 1) (impulse := 0)
    (zhuk := uniform (4/3)) (surface := uniform (8/7)) (ρ := 1) (g := 1)
    (b := fun i _ => amp i) one_pos (by rw [add_zero]; exact PosDef.one)
    pole_pos pole_mono pole_limit (by simpa using hm)
  simp only [add_zero, total_det, det_one, div_one, total_trace, one_mul] at s hp ht
  exact ⟨z, Z, s, hp, ht⟩

open Sloshing.Vehicle.Examples

/-- All cyclic and both rotational components are active. There is no heave component. -/
def coupling (i : ℕ) (j : Six) : ℝ := if j = Sum.inr 0 then 0 else amp i

private theorem dry_positive (L : Square Three) : (dry L).PosDef := by
  have hu : IsUnit (shear L) := by rw [isUnit_iff_isUnit_det]; simp [shear]
  have hi := (PosDef.one : (1 : Square Six).PosDef).conjTranspose_mul_mul_same
    (mulVec_injective_of_isUnit hu)
  simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, dry] using hi

/-- An arbitrary mixed block, a non-unit restored stiffness, and infinitely
many coupled modes. All three bare frequencies are two. -/
theorem restored (L : Square Three) :
    ∃ (v : Three → ℝ) (V : ℕ → Three → ℝ) (z : ℕ → ℝ) (Z : ℕ → ℕ → ℝ) (p : ℝ),
      Sections (dry L) (restoring (2 • (1 : Square Three))) coupling pole z
        (fun n => head6 (V n)) Z (head6 v) ∧
      (∀ i, 0 < v i) ∧ HasProd (fun i => z i / pole i) p ∧ (∏ i, v i) * p = 40 := by
  let K := diagonal (fun _ : Three => (2 : ℝ))
  have hk : K.PosDef := PosDef.diagonal (by intro i; norm_num)
  have hb (j : Three) : Summable (fun i => (coupling i (.inr j))^2) := by
    by_cases e : j = 0
    · simp [coupling, e]
    · simpa [coupling, e, sq] using mass_sum.summable
  have hm (i j : Three) : HasSum (fun k => coupling k (.inl i) * coupling k (.inl j))
      (uniform (4/3) i j - cyclicBlock 0 i j) := by
    simpa [coupling, uniform, cyclicBlock] using mass_sum
  obtain ⟨v, V, z, Z, s, _, _, hv, _, _, _, _, p, hp, he⟩ :=
    restored_rules (dry := dry L) (impulse := 0) (zhuk := uniform (4/3))
      (by rw [add_zero]; exact dry_positive L) hk pole_pos pole_mono pole_limit hb hm
  have hd : K.det = 8 := by norm_num [K, Three]
  have hu : K = 2 • (1 : Square Three) := by
    ext i j
    by_cases e : i = j <;> simp [K, e]
  rw [add_zero, hu] at s
  rw [add_zero, dry_det, (dry_blocks L).1, total_det, hd] at he
  exact ⟨v, V, z, Z, p, s, hv, hp, by norm_num at he; exact he⟩

end Tests

end Sloshing.Galerkin
