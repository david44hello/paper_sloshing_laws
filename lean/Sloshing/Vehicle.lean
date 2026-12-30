-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Sloshing.Definitions

@[expose] public section
noncomputable section
namespace Sloshing.Vehicle

/-!
# Moving tanks

All frequencies in this file are squared. We work in the coordinates in which the
stiffness is block diagonal. The rows of the coupling matrix are the sheared
couplings. In particular the mass matrix contains the Gram matrix of these rows.
-/

open Filter Topology Matrix Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

variable {A R : Square ι} {B : Matrix (Fin N) ι ℝ}
  {a y : Fin N → ℝ} {w : ι → ℝ}

theorem det_mass (A : Square ι) (B : Matrix (Fin N) ι ℝ) :
    (mass A B).det = A.det := by
  simp [mass]

theorem Modes.det_pencil (h : Modes A R B a w y) (t : ℝ) :
    (stiffness R a + t • mass A B).det =
      A.det * ((∏ j, (w j + t)) * ∏ i, (y i + t)) := by
  obtain ⟨V, hM, hK⟩ := h
  have hd : diagonal (fun i => Sum.elim w y i + t) =
      diagonal (Sum.elim w y) + t • (1 : Square (ι ⊕ Fin N)) := by
    ext i j
    by_cases e : i = j <;> simp [e]
  have hm := det_mass A B
  rw [hM, det_mul, det_transpose] at hm
  rw [hM, hK, show Vᵀ * diagonal (Sum.elim w y) * V + t • (Vᵀ * V) =
      Vᵀ * diagonal (fun i => Sum.elim w y i + t) * V by
        rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one],
      det_mul, det_mul, det_transpose, det_diagonal, Fintype.prod_sum_type, ← hm]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

/-- Effective inertia on the negative spectral axis. -/
def effective (A : Square ι) (B : Matrix (Fin N) ι ℝ) (a : Fin N → ℝ) (t : ℝ) :
    Square ι :=
  A + Bᵀ * diagonal (fun i => a i / (a i + t)) * B

omit [Fintype ι] [DecidableEq ι] in
theorem effective_apply (t : ℝ) (i j : ι) :
    effective A B a t i j = A i j +
      ∑ k, a k / (a k + t) * (B k i * B k j) := by
  rw [effective, Matrix.add_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  congr 1
  exact sum_congr rfl fun k _ => by ring

private theorem inv_diag {v : Fin N → ℝ} (hv : ∀ i, v i ≠ 0) :
    (diagonal v)⁻¹ = diagonal (fun i => (v i)⁻¹) := by
  apply inv_eq_right_inv
  rw [diagonal_mul_diagonal]
  simp [hv, diagonal_one]

/-- Schur elimination of the fluid coordinates. The identity holds away from all poles,
including on the real gaps between them. -/
theorem det_schur (A R : Square ι) (B : Matrix (Fin N) ι ℝ) (a : Fin N → ℝ) (t : ℝ)
    (ha : ∀ i, a i + t ≠ 0) :
    (stiffness R a + t • mass A B).det =
      (∏ i, (a i + t)) * (R + t • effective A B a t).det := by
  let D := diagonal (fun i => a i + t)
  have hD : diagonal a + t • (1 : Square (Fin N)) = D := by
    ext i j
    by_cases e : i = j <;> simp [D, e]
  let _ : Invertible D := invertibleOfIsUnitDet D (isUnit_iff_ne_zero.mpr (by
    dsimp only [D]
    rw [det_diagonal]
    exact prod_ne_zero_iff.mpr fun i _ => ha i))
  rw [stiffness, mass, fromBlocks_smul, fromBlocks_add, zero_add, zero_add, hD,
    det_fromBlocks₂₂, invOf_eq_nonsing_inv]
  dsimp only [D]
  rw [det_diagonal, inv_diag ha]
  congr 2
  ext i j
  rw [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.mul_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, effective_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    mul_add, mul_sum]
  rw [add_sub_assoc, add_sub_assoc, ← sum_sub_distrib]
  congr 2
  exact sum_congr rfl fun k _ => by field_simp [ha k]; ring

/-- A comparison of the two factorizations at an arbitrary negative parameter. -/
theorem Modes.shifted (h : Modes A R B a w y) {t : ℝ} (ha : ∀ i, a i + t ≠ 0) :
    A.det * (∏ j, (w j + t)) * (∏ i, (y i + t) / (a i + t)) =
      (R + t • effective A B a t).det := by
  have he := h.det_pencil t
  rw [det_schur _ _ _ _ _ ha] at he
  rw [prod_div_distrib, ← mul_div_assoc, div_eq_iff (prod_ne_zero_iff.mpr fun i _ => ha i),
    mul_assoc, ← he, mul_comm]

private theorem det_affine (X Y : Square ι) (hX : X.det ≠ 0) (t : ℝ) :
    (X + t • Y).det = X.det * (1 + t • (X⁻¹ * Y)).det := by
  rw [← det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hX), Matrix.one_mul]

/-- First variation at the identity, obtained from the polynomial expansion. -/
theorem det_slope (X : Square ι) :
    Tendsto (fun t : ℝ => ((1 + t • X).det - 1) / t) (𝓝[>] 0) (𝓝 X.trace) := by
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℝ, ∀ t : ℝ,
      (1 + t • X).det = 1 + X.trace * t + p.eval t * t ^ 2 :=
    ⟨_, fun t => det_one_add_smul t X⟩
  have hl : Continuous (fun t => X.trace + p.eval t * t) := by fun_prop
  have ht := hl.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0) |>.tendsto
  simp only [mul_zero, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [hp]
  field_simp
  ring

/-- In a purely cyclic system the other Schur complement leaves an affine
pencil on the tank coordinates alone. -/
theorem Modes.cyclic_det (h : Modes A 0 B a 0 y)
    (hG : (A + Bᵀ * B).det ≠ 0) (t : ℝ) (ht : t ≠ 0) :
    A.det * (diagonal y + t • (1 : Square (Fin N))).det =
      (A + Bᵀ * B).det *
        (diagonal a + t • (1 - B * (A + Bᵀ * B)⁻¹ * Bᵀ)).det := by
  let G := A + Bᵀ * B
  let _ : Invertible G := invertibleOfIsUnitDet G (isUnit_iff_ne_zero.mpr hG)
  have he := h.det_pencil t
  have hy : diagonal y + t • (1 : Square (Fin N)) = diagonal (fun i => y i + t) := by
    ext i j
    by_cases e : i = j <;> simp [e]
  let E : Square ι := t • 1
  have hf : (stiffness 0 a + t • mass A B) =
      fromBlocks E 0 0 (1 : Square (Fin N)) *
      fromBlocks G Bᵀ (t • B) (diagonal a + t • 1) := by
    simp [mass, stiffness, fromBlocks_smul, fromBlocks_add, fromBlocks_multiply, E, G]
  rw [hf, det_mul, det_fromBlocks_zero₂₁, det_one, mul_one, det_fromBlocks₁₁,
    invOf_eq_nonsing_inv, Matrix.smul_mul, Matrix.smul_mul, add_sub_assoc, ← smul_sub] at he
  simp only [E, det_smul, det_one, mul_one, Pi.zero_apply, zero_add, prod_const,
    card_univ] at he
  rw [hy, det_diagonal]
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card ι) ht)
  rw [← mul_assoc, mul_comm _ A.det, mul_assoc]
  exact he.symm

/-- Equality of normalized determinants away from zero determines both the
constant term and the linear coefficient. -/
private theorem compare_coeffs (X Y : Square ι) {c d : ℝ} (hc : c ≠ 0)
    (h : ∀ t : ℝ, t ≠ 0 → c * (1 + t • X).det = d * (1 + t • Y).det) :
    c = d ∧ X.trace = Y.trace := by
  have lim (b : ℝ) (Z : Square ι) :
      Tendsto (fun t : ℝ => b * (1 + t • Z).det) (𝓝[>] 0) (𝓝 b) := by
    have hl : Continuous (fun t : ℝ => b * (1 + t • Z).det) := by
      exact continuous_const.mul (continuous_const.add
        (continuous_id.smul continuous_const)).matrix_det
    simpa using hl.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0) |>.tendsto
  have he : c = d := tendsto_nhds_unique_of_eventuallyEq (lim c X) (lim d Y) (by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact h t ht.ne')
  subst d
  refine ⟨rfl, tendsto_nhds_unique_of_eventuallyEq (det_slope X) (det_slope Y) ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [mul_left_cancel₀ hc (h t ht.ne')]

/-- Both finite cyclic rules, including the reciprocal shift as a trace. -/
theorem Modes.cyclic (h : Modes A 0 B a 0 y) (ha : ∀ i, 0 < a i)
    (hy : ∀ i, 0 < y i) (hA : A.det ≠ 0) (hG : (A + Bᵀ * B).det ≠ 0) :
    (∏ i, y i / a i) = (A + Bᵀ * B).det / A.det ∧
    (∑ i, (a i)⁻¹ - ∑ i, (y i)⁻¹) =
      ((A + Bᵀ * B)⁻¹ * (Bᵀ * diagonal (fun i => (a i)⁻¹) * B)).trace := by
  have dn (x : Fin N → ℝ) (hx : ∀ i, 0 < x i) : (diagonal x).det ≠ 0 :=
    by rw [det_diagonal]; exact (prod_pos fun i _ => hx i).ne'
  have aux := fun t ht => h.cyclic_det hG t ht
  simp only [det_affine _ _ (dn a ha), det_affine _ _ (dn y hy), Matrix.mul_one,
    ← mul_assoc] at aux
  obtain ⟨hp, hs⟩ := compare_coeffs _ _ (mul_ne_zero hA (dn y hy)) aux
  rw [det_diagonal, det_diagonal] at hp
  rw [inv_diag (fun i => (hy i).ne'), inv_diag (fun i => (ha i).ne'), trace_diagonal,
    Matrix.mul_sub, Matrix.mul_one, trace_sub, trace_diagonal] at hs
  constructor
  · rw [prod_div_distrib, div_eq_div_iff (prod_pos fun i _ => ha i).ne' hA]
    exact (mul_comm _ _).trans hp
  · rw [hs, sub_sub_cancel, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm _ (A + Bᵀ * B)⁻¹]

/-- A dimension argument for a diagonal quadratic form. The indicated coordinates
must distinguish all vectors in a strictly positive subspace. -/
private theorem inertia_bound {J L H : Type} [Fintype J] [Fintype L] [Fintype H]
    [DecidableEq J] [DecidableEq L] (T : Matrix J L ℝ) (g : H → J)
    (v : J → ℝ) (u : L → ℝ) (hu : ∀ i, 0 < u i)
    (hv : ∀ j, j ∉ Set.range g → v j ≤ 0)
    (he : Tᵀ * diagonal v * T = diagonal u) : Fintype.card L ≤ Fintype.card H := by
  let P := (T.submatrix g id).mulVecLin
  suffices Function.Injective P by
    simpa using LinearMap.finrank_le_finrank_of_injective this
  apply (injective_iff_map_eq_zero P).mpr
  intro x hx
  by_contra hn
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hn
  have hp : 0 < x ⬝ᵥ diagonal u *ᵥ x := by
    simp only [dotProduct, mulVec_diagonal]
    apply sum_pos' (fun i _ => by nlinarith [mul_nonneg (hu i).le (sq_nonneg (x i))])
    exact ⟨k, mem_univ k, by nlinarith [mul_pos (hu k) (sq_pos_of_ne_zero hk)]⟩
  rw [← he, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    ← mulVec_mulVec] at hp
  apply hp.not_ge
  simp only [dotProduct, mulVec_diagonal]
  apply sum_nonpos
  intro j _
  by_cases hj : j ∈ Set.range g
  · obtain ⟨i, rfl⟩ := hj
    have hz : (T *ᵥ x) (g i) = 0 := congrFun hx i
    simp [hz]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (hv j hj) (sq_nonneg ((T *ᵥ x) j))]

/-- With vehicle displacements fixed to zero, the mass form is the identity and
the stiffness form is the original diagonal. Restrict further to any selection of modes. -/
private theorem Modes.compression (h : Modes A R B a w y)
    {L H : Type} [Fintype L] [Fintype H] [DecidableEq L]
    (f : L → Fin N) (hf : Function.Injective f) (g : H → ι ⊕ Fin N) (c s : ℝ)
    (hu : ∀ i, 0 < c + s * a (f i))
    (hv : ∀ j, j ∉ Set.range g → c + s * Sum.elim w y j ≤ 0) :
    Fintype.card L ≤ Fintype.card H := by
  obtain ⟨V, hM, hK⟩ := h
  let T := V.submatrix id (fun i => Sum.inr (f i))
  have hm : Tᵀ * T = 1 := by
    ext i j
    have e := congrFun (congrFun hM (.inr (f i))) (.inr (f j))
    simpa [mass, T, Matrix.mul_apply, Matrix.one_apply, hf.eq_iff] using e.symm
  have hk : Tᵀ * diagonal (Sum.elim w y) * T = diagonal (a ∘ f) := by
    ext i j
    have e := congrFun (congrFun hK (.inr (f i))) (.inr (f j))
    simpa [stiffness, T, Matrix.mul_apply, diagonal_apply, hf.eq_iff] using e.symm
  refine inertia_bound T g _ _ hu hv ?_
  have hd {J : Type} [DecidableEq J] (z : J → ℝ) :
      diagonal (fun i => c + s * z i) = c • (1 : Square J) + s • diagonal z := by
    ext i j
    by_cases e : i = j <;> simp [e]
  rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, hm, hk]
  exact (hd (a ∘ f)).symm

/-- Lower interlacing, with all the vehicle entries listed before the paired tail. -/
theorem Modes.lower (h : Modes A R B a w y) (ha : Monotone a) (hy : Monotone y)
    (hw : ∀ j i, w j ≤ y i) (k : Fin N) : a k ≤ y k := by
  by_contra! hk
  let f : Fin (N - k.val) → Fin N := fun i => ⟨k.val + i.val, by omega⟩
  let g : Fin (N - k.val - 1) → ι ⊕ Fin N :=
    fun i => .inr ⟨k.val + 1 + i.val, by omega⟩
  have hf : Function.Injective f := by
    intro i j e
    have he := congrArg Fin.val e
    simp [f] at he
    exact Fin.ext he
  have hb := h.compression f hf g (-y k) 1 (by
    intro i
    have hle := ha (show k ≤ f i from Nat.le_add_right _ _)
    linarith) (by
    rintro (j|j) hj
    · simpa [sub_eq_neg_add] using sub_nonpos.mpr (hw j k)
    · have hjk : j ≤ k := by
        by_contra! e
        apply hj
        refine ⟨⟨j.val - k.val - 1, by omega⟩, ?_⟩
        simp only [g, Sum.inr.injEq, Fin.ext_iff]
        omega
      simpa [sub_eq_neg_add] using sub_nonpos.mpr (hy hjk))
  simp only [Fintype.card_fin] at hb
  omega

/-- The opposite compression bound for a single vehicle coordinate. -/
theorem Modes.upper (h : Modes A R B a w y) (hc : Fintype.card ι = 1)
    (ha : Monotone a) (hy : Monotone y) (k l : Fin N) (hl : l.val = k.val + 1) :
    y k ≤ a l := by
  by_contra! hk
  let f : Fin (l.val + 1) → Fin N := fun i => ⟨i.val, by omega⟩
  let g : ι ⊕ Fin k.val → ι ⊕ Fin N :=
    Sum.elim Sum.inl (fun i => .inr ⟨i.val, by omega⟩)
  have hf : Function.Injective f := fun _ _ e => Fin.ext (congrArg (Fin.val (n := N)) e)
  have hb := h.compression f hf g (y k) (-1) (by
    intro i
    have hle := ha (show f i ≤ l from Nat.le_of_lt_succ i.isLt)
    linarith) (by
    rintro (j|j) hj
    · exact (hj ⟨.inl j, rfl⟩).elim
    · have hkj : k ≤ j := by
        by_contra! e
        exact hj ⟨.inr ⟨j.val, e⟩, rfl⟩
      simp only [Sum.elim_inr]
      linarith [hy hkj])
  simp only [Fintype.card_fin, Fintype.card_sum, hc] at hb
  omega

section Limits

open Real

private theorem finite_fatou {F : ℕ → ℕ → ℝ} {f : ℕ → ℝ} {s : ℝ}
    (hn : ∀ n i, i < n → 0 ≤ F n i)
    (hf : ∀ i, Tendsto (fun n => F n i) atTop (𝓝 (f i)))
    (hs : Tendsto (fun n => ∑ i ∈ range n, F n i) atTop (𝓝 s)) :
    Summable f ∧ ∑' i, f i ≤ s := by
  have hp : ∀ i, 0 ≤ f i := fun i => ge_of_tendsto (hf i)
    ((eventually_gt_atTop i).mono fun n hi => hn n i hi)
  have hle (k : ℕ) : ∑ i ∈ range k, f i ≤ s := by
    refine le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun i _ => hf i) hs ?_
    filter_upwards [eventually_ge_atTop k] with n hkn
    exact sum_le_sum_of_subset_of_nonneg (range_mono hkn)
      (fun i hi _ => hn n i (mem_range.mp hi))
  have h := summable_of_sum_range_le hp hle
  exact ⟨h, h.tsum_le_of_sum_range_le hle⟩

/-- If the row sums converge and the tails are bounded by vanishing weights
times another nonnegative array of convergent row sums, no mass is lost at infinity. -/
private theorem tight_sum {F G : ℕ → ℕ → ℝ} {f q : ℕ → ℝ} {s d : ℝ}
    (hn : ∀ n i, i < n → 0 ≤ F n i)
    (hf : ∀ i, Tendsto (fun n => F n i) atTop (𝓝 (f i)))
    (hs : Tendsto (fun n => ∑ i ∈ range n, F n i) atTop (𝓝 s))
    (hg : ∀ n i, i < n → 0 ≤ G n i)
    (hd : Tendsto (fun n => ∑ i ∈ range n, G n i) atTop (𝓝 d))
    (hq : Tendsto q atTop (𝓝 0)) (hp : ∀ k, 0 ≤ q k)
    (hb : ∀ n k i, k ≤ i → i < n → F n i ≤ q k * G n i) :
    HasSum f s := by
  obtain ⟨hm, hle⟩ := finite_fatou hn hf hs
  suffices s ≤ ∑' i, f i from (hle.antisymm this) ▸ hm.hasSum
  have h (k : ℕ) : s ≤ (∑ i ∈ range k, f i) + q k * d := by
    refine le_of_tendsto_of_tendsto hs
      ((tendsto_finsetSum _ fun i _ => hf i).add (hd.const_mul (q k))) ?_
    filter_upwards [eventually_ge_atTop k] with n hkn
    calc
      _ = (∑ i ∈ range k, F n i) + ∑ i ∈ range n \ range k, F n i :=
        (add_comm _ _).trans (sum_sdiff (range_mono hkn)) |>.symm
      _ ≤ (∑ i ∈ range k, F n i) + ∑ i ∈ range n \ range k, q k * G n i := by
        apply add_le_add_right
        apply sum_le_sum
        intro i hi
        simp only [Finset.mem_sdiff, mem_range, not_lt] at hi
        exact hb n k i hi.2 hi.1
      _ ≤ _ := by
        rw [← mul_sum]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg sdiff_subset
            (fun i hi _ => hg n i (mem_range.mp hi))) (hp k))
  simpa using ge_of_tendsto (hm.hasSum.tendsto_sum_nat.add (hq.mul_const d))
    (Eventually.of_forall h)

private theorem shift_bounds {x z t : ℝ} (hx : 0 < x) (hz : x ≤ z) (ht : 0 ≤ t) :
    0 ≤ log (z / x) - log ((z + t) / (x + t)) ∧
    log (z / x) - log ((z + t) / (x + t)) ≤ t / x * log (z / x) := by
  have hz' := hx.trans_le hz
  constructor
  · apply sub_nonneg.mpr
    apply log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) hx]
    nlinarith
  · rw [← log_div (by positivity) (by positivity)]
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (one_sub_inv_le_log_of_pos (div_pos hz' hx)) (div_nonneg ht hx.le))
    rw [inv_div]
    field_simp
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hz)]

private theorem inv_bound {x z : ℝ} (hx : 0 < x) (hz : x ≤ z) :
    x⁻¹ - z⁻¹ ≤ 1 / x * log (z / x) := by
  have hz' := hx.trans_le hz
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (one_sub_inv_le_log_of_pos (div_pos hz' hx)) (by positivity))
  rw [inv_div]
  exact le_of_eq (by field_simp)

variable {x z : ℕ → ℝ} {Z : ℕ → ℕ → ℝ}

/-- A triangular array of approximating squared frequencies. No uniform convergence
or convergence of products of the limiting frequencies is required. -/
structure Approximation (x z : ℕ → ℝ) (Z : ℕ → ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < x i
  mono : Monotone x
  unbounded : Tendsto x atTop atTop
  lower : ∀ n i, i < n → x i ≤ Z n i
  conv : ∀ i, Tendsto (fun n => Z n i) atTop (𝓝 (z i))

theorem Approximation.le (h : Approximation x z Z) (i : ℕ) : x i ≤ z i :=
  ge_of_tendsto (h.conv i) ((eventually_gt_atTop i).mono fun n hi => h.lower n i hi)

def ratios (x : ℕ → ℝ) (Z : ℕ → ℕ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ range n, (Z n i + t) / (x i + t)

private theorem Approximation.logs (h : Approximation x z Z) {t p : ℝ} (ht : 0 ≤ t)
    (hp : 0 < p) (hl : Tendsto (ratios x Z t) atTop (𝓝 p)) :
    Tendsto (fun n => ∑ i ∈ range n, log ((Z n i + t) / (x i + t))) atTop (𝓝 (log p)) := by
  apply (hl.log hp.ne').congr
  intro n
  apply log_prod
  intro i hi
  have hx := h.pos i
  have hz := hx.trans_le (h.lower n i (mem_range.mp hi))
  positivity

/-- A two-limit product theorem. A shift to the negative axis discounts high modes.
The logarithmic difference therefore has a uniform tail bound. Sending the shift
to infinity recovers the full logarithm, ruling out a defect in the product. -/
theorem Approximation.product (h : Approximation x z Z) (p : ℝ → ℝ)
    (hp : 0 < p 0) (hl : ∀ t, 0 ≤ t → Tendsto (ratios x Z t) atTop (𝓝 (p t)))
    (hinf : Tendsto p atTop (𝓝 1)) :
    HasProd (fun i => z i / x i) (p 0) := by
  have hn (n i : ℕ) (hi : i < n) : 0 ≤ log (Z n i / x i) :=
    log_nonneg ((one_le_div (h.pos i)).mpr (h.lower n i hi))
  have hf (i : ℕ) : Tendsto (fun n => log (Z n i / x i)) atTop (𝓝 (log (z i / x i))) :=
    ((h.conv i).div_const _).log (div_pos ((h.pos i).trans_le (h.le i)) (h.pos i)).ne'
  have hs := h.logs le_rfl hp (hl 0 le_rfl)
  simp only [add_zero] at hs
  obtain ⟨hm, hle⟩ := finite_fatou hn hf hs
  have hb : log (p 0) ≤ ∑' i, log (z i / x i) := by
    have hlim := tendsto_const_nhds (x := log (p 0)) |>.sub (hinf.log one_ne_zero)
    rw [log_one, sub_zero] at hlim
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 0, hinf.eventually (lt_mem_nhds zero_lt_one)]
      with t ht hpt
    have hshift := h.logs ht hpt (hl t ht)
    have hrow := hs.sub hshift
    simp only [← sum_sub_distrib] at hrow
    have hdiff : HasSum (fun i => log (z i / x i) - log ((z i + t) / (x i + t)))
        (log (p 0) - log (p t)) := by
      refine tight_sum (q := fun k => t / x k) ?_ ?_ hrow hn hs
        (tendsto_const_nhds.div_atTop h.unbounded) (fun k => div_nonneg ht (h.pos k).le) ?_
      · exact fun n i hi => (shift_bounds (h.pos i) (h.lower n i hi) ht).1
      · intro i
        have hx := h.pos i
        have hz := hx.trans_le (h.le i)
        exact (hf i).sub (((h.conv i).add_const t).div_const _ |>.log (by positivity))
      · intro n k i hki hi
        exact (shift_bounds (h.pos i) (h.lower n i hi) ht).2.trans
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left ht (h.pos k) (h.mono hki))
            (hn n i hi))
    exact hasSum_le (fun i => sub_le_self _ (log_nonneg
      ((one_le_div (add_pos_of_pos_of_nonneg (h.pos i) ht)).mpr
        (add_le_add_left (h.le i) t)))) hdiff hm.hasSum
  have he := Real.hasProd_of_hasSum_log (f := fun i => z i / x i)
    (fun i => div_pos ((h.pos i).trans_le (h.le i)) (h.pos i)) hm.hasSum
  rwa [hle.antisymm hb, exp_log hp] at he

theorem Approximation.reciprocals (h : Approximation x z Z) {p s : ℝ}
    (hp : 0 < p) (hl : Tendsto (ratios x Z 0) atTop (𝓝 p))
    (hr : Tendsto (fun n => ∑ i ∈ range n, ((x i)⁻¹ - (Z n i)⁻¹)) atTop (𝓝 s)) :
    HasSum (fun i => (x i)⁻¹ - (z i)⁻¹) s := by
  have hs := h.logs le_rfl hp hl
  simp only [add_zero] at hs
  have hn (n i : ℕ) (hi : i < n) : 0 ≤ log (Z n i / x i) :=
    log_nonneg ((one_le_div (h.pos i)).mpr (h.lower n i hi))
  refine tight_sum (q := fun k => 1 / x k) ?_ ?_ hr hn hs
    (tendsto_const_nhds.div_atTop h.unbounded) (fun k => by have := h.pos k; positivity) ?_
  · exact fun n i hi => sub_nonneg.mpr (one_div_le_one_div_of_le (h.pos i)
      (h.lower n i hi) |>.trans_eq' (one_div _) |>.trans_eq (one_div _))
  · exact fun i => tendsto_const_nhds.sub ((h.conv i).inv₀ ((h.pos i).trans_le (h.le i)).ne')
  · intro n k i hk hi
    exact (inv_bound (h.pos i) (h.lower n i hi)).trans (mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (h.pos k) (h.mono hk)) (hn n i hi))

end Limits

variable {b : ℕ → ι → ℝ} {x z : ℕ → ℝ} {W : ℕ → ι → ℝ} {Z : ℕ → ℕ → ℝ}

theorem Sections.approx (h : Sections A R b x z W Z w) : Approximation x z Z where
  pos := h.pos
  mono := h.mono
  unbounded := h.unbounded
  lower n i hi := (h.modes n).lower (fun _ _ e => h.mono e) (h.order n)
    (h.before n) ⟨i, hi⟩
  conv := h.limit

theorem Sections.interlace (h : Sections A R b x z W Z w) :
    (∀ i, x i ≤ z i) ∧ Monotone z ∧ Tendsto z atTop atTop := by
  refine ⟨h.approx.le, ?_, tendsto_atTop_mono h.approx.le h.unbounded⟩
  intro i j hij
  refine le_of_tendsto_of_tendsto (h.limit i) (h.limit j) ?_
  filter_upwards [eventually_gt_atTop j] with n hj
  exact h.order n (show (⟨i, by omega⟩ : Fin n) ≤ ⟨j, hj⟩ from hij)

/-- The inertia obtained by summing all sheared modal residues at a negative argument. -/
def response (A : Square ι) (b : ℕ → ι → ℝ) (x : ℕ → ℝ) (t : ℝ) : Square ι :=
  Matrix.of fun i j => A i j + ∑' k, x k / (x k + t) * (b k i * b k j)

omit [Fintype ι] [DecidableEq ι] in
private theorem mat_limit {J : Type} {l : Filter J} {F : J → Square ι} {D : Square ι}
    (h : ∀ i j, Tendsto (fun n => F n i j) l (𝓝 (D i j))) : Tendsto F l (𝓝 D) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i)

private theorem det_limit {J : Type} {l : Filter J} {F : J → Square ι} {D : Square ι}
    (h : Tendsto F l (𝓝 D)) : Tendsto (fun n => (F n).det) l (𝓝 D.det) :=
  (continuous_id.matrix_det.tendsto D).comp h

private theorem residue_bound {u t v : ℝ} (hu : 0 < u) (ht : 0 ≤ t) :
    ‖u / (u + t) * v‖ ≤ ‖v‖ := by
  rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ u / (u + t) by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by positivity)).mpr (by linarith))

theorem Sections.response_limit (h : Sections A R b x z W Z w) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n => effective A (rows b n) (cut x n) t) atTop (𝓝 (response A b x t)) := by
  apply mat_limit
  intro i j
  have hs : Summable (fun k => x k / (x k + t) * (b k i * b k j)) :=
    (h.gram i j).norm.of_norm_bounded (fun k => residue_bound (h.pos k) ht)
  refine (hs.hasSum.tendsto_sum_nat.const_add (A i j)).congr fun n => ?_
  rw [effective_apply, ← Fin.sum_univ_eq_sum_range]
  rfl

theorem Sections.high (h : Sections A R b x z W Z w) :
    Tendsto (response A b x) atTop (𝓝 A) := by
  apply mat_limit
  intro i j
  have hl : Tendsto (fun t => ∑' k, x k / (x k + t) * (b k i * b k j))
      atTop (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (h.gram i j).norm (fun k => ?_) ?_
    · have hl := (tendsto_const_nhds (x := x k)).div_atTop
        (tendsto_atTop_add_const_left atTop (x k) tendsto_id)
      simpa only [zero_mul, id_eq] using hl.mul_const (b k i * b k j)
    · filter_upwards [eventually_ge_atTop 0] with t ht k
      exact residue_bound (h.pos k) ht
  simpa [response] using hl.const_add (A i j)

/-- Normalize each rigid factor by t, so the determinant quotient tends to one. -/
def quotient (A R : Square ι) (w : ι → ℝ) (t : ℝ) (E : Square ι) : ℝ :=
  (t⁻¹ • R + E).det / (A.det * ∏ j, (t⁻¹ * w j + 1))

theorem Modes.quotient_eq (h : Modes A R B a w y) (hA : A.det ≠ 0)
    (ha : ∀ i, 0 < a i) (hw : ∀ j, 0 ≤ w j) {t : ℝ} (ht : 0 < t) :
    (∏ i, (y i + t) / (a i + t)) = quotient A R w t (effective A B a t) := by
  have he := h.shifted (t := t) (fun i => (add_pos (ha i) ht).ne')
  have hf : t⁻¹ • R + effective A B a t = t⁻¹ • (R + t • effective A B a t) := by
    rw [smul_add, inv_smul_smul₀ ht.ne']
  have hm (j : ι) : t⁻¹ * w j + 1 = t⁻¹ * (w j + t) := by
    rw [mul_add, inv_mul_cancel₀ ht.ne']
  simp only [quotient, hm, hf, det_smul, prod_mul_distrib, prod_const, card_univ]
  rw [eq_div_iff (mul_ne_zero hA (mul_ne_zero (pow_ne_zero _ (inv_ne_zero ht.ne'))
    (prod_ne_zero_iff.mpr fun j _ => (add_pos_of_nonneg_of_pos (hw j) ht).ne'))), ← he]
  ring

private theorem quotient_limit {J : Type} {l : Filter J} {E : J → Square ι}
    {u : J → ℝ} {v : J → ι → ℝ} {D : Square ι} {r : ℝ}
    (he : Tendsto E l (𝓝 D)) (hu : Tendsto (fun n => (u n)⁻¹) l (𝓝 r))
    (hv : ∀ j, Tendsto (fun n => v n j) l (𝓝 (w j)))
    (hA : A.det ≠ 0) (hn : ∀ j, r * w j + 1 ≠ 0) :
    Tendsto (fun n => quotient A R (v n) (u n) (E n)) l
      (𝓝 ((r • R + D).det / (A.det * ∏ j, (r * w j + 1)))) :=
  (det_limit ((hu.smul tendsto_const_nhds).add he)).div
    (tendsto_const_nhds.mul (tendsto_finsetProd _ fun j _ => (hu.mul (hv j)).add_const _))
    (mul_ne_zero hA (prod_ne_zero_iff.mpr fun j _ => hn j))

theorem Sections.shiftLimit (h : Sections A R b x z W Z w) {t : ℝ} (ht : 0 < t) :
    Tendsto (ratios x Z t) atTop (𝓝 (quotient A R w t (response A b x t))) := by
  have hw (j : ι) : 0 ≤ w j := ge_of_tendsto (h.headLimit j)
    (Eventually.of_forall fun n => h.nonneg n j)
  refine (quotient_limit (R := R) (u := fun _ => t) (h.response_limit t ht.le)
    tendsto_const_nhds h.headLimit h.inertia (fun j => by have := hw j; positivity)).congr ?_
  intro n
  rw [ratios, ← Fin.prod_univ_eq_prod_range]
  exact ((h.modes n).quotient_eq h.inertia (fun i => h.pos i) (h.nonneg n) ht).symm

/-- Transfer of the constant term at zero. All other shifts are supplied
by finite simultaneous diagonalization, summability and Schur elimination. -/
theorem Sections.product (h : Sections A R b x z W Z w) {p : ℝ} (hp : 0 < p)
    (h0 : Tendsto (ratios x Z 0) atTop (𝓝 p)) : HasProd (fun i => z i / x i) p := by
  let P := fun t : ℝ => if t = 0 then p else quotient A R w t (response A b x t)
  have hi : Tendsto P atTop (𝓝 1) := by
    have hl := quotient_limit (R := R) (u := id) (v := fun _ => w) (w := w)
      h.high tendsto_inv_atTop_zero (fun _ => tendsto_const_nhds) h.inertia (by simp)
    simp [h.inertia] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp [P, ht.ne']
  have hl (t : ℝ) (ht : 0 ≤ t) : Tendsto (ratios x Z t) atTop (𝓝 (P t)) := by
    rcases ht.eq_or_lt with e|ht
    · subst t
      simpa [P] using h0
    simpa [P, ht.ne'] using h.shiftLimit ht
  simpa [P] using h.approx.product P (by simpa [P] using hp) hl hi

variable {D H : Square ι}

omit [Fintype ι] [DecidableEq ι] in
private theorem Moments.limits (h : Moments A D H b x) :
    Tendsto (fun n => A + (rows b n)ᵀ * rows b n) atTop (𝓝 D) ∧
    Tendsto (fun n => (rows b n)ᵀ * diagonal (fun i => (cut x n i)⁻¹) * rows b n)
      atTop (𝓝 H) := by
  constructor
  · apply mat_limit
    intro i j
    have hl := (h.total i j).tendsto_sum_nat.const_add (A i j)
    rw [add_sub_cancel] at hl
    refine hl.congr fun n => ?_
    rw [Matrix.add_apply, Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]
    rfl
  · apply mat_limit
    intro i j
    refine (h.surface i j).tendsto_sum_nat.congr fun n => ?_
    rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro k _
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, rows, Matrix.of_apply, cut]
    ring

/-- Cyclic product and Krein sum with all multiplicities. -/
theorem Sections.cyclic (h : Sections A 0 b x z 0 Z 0) (m : Moments A D H b x)
    (hp : 0 < D.det / A.det) :
    HasProd (fun i => z i / x i) (D.det / A.det) ∧
    HasSum (fun i => (x i)⁻¹ - (z i)⁻¹) (D⁻¹ * H).trace := by
  obtain ⟨hD, hH⟩ := m.limits
  have hd : D.det ≠ 0 := by intro e; simp [e] at hp
  have he : ∀ᶠ n in atTop,
      ratios x Z 0 n = (A + (rows b n)ᵀ * rows b n).det / A.det ∧
      (∑ i ∈ range n, ((x i)⁻¹ - (Z n i)⁻¹)) =
        ((A + (rows b n)ᵀ * rows b n)⁻¹ *
          ((rows b n)ᵀ * diagonal (fun i => (cut x n i)⁻¹) * rows b n)).trace := by
    filter_upwards [(det_limit hD).eventually (isOpen_ne.mem_nhds hd)] with n hn
    simp only [ratios, add_zero, sum_sub_distrib, ← Fin.prod_univ_eq_prod_range,
      ← Fin.sum_univ_eq_sum_range]
    exact (h.modes n).cyclic (fun i => h.pos i)
      (fun i => (h.pos i).trans_le (h.approx.lower n i i.isLt)) h.inertia hn
  have hl := ((det_limit hD).div_const A.det).congr' (he.mono fun _ e => e.1.symm)
  refine ⟨h.product hp hl, h.approx.reciprocals hp hl ?_⟩
  have hi := (continuousAt_matrix_inv D (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hd)).tendsto.comp hD
  have hc : Continuous (fun p : Square ι × Square ι => (p.1 * p.2).trace) :=
    (continuous_fst.matrix_mul continuous_snd).matrix_trace
  exact ((hc.tendsto (D⁻¹, H)).comp (hi.prodMk_nhds hH)).congr' (he.mono fun _ e => e.2.symm)

/-- Law 4.2. The total inertia uses the ideal liquid, including its yaw coordinate. -/
theorem law42 {dry zhuk impulse surface : Square Three} {ρ g : ℝ} (_hg : 0 < g)
    {coupling : ℕ → Three → ℝ}
    (h : Sections (dry + impulse) 0 coupling x z 0 Z 0)
    (m : Moments (dry + impulse) (dry + zhuk) ((ρ / g) • surface) coupling x)
    (hp : 0 < (dry + zhuk).det / (dry + impulse).det) :
    (∀ i, x i ≤ z i) ∧
    HasProd (fun i => z i / x i) ((dry + zhuk).det / (dry + impulse).det) ∧
    HasSum (fun i => (x i)⁻¹ - (z i)⁻¹) (ρ / g * ((dry + zhuk)⁻¹ * surface).trace) := by
  obtain ⟨hp', hs⟩ := h.cyclic m hp
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul] at hs
  exact ⟨h.interlace.1, hp', hs⟩

/-- At zero only the cyclic rows of the inertia contribute to the leading term. -/
private def scaled (K : Square Three) (E : Square Six) (t : ℝ) : Square Six :=
  fromBlocks (cyclicBlock E) (E.submatrix Sum.inl Sum.inr)
    (t • E.submatrix Sum.inr Sum.inl) (K + t • E.submatrix Sum.inr Sum.inr)

private theorem det_scaled (K : Square Three) (E : Square Six) (t : ℝ) :
    (restoring K + t • E).det = t ^ 3 * (scaled K E t).det := by
  let S : Square Six := fromBlocks (t • (1 : Square Three)) 0 0 1
  have he : restoring K + t • E = S * scaled K E t := by
    rw [show S = fromBlocks (t • (1 : Square Three)) 0 0 (1 : Square Three) from rfl,
      scaled, fromBlocks_multiply]
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add]
    ext i j
    cases i <;> cases j <;> simp [cyclicBlock, restoring]
  rw [he, det_mul]
  simp [S, Three]

omit [Fintype ι] [DecidableEq ι] in
private theorem effective_zero (A : Square ι) (B : Matrix (Fin N) ι ℝ)
    (ha : ∀ i, 0 < a i) :
    Tendsto (effective A B a) (𝓝[>] 0) (𝓝 (A + Bᵀ * B)) := by
  apply mat_limit
  intro i j
  simp only [effective_apply, Matrix.add_apply]
  rw [Matrix.mul_apply]
  refine tendsto_const_nhds.add (tendsto_finsetSum _ fun k _ => ?_)
  have ht : Tendsto (fun t : ℝ => a k / (a k + t)) (𝓝[>] 0) (𝓝 (a k / (a k + 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add nhdsWithin_le_nhds) (by
      simpa using (ha k).ne')
  simpa [div_self (ha k).ne'] using ht.mul_const (B k i * B k j)

/-- Six-coordinate finite determinant rule, with arbitrary off-diagonal inertia. -/
theorem Modes.six {M : Square Six} {K : Square Three} {v : Three → ℝ}
    {C : Matrix (Fin N) Six ℝ} (h : Modes M (restoring K) C a (head6 v) y)
    (ha : ∀ i, 0 < a i) (hM : M.det ≠ 0) :
    (∏ j, v j) * (∏ i, y i / a i) =
      (cyclicBlock (M + Cᵀ * C)).det * K.det / M.det := by
  have hc : Continuous (fun p : Square Six × ℝ => scaled K p.1 p.2) := by
    unfold scaled cyclicBlock
    fun_prop
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr := det_limit ((hc.tendsto (M + Cᵀ * C, 0)).comp
    ((effective_zero M C ha).prodMk_nhds ht))
  have hl : Tendsto (fun t : ℝ => M.det * (∏ j, (v j + t)) *
      ∏ i, (y i + t) / (a i + t)) (𝓝[>] 0)
      (𝓝 (M.det * (∏ j, v j) * ∏ i, y i / a i)) := by
    refine (tendsto_const_nhds.mul (tendsto_finsetProd _ fun j _ => ?_)).mul
      (tendsto_finsetProd _ fun i _ => ?_)
    · simpa using ht.const_add (v j)
    · simpa [Pi.div_def] using (ht.const_add (y i)).div (ht.const_add (a i)) (by
        simpa using (ha i).ne')
  have he := tendsto_nhds_unique_of_eventuallyEq hl hr (by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hu := h.shifted (t := t) (fun i => (add_pos (ha i) ht).ne')
    rw [det_scaled, Fintype.prod_sum_type] at hu
    simp only [head6, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_add, prod_const,
      card_univ, Fintype.card_fin, Three] at hu
    apply mul_left_cancel₀ (pow_ne_zero 3 ht.ne')
    convert hu using 1
    · ring
    · rfl)
  simp only [scaled, zero_smul, add_zero, det_fromBlocks_zero₂₁] at he
  rw [eq_div_iff hM, mul_comm, ← mul_assoc]
  exact he

/-- The products at zero are uniformly controlled by a single strictly negative
spectral parameter. This also prevents collapse of any restored frequency. -/
theorem Approximation.control (h : Approximation x z Z) (n : ℕ) :
    ratios x Z 0 n ≤ ratios x Z (x 0 / 2) n ^ 2 := by
  rw [ratios, ratios, ← prod_pow]
  apply Finset.prod_le_prod₀
  · intro i hi
    have hx := h.pos i
    have hz := hx.trans_le (h.lower n i (mem_range.mp hi))
    positivity
  intro i hi
  have hx := h.pos i
  have ht := h.pos 0
  have hle := h.lower n i (mem_range.mp hi)
  have hz := hx.trans_le hle
  simp only [add_zero]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow]
  have hq : x 0 / 2 / x i ≤ 1 / 2 := (div_le_iff₀ hx).mpr (by linarith [h.mono (Nat.zero_le i)])
  have hl := Real.log_nonneg ((one_le_div hx).mpr hle)
  norm_num
  linarith [(shift_bounds hx hle (half_pos ht).le).2, mul_le_mul_of_nonneg_right hq hl]

/-- The cyclic kernel of the infinite diagonal stiffness is exactly three-dimensional.
The equations make sense even on all sequences, before imposing an energy domain. -/
theorem zero_modes {K : Square Three} (hk : K.det ≠ 0) (hx : ∀ i, 0 < x i)
    (q : Six → ℝ) (u : ℕ → ℝ) :
    (restoring K *ᵥ q = 0 ∧ ∀ i, x i * u i = 0) ↔
      ∃ c : Three → ℝ, q = Sum.elim c 0 ∧ u = 0 := by
  constructor
  · rintro ⟨hq, hu⟩
    have he : K *ᵥ (q ∘ Sum.inr) = 0 := by
      funext j
      simpa [restoring, fromBlocks_mulVec] using congrFun hq (.inr j)
    have hr : q ∘ Sum.inr = 0 := by
      have hm := congrArg (fun v => K⁻¹ *ᵥ v) he
      simpa [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hk)] using hm
    refine ⟨q ∘ Sum.inl, ?_, ?_⟩
    · funext j
      cases j with
      | inl => rfl
      | inr j => exact congrFun hr j
    · exact funext fun i => (mul_eq_zero.mp (hu i)).resolve_left (hx i).ne'
  · rintro ⟨c, rfl, rfl⟩
    constructor
    · funext j
      cases j <;> simp [restoring, mulVec, dotProduct]
    · simp

/-- Law 4.3. The head consists of three cyclic zeros and the first three
nonnegative frequencies. Positivity of the latter in the limit is a conclusion. -/
theorem law43 {dry impulse : Square Six} {zhuk K : Square Three}
    {coupling : ℕ → Six → ℝ} {v : Three → ℝ} {V : ℕ → Three → ℝ}
    (h : Sections (dry + impulse) (restoring K) coupling x z
      (fun n => head6 (V n)) Z (head6 v))
    (hm : ∀ i j : Three, HasSum (fun k => coupling k (.inl i) * coupling k (.inl j))
      (zhuk i j - cyclicBlock impulse i j))
    (hp : 0 < (cyclicBlock dry + zhuk).det * K.det / (dry + impulse).det) :
    (∀ j, 0 < v j) ∧ (∀ j i, v j ≤ z i) ∧ (∀ i, x i ≤ z i) ∧
    Monotone z ∧ Tendsto z atTop atTop ∧
    ∃ p, HasProd (fun i => z i / x i) p ∧
      (∏ j, v j) * p = (cyclicBlock dry + zhuk).det * K.det / (dry + impulse).det := by
  have hg : Tendsto (fun n => cyclicBlock (dry + impulse +
      (rows coupling n)ᵀ * rows coupling n)) atTop (𝓝 (cyclicBlock dry + zhuk)) := by
    apply mat_limit
    intro i j
    have hl := (hm i j).tendsto_sum_nat.const_add
      (cyclicBlock dry i j + cyclicBlock impulse i j)
    rw [add_assoc, add_sub_cancel] at hl
    refine hl.congr fun n => ?_
    simp only [cyclicBlock, Matrix.submatrix_apply, Matrix.add_apply, Matrix.mul_apply,
      ← Fin.sum_univ_eq_sum_range]
    rfl
  have he (n : ℕ) := (h.modes n).six (fun i => h.pos i) h.inertia
  have hl : Tendsto (fun n => (∏ j, V n j) * ratios x Z 0 n) atTop
      (𝓝 ((cyclicBlock dry + zhuk).det * K.det / (dry + impulse).det)) := by
    refine (((det_limit hg).mul_const K.det).div_const (dry + impulse).det).congr fun n => ?_
    simp only [ratios, add_zero, ← Fin.prod_univ_eq_prod_range]
    exact (he n).symm
  have hv : Tendsto (fun n => ∏ j, V n j) atTop (𝓝 (∏ j, v j)) :=
    tendsto_finsetProd _ fun j _ => h.headLimit (.inr j)
  have hn (n : ℕ) (j : Three) : 0 ≤ V n j := h.nonneg n (.inr j)
  have hvp : 0 < ∏ j, v j := by
    have hc := le_of_tendsto_of_tendsto' hl (hv.mul ((h.shiftLimit (half_pos (h.pos 0))).pow 2))
      (fun n => mul_le_mul_of_nonneg_left (h.approx.control n)
        (prod_nonneg fun j _ => hn n j))
    exact pos_of_mul_pos_left (hp.trans_le hc) (sq_nonneg _)
  refine ⟨?_, ?_, h.interlace.1, h.interlace.2.1, h.interlace.2.2,
    _, h.product (div_pos hp hvp) ?_, mul_div_cancel₀ _ hvp.ne'⟩
  · intro j
    have hnn : 0 ≤ v j := ge_of_tendsto (h.headLimit (.inr j))
      (Eventually.of_forall fun n => hn n j)
    exact hnn.lt_of_ne fun e => hvp.ne' (prod_eq_zero (mem_univ j) e.symm)
  · intro j i
    refine le_of_tendsto_of_tendsto (h.headLimit (.inr j)) (h.limit i) ?_
    filter_upwards [eventually_gt_atTop i] with n hi
    exact h.before n (.inr j) ⟨i, hi⟩
  · refine (hl.div hv hvp.ne').congr' ?_
    filter_upwards [hv.eventually (isOpen_ne.mem_nhds hvp.ne')] with n hn'
    exact mul_div_cancel_left₀ _ hn'

section Scalar

theorem scalar_det (m : ℝ) : (scalar m).det = m := det_unique _

theorem scalar_trace {d r : ℝ} (hd : d ≠ 0) :
    ((scalar d)⁻¹ * scalar r).trace = r / d := by
  have hi : (scalar d)⁻¹ = scalar d⁻¹ := by
    apply inv_eq_right_inv
    ext i j
    cases i
    cases j
    simp [Matrix.mul_apply, scalar, hd]
  rw [hi]
  simp [Matrix.trace, Matrix.mul_apply, scalar, div_eq_inv_mul]

variable {m : ℝ} {C : Matrix (Fin N) Unit ℝ}

/-- A scalar pencil at any real argument off the poles, with its rigid zero removed. -/
theorem Modes.secular (h : Modes (scalar m) 0 C a 0 y) {t : ℝ} (ht : t ≠ 0)
    (hn : ∀ i, a i + t ≠ 0) :
    m * (∏ i, (y i + t)) = (∏ i, (a i + t)) *
      (m + ∑ i, a i / (a i + t) * (C i () * C i ())) := by
  have he := h.det_pencil t
  rw [det_schur _ _ _ _ _ hn, scalar_det, zero_add, det_smul, det_unique, effective_apply] at he
  simp [scalar] at he
  apply mul_left_cancel₀ ht
  convert he.symm using 1 <;> ring

/-- Clearing just the pole at j allows evaluation at a coupled eigenvalue even
if that eigenvalue were to coincide with the pole. -/
theorem Modes.residue (h : Modes (scalar m) 0 C a 0 y) (j k : Fin N)
    (hy : y k ≠ 0) (hd : ∀ i, i ≠ j → a i ≠ y k) :
    (a j - y k) * (m + ∑ i ∈ univ.erase j, a i / (a i - y k) * (C i () * C i ())) +
      a j * (C j () * C j ()) = 0 := by
  let D := fun (t : ℝ) => ∏ i ∈ univ.erase j, (a i + t)
  let F := fun (t : ℝ) => m + ∑ i ∈ univ.erase j, a i / (a i + t) * (C i () * C i ())
  have hl : ContinuousAt (fun t : ℝ => m * (∏ i, (y i + t))) (-y k) := by fun_prop
  have hr : ContinuousAt (fun t => D t *
      ((a j + t) * F t + a j * (C j () * C j ()))) (-y k) := by
    have hf : ContinuousAt F (-y k) := by
      refine continuousAt_const.add (tendsto_finsetSum _ fun i hi => ?_)
      exact (continuousAt_const.div (continuousAt_const.add continuousAt_id)
        (show a i + -y k ≠ 0 from sub_ne_zero.mpr (hd i (mem_erase.mp hi).1))).mul
          continuousAt_const
    have hD : Continuous D := by unfold D; fun_prop
    exact hD.continuousAt.mul (((continuousAt_const.add continuousAt_id).mul hf).add
      continuousAt_const)
  have he := tendsto_nhds_unique_of_eventuallyEq
    (hl.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi _)))
    (hr.tendsto.mono_left nhdsWithin_le_nhds) (by
      have hi : ∀ᶠ t in 𝓝[>] (-y k), ∀ i, a i + t ≠ 0 := by
        apply eventually_all.mpr
        intro i
        by_cases e : a i = y k
        · filter_upwards [self_mem_nhdsWithin] with t (ht : -y k < t)
          exact ne_of_gt (by linarith)
        · exact ((continuous_const.add continuous_id).continuousWithinAt.tendsto.eventually
            (isOpen_ne.mem_nhds (show a i + -y k ≠ 0 from sub_ne_zero.mpr e)))
      filter_upwards [hi, mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds (neg_ne_zero.mpr hy))]
        with t hn ht
      rw [h.secular ht hn, ← prod_erase_mul _ _ (mem_univ j),
        ← sum_erase_add _ _ (mem_univ j), ← add_assoc]
      change D t * (a j + t) * (F t + _) = _
      field_simp [hn j])
  have hD : D (-y k) ≠ 0 := prod_ne_zero_iff.mpr fun i hi =>
    sub_ne_zero.mpr (hd i (mem_erase.mp hi).1)
  rw [prod_eq_zero (mem_univ k) (by simp), mul_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hD

theorem Modes.active_ne (h : Modes (scalar m) 0 C a 0 y)
    (ha : ∀ i, 0 < a i) (hs : StrictMono a) (hc : ∀ i, C i () ≠ 0)
    (j k : Fin N) : a j ≠ y k := by
  intro e
  have hr := h.residue j k (e ▸ (ha j).ne')
    (fun i hi => e ▸ hs.injective.ne hi)
  rw [← e, sub_self, zero_mul, zero_add] at hr
  exact mul_ne_zero (ha j).ne' (mul_ne_zero (hc j) (hc j)) hr

/-- Strict interlacing for any finite number of distinct active modes, including
the final strict lower bound when there is no next fixed mode. -/
theorem Modes.strict (h : Modes (scalar m) 0 C a 0 y) (ha : ∀ i, 0 < a i)
    (hs : StrictMono a) (hc : ∀ i, C i () ≠ 0) (hy : Monotone y) (hp : ∀ i, 0 ≤ y i) :
    (∀ i, a i < y i) ∧ (∀ i j : Fin N, j.val = i.val + 1 → y i < a j) := by
  have ne := h.active_ne ha hs hc
  exact ⟨fun i => (h.lower hs.monotone hy (fun _ => hp) i).lt_of_ne (ne i i),
    fun i j e => (h.upper (by simp) hs.monotone hy i j e).lt_of_ne (ne j i).symm⟩

private theorem isolated (hs : StrictMono x) (j : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, i ≠ j → δ ≤ |x i - x j| := by
  have h := hs (Nat.lt_succ_self j)
  by_cases hj : j = 0
  · refine ⟨x (j + 1) - x j, sub_pos.mpr h, fun i hi => ?_⟩
    linarith [hs.monotone (show j + 1 ≤ i by omega), le_abs_self (x i - x j)]
  refine ⟨min (x (j + 1) - x j) (x j - x (j - 1)),
    lt_min (sub_pos.mpr h) (sub_pos.mpr (hs (by omega))), fun i hi => ?_⟩
  rcases lt_or_gt_of_ne hi with hlt|hlt
  · apply (min_le_right _ _).trans
    linarith [hs.monotone (show i ≤ j - 1 by omega), neg_le_abs (x i - x j)]
  · apply (min_le_left _ _).trans
    linarith [hs.monotone (show j + 1 ≤ i by omega), le_abs_self (x i - x j)]

private theorem away_bound {a z u δ : ℝ} (hp : 0 < δ)
    (hgap : δ ≤ |a - z|) (hu : |z - u| < δ / 2) (b : ℝ) :
    |a / (a - u) * (b * b)| ≤ (1 + (|z| + δ / 2) / (δ / 2)) * (b * b) := by
  have hlo : δ / 2 ≤ |a - u| := by
    linarith [abs_sub_le a u z, abs_sub_comm u z]
  have hhi : |u| ≤ |z| + δ / 2 := by
    linarith [abs_sub_abs_le_abs_sub u z, abs_sub_comm u z]
  have hpos := (half_pos hp).trans_le hlo
  rw [abs_mul, abs_of_nonneg (mul_self_nonneg b)]
  apply mul_le_mul_of_nonneg_right _ (mul_self_nonneg _)
  rw [abs_div]
  refine (div_le_div_of_nonneg_right
    (show |a| ≤ |a - u| + |u| by linarith [abs_sub_abs_le_abs_sub a u])
    hpos.le).trans ?_
  rw [add_div, div_self hpos.ne']
  exact add_le_add le_rfl (div_le_div₀ (by positivity) hhi (half_pos hp) hlo)

private theorem residue_bound_scalar {b : ℕ → Unit → ℝ} {δ : ℝ} (j : Fin N)
    (hg : ∀ i, i ≠ j.val → δ ≤ |x i - x j|) (hp : 0 < δ)
    (hb : Summable (fun i => b i () * b i ())) {u : ℝ} (hu : |x j - u| < δ / 2) :
    |m + ∑ i ∈ univ.erase j, cut x N i / (cut x N i - u) *
        (rows b N i () * rows b N i ())| ≤
      |m| + (1 + (|x j| + δ / 2) / (δ / 2)) * ∑' i, b i () * b i () := by
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans ?_))
  let L := 1 + (|x j| + δ / 2) / (δ / 2)
  have hL : 0 ≤ L := by unfold L; positivity
  calc
    _ ≤ ∑ i ∈ univ.erase j, L * (b i () * b i ()) := by
      apply sum_le_sum
      intro i hi
      have hgap := hg i (fun e => (mem_erase.mp hi).1 (Fin.ext e))
      exact away_bound hp hgap hu (b i ())
    _ ≤ ∑ i : Fin N, L * (b i () * b i ()) :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ =>
        mul_nonneg hL (mul_self_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun i => b i () * b i ())]
      exact mul_le_mul_of_nonneg_left (hb.sum_le_tsum _ fun _ _ => mul_self_nonneg _) hL

/-- A nonzero residue cannot disappear in the Galerkin limit. The sum over
all the other poles is bounded uniformly in a fixed neighborhood. -/
theorem Sections.active_ne {b : ℕ → Unit → ℝ} (h : Sections (scalar m) 0 b x z 0 Z 0)
    (hs : StrictMono x) (hb : ∀ i, b i () ≠ 0) (j k : ℕ) : x j ≠ z k := by
  intro e
  obtain ⟨δ, hp, hg⟩ := isolated hs j
  have ht := (tendsto_const_nhds (x := x j)).sub (h.limit k)
  rw [← e, sub_self] at ht
  have hu := ht.abs
  rw [abs_zero] at hu
  let L := |m| + (1 + (|x j| + δ / 2) / (δ / 2)) * ∑' i, b i () * b i ()
  have hL := hu.mul_const L
  rw [zero_mul] at hL
  have hc : |x j * (b j () * b j ())| ≤ 0 := by
    refine ge_of_tendsto hL ?_
    filter_upwards [hu.eventually (gt_mem_nhds (half_pos hp)),
      eventually_gt_atTop j, eventually_gt_atTop k] with n hn hj hk
    have hne (i : Fin n) (hi : i ≠ ⟨j, hj⟩) : cut x n i ≠ cut (Z n) n ⟨k, hk⟩ := by
      intro eq
      have hsep := hg i (fun he => hi (Fin.ext he))
      change x i = Z n k at eq
      rw [eq, abs_sub_comm] at hsep
      change |x j - Z n k| < δ / 2 at hn
      linarith
    have hr := (h.modes n).residue ⟨j, hj⟩ ⟨k, hk⟩
      ((h.pos k).trans_le (h.approx.lower n k hk)).ne' hne
    have he := congrArg abs (eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hr))
    rw [abs_neg, abs_mul] at he
    exact le_trans (le_of_eq (by simpa only [abs_mul, rows, cut, of_apply] using he))
      (mul_le_mul_of_nonneg_left
        (residue_bound_scalar (m := m) (b := b) ⟨j, hj⟩ hg hp (h.gram () ()) hn)
        (abs_nonneg _))
  exact (abs_pos.mpr (mul_ne_zero (h.pos j).ne' (mul_ne_zero (hb j) (hb j)))).not_ge hc

theorem Sections.strict {b : ℕ → Unit → ℝ} (h : Sections (scalar m) 0 b x z 0 Z 0)
    (hs : StrictMono x) (hb : ∀ i, b i () ≠ 0) (i : ℕ) :
    x i < z i ∧ z i < x (i + 1) := by
  refine ⟨(h.approx.le i).lt_of_ne (h.active_ne hs hb i i),
    lt_of_le_of_ne ?_ (h.active_ne hs hb (i + 1) i).symm⟩
  apply le_of_tendsto (h.limit i)
  filter_upwards [eventually_gt_atTop (i + 1)] with n hn
  exact (h.modes n).upper (by simp) (fun _ _ e => h.mono e) (h.order n)
    ⟨i, by omega⟩ ⟨i + 1, hn⟩ rfl

/-- Law 4.1 for infinitely many distinct active frequencies. The two input
moments concern only fixed-tank modes. -/
theorem law41 {dry total impulse ρ moment g : ℝ} {b : ℕ → Unit → ℝ}
    (h : Sections (scalar (dry + impulse)) 0 b x z 0 Z 0)
    (hs : StrictMono x) (hb : ∀ i, b i () ≠ 0)
    (hm : HasSum (fun i => b i () * b i ()) (total - impulse))
    (hf : HasSum (fun i => (x i)⁻¹ * (b i () * b i ())) (ρ * moment / g))
    (ha : 0 < dry + impulse) :
    (∀ i, x i < z i ∧ z i < x (i + 1)) ∧
    HasProd (fun i => z i / x i) ((dry + total) / (dry + impulse)) ∧
    HasSum (fun i => (x i)⁻¹ - (z i)⁻¹) (ρ * moment / (g * (dry + total))) := by
  have hp : 0 < dry + total := by linarith [hm.nonneg fun _ => mul_self_nonneg _]
  have mm : Moments (scalar (dry + impulse)) (scalar (dry + total))
      (scalar (ρ * moment / g)) b x := by
    constructor
    · rintro ⟨⟩ ⟨⟩
      simpa [scalar] using hm
    · rintro ⟨⟩ ⟨⟩
      exact hf
  obtain ⟨hprod, hsum⟩ := h.cyclic mm (by rw [scalar_det, scalar_det]; exact div_pos hp ha)
  rw [scalar_det, scalar_det] at hprod
  rw [scalar_trace hp.ne', div_div] at hsum
  exact ⟨h.strict hs hb, hprod, hsum⟩

end Scalar

/-- Law 4.1 for finitely many active frequencies. -/
theorem law41finite {dry total impulse ρ moment g : ℝ} {C : Matrix (Fin N) Unit ℝ} (_hg : 0 < g)
    (h : Modes (scalar (dry + impulse)) 0 C a 0 y)
    (ha : ∀ i, 0 < a i) (hs : StrictMono a) (hc : ∀ i, C i () ≠ 0)
    (hy : Monotone y) (hp : ∀ i, 0 ≤ y i)
    (hm : ∑ i, C i () * C i () = total - impulse)
    (hf : ∑ i, (a i)⁻¹ * (C i () * C i ()) = ρ * moment / g)
    (hn : 0 < dry + impulse) :
    (∀ i, a i < y i) ∧ (∀ i j : Fin N, j.val = i.val + 1 → y i < a j) ∧
    (∏ i, y i / a i) = (dry + total) / (dry + impulse) ∧
    (∑ i, ((a i)⁻¹ - (y i)⁻¹)) = ρ * moment / (g * (dry + total)) := by
  have ht : scalar (dry + impulse) + Cᵀ * C = scalar (dry + total) := by
    ext ⟨⟩ ⟨⟩
    simp [scalar, Matrix.mul_apply, hm]
  have hu : Cᵀ * diagonal (fun i => (a i)⁻¹) * C = scalar (ρ * moment / g) := by
    ext ⟨⟩ ⟨⟩
    rw [Matrix.mul_apply, scalar, of_apply, ← hf]
    apply sum_congr rfl
    intro i _
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  have hd : 0 < dry + total := by
    linarith [show 0 ≤ ∑ i, C i () * C i () from sum_nonneg fun i _ => mul_self_nonneg _]
  obtain ⟨hl, hr⟩ := h.strict ha hs hc hy hp
  have he := h.cyclic ha (fun i => (ha i).trans (hl i))
    (by rw [scalar_det]; exact hn.ne')
    (by rw [ht, scalar_det]; exact hd.ne')
  rw [ht, hu, scalar_det, scalar_det, scalar_trace hd.ne', div_div] at he
  rw [sum_sub_distrib]
  exact ⟨hl, hr, he⟩

section Bare

/-- A mass-normalized diagonalization of the bare rigid pencil. Its restored
frequencies depend on the full inertia, including both off-diagonal blocks. -/
def Bare (M : Square Six) (K : Square Three) (τ : Three → ℝ) : Prop :=
  ∃ U : Square Six, M = Uᵀ * U ∧ restoring K = Uᵀ * diagonal (head6 τ) * U

/-- Relative determinant along the negative real axis. -/
def relative (M : Square Six) (K : Square Three) (E : Square Six) (t : ℝ) : ℝ :=
  (restoring K + t • E).det / (restoring K + t • M).det

variable {M : Square Six} {K : Square Three} {τ v : Three → ℝ}
  {V : ℕ → Three → ℝ} {c : ℕ → Six → ℝ}

/-- The zero-fluid-mode truncation is exactly the bare rigid pencil. -/
theorem Sections.bare (s : Sections M (restoring K) c x z
    (fun n => head6 (V n)) Z (head6 v)) :
    Bare M K (V 0) ∧ (∏ j, V 0 j) = (cyclicBlock M).det * K.det / M.det := by
  have he := (s.modes 0).six (fun i => s.pos i) s.inertia
  have hz : rows c 0 = 0 := by ext i; exact Fin.elim0 i
  refine ⟨?_, by simpa [hz] using he⟩
  obtain ⟨U, hm, hk⟩ := s.modes 0
  refine ⟨U.submatrix Sum.inl Sum.inl, ?_, ?_⟩
  · ext i j
    simpa [mass, hz, Matrix.mul_apply, Fintype.sum_sum_type] using
      congrFun (congrFun hm (.inl i)) (.inl j)
  · ext i j
    simpa [stiffness, Matrix.mul_apply, Fintype.sum_sum_type, diagonal_apply] using
      congrFun (congrFun hk (.inl i)) (.inl j)

theorem Sections.bare_pos (s : Sections M (restoring K) c x z
    (fun n => head6 (V n)) Z (head6 v)) (hM : M.PosDef) (hK : K.PosDef) (j : Three) :
    0 < V 0 j := by
  have hc : (cyclicBlock M).PosDef := hM.submatrix Sum.inl_injective
  have hp : 0 < ∏ j, V 0 j := s.bare.2.symm ▸
    div_pos (mul_pos hc.det_pos hK.det_pos) hM.det_pos
  exact (s.nonneg 0 (.inr j) : 0 ≤ V 0 j).lt_of_ne fun e =>
    hp.ne' (prod_eq_zero (mem_univ j) e.symm)

theorem Bare.factor (h : Bare M K τ) (t : ℝ) :
    (restoring K + t • M).det = M.det * (t ^ 3 * ∏ j, (τ j + t)) := by
  obtain ⟨U, hM, hK⟩ := h
  have hd : diagonal (head6 τ) + t • (1 : Square Six) =
      diagonal (fun i => head6 τ i + t) := by
    ext i j
    by_cases e : i = j <;> simp [e]
  rw [hM, hK, show Uᵀ * diagonal (head6 τ) * U + t • (Uᵀ * U) =
      Uᵀ * (diagonal (head6 τ) + t • 1) * U by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one],
      hd, det_mul, det_mul, det_mul, det_diagonal, Fintype.prod_sum_type]
  simp only [head6, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_add, prod_const,
    card_univ, Three, Fintype.card_fin]
  ring

/-- The finite relative determinant accounts for all three bare modes.
Multiplying back their factors cancels them even at coincident frequencies. -/
theorem Bare.relative_finite (h : Bare M K τ) (hM : M.det ≠ 0)
    (hτ : ∀ j, 0 < τ j) {C : Matrix (Fin N) Six ℝ}
    (hm : Modes M (restoring K) C a (head6 v) y) (ha : ∀ i, 0 < a i)
    {t : ℝ} (ht : 0 < t) :
    relative M K (effective M C a t) t * (∏ j, (τ j + t)) =
      (∏ j, (v j + t)) * ∏ i, (y i + t) / (a i + t) := by
  have he := hm.shifted (t := t) (fun i => (add_pos (ha i) ht).ne')
  rw [Fintype.prod_sum_type] at he
  simp only [head6, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_add, prod_const,
    card_univ, Three, Fintype.card_fin] at he
  rw [relative, h.factor, ← he]
  have hp : (∏ j, (τ j + t)) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => (add_pos (hτ j) ht).ne'
  field_simp

/-- The relative determinant is also the limit of the finite relative determinants.
This is the infinite-dimensional cancellation on the negative axis. -/
theorem Bare.relative_limit (h : Bare M K τ) (hτ : ∀ j, 0 < τ j)
    (s : Sections M (restoring K) c x z (fun n => head6 (V n)) Z (head6 v))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => (∏ j, (V n j + t)) * ratios x Z t n / (∏ j, (τ j + t)))
      atTop (𝓝 (relative M K (response M c x t) t)) := by
  have hp : (∏ j, (τ j + t)) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => (add_pos (hτ j) ht).ne'
  have he := s.response_limit t ht.le
  refine ((det_limit (tendsto_const_nhds.add
    (he.const_smul t))).div_const (restoring K + t • M).det).congr fun n => ?_
  rw [ratios, ← Fin.prod_univ_eq_prod_range, eq_div_iff hp]
  exact h.relative_finite s.inertia hτ (s.modes n) (fun i => s.pos i) ht

/-- The pole strength of the normalized response equals the product of the
bare frequencies times the limiting relative determinant. -/
theorem Bare.relative_zero (h : Bare M K τ) (hτ : ∀ j, 0 < τ j)
    (s : Sections M (restoring K) c x z (fun n => head6 (V n)) Z (head6 v)) :
    Tendsto (fun t => relative M K (response M c x t) t) (𝓝[>] 0)
      (𝓝 ((cyclicBlock (response M c x 0)).det * K.det / (M.det * ∏ j, τ j))) := by
  have hresp : Tendsto (response M c x) (𝓝[>] 0) (𝓝 (response M c x 0)) := by
    apply mat_limit
    intro i j
    refine tendsto_const_nhds.add (tendsto_tsum_of_dominated_convergence
      (s.gram i j).norm (fun k => ?_) ?_)
    · have hx := s.pos k
      have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      exact (tendsto_const_nhds.div (ht.const_add (x k)) (by simpa using hx.ne')).mul_const _
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) k
      exact residue_bound (s.pos k) ht.le
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hc : Continuous (fun p : Square Six × ℝ => scaled K p.1 p.2) := by
    unfold scaled cyclicBlock
    fun_prop
  have hr := det_limit ((hc.tendsto (response M c x 0, 0)).comp (hresp.prodMk_nhds ht))
  simp only [Function.comp_def, scaled, zero_smul, add_zero, det_fromBlocks_zero₂₁] at hr
  have hd : Tendsto (fun t => M.det * ∏ j, (τ j + t)) (𝓝[>] 0)
      (𝓝 (M.det * ∏ j, τ j)) :=
    tendsto_const_nhds.mul (tendsto_finsetProd _ fun j _ => by simpa using ht.const_add (τ j))
  refine (hr.div hd (mul_ne_zero s.inertia
    (prod_ne_zero_iff.mpr fun j _ => (hτ j).ne'))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [relative, h.factor, det_scaled, ← mul_assoc, mul_comm M.det, mul_assoc,
    mul_div_mul_left _ _ (pow_ne_zero 3 ht.ne')]
  rfl

/-- Normalized determinant at a negative argument, without choosing a matrix
square root. This is the determinant of the normalized Herglotz matrix. -/
def normalized (M : Square Six) (K : Square Three) (E : Square Six) (t : ℝ) : ℝ :=
  (t⁻¹ • restoring K + E).det / M.det

theorem Bare.cancel (h : Bare M K τ) (hτ : ∀ j, 0 < τ j)
    (E : Square Six) {t : ℝ} (ht : 0 < t) :
    t ^ 3 * normalized M K E t =
      relative M K E t * ∏ j, (τ j + t) := by
  have he : t⁻¹ • restoring K + E = t⁻¹ • (restoring K + t • E) := by
    rw [smul_add, inv_smul_smul₀ ht.ne']
  rw [normalized, he, det_smul, relative, h.factor]
  have hp : (∏ j, (τ j + t)) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => (add_pos (hτ j) ht).ne'
  rw [show Fintype.card Six = 6 by simp [Six, Three]]
  by_cases hm : M.det = 0
  · simp [hm]
  field_simp

/-- The pole of order three after bare cancellation. No mixed block occurs
in the leading coefficient, even when every cross entry is nonzero. -/
theorem Sections.pole (s : Sections M (restoring K) c x z
    (fun n => head6 (V n)) Z (head6 v)) (hM : M.PosDef) (hK : K.PosDef) :
    Tendsto (fun t => t ^ 3 * normalized M K (response M c x t) t) (𝓝[>] 0)
      (𝓝 ((cyclicBlock (response M c x 0)).det * K.det / M.det)) := by
  have hp := s.bare_pos hM hK
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hd : Tendsto (fun t => ∏ j, (V 0 j + t)) (𝓝[>] 0) (𝓝 (∏ j, V 0 j)) :=
    tendsto_finsetProd _ fun j _ => by simpa using ht.const_add (V 0 j)
  have hl := (s.bare.1.relative_zero hp s).mul hd
  rw [← div_div, div_mul_cancel₀ _ (prod_pos fun j _ => hp j).ne'] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (s.bare.1.cancel hp _ ht).symm

theorem Sections.normalized_high (s : Sections M (restoring K) c x z
    (fun n => head6 (V n)) Z (head6 v)) :
    Tendsto (fun t => normalized M K (response M c x t) t) atTop (𝓝 1) := by
  have he : Tendsto (fun t : ℝ => t⁻¹ • restoring K + response M c x t) atTop (𝓝 M) := by
    simpa only [zero_smul, zero_add] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul (tendsto_const_nhds (x := restoring K))).add s.high
  simpa [s.inertia, normalized] using (det_limit he).div_const M.det

end Bare

/-- All strictly negative spectral parameters also give unconditional products. -/
theorem Sections.shifted_product (h : Sections A R b x z W Z w) {t : ℝ} (ht : 0 < t) :
    HasProd (fun i => (z i + t) / (x i + t)) (quotient A R w t (response A b x t)) := by
  let P := fun s : ℝ => quotient A R w (t + s) (response A b x (t + s))
  have e : Approximation (fun i => x i + t) (fun i => z i + t) (fun n i => Z n i + t) :=
    ⟨fun i => add_pos (h.pos i) ht, fun _ _ hi => add_le_add_left (h.mono hi) _,
      tendsto_atTop_add_const_right atTop _ h.unbounded,
      fun n i hi => add_le_add_left (h.approx.lower n i hi) _,
      fun i => (h.limit i).add_const t⟩
  have hp : 0 < P 0 := by
    simp only [P, add_zero]
    apply lt_of_lt_of_le zero_lt_one
    apply ge_of_tendsto (h.shiftLimit ht)
    refine Eventually.of_forall fun n => Finset.one_le_prod₀ ?_
    intro i hi
    exact (one_le_div (add_pos (h.pos i) ht)).mpr
      (add_le_add_left (h.approx.lower n i (mem_range.mp hi)) _)
  have hl (s : ℝ) (hs : 0 ≤ s) : Tendsto
      (ratios (fun i => x i + t) (fun n i => Z n i + t) s) atTop (𝓝 (P s)) := by
    refine (h.shiftLimit (add_pos_of_pos_of_nonneg ht hs)).congr fun n => ?_
    simp only [ratios, add_assoc]
  have hi : Tendsto P atTop (𝓝 1) := by
    have hu := quotient_limit (R := R) (u := id) (v := fun _ => w) (w := w)
      h.high tendsto_inv_atTop_zero (fun _ => tendsto_const_nhds) h.inertia (by simp)
    simp [h.inertia] at hu
    exact hu.comp (tendsto_atTop_add_const_left atTop t tendsto_id)
  simpa [P] using e.product P hp hl hi

/-- Infinite product formula with the three bare factors displayed explicitly. -/
theorem Bare.product {M : Square Six} {K : Square Three} {τ v : Three → ℝ}
    {V : ℕ → Three → ℝ} {c : ℕ → Six → ℝ}
    (h : Bare M K τ) (hτ : ∀ j, 0 < τ j)
    (s : Sections M (restoring K) c x z (fun n => head6 (V n)) Z (head6 v))
    {t : ℝ} (ht : 0 < t) :
    ∃ p, HasProd (fun i => (z i + t) / (x i + t)) p ∧
      relative M K (response M c x t) t * (∏ j, (τ j + t)) = (∏ j, (v j + t)) * p := by
  have hv : Tendsto (fun n => ∏ j, (V n j + t)) atTop (𝓝 (∏ j, (v j + t))) :=
    tendsto_finsetProd _ fun j _ => (s.headLimit (.inr j)).add_const t
  refine ⟨_, s.shifted_product ht, ?_⟩
  rw [← eq_div_iff (prod_ne_zero_iff.mpr fun j _ => (add_pos (hτ j) ht).ne')]
  exact tendsto_nhds_unique (h.relative_limit hτ s ht) ((hv.mul (s.shiftLimit ht)).div_const _)

/-- Congruence by any rigid-coordinate change, including cyclic-restored shears. -/
theorem Modes.change (h : Modes A R B a w y) (S : Square ι) :
    Modes (Sᵀ * A * S) (Sᵀ * R * S) (B * S) a w y := by
  obtain ⟨U, hm, hk⟩ := h
  let P : Square (ι ⊕ Fin N) := fromBlocks S 0 0 1
  refine ⟨U * P, ?_, ?_⟩
  · rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Pᵀ, ← hm]
    simp [mass, P, fromBlocks_transpose, fromBlocks_multiply, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_assoc]
  · rw [transpose_mul, Matrix.mul_assoc Pᵀ, ← Matrix.mul_assoc, Matrix.mul_assoc Pᵀ, ← hk]
    simp [stiffness, P, fromBlocks_transpose, fromBlocks_multiply]

namespace Examples

/-- An unbounded tank spectrum, with one active line and an infinite passive tail. -/
def fixed (k : ℕ) : ℝ := k + 1

def shifted (k : ℕ) : ℝ := if k = 0 then 25 / 16 else fixed k

def link (p : ι) (k : ℕ) (j : ι) : ℝ := if k = 0 then (if j = p then 3 / 4 else 0) else 0

omit [Fintype ι] in
private theorem diag_join (w : ι → ℝ) (y : Fin N → ℝ) :
    diagonal (Sum.elim w y) = fromBlocks (diagonal w) 0 0 (diagonal y) := by
  ext i j
  cases i <;> cases j <;> simp [diagonal_apply]

/-- An explicit triangular diagonalizing matrix. The active two-dimensional
block has rows (5/4, 3/5) and (0, 4/5). -/
theorem one_link (p : ι) (wp : w p = 0) (n : ℕ) :
    Modes 1 (diagonal w) (rows (link p) n) (cut fixed n) w (cut shifted n) := by
  cases n with
  | zero =>
    refine ⟨1, ?_, ?_⟩
    · have h : rows (link p) 0 = 0 := by ext i; exact Fin.elim0 i
      simp [mass, h]
    · rw [diag_join]
      simp [stiffness, show cut fixed 0 = cut shifted 0 from funext (fun i => Fin.elim0 i)]
  | succ n =>
    let F : ι → ℝ := fun i => if i = p then 5 / 4 else 1
    let G : Fin (n+1) → ℝ := fun i => if i = 0 then 4 / 5 else 1
    let B := rows (link p) (n+1)
    let E : Matrix ι (Fin (n+1)) ℝ := Matrix.of fun i k =>
      if k = 0 then (if i = p then 3 / 5 else 0) else 0
    have hb (k : Fin (n+1)) (j : ι) : B k j =
        if k = 0 then (if j = p then 3 / 4 else 0) else 0 := by
      by_cases hk : k = 0
      · simp [B, rows, link, hk]
      · simp [B, rows, link, hk]
    have he : diagonal F * E = Bᵀ := by
      ext i j
      rw [Matrix.diagonal_mul, Matrix.transpose_apply, hb]
      by_cases hi : i = p <;> by_cases hj : j = 0 <;> norm_num [E, F, hi, hj]
    have he' : Eᵀ * diagonal F = B := by
      simpa [transpose_mul] using congrArg Matrix.transpose he
    have hF : 1 + Bᵀ * B = diagonal F * diagonal F := by
      ext i j
      rw [Matrix.add_apply, Matrix.mul_apply, diagonal_mul_diagonal]
      simp only [Matrix.transpose_apply, hb, ite_mul, zero_mul, mul_ite, mul_zero,
        sum_ite_eq', mem_univ, ite_true]
      by_cases hi : i = p <;> by_cases hj : j = p <;> by_cases hij : i = j <;>
        norm_num [F, Matrix.one_apply, diagonal_apply, hi, hj, hij] <;> grind
    have hG : Eᵀ * E + diagonal G * diagonal G = 1 := by
      ext i j
      rw [Matrix.add_apply, Matrix.mul_apply, diagonal_mul_diagonal]
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hij : i = j <;>
        norm_num [E, G, Matrix.one_apply, diagonal_apply, hi, hj, hij, ite_mul, mul_ite] <;> grind
    have hz : diagonal w * E = 0 := by
      ext i j
      rw [Matrix.diagonal_mul]
      by_cases hi : i = p <;> by_cases hj : j = 0 <;> simp [E, hi, hj, wp]
    have hz' : Eᵀ * diagonal w = 0 := by
      simpa [transpose_mul] using congrArg Matrix.transpose hz
    have hf : diagonal F * diagonal w * diagonal F = diagonal w := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases hi : i = p <;> simp [F, hi, wp]
    have hg : diagonal G * diagonal (cut shifted (n+1)) * diagonal G =
        diagonal (cut fixed (n+1)) := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases hi : i = 0
      · norm_num [G, cut, shifted, fixed, hi]
      · simp [G, cut, shifted, hi, show i.val ≠ 0 from fun e => hi (Fin.ext e)]
    refine ⟨fromBlocks (diagonal F) E 0 (diagonal G), ?_, ?_⟩
    · change mass 1 B = _
      simp [mass, fromBlocks_transpose, fromBlocks_multiply, he, he', hF, hG,
        -diagonal_mul_diagonal]
    · rw [diag_join]
      simp [stiffness, fromBlocks_transpose, fromBlocks_multiply, hf, hg, hz',
        -fromBlocks_diagonal, -diagonal_mul_diagonal,
        show diagonal F * diagonal w * E = 0 by rw [Matrix.mul_assoc, hz, Matrix.mul_zero]]

private theorem fixed_pos (i : ℕ) : 0 < fixed i := by unfold fixed; positivity

private theorem fixed_mono : StrictMono fixed :=
  fun i j h => by unfold fixed; exact add_lt_add_left (Nat.cast_lt.mpr h) _

private theorem shifted_mono : Monotone shifted := by
  intro i j hij
  by_cases hj : j = 0
  · have : i = 0 := by omega
    simp [this, hj]
  by_cases hi : i = 0
  · have h : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    simp [shifted, hi, hj, fixed]
    linarith
  · simpa [shifted, hi, hj] using fixed_mono.monotone hij

private theorem lineSum {f : ℕ → ℝ} (h : ∀ k, k ≠ 0 → f k = 0) : HasSum f (f 0) := by
  refine (hasSum_ite_eq 0 (f 0)).congr_fun ?_
  intro k
  by_cases hk : k = 0 <;> simp [hk, h]

/-- A genuine infinite sequence of pencil diagonalizations. -/
theorem linked (p : ι) (wp : w p = 0) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) :
    Sections 1 (diagonal w) (link p) fixed shifted (fun _ => w) (fun _ => shifted) w where
  pos := fixed_pos
  mono := fixed_mono.monotone
  unbounded := tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  inertia := by simp
  gram i j := (lineSum (f := fun k => link p k i * link p k j)
    (by intro k hk; simp [link, hk])).summable
  modes := one_link p wp
  order _ := fun _ _ hi => shifted_mono hi
  before _ j i := (hw j).2.trans (le_trans (by norm_num [shifted] : 1 ≤ shifted 0)
    (shifted_mono (Nat.zero_le i)))
  nonneg _ j := (hw j).1
  headLimit _ := tendsto_const_nhds
  limit _ := tendsto_const_nhds

/-- A scalar test with nonzero residue and one active line. -/
theorem translation :
    (∏ i : Fin 1, cut shifted 1 i / cut fixed 1 i) = 25 / 16 ∧
    (∑ i : Fin 1, ((cut fixed 1 i)⁻¹ - (cut shifted 1 i)⁻¹)) = 9 / 25 := by
  have he := one_link (w := 0) () rfl 1
  rw [show diagonal (0 : Unit → ℝ) = 0 from diagonal_zero,
    show (1 : Square Unit) = scalar (1 + 0) by ext ⟨⟩ ⟨⟩; simp [scalar]] at he
  have hl := law41finite (ρ := 1) (moment := 9 / 16) (g := 1) (total := 9 / 16) one_pos he
    (fun i => fixed_pos i) (fun _ _ hi => fixed_mono hi)
    (by intro i; fin_cases i; norm_num [rows, link])
    (fun _ _ hi => shifted_mono hi)
    (by intro i; fin_cases i; norm_num [cut, shifted])
    (by norm_num [rows, link, Fin.sum_univ_one])
    (by norm_num [rows, link, Fin.sum_univ_one, cut, fixed]) (by norm_num)
  convert hl.2.2 using 2 <;> norm_num

def added : Square Three := diagonal (fun i => if i = 0 then 9 / 16 else 0)

theorem added_det : (1 + added).det = 25 / 16 := by
  norm_num [Matrix.det_fin_three, added, diagonal_apply, Matrix.one_apply]

/-- The three-coordinate test has a nontrivial mass change and a nonzero trace. -/
theorem cyclic :
    HasProd (fun i => shifted i / fixed i) (25 / 16) ∧
    HasSum (fun i => (fixed i)⁻¹ - (shifted i)⁻¹) (9 / 25) := by
  have h := linked (w := 0) (0 : Three) rfl (by simp)
  rw [show diagonal (0 : Three → ℝ) = 0 from diagonal_zero] at h
  have hm : Moments 1 (1 + added) added (link 0) fixed := by
    constructor
    · intro i j
      have hl := lineSum (f := fun k => link 0 k i * link 0 k j) (by
        intro k hk; simp [link, hk])
      convert hl using 1
      rw [Matrix.add_apply, add_sub_cancel_left]
      fin_cases i <;> fin_cases j <;> norm_num [added, diagonal_apply, link]
    · intro i j
      have hl := lineSum (f := fun k => (fixed k)⁻¹ * (link 0 k i * link 0 k j)) (by
        intro k hk; simp [link, hk])
      convert hl using 1
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hij : i = j <;>
        norm_num [fixed, added, diagonal_apply, link, hi, hj, hij] <;> grind
  have he := law42 (dry := 1) (impulse := 0) (zhuk := added) (surface := added)
    (ρ := 1) (g := 1) one_pos (by rw [add_zero]; exact h) (by simpa using hm)
    (by norm_num [added_det])
  let D : Square Three := diagonal fun i => if i = 0 then 16 / 25 else 1
  have hd : (1 + added)⁻¹ = D := by
    apply inv_eq_right_inv
    ext i j
    unfold D
    rw [Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> norm_num [added, diagonal_apply, Matrix.one_apply]
  obtain ⟨_, hprod, hsum⟩ := he
  rw [hd] at hsum
  refine ⟨by simpa [added_det] using hprod, ?_⟩
  norm_num [D, added, Matrix.trace, Fin.sum_univ_succ, Three] at hsum
  exact hsum

/-- The shear may have any 3 by 3 block, with no sparsity or symmetry restriction. -/
def shear (L : Square Three) : Square Six := fromBlocks 1 L 0 1

def dry (L : Square Three) : Square Six := (shear L)ᵀ * shear L

def mixed (L : Square Three) (k : ℕ) (j : Six) : ℝ :=
  if k = 0 then 3 / 4 * shear L (.inl 0) j else 0

theorem dry_det (L : Square Three) : (dry L).det = 1 := by
  simp [dry, det_mul, shear]

theorem dry_blocks (L : Square Three) :
    cyclicBlock (dry L) = 1 ∧ (dry L).submatrix Sum.inl Sum.inr = L := by
  simp only [dry, shear, fromBlocks_transpose, fromBlocks_multiply, transpose_one,
    transpose_zero, Matrix.one_mul, Matrix.zero_mul, add_zero]
  exact ⟨rfl, rfl⟩

theorem shear_stiffness (L : Square Three) :
    restoring 1 = (shear L)ᵀ * diagonal (head6 (fun _ => 1)) * shear L := by
  have hd : diagonal (head6 (fun _ => 1)) = restoring 1 := by
    ext i j
    cases i <;> cases j <;> simp [head6, restoring, diagonal_apply, Matrix.one_apply]
  rw [hd]
  simp [restoring, shear, fromBlocks_transpose, fromBlocks_multiply]

theorem bare (L : Square Three) : Bare (dry L) 1 (fun _ => 1) :=
  ⟨shear L, rfl, shear_stiffness L⟩

theorem coupled (L : Square Three) :
    Sections (dry L) (restoring 1) (mixed L) fixed shifted
      (fun _ => head6 (fun _ => 1)) (fun _ => shifted) (head6 (fun _ => 1)) := by
  let w := head6 (fun _ => 1)
  let p : Six := .inl 0
  have h := linked (w := w) p rfl (by rintro (i|i) <;> simp [w, head6])
  refine ⟨h.pos, h.mono, h.unbounded, by simp [dry_det], ?_, ?_, h.order, h.before,
    h.nonneg, h.headLimit, h.limit⟩
  · intro i j
    exact (lineSum (f := fun k => mixed L k i * mixed L k j)
      (by intro k hk; simp [mixed, hk])).summable
  · intro n
    have hr : rows (link p) n * shear L = rows (mixed L) n := by
      ext i j
      by_cases hi : i.val = 0 <;> simp [Matrix.mul_apply, rows, link, mixed, hi, ite_mul, p]
    have he := (h.modes n).change (shear L)
    unfold w at he
    rw [hr, Matrix.mul_one, ← shear_stiffness] at he
    exact he

/-- Full cyclic-restored coupling and coincident bare and restored triples.
All three restored frequencies are one. The first tank ratio is 25/16. -/
theorem restored (L : Square Three) :
    HasProd (fun i => shifted i / fixed i)
      ((cyclicBlock (dry L) + added).det * (1 : Square Three).det / (dry L).det) := by
  have hm (i j : Three) : HasSum (fun k => mixed L k (.inl i) * mixed L k (.inl j))
      (added i j - cyclicBlock 0 i j) := by
    have hl := lineSum (f := fun k => mixed L k (.inl i) * mixed L k (.inl j))
      (by intro k hk; simp [mixed, hk])
    convert hl using 1
    fin_cases i <;> fin_cases j <;>
      norm_num [mixed, shear, cyclicBlock, added, diagonal_apply, Matrix.one_apply]
  have he := law43 (dry := dry L) (impulse := 0) (K := 1) (zhuk := added)
    (coupling := mixed L) (x := fixed) (z := shifted) (Z := fun _ => shifted)
    (v := fun _ => 1) (V := fun _ _ => 1) (by rw [add_zero]; exact coupled L) hm
    (by norm_num [(dry_blocks L).1, dry_det, added_det])
  obtain ⟨_, _, _, _, _, p, hp, he⟩ := he
  simp only [prod_const_one, one_mul, add_zero] at he
  exact he ▸ hp

end Examples

section ActiveSpectrum

/-- Simultaneous diagonalization for a Gram mass, before sorting. -/
private theorem gram_modes {S T : Square ι} (hs : S.det ≠ 0) (ht : T.PosSemidef) :
    ∃ (V : Square ι) (d : ι → ℝ), Sᵀ * S = Vᵀ * V ∧
      T = Vᵀ * diagonal d * V ∧ (∀ j, 0 ≤ d j) := by
  have hd : (S⁻¹ᵀ * T * S⁻¹).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      ht.conjTranspose_mul_mul_same S⁻¹
  let U := hd.isHermitian.eigenvectorUnitary
  let Q : Square ι := U
  have hu : Q * Qᵀ = 1 := by
    have hh : Q * star Q = 1 := U.property.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hh
  have he : S⁻¹ᵀ * T * S⁻¹ = Q * diagonal hd.isHermitian.eigenvalues * Qᵀ := by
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
    rw [Matrix.mul_assoc T, hsi, Matrix.mul_one] at hl
    rw [transpose_mul, transpose_transpose]
    simpa only [Matrix.mul_assoc] using hl

/-- Existence of the finite scalar modes follows from the real spectral theorem. -/
theorem scalar_modes {m : ℝ} (hm : 0 < m) (ha : ∀ i, 0 < a i)
    (C : Matrix (Fin N) Unit ℝ) :
    ∃ y, Modes (scalar m) 0 C a 0 y ∧ Monotone y ∧ (∀ i, 0 ≤ y i) := by
  let S : Square (Unit ⊕ Fin N) := fromBlocks (scalar (Real.sqrt m)) 0 C 1
  have hs : S.det ≠ 0 := by
    rw [show S = fromBlocks (scalar (Real.sqrt m)) 0 C 1 from rfl, det_fromBlocks_zero₁₂,
      scalar_det, det_one, mul_one]
    positivity
  have he : mass (scalar m) C = Sᵀ * S := by
    have hu : (scalar (Real.sqrt m))ᵀ * scalar (Real.sqrt m) = scalar m := by
      ext ⟨⟩ ⟨⟩
      simp [scalar, Matrix.mul_apply, Real.mul_self_sqrt hm.le]
    simp [mass, S, fromBlocks_transpose, fromBlocks_multiply, hu]
  have ht : (stiffness (0 : Square Unit) a).PosSemidef := by
    rw [stiffness, ← diagonal_zero, fromBlocks_diagonal]
    apply PosSemidef.diagonal
    rintro (i|i)
    · exact le_rfl
    · exact (ha i).le
  obtain ⟨U, d, hu, hk, hd⟩ := gram_modes hs ht
  have hU : U.det ≠ 0 := by
    have hu' := det_mass (scalar m) C
    rw [he, hu, det_mul, det_transpose, scalar_det] at hu'
    exact left_ne_zero_of_mul (hu'.trans_ne hm.ne')
  have hz : ∃ i, d i = 0 := by
    have he' := congrArg Matrix.det hk
    rw [stiffness, det_fromBlocks_zero₂₁, det_zero, zero_mul, det_mul, det_mul,
      det_transpose, det_diagonal] at he'
    by_contra! hn
    exact mul_ne_zero (mul_ne_zero hU (prod_ne_zero_iff.mpr fun i _ => hn i)) hU he'.symm
  obtain ⟨j, hj⟩ := hz
  let e := Equiv.swap (.inl ()) j
  let f := fun i : Fin N => d (e (.inr i))
  let P := (Equiv.sumCongr (Equiv.refl Unit) (Tuple.sort f)).trans e
  have hp : Sum.elim (0 : Unit → ℝ) (f ∘ Tuple.sort f) = d ∘ P := by
    funext i
    rcases i with (⟨⟩|i)
    · simp [P, e, hj]
    · rfl
  refine ⟨f ∘ Tuple.sort f, ⟨U.submatrix P id, ?_, ?_⟩, Tuple.monotone_sort f, fun _ => hd _⟩
  · rw [transpose_submatrix, submatrix_mul_equiv, he, hu]
    rfl
  · rw [hp, ← submatrix_diagonal_equiv, transpose_submatrix,
      submatrix_mul_equiv, submatrix_mul_equiv, hk]
    rfl

variable {b : ℕ → Unit → ℝ} {m : ℝ}

private theorem secular_eq (h : Modes (scalar m) 0 (rows b N) (cut x N) 0 (cut z N))
    (hx : ∀ i, 0 < x i) (hs : StrictMono x) (hb : ∀ i, b i () ≠ 0)
    {k : ℕ} (hk : k < N) (hz : 0 < z k) :
    m + ∑ i ∈ range N, x i / (x i - z k) * (b i () * b i ()) = 0 := by
  have hn (i : Fin N) : cut x N i + -z k ≠ 0 :=
    sub_ne_zero.mpr (h.active_ne (fun j => hx j) (fun _ _ e => hs e)
      (fun j => hb j) i ⟨k, hk⟩)
  have he := h.secular (neg_ne_zero.mpr hz.ne') hn
  rw [prod_eq_zero (mem_univ (⟨k, hk⟩ : Fin N)) (by simp [cut]), mul_zero] at he
  rw [← Fin.sum_univ_eq_sum_range]
  exact (mul_eq_zero.mp he.symm).resolve_left (prod_ne_zero_iff.mpr fun i _ => hn i)

private theorem term_mono {a u v : ℝ} (ha : 0 < a) (hu : u ≤ v)
    (hg : a < u ∨ v < a) : a / (a - u) ≤ a / (a - v) := by
  rcases hg with he|he
  · have h₁ : 0 < u - a := by linarith
    have h₂ : u - a ≤ v - a := by linarith
    rw [← neg_sub u a, ← neg_sub v a, div_neg, div_neg]
    exact neg_le_neg (div_le_div_of_nonneg_left ha.le h₁ h₂)
  exact div_le_div_of_nonneg_left ha.le (by linarith) (by linarith)

/-- In the all-active scalar case there is no spectral existence or convergence
hypothesis. Construct the finite modes and show that adjoining one pole lowers
each previously present root. -/
theorem active_spectrum (hm : 0 < m) (hx : ∀ i, 0 < x i) (hs : StrictMono x)
    (hu : Tendsto x atTop atTop) (hb : ∀ i, b i () ≠ 0)
    (hB : Summable (fun i => b i () * b i ())) :
    ∃ z Z, Sections (scalar m) 0 b x z 0 Z 0 := by
  choose Y hY hy hp using fun n =>
    scalar_modes (a := cut x n) hm (fun i => hx i) (rows b n)
  let Z := fun n i => if hi : i < n then Y n ⟨i, hi⟩ else 0
  have he (n : ℕ) : cut (Z n) n = Y n := by
    funext i
    simp [cut, Z, i.isLt]
  have hz (n : ℕ) : Modes (scalar m) 0 (rows b n) (cut x n) 0 (cut (Z n) n) := by
    rw [he]
    exact hY n
  have hi (n : ℕ) := (hz n).strict (fun i => hx i) (fun _ _ e => hs e)
    (fun i => hb i) (by rw [he]; exact hy n) (by rw [he]; exact hp n)
  have hl (n k : ℕ) (hk : k < n) : x k < Z n k := (hi n).1 ⟨k, hk⟩
  have hr (n k : ℕ) (hk : k < n) : Z (n+1) k < x (k+1) :=
    (hi (n+1)).2 ⟨k, by omega⟩ ⟨k+1, by omega⟩ rfl
  have hroot (n k : ℕ) (hk : k < n) := secular_eq (hz n) hx hs hb hk
    ((hx k).trans (hl n k hk))
  have hstep (n k : ℕ) (hk : k < n) : Z (n+1) k ≤ Z n k := by
    by_contra! he'
    have hle : (∑ i ∈ range n, x i / (x i - Z n k) * (b i () * b i ())) ≤
        ∑ i ∈ range n, x i / (x i - Z (n+1) k) * (b i () * b i ()) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (term_mono (hx i) he'.le ?_) (mul_self_nonneg _)
      rcases le_or_gt i k with h|h
      · exact Or.inl ((hs.monotone h).trans_lt (hl n k hk))
      · exact Or.inr ((hr n k hk).trans_le (hs.monotone h))
    have hlast := mul_pos (div_pos (hx n) (sub_pos.mpr
      ((hr n k hk).trans_le (hs.monotone hk)))) (mul_self_pos.mpr (hb n))
    have hnew := hroot (n+1) k (by omega)
    rw [sum_range_succ] at hnew
    linarith [hroot n k hk]
  let z := fun k => ⨅ n, Z (n + (k+1)) k
  refine ⟨z, Z, hx, hs.monotone, hu, by rw [scalar_det]; exact hm.ne',
    (by rintro ⟨⟩ ⟨⟩; exact hB), hz, ?_, ?_, (by simp), (fun _ => tendsto_const_nhds), ?_⟩
  · intro n
    rw [he]
    exact hy n
  · intro n j
    rw [he]
    exact hp n
  · intro k
    apply (tendsto_add_atTop_iff_nat (k+1)).mp
    apply tendsto_atTop_ciInf
    · apply antitone_nat_of_succ_le
      intro n
      rw [Nat.add_right_comm n 1]
      exact hstep _ _ (by omega)
    · refine ⟨x k, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact (hl _ _ (by omega)).le

/-- The resulting infinite scalar frequencies really solve the modal equation.
The adjacent poles give a uniform bound for every rational multiplier near a root. -/
theorem Sections.active_root (h : Sections (scalar m) 0 b x z 0 Z 0)
    (hs : StrictMono x) (hb : ∀ i, b i () ≠ 0) (k : ℕ) :
    HasSum (fun i => x i / (x i - z k) * (b i () * b i ())) (-m) := by
  have hgap := h.strict hs hb k
  let d := min (z k - x k) (x (k+1) - z k)
  have hd : 0 < d := lt_min (sub_pos.mpr hgap.1) (sub_pos.mpr hgap.2)
  let L := 1 + (|z k| + d / 2) / (d / 2)
  have hL : 0 ≤ L := by unfold L; positivity
  let F := fun (u : ℝ) i => x i / (x i - u) * (b i () * b i ())
  have hbound (u : ℝ) (hu : |z k - u| < d / 2) (i : ℕ) :
      ‖F u i‖ ≤ L * (b i () * b i ()) := by
    have hgap' : d ≤ |x i - z k| := by
      rcases le_or_gt i k with he|he
      · refine (min_le_left _ _).trans ?_
        linarith [hs.monotone he, neg_le_abs (x i - z k)]
      · refine (min_le_right _ _).trans ?_
        linarith [hs.monotone (show k+1 ≤ i from he), le_abs_self (x i - z k)]
    rw [Real.norm_eq_abs]
    exact away_bound hd hgap' hu (b i ())
  have hsum := (h.gram () ()).mul_left L
  have ht : Summable (F (z k)) :=
    hsum.of_norm_bounded (hbound _ (by simpa using half_pos hd))
  let G := fun n i => if i < n then F (Z n k) i else 0
  have hl : Tendsto (fun n => ∑' i, G n i) atTop (𝓝 (∑' i, F (z k) i)) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun i => ?_) ?_
    · have hu : Tendsto (fun n => F (Z n k) i) atTop (𝓝 (F (z k) i)) :=
        (tendsto_const_nhds.div (tendsto_const_nhds.sub (h.limit k))
          (sub_ne_zero.mpr (h.active_ne hs hb i k))).mul_const _
      exact hu.congr' ((eventually_gt_atTop i).mono fun n hn => by simp [G, hn])
    · have hu := ((tendsto_const_nhds (x := z k)).sub (h.limit k)).abs
      rw [sub_self, abs_zero] at hu
      filter_upwards [hu.eventually (gt_mem_nhds (half_pos hd))] with n hn i
      by_cases hi : i < n
      · simpa [G, hi] using hbound (Z n k) hn i
      · simp [G, hi, mul_nonneg hL (mul_self_nonneg (b i ()))]
  have he : (∑' i, F (z k) i) = -m :=
    tendsto_nhds_unique_of_eventuallyEq hl tendsto_const_nhds (by
      filter_upwards [eventually_gt_atTop k] with n hn
      rw [tsum_eq_sum (s := range n) (fun i hi => by simp [G, mem_range.mpr.mt hi])]
      have hr := secular_eq (h.modes n) h.pos hs hb hn
        ((h.pos k).trans_le (h.approx.lower n k hn))
      refine (sum_congr rfl (g := F (Z n k)) (fun i hi => by simp [G, mem_range.mp hi])).trans ?_
      exact eq_neg_of_add_eq_zero_right hr)
  exact he ▸ ht.hasSum

/-- There is at most one root per open gap in the scalar secular equation. -/
theorem root_unique (hx : ∀ i, 0 < x i) (hs : StrictMono x) (hb : ∀ i, b i () ≠ 0)
    {k : ℕ} {u v : ℝ} (hu : u ∈ Set.Ioo (x k) (x (k+1)))
    (hv : v ∈ Set.Ioo (x k) (x (k+1)))
    (fu : HasSum (fun i => x i / (x i - u) * (b i () * b i ())) (-m))
    (fv : HasSum (fun i => x i / (x i - v) * (b i () * b i ())) (-m)) : u = v := by
  wlog h : u ≤ v generalizing u v
  · exact (this hv hu fv fu (le_of_not_ge h)).symm
  by_contra e
  have hlt := h.lt_of_ne e
  refine (lt_irrefl (-m)) (hasSum_lt (i := k+1) ?_ ?_ fu fv)
  · intro i
    refine mul_le_mul_of_nonneg_right (term_mono (hx i) h ?_) (mul_self_nonneg _)
    rcases le_or_gt i k with he|he
    · exact Or.inl ((hs.monotone he).trans_lt hu.1)
    · exact Or.inr (hv.2.trans_le (hs.monotone he))
  · exact mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_left (hx _) (sub_pos.mpr hv.2) (by linarith))
      (mul_self_pos.mpr (hb _))

/-- Scalar law with only fixed-tank data as input, defining the coupled
frequencies by the infinite modal equation. -/
theorem law41exists {dry total impulse ρ moment g : ℝ}
    (hx : ∀ i, 0 < x i) (hs : StrictMono x) (hu : Tendsto x atTop atTop)
    (hb : ∀ i, b i () ≠ 0)
    (hm : HasSum (fun i => b i () * b i ()) (total - impulse))
    (hf : HasSum (fun i => (x i)⁻¹ * (b i () * b i ())) (ρ * moment / g))
    (ha : 0 < dry + impulse) :
    ∃ z : ℕ → ℝ, (∀ k, HasSum (fun i => x i / (x i - z k) * (b i () * b i ()))
      (-(dry + impulse))) ∧
    (∀ i, x i < z i ∧ z i < x (i+1)) ∧
    HasProd (fun i => z i / x i) ((dry + total) / (dry + impulse)) ∧
    HasSum (fun i => (x i)⁻¹ - (z i)⁻¹) (ρ * moment / (g * (dry + total))) := by
  obtain ⟨z, Z, h⟩ := active_spectrum ha hx hs hu hb hm.summable
  exact ⟨z, h.active_root hs hb, law41 h hs hb hm hf ha⟩

end ActiveSpectrum

/-- An infinite all-active test with geometric poles and modal masses. -/
theorem Examples.all_active :
    ∃ z : ℕ → ℝ, (∀ i, (2 : ℝ)^i < z i ∧ z i < 2^(i+1)) ∧
      HasProd (fun i => z i / 2^i) (7 / 3) ∧
      HasSum (fun i => ((2 : ℝ)^i)⁻¹ - (z i)⁻¹) (24 / 49) := by
  let b : ℕ → Unit → ℝ := fun i _ => (1 / 2 : ℝ)^i
  have hm : HasSum (fun i => b i () * b i ()) (4 / 3 - 0) := by
    have hl := hasSum_geometric_of_lt_one (r := 1/4) (by norm_num) (by norm_num)
    convert hl using 1
    · funext i
      dsimp [b]
      rw [← mul_pow]
      norm_num
    · norm_num
  have hf : HasSum (fun i => ((2 : ℝ)^i)⁻¹ * (b i () * b i ())) (1 * (8 / 7) / 1) := by
    have hl := hasSum_geometric_of_lt_one (r := 1/8) (by norm_num) (by norm_num)
    convert hl using 1
    · funext i
      dsimp [b]
      rw [← inv_pow, ← mul_pow, ← mul_pow]
      norm_num
    · norm_num
  obtain ⟨z, _, hi, hp, hs⟩ := law41exists (x := fun i => (2 : ℝ)^i) (dry := 1)
    (impulse := 0) (total := 4 / 3) (ρ := 1) (moment := 8 / 7) (g := 1) (b := b)
    (fun _ => by positivity) (pow_right_strictMono₀ (by norm_num))
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)) (by intro i; unfold b; positivity)
    hm hf (by norm_num)
  refine ⟨z, hi, ?_, ?_⟩
  · convert hp using 1
    norm_num
  · convert hs using 1
    norm_num

/-- When the restored triple is listed in increasing order at each cutoff,
its limit and the paired tail form a single nondecreasing positive sequence. -/
theorem law43_order {M : Square Six} {K : Square Three} {c : ℕ → Six → ℝ}
    {μ : ℕ → ℝ} {V : ℕ → Three → ℝ}
    (s : Sections M (restoring K) c x (fun n => μ (n+3))
      (fun n => head6 (V n)) Z (head6 fun j => μ j))
    (ho : ∀ n, Monotone (V n))
    (hp : ∀ j : Three, 0 < μ j) :
    Monotone μ ∧ (∀ i, 0 < μ i) ∧ Tendsto μ atTop atTop ∧ (∀ i, x i ≤ μ (i+3)) := by
  have hm : Monotone μ := by
    intro i j hij
    by_cases hi : i < 3
    · by_cases hj : j < 3
      · exact le_of_tendsto_of_tendsto' (s.headLimit (.inr ⟨i, hi⟩))
          (s.headLimit (.inr ⟨j, hj⟩)) fun n => ho n hij
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
        refine le_of_tendsto_of_tendsto (s.headLimit (.inr ⟨i, hi⟩)) (s.limit k) ?_
        filter_upwards [eventually_gt_atTop k] with n hn
        exact s.before n (.inr ⟨i, hi⟩) ⟨k, hn⟩
    · obtain ⟨u, rfl⟩ : ∃ u, i = u + 3 := ⟨i - 3, by omega⟩
      obtain ⟨v, rfl⟩ : ∃ v, j = v + 3 := ⟨j - 3, by omega⟩
      exact s.interlace.2.1 (show u ≤ v by omega)
  exact ⟨hm, fun i => (hp 0).trans_le (hm (Nat.zero_le i)),
    (tendsto_add_atTop_iff_nat 3).mp s.interlace.2.2, s.interlace.1⟩

end Sloshing.Vehicle

