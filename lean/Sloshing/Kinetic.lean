-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Infinite
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

@[expose] public section
noncomputable section
namespace Sloshing.Kinetic

/-!
# Law 4. The sheared kinetic Hilbert space and compact resolvent

As in `Infinite`, x denotes the **squared** uncoupled frequencies. We use
two copies of a real Hilbert sum. In the form coordinates the modal variable
is multiplied by √x, and in the kinetic coordinates the inner product is
exactly the mass pairing. Shifting by the mass includes the cyclic modes
as eigenvectors of the inverse with eigenvalue one.

* `mass_equiv` realizes M as C* C with C a continuous linear equivalence.
  `mass_estimates` and `form_estimates` use the coordinates of `Infinite`.
* `embedding` sends (Q,u) to (Q,u/√x). Its image is the form domain.
  `tail_bound` proves compactness by finite dimensional truncation.
  `mass_subsequence` expresses the result directly for sequences of states.
* With J = C ∘ embedding and B the shifted form, `resolvent` is J B⁻¹ J*.
  `resolvent_eq_iff` and `resolvent_range` identify its equation and domain.
* `ordered_basis` uses mathlib's compact self-adjoint spectral theorem.
  `spectrum` supplies the exact input to `Infinite.SpectralBasis.sections`.
  `cyclic` and `restored` specialize the two laws to this basis.
-/

open Sloshing.Vehicle Sloshing.Infinite Matrix Filter Topology
open scoped RealInnerProductSpace InnerProductSpace MatrixOrder

abbrev Modes := lp (fun _ : ℕ => ℝ) 2
abbrev Rigid (I : Type) := EuclideanSpace ℝ I
abbrev X (I : Type) := WithLp 2 (Rigid I × Modes)

variable {I : Type} [Fintype I] {A R : Square I} {b : ℕ → I → ℝ} {x : ℕ → ℝ}

theorem mem_iff_sq {u : ℕ → ℝ} : Memℓp u 2 ↔ Sq u := by
  rw [memℓp_gen_iff (by norm_num)]
  norm_num [Sq, Real.norm_eq_abs]

def state (u : X I) : State I := (u.ofLp.1.ofLp, u.ofLp.2)

def pack (p : State I) (hp : Sq p.2) : X I :=
  WithLp.toLp 2 (WithLp.toLp 2 p.1, ⟨p.2, mem_iff_sq.mpr hp⟩)

omit [Fintype I] in
@[simp] theorem state_pack (p : State I) (hp : Sq p.2) : state (pack p hp) = p := rfl

omit [Fintype I] in
theorem state_injective : Function.Injective (state (I := I)) := by
  intro u v h
  apply WithLp.ofLp_injective 2
  refine Prod.ext (WithLp.ofLp_injective 2 (congrArg Prod.fst h)) ?_
  exact lp.ext (congrArg Prod.snd h)

theorem modes_inner (u v : Modes) : ⟪u, v⟫ = ∑' i, u i * v i := by
  rw [lp.inner_eq_tsum]
  exact tsum_congr fun i => by rw [Real.inner_apply]

theorem rigid_inner (p q : Rigid I) : ⟪p, q⟫ = p.ofLp ⬝ᵥ q.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

def coupling (hb : RowsSq b) : Rigid I →L[ℝ] Modes :=
  LinearMap.toContinuousLinearMap {
    toFun q := ⟨fun i => b i ⬝ᵥ q.ofLp, mem_iff_sq.mpr (hb.eval q.ofLp)⟩
    map_add' p q := by
      ext i
      exact dotProduct_add _ _ _
    map_smul' c p := by
      ext i
      exact dotProduct_smul _ _ _
  }

private theorem rigid_factor (ha : A.PosDef) :
    ∃ B : Rigid I ≃L[ℝ] Rigid I, ∀ p q, ⟪B p, B q⟫ = p.ofLp ⬝ᵥ A *ᵥ q.ofLp := by
  classical
  obtain ⟨C, hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.posSemidef.nonneg
  have he (p q : Rigid I) : ⟪C.toEuclideanLin p, C.toEuclideanLin q⟫ =
      p.ofLp ⬝ᵥ A *ᵥ q.ofLp := by
    rw [rigid_inner]
    change (C *ᵥ p.ofLp) ⬝ᵥ (C *ᵥ q.ofLp) = _
    have ht : star C = Cᵀ := by rw [star_eq_conjTranspose]; simp
    rw [hc, ht, ← mulVec_mulVec, dotProduct_mulVec _ Cᵀ, vecMul_transpose]
  have hi : Function.Injective C.toEuclideanLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    by_contra hn
    have hp' : p.ofLp ≠ 0 := fun h => hn (WithLp.ofLp_injective 2 h)
    have h := ha.dotProduct_mulVec_pos hp'
    rw [star_trivial, ← he, hp, inner_zero_left] at h
    exact (lt_irrefl _ h)
  exact ⟨(LinearEquiv.ofBijective C.toEuclideanLin
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv, he⟩

/-- Boundedly invertible change of Hilbert coordinates for the sheared mass.
This works on all of the ambient space, even outside the energy domain. -/
theorem mass_equiv (ha : A.PosDef) (hb : RowsSq b) :
    ∃ C : X I ≃L[ℝ] X I, ∀ p q, ⟪C p, C q⟫ = massPair A b (state p) (state q) := by
  obtain ⟨B, hB⟩ := rigid_factor ha
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Rigid I) Modes
  refine ⟨(e.trans (B.skewProd (.refl ℝ Modes) (coupling hb))).trans e.symm, ?_⟩
  intro p q
  rw [WithLp.prod_inner_apply]
  change ⟪B p.ofLp.1, B q.ofLp.1⟫ +
    ⟪p.ofLp.2 + coupling hb p.ofLp.1, q.ofLp.2 + coupling hb q.ofLp.1⟫ = _
  rw [hB, add_comm p.ofLp.2, add_comm q.ofLp.2, modes_inner]
  rfl

theorem mass_bounds (ha : A.PosDef) (hb : RowsSq b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u : X I,
      c * ‖u‖ ^ 2 ≤ massPair A b (state u) (state u) ∧
      massPair A b (state u) (state u) ≤ C * ‖u‖ ^ 2 := by
  obtain ⟨T, hT⟩ := mass_equiv ha hb
  let d := ‖T.symm.toContinuousLinearMap‖ ^ 2 + 1
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d⁻¹, ‖T.toContinuousLinearMap‖ ^ 2 + 1, inv_pos.mpr hd, by positivity, ?_⟩
  intro u
  rw [← hT, real_inner_self_eq_norm_sq, inv_mul_le_iff₀ hd]
  have h (S : X I ≃L[ℝ] X I) (v : X I) :
      ‖S v‖ ^ 2 ≤ (‖S.toContinuousLinearMap‖ ^ 2 + 1) * ‖v‖ ^ 2 := by
    have he := pow_le_pow_left₀ (norm_nonneg _) (S.toContinuousLinearMap.le_opNorm v) 2
    rw [mul_pow] at he
    exact he.trans (by gcongr; linarith)
  exact ⟨by simpa only [ContinuousLinearEquiv.symm_apply_apply] using h T.symm (T u), h T u⟩

/-- The mass estimates written in the modal coordinates of the pencil. -/
theorem mass_estimates (ha : A.PosDef) (hb : RowsSq b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p : State I, Sq p.2 →
      c * (p.1 ⬝ᵥ p.1 + ∑' i, p.2 i ^ 2) ≤ massPair A b p p ∧
      massPair A b p p ≤ C * (p.1 ⬝ᵥ p.1 + ∑' i, p.2 i ^ 2) := by
  obtain ⟨c, C, hc, hC, h⟩ := mass_bounds ha hb
  refine ⟨c, C, hc, hC, fun p hp => ?_⟩
  have he : ‖pack p hp‖ ^ 2 = p.1 ⬝ᵥ p.1 + ∑' i, p.2 i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, rigid_inner, modes_inner]
    simp only [sq]
    rfl
  rw [← he]
  exact h (pack p hp)

section Embedding

variable (hx : ∀ i, 0 < x i) (ho : Monotone x)

theorem div_bound {i n : ℕ} (hi : n ≤ i) (a : ℝ)
    (hx : ∀ i, 0 < x i) (ho : Monotone x) :
    ‖a / √(x i)‖ ≤ ‖(√(x n))⁻¹ * a‖ := by
  rw [div_eq_inv_mul, norm_mul, norm_mul, Real.norm_eq_abs (√(x i))⁻¹,
    Real.norm_eq_abs (√(x n))⁻¹, abs_of_pos (by have := hx i; positivity),
    abs_of_pos (by have := hx n; positivity)]
  exact mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (hx n)) (Real.sqrt_le_sqrt (ho hi)) |>
      fun h => by simpa using h) (norm_nonneg _)

/-- The inverse modal weight is a bounded diagonal operator. -/
def diagonalMap (hx : ∀ i, 0 < x i) (ho : Monotone x) : Modes →L[ℝ] Modes :=
  let c := (√(x 0))⁻¹
  let bound (u : Modes) (i : ℕ) : ‖u i / √(x i)‖ ≤ ‖(c • u) i‖ :=
    div_bound (Nat.zero_le i) _ hx ho
  let D : Modes →ₗ[ℝ] Modes := {
    toFun u := ⟨fun i => u i / √(x i), (c • u).memℓp.mono' (bound u)⟩
    map_add' u v := by
      ext i
      exact add_div _ _ _
    map_smul' a u := by
      ext i
      exact mul_div_assoc _ _ _
  }
  D.mkContinuous ‖c‖ fun u => by
    rw [← norm_smul]
    exact lp.norm_mono (by norm_num) (bound u)

def pad (n : ℕ) : (Fin n → ℝ) →L[ℝ] Modes :=
  LinearMap.toContinuousLinearMap {
    toFun v := ⟨fun i => if hi : i < n then v ⟨i, hi⟩ else 0, mem_iff_sq.mpr
      (summable_of_ne_finset_zero (s := Finset.range n) fun i hi => by
        simp [mt Finset.mem_range.mpr hi])⟩
    map_add' u v := by
      ext i
      by_cases hi : i < n <;> simp [hi]
    map_smul' a u := by
      ext i
      by_cases hi : i < n <;> simp [hi]
  }

def truncate (n : ℕ) : Modes →L[ℝ] Modes :=
  pad n ∘L ContinuousLinearMap.pi (fun i : Fin n => lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 i)

theorem truncate_apply (u : Modes) (n i : ℕ) :
    truncate n u i = if i < n then u i else 0 := by
  change (if h : i < n then u (⟨i, h⟩ : Fin n).val else 0) = _
  split <;> rfl

/-- Uniform tail estimate in operator norm. -/
theorem tail_bound (n : ℕ) :
    ‖truncate n ∘L diagonalMap hx ho - diagonalMap hx ho‖ ≤ (√(x n))⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro u
  have he : ‖(√(x n))⁻¹ • u‖ = (√(x n))⁻¹ * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [← he]
  apply lp.norm_mono (by norm_num)
  intro i
  change ‖truncate n (diagonalMap hx ho u) i - diagonalMap hx ho u i‖ ≤ _
  rw [truncate_apply]
  split
  · rw [sub_self, norm_zero]; exact norm_nonneg _
  · rename_i hi
    rw [zero_sub, norm_neg]
    exact div_bound (le_of_not_gt hi) _ hx ho

theorem compact_diagonal (hu : Tendsto x atTop atTop) :
    IsCompactOperator (diagonalMap hx ho) := by
  have ht : Tendsto (fun n => truncate n ∘L diagonalMap hx ho) atTop (𝓝 (diagonalMap hx ho)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (tail_bound hx ho)
      (Real.tendsto_sqrt_atTop.comp hu).inv_tendsto_atTop
  apply isCompactOperator_of_tendsto ht
  exact Eventually.of_forall fun n =>
    ((isCompactOperator_of_locallyCompactSpace_rng (pad n)).comp_clm
      (ContinuousLinearMap.pi (fun i : Fin n => lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 i))).comp_clm
        (diagonalMap hx ho)

def embedding (I : Type) [Fintype I] (hx : ∀ i, 0 < x i) (ho : Monotone x) : X I →L[ℝ] X I :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Rigid I) Modes).symm.toContinuousLinearMap ∘L
    (WithLp.fstL 2 ℝ (Rigid I) Modes).prod
      (diagonalMap hx ho ∘L WithLp.sndL 2 ℝ (Rigid I) Modes)

theorem compact_embedding (hu : Tendsto x atTop atTop) :
    IsCompactOperator (embedding I hx ho) := by
  let P := WithLp.fstL 2 ℝ (Rigid I) Modes
  let Q := WithLp.sndL 2 ℝ (Rigid I) Modes
  let L := ContinuousLinearMap.inl ℝ (Rigid I) Modes
  let U := ContinuousLinearMap.inr ℝ (Rigid I) Modes
  have he : P.prod (diagonalMap hx ho ∘L Q) = L ∘L P + U ∘L (diagonalMap hx ho ∘L Q) := by
    apply ContinuousLinearMap.ext
    intro u
    change (P u, diagonalMap hx ho (Q u)) = (P u, (0 : Modes)) + (0, diagonalMap hx ho (Q u))
    simp
  unfold embedding
  rw [he]
  have h₁ : IsCompactOperator (L ∘L P) :=
    (isCompactOperator_of_locallyCompactSpace_dom P).clm_comp L
  have h₂ : IsCompactOperator (U ∘L (diagonalMap hx ho ∘L Q)) :=
    ((compact_diagonal hx ho hu).comp_clm Q).clm_comp U
  exact (h₁.add h₂).clm_comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Rigid I) Modes).symm.toContinuousLinearMap

theorem embedding_injective : Function.Injective (embedding I hx ho) := by
  intro u v h
  apply WithLp.ofLp_injective 2
  have he₁ := congrArg (fun w : X I => w.ofLp.1) h
  refine Prod.ext he₁ ?_
  ext i
  have he : u.ofLp.2 i / √(x i) = v.ofLp.2 i / √(x i) :=
    congrArg (fun w : X I => w.ofLp.2 i) h
  exact (div_left_inj₀ (Real.sqrt_pos.mpr (hx i)).ne').mp he

theorem embedding_symmetric : (embedding I hx ho).toLinearMap.IsSymmetric := by
  intro u v
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, modes_inner, modes_inner]
  refine congrArg (_ + ·) (tsum_congr fun i => ?_)
  change u.ofLp.2 i / √(x i) * v.ofLp.2 i = u.ofLp.2 i * (v.ofLp.2 i / √(x i))
  ring

theorem embedding_dense : DenseRange (embedding I hx ho) := by
  have hs := embedding_symmetric (I := I) hx ho
  change Dense (↑(LinearMap.range (embedding I hx ho).toLinearMap) : Set (X I))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure,
    hs.orthogonal_range, LinearMap.ker_eq_bot.mpr (embedding_injective hx ho),
    Submodule.orthogonal_eq_top_iff]

theorem weight_cancel (i : ℕ) (a b : ℝ) (hx : ∀ i, 0 < x i) :
    x i * (a / √(x i)) * (b / √(x i)) = a * b := by
  have h := (Real.sqrt_pos.mpr (hx i)).ne'
  field_simp
  rw [Real.sq_sqrt (hx i).le]
  ring

/-- Identification of the range, including the summability conditions
from `Infinite.space`. -/
def formPoint (u : X I) (hx : ∀ i, 0 < x i) (ho : Monotone x) : space I x :=
  ⟨state (embedding I hx ho u), mem_iff_sq.mp (diagonalMap hx ho u.ofLp.2).memℓp, by
    apply (mem_iff_sq.mp u.ofLp.2.memℓp).congr
    intro i
    change (u.ofLp.2 i) ^ 2 = |x i| * (u.ofLp.2 i / √(x i)) ^ 2
    rw [abs_of_pos (hx i), sq, sq, ← mul_assoc, weight_cancel i _ _ hx]⟩

theorem formPoint_surjective : Function.Surjective (fun u : X I => formPoint u hx ho) := by
  intro p
  have h : Sq (fun i => √(x i) * p.val.2 i) := by
    apply p.property.2.congr
    intro i
    rw [abs_of_pos (hx i), mul_pow, Real.sq_sqrt (hx i).le]
  refine ⟨WithLp.toLp 2 (WithLp.toLp 2 p.val.1, ⟨_, mem_iff_sq.mpr h⟩), ?_⟩
  apply Subtype.ext
  refine Prod.ext rfl (funext fun i => ?_)
  change √(x i) * p.val.2 i / √(x i) = p.val.2 i
  exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (hx i)).ne'

theorem form_stiff (u v : X I) :
    Kform R x (formPoint u hx ho) (formPoint v hx ho) =
      u.ofLp.1.ofLp ⬝ᵥ R *ᵥ v.ofLp.1.ofLp + ⟪u.ofLp.2, v.ofLp.2⟫ := by
  rw [modes_inner]
  change _ + ∑' i, x i * (u.ofLp.2 i / √(x i)) * (v.ofLp.2 i / √(x i)) = _
  exact congrArg (_ + ·) (tsum_congr fun i => weight_cancel i _ _ hx)

end Embedding

section Shift

variable (hx : ∀ i, 0 < x i) (ho : Monotone x) (C : X I ≃L[ℝ] X I)

/-- Inclusion of the form domain, expressed in kinetic coordinates. -/
def inclusion (hx : ∀ i, 0 < x i) (ho : Monotone x) (C : X I ≃L[ℝ] X I) : X I →L[ℝ] X I :=
  C.toContinuousLinearMap ∘L embedding I hx ho

theorem compact_inclusion (hu : Tendsto x atTop atTop) :
    IsCompactOperator (inclusion hx ho C) :=
  (compact_embedding hx ho hu).clm_comp C.toContinuousLinearMap

theorem dense_inclusion : DenseRange (inclusion hx ho C) :=
  C.surjective.denseRange.comp (embedding_dense hx ho) C.continuous

/-- The form of K + M on unweighted Hilbert coordinates. -/
def shifted (R : Square I) (hx : ∀ i, 0 < x i) (ho : Monotone x)
    (C : X I ≃L[ℝ] X I) : X I →L[ℝ] X I →L[ℝ] ℝ := by
  classical
  let P := WithLp.fstL 2 ℝ (Rigid I) Modes
  let Q := WithLp.sndL 2 ℝ (Rigid I) Modes
  let J := inclusion hx ho C
  exact (innerSL ℝ).bilinearComp P (R.toEuclideanLin.toContinuousLinearMap ∘L P) +
    (innerSL ℝ).bilinearComp Q Q + (innerSL ℝ).bilinearComp J J

theorem shifted_apply (u v : X I) :
    shifted R hx ho C u v = Kform R x (formPoint u hx ho) (formPoint v hx ho) +
      ⟪inclusion hx ho C u, inclusion hx ho C v⟫ := by
  classical
  rw [form_stiff]
  change ⟪u.ofLp.1, R.toEuclideanLin v.ofLp.1⟫ + ⟪u.ofLp.2, v.ofLp.2⟫ + _ = _
  rw [rigid_inner]
  rfl

theorem shifted_symm (hr : R.PosSemidef) (u v : X I) :
    shifted R hx ho C u v = shifted R hx ho C v u := by
  rw [shifted_apply, shifted_apply, stiff_symm hr, real_inner_comm]

/-- The inverse shear controls the rigid coordinate, while the stiffness
controls the weighted modal coordinate. No strict positivity of R is needed. -/
theorem shifted_bound (hr : R.PosSemidef) (u : X I) :
    ‖u‖ ^ 2 ≤ (‖C.symm.toContinuousLinearMap‖ ^ 2 + 1) * shifted R hx ho C u u := by
  let J := inclusion hx ho C
  have he : ‖embedding I hx ho u‖ ≤ ‖C.symm.toContinuousLinearMap‖ * ‖J u‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
      using! C.symm.toContinuousLinearMap.le_opNorm (C (embedding I hx ho u))
  have hq := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow] at hq
  have hq' : ‖u.ofLp.1‖ ^ 2 ≤ ‖C.symm.toContinuousLinearMap‖ ^ 2 * ‖J u‖ ^ 2 :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans hq
  have hr₀ := hr.dotProduct_mulVec_nonneg u.ofLp.1.ofLp
  rw [star_trivial] at hr₀
  rw [WithLp.prod_norm_sq_eq_of_L2, shifted_apply, form_stiff, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, add_mul, one_mul]
  refine add_le_add (hq'.trans ?_) ?_
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (add_nonneg hr₀ (sq_nonneg _)))
      (sq_nonneg _)
  · exact (le_add_of_nonneg_left hr₀).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem shifted_coercive (hr : R.PosSemidef) : IsCoercive (shifted R hx ho C) := by
  have hp : 0 < ‖C.symm.toContinuousLinearMap‖ ^ 2 + 1 := by positivity
  refine ⟨_, inv_pos.mpr hp, fun u => ?_⟩
  rw [mul_assoc, ← sq, inv_mul_le_iff₀ hp]
  exact shifted_bound hx ho C hr u

theorem shifted_upper (u : X I) :
    shifted R hx ho C u u ≤ ‖shifted R hx ho C‖ * ‖u‖ ^ 2 := by
  rw [sq, ← mul_assoc]
  exact (le_abs_self _).trans ((shifted R hx ho C).le_opNorm₂ _ _)

variable (hr : R.PosSemidef)

/-- Lax–Milgram solution with kinetic right hand side. -/
def solve (hr : R.PosSemidef) (hx : ∀ i, 0 < x i) (ho : Monotone x)
    (C : X I ≃L[ℝ] X I) : X I →L[ℝ] X I :=
  (shifted_coercive hx ho C hr).continuousLinearEquivOfBilin.symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.adjoint (inclusion hx ho C))

/-- In kinetic coordinates this is the resolvent at −1. -/
def resolvent (hr : R.PosSemidef) (hx : ∀ i, 0 < x i) (ho : Monotone x)
    (C : X I ≃L[ℝ] X I) : X I →L[ℝ] X I :=
  inclusion hx ho C ∘L solve hr hx ho C

theorem solve_eq (f u : X I) :
    shifted R hx ho C (solve hr hx ho C f) u = ⟪f, inclusion hx ho C u⟫ := by
  rw [← (shifted_coercive hx ho C hr).continuousLinearEquivOfBilin_apply]
  unfold solve
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.adjoint_inner_left]

theorem compact_resolvent (hu : Tendsto x atTop atTop) :
    IsCompactOperator (resolvent hr hx ho C) :=
  (compact_inclusion hx ho C hu).comp_clm (solve hr hx ho C)

theorem symmetric_resolvent : (resolvent hr hx ho C).toLinearMap.IsSymmetric := by
  intro f g
  change ⟪inclusion hx ho C (solve hr hx ho C f), g⟫ =
    ⟪f, inclusion hx ho C (solve hr hx ho C g)⟫
  rw [real_inner_comm, ← solve_eq hx ho C hr, ← solve_eq hx ho C hr, shifted_symm hx ho C hr]

theorem selfadjoint_resolvent : IsSelfAdjoint (resolvent hr hx ho C) :=
  (symmetric_resolvent hx ho C hr).isSelfAdjoint

theorem positive_resolvent {f : X I} (hf : f ≠ 0) : 0 < ⟪resolvent hr hx ho C f, f⟫ := by
  have hn : solve hr hx ho C f ≠ 0 := by
    intro he
    have hz : (fun v : X I => ⟪f, v⟫) = fun _ => 0 := by
      apply (dense_inclusion hx ho C).equalizer (continuous_const.inner continuous_id)
        continuous_const
      funext u
      change ⟪f, inclusion hx ho C u⟫ = 0
      rw [← solve_eq hx ho C hr, he, map_zero]
      rfl
    exact hf (inner_self_eq_zero.mp (congrFun hz f))
  obtain ⟨c, hc, h⟩ := shifted_coercive hx ho C hr
  rw [real_inner_comm]
  change 0 < ⟪f, inclusion hx ho C (solve hr hx ho C f)⟫
  rw [← solve_eq hx ho C hr]
  exact lt_of_lt_of_le (mul_pos (mul_pos hc (norm_pos_iff.mpr hn)) (norm_pos_iff.mpr hn)) (h _)

/-- Convert a resolvent eigenvector to a *strong* pencil mode with
the same kinetic normalization. The modal operator domain is a conclusion. -/
theorem strong_mode (hb : RowsSq b)
    (hC : ∀ p q, ⟪C p, C q⟫ = massPair A b (state p) (state q))
    {f : X I} {t : ℝ} (ht : 0 < t) (he : resolvent hr hx ho C f = t • f) :
    ∃ u : X I, inclusion hx ho C u = f ∧
      Pencil A R b x (t⁻¹ - 1) (formPoint u hx ho).val := by
  let u := t⁻¹ • solve hr hx ho C f
  have hu : inclusion hx ho C u = f := by
    change inclusion hx ho C (t⁻¹ • solve hr hx ho C f) = _
    rw [map_smul]
    change t⁻¹ • resolvent hr hx ho C f = f
    rw [he, inv_smul_smul₀ ht.ne']
  refine ⟨u, hu, (weak_iff hb _ _).mp ?_⟩
  intro p
  obtain ⟨v, rfl⟩ := formPoint_surjective hx ho p
  have h : shifted R hx ho C u v = t⁻¹ * ⟪f, inclusion hx ho C v⟫ := by
    unfold u
    rw [map_smul]
    change t⁻¹ * shifted R hx ho C (solve hr hx ho C f) v = _
    rw [solve_eq]
  rw [shifted_apply, stiff_symm hr, ← hu, real_inner_comm] at h
  have hm : Mform A hb x (formPoint v hx ho) (formPoint u hx ho) =
      ⟪inclusion hx ho C v, inclusion hx ho C u⟫ :=
    (hC (embedding I hx ho v) (embedding I hx ho u)).symm
  rw [hm, sub_mul, one_mul]
  exact eq_sub_of_add_eq h

end Shift

/-- Quantitative equivalence of the shifted form and the standard
weighted norm on the form domain. No lower stiffness bound on rigid
coordinates is required. -/
theorem form_estimates (ha : A.PosDef) (hr : R.PosSemidef) (hb : RowsSq b)
    (hx : ∀ i, 0 < x i) (ho : Monotone x) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ p : space I x,
      let E := p.val.1 ⬝ᵥ p.val.1 + ∑' i, x i * p.val.2 i ^ 2
      c * E ≤ Kform R x p p + Mform A hb x p p ∧
      Kform R x p p + Mform A hb x p p ≤ D * E := by
  classical
  obtain ⟨C, hC⟩ := mass_equiv ha hb
  obtain ⟨c, hc, hlow⟩ := shifted_coercive hx ho C hr
  refine ⟨c, ‖shifted R hx ho C‖ + 1, hc, by positivity, ?_⟩
  intro p
  obtain ⟨u, rfl⟩ := formPoint_surjective hx ho p
  let q := formPoint u hx ho
  have hn : q.val.1 ⬝ᵥ q.val.1 + ∑' i, x i * q.val.2 i ^ 2 = ‖u‖ ^ 2 := by
    calc
      _ = Kform (1 : Square I) x q q := by
        change _ = stiffPair 1 x q.val q.val
        simp only [stiffPair, one_mulVec, sq, mul_assoc]
      _ = _ := by
        unfold q
        rw [form_stiff, one_mulVec, ← rigid_inner, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, WithLp.prod_norm_sq_eq_of_L2]
        rfl
  have he : Kform R x q q + Mform A hb x q q = shifted R hx ho C u u := by
    rw [shifted_apply]
    exact congrArg (_ + ·) (hC (embedding I hx ho u) (embedding I hx ho u)).symm
  dsimp only
  rw [hn, he]
  refine ⟨by rw [sq, ← mul_assoc]; exact hlow u, (shifted_upper hx ho C u).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)

section Rellich

/-- A closed ball for the shifted form, viewed in ambient coordinates.
The explicit domain condition excludes divergent series whose Lean tsum is zero. -/
def energySublevel (A R : Square I) (b : ℕ → I → ℝ) (x : ℕ → ℝ) (L : ℝ) : Set (X I) :=
  {p | Weighted x (state p).2 ∧
    stiffPair R x (state p) (state p) + massPair A b (state p) (state p) ≤ L}

private theorem closed_energySublevel (ha : A.PosDef) (hb : RowsSq b)
    (hx : ∀ i, 0 < x i) (L : ℝ) : IsClosed (energySublevel A R b x L) := by
  classical
  obtain ⟨C, hC⟩ := mass_equiv ha hb
  let P := WithLp.fstL 2 ℝ (Rigid I) Modes
  let T := R.toEuclideanLin.toContinuousLinearMap
  let D (p : X I) := L - ⟪C p, C p⟫ - ⟪P p, T (P p)⟫
  let a (p : X I) (i : ℕ) := x i * ((state p).2 i) ^ 2
  have he : energySublevel A R b x L =
      ⋂ s : Finset ℕ, {p : X I | ∑ i ∈ s, a p i ≤ D p} := by
    ext p
    have hn : 0 ≤ a p := fun i => mul_nonneg (hx i).le (sq_nonneg _)
    have hweight : Weighted x (state p).2 ↔ Summable (a p) := by
      simp only [Weighted, abs_of_pos (hx _), a]
    have hbound : stiffPair R x (state p) (state p) + massPair A b (state p) (state p) ≤ L ↔
        ∑' i, a p i ≤ D p := by
      rw [← hC, stiffPair, ← le_sub_iff_add_le, ← le_sub_iff_add_le']
      unfold D
      rw [rigid_inner]
      simp only [mul_assoc, ← sq, a]
      rfl
    simp only [energySublevel, Set.mem_ofPred_eq, Set.mem_iInter, hweight, hbound]
    exact ⟨fun h s => (h.1.sum_le_tsum s (fun i _ => hn i)).trans h.2,
      fun h => ⟨summable_of_sum_le hn h, Real.tsum_le_of_sum_le hn h⟩⟩
  rw [he]
  apply isClosed_iInter
  intro s
  apply isClosed_le
  · refine continuous_finsetSum _ fun i _ => continuous_const.mul (Continuous.pow ?_ _)
    exact (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 i).continuous.comp
      (WithLp.sndL 2 ℝ (Rigid I) Modes).continuous
  · exact (continuous_const.sub (C.continuous.inner C.continuous)).sub
      (P.continuous.inner (T.continuous.comp P.continuous))

/-- The entire shifted form ball is compact in the ambient norm. In
particular a limit still has finite energy and obeys the same bound. -/
theorem compact_energySublevel (ha : A.PosDef) (hr : R.PosSemidef) (hb : RowsSq b)
    (hx : ∀ i, 0 < x i) (ho : Monotone x) (hu : Tendsto x atTop atTop) (L : ℝ) :
    IsCompact (energySublevel A R b x L) := by
  obtain ⟨C, hC⟩ := mass_equiv ha hb
  let d := ‖C.symm.toContinuousLinearMap‖ ^ 2 + 1
  obtain ⟨K, hK, hsub⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := (embedding I hx ho).toLinearMap) (compact_embedding hx ho hu) (√(d * L))
  refine hK.of_isClosed_subset (closed_energySublevel ha hb hx L) ?_
  intro p hp
  have hmem : state p ∈ space I x := ⟨mem_iff_sq.mp p.ofLp.2.memℓp, hp.1⟩
  obtain ⟨u, he⟩ := formPoint_surjective hx ho (⟨state p, hmem⟩ : space I x)
  have hue : embedding I hx ho u = p := state_injective (congrArg Subtype.val he)
  have hbound : shifted R hx ho C u u ≤ L := by
    change formPoint u hx ho = ⟨state p, hmem⟩ at he
    rw [shifted_apply, he]
    change stiffPair R x (state p) (state p) + ⟪C (embedding I hx ho u), C (embedding I hx ho u)⟫ ≤ L
    rw [hue, hC]
    exact hp.2
  refine hsub ⟨u, ?_, hue⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  exact (shifted_bound hx ho C hr u).trans (mul_le_mul_of_nonneg_left hbound (by positivity))

/-- Sequential version in the raw coordinates of `Infinite`, with
convergence measured by the actual sheared kinetic energy. -/
theorem mass_subsequence (ha : A.PosDef) (hr : R.PosSemidef) (hb : RowsSq b)
    (hx : ∀ i, 0 < x i) (ho : Monotone x) (hu : Tendsto x atTop atTop)
    (p : ℕ → space I x) {L : ℝ}
    (h : ∀ n, Kform R x (p n) (p n) + Mform A hb x (p n) (p n) ≤ L) :
    ∃ q : space I x, Kform R x q q + Mform A hb x q q ≤ L ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => massPair A b ((p (φ n)).val - q.val) ((p (φ n)).val - q.val))
          atTop (𝓝 0) := by
  let v (n : ℕ) := pack (p n).val (p n).property.1
  have hv (n : ℕ) : v n ∈ energySublevel A R b x L := ⟨(p n).property.2, h n⟩
  obtain ⟨y, hy, φ, hφ, ht⟩ := (compact_energySublevel ha hr hb hx ho hu L).tendsto_subseq hv
  refine ⟨⟨state y, mem_iff_sq.mp y.ofLp.2.memℓp, hy.1⟩, hy.2, φ, hφ, ?_⟩
  obtain ⟨C, hC⟩ := mass_equiv ha hb
  have hc := (C.continuous.tendsto (y - y)).comp (ht.sub (tendsto_const_nhds (x := y)))
  have hi := hc.inner (𝕜 := ℝ) hc
  rw [sub_self, map_zero, inner_zero_left] at hi
  exact hi.congr' (Eventually.of_forall fun n => hC (v (φ n) - y) (v (φ n) - y))

end Rellich

section Domain

open ContinuousLinearMap (adjoint adjoint_inner_right)

variable (hx : ∀ i, 0 < x i) (ho : Monotone x) (C : X I ≃L[ℝ] X I) (hr : R.PosSemidef)

/-- Coordinate action, before imposing the ambient summability condition. -/
def stiffnessState (R : Square I) (x : ℕ → ℝ) (p : State I) : State I :=
  (R *ᵥ p.1, fun i => x i * p.2 i)

private theorem action_iff (u g : X I) :
    (∀ v, Kform R x (formPoint v hx ho) (formPoint u hx ho) = ⟪embedding I hx ho v, g⟫) ↔
      stiffnessState R x (state (embedding I hx ho u)) = state g := by
  let a : X I := WithLp.toLp 2 (WithLp.toLp 2 (R *ᵥ u.ofLp.1.ofLp), u.ofLp.2)
  have hk (v : X I) : Kform R x (formPoint v hx ho) (formPoint u hx ho) = ⟪v, a⟫ := by
    rw [form_stiff, WithLp.prod_inner_apply, rigid_inner]
  have he (v : X I) : ⟪embedding I hx ho v, g⟫ = ⟪v, embedding I hx ho g⟫ :=
    embedding_symmetric hx ho v g
  simp_rw [hk, he]
  have h : (∀ v : X I, ⟪v, a⟫ = ⟪v, embedding I hx ho g⟫) ↔ a = embedding I hx ho g :=
    ⟨ext_inner_left ℝ, fun e _ => by rw [e]⟩
  rw [h, ← state_injective.eq_iff]
  change (R *ᵥ u.ofLp.1.ofLp, (u.ofLp.2 : ℕ → ℝ)) =
    (g.ofLp.1.ofLp, fun i => g.ofLp.2 i / √(x i)) ↔
    (R *ᵥ u.ofLp.1.ofLp, fun i => x i * (u.ofLp.2 i / √(x i))) =
    (g.ofLp.1.ofLp, (g.ofLp.2 : ℕ → ℝ))
  rw [Prod.mk.injEq, Prod.mk.injEq, funext_iff (f := (u.ofLp.2 : ℕ → ℝ)),
    funext_iff (f := fun i => x i * (u.ofLp.2 i / √(x i)))]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  have hi := (Real.sqrt_pos.mpr (hx i)).ne'
  rw [eq_div_iff hi]
  have hm : x i * (u.ofLp.2 i / √(x i)) = u.ofLp.2 i * √(x i) := by
    field_simp
    rw [Real.sq_sqrt (hx i).le]
    ring
  rw [hm]

private theorem solve_iff (u f : X I) :
    solve hr hx ho C f = u ↔ stiffnessState R x (state (embedding I hx ho u)) =
      state (adjoint C.toContinuousLinearMap (f - inclusion hx ho C u)) := by
  rw [← action_iff hx ho]
  have he (v : X I) :
      Kform R x (formPoint v hx ho) (formPoint u hx ho) =
        ⟪embedding I hx ho v, adjoint C.toContinuousLinearMap (f - inclusion hx ho C u)⟫ ↔
      shifted R hx ho C u v = ⟪f, inclusion hx ho C v⟫ := by
    rw [shifted_apply, stiff_symm hr, adjoint_inner_right, real_inner_comm, inner_sub_left,
      eq_sub_iff_add_eq]
    rfl
  simp_rw [he]
  constructor
  · rintro rfl
    exact solve_eq hx ho C hr f
  · intro h
    apply (shifted_coercive hx ho C hr).continuousLinearEquivOfBilin.injective
    apply ext_inner_right ℝ
    intro v
    rw [IsCoercive.continuousLinearEquivOfBilin_apply,
      IsCoercive.continuousLinearEquivOfBilin_apply, solve_eq, h]

/-- Full shifted equation in ambient coordinates. For a mass factor C,
this says precisely K p = C* (f − C p). -/
theorem resolvent_eq_iff (f p : X I) :
    resolvent hr hx ho C f = C p ↔
      stiffnessState R x (state p) = state (adjoint C.toContinuousLinearMap (f - C p)) := by
  constructor
  · intro h
    have he : embedding I hx ho (solve hr hx ho C f) = p := C.injective h
    subst p
    exact (solve_iff hx ho C hr _ f).mp rfl
  · intro h
    have hp : OperatorDom x (state p) := by
      refine ⟨mem_iff_sq.mp p.ofLp.2.memℓp, ?_⟩
      change Sq (stiffnessState R x (state p)).2
      rw [h]
      exact mem_iff_sq.mp (adjoint C.toContinuousLinearMap (f - C p)).ofLp.2.memℓp
    obtain ⟨u, hu⟩ := formPoint_surjective hx ho (⟨state p, hp.form⟩ : space I x)
    have he : embedding I hx ho u = p := state_injective (congrArg Subtype.val hu)
    subst p
    have hs := (solve_iff hx ho C hr u f).mpr h
    rw [resolvent, ContinuousLinearMap.comp_apply, hs]
    rfl

/-- The range of the compact shifted inverse is exactly the strong
domain, with no requirement that the coupling rows lie in that domain. -/
theorem resolvent_range (p : X I) :
    C p ∈ Set.range (resolvent hr hx ho C) ↔ OperatorDom x (state p) := by
  constructor
  · rintro ⟨f, hf⟩
    have h := (resolvent_eq_iff hx ho C hr f p).mp hf
    refine ⟨mem_iff_sq.mp p.ofLp.2.memℓp, ?_⟩
    change Sq (stiffnessState R x (state p)).2
    rw [h]
    exact mem_iff_sq.mp (adjoint C.toContinuousLinearMap (f - C p)).ofLp.2.memℓp
  · intro hp
    let g := pack (stiffnessState R x (state p)) hp.2
    refine ⟨adjoint C.symm.toContinuousLinearMap g + C p, (resolvent_eq_iff hx ho C hr _ p).mpr ?_⟩
    rw [add_sub_cancel_right]
    have he : adjoint C.toContinuousLinearMap (adjoint C.symm.toContinuousLinearMap g) = g := by
      apply ext_inner_left ℝ
      intro v
      rw [adjoint_inner_right, adjoint_inner_right, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    rw [he]
    rfl

end Domain

section Enumeration

open Module.End

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : H →L[ℝ] H}

omit [CompleteSpace H] in
/-- Compactness makes every strictly positive upper level finite, even
when repeated according to an orthonormal family of eigenvectors. -/
theorem finite_above {α : Type} {v : α → H} {t : α → ℝ}
    (hc : IsCompactOperator T) (hv : Orthonormal ℝ v) (he : ∀ i, T (v i) = t i • v i)
    {a : ℝ} (ha : 0 < a) : Set.Finite {i | a ≤ t i} := by
  by_contra h
  let e := Set.Infinite.natEmbedding _ h
  let u (n : ℕ) := (e n).val
  have hi : Function.Injective u := Subtype.val_injective.comp e.injective
  obtain ⟨K, hK, hs⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := T.toLinearMap) hc 1
  have hm (n : ℕ) : T (v (u n)) ∈ K :=
    hs ⟨v (u n), by simp [Metric.mem_closedBall, hv.1], rfl⟩
  obtain ⟨_, _, φ, hφ, ht⟩ := hK.tendsto_subseq hm
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq a ha
  let i := u (φ N)
  let j := u (φ (N+1))
  have hij : j ≠ i := hi.ne (hφ.injective.ne (Nat.succ_ne_self N))
  have hd : ‖T (v i) - T (v j)‖ < a := by
    rw [← dist_eq_norm]
    exact hN N le_rfl (N+1) (Nat.le_succ N)
  have hb := abs_real_inner_le_norm (T (v i) - T (v j)) (v i)
  rw [inner_sub_left, he, he, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hv.2 hij, hv.1] at hb
  have hti : a ≤ t i := (e (φ N)).property
  simp only [one_pow, mul_one, mul_zero, sub_zero, abs_of_pos (ha.trans_le hti)] at hb
  rw [he, he] at hd
  exact hd.not_ge (hti.trans hb)

/-- Enumerate a linear order with finite initial segments by increasing
rank. Passing to the range avoids a separate no-gaps argument. -/
private theorem enumeration {α : Type} [LinearOrder α] [Infinite α]
    (hf : ∀ i : α, (Set.Iic i).Finite) : ∃ e : ℕ ≃ α, Monotone e := by
  let r := fun i : α => (Set.Iic i).ncard
  have hm : StrictMono r := fun _ j h => Set.ncard_lt_ncard (Set.Iic_ssubset_Iic.mpr h) (hf j)
  let g := Equiv.ofInjective r hm.injective
  have : Infinite (Set.range r) := (Set.infinite_range_of_injective hm.injective).to_subtype
  let k := Nat.Subtype.orderIsoOfNat (Set.range r)
  refine ⟨k.toEquiv.trans g.symm, ?_⟩
  intro m n h
  have hval (i : Set.range r) : r (g.symm i) = i.val := congrArg Subtype.val (g.apply_symm_apply i)
  apply hm.le_iff_le.mp
  change r (g.symm (k m)) ≤ r (g.symm (k n))
  rw [hval, hval]
  exact k.monotone h

/-- The tie breaker is the index inside each finite-dimensional eigenspace. -/
private theorem ordered_indices {α : Type} [Infinite α] (t : α → ℝ) (k : α → ℕ)
    (hk : ∀ i j, t i = t j → k i = k j → i = j)
    (hf : ∀ i, Set.Finite {j | t i ≤ t j}) :
    ∃ e : ℕ ≃ α, Antitone fun n => t (e n) := by
  let key : α → Lex (ℝ × ℕ) := fun i => toLex (-t i, k i)
  have hi : Function.Injective key := by
    intro i j h
    apply hk i j
    · exact neg_injective (congrArg (fun y => (ofLex y).1) h)
    · exact congrArg (fun y => (ofLex y).2) h
  let _ := LinearOrder.lift' key hi
  have ha : Antitone t := by
    intro i j hij
    change key i ≤ key j at hij
    rcases Prod.Lex.le_iff.mp hij with h | ⟨h, _⟩
    · exact (neg_lt_neg_iff.mp (show -t i < -t j from h)).le
    · exact (neg_injective (show -t i = -t j from h)).symm.le
  obtain ⟨e, he⟩ := enumeration (fun i => (hf i).subset (fun _ h => ha h))
  exact ⟨e, ha.comp_monotone he⟩

omit [CompleteSpace H] in
/-- A finite list of Hilbert basis vectors cannot span a space containing
an infinite orthonormal sequence. -/
private theorem infinite_indices {α : Type} (B : HilbertBasis α ℝ H)
    {u : ℕ → H} (hu : Orthonormal ℝ u) : Infinite α := by
  classical
  refine ⟨fun hf => ?_⟩
  let _ := Fintype.ofFinite α
  have := B.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  exact (inferInstance : Infinite ℕ).not_finite hu.linearIndependent.finite

private theorem eigenspace_finite (hc : IsCompactOperator T)
    (hp : ∀ u ≠ 0, 0 < ⟪T u, u⟫) (t : ℝ) :
    FiniteDimensional ℝ (eigenspace T.toLinearMap t) := by
  by_cases ht : t = 0
  · have hz : eigenspace T.toLinearMap t = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u hu
      by_contra hn
      have he : T u = t • u := mem_eigenspace_iff.mp hu
      have hu' := hp u hn
      rw [he, ht, zero_smul, inner_zero_left] at hu'
      exact lt_irrefl _ hu'
    rw [hz]
    infer_instance
  exact ContinuousLinearMap.finite_dimensional_eigenspace hc t ht

/-- Spectral theorem in the ordered form needed here. A nonzero eigenvalue
appears once per basis vector in its eigenspace. Strict positivity excludes
a zero eigenspace, but not zero in the spectrum. -/
theorem ordered_basis (hc : IsCompactOperator T) (hs : T.toLinearMap.IsSymmetric)
    (hp : ∀ u ≠ 0, 0 < ⟪T u, u⟫) {w : ℕ → H} (hw : Orthonormal ℝ w) :
    ∃ (B : HilbertBasis ℕ ℝ H) (t : ℕ → ℝ), Antitone t ∧
      (∀ i, 0 < t i) ∧ ∀ i, T (B i) = t i • B i := by
  classical
  let V := eigenspace T.toLinearMap
  have hfin : ∀ t, FiniteDimensional ℝ (V t) := eigenspace_finite hc hp
  let d t := Module.finrank ℝ (V t)
  let α := Σ t, Fin (d t)
  let B : ∀ t, OrthonormalBasis (Fin (d t)) ℝ (V t) := fun t => stdOrthonormalBasis ℝ (V t)
  let v : α → H := fun i => B i.1 i.2
  have hv : Orthonormal ℝ v :=
    hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      (v_family := fun t => ⇑(B t)) (fun t => (B t).orthonormal)
  have he (i : α) : T (v i) = i.1 • v i := mem_eigenspace_iff.mp (B i.1 i.2).property
  have ht (i : α) : 0 < i.1 := by
    have h := hp (v i) (hv.ne_zero i)
    rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, hv.1, one_pow, mul_one] at h
    exact h
  have hspan : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    apply le_bot_iff.mp
    rw [← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs]
    apply Submodule.orthogonal_le
    refine iSup_le fun t => ?_
    have hmap : Submodule.map (V t).subtype
        (Submodule.span ℝ (Set.range ⇑(B t))) = V t := by
      rw [← OrthonormalBasis.coe_toBasis, Module.Basis.span_eq, Submodule.map_top,
        Submodule.range_subtype]
    change V t ≤ _
    rw [← hmap, Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨⟨t, i⟩, rfl⟩
  let b := HilbertBasis.mkOfOrthogonalEqBot hv hspan
  have : Infinite α := infinite_indices b hw
  have hk : ∀ i j : α, i.1 = j.1 → i.2.val = j.2.val → i = j := by
    rintro ⟨s, i⟩ ⟨t, j⟩ h hij
    change s = t at h
    subst t
    exact congrArg (Sigma.mk s) (Fin.ext hij)
  obtain ⟨e, ho⟩ := ordered_indices (fun i : α => i.1) (fun i => i.2.val) hk
    (fun i => finite_above hc hv he (ht i))
  refine ⟨b.reindex e.symm, fun n => (e n).1, ho, fun n => ht _, fun n => ?_⟩
  rw [HilbertBasis.reindex_apply, Equiv.symm_symm]
  simpa only [b, HilbertBasis.coe_mkOfOrthogonalEqBot] using he (e n)

end Enumeration

section Pencil

/-- An infinite orthonormal family in the ambient Hilbert sum, regardless
of the number of rigid coordinates. -/
theorem modal_family : ∃ w : ℕ → X I, Orthonormal ℝ w := by
  let e : HilbertBasis ℕ ℝ Modes := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  refine ⟨fun i => WithLp.toLp 2 (0, e i), orthonormal_iff_ite.mpr ?_⟩
  intro i j
  rw [WithLp.prod_inner_apply]
  change ⟪(0 : Rigid I), 0⟫ + ⟪e i, e j⟫ = _
  rw [inner_zero_left, zero_add, orthonormal_iff_ite.mp e.orthonormal]

/-- Construction of the ordered kinetic basis with Parseval on **all**
ambient states, including displacements of infinite potential energy. -/
theorem spectral_basis_full (ha : A.PosDef) (hr : R.PosSemidef) (hb : RowsSq b)
    (hx : ∀ i, 0 < x i) (ho : Monotone x) (hu : Tendsto x atTop atTop) :
    ∃ s : SpectralBasis A R hb x, ∀ p : State I, Sq p.2 →
      HasSum (fun n => massPair A b p (s.e n).val ^ 2) (massPair A b p p) := by
  obtain ⟨C, hC⟩ := mass_equiv ha hb
  obtain ⟨w, hw⟩ := modal_family (I := I)
  obtain ⟨B, t, ht, hp, he⟩ := ordered_basis (compact_resolvent hx ho C hr hu)
    (symmetric_resolvent hx ho C hr) (fun _ h => positive_resolvent hx ho C hr h) hw
  choose u hu' hmode using fun n => strong_mode hx ho C hr hb hC (hp n) (he n)
  have hm (a d : X I) : Mform A hb x (formPoint a hx ho) (formPoint d hx ho) =
      ⟪inclusion hx ho C a, inclusion hx ho C d⟫ :=
    (hC (embedding I hx ho a) (embedding I hx ho d)).symm
  have hfull (p : State I) (h : Sq p.2) :
      HasSum (fun n => massPair A b p (formPoint (u n) hx ho).val ^ 2) (massPair A b p p) := by
    let y := C (pack p h)
    have hy (n : ℕ) : massPair A b p (formPoint (u n) hx ho).val = ⟪y, B n⟫ := by
      rw [← hu' n]
      exact (hC (pack p h) (embedding I hx ho (u n))).symm
    have hyy : massPair A b p p = ⟪y, y⟫ := (hC (pack p h) (pack p h)).symm
    simp only [hy, hyy]
    simpa only [sq, real_inner_comm y] using B.hasSum_inner_mul_inner y y
  refine ⟨{
    value := fun i => (t i)⁻¹ - 1
    sorted := fun i j hij => by
      have h := one_div_le_one_div_of_le (hp j) (ht hij)
      simp only [one_div] at h
      exact sub_le_sub h le_rfl
    e := fun i => formPoint (u i) hx ho
    mode := hmode
    ortho := ?_
    parseval := fun p => hfull p.val p.property.1
  }, hfull⟩
  intro i j
  rw [hm, hu', hu', orthonormal_iff_ite.mp B.orthonormal]

/-- The exact spectral input to `Infinite` follows from the mechanical data. -/
theorem spectral_basis (ha : A.PosDef) (hr : R.PosSemidef) (hb : RowsSq b)
    (hx : ∀ i, 0 < x i) (ho : Monotone x) (hu : Tendsto x atTop atTop) :
    Nonempty (SpectralBasis A R hb x) :=
  ⟨(spectral_basis_full ha hr hb hx ho hu).choose⟩

/-- A choice of ordered basis, with no spectral hypothesis. -/
def spectrum (ha : A.PosDef) (hr : R.PosSemidef) (hb : RowsSq b)
    (hx : ∀ i, 0 < x i) (ho : Monotone x) (hu : Tendsto x atTop atTop) :
    SpectralBasis A R hb x :=
  (spectral_basis_full ha hr hb hx ho hu).choose

theorem spectrum_parseval (ha : A.PosDef) (hr : R.PosSemidef) (hb : RowsSq b)
    (hx : ∀ i, 0 < x i) (ho : Monotone x) (hu : Tendsto x atTop atTop)
    (p : State I) (h : Sq p.2) :
    HasSum (fun n => massPair A b p ((spectrum ha hr hb hx ho hu).e n).val ^ 2)
      (massPair A b p p) :=
  (spectral_basis_full ha hr hb hx ho hu).choose_spec p h

/-- Three cyclic coordinates, using the diagonal moment identities to
supply the square summability of the coupling rows. -/
def cyclicBasis {A D F : Square Three} {b : ℕ → Three → ℝ}
    (ha : A.PosDef) (hx : ∀ i, 0 < x i) (ho : Monotone x) (hu : Tendsto x atTop atTop)
    (hm : Moments A D F b x) :
    SpectralBasis A 0 (b := b)
      (fun j => by simpa [Sq, sq] using (hm.total j j).summable) x :=
  spectrum ha PosSemidef.zero _ hx ho hu

/-- The sheared six-coordinate problem. No summability weighted by x is
required of the corrected rows. -/
def restoredBasis {A : Square Six} {K : Square Three} {b d : ℕ → Six → ℝ}
    (ha : A.PosDef) (hk : K.PosDef) (hb : RowsSq b) (hd : RowsSq d)
    (hx : ∀ i, 0 < x i) (ho : Monotone x) (hu : Tendsto x atTop atTop) (g : ℝ) :
    SpectralBasis A (restoring K) (corrected_sq hb hd hx ho g) x :=
  spectrum ha (Galerkin.restoring_nonneg hk) _ hx ho hu

/-- Law 4.2 with the coupled spectrum constructed from the data. -/
theorem cyclic {dry impulse zhuk surface : Square Three} {ρ g : ℝ}
    {b : ℕ → Three → ℝ} (_hg : 0 < g) (_hρ : 0 < ρ)
    (ha : (dry + impulse).PosDef) (hx : ∀ i, 0 < x i) (ho : Monotone x)
    (hu : Tendsto x atTop atTop)
    (hm : Moments (dry + impulse) (dry + zhuk) ((ρ / g) • surface) b x) :
    let s := cyclicBasis ha hx ho hu hm
    (∀ z, (∃ p ≠ 0, Pencil (dry + impulse) 0 b x z p) ↔ ∃ i, s.value i = z) ∧
    Tendsto s.value atTop atTop ∧
    (∀ j : Three, s.value j = 0) ∧ (∀ i, x i ≤ s.value (3+i)) ∧
    HasProd (fun i => s.value (3+i) / x i) ((dry + zhuk).det / (dry + impulse).det) ∧
    HasSum (fun i => (x i)⁻¹ - (s.value (3+i))⁻¹) (ρ / g * ((dry + zhuk)⁻¹ * surface).trace) := by
  intro s
  refine ⟨s.eigenvalue_iff ha PosSemidef.zero, s.diverges ha PosSemidef.zero hx ho hu, ?_⟩
  apply cyclic_laws (s := s) (hm := hm) <;> assumption

/-- Law 4.3 with the constructed sheared spectrum, identified with the
original pencil, including the three-dimensional cyclic nullspace. -/
theorem restored {dry impulse D : Square Six} {K zhuk : Square Three}
    {b d : ℕ → Six → ℝ} {g : ℝ} (_hg : 0 < g)
    (hb : RowsSq b) (hd : RowsSq d)
    (hx : ∀ i, 0 < x i) (ho : Monotone x) (hu : Tendsto x atTop atTop)
    (ha : (dry + impulse).PosDef) (hk : K.PosDef)
    (hs : Static D (restoring K) x g d) (hc : ∀ i (j : Three), d i (.inl j) = 0)
    (hm : ∀ i j : Three, HasSum (fun k => b k (.inl i) * b k (.inl j))
      (zhuk i j - cyclicBlock impulse i j)) :
    let s := restoredBasis ha hk hb hd hx ho hu g
    (∀ p, Original (dry + impulse) D b d x g 0 p ↔ ∃ q : Three → ℝ, p = (Sum.elim q 0, 0)) ∧
    (∀ z, (∃ p ≠ 0, Original (dry + impulse) D b d x g z p) ↔ ∃ i, s.value i = z) ∧
    (∀ j : Three, s.value j = 0) ∧ (∀ i, 0 < s.value (3+i)) ∧
    Tendsto s.value atTop atTop ∧ (∀ i, x i ≤ s.value (6+i)) ∧
    ∃ p, HasProd (fun i => s.value (6+i) / x i) p ∧
      (∏ j : Three, s.value (3+j.val)) * p =
        (cyclicBlock dry + zhuk).det * K.det / (dry + impulse).det := by
  intro s
  refine ⟨original_zero hb hd hx ho hk hs hc, original_spectrum hb hd hx ho ha hk hs s, ?_⟩
  apply restored_laws (zhuk := zhuk) s ha hk hx ho hu
  intro i j
  simpa only [corrected_cyclic hc] using hm i j

end Pencil

end Sloshing.Kinetic
