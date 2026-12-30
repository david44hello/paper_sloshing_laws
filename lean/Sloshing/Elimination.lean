-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Schur
public import Sloshing.Master

public import Sloshing.Definitions

@[expose] public section
noncomputable section
namespace Sloshing.Elimination
open ContinuousLinearMap Master
open scoped InnerProductSpace

/-! ## Elimination about the unbaffled reference extension

U is the normalized jump-free extension. D includes the zero-trace
variations in the slit energy space. J maps those variations to their
jumps in disk coordinates, including zero extension over any hole. The
flux pairing uses the same disk coordinates. -/

variable {V E H Z : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]

variable (J : V →L[ℂ] H) (U : E →ₗᵢ[ℂ] Z) (D : V →ₗᵢ[ℂ] Z)
    (G : E →L[ℂ] H) (R : E →L[ℂ] E) {s γ : ℝ}

variable (green : ∀ x w, ⟪D w, U x⟫_ℂ = -⟪J w, G x⟫_ℂ)
include green

omit [CompleteSpace E] in
theorem correction (hu : IsUnit (1 + s • (γ⁻¹ • compliance J))) (x : E) (v : V) :
    Weak J U D s γ x v ↔
      v = adjoint J (Ring.inverse (1 + s • (γ⁻¹ • compliance J)) (G x)) := by
  let A := 1 + s • (γ⁻¹ • compliance J)
  let c : ℂ := ((s / γ : ℝ) : ℂ)
  have eq (q : H) : A q = q + c • J (adjoint J q) := by
    simp only [A, c, compliance, div_eq_mul_inv, add_apply, smul_apply,
      comp_apply, Complex.ofReal_mul, ← Complex.coe_smul, smul_smul]
    rfl
  have test : Weak J U D s γ x v ↔ v = adjoint J (G x - c • J v) := by
    constructor
    · intro h
      apply ext_inner_left ℂ
      intro w
      have e := h w
      rw [inner_add_right, green, D.inner_map_map] at e
      rw [adjoint_inner_right, inner_sub_right, inner_smul_right]
      unfold c
      linear_combination e
    · intro he w
      rw [inner_add_right, green, D.inner_map_map]
      conv_lhs => lhs; rhs; rw [he, adjoint_inner_right, inner_sub_right, inner_smul_right]
      unfold c
      ring
  rw [test]
  let q := Ring.inverse A (G x)
  have hq : q + c • J (adjoint J q) = G x := by
    rw [← eq]
    exact congrArg (fun B : H →L[ℂ] H => B (G x)) (Ring.mul_inverse_cancel _ hu)
  change _ ↔ v = adjoint J q
  constructor
  · intro h
    have h' : G x - c • J v = q := by
      apply (ContinuousLinearMap.isUnit_iff_bijective.mp hu).injective
      change A _ = A q
      rw [eq, eq, hq, ← h, sub_add_cancel]
    exact h.trans (congrArg (adjoint J) h')
  · intro h
    rw [h, eq_sub_iff_add_eq.mpr hq |>.symm]

/-- The transmission form tested against a jump-free extension equals
the annular pencil at every point where the jump shift is invertible. -/
theorem reduced (hγ : 0 < γ) (g : ℝ)
    (hu : IsUnit (1 + s • (γ⁻¹ • compliance J))) (x : E) :
    ∃! v : V, Weak J U D s γ x v ∧ ∀ y : E,
      ⟪y, Schur.operator R G g γ (γ⁻¹ • compliance J, s) x⟫_ℂ =
        (g : ℂ) * ⟪U y, U x + D v⟫_ℂ + (s : ℂ) ^ 2 * ⟪y, R x⟫_ℂ := by
  let q := Ring.inverse (1 + s • (γ⁻¹ • compliance J)) (G x)
  refine ⟨adjoint J q, ⟨(correction J U D G green hu x _).mpr rfl, ?_⟩,
    fun v hv => (correction J U D G green hu x v).mp hv.1⟩
  intro y
  have hy : ⟪U y, D (adjoint J q)⟫_ℂ = -⟪G y, compliance J q⟫_ℂ := by
    rw [← inner_conj_symm, green, map_neg, inner_conj_symm]
    rfl
  rw [inner_add_right, U.inner_map_map, hy]
  unfold Schur.operator
  change ⟪y, (g • x + s ^ 2 • R x) - (g * γ) • adjoint G (γ⁻¹ • compliance J q)⟫_ℂ = _
  simp only [inner_sub_right, inner_add_right, ← Complex.coe_smul, inner_smul_right,
    adjoint_inner_right, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow]
  change (g : ℂ) * ⟪y, x⟫_ℂ + (s : ℂ) ^ 2 * ⟪y, R x⟫_ℂ -
    (g : ℂ) * γ * ((γ : ℂ)⁻¹ * ⟪G y, compliance J q⟫_ℂ) = _
  rw [mul_assoc (g : ℂ) γ, mul_inv_cancel_left₀ (by exact_mod_cast hγ.ne')]
  ring

/-- The full pencil applied to a reducing inclusion is determined by
the weak pairing with arbitrary full tests. The last term represents the
surface mass after normalization by the unbaffled energy. -/
theorem identify {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (i : E →ₗᵢ[ℂ] W) (P : W →L[ℂ] W) (hγ : 0 < γ) (g : ℝ)
    (hu : IsUnit (1 + s • (γ⁻¹ • compliance J)))
    (physical : ∀ x, ∃ v, Weak J U D s γ x v ∧ ∀ y : W,
      let z := adjoint i.toContinuousLinearMap y
      ⟪y, P (i x)⟫_ℂ = (g : ℂ) * ⟪U z, U x + D v⟫_ℂ +
        (s : ℂ) ^ 2 * ⟪z, R x⟫_ℂ) (x : E) :
    P (i x) = i (Schur.operator R G g γ (γ⁻¹ • compliance J, s) x) := by
  obtain ⟨v,hv,hp⟩ := physical x
  obtain ⟨w,⟨hw,he⟩,_⟩ := reduced J U D G R green hγ g hu x
  have h : w = v := ((correction J U D G green hu x w).mp hw).trans
    ((correction J U D G green hu x v).mp hv).symm
  subst w
  apply ext_inner_left ℂ
  intro y
  exact (hp y).trans ((he (adjoint i.toContinuousLinearMap y)).symm.trans
    (adjoint_inner_left i.toContinuousLinearMap _ _))

omit green in
/-- Extension of the annular jump by the adjoint of restriction gives
the same compliance as restriction, application and extension. -/
theorem annular {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    (Q : H →L[ℂ] B) (T : V →L[ℂ] B) :
    compliance (adjoint Q ∘L T) = adjoint Q ∘L compliance T ∘L Q := by
  rw [compliance, adjoint_comp, adjoint_adjoint, compliance]
  rfl

end Sloshing.Elimination
