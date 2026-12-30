-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Thomson

@[expose] public section
noncomputable section
namespace Sloshing.Contact

open Real Set Filter MeasureTheory ContinuousLinearMap Thomson
open scoped RealInnerProductSpace InnerProductSpace InnerProduct Topology

/-! ## Contact conditions in the capillary floor

At the bottom of the spectrum the matched cylinder trials recover a
common minimizing mode. A separate centering argument treats pinning. -/

variable {F V W G X : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [MeasurableSpace X]

omit [CompleteSpace F] in
theorem first_bound {q : F → ℝ} {a : ℝ} (hq : Level q 0 a) (x : F) :
    q x ≤ a * ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · obtain ⟨t, ht⟩ : (Thomson.bounds q 0).Nonempty := by
      by_contra hn
      have h : a + 1 ≤ a := hq.2 fun y hy => (hn ⟨y,hy⟩).elim
      linarith
    obtain ⟨U, _, _, h⟩ := ht
    simpa [hx] using h 0 (Submodule.zero_mem _)
  have hl : q x / ‖x‖ ^ 2 ≤ a := by
    apply hq.2
    rintro b ⟨U, _, hr, h⟩
    have hu : U = ⊥ := Submodule.finrank_eq_zero.mp hr
    exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).mpr (h x (by simp [hu]))
  exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).mp hl

theorem matching {T : V →L[ℝ] F} {k h : ℝ} (hk : 0 < k) (hh : 0 < h)
    (ht : Level (energy T) 0 (1 / (k * tanh (k*h)))) {x : F} {v : V}
    (hv : T v = x) (hn : ‖v‖^2 = separated k h (k^2 * mass x) (mass x)) :
    energy T x = 1 / (k * tanh (k*h)) * mass x := by
  apply le_antisymm (first_bound ht x)
  have hp : 0 < k * tanh (k*h) := mul_pos hk (tanh_pos (mul_pos hk hh))
  have hi : ⟪adjoint T x, v⟫_ℝ = mass x := by
    rw [adjoint_inner_left, hv, real_inner_self_eq_norm_sq]; rfl
  have dist := sq_nonneg ‖(k * tanh (k*h)) • adjoint T x - v‖
  rw [norm_sub_sq_real, real_inner_smul_left, hi, norm_smul, Real.norm_of_nonneg hp.le,
    mul_pow, hn] at dist
  rw [one_div, inv_mul_le_iff₀ hp]
  change mass x ≤ k * tanh (k*h) * ‖adjoint T x‖ ^ 2
  apply le_of_mul_le_mul_left _ hp
  linarith [separated_le hk hh (P := k^2 * mass x) (M := mass x) le_rfl]

/-- Free contact in a vertical cylinder. The zero wave-number mode has
already been discarded on the connected surface. -/
theorem cylinder_floor {ν : Measure X} {T : V →L[ℝ] F} {J : W →L[ℝ] F}
    (D : V →ₗᵢ[ℝ] G) (Q : F → G) (weak : ∀ x v, ⟪Q x, D v⟫_ℝ = ⟪x, T v⟫_ℝ)
    {k h l g ρ σ w : ℝ} (hk : 0 < k) (hh : 0 < h) (hl : 0 < l)
    (hg : 0 < g) (hr : 0 < ρ) (hs : 0 ≤ σ)
    (data : ∀ x, Columns ν k h h 0 1 (energy J x) (‖x‖^2) (‖Q x‖^2))
    (ht : Level (energy T) 0 (1/l)) (hj : Level (energy J) 0 (1/(weight k h * k^2)))
    (hd : ∀ y ≠ 0, 0 < energy T y)
    {s : Set F} {grad : F → ℝ} (hgrad : Minimum s grad mass (k^2))
    (cap : Minimum s (potential g ρ σ grad 0) (energy T) w)
    {x : F} (hx : x ∈ s) (hne : x ≠ 0) (hm : grad x = k^2 * mass x)
    {v : V} (hv : T v = x) (hn : ‖v‖^2 = separated k h (grad x) (mass x)) :
    l = k * tanh (k*h) ∧ w = g*l * (1 + σ / (ρ*g) * k^2) := by
  rw [hm] at hn
  have ht' : k * tanh (k*h) ≤ l := by
    apply cylinder_lower hk hh hl
    intro ε he
    rw [show weight k h * k^2 = k * tanh (k*h) by unfold weight; field_simp] at hj
    exact allDepth D Q weak data hk hh.le le_rfl he hl (mul_pos hk (tanh_pos (mul_pos hk hh))) ht hj
  have hu : l ≤ k * tanh (k*h) := by
    have ht₀ := first_bound ht x
    have hi : ⟪adjoint T x, v⟫_ℝ = mass x := by
      rw [adjoint_inner_left, hv, real_inner_self_eq_norm_sq]; rfl
    have hp := sq_nonneg ‖l • adjoint T x - v‖
    rw [norm_sub_sq_real, real_inner_smul_left, hi, norm_smul, Real.norm_of_nonneg hl.le,
      mul_pow, hn] at hp
    apply le_of_mul_le_mul_right _ (show 0 < mass x from sq_pos_of_pos (norm_pos_iff.mpr hne))
    have hq : l * ‖adjoint T x‖ ^ 2 ≤ mass x := by
      rw [one_div, le_inv_mul_iff₀ hl] at ht₀
      exact ht₀
    linarith [mul_le_mul_of_nonneg_left hq hl.le,
      separated_le hk hh (P := k^2 * mass x) (M := mass x) le_rfl]
  have eq := le_antisymm hu ht'
  have he : energy T x = 1 / l * mass x := by
    rw [eq] at ht ⊢
    exact matching hk hh ht hv hn
  have hb : g * mass x = g*l * energy T x := by rw [he]; field_simp
  have base : Minimum univ (fun y => g * mass y) (energy T) (g*l) := by
    constructor
    · rintro _ ⟨y,_,hy,rfl⟩
      apply (le_div_iff₀ (hd y hy)).mpr
      rw [mul_assoc]
      have h := first_bound ht y
      rw [one_div, le_inv_mul_iff₀ hl] at h
      exact mul_le_mul_of_nonneg_left h hg.le
    · exact fun _ h => h ⟨x,mem_univ _,hne,(div_eq_iff (hd x hne).ne').mpr hb⟩
  exact ⟨eq, floorEquality hg hr hs (sq_nonneg _) hd (fun _ _ => le_rfl)
    base hgrad cap hx hne rfl hb hm⟩

omit [CompleteSpace F] in
/-- Correct the mean using one fixed test of integral one. This
preserves any linear boundary condition defining the test submodule. -/
theorem centered_dense (D : Submodule ℝ F) (hd : Dense (D : Set F))
    (L : F →L[ℝ] ℝ) {u : F} (hu : u ∈ D) (hone : L u = 1) :
    Dense {x : L.ker | (x : F) ∈ D} := by
  let f : F → L.ker := fun x => ⟨x - L x • u, by
    change L (x - L x • u) = 0
    rw [map_sub, map_smul, hone, smul_eq_mul, mul_one, sub_self]⟩
  have hf : Continuous f := by unfold f; fun_prop
  intro x
  have he : f x = x := by
    apply Subtype.ext
    change (x : F) - L x • u = x
    rw [show L x = 0 from x.property, zero_smul, sub_zero]
  rw [← he]
  change (x : F) ∈ f ⁻¹' closure {z : L.ker | (z : F) ∈ D}
  refine closure_minimal ?_ (isClosed_closure.preimage hf) (hd x)
  intro y hy
  exact subset_closure (s := {z : L.ker | (z : F) ∈ D})
    (a := f y) (D.sub_mem hy (D.smul_mem _ hu))

end Sloshing.Contact
