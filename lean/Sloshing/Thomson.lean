-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Definitions

@[expose] public section
noncomputable section

namespace Sloshing.Thomson

open Real Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace InnerProductSpace InnerProduct Topology

/-! # Complementary and primal bounds for sloshing

The energy spaces can be infinite dimensional. A trace from an energy space
represents its inverse boundary operator by composition with its adjoint.
The variational levels below also apply when a competitor is not compact.
We count the directions discarded, so index zero means the first mode. -/

section Levels

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

variable {p q : F → ℝ} {r : ℕ} {a b c d : ℝ}

/-- Transfer a quadratic-form majorant through the infimum, without requiring
an optimizing subspace for either form. -/
theorem Level.affine (hp : Level p r a) (hq : Level q r b) (hc : 0 < c)
    (h : ∀ x, p x ≤ c * q x + d * ‖x‖ ^ 2) : a ≤ c * b + d := by
  have lower : (a - d) / c ≤ b := by
    apply hq.2
    rintro t ⟨U, hU, hr, ht⟩
    apply (div_le_iff₀ hc).2
    have hb : a ≤ c * t + d := by
      apply hp.1
      refine ⟨U, hU, hr, fun x hx => (h x).trans ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left (ht x hx) hc.le]
    linarith
  linarith [(div_le_iff₀ hc).1 lower]

theorem Level.mono (hp : Level p r a) (hq : Level q r b) (h : ∀ x, p x ≤ q x) :
    a ≤ b := by
  apply hq.2
  rintro t ⟨U, hU, hr, ht⟩
  exact hp.1 ⟨U, hU, hr, fun x hx => (h x).trans (ht x hx)⟩

/-- A sharp global estimate computes the first level. -/
theorem firstLevel {x : F} (hx : x ≠ 0) (h : ∀ y, q y ≤ a * ‖y‖ ^ 2)
    (he : q x = a * ‖x‖ ^ 2) : Level q 0 a := by
  have ha : a ∈ bounds q 0 := ⟨⊥, inferInstance, by simp, fun y _ => h y⟩
  refine ⟨?_, fun _ hl => hl ha⟩
  rintro b ⟨U, hU, hr, hb⟩
  have hu : U = ⊥ := Submodule.finrank_eq_zero.mp hr
  exact le_of_mul_le_mul_right (he.symm.trans_le (hb x (by simp [hu])))
    (sq_pos_of_pos (norm_pos_iff.mpr hx))

end Levels

section Energy

variable {F V W G : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

theorem energy_eq (T : V →L[ℝ] F) (x : F) :
    energy T x = ⟪x, T ((T†) x)⟫_ℝ := by
  rw [← adjoint_inner_left, real_inner_self_eq_norm_sq, energy]

/-- Pulling a trial function into the larger energy space with controlled
cost compares the inverse forms. This covers both extension and restriction. -/
theorem trial {T : V →L[ℝ] F} {J : W →L[ℝ] F} {c : ℝ}
    (hc : 0 < c) (lift : ∀ u, ∃ v, T v = J u ∧ ‖v‖ ^ 2 ≤ c * ‖u‖ ^ 2)
    (x : F) : energy J x ≤ c * energy T x := by
  obtain ⟨v, hv, hn⟩ := lift ((J†) x)
  have he : ⟪(T†) x, v⟫_ℝ = ‖(J†) x‖ ^ 2 := by
    rw [adjoint_inner_left, hv, ← adjoint_inner_left, real_inner_self_eq_norm_sq]
  have h := sq_nonneg ‖c • (T†) x - v‖
  rw [norm_sub_sq_real, real_inner_smul_left, he, norm_smul, Real.norm_of_nonneg hc.le] at h
  unfold energy
  apply le_of_mul_le_mul_left _ hc
  nlinarith

/-- Primal shallow-water comparison or fixed-surface domain monotonicity.
Use vertical extension for the former and restriction for the latter. -/
theorem primal {T : V →L[ℝ] F} {J : W →L[ℝ] F} {r : ℕ} {l s : ℝ}
    (hl : 0 < l) (hs : 0 < s) (ht : Level (energy T) r (1 / l))
    (hj : Level (energy J) r (1 / s))
    (lift : ∀ u, ∃ v, T v = J u ∧ ‖v‖ ^ 2 ≤ ‖u‖ ^ 2) : l ≤ s := by
  apply (one_div_le_one_div hs hl).mp
  apply hj.mono ht
  simpa using trial (T := T) (J := J) zero_lt_one (by simpa using lift)

/-- The defect in Thomson's inequality is exactly the squared distance from
the harmonic gradient. No pointwise trace of a vector field is needed. -/
theorem defect {T : V →L[ℝ] F} (D : V →ₗᵢ[ℝ] G) {x : F} {q : G}
    (weak : ∀ v, ⟪q, D v⟫_ℝ = ⟪x, T v⟫_ℝ) :
    energy T x = ‖q‖ ^ 2 - ‖q - D ((T†) x)‖ ^ 2 := by
  rw [norm_sub_sq_real, weak, ← energy_eq, D.norm_map, energy]
  ring

omit [CompleteSpace F] [CompleteSpace V] [CompleteSpace W] in
/-- Smooth column integration by parts leaves the pairing against the
top trace minus the auxiliary test function. The two auxiliary terms cancel
by the horizontal weak equation. Density extends the result to all tests. -/
theorem weak_of_dense {T : V →L[ℝ] F} {D : V →ₗᵢ[ℝ] G} {x : F} {q : G}
    {smooth : Set V} (hd : Dense smooth) (J : W →L[ℝ] F)
    (current : W → ℝ) (horizontal : ∀ w, current w = ⟪x, J w⟫_ℝ)
    (parts : ∀ v ∈ smooth, ∃ t φ : W, J t = T v ∧
      ⟪q, D v⟫_ℝ = current t + ⟪x, J φ⟫_ℝ - current φ) :
    ∀ v, ⟪q, D v⟫_ℝ = ⟪x, T v⟫_ℝ := by
  have closed : IsClosed {v | ⟪q, D v⟫_ℝ = ⟪x, T v⟫_ℝ} :=
    isClosed_eq (continuous_const.inner D.continuous) (continuous_const.inner T.continuous)
  intro v
  apply closure_minimal _ closed (hd v)
  intro u hu
  obtain ⟨t, φ, ht, hp⟩ := parts u hu
  change ⟪q, D u⟫_ℝ = _
  rw [hp, horizontal, horizontal, ht, add_sub_cancel_right]

/-- General complementary principle, also for a fixed angular sector. -/
theorem complementary {T : V →L[ℝ] F} (D : V →ₗᵢ[ℝ] G) (Q : F → G)
    (weak : ∀ x v, ⟪Q x, D v⟫_ℝ = ⟪x, T v⟫_ℝ)
    {r : ℕ} {l m : ℝ} (hl : 0 < l) (ht : Level (energy T) r (1 / l))
    (hq : Level (fun x => ‖Q x‖ ^ 2) r m) : 0 < m ∧ 1 / m ≤ l := by
  have le := ht.mono hq fun x => by
    rw [defect D (weak x)]
    exact sub_le_self _ (sq_nonneg _)
  have hm := (one_div_pos.mpr hl).trans_le le
  exact ⟨hm, (div_le_iff₀ hm).mpr (by linarith [(div_le_iff₀ hl).mp le])⟩

end Energy

section Coefficients

variable {x y k h : ℝ}

theorem tanh_pos (hx : 0 < x) : 0 < tanh x := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos_iff.mpr hx) (cosh_pos x)

theorem weight_pos (hk : 0 < k) (hh : 0 < h) : 0 < weight k h :=
  div_pos (tanh_pos (mul_pos hk hh)) hk

private theorem sinh_le (hx : 0 ≤ x) : sinh x ≤ x * cosh x := by
  let f := fun t : ℝ => t * cosh t - sinh t
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => t * sinh t)
      (convex_Ici _) (by unfold f; fun_prop)
    · intro t _
      have hd := ((hasDerivAt_id' t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t)
      convert hd.hasDerivWithinAt using 1
      ring
    · intro t ht
      have ht' : 0 ≤ t := interior_subset ht
      exact mul_nonneg ht' (sinh_nonneg_iff.mpr ht')
  simpa [f] using hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx hx

private theorem sc_gt (hx : 0 < x) : x < sinh x * cosh x :=
  (self_lt_sinh_iff.mpr hx).trans_le (le_mul_of_one_le_right
    (sinh_nonneg_iff.mpr hx.le) (one_le_cosh _))

theorem A0_range (hx : 0 ≤ x) : 0 ≤ A0 x ∧ A0 x < 1 / 2 ∧ A0 x ≤ x / 2 := by
  rcases hx.eq_or_lt with rfl | hx
  · norm_num [A0]
  have hs := sinh_pos_iff.mpr hx
  have hc := cosh_pos x
  have hp : 0 < 2 * sinh x ^ 2 := by positivity
  refine ⟨div_nonneg (sub_nonneg.mpr (sc_gt hx).le) hp.le, (div_lt_iff₀ hp).mpr ?_,
    (div_le_iff₀ hp).mpr ?_⟩
  · have hd : cosh x - sinh x > 0 := sub_pos.mpr (sinh_lt_cosh x)
    have he := mul_le_mul_of_nonneg_right (sinh_le hx.le) hd.le
    nlinarith [mul_pos (sub_pos.mpr (show sinh x ^ 2 < sinh x * cosh x by
      nlinarith [mul_pos hs hd])) hx, congrArg (x * ·) (cosh_sq x)]
  · nlinarith [mul_le_mul_of_nonneg_right (sinh_le hx.le) hc.le,
      congrArg (x * ·) (cosh_sq x)]

theorem A1_range (hx : 0 ≤ x) : 1 / 2 < A1 x ∧ A1 x ≤ 1 := by
  rcases hx.eq_or_lt with rfl | hx
  · norm_num [A1]
  have hs := sinh_pos_iff.mpr hx
  have hc := cosh_pos x
  have hp : 0 < 2 * sinh x * cosh x := by positivity
  rw [A1, ite_eq_right hx.ne']
  exact ⟨(lt_div_iff₀ hp).mpr (by linarith), (div_le_iff₀ hp).mpr (by linarith [sc_gt hx])⟩

theorem A2_range (hx : 0 ≤ x) : 0 < A2 x ∧ A2 x ≤ 1 / 3 := by
  rcases hx.eq_or_lt with rfl | hx
  · norm_num [A2]
  have hs := sinh_pos_iff.mpr hx
  have hc := cosh_pos x
  have hp : 0 < 2 * sinh x ^ 3 * cosh x := by positivity
  rw [A2, ite_eq_right hx.ne']
  refine ⟨div_pos (sub_pos.mpr (sc_gt hx)) hp, (div_le_iff₀ hp).mpr ?_⟩
  let f := fun t : ℝ => 2 * sinh t ^ 3 * cosh t - 3 * (sinh t * cosh t - t)
  have hm : Monotone f := by
    have hd (t : ℝ) : HasDerivAt f (8 * sinh t ^ 4) t := by
      have ds := hasDerivAt_sinh t
      have dc := hasDerivAt_cosh t
      convert ((((ds.pow 3).const_mul 2).mul dc).sub
        (((ds.mul dc).sub (hasDerivAt_id' t)).const_mul 3)) using 1
      simp only [Pi.pow_apply]
      linear_combination -(6 * sinh t ^ 2 - 3) * (cosh_sq t)
    exact monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
      fun t => by rw [(hd t).deriv]; positivity
  have hb := hm hx.le
  simp [f] at hb
  linarith

theorem A0_mono : MonotoneOn A0 (Ici 0) := by
  intro x hx y hy hxy
  rcases (show 0 ≤ x from hx).eq_or_lt with rfl | hx'
  · simpa [A0] using (A0_range hy).1
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt A0 ((t * cosh t - sinh t) / sinh t ^ 3) t := by
    have hs := sinh_pos_iff.mpr ht
    have ds := hasDerivAt_sinh t
    have dc := hasDerivAt_cosh t
    unfold A0
    convert (((ds.mul dc).sub (hasDerivAt_id' t)).div
      ((ds.pow 2).const_mul 2) (by simp only [Pi.pow_apply]; positivity)) using 1
    simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
    field_simp
    ring_nf
    rw [cosh_sq]
    ring
  have hm : MonotoneOn A0 (Ioi 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t => (t * cosh t - sinh t) / sinh t ^ 3) (convex_Ioi _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      have ht' : 0 < t := interior_subset ht
      exact div_nonneg (sub_nonneg.mpr (sinh_le ht'.le))
        (pow_nonneg (sinh_nonneg_iff.mpr ht'.le) _)
  exact hm hx' (hx'.trans_le hxy) hxy

end Coefficients

section Columns

open intervalIntegral

variable {k h ε : ℝ}

theorem beta_derivatives (hk : 0 < k) (hh : 0 < h) (y : ℝ) :
    HasDerivAt (beta k h) (dz k h y) y ∧
    HasDerivAt (fun t => beta k t (y - h + t)) (dh k h y) h := by
  constructor
  · convert ((hasDerivAt_id' y).const_mul k).sinh.div_const (sinh (k * h)) using 1
    · rfl
    unfold dz
    ring
  · have hs := sinh_pos_iff.mpr (mul_pos hk hh)
    have ht := (((hasDerivAt_id' h).const_add (y - h)).const_mul k).sinh
    convert ht.fun_div ((hasDerivAt_id' h).const_mul k).sinh hs.ne' using 1
    · rfl
    simp only [dh, sub_add_cancel, mul_sub k h y, sinh_sub]
    ring

private theorem integral_hyp (hk : 0 < k) (h b : ℝ) :
    (∫ y in (0 : ℝ)..h, (cosh (k*y)^2 + sinh (k*y)^2 + b) / 2) =
      (sinh (k*h) * cosh (k*h) + b * (k*h)) / (2*k) := by
  let f := fun t : ℝ => (sinh (k*t) * cosh (k*t) + b * (k*t)) / (2*k)
  have hd (t : ℝ) : HasDerivAt f ((cosh (k*t)^2 + sinh (k*t)^2 + b) / 2) t := by
    have ht := (hasDerivAt_id' t).const_mul k
    convert ((ht.sinh.mul ht.cosh).add (ht.const_mul b)).div_const (2*k) using 1
    field_simp
  rw [integral_eq_sub_of_hasDerivAt (fun y _ => hd y) (by
    apply Continuous.intervalIntegrable; fun_prop)]
  simp [f]

private theorem integral_sinh_sq (hk : 0 < k) (h : ℝ) :
    (∫ y in (0 : ℝ)..h, sinh (k*y)^2) =
      (sinh (k*h) * cosh (k*h) - k*h) / (2*k) := by
  have he (t : ℝ) : (cosh t ^ 2 + sinh t ^ 2 + -1) / 2 = sinh t ^ 2 := by
    rw [cosh_sq]; ring
  simpa only [he, neg_one_mul, sub_eq_add_neg] using integral_hyp hk h (-1)

theorem integral_beta (hk : 0 < k) (h : ℝ) :
    (∫ y in (0 : ℝ)..h, beta k h y ^ 2) = A0 (k*h) / k := by
  simp only [beta, div_pow, intervalIntegral.integral_div, integral_sinh_sq hk, A0]
  ring

theorem integral_dz (hk : 0 < k) (hh : 0 < h) :
    (∫ y in (0 : ℝ)..h, dz k h y ^ 2) = A1 (k*h) / weight k h := by
  have he (t : ℝ) : (cosh t ^ 2 + sinh t ^ 2 + 1) / 2 = cosh t ^ 2 := by
    rw [cosh_sq]; ring
  have hi := integral_hyp hk h 1
  simp only [he, one_mul] at hi
  have hx := mul_pos hk hh
  have hs := sinh_pos_iff.mpr hx
  have hc := cosh_pos (k*h)
  simp only [dz, div_pow, mul_pow, intervalIntegral.integral_div, intervalIntegral.integral_const_mul, hi,
    A1, ite_eq_right hx.ne', weight, tanh_eq_sinh_div_cosh]
  field_simp

theorem integral_dh (hk : 0 < k) (hh : 0 < h) :
    (∫ y in (0 : ℝ)..h, dh k h y ^ 2) = A2 (k*h) / weight k h := by
  have hi : (∫ y in (0 : ℝ)..h, sinh (k*(h-y))^2) =
      (sinh (k*h) * cosh (k*h) - k*h) / (2*k) := by
    rw [integral_comp_sub_left (fun y => sinh (k*y)^2) h, sub_self, sub_zero,
      integral_sinh_sq hk]
  have hx := mul_pos hk hh
  have hs := sinh_pos_iff.mpr hx
  have hc := cosh_pos (k*h)
  simp only [dh, div_pow, mul_pow, intervalIntegral.integral_div, intervalIntegral.integral_const_mul, hi,
    A2, ite_eq_right hx.ne', weight, tanh_eq_sinh_div_cosh]
  field_simp

theorem young (he : 0 < ε) (a b : ℝ) :
    (a - b)^2 ≤ (1 + ε⁻¹) * a^2 + (1 + ε) * b^2 := by
  apply le_of_mul_le_mul_left _ he
  field_simp
  nlinarith [sq_nonneg (a + ε * b)]

theorem column_le (hk : 0 < k) (hh : 0 < h) (he : 0 < ε) (j p u : ℝ) :
    column k h j p u ≤ j^2 * (A1 (k*h) / weight k h) +
      ((1 + ε⁻¹) * u^2 * (A0 (k*h) / k) +
       (1 + ε) * p^2 * (A2 (k*h) / weight k h)) := by
  rw [← integral_dz hk hh, ← integral_beta hk, ← integral_dh hk hh,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  have hi {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume 0 h :=
    hf.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add (hi (by unfold beta; fun_prop)) (hi (by unfold dh; fun_prop)),
    ← intervalIntegral.integral_add (hi (by unfold dz; fun_prop)) (hi (by unfold beta dh; fun_prop))]
  apply intervalIntegral.integral_mono_on hh.le (hi (by unfold beta dz dh; fun_prop))
    (hi (by unfold beta dz dh; fun_prop))
  intro y _
  have hm := young he (beta k h y * u) (dh k h y * p)
  linarith

end Columns

section Enclosure

variable {k a b S ε h : ℝ}

theorem factor_bounds (he : 0 < ε) (S : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 < factor S ε x ∧ factor S ε x ≤ 1 + (1 + ε) * S^2 / 3 := by
  obtain ⟨h₁, h₂⟩ := A1_range hx
  obtain ⟨h₃, h₄⟩ := A2_range hx
  have hn : 0 ≤ (1 + ε) * S^2 := by positivity
  unfold factor
  constructor
  · linarith [mul_nonneg hn h₃.le]
  · linarith [mul_le_mul_of_nonneg_left h₄ hn]

theorem le_peak (hk : 0 < k) (ha : 0 ≤ a) (he : 0 < ε) (S : ℝ) (hh : h ∈ Icc a b) :
    factor S ε (k*h) ≤ peak k a b S ε := by
  apply le_csSup
  · refine ⟨1 + (1 + ε) * S^2 / 3, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (factor_bounds he S ((mul_nonneg hk.le ha).trans hx.1)).2
  exact ⟨_, ⟨mul_le_mul_of_nonneg_left hh.1 hk.le, mul_le_mul_of_nonneg_left hh.2 hk.le⟩, rfl⟩

theorem peak_bounds (hk : 0 < k) (ha : 0 ≤ a) (hab : a ≤ b) (he : 0 < ε) (S : ℝ) :
    0 < peak k a b S ε ∧ peak k a b S ε ≤ 1 + (1 + ε) * S^2 / 3 := by
  refine ⟨(factor_bounds he S (mul_nonneg hk.le ha)).1.trans_le
    (le_peak hk ha he S ⟨le_rfl, hab⟩), ?_⟩
  apply csSup_le ((nonempty_Icc.mpr (mul_le_mul_of_nonneg_left hab hk.le)).image _)
  rintro _ ⟨x, hx, rfl⟩
  exact (factor_bounds he S ((mul_nonneg hk.le ha).trans hx.1)).2

theorem offset_bounds (hk : 0 < k) (hb : 0 ≤ b) (he : 0 < ε) :
    0 ≤ offset k b ε ∧ offset k b ε ≤ (1 + ε⁻¹) * b / 2 := by
  obtain ⟨hn, _, hu⟩ := A0_range (mul_nonneg hk.le hb)
  unfold offset
  refine ⟨by positivity, (mul_le_mul_of_nonneg_left hu
    (show 0 ≤ (1 + ε⁻¹) / k by positivity)).trans_eq ?_⟩
  field_simp

theorem column_uniform (hk : 0 < k) (ha : 0 ≤ a) (hh : 0 < h) (hr : h ∈ Icc a b)
    (he : 0 < ε) {j p : ℝ} (hp : p^2 ≤ S^2 * j^2) (u : ℝ) :
    column k h j p u ≤ peak k a b S ε * (j^2 / weight k h) + offset k b ε * u^2 := by
  have hw := weight_pos hk hh
  have hx := mul_pos hk hh
  have h₂ := (A2_range hx.le).1
  have hs := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ (1 + ε) * (A2 (k*h) / weight k h) by positivity)
  have hv := mul_le_mul_of_nonneg_right
    (A0_mono hx.le (hx.le.trans (mul_le_mul_of_nonneg_left hr.2 hk.le))
      (mul_le_mul_of_nonneg_left hr.2 hk.le))
    (show 0 ≤ (1 + ε⁻¹) / k * u^2 by positivity)
  have hu := mul_le_mul_of_nonneg_right (le_peak hk ha he S hr)
    (show 0 ≤ j^2 / weight k h by positivity)
  apply (column_le hk hh he j p u).trans
  unfold factor at hu
  unfold offset
  simp only [div_eq_mul_inv] at hs hv hu ⊢
  linarith

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem Columns.estimate {R e m q : ℝ} (data : Columns μ k a b S R e m q)
    (hk : 0 < k) (ha : 0 ≤ a) (hab : a ≤ b) (he : 0 < ε) :
    q ≤ peak k a b S ε * (R * e) + offset k b ε * m := by
  obtain ⟨h, j, p, u, hr, hj, hu, hq, ej, eu, eq⟩ := data
  rw [← eq, ← eu]
  have hc := (peak_bounds hk ha hab he S).1
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left ej hc.le) le_rfl)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hj.const_mul _) (hu.const_mul _)]
  apply integral_mono_ae hq ((hj.const_mul _).add (hu.const_mul _))
  filter_upwards [hr] with t ht
  exact column_uniform hk ha ht.1 ht.2.1 he ht.2.2 _

variable {F V W G : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Matched all-depth enclosure at any variational level. The horizontal
energy space has map `J` and the volume energy space has trace `T`.
No compactness assumption on the lifting is used. -/
theorem allDepth {T : V →L[ℝ] F} {J : W →L[ℝ] F} (D : V →ₗᵢ[ℝ] G)
    (Q : F → G) (weak : ∀ x v, ⟪Q x, D v⟫_ℝ = ⟪x, T v⟫_ℝ)
    (data : ∀ x, Columns μ k a b S 1 (energy J x) (‖x‖^2) (‖Q x‖^2))
    (hk : 0 < k) (ha : 0 ≤ a) (hab : a ≤ b) (he : 0 < ε)
    {r : ℕ} {l s : ℝ} (_hl : 0 < l) (_hs : 0 < s)
    (ht : Level (energy T) r (1 / l)) (hj : Level (energy J) r (1 / s)) :
    1 / l ≤ peak k a b S ε / s + offset k b ε := by
  rw [div_eq_mul_one_div (peak k a b S ε)]
  apply ht.affine hj (peak_bounds hk ha hab he S).1
  intro x
  rw [defect D (weak x)]
  apply (sub_le_self _ (sq_nonneg _)).trans
  simpa only [one_mul] using (data x).estimate hk ha hab he

end Enclosure

section Subspaces

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A finite test space of larger dimension meets every such complement. -/
theorem intersect_complement {L U : Submodule ℝ F} [FiniteDimensional ℝ U]
    (hd : Module.finrank ℝ U < Module.finrank ℝ L) :
    ∃ x ∈ L, x ∈ Uᗮ ∧ x ≠ 0 := by
  let P := U.orthogonalProjectionOnto.toLinearMap.comp L.subtype
  by_contra! h
  have hi : Function.Injective P := by
    apply (injective_iff_map_eq_zero P).mpr
    intro x hx
    apply Subtype.ext
    exact h x x.property (Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hx)
  exact (not_le.mpr hd) (LinearMap.finrank_le_finrank_of_injective hi)

/-- Lower and upper spectral subspaces suffice to certify the level. -/
theorem level_of_subspaces {q : F → ℝ} {r : ℕ} {a : ℝ} (L U : Submodule ℝ F)
    [FiniteDimensional ℝ U] (hL : r < Module.finrank ℝ L) (hU : Module.finrank ℝ U = r)
    (lo : ∀ x ∈ L, a * ‖x‖^2 ≤ q x) (hi : ∀ x ∈ Uᗮ, q x ≤ a * ‖x‖^2) :
    Level q r a := by
  refine ⟨?_, fun _ h => h ⟨U, inferInstance, hU, hi⟩⟩
  rintro b ⟨K, hK, hr, hb⟩
  obtain ⟨x, hx, hy, hn⟩ := intersect_complement (L := L) (U := K) (hr.trans_lt hL)
  exact le_of_mul_le_mul_right ((lo x hx).trans (hb x hy)) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [CompleteSpace F]

/-- Primal test subspace version, with no spectral information about the trial functions. -/
theorem upper_of_trials {T : V →L[ℝ] F} {r : ℕ} {l c : ℝ} (hl : 0 < l) (hc : 0 < c)
    (ht : Level (energy T) r (1/l)) (L : Submodule ℝ F) (hL : r < Module.finrank ℝ L)
    (lift : ∀ x ∈ L, ∃ v, T v = x ∧ ‖v‖^2 ≤ c * ‖x‖^2) : l ≤ c := by
  apply (one_div_le_one_div hc hl).mp
  apply ht.2
  rintro b ⟨K, hK, hr, hb⟩
  obtain ⟨x, hx, hy, hn⟩ := intersect_complement (L := L) (U := K) (hr.trans_lt hL)
  obtain ⟨v, hv, he⟩ := lift x hx
  have ht' := hb x hy
  unfold energy at ht'
  have hh := sq_nonneg ‖c • (T†) x - v‖
  rw [norm_sub_sq_real, real_inner_smul_left, adjoint_inner_left, hv, real_inner_self_eq_norm_sq,
    norm_smul, Real.norm_of_nonneg hc.le] at hh
  apply (div_le_iff₀ hc).mpr
  apply le_of_mul_le_mul_left _ (mul_pos hc (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)))
  linarith [mul_le_mul_of_nonneg_left ht' (sq_nonneg c)]

end Subspaces

section Cylinder

variable {k h : ℝ}

theorem cylinder_identity (hk : 0 < k) (hh : 0 < h) :
    A1 (k*h) / (k * tanh (k*h)) + A0 (k*h) / k = 1 / (k * tanh (k*h)) := by
  have hx := mul_pos hk hh
  have hs := sinh_pos_iff.mpr hx
  have hc := cosh_pos (k*h)
  rw [A1, ite_eq_right hx.ne', A0, tanh_eq_sinh_div_cosh]
  field_simp
  ring

/-- Eliminate the Young parameter on a flat bottom. -/
theorem cylinder_lower {l : ℝ} (hk : 0 < k) (hh : 0 < h) (hl : 0 < l)
    (est : ∀ ε : ℝ, 0 < ε →
      1/l ≤ peak k h h 0 ε / (k * tanh (k*h)) + offset k h ε) :
    k * tanh (k*h) ≤ l := by
  have hm := mul_pos hk (tanh_pos (mul_pos hk hh))
  apply (one_div_le_one_div hl hm).mp
  rw [← cylinder_identity hk hh]
  have lim : Tendsto (fun ε : ℝ =>
      A1 (k*h) / (k * tanh (k*h)) + (1 + ε⁻¹) / k * A0 (k*h)) atTop
      (𝓝 (A1 (k*h) / (k * tanh (k*h)) + A0 (k*h) / k)) := by
    simpa [div_eq_mul_inv, mul_comm] using
      (((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_add 1).div_const k |>.mul_const
        (A0 (k*h))).const_add (A1 (k*h) / (k * tanh (k*h)))
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε he
  simpa [peak, factor, offset] using est ε he

theorem separated_le (hk : 0 < k) (hh : 0 < h) {P M : ℝ} (hp : P ≤ k^2 * M) :
    separated k h P M ≤ k * tanh (k*h) * M := by
  have hc := cosh_pos (k*h)
  calc
    _ ≤ ∫ y in (0 : ℝ)..h,
        (2 * k^2 * M / cosh (k*h)^2) * ((cosh (k*y)^2 + sinh (k*y)^2 + 0) / 2) := by
      apply intervalIntegral.integral_mono_on hh.le
        (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)
      intro y _
      apply (add_le_add (mul_le_mul_of_nonneg_right hp (sq_nonneg _)) le_rfl).trans_eq
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_hyp hk, tanh_eq_sinh_div_cosh]
      field_simp
      ring

theorem cylinder_deep (hk : 0 < k) :
    Tendsto (fun h : ℝ => k * tanh (k*h)) atTop (𝓝 k) := by
  have ht : Tendsto (fun h : ℝ => exp (-(k*h))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)
  have lim := ((tendsto_const_nhds (x := (1:ℝ))).sub (ht.pow 2)).div
    (tendsto_const_nhds.add (ht.pow 2) (a := (1:ℝ))) (by norm_num)
  have he (x : ℝ) : tanh x = (1 - exp (-x)^2) / (1 + exp (-x)^2) := by
    rw [tanh_eq, exp_neg]
    have hx := exp_pos x
    field_simp
  simp only [he]
  simpa using lim.const_mul k

end Cylinder

section Equality

variable {F V W G X : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [MeasurableSpace X]

/-- The separated upper trial needs only the first `r+1` horizontal modes.
The matched horizontal level is the reciprocal of `weight k h * k^2`. -/
theorem cylinder {μ : Measure X} {T : V →L[ℝ] F} {J : W →L[ℝ] F}
    (D : V →ₗᵢ[ℝ] G) (Q : F → G) (weak : ∀ x v, ⟪Q x, D v⟫_ℝ = ⟪x, T v⟫_ℝ)
    {k h l : ℝ} {r : ℕ} (hk : 0 < k) (hh : 0 < h) (hl : 0 < l)
    (data : ∀ x, Columns μ k h h 0 1 (energy J x) (‖x‖^2) (‖Q x‖^2))
    (ht : Level (energy T) r (1/l)) (hj : Level (energy J) r (1/(weight k h * k^2)))
    (L : Submodule ℝ F) (hL : r < Module.finrank ℝ L)
    (trials : ∀ x ∈ L, ∃ (v : V) (P : ℝ), T v = x ∧ P ≤ k^2 * ‖x‖^2 ∧
      ‖v‖^2 = separated k h P (‖x‖^2)) :
    l = k * tanh (k*h) := by
  apply le_antisymm
  · apply upper_of_trials hl (mul_pos hk (tanh_pos (mul_pos hk hh))) ht L hL
    intro x hx
    obtain ⟨v, P, hv, hp, he⟩ := trials x hx
    exact ⟨v, hv, he.trans_le (separated_le hk hh hp)⟩
  · apply cylinder_lower hk hh hl
    intro ε he
    rw [show weight k h * k^2 = k * tanh (k*h) by unfold weight; field_simp] at hj
    exact allDepth D Q weak data hk hh.le le_rfl he hl (mul_pos hk (tanh_pos (mul_pos hk hh))) ht hj

end Equality

section Floor

variable {F : Type*} [NormedAddCommGroup F]

variable {s t : Set F} {G K D N : F → ℝ} {g ρ σ μ w w₀ : ℝ}

theorem Minimum.test (h : Minimum s N D w) {x : F} (hx : x ∈ s) (hn : x ≠ 0) :
    w ≤ N x / D x := h.1 ⟨x, hx, hn, rfl⟩

/-- Mean-zero pinning can only increase the Dirichlet minimum. -/
theorem pinned {d : ℝ} (hst : s ⊆ t) (hd : Minimum t G mass d)
    (hm : Minimum s G mass μ) : d ≤ μ := by
  apply hm.2
  rintro _ ⟨x, hx, hn, rfl⟩
  exact hd.test (hst hx) hn

theorem floorBound (hg : 0 < g) (hr : 0 < ρ) (hs : 0 ≤ σ) (hm : 0 ≤ μ)
    (hd : ∀ x ≠ 0, 0 < D x) (hk : ∀ x ∈ s, K x ≤ 0)
    (base : Minimum univ (fun x => g * mass x) D w₀)
    (grad : Minimum s G mass μ) (cap : Minimum s (potential g ρ σ G K) D w) :
    w₀ * (1 + σ / (ρ * g) * μ) ≤ w := by
  apply cap.2
  rintro _ ⟨x, hx, hn, rfl⟩
  have hp := hd x hn
  have hb := (le_div_iff₀ hp).mp (base.test (mem_univ x) hn)
  have hm' : 0 < mass x := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)
  have hi := (le_div_iff₀ hm').mp (grad.test hx hn)
  have hc : 0 ≤ 1 + σ / (ρ * g) * μ := by positivity
  apply (le_div_iff₀ hp).mpr
  calc
    _ = w₀ * D x * (1 + σ / (ρ * g) * μ) := by ring
    _ ≤ g * mass x * (1 + σ / (ρ * g) * μ) := mul_le_mul_of_nonneg_right hb hc
    _ = g * mass x + σ / ρ * (μ * mass x) := by field_simp
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (show μ * mass x ≤ G x - K x by linarith [hk x hx]) (div_nonneg hs hr.le))

/-- Both dimensionless normalizations of the multiplier. -/
theorem bond (hg : 0 < g) (hr : 0 < ρ) (hs : 0 < σ) (μ : ℝ) {L : ℝ} (hL : 0 < L) :
    (√(σ / (ρ*g)))^2 * μ = σ / (ρ*g) * μ ∧
    L^2 * μ / (ρ*g*L^2 / σ) = σ / (ρ*g) * μ := by
  exact ⟨by rw [Real.sq_sqrt (by positivity)], by field_simp⟩

/-- Equality for a shared gravity and horizontal ground mode on which
the boundary term vanishes, as on the free vertical cylinder. -/
theorem floorEquality (hg : 0 < g) (hr : 0 < ρ) (hs : 0 ≤ σ) (hm : 0 ≤ μ)
    (hd : ∀ x ≠ 0, 0 < D x) (hk : ∀ x ∈ s, K x ≤ 0)
    (base : Minimum univ (fun x => g * mass x) D w₀)
    (grad : Minimum s G mass μ) (cap : Minimum s (potential g ρ σ G K) D w)
    {x : F} (hx : x ∈ s) (hn : x ≠ 0) (he : K x = 0)
    (hb : g * mass x = w₀ * D x) (hu : G x = μ * mass x) :
    w = w₀ * (1 + σ / (ρ * g) * μ) := by
  refine le_antisymm ((cap.test hx hn).trans ?_) (floorBound hg hr hs hm hd hk base grad cap)
  apply (div_le_iff₀ (hd x hn)).mpr
  unfold potential
  rw [hu, he, mul_right_comm w₀, ← hb]
  apply le_of_eq
  field_simp
  ring

/-- Dense energy domains approximate the gravity infimum. Multiplication
by the denominator permits the closed-set argument even at zero. -/
theorem denseTest (dense : Dense s) (cont : Continuous D) (hz : D 0 = 0)
    (hd : ∀ x ≠ 0, 0 < D x) (base : Minimum univ (fun x => g * mass x) D w₀)
    {b : ℝ} (hb : w₀ < b) : ∃ x ∈ s, x ≠ 0 ∧ g * mass x / D x < b := by
  by_contra! h
  have closed : IsClosed {x | b * D x ≤ g * mass x} :=
    isClosed_le (continuous_const.mul cont) (by unfold mass; fun_prop)
  have all (x : F) : b * D x ≤ g * mass x := by
    apply closure_minimal _ closed (dense x)
    intro y hy
    change b * D y ≤ g * mass y
    by_cases hn : y = 0
    · simp [hn, hz, mass]
    exact (le_div_iff₀ (hd y hn)).mp (h y hy hn)
  apply hb.not_ge
  apply base.2
  rintro _ ⟨x, _, hn, rfl⟩
  exact (le_div_iff₀ (hd x hn)).mpr (all x)

/-- Only density in the surface norm is required. No convergence of
minimizers or uniform control of their gradients is assumed. -/
theorem zeroTension (dense : Dense s) (cont : Continuous D) (hz : D 0 = 0)
    (hd : ∀ x ≠ 0, 0 < D x) (hk : ∀ x ∈ s, K x ≤ 0) (hG : ∀ x ∈ s, 0 ≤ G x)
    (hr : 0 < ρ) (base : Minimum univ (fun x => g * mass x) D w₀)
    {freq : ℝ → ℝ} (cap : ∀ σ, 0 < σ → Minimum s (potential g ρ σ G K) D (freq σ)) :
    Tendsto freq (𝓝[>] 0) (𝓝 w₀) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with σ hs
    have hp : 0 < σ := hs
    apply hb.trans_le
    apply (cap σ hp).2
    rintro _ ⟨x, hx, hn, rfl⟩
    apply (base.test (mem_univ x) hn).trans
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right
      (mul_nonneg (div_nonneg hp.le hr.le) (sub_nonneg.mpr ((hk x hx).trans (hG x hx)))))
      (hd x hn).le
  · intro b hb
    obtain ⟨x, hx, hn, hlt⟩ := denseTest dense cont hz hd base hb
    have hc : Continuous (fun σ => potential g ρ σ G K x / D x) := by
      unfold potential
      fun_prop
    have lim : Tendsto (fun σ => potential g ρ σ G K x / D x) (𝓝[>] 0)
        (𝓝 (g * mass x / D x)) := by
      simpa [potential] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    filter_upwards [self_mem_nhdsWithin, lim.eventually (gt_mem_nhds hlt)] with σ hs hσ
    exact lt_of_le_of_lt ((cap σ hs).test hx hn) hσ

end Floor

section Operators

variable {F V W G : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

omit [CompleteSpace V] in
/-- Compact trace and continuous extension give compact embedding of the
weighted space, a Poincaré estimate, and compactness of its inverse. -/
theorem compactInverse (T : V →L[ℝ] F) (E : W →L[ℝ] V) (ht : IsCompactOperator T) :
    IsCompactOperator (T ∘L E) ∧ IsCompactOperator ((T ∘L E) ∘L (T ∘L E)†) ∧
    ∀ u, ‖(T ∘L E) u‖ ≤ ‖T ∘L E‖ * ‖u‖ := by
  have hj : IsCompactOperator (T ∘L E) := ht.comp_clm E
  exact ⟨hj, hj.comp_clm _, (T ∘L E).le_opNorm⟩

/-- A quadratic estimate suffices to construct the bounded lift and its
positive self-adjoint square. -/
theorem represent (Q : F →ₗ[ℝ] G) {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ x, ‖Q x‖^2 ≤ C * ‖x‖^2) :
    ∃ A : F →L[ℝ] F, A.IsPositive ∧ IsSelfAdjoint A ∧
      ∀ x, ⟪A x, x⟫_ℝ = ‖Q x‖^2 := by
  let B : F →L[ℝ] G := Q.mkContinuous (√C) (by
    intro x
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hC]
    exact bound x)
  have hp := isPositive_adjoint_comp_self B
  refine ⟨_, hp, hp.isSelfAdjoint, fun x => ?_⟩
  rw [comp_apply, adjoint_inner_left, real_inner_self_eq_norm_sq]
  rfl

/-- For a Lipschitz slope bound, the column estimate gives a uniform
operator bound in terms of the horizontal embedding alone. -/
theorem boundedLift {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {J : W →L[ℝ] F} (Q : F →ₗ[ℝ] G) {k a b S R : ℝ}
    (hk : 0 < k) (ha : 0 ≤ a) (hab : a ≤ b) (hR : 0 ≤ R)
    (data : ∀ x, Columns μ k a b S R (energy J x) (‖x‖^2) (‖Q x‖^2)) :
    ∃ A : F →L[ℝ] F, A.IsPositive ∧ IsSelfAdjoint A ∧
      ∀ x, ⟪A x, x⟫_ℝ = ‖Q x‖^2 := by
  have hp := (peak_bounds hk ha hab zero_lt_one S).1
  have ho := (offset_bounds hk (ha.trans hab) zero_lt_one).1
  apply represent Q (C := peak k a b S 1 * (R * ‖J†‖^2) + offset k b 1) (by positivity)
  intro x
  apply ((data x).estimate hk ha hab zero_lt_one).trans
  have h := pow_le_pow_left₀ (norm_nonneg _) ((J†).le_opNorm x) 2
  rw [mul_pow] at h
  unfold energy
  rw [add_mul, mul_assoc (peak _ _ _ _ _), mul_assoc R]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hR) hp.le) le_rfl

omit [CompleteSpace G] in
theorem operatorLevel {T : V →L[ℝ] F} (D : V →ₗᵢ[ℝ] G) (Q : F → G)
    (weak : ∀ x v, ⟪Q x, D v⟫_ℝ = ⟪x, T v⟫_ℝ)
    {r : ℕ} {l : ℝ} (hl : 0 < l) (ht : Level (energy T) r (1/l))
    (A : F →L[ℝ] F) (rep : ∀ x, ⟪A x, x⟫_ℝ = ‖Q x‖^2) :
    ∃ m, IsGLB (suprema (fun x => ‖Q x‖^2) r) m ∧ 0 < m ∧ 1 / m ≤ l := by
  let q := fun x => ‖Q x‖^2
  have lift {b : ℝ} (hb : b ∈ bounds q r) : 1 / l ≤ b := by
    obtain ⟨U, hf, hr, hu⟩ := hb
    apply ht.1
    refine ⟨U, hf, hr, fun x hx => ?_⟩
    rw [defect D (weak x)]
    exact (sub_le_self _ (sq_nonneg _)).trans (hu x hx)
  have nonempty : (bounds (energy T) r).Nonempty := by
    by_contra h
    have he : 1 / l + 1 ≤ 1 / l := ht.2 (by intro t h'; exact (h ⟨t, h'⟩).elim)
    linarith
  obtain ⟨_, U, hf, hr, _⟩ := nonempty
  have hA : ‖A‖ ∈ bounds q r := by
    refine ⟨U, hf, hr, fun x _ => ?_⟩
    dsimp [q]
    rw [← rep, sq, ← mul_assoc]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg _))
  let m := sInf (bounds q r)
  have hq : Level q r m := isGLB_csInf ⟨_, hA⟩ ⟨1/l, fun _ hb => lift hb⟩
  refine ⟨m, ?_, complementary D Q weak hl ht hq⟩
  constructor
  · rintro b ⟨K, hK, hrK, hs⟩
    apply hq.1
    refine ⟨K, hK, hrK, fun x hx => ?_⟩
    by_cases hn : x = 0
    · simp [hn, q, ← rep]
    exact (div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))).mp
      (hs.1 ⟨x, hx, hn, rfl⟩)
  · intro b hb
    apply hq.2
    rintro t ⟨K, hK, hrK, hut⟩
    have hn : (quotients q K).Nonempty := by
      by_contra he
      have hzero : 1/l ≤ 0 := by
        apply lift
        refine ⟨K, hK, hrK, fun x hx => ?_⟩
        have hz : x = 0 := by
          by_contra hn
          exact he ⟨_, x, hx, hn, rfl⟩
        simp [hz, q, ← rep]
      exact (one_div_pos.mpr hl).not_ge hzero
    have hu : t ∈ upperBounds (quotients q K) := by
      rintro _ ⟨x, hx, hx', rfl⟩
      exact (div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx'))).mpr (hut x hx)
    have hs := isLUB_csSup hn ⟨t, hu⟩
    exact le_trans (hb ⟨K, hK, hrK, hs⟩) (hs.2 hu)

end Operators

section Weights

variable {x y h k B : ℝ}

/-- The energy norms agree up to fixed factors even with zero infimum depth. -/
theorem weight_bounds (hk : 0 < k) (hh : 0 ≤ h) (hb : h ≤ B) :
    weight k h ≤ h ∧ h ≤ (1 + k*B) * weight k h ∧
    h ≤ (1 + (k*B)^2) * weight k h := by
  have hx := mul_nonneg hk.le hh
  have hs := sinh_nonneg_iff.mpr hx
  have hc := cosh_pos (k*h)
  have hu := mul_le_mul_of_nonneg_left hb hk.le
  have h₁ := sinh_le hx
  have h₂ := self_le_sinh_iff.mpr hx
  have h₃ := cosh_sq (k*h)
  have h₄ := one_le_cosh (k*h)
  have hc₁ : cosh (k*h) ≤ 1 + sinh (k*h) := by nlinarith
  have hc₂ : cosh (k*h) ≤ 1 + (k*h) * sinh (k*h) := by
    apply le_of_mul_le_mul_right _ hc
    nlinarith [mul_le_mul_of_nonneg_right h₁ hs]
  have hw : 0 ≤ weight k h := by
    rw [weight, tanh_eq_sinh_div_cosh]
    positivity
  refine ⟨?_, le_trans ?_ (mul_le_mul_of_nonneg_right (add_le_add le_rfl hu) hw),
    le_trans ?_ (mul_le_mul_of_nonneg_right (add_le_add le_rfl (pow_le_pow_left₀ hx hu 2)) hw)⟩
  · rw [weight, tanh_eq_sinh_div_cosh]
    field_simp
    linarith
  · rw [weight, tanh_eq_sinh_div_cosh]
    field_simp
    rw [mul_comm h k]
    linarith [mul_le_mul_of_nonneg_left hc₁ hx]
  · rw [weight, tanh_eq_sinh_div_cosh]
    field_simp
    rw [mul_comm h k]
    linarith [mul_le_mul_of_nonneg_left hc₂ hx]

/-- Sharp depth-independent comparison constant on the indicated interval. -/
theorem weight_ratio (hk : 0 < k) (hh : 0 < h) (hb : h ≤ B) :
    tanh (k*B) / (k*B) * h ≤ weight k h := by
  let f := fun t : ℝ => sinh t / (t * cosh t)
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt f ((t - sinh t * cosh t) / (t * cosh t)^2) t := by
    have hc := cosh_pos t
    convert (hasDerivAt_sinh t).fun_div
      ((hasDerivAt_id' t).mul (hasDerivAt_cosh t)) (mul_pos ht hc).ne' using 1
    simp only [Pi.mul_apply]
    field_simp
    linear_combination -t * cosh_sq t
  have hm : AntitoneOn f (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 < t := interior_subset ht
      rw [(hd t ht').deriv]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (sc_gt ht').le) (sq_nonneg _)
  have le := hm (mul_pos hk hh) (mul_pos hk (hh.trans_le hb))
    (mul_le_mul_of_nonneg_left hb hk.le)
  calc
    _ = f (k*B) * h := by unfold f; rw [tanh_eq_sinh_div_cosh]; ring
    _ ≤ f (k*h) * h := mul_le_mul_of_nonneg_right le hh.le
    _ = _ := by unfold f weight; rw [tanh_eq_sinh_div_cosh]; field_simp

/-- With the shallow choice of wave number the weight error is linear
in depth scale. The factor is uniform in the local depth. -/
theorem shallowWeight {δ : ℝ} (hδ : 0 < δ) (hh : 0 ≤ h) (hb : h ≤ δ*B) :
    h ≤ (1 + δ*B^2) * weight (√δ)⁻¹ h := by
  have hw := (weight_bounds (inv_pos.mpr (Real.sqrt_pos.mpr hδ)) hh hb).2.2
  rw [mul_pow, inv_pow, Real.sq_sqrt hδ.le, mul_pow,
    show δ⁻¹ * (δ^2 * B^2) = δ*B^2 by field_simp] at hw
  exact hw

end Weights

section Shallow

variable {F V W : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Transfer the uniform weight error to the horizontal inverse level. -/
theorem horizontalComparison {J : W →L[ℝ] F} {I : V →L[ℝ] F} {c s t : ℝ} {r : ℕ}
    (_hs : 0 < s) (_ht : 0 < t) (hc : 0 < c) (hj : Level (energy J) r (1/s)) (hi : Level (energy I) r (1/t))
    (lift : ∀ u, ∃ v, I v = J u ∧ ‖v‖^2 ≤ c * ‖u‖^2) :
    1/s ≤ c * (1/t) := by
  simpa using hj.affine hi (d := 0) hc (by simpa using trial hc lift)

theorem shallow {δ B S m l s a : ℝ} (hδ : 0 < δ) (h₁ : δ ≤ 1) (hb : 0 ≤ B)
    (ha : 0 ≤ a) (hab : a ≤ δ*B) (hm : 0 < m) (hl : 0 < l)
    (_hs : 0 < s) (upper : l ≤ δ*m) (compare : 1/s ≤ (1 + δ*B^2) * (1/(δ*m)))
    (lower : 1/l ≤ peak (√δ)⁻¹ a (δ*B) (δ*S) 1 / s + offset (√δ)⁻¹ (δ*B) 1) :
    1 - shallowConstant B S m * δ ≤ l / (δ*m) ∧ l / (δ*m) ≤ 1 := by
  have hk := inv_pos.mpr (Real.sqrt_pos.mpr hδ)
  obtain ⟨hp, hu⟩ := peak_bounds hk ha hab zero_lt_one (δ*S)
  have ho : offset (√δ)⁻¹ (δ*B) 1 ≤ δ*B := by
    have h := (offset_bounds hk (ha.trans hab) zero_lt_one).2
    rw [inv_one] at h
    linarith
  have ht := mul_pos hδ hm
  have he : δ*m / l ≤ 1 + shallowConstant B S m * δ := by
    rw [div_eq_mul_one_div (peak _ _ _ _ _)] at lower
    have hx := lower.trans (add_le_add
      ((mul_le_mul_of_nonneg_left compare hp.le).trans
        (mul_le_mul_of_nonneg_right hu (by positivity))) ho)
    have hy := mul_le_mul_of_nonneg_left hx ht.le
    rw [← div_eq_mul_one_div, mul_add, show δ*m * ((1 + (1 + 1) * (δ*S)^2 / 3) *
      ((1 + δ*B^2) * (1/(δ*m)))) = (1 + (1 + 1) * (δ*S)^2 / 3) * (1 + δ*B^2) by field_simp] at hy
    apply hy.trans
    unfold shallowConstant
    have hd : δ^2 ≤ δ := by nlinarith
    have hd' : δ^3 ≤ δ := by nlinarith [mul_le_mul_of_nonneg_left hd hδ.le]
    linarith [mul_le_mul_of_nonneg_right hd (sq_nonneg S),
      mul_le_mul_of_nonneg_right hd' (mul_nonneg (sq_nonneg S) (sq_nonneg B)),
      mul_le_mul_of_nonneg_right hd (mul_nonneg hb hm.le)]
  refine ⟨?_, (div_le_one ht).mpr upper⟩
  have hc : 0 ≤ shallowConstant B S m * δ := by unfold shallowConstant; positivity
  apply (le_div_iff₀ ht).mpr
  linarith [(div_le_iff₀ hl).mp he, mul_le_mul_of_nonneg_left upper hc]

end Shallow

section Shore

variable {δ d α C : ℝ} {f : ℝ → ℝ}

/-- Cauchy–Schwarz on a variable collar segment by completing a square. -/
theorem ramp_sq (hd : 0 < d) (hu : d ≤ δ)
    (hf : IntervalIntegrable f volume 0 δ)
    (hs : IntervalIntegrable (fun t => f t ^ 2) volume 0 δ) :
    (∫ t in (0:ℝ)..d, f t)^2 ≤ d * ∫ t in (0:ℝ)..δ, f t ^ 2 := by
  have sub : uIcc (0:ℝ) d ⊆ uIcc 0 δ := by
    rw [uIcc_of_le hd.le, uIcc_of_le (hd.le.trans hu)]
    exact Icc_subset_Icc_right hu
  let m := (∫ t in (0:ℝ)..d, f t) / d
  have hv : (∫ t in (0:ℝ)..d, 2*m * f t - m^2) ≤ ∫ t in (0:ℝ)..d, f t ^ 2 := by
    apply intervalIntegral.integral_mono_on hd.le
      (((hf.mono_set sub).const_mul _).sub intervalIntegrable_const) (hs.mono_set sub)
    intro t _
    linarith [sq_nonneg (f t - m)]
  rw [intervalIntegral.integral_sub ((hf.mono_set sub).const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero] at hv
  have hm : (∫ t in (0:ℝ)..d, f t) = m * d := (div_mul_cancel₀ _ hd.ne').symm
  rw [hm] at hv ⊢
  have he := intervalIntegral.integral_mono_interval le_rfl hd.le hu
    (Eventually.of_forall (fun t => sq_nonneg (f t))) hs
  linarith [mul_le_mul_of_nonneg_left (hv.trans he) hd.le]

/-- A weaker target than the weighted Hardy inequality suffices for the
sector bound. The singular energy is integrable for every positive exponent.
The input estimate is the reduction to a primitive from the radial ramps. -/
theorem shoreEstimate (hδ : 0 < δ) (ha : 0 < α) (hc : 0 ≤ C)
    (hf : IntervalIntegrable f volume 0 δ)
    (hs : IntervalIntegrable (fun t => f t ^ 2) volume 0 δ)
    {e : ℝ → ℝ} (hm : AEStronglyMeasurable e (volume.restrict (Ioc 0 δ)))
    (ramp : ∀ᵐ d ∂volume.restrict (Ioc 0 δ),
      0 ≤ e d ∧ e d ≤ C * d^(α-2) * (∫ t in (0:ℝ)..d, f t)^2) :
    IntegrableOn e (Ioc 0 δ) ∧
    (∫ d in Ioc 0 δ, e d) ≤ C * (δ^α / α) * ∫ t in (0:ℝ)..δ, f t ^ 2 := by
  let M := ∫ t in (0:ℝ)..δ, f t ^ 2
  have hi : IntervalIntegrable (fun d : ℝ => d ^ (α - 1)) volume 0 δ :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hj : IntegrableOn (fun d : ℝ => C * d ^ (α - 1) * M) (Ioc 0 δ) :=
    (hi.1.const_mul C).mul_const M
  have major : ∀ᵐ d ∂volume.restrict (Ioc 0 δ), ‖e d‖ ≤ C * d ^ (α - 1) * M := by
    filter_upwards [ramp, ae_restrict_mem measurableSet_Ioc] with d hd hr
    rw [Real.norm_of_nonneg hd.1]
    have hp : 0 < d := hr.1
    apply hd.2.trans
    apply (mul_le_mul_of_nonneg_left (ramp_sq hp hr.2 hf hs)
      (show 0 ≤ C * d^(α-2) by positivity)).trans_eq
    rw [show α - 1 = α - 2 + 1 by ring, Real.rpow_add_one hp.ne']
    unfold M
    ring
  have he := Integrable.mono' hj hm major
  refine ⟨he, (integral_mono_ae he hj (major.mono fun d hd => (le_norm_self _).trans hd)).trans_eq ?_⟩
  rw [integral_mul_const, integral_const_mul, ← intervalIntegral.integral_of_le hδ.le,
    integral_rpow (Or.inl (by linarith : -1 < α - 1)), sub_add_cancel, Real.zero_rpow ha.ne',
    sub_zero]

/-- Integrability of the power controlling the auxiliary weak test. -/
theorem testPower (ha : 1/2 ≤ α) (δ : ℝ) :
    IntegrableOn (fun d : ℝ => d ^ (3*α-2)) (Ioc 0 δ) :=
  (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := δ) (r := 3*α-2)
    (by linarith)).1

end Shore

section Sector

variable {F G : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Assemble the regular part and a shoreline collar for a fixed sector.
The constants may depend on the sector. A finite number of collars with
the same exponent can be treated with the sum of their majorants. -/
theorem sectorLift (Q : F →ₗ[ℝ] G) {δ α C B L : ℝ}
    (hδ : 0 < δ) (ha : 0 < α) (hc : 0 ≤ C) (hb : 0 ≤ B) (hl : 0 ≤ L)
    (parts : ∀ x, ∃ f e : ℝ → ℝ, IntervalIntegrable f volume 0 δ ∧
      IntervalIntegrable (fun t => f t ^ 2) volume 0 δ ∧
      (∫ t in (0:ℝ)..δ, f t ^ 2) ≤ L * ‖x‖^2 ∧
      AEStronglyMeasurable e (volume.restrict (Ioc 0 δ)) ∧
      (∀ᵐ d ∂volume.restrict (Ioc 0 δ),
        0 ≤ e d ∧ e d ≤ C * d^(α-2) * (∫ t in (0:ℝ)..d, f t)^2) ∧
      (IntegrableOn e (Ioc 0 δ) → ‖Q x‖^2 ≤ B * ‖x‖^2 + ∫ d in Ioc 0 δ, e d)) :
    ∃ A : F →L[ℝ] F, A.IsPositive ∧ IsSelfAdjoint A ∧
      ∀ x, ⟪A x, x⟫_ℝ = ‖Q x‖^2 := by
  apply represent Q (C := B + C * (δ^α / α) * L) (by positivity)
  intro x
  obtain ⟨f, e, hf, hs, hu, hm, hr, he⟩ := parts x
  obtain ⟨hi, hest⟩ := shoreEstimate hδ ha hc hf hs hm hr
  apply (he hi).trans
  rw [add_mul, mul_assoc (C * _)]
  exact add_le_add le_rfl (hest.trans (mul_le_mul_of_nonneg_left hu (by positivity)))

end Sector

section LinearProfile

/-- The three column integrals for the linear profile at zero wave number. -/
theorem linearProfile {h : ℝ} (hh : 0 < h) :
    (∫ _ in (0:ℝ)..h, (1/h)^2) = 1/h ∧
    (∫ y in (0:ℝ)..h, (y/h)^2) = h/3 ∧
    (∫ y in (0:ℝ)..h, ((h-y)/h^2)^2) = (1/3)/h := by
  have hi : (∫ y in (0:ℝ)..h, (h-y)^2) = h^3 / 3 := by
    rw [intervalIntegral.integral_comp_sub_left (fun y : ℝ => y^2) h, sub_self, sub_zero,
      integral_pow]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp
  · simp only [div_pow, intervalIntegral.integral_div, integral_pow]
    norm_num
    field_simp
  · simp only [div_pow, intervalIntegral.integral_div, hi]
    field_simp

end LinearProfile

section Examples

/-- In a flat column there is no cross term. -/
theorem flatColumn {k h : ℝ} (hk : 0 < k) (hh : 0 < h) (j u : ℝ) :
    column k h j 0 u = j^2 * (A1 (k*h) / weight k h) + A0 (k*h) / k * u^2 := by
  unfold column
  simp only [mul_zero, sub_zero, mul_pow]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold dz; fun_prop)
      (by apply Continuous.intervalIntegrable; unfold beta; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
    integral_dz hk hh, integral_beta hk]

theorem flatTrial (M : ℝ) : separated 1 1 M M = tanh 1 * M := by
  have hc := cosh_pos 1
  calc
    _ = ∫ y in (0:ℝ)..1, (2 * M / cosh 1 ^ 2) *
        ((cosh (1*y)^2 + sinh (1*y)^2 + 0) / 2) := by
      apply intervalIntegral.integral_congr
      intro y _
      simp only [one_mul, add_zero]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_hyp zero_lt_one, tanh_eq_sinh_div_cosh]
      simp only [one_mul, zero_mul, add_zero]
      field_simp

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [Nontrivial F]

/-- A one-column model, valid even on an infinite-dimensional Hilbert
space. The trace is a scalar multiple of the identity. -/
def flatTrace (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] :=
  √(1 / tanh 1) • ContinuousLinearMap.id ℝ F

omit [Nontrivial F] in
theorem flatEnergy (x : F) :
    energy (flatTrace F) x = (1 / tanh 1) * ‖x‖^2 := by
  have hp := tanh_pos zero_lt_one
  simp [energy, flatTrace, adjoint_id, norm_smul, mul_pow, Real.sq_sqrt hp.le]

theorem flatLevel : Level (energy (flatTrace F)) 0 (1 / tanh 1) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : F)
  exact firstLevel hx (fun y => (flatEnergy y).le) (flatEnergy x)

omit [Nontrivial F] in
theorem flatData (x : F) : Columns (Measure.dirac (0:ℝ)) 1 1 1 0 1
    (energy (flatTrace F) x) (‖x‖^2) (‖√(1 / tanh 1) • x‖^2) := by
  refine ⟨fun _ => 1, fun _ => ‖x‖, fun _ => 0, fun _ => ‖x‖, by simp,
    integrable_const _, integrable_const _, integrable_const _, ?_, by simp, ?_⟩
  · simp [weight, flatEnergy, div_eq_mul_inv, mul_comm]
  · have hp := tanh_pos zero_lt_one
    have hi := cylinder_identity (k := 1) (h := 1) zero_lt_one zero_lt_one
    simp only [one_mul, div_one] at hi
    rw [integral_dirac, flatColumn zero_lt_one zero_lt_one, norm_smul, mul_pow,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    simp only [weight, one_mul, div_one]
    linarith [congrArg (· * ‖x‖^2) hi]

/-- Both level hypotheses are realized by `flatLevel`. This instance
exercises the two-sided cylinder argument with an arbitrary test direction. -/
example {l : ℝ} (hl : 0 < l) (ht : Level (energy (flatTrace F)) 0 (1/l)) :
    l = 1 * tanh (1*1) := by
  let c := √(1 / tanh 1)
  have hp := tanh_pos zero_lt_one
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨y, hy⟩ := exists_ne (0:F)
  apply cylinder (J := flatTrace F) (LinearIsometry.id : F →ₗᵢ[ℝ] F)
    (fun x => c • x) _ zero_lt_one zero_lt_one hl flatData ht _
    (Submodule.span ℝ {y}) _ _
  · intro x v
    simp [flatTrace, c, real_inner_smul_left, real_inner_smul_right]
  · simpa [weight] using (flatLevel (F := F))
  · rw [finrank_span_singleton hy]
    exact Nat.zero_lt_one
  · intro x _
    refine ⟨c⁻¹ • x, ‖x‖^2, ?_, by simp, ?_⟩
    · change c • c⁻¹ • x = x
      exact smul_inv_smul₀ hc.ne' x
    · rw [flatTrial, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), inv_pow]
      unfold c
      rw [Real.sq_sqrt (by positivity), one_div, inv_inv]

/-- An isotropic capillary model has frequency squared `1 + σ`. -/
example (σ : ℝ) : Minimum (univ : Set F) (potential 1 1 σ mass (fun _ => 0)) mass (1 + σ) := by
  have h (x : F) (hx : x ≠ 0) :
      potential 1 1 σ mass (fun _ => 0) x / mass x = 1 + σ := by
    have hp : 0 < mass x := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
    unfold potential
    field_simp
    ring
  obtain ⟨x, hx⟩ := exists_ne (0:F)
  refine ⟨?_, fun _ hb => hb ⟨x, mem_univ _, hx, h x hx⟩⟩
  rintro _ ⟨y, _, hy, rfl⟩
  exact (h y hy).ge

end Examples

section ShorelineValues

/-- A lower estimate matching the slope coefficient at zero follows
from comparison with the square of the linear profile. -/
theorem A2_lower {x : ℝ} (hx : 0 < x) : 1 / (3 * cosh x ^ 4) ≤ A2 x := by
  have hs := sinh_pos_iff.mpr hx
  have hc := cosh_pos x
  have ht : (∫ y in (0:ℝ)..x, y^2) ≤ ∫ y in (0:ℝ)..x, sinh (1*y)^2 := by
    apply intervalIntegral.integral_mono_on hx.le
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro y hy
    rw [one_mul]
    exact pow_le_pow_left₀ hy.1 (self_le_sinh_iff.mpr hy.1) _
  rw [integral_pow, integral_sinh_sq zero_lt_one] at ht
  norm_num at ht
  have hu := pow_le_pow_left₀ hs.le (sinh_le hx.le) 3
  rw [mul_pow] at hu
  rw [A2, ite_eq_right hx.ne']
  field_simp
  linarith [mul_le_mul_of_nonneg_right ht (pow_nonneg hc.le 3)]

theorem A1_lower {x : ℝ} (hx : 0 < x) :
    (1 + 1 / cosh x ^ 2) / 2 ≤ A1 x := by
  have hs := sinh_pos_iff.mpr hx
  have hc := cosh_pos x
  rw [A1, ite_eq_right hx.ne']
  field_simp
  linarith [sinh_le hx.le]

theorem shoreline :
    Tendsto A0 (𝓝[>] 0) (𝓝 0) ∧ Tendsto A1 (𝓝[>] 0) (𝓝 1) ∧
      Tendsto A2 (𝓝[>] 0) (𝓝 (1/3)) := by
  have pos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have h₀ : Tendsto (fun x : ℝ => x/2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi 0) ((continuous_id.div_const (2:ℝ)).tendsto (0:ℝ)))
  have h₁ : Tendsto (fun x : ℝ => (1 + 1 / cosh x ^ 2) / 2) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun x : ℝ => (1 + 1 / cosh x ^ 2) / 2) := by
      fun_prop (disch := intro x; exact (pow_pos (cosh_pos x) _).ne')
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have h₂ : Tendsto (fun x : ℝ => 1 / (3 * cosh x ^ 4)) (𝓝[>] 0) (𝓝 (1/3)) := by
    have hc : Continuous (fun x : ℝ => 1 / (3 * cosh x ^ 4)) := by
      fun_prop (disch := intro x; have := cosh_pos x; positivity)
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  exact ⟨tendsto_const_nhds.squeeze' h₀ (pos.mono fun _ h => (A0_range h.le).1)
      (pos.mono fun _ h => (A0_range h.le).2.2),
    h₁.squeeze' tendsto_const_nhds (pos.mono fun _ h => A1_lower h)
      (pos.mono fun _ h => (A1_range h.le).2),
    h₂.squeeze' tendsto_const_nhds (pos.mono fun _ h => A2_lower h)
      (pos.mono fun _ h => (A2_range h.le).2)⟩

end ShorelineValues

section Hardy

variable {α δ r x : ℝ} {f : ℝ → ℝ}

private def boundary (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (1-α)/2 * (x^(α-1) * (primitive f x * primitive f x))

private def difference (α : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  x^α * f x ^ 2 - ((1-α)/2)^2 * (x^(α-2) * primitive f x ^ 2)

/-- The difference between the two sides of the differential inequality
is a nonnegative square, with weight `x^(α-2)`. -/
private theorem hardy_deriv (hx : 0 < x) (hd : HasDerivAt (primitive f) (f x) x) (α : ℝ) :
    deriv (boundary α f) x ≤ difference α f x := by
  have h := (((Real.hasDerivAt_rpow_const (p := α-1) (Or.inl hx.ne')).fun_mul
    (hd.fun_mul hd)).const_mul ((1-α)/2))
  unfold boundary difference
  rw [h.deriv, show α - 1 - 1 = α - 2 by ring]
  have e₁ : x^(α-1) = x^(α-2)*x := by
    rw [← Real.rpow_add_one hx.ne', show α - 2 + 1 = α - 1 by ring]
  have e₂ : x^α = x^(α-2)*x*x := by
    rw [← e₁, ← Real.rpow_add_one hx.ne', sub_add_cancel]
  rw [e₁, e₂]
  linarith only [mul_nonneg (Real.rpow_nonneg hx.le (α-2))
    (sq_nonneg (x * f x - (1-α)/2 * primitive f x))]

private theorem hardy_cutoff (hr : 0 < r) (hrδ : r ≤ δ) (ha : α < 1)
    (hf : IntervalIntegrable f volume 0 δ)
    (hs : IntervalIntegrable (fun t => f t ^ 2) volume 0 δ)
    (hi : IntervalIntegrable (difference α f) volume 0 δ) :
    (∫ t in (0:ℝ)..r, difference α f t) -
      (1-α)/2 * r^α * (∫ t in (0:ℝ)..δ, f t ^ 2) ≤ ∫ t in (0:ℝ)..δ, difference α f t := by
  have hδ := hr.le.trans hrδ
  have sub : uIcc r δ ⊆ uIcc 0 δ := by
    rw [uIcc_of_le hrδ, uIcc_of_le hδ]
    exact Icc_subset_Icc_left hr.le
  have hpos (x : ℝ) (hx : x ∈ uIcc r δ) : 0 < x :=
    hr.trans_le ((uIcc_of_le hrδ) ▸ hx : x ∈ Icc r δ).1
  have hp : AbsolutelyContinuousOnInterval (primitive f) r δ :=
    (hf.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).mono sub
  have hw : AbsolutelyContinuousOnInterval (fun t : ℝ => t ^ (α-1)) r δ :=
    ContDiffOn.absolutelyContinuousOnInterval (fun x hx =>
      (Real.contDiffAt_rpow_const_of_ne (hpos x hx).ne').contDiffWithinAt)
  have hb : AbsolutelyContinuousOnInterval (boundary α f) r δ :=
    (hw.fun_mul (hp.fun_mul hp)).const_mul _
  have hm : boundary α f δ - boundary α f r ≤ ∫ t in r..δ, difference α f t := by
    rw [← hb.integral_deriv_eq_sub]
    apply intervalIntegral.integral_mono_ae_restrict hrδ hb.intervalIntegrable_deriv
      (hi.mono_set sub)
    rw [← uIcc_of_le hrδ]
    filter_upwards [ae_restrict_of_ae hf.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_uIcc] with x hd hx
    exact hardy_deriv (hpos x hx) (hd (sub hx) 0 left_mem_uIcc) α
  have hb₀ : 0 ≤ (1-α)/2 := by linarith
  have hδ₀ : 0 ≤ boundary α f δ := by
    unfold boundary
    rw [← sq]
    positivity
  have hr₁ : boundary α f r ≤ (1-α)/2 * r^α * (∫ t in (0:ℝ)..δ, f t ^ 2) := by
    unfold boundary primitive
    rw [← sq]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (ramp_sq hr hrδ hf hs) (Real.rpow_nonneg hr.le (α-1))) hb₀).trans_eq
    rw [← mul_assoc (r ^ (α-1)), ← Real.rpow_add_one hr.ne', sub_add_cancel, mul_assoc]
  have hl : uIcc 0 r ⊆ uIcc 0 δ := by
    rw [uIcc_of_le hr.le, uIcc_of_le hδ]
    exact Icc_subset_Icc_right hrδ
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.mono_set hl) (hi.mono_set sub)]
  linarith

/-- Weighted Hardy on a finite shoreline collar. Both endpoint integrability
and the constant are proved for square-integrable data, with no boundary
trace of the radial current. -/
theorem weightedHardy (hδ : 0 < δ) (ha : 0 < α) (ha' : α < 1)
    (hf : IntervalIntegrable f volume 0 δ)
    (hs : IntervalIntegrable (fun t => f t ^ 2) volume 0 δ) :
    IntervalIntegrable (fun d : ℝ => d^(α-2) * primitive f d ^ 2) volume 0 δ ∧
    (∫ d in (0:ℝ)..δ, d^(α-2) * primitive f d ^ 2) ≤
      4 / (1-α)^2 * (∫ d in (0:ℝ)..δ, d^α * f d ^ 2) := by
  have hc : ContinuousOn (primitive f) (uIcc 0 δ) :=
    (hf.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
  have hm : AEStronglyMeasurable (fun d : ℝ => d^(α-2) * primitive f d ^ 2)
      (volume.restrict (Ioc 0 δ)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
    apply ContinuousOn.mul
    · exact fun x hx => (Real.contDiffAt_rpow_const_of_ne (n := 1) hx.1.ne').continuousAt.continuousWithinAt
    · rw [uIcc_of_le hδ.le] at hc
      exact (hc.mono Ioc_subset_Icc_self).pow 2
  have he : IntervalIntegrable (fun d : ℝ => d^(α-2) * primitive f d ^ 2) volume 0 δ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le]
    apply (shoreEstimate hδ ha zero_le_one hf hs hm ?_).1
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with d hd
    have : 0 < d := hd.1
    exact ⟨by positivity, by rw [one_mul]; exact le_rfl⟩
  have hw : IntervalIntegrable (fun d : ℝ => d^α * f d ^ 2) volume 0 δ :=
    hs.continuousOn_mul (continuousOn_id.rpow_const (fun _ _ => Or.inr ha.le))
  have hi : IntervalIntegrable (difference α f) volume 0 δ := hw.sub (he.const_mul _)
  have hz : 0 ≤ ∫ t in (0:ℝ)..δ, difference α f t := by
    have hlim : Tendsto (primitive (difference α f)) (𝓝[>] 0) (𝓝 0) := by
      have ht := (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
      rw [uIcc_of_le hδ.le] at ht
      have hsub : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 δ] 0 := by
        apply nhdsWithin_le_of_mem
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with t ht hu
        exact ⟨le_of_lt ht, le_of_lt hu⟩
      simpa [primitive] using! (ht 0 (left_mem_Icc.mpr hδ.le)).tendsto.mono_left hsub
    have hpow : Tendsto (fun r : ℝ => r^α) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow ha.ne'] using
        ((continuous_id.rpow_const (fun _ => Or.inr ha.le)).continuousWithinAt
          (x := (0:ℝ)) (s := Ioi 0)).tendsto
    have ht := hlim.sub ((hpow.const_mul ((1-α)/2)).mul_const (∫ t in (0:ℝ)..δ, f t ^ 2))
    simp only [mul_zero, zero_mul, sub_zero] at ht
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with r hr hd
    exact hardy_cutoff hr (le_of_lt hd) ha' hf hs hi
  unfold difference at hz
  rw [intervalIntegral.integral_sub hw (he.const_mul _), intervalIntegral.integral_const_mul] at hz
  refine ⟨he, ?_⟩
  have hp : 0 < (1-α)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ha'.ne')
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hp).mpr
  linarith

end Hardy

/-- The full chain for the power-law shoreline, including the hemisphere
exponent. The primitive can be taken of the absolute value of the data. -/
theorem hardyCollar {δ α : ℝ} {f : ℝ → ℝ} (hδ : 0 < δ) (ha : 1/2 ≤ α) (ha' : α < 1)
    (hf : IntervalIntegrable f volume 0 δ)
    (hs : IntervalIntegrable (fun t => f t ^ 2) volume 0 δ) :
    (∫ d in (0:ℝ)..δ, d^(α-2) * primitive f d ^ 2) ≤
      4 / (1-α)^2 * (∫ d in (0:ℝ)..δ, d^α * f d ^ 2) ∧
    4 / (1-α)^2 * (∫ d in (0:ℝ)..δ, d^α * f d ^ 2) ≤
      4 / (1-α)^2 * δ^α * (∫ d in (0:ℝ)..δ, f d ^ 2) := by
  have hp : 0 < α := by linarith
  refine ⟨(weightedHardy hδ hp ha' hf hs).2, ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hδ.le
    (hs.continuousOn_mul (continuousOn_id.rpow_const (fun _ _ => Or.inr hp.le)))
    (hs.const_mul _)
  intro d hd
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd.1 hd.2 hp.le) (sq_nonneg _)

example : (∫ d in (0:ℝ)..1, d^((1:ℝ)/2-2) * primitive (fun _ => 1) d ^ 2) ≤
    4 / (1-1/2)^2 * (∫ d in (0:ℝ)..1, d^((1:ℝ)/2) * (1:ℝ)^2) :=
  (hardyCollar (f := fun _ => 1) zero_lt_one le_rfl (by norm_num)
    intervalIntegrable_const intervalIntegrable_const).1

section AuxiliaryTest

theorem profile_bounds {k h y : ℝ} (hk : 0 < k) (hh : 0 < h) (hy : y ∈ Icc 0 h) :
    beta k h 0 = 0 ∧ beta k h h = 1 ∧ beta k h y ∈ Icc 0 1 ∧ 0 ≤ dh k h y := by
  have hs := sinh_pos_iff.mpr (mul_pos hk hh)
  have hy₀ := sinh_nonneg_iff.mpr (mul_nonneg hk.le hy.1)
  have hy₁ := sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hy.2 hk.le)
  have hd := sinh_nonneg_iff.mpr (mul_nonneg hk.le (sub_nonneg.mpr hy.2))
  exact ⟨by simp [beta], div_self hs.ne', ⟨div_nonneg hy₀ hs.le, (div_le_one hs).mpr hy₁⟩,
    div_nonneg (mul_nonneg hk.le hd) (sq_nonneg _)⟩

/-- Vertical integral governing the depth-gradient term of the auxiliary test. -/
theorem integral_dh_first {k h : ℝ} (hk : 0 < k) (hh : 0 < h) :
    (∫ y in (0:ℝ)..h, dh k h y) = 1 / (cosh (k*h) + 1) ∧
    1 / (cosh (k*h) + 1) ≤ 1/2 := by
  have hs := sinh_pos_iff.mpr (mul_pos hk hh)
  have hc := one_le_cosh (k*h)
  have hd (y : ℝ) : HasDerivAt (fun t => cosh (k*t)) (k * sinh (k*y)) y := by
    convert ((hasDerivAt_id' y).const_mul k).cosh using 1
    ring
  constructor
  · unfold dh
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_left (fun t => k * sinh (k*t)) h,
      sub_self, sub_zero, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        (by apply Continuous.intervalIntegrable; fun_prop), mul_zero, cosh_zero]
    have hp : 0 < cosh (k*h) + 1 := by linarith
    field_simp
    linarith [cosh_sq (k*h)]
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith)

end AuxiliaryTest

section Containers

variable {F V W Z : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- Two restrictions at a common surface give domain bracketing. The last
component transfers any certified inverse bound for the inner tank. -/
theorem overhang {I : V →L[ℝ] F} {T : W →L[ℝ] F} {O : Z →L[ℝ] F}
    {r : ℕ} {i l o : ℝ} (hi : 0 < i) (hl : 0 < l) (ho : 0 < o)
    (inn : Level (energy I) r (1/i)) (mid : Level (energy T) r (1/l))
    (out : Level (energy O) r (1/o))
    (resI : ∀ u, ∃ v, I v = T u ∧ ‖v‖^2 ≤ ‖u‖^2)
    (resT : ∀ u, ∃ v, T v = O u ∧ ‖v‖^2 ≤ ‖u‖^2) :
    i ≤ l ∧ l ≤ o ∧ ∀ b, 1/i ≤ b → 1/l ≤ b := by
  have h := primal hi hl inn mid resI
  exact ⟨h, primal hl ho mid out resT, fun _ hb => (one_div_le_one_div_of_le hi h).trans hb⟩

theorem energy_positive {T : V →L[ℝ] F} (hd : DenseRange T) (x : F) (hx : x ≠ 0) :
    0 < energy T x := by
  apply sq_pos_of_ne_zero
  apply norm_ne_zero_iff.mpr
  intro hz
  have he : ∀ y : F, ⟪x, y⟫_ℝ = 0 := by
    intro y
    apply closure_minimal _ (isClosed_eq (continuous_const.inner continuous_id)
      continuous_const) (hd y)
    rintro _ ⟨v, rfl⟩
    change ⟪x, T v⟫_ℝ = 0
    rw [← adjoint_inner_left, hz, inner_zero_left]
  exact hx (inner_self_eq_zero.mp (he x))

/-- Identification of the gravity infimum used in the floor and limit. -/
theorem gravity {T : V →L[ℝ] F} {l g : ℝ} (hl : 0 < l) (hg : 0 < g)
    (hd : DenseRange T) (ht : Level (energy T) 0 (1/l)) :
    Minimum univ (fun x => g * mass x) (energy T) (g*l) := by
  constructor
  · rintro _ ⟨x, _, hn, rfl⟩
    have hu : energy T x ≤ 1/l * ‖x‖^2 := by
      apply (div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))).mp
      apply ht.2
      rintro b ⟨U, hf, hr, hb⟩
      have he : U = ⊥ := Submodule.finrank_eq_zero.mp hr
      exact (div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))).mpr (hb x (by simp [he]))
    apply (le_div_iff₀ (energy_positive hd x hn)).mpr
    unfold mass
    field_simp at hu
    linarith [mul_le_mul_of_nonneg_left hu hg.le]
  · intro b hb
    by_cases h : 0 < b
    · have hmin : 1/l ≤ g/b := by
        apply ht.1
        refine ⟨⊥, inferInstance, by simp, fun x _ => ?_⟩
        by_cases hn : x = 0
        · simp [hn, energy]
        have htest : b ≤ g * mass x / energy T x := hb ⟨x, mem_univ _, hn, rfl⟩
        rw [le_div_iff₀ (energy_positive hd x hn), mass] at htest
        field_simp
        linarith
      field_simp at hmin
      linarith
    · exact (le_of_not_gt h).trans (mul_pos hg hl).le

end Containers

section HorizontalData

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Construct the column data from the horizontal integrability hypotheses.
For the matched choice take `w = weight k ∘ h` and `R = 1`. For `w = h`,
`weight_bounds` supplies the factor `R = 1 + k*b`. The lifted energy is
integrable before it is identified with a squared norm by Fubini. -/
theorem columnsOfFields {k a b S R : ℝ} (hk : 0 < k) (ha : 0 ≤ a)
    {h j p u w : X → ℝ}
    (hr : ∀ᵐ t ∂μ, 0 < h t ∧ h t ∈ Icc a b ∧ (p t)^2 ≤ S^2 * (j t)^2)
    (hw : ∀ᵐ t ∂μ, 0 < w t ∧ w t ≤ R * weight k (h t))
    (hj : Integrable (fun t => j t ^ 2 / w t) μ)
    (hu : Integrable (fun t => u t ^ 2) μ)
    (hm : AEStronglyMeasurable (fun t => j t ^ 2 / weight k (h t)) μ)
    (hq : AEStronglyMeasurable (fun t => column k (h t) (j t) (p t) (u t)) μ) :
    Columns μ k a b S R (∫ t, j t ^ 2 / w t ∂μ) (∫ t, u t ^ 2 ∂μ)
      (∫ t, column k (h t) (j t) (p t) (u t) ∂μ) := by
  have ratio : ∀ᵐ t ∂μ, ‖j t ^ 2 / weight k (h t)‖ ≤ R * (j t ^ 2 / w t) := by
    filter_upwards [hr, hw] with t ht wt
    have hp := weight_pos hk ht.1
    have hh := wt.1
    rw [Real.norm_of_nonneg (by positivity)]
    field_simp
    linarith [mul_le_mul_of_nonneg_left wt.2 (sq_nonneg (j t))]
  have hi := (hj.const_mul R).mono' hm ratio
  refine ⟨h, j, p, u, hr, hi, hu, ?_, ?_, rfl, rfl⟩
  · apply ((hi.const_mul (peak k a b S 1)).add
      (hu.const_mul (offset k b 1))).mono' hq
    filter_upwards [hr] with t ht
    have hn : 0 ≤ column k (h t) (j t) (p t) (u t) :=
      intervalIntegral.integral_nonneg ht.1.le (fun _ _ => by positivity)
    rw [Real.norm_of_nonneg hn]
    exact column_uniform hk ha ht.1 ht.2.1 zero_lt_one ht.2.2 _
  · rw [← integral_const_mul]
    exact integral_mono_ae hi (hj.const_mul R)
      (ratio.mono fun t ht => (le_norm_self _).trans ht)

end HorizontalData

end Sloshing.Thomson
