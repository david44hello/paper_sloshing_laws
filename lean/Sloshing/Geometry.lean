-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Sloshing

/-! # Energy comparisons and rigidity

These statements separate the geometric trial functions and their integration
identities from the estimates that are uniform in the surface datum.
Energies are quadratic form values, and N is the squared norm of the trace.
-/

open scoped InnerProductSpace

/-- In the common trace domain a uniform energy estimate bounds the supremum
of the energy ratios. Only nonzero traces are indexed. -/
theorem spread_bound {ι : Type*} [Nonempty ι] {U R : ι → ℝ}
    (hr : ∀ i, 0 < R i) {K : ℝ} (h : ∀ i, U i ≤ K * R i) :
    sSup (Set.range fun i => U i / R i) ≤ K := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨i, rfl⟩
  exact (div_le_iff₀ (hr i)).mpr (h i)

/-- Law 3.3(a). For the submerged trial potential, the two terms of the
product rule live in the same gradient space. The control on the second
term uses the distance to the surface and the Poincaré constant. -/
theorem submerged_cutoff {E : Type*} [NormedAddCommGroup E]
    {U d C : ℝ} (hd : 0 < d) (v first second : E)
    (htrial : U ≤ ‖first + second‖ ^ 2) (hfirst : ‖first‖ ≤ ‖v‖)
    (hsecond : d * ‖second‖ ≤ C * ‖v‖) :
    U ≤ 2 * (1 + C^2 / d^2) * ‖v‖^2 := by
  have hb : ‖second‖ ≤ C / d * ‖v‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd, mul_comm]
    exact hsecond
  calc
    U ≤ (‖first‖ + ‖second‖)^2 :=
      htrial.trans (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _)
    _ ≤ 2 * (‖first‖^2 + ‖second‖^2) := by nlinarith [sq_nonneg (‖first‖ - ‖second‖)]
    _ ≤ 2 * (‖v‖^2 + (C / d * ‖v‖)^2) := by
      gcongr
    _ = _ := by rw [mul_pow, div_pow]; ring

/-- Law 3.3(b). The cutoff trials for every shorter layer have interior
energy bounded by R and nonpositive wall term. Passing to the exact depth
requires no bound on a derivative of a limiting cutoff. -/
theorem top_layer {d lam U R N : ℝ} (hd : 0 < d) (hl : 0 < lam) (hr : 0 < R)
    (hlow : lam * N ≤ R)
    (htrial : ∀ r : ℝ, 0 < r → r < d →
      ∃ interior wall : ℝ, interior ≤ R ∧ wall ≤ 0 ∧ U ≤ interior + N / r + wall) :
    U ≤ R + N / d ∧ U / R ≤ 1 + 1 / (d * lam) ∧
      (1 / (8 * lam) < d → U / R < 9) := by
  have he : U ≤ R + N / d := by
    have lim : Tendsto (fun r => R + N/r) (𝓝[<] d) (𝓝 (R + N/d)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div
        (tendsto_id.mono_left nhdsWithin_le_nhds) hd.ne')
    apply ge_of_tendsto lim
    filter_upwards [Ioo_mem_nhdsLT hd] with r h
    obtain ⟨i, w, hi, hw, ht⟩ := htrial r h.1 h.2
    linarith
  have hb : U / R ≤ 1 + 1 / (d * lam) := by
    rw [div_le_iff₀ hr]
    calc
      _ ≤ R + N / d := he
      _ ≤ R + (R / lam) / d := by gcongr; exact (le_div_iff₀ hl).mpr (by linarith)
      _ = _ := by field_simp
  refine ⟨he, hb, fun h => hb.trans_lt ?_⟩
  have hx := (div_lt_iff₀ (by positivity : 0 < 8 * lam)).mp h
  have hy : 1 / (d * lam) < 8 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  linarith

/-- Law 3.3(c). Bounded slit energy and diverging unslit energy of the
transition traces force unbounded spread. -/
theorem separating_traces {U R : ℕ → ℝ} {C : ℝ}
    (hp : ∀ n, 0 < R n) (hb : ∀ n, R n ≤ C) (hu : Tendsto U atTop atTop) :
    ¬BddAbove (Set.range fun n => U n / R n) := by
  rintro ⟨K, hk⟩
  obtain ⟨n, hn⟩ := (hu.eventually (eventually_gt_atTop (|K| * C))).exists
  have h : U n / R n ≤ K := hk ⟨n, rfl⟩
  exact (not_le_of_gt hn) (((div_le_iff₀ (hp n)).mp h).trans
    (mul_le_mul (le_abs_self K) (hb n) (hp n).le (abs_nonneg K)))

/-- Strict global tightening when positive inertia bounds the energy excess
by the factor 1/(1+b), and the comparison spread exceeds one. -/
theorem tightened_spread {ι : Type*} [Nonempty ι] {U R P : ι → ℝ}
    (hr : ∀ i, 0 < R i) {K b : ℝ} (hk : 1 < K) (hb : 0 < b)
    (hU : ∀ i, U i ≤ K * R i)
    (hp : ∀ i, P i - R i ≤ (U i - R i) / (1 + b)) :
    sSup (Set.range fun i => P i / R i) < K := by
  have hb' : 0 < 1 + b := by linarith
  refine lt_of_le_of_lt (spread_bound hr (K := 1 + (K - 1)/(1+b)) ?_) ?_
  · intro i
    have hi := (le_div_iff₀ hb').mp (hp i)
    rw [add_mul, one_mul, div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hb']
    linarith [hU i]
  · rw [← lt_sub_iff_add_lt', div_lt_iff₀ hb']
    nlinarith

section Schur

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [AddCommGroup H] [Module ℂ H]

theorem inverse_jump_unique {V : Submodule ℂ E} {J : E →ₗ[ℂ] H}
    {g : H → ℂ} {j k : H} (h : InverseJump V J g j) (h' : InverseJump V J g k) :
    j = k := by
  obtain ⟨x, hx, rfl, hx'⟩ := h
  obtain ⟨y, hy, rfl, hy'⟩ := h'
  have hd := V.sub_mem hx hy
  have he : ⟪x-y, x-y⟫_ℂ = 0 := by
    rw [inner_sub_right, hx' _ hd, hy' _ hd, sub_self]
  rw [sub_eq_zero.mp (inner_self_eq_zero.mp he)]

/-- Law 3.4. U and R are the unbaffled and rigid harmonic extensions
of one surface datum. The flux is tested on the entire jump range. -/
theorem rigid_schur (V : Submodule ℂ E) (J : E →ₗ[ℂ] H)
    (g : H → ℂ) (U R : E) {ρ : ℝ} (hρ : 0 < ρ) (hd : R - U ∈ V)
    (hr : ∀ w ∈ V, ⟪w, R⟫_ℂ = 0)
    (hg : ∀ w ∈ V, g (J w) = -⟪w, U⟫_ℂ)
    (hs : ∀ j, ∃ w ∈ V, J w = j) :
    InverseJump V J g (J (R-U)) ∧
    ρ * ‖U‖^2 - ρ * ‖R‖^2 = ρ * (g (J (R-U))).re ∧
    0 ≤ ρ * ‖U‖^2 - ρ * ‖R‖^2 ∧
    (ρ * ‖U‖^2 - ρ * ‖R‖^2 = 0 ↔ g = 0) := by
  have he (w : E) (hw : w ∈ V) : ⟪w, R-U⟫_ℂ = g (J w) := by
    rw [inner_sub_right, hr _ hw, hg _ hw, zero_sub]
  have hp : ‖U‖^2 = ‖R-U‖^2 + ‖R‖^2 := by
    have ho : ⟪R-U, -R⟫_ℂ = 0 := by rw [inner_neg_right, hr _ hd, neg_zero]
    have ht := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (R-U) (-R) ho
    rw [← sub_eq_add_neg, sub_right_comm, sub_self, zero_sub, norm_neg, norm_neg] at ht
    simpa only [sq] using ht
  have hv : (g (J (R-U))).re = ‖R-U‖^2 := by
    rw [← he _ hd, inner_self_eq_norm_sq_to_K]
    change ((‖R-U‖ : ℂ) ^ 2).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have de : ρ * ‖U‖^2 - ρ * ‖R‖^2 = ρ * ‖R-U‖^2 := by rw [hp]; ring
  refine ⟨⟨R-U, hd, rfl, he⟩, by rw [hv, de], by rw [de]; positivity, ?_⟩
  rw [de]
  constructor
  · intro h
    have hz : R-U = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp h).resolve_left hρ.ne'))
    funext j
    obtain ⟨w, hw, rfl⟩ := hs j
    rw [← he _ hw, hz, inner_zero_right]
    rfl
  · intro h
    rw [h] at hv
    rw [← hv]
    simp

end Schur

end Sloshing
