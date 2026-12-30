-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Sloshing

/-! # The change of variables in the six-coordinate problem

Here β is the surface displacement coefficient. For a fixed complex vehicle
displacement Q, b and d are the two modal couplings evaluated on Q. -/

namespace Shear
open scoped ComplexConjugate

variable {ω : ℕ → ℝ} {g : ℝ} {b d β : ℕ → ℂ}

private theorem weight {x : ℝ} (z : ℂ) : ‖(x : ℂ) * z‖ ^ 2 = x ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem energy_add (hb : FiniteEnergy ω β) (hd : FiniteEnergy ω d) :
    FiniteEnergy ω (fun n => β n + d n) := by
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _
    ((hb.add hd).mul_left 2)
  intro i
  have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (β i) (d i)) 2
  have hp : ‖β i + d i‖^2 ≤ 2 * (‖β i‖^2 + ‖d i‖^2) := by
    nlinarith [sq_nonneg (‖β i‖ - ‖d i‖)]
  linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg (ω i))]

theorem shift_energy (hw : ∀ n, 0 < ω n)
    (hd : Summable fun n => g^2 / (ω n)^2 * ‖d n‖^2) :
    FiniteEnergy ω (shift ω g d) := by
  refine hd.congr fun n => ?_
  rw [shift, weight]
  have h := hw n
  field_simp

/-- The shear is reversible in the energy domain. -/
theorem energy_iff (hw : ∀ n, 0 < ω n)
    (hd : Summable fun n => g^2 / (ω n)^2 * ‖d n‖^2) :
    FiniteEnergy ω (fun n => β n + shift ω g d n) ↔ FiniteEnergy ω β := by
  have hs := shift_energy hw hd
  refine ⟨fun h => ?_, fun h => energy_add h hs⟩
  have hn : FiniteEnergy ω (fun n => -shift ω g d n) := by
    simpa only [FiniteEnergy, norm_neg] using hs
  simpa only [add_neg_cancel_right] using energy_add h hn

theorem kinetic (hw : ∀ n, 0 < ω n) (g : ℝ) (b d β : ℕ → ℂ) (n : ℕ) :
    β n + b n = (β n + shift ω g d n) + coupling ω g b d n / (ω n : ℂ) := by
  have hn : (ω n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw n).ne'
  unfold shift coupling
  push_cast
  field_simp
  ring

/-- The correction in the restoring form is exactly the weighted squared
norm of the vertical coupling. -/
theorem completion {w g : ℝ} (hw : 0 < w) (y z : ℂ) :
    w ^ 2 * ‖y + ((g / w^2 : ℝ) : ℂ) * z‖ ^ 2 =
      w ^ 2 * ‖y‖ ^ 2 + 2*g * (y * conj z).re + g ^ 2 / w ^ 2 * ‖z‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  field_simp
  ring

/-- Completion of the gravitational energy on the full form domain.
The static correction I is supplied by the surface Parseval identity. -/
theorem potential (hw : ∀ n, 0 < ω n) (hb : FiniteEnergy ω β)
    {I : ℝ} (hd : HasSum (fun n => g^2 / (ω n)^2 * ‖d n‖^2) I) (dry : ℝ) :
    Summable (fun n => 2*g * (β n * conj (d n)).re) ∧
    dry + (∑' n, ω n^2 * ‖β n‖^2) + (∑' n, 2*g * (β n * conj (d n)).re) =
      (dry-I) + ∑' n, ω n^2 * ‖β n + shift ω g d n‖^2 := by
  have hs := (energy_iff (β := β) hw hd.summable).mpr hb
  unfold FiniteEnergy at hb hs
  have hx := (hs.hasSum.sub hb.hasSum).sub hd
  have hc : HasSum (fun n => 2*g * (β n * conj (d n)).re)
      (((∑' n, ω n^2 * ‖β n + shift ω g d n‖^2) -
        (∑' n, ω n^2 * ‖β n‖^2)) - I) := by
    refine hx.congr_fun (fun n => ?_)
    simp only [shift, completion (hw n)]
    ring
  exact ⟨hc.summable, by rw [hc.tsum_eq]; ring⟩

theorem domain_iff (g : ℝ) (hw : ∀ n, 0 < ω n)
    (hd : Summable fun n => ‖d n‖^2) :
    Domain ω (fun n => β n + shift ω g d n) ↔ Domain ω β := by
  have hs : FiniteEnergy (fun n => ω n^2) (shift ω g d) := by
    refine (hd.mul_left (g^2)).congr fun n => ?_
    rw [shift, weight]
    have := hw n
    field_simp
  constructor
  · intro h
    have hn : FiniteEnergy (fun n => ω n^2) (fun n => -shift ω g d n) := by
      simpa only [FiniteEnergy, norm_neg] using hs
    have hb : FiniteEnergy (fun n => ω n^2) (fun n => β n + shift ω g d n) := h
    simpa only [FiniteEnergy, Domain, add_neg_cancel_right] using energy_add hb hn
  · exact fun h => energy_add (ω := fun n => ω n^2) h hs

theorem weighted_summable {l : ℝ} (hl : 0 < l) (hw : ∀ n, l ≤ ω n)
    (g : ℝ) (hd : Summable fun n => ‖d n‖^2) :
    Summable (fun n => g^2 / (ω n)^2 * ‖d n‖^2) := by
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _
    (hd.mul_left (g^2/l^2))
  intro n
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg g)
    (sq_pos_of_pos hl) (pow_le_pow_left₀ hl.le (hw n) 2)) (sq_nonneg _)

/-- The effective kinetic coupling is square summable on the normalized
coordinates, even when the unnormalised coefficient sequence is unbounded. -/
theorem effective {l : ℝ} (hl : 0 < l) (hw : ∀ n, l ≤ ω n)
    (g : ℝ) (hb : Summable fun n => ‖b n‖^2) (hd : Summable fun n => ‖d n‖^2) :
    Summable fun n => ‖coupling ω g b d n / (ω n : ℂ)‖^2 := by
  have hw' : ∀ n, 0 < ω n := fun n => hl.trans_le (hw n)
  have hs := shift_energy hw' (weighted_summable hl hw g hd)
  unfold FiniteEnergy at hs
  have he := (Summable.of_nonneg_of_le (fun n => sq_nonneg ‖shift ω g d n‖)
    (fun n => show ‖shift ω g d n‖ ^ 2 ≤ (1/l^2)*(ω n ^ 2 * ‖shift ω g d n‖^2) from by
      rw [← mul_assoc, one_div, ← div_eq_inv_mul]
      exact le_mul_of_one_le_left (sq_nonneg _) ((one_le_div (sq_pos_of_pos hl)).mpr
        (pow_le_pow_left₀ hl.le (hw n) 2))) (hs.mul_left (1/l^2)))
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ ((hb.add he).mul_left 2)
  intro n
  have h := kinetic hw' g b d 0 n
  simp only [Pi.zero_apply, zero_add] at h
  rw [eq_sub_iff_add_eq'.mpr h.symm]
  have hq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (b n) (shift ω g d n)) 2
  nlinarith [sq_nonneg (‖b n‖ - ‖shift ω g d n‖)]

end Shear

end Sloshing
