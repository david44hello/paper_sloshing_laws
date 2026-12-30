-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Mechanical
public import Sloshing.Kinetic

@[expose] public section
noncomputable section
namespace Sloshing.Completeness

open Sloshing.Infinite Vehicle Mechanical Matrix Filter

/-! ## Spectral realization of the sheared vehicle problem

Write x for the ordered fixed squared frequencies. Kinetic gives
the compact shifted inverse and its spectral resolution. We state the
result with the same types of modes and mass as the mechanical laws. -/

theorem basis {I : Type} [Fintype I] [DecidableEq I] {A R : Square I}
    {b : ℕ → I → ℝ} {x : ℕ → ℝ} (ha : A.PosDef) (hr : R.PosSemidef) (hb : RowsSq b)
    (hx : ∀ i, 0 < x i) (ho : Monotone x) (hu : Tendsto x atTop atTop) :
    ∃ s : Mechanical.Basis A R b x, ∀ p : State I, Sq p.2 →
      HasSum (fun n => massPair A b p (s.modes n) ^ 2) (massPair A b p p) := by
  obtain ⟨s, h⟩ := Kinetic.spectral_basis_full ha hr hb hx ho hu
  refine ⟨⟨s.value, s.sorted, fun n => (s.e n).val, s.mode, ?_, ?_⟩, h⟩
  · exact s.ortho
  · exact fun p hp _ => h p hp

theorem restored {A : Square Six} {K : Square Three} {b d : ℕ → Six → ℝ}
    {x : ℕ → ℝ} {g : ℝ} (_hg : 0 < g)
    (ha : A.PosDef) (hk : K.PosDef) (hb : RowsSq b) (hd : RowsSq d)
    (hx : ∀ i, 0 < x i) (ho : Monotone x) (hu : Tendsto x atTop atTop) :
    Nonempty (Mechanical.Basis A (restoring K) (corrected x g b d) x) := by
  obtain ⟨s, _⟩ := basis ha (Galerkin.restoring_nonneg hk) (corrected_sq hb hd hx ho g) hx ho hu
  exact ⟨s⟩

end Sloshing.Completeness
