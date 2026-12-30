-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Herglotz
public import Sloshing.Transmission

@[expose] public section
noncomputable section
namespace Sloshing.BoundaryLaw

open MeasureTheory Filter Topology Master Transmission Herglotz
open scoped InnerProductSpace

/-! ## From general Herglotz data to both mass identities

The measure in the representation is in squared frequency. No
unsubtracted formula or prescribed spectral offset is assumed. -/

variable {E F H Z : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
  {μ : Measure ℝ} {M ρ g a b α : ℝ}
  {K : H →L[ℂ] H} {X : F →L[ℂ] H} {B : F →L[ℂ] E}
  {T : Z →L[ℂ] H} {v : F} {d : Z}

/-- The same physical boundary measure realizes both moments on the
whole common trace range. Only the driven jump needs a lift. -/
theorem moments (hB : Function.Injective B) (hk : compliance T = K) (hx : X v = T d)
    (hg : 0 < g) (hα : 0 < α)
    (h : Representation μ (physical M ρ g (scaled K X B α) (B v)) a b) :
    let ν := frequency μ
    Dissipation.Spectrum ν (axis K X B α M ρ g (B v)) (M - ρ * (‖v‖ ^ 2 + energy T d)) ∧
    Dark.Boundary ν (Dark.frequency M ρ g (scaled K X B α) (B v)) ∧ squared ν = μ ∧
    (∫ w, w⁻¹ ∂ν) = ρ * (‖v‖ ^ 2 + energy T d) ∧
    (∫ w, (w ^ 3)⁻¹ ∂ν) = ρ * ‖B v‖ ^ 2 / g := by
  have hp : K.IsPositive := hk ▸ compliance_pos T
  have hc : Continuation (physical M ρ g (scaled K X B α) (B v))
      (axis K X B α M ρ g (B v)) := by
    apply physical_continuation M ρ hg
    intro u hu
    have hsm := div_pos hu hα
    have hs := Complex.ofReal_mem_slitPlane.mpr hsm
    constructor
    · exact (surface_analytic K X B (resolvent_unit hp hs)
        (form_unit K X hp hs)).continuousAt.comp_of_eq
          (continuousAt_id.div_const (α : ℂ)) (Complex.ofReal_div _ _).symm
    · rw [scaled, ← Complex.ofReal_div]
      exact surface_pos K X B hp hB hsm
  have hl := (Complex.continuous_re.tendsto _).comp
    ((high_limit K X B hB hk hx M ρ hg hα).comp Real.tendsto_sqrt_atTop)
  rw [Complex.ofReal_re] at hl
  obtain ⟨sp,bd,eq⟩ := h.of_continuation hc (physical_matches _ _ _ _ _) hl
    (slope K X B α M ρ g (B v)).endpoint
  exact ⟨sp,bd,eq,sum_rules K X B hB hk hx hg hα sp⟩

/-- The represented measures at different resistance scales can be
unrelated a priori. The weak limit follows from the operator family. -/
theorem migration (hB : Function.Injective B) (hk : compliance T = K) (hx : X v = T d)
    {σ : Measure ℝ} (hm : ScalarMeasure K (X v) σ) (hρ : 0 ≤ ρ) (hg : 0 < g)
    {P : ℝ → Measure ℝ}
    (h : ∀ α : ℝ, 0 < α → ∃ a b, Representation (P α)
      (physical M ρ g (scaled K X B α) (B v)) a b) :
    let Q := Dissipation.profile (ρ * ‖v‖ ^ 2) (Response.rates ρ σ)
    Q.real (Set.Ioi 0) = ρ * energy T d ∧
    ∀ f : ℝ → ℝ, Continuous f → ∀ c : ℝ, (∀ x, |f x| ≤ c) →
      Tendsto (fun α => ∫ x, f x ∂Dissipation.rescale (frequency (P α)) α)
        atTop (𝓝 (∫ x, f x ∂Q)) := by
  refine Transmission.darcy K X B (M := M) (N := fun α => frequency (P α)) hB hk hx hm hρ hg ?_
  intro α hα
  obtain ⟨a,b,ha⟩ := h α hα
  exact ⟨_, (moments hB hk hx hg hα ha).1⟩

end Sloshing.BoundaryLaw
