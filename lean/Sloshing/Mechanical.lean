-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Infinite

public import Sloshing.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Sloshing

namespace Mechanical
open Vehicle Sloshing.Infinite Filter Matrix

def Basis.toSpectrum {I : Type} [Fintype I] [DecidableEq I] {A R : Square I}
    {b : ℕ → I → ℝ} {x : ℕ → ℝ} (h : Basis A R b x) (hb : RowsSq b) :
    SpectralBasis A R hb x where
  value := h.value
  sorted := h.order
  e n := ⟨h.modes n, (h.strong n).1.form⟩
  mode := h.strong
  ortho := h.orthogonal
  parseval p := h.complete p.val p.property.1 p.property.2

variable {x : ℕ → ℝ}

/-- Law 4.2 for the spectral sequence of the full three-coordinate
pencil, including the three cyclic zeros. -/
theorem cyclic {dry impulse zhuk surface : Square Three} {ρ g : ℝ}
    {b : ℕ → Three → ℝ} (_hg : 0 < g) (_hρ : 0 < ρ)
    (s : Basis (dry + impulse) 0 b x) (ha : (dry + impulse).PosDef)
    (hx : ∀ i, 0 < x i) (ho : Monotone x) (hu : Tendsto x atTop atTop)
    (hm : Moments (dry + impulse) (dry + zhuk) ((ρ / g) • surface) b x) :
    (∀ j : Three, s.value j = 0) ∧ (∀ i, x i ≤ s.value (3+i)) ∧
    HasProd (fun i => s.value (3+i) / x i) ((dry + zhuk).det / (dry + impulse).det) ∧
    HasSum (fun i => (x i)⁻¹ - (s.value (3+i))⁻¹) (ρ / g * ((dry + zhuk)⁻¹ * surface).trace) := by
  have hb : RowsSq b := fun j => by simpa [Sq, sq] using (hm.total j j).summable
  exact cyclic_laws _hg (s.toSpectrum hb) ha hx ho hu hm

/-- Law 4.3 in the original variables. The correction of the stiffness
is a prescribed Gram identity. The spectral basis is for the sheared
system. No limiting spectral sequences of finite truncations are inputs. -/
theorem restored {dry impulse D : Square Six} {K zhuk : Square Three}
    {b d : ℕ → Six → ℝ} {g : ℝ} (_hg : 0 < g)
    (hb : RowsSq b) (hd : RowsSq d)
    (hx : ∀ i, 0 < x i) (ho : Monotone x) (hu : Tendsto x atTop atTop)
    (ha : (dry + impulse).PosDef) (hk : K.PosDef)
    (hs : Static D (restoring K) x g d) (hc : ∀ i (j : Three), d i (.inl j) = 0)
    (hm : ∀ i j : Three, HasSum (fun k => b k (.inl i) * b k (.inl j))
      (zhuk i j - cyclicBlock impulse i j))
    (s : Basis (dry + impulse) (restoring K) (corrected x g b d) x) :
    (∀ p, Original (dry + impulse) D b d x g 0 p ↔ ∃ q : Three → ℝ, p = (Sum.elim q 0, 0)) ∧
    (∀ z, (∃ p ≠ 0, Original (dry + impulse) D b d x g z p) ↔ ∃ i, s.value i = z) ∧
    (∀ j : Three, s.value j = 0) ∧ (∀ i, 0 < s.value (3+i)) ∧
    Tendsto s.value atTop atTop ∧ (∀ i, x i ≤ s.value (6+i)) ∧
    ∃ p, HasProd (fun i => s.value (6+i) / x i) p ∧
      (∏ j : Three, s.value (3+j.val)) * p =
        (cyclicBlock dry + zhuk).det * K.det / (dry + impulse).det := by
  let S := s.toSpectrum (corrected_sq hb hd hx ho g)
  refine ⟨original_zero hb hd hx ho hk hs hc, original_spectrum hb hd hx ho ha hk hs S, ?_⟩
  apply restored_laws (zhuk := zhuk) S ha hk hx ho hu
  intro i j
  simpa only [corrected_cyclic hc] using hm i j

end Mechanical

end Sloshing
