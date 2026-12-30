-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Sloshing.Modal
public import Sloshing.Vehicle

public import Sloshing.Definitions

@[expose] public section
noncomputable section
namespace Sloshing.Active

/-! # From the two Law 1 series to the scalar vehicle in Law 4.1

The original modes count multiplicity. We group both series by Steklov rate
before discarding zero-mass levels. Each remaining level gives one positive
coupling and one squared frequency. Only the infinite vehicle construction
needs growth of the rates.
-/

open Filter Sloshing.Modal
open scoped Real

variable {D : Modes} {ι : Type*} [LinearOrder ι] {r : ι → ℝ}

/-- Any increasing list of active rates is a subsequence of the original spectrum. -/
private theorem representatives (hs : StrictMono r) (h : ∀ i, r i ∈ levels D) :
    ∃ n : ι → ℕ, StrictMono n ∧ ∀ i, D.rate (n i) = r i := by
  choose n _ hn using fun i => (D.block_pos _).mp (h i)
  refine ⟨n, fun i j hij => D.ordered.reflect_lt ?_, hn⟩
  rw [hn, hn]
  exact hs hij

private theorem ofIso (e : ι ≃o levels D) : ∃ r : ι → ℝ, Enumerates D r := by
  refine ⟨fun i => (e i).val, fun _ _ h => e.strictMono h, ?_⟩
  ext a
  constructor
  · rintro ⟨i, rfl⟩
    exact (e i).property
  · intro ha
    exact ⟨e.symm ⟨a, ha⟩, by simp⟩

/-- The finite list has at least one entry, even if the first modes are silent. -/
theorem enumerate_finite (h : (levels D).Finite) :
    ∃ N : ℕ, 0 < N ∧ ∃ r : Fin N → ℝ, Enumerates D r := by
  let := h.fintype
  have : Nonempty (levels D) := ⟨⟨D.first, (D.block_pos _).mpr D.first_active⟩⟩
  exact ⟨Fintype.card (levels D), Fintype.card_pos, ofIso (monoEquivOfFin _ rfl)⟩

/-- Choosing one index per active rate embeds their order into the naturals. -/
theorem enumerate_infinite (h : (levels D).Infinite) :
    ∃ r : ℕ → ℝ, Enumerates D r := by
  have := Set.infinite_coe_iff.mpr h
  obtain ⟨n, hn, _⟩ := representatives (D := D) (r := fun a : levels D => a.val)
    (fun _ _ hab => hab) (fun a => a.property)
  have := Set.infinite_coe_iff.mpr (Set.infinite_range_of_injective hn.injective)
  exact ofIso ((Nat.Subtype.orderIsoOfNat _).trans (hn.orderIso n).symm)

variable {dry total impulse ρ moment g : ℝ}

/-- Both moments and both denominators in the scalar product and sum rules
are strictly positive, including when the dry mass is zero. -/
theorem scalar_pos (hg : 0 < g) (hd : 0 ≤ dry) (hp : 0 < impulse)
    (hm : HasSum D.mass (total - impulse))
    (hf : HasSum (fun n => D.mass n / D.rate n) (ρ * moment)) :
    0 < total - impulse ∧ 0 < ρ * moment / g ∧
    0 < dry + impulse ∧ 0 < g * (dry + total) := by
  obtain ⟨n, hn⟩ := D.excited
  have hM := hn.trans_le (le_hasSum hm n fun i _ => D.nn i)
  have hF := (D.weight_pos n hn).trans_le (le_hasSum hf n fun i _ => D.weight_nn i)
  exact ⟨hM, div_pos hF hg, add_pos_of_nonneg_of_pos hd hp,
    mul_pos hg (add_pos_of_nonneg_of_pos hd (hp.trans (sub_pos.mp hM)))⟩

namespace Enumerates

section General

variable (e : Enumerates D r)

include e

theorem block_pos (i : ι) : 0 < D.block (r i) := by
  change r i ∈ levels D
  rw [← e.range_eq]
  exact Set.mem_range_self i

theorem rate_pos (i : ι) : 0 < r i := by
  obtain ⟨n, _, hn⟩ := (D.block_pos _).mp (e.block_pos i)
  exact (D.positive n).trans_eq hn

theorem freqSq_pos (hg : 0 < g) (i : ι) : 0 < freqSq g r i :=
  mul_pos hg (e.rate_pos i)

theorem freqSq_strict (hg : 0 < g) : StrictMono (freqSq g r) :=
  fun _ _ h => mul_lt_mul_of_pos_left (e.strict h) hg

theorem coupling_pos (i : ι) : 0 < coupling D r i () :=
  Real.sqrt_pos.mpr (e.block_pos i)

theorem coupling_mul (i : ι) : coupling D r i () * coupling D r i () = D.block (r i) :=
  Real.mul_self_sqrt (e.block_pos i).le

/-- Outside the list even a repeated rate has zero total mass. -/
theorem silent {a : ℝ} (ha : a ∉ Set.range r) : D.block a = 0 := by
  rw [e.range_eq] at ha
  refine le_antisymm (not_lt.mp ha) ((D.sum_part a).nonneg fun n => ?_)
  unfold Modes.part
  split <;> first | exact D.nn n | exact le_rfl

/-- Regroup a summable series whose multiplier is constant at each rate.
The inner sum is over the full fiber, including any zero terms. The values
of the multiplier off the positive spectrum are immaterial. -/
theorem regroup (w : ℝ → ℝ) {s : ℝ}
    (h : HasSum (fun n => w (D.rate n) * D.mass n) s) :
    HasSum (fun i => w (r i) * D.block (r i)) s := by
  have grouped : HasSum (fun a => w a * D.block a) s := by
    refine (h.tsum_fiberwise D.rate).congr_fun fun a => ?_
    rw [tsum_subtype _ (fun n => w (D.rate n) * D.mass n),
      ← ((D.sum_part a).mul_left (w a)).tsum_eq]
    apply tsum_congr
    intro n
    by_cases hn : D.rate n = a <;> simp [Set.indicator, Modes.part, hn]
  exact (e.strict.injective.hasSum_iff (f := fun a => w a * D.block a)
    (fun _ ha => by rw [e.silent ha, mul_zero])).mpr grouped

/-- Both Law 1 sums on the distinct active levels, still in Steklov units. -/
theorem block_sums {m f : ℝ} (hm : HasSum D.mass m)
    (hf : HasSum (fun n => D.mass n / D.rate n) f) :
    HasSum (fun i => D.block (r i)) m ∧ HasSum (fun i => D.block (r i) / r i) f := by
  constructor
  · simpa using e.regroup (fun _ => 1) (s := m) (by simpa using hm)
  · simp only [← inv_mul_eq_div] at hf ⊢
    exact e.regroup (fun a => a⁻¹) hf

/-- The two scalar vehicle moments. The inverse squared frequency
contributes exactly one factor of inverse gravity. -/
theorem moments (hg : 0 < g) (hm : HasSum D.mass (total - impulse))
    (hf : HasSum (fun n => D.mass n / D.rate n) (ρ * moment)) :
    HasSum (fun i => coupling D r i () * coupling D r i ()) (total - impulse) ∧
    HasSum (fun i => (freqSq g r i)⁻¹ * (coupling D r i () * coupling D r i ()))
      (ρ * moment / g) := by
  obtain ⟨m, f⟩ := e.block_sums hm hf
  refine ⟨m.congr_fun e.coupling_mul, (f.div_const g).congr_fun fun i => ?_⟩
  have hr := e.rate_pos i
  rw [e.coupling_mul, freqSq]
  field_simp

/-- The same moments in finite matrix notation. -/
theorem finite_moments [Fintype ι] (hg : 0 < g) (hm : HasSum D.mass (total - impulse))
    (hf : HasSum (fun n => D.mass n / D.rate n) (ρ * moment)) :
    let C := Matrix.of (coupling D r)
    let a := freqSq g r
    (∑ i, C i () * C i ()) = total - impulse ∧
    (∑ i, (a i)⁻¹ * (C i () * C i ())) = ρ * moment / g := by
  obtain ⟨m, f⟩ := e.moments hg hm hf
  exact ⟨(hasSum_fintype _).unique m, (hasSum_fintype _).unique f⟩

/-- Specialization to the weak Steklov system of Law 1. Specifying the
two data fields of the modal witness suffices. Neither series is an input. -/
theorem steklov_moments {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : E →L[ℝ] H}
    (S : Steklov T) {X : E} {V : ℝ} (hV : ‖X‖ ^ 2 = V)
    (hr : D.rate = S.rate) (hm : D.mass = S.modalMass X ρ) (hg : 0 < g) :
    HasSum (fun i => coupling D r i () * coupling D r i ())
      (ρ * V - ρ * ‖T.ker.starProjection X‖ ^ 2) ∧
    HasSum (fun i => (freqSq g r i)⁻¹ * (coupling D r i () * coupling D r i ()))
      (ρ * ‖T X‖ ^ 2 / g) := by
  apply e.moments hg
  · rw [hm, ← hV, energy_split T X, mul_add, add_sub_cancel_right]
    exact S.mass_sum X ρ
  · rw [hr, hm]
    exact S.compliance_sum X ρ

end General

/-- The finite spectral theorem supplies the coupled modes. For the given
positive gravity, the remaining hypotheses of the finite scalar law are
returned in argument order. Dry mass may vanish. -/
theorem finite_inputs {N : ℕ} {r : Fin N → ℝ} (e : Enumerates D r)
    (hg : 0 < g) (hd : 0 ≤ dry) (hp : 0 < impulse)
    (hm : HasSum D.mass (total - impulse))
    (hf : HasSum (fun n => D.mass n / D.rate n) (ρ * moment)) :
    let C := Matrix.of (coupling D r)
    let a := freqSq g r
    ∃ y : Fin N → ℝ, Vehicle.Modes (Vehicle.scalar (dry + impulse)) 0 C a 0 y ∧
      (∀ i, 0 < a i) ∧ StrictMono a ∧ (∀ i, C i () ≠ 0) ∧
      Monotone y ∧ (∀ i, 0 ≤ y i) ∧
      (∑ i, C i () * C i ()) = total - impulse ∧
      (∑ i, (a i)⁻¹ * (C i () * C i ())) = ρ * moment / g ∧
      0 < dry + impulse := by
  intro C a
  obtain ⟨_, _, hn, _⟩ := scalar_pos hg hd hp hm hf
  obtain ⟨y, h, hy, hy₀⟩ := Vehicle.scalar_modes hn (e.freqSq_pos hg) C
  obtain ⟨m, f⟩ := e.finite_moments hg hm hf
  exact ⟨y, h, e.freqSq_pos hg, e.freqSq_strict hg, fun i => (e.coupling_pos i).ne',
    hy, hy₀, m, f, hn⟩

variable {r : ℕ → ℝ} (e : Enumerates D r)

include e

/-- Growth passes from the spectrum with multiplicity to the active list. -/
theorem freqSq_tendsto (hg : 0 < g) (hu : Tendsto D.rate atTop atTop) :
    Tendsto (freqSq g r) atTop atTop := by
  obtain ⟨n, hn, he⟩ := representatives (D := D) e.strict e.block_pos
  have hr : Tendsto r atTop atTop := by
    simpa only [Function.comp_def, he] using hu.comp hn.tendsto_atTop
  exact Tendsto.const_mul_atTop hg hr

/-- Interlacing makes all coupled frequencies positive and keeps every
denominator of the secular equation away from zero at each root. -/
theorem regular (hg : 0 < g) {z : ℕ → ℝ}
    (hz : ∀ i, freqSq g r i < z i ∧ z i < freqSq g r (i + 1)) :
    (∀ k, 0 < z k) ∧ ∀ i k, freqSq g r i - z k ≠ 0 := by
  refine ⟨fun k => (e.freqSq_pos hg k).trans (hz k).1, fun i k => sub_ne_zero.mpr ?_⟩
  have hs := (e.freqSq_strict hg).monotone
  rcases le_or_gt i k with h | h
  · exact ((hs h).trans_lt (hz k).1).ne
  · exact ((hz k).2.trans_le (hs h)).ne'

/-- Infinite scalar law with only ungrouped modal data. Each multiplier
xᵢ / (xᵢ - zₖ) acts on the mass of the entire active eigenspace. -/
theorem law41exists (hg : 0 < g) (hd : 0 ≤ dry) (hp : 0 < impulse)
    (hu : Tendsto D.rate atTop atTop) (hm : HasSum D.mass (total - impulse))
    (hf : HasSum (fun n => D.mass n / D.rate n) (ρ * moment)) :
    let x := freqSq g r
    ∃ z : ℕ → ℝ, (∀ k, HasSum (fun i => x i / (x i - z k) * D.block (r i))
      (-(dry + impulse))) ∧
      (∀ i, x i < z i ∧ z i < x (i + 1)) ∧
      HasProd (fun i => z i / x i) ((dry + total) / (dry + impulse)) ∧
      HasSum (fun i => (x i)⁻¹ - (z i)⁻¹) (ρ * moment / (g * (dry + total))) := by
  obtain ⟨m, f⟩ := e.moments hg hm hf
  obtain ⟨_, _, hn, _⟩ := scalar_pos hg hd hp hm hf
  obtain ⟨z, hz, h⟩ := Vehicle.law41exists (b := coupling D r) (e.freqSq_pos hg)
    (e.freqSq_strict hg) (e.freqSq_tendsto hg hu) (fun i => (e.coupling_pos i).ne')
    m f hn
  refine ⟨z, fun k => ?_, h⟩
  simpa only [e.coupling_mul] using hz k

end Enumerates
end Sloshing.Active
