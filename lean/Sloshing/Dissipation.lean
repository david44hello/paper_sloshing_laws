-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Definitions

@[expose] public section

noncomputable section

namespace Sloshing.Dissipation

open MeasureTheory Filter Set Real
open scoped Topology ENNReal

/-! # Dissipation and spectral transport

All frequency measures live on the real line. Support on the open positive ray is
expressed almost everywhere, so integrals can include arbitrary atoms and the
unweighted measure need not be finite. The variable t denotes minus z.
-/

variable {ν : Measure ℝ} {F : ℝ → ℝ} {B M D : ℝ}

theorem StaticSlope.endpoint (h : StaticSlope F M D) :
    Tendsto F (𝓝[>] 0) (𝓝 M) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have H := (tendsto_const_nhds (x := M)).sub (ht.mul h)
  rw [zero_mul, sub_zero] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact show M - t * ((M - F t) / t) = F t by
    rw [mul_div_cancel₀ _ (ne_of_gt ht), sub_sub_cancel]

/-- Monotone convergence with a known finite limit of real integrals.
The conclusion includes integrability, independently of the convention for
undefined Bochner integrals. -/
theorem moment_of_limit (hp : ∀ᵐ w ∂ν, 0 < w) {a : ℝ → ℝ}
    (ha : ∀ᵐ w ∂ν, 0 ≤ a w) (ham : Measurable a)
    (hi : ∀ t : ℝ, 0 < t → Integrable (fun w => a w / (w ^ 2 + t)) ν)
    {L : ℝ} (hl : Tendsto (fun t => ∫ w, a w / (w ^ 2 + t) ∂ν) (𝓝[>] 0) (𝓝 L)) :
    Integrable (fun w => a w / w ^ 2) ν ∧ (∫ w, a w / w ^ 2 ∂ν) = L := by
  obtain ⟨t, ht, tp, tl⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0 : ℝ)
  let k (n : ℕ) (w : ℝ) := a w / (w ^ 2 + t n)
  have kn (n) : 0 ≤ᵐ[ν] k n := by
    filter_upwards [ha] with w hw
    exact div_nonneg hw (add_nonneg (sq_nonneg w) (tp n).le)
  have ki (n) : Integrable (k n) ν := hi _ (tp n)
  have hl' : Tendsto (fun n => ∫ w, k n w ∂ν) atTop (𝓝 L) := hl.comp tl
  have hL : 0 ≤ L := le_of_tendsto_of_tendsto tendsto_const_nhds hl'
    (Eventually.of_forall fun n => integral_nonneg_of_ae (kn n))
  have h1 : Tendsto (fun n => ∫⁻ w, ENNReal.ofReal (k n w) ∂ν)
      atTop (𝓝 (ENNReal.ofReal L)) := by
    refine (ENNReal.tendsto_ofReal hl').congr fun n => ?_
    exact ofReal_integral_eq_lintegral_ofReal (ki n) (kn n)
  have h2 : Tendsto (fun n => ∫⁻ w, ENNReal.ofReal (k n w) ∂ν)
      atTop (𝓝 (∫⁻ w, ENNReal.ofReal (a w / w ^ 2) ∂ν)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (ki n).aemeasurable.ennreal_ofReal) ?_ ?_
    · filter_upwards [ha] with w hw
      intro i j hij
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hw
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (tp j)) (add_le_add_right (ht.antitone hij) _))
    · filter_upwards [hp] with w hw
      have ht0 := tendsto_nhds_of_tendsto_nhdsWithin tl
      have hd := (tendsto_const_nhds (x := w ^ 2)).add ht0
      rw [add_zero] at hd
      exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div hd (by positivity))
  have hfin := tendsto_nhds_unique h2 h1
  have nn : 0 ≤ᵐ[ν] fun w => a w / w ^ 2 :=
    ha.mono fun w hw => div_nonneg hw (sq_nonneg w)
  have hm : AEStronglyMeasurable (fun w => a w / w ^ 2) ν :=
    (ham.div (measurable_id.pow_const 2)).aestronglyMeasurable
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal nn).mpr ?_⟩, ?_⟩
  · rw [hfin]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae nn hm, hfin, ENNReal.toReal_ofReal hL]

/-- First Kramers–Kronig sum rule, including finiteness. -/
theorem Spectrum.first (s : Spectrum ν F B) (h : StaticSlope F M D) :
    Integrable (fun w => w⁻¹) ν ∧ (∫ w, w⁻¹ ∂ν) = M - B := by
  have hlim := h.endpoint.sub (tendsto_const_nhds (x := B))
  have eq : (fun w : ℝ => w / w ^ 2) = fun w => w⁻¹ := by
    ext w
    by_cases hw : w = 0
    · simp [hw]
    · field_simp
  rw [← eq]
  refine moment_of_limit s.positive (s.positive.mono fun _ hw => hw.le)
    measurable_id s.finiteKernel (hlim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [s.formula t ht]

/-- The normalized Stieltjes transform is the negative-axis difference quotient. -/
theorem Spectrum.quotient_of_first (s : Spectrum ν F B)
    (h : Integrable (fun w => w⁻¹) ν ∧ (∫ w, w⁻¹ ∂ν) = M - B)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun w => w⁻¹ / (w ^ 2 + t)) ν ∧
    (∫ w, w⁻¹ / (w ^ 2 + t) ∂ν) = (M - F t) / t := by
  obtain ⟨hi, hv⟩ := h
  have eq : (fun w : ℝ => (w⁻¹ - w / (w ^ 2 + t)) / t) =ᵐ[ν]
      fun w => w⁻¹ / (w ^ 2 + t) := by
    filter_upwards [s.positive] with w hw
    have hd : 0 < w ^ 2 + t := by positivity
    field_simp
    ring
  refine ⟨((hi.sub (s.finiteKernel t ht)).div_const t).congr eq, ?_⟩
  rw [← integral_congr_ae eq, integral_div, integral_sub hi (s.finiteKernel t ht),
    hv, s.formula t ht]
  ring

theorem Spectrum.quotient (s : Spectrum ν F B) (h : StaticSlope F M D)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun w => w⁻¹ / (w ^ 2 + t)) ν ∧
    (∫ w, w⁻¹ / (w ^ 2 + t) ∂ν) = (M - F t) / t :=
  s.quotient_of_first (s.first h) ht

/-- Second Kramers–Kronig sum rule. No third inverse moment is assumed. -/
theorem Spectrum.third (s : Spectrum ν F B) (h : StaticSlope F M D) :
    Integrable (fun w => (w ^ 3)⁻¹) ν ∧ (∫ w, (w ^ 3)⁻¹ ∂ν) = D := by
  have eq : (fun w : ℝ => w⁻¹ / w ^ 2) = fun w => (w ^ 3)⁻¹ := by
    ext w
    rw [div_eq_mul_inv, ← mul_inv, ← pow_succ']
  rw [← eq]
  refine moment_of_limit (a := fun w => w⁻¹) s.positive
    (s.positive.mono fun _ hw => (inv_pos.mpr hw).le) (by fun_prop)
    (fun _ ht => (s.quotient h ht).1) (Tendsto.congr' ?_ h)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (s.quotient h ht).2.symm

/-- In the original squared-frequency representation a finite static endpoint
excludes an atom at zero, even before passing to the frequency measure. -/
theorem no_zero_atom {μ : Measure ℝ} (hp : ∀ᵐ x ∂μ, 0 ≤ x)
    (hi : ∀ t : ℝ, 0 < t → Integrable (fun x => (x + t)⁻¹) μ)
    (hl : Tendsto (fun t => ∫ x, (x + t)⁻¹ ∂μ) (𝓝[>] 0) (𝓝 M)) :
    μ {0} = 0 := by
  let f : ℝ → ℝ := ({0} : Set ℝ).indicator 1
  have hf : 0 ≤ᵐ[μ] f := ae_of_all _ fun x => by
    by_cases hx : x = 0 <;> simp [f, hx]
  have hb (t : ℝ) (ht : 0 < t) : f ≤ᵐ[μ] fun x => t * (x + t)⁻¹ := by
    filter_upwards [hp] with x hx
    by_cases h : x = 0
    · simp [f, h, ht.ne']
    · simp only [f, indicator_of_notMem (show x ∉ ({0} : Set ℝ) from h)]
      positivity
  have fi : Integrable f μ := by
    refine ((hi 1 one_pos).const_mul 1).mono' (aestronglyMeasurable_const.indicator (measurableSet_singleton 0)) ?_
    filter_upwards [hf, hb 1 one_pos] with x hx hy
    exact (Real.norm_of_nonneg hx).le.trans hy
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim := ht.mul hl
  rw [zero_mul] at hlim
  have hz : (∫ x, f x ∂μ) ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with t ht'
    rw [← integral_const_mul]
    exact integral_mono_ae fi ((hi t ht').const_mul t) (hb t ht')
  have h := (integral_eq_zero_iff_of_nonneg_ae hf fi).mp
    (le_antisymm hz (integral_nonneg_of_ae hf))
  have hn : ∀ᵐ x ∂μ, x ≠ (0 : ℝ) := by
    filter_upwards [h] with x hx
    rintro rfl
    simp [f] at hx
  simpa [ae_iff] using hn

/-- Comparing two screens with the same static slope. Strict activity is
expressed by the strict inequality between their inertial energies. -/
theorem compare_screens {ν' : Measure ℝ} {F' : ℝ → ℝ} {ρ a b : ℝ}
    (s : Spectrum ν F (M - ρ * a)) (s' : Spectrum ν' F' (M - ρ * b))
    (h : StaticSlope F M D) (h' : StaticSlope F' M D)
    (hρ : 0 < ρ) (hab : a < b) :
    (∫ w, w⁻¹ ∂ν) < (∫ w, w⁻¹ ∂ν') ∧
    (∫ w, (w ^ 3)⁻¹ ∂ν) = ∫ w, (w ^ 3)⁻¹ ∂ν' := by
  rw [(s.first h).2, (s'.first h').2, (s.third h).2, (s'.third h').2]
  exact ⟨by simpa using mul_lt_mul_of_pos_left hab hρ, rfl⟩

/-! ## Dark modes -/

theorem darkMass_pos_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ lam : ℝ} (hρ : 0 < ρ) (hl : 0 < lam)
    (U : Submodule ℂ H) [U.HasOrthogonalProjection] (ψ : H) :
    0 < darkMass ρ lam U ψ ↔ U.starProjection ψ ≠ 0 := by
  rw [darkMass, mul_pos_iff_of_pos_left (mul_pos hρ hl), sq_pos_iff, norm_ne_zero_iff]

/-- Vanishing imaginary energy forces the jump to vanish almost everywhere. -/
theorem jump_zero {X : Type*} [MeasurableSpace X] {σ : Measure X} {p : X → ℝ}
    {J : X → ℂ} (hp : ∀ᵐ x ∂σ, 0 < p x)
    (hi : Integrable (fun x => p x * ‖J x‖ ^ 2) σ)
    (hz : (∫ x, p x * ‖J x‖ ^ 2 ∂σ) = 0) : J =ᵐ[σ] 0 := by
  have h := (integral_eq_zero_iff_of_nonneg_ae
    (hp.mono fun x hx => mul_nonneg hx.le (sq_nonneg _)) hi).mp hz
  filter_upwards [hp, h] with x hx he
  simpa [hx.ne'] using he

/-- The first inverse moment controls the boundary integral for each
strictly positive regularizing parameter. -/
theorem boundary_integrable {r ε : ℝ} (hε : 0 < ε)
    (h : Integrable (fun w : ℝ => w⁻¹) ν) :
    Integrable (boundaryKernel r ε) ν := by
  refine (h.norm.mul_const ε⁻¹).mono' (by unfold boundaryKernel; fun_prop) ?_
  filter_upwards with w
  unfold boundaryKernel
  rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ ε / ((w ^ 2 - r ^ 2) ^ 2 + ε ^ 2) by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hpos : 0 < (w ^ 2 - r ^ 2) ^ 2 + ε ^ 2 := by positivity
  field_simp
  nlinarith [sq_nonneg (w ^ 2 - r ^ 2)]

/-- A simple pole plus a regular remainder determines the actual singleton
mass. The argument also applies when the projected mass is zero. -/
theorem Spectrum.atom (s : Spectrum ν F B) (h : StaticSlope F M D)
    {r m : ℝ} (hr : 0 < r) {R : ℝ → ℝ} {b : ℝ}
    (hR : Tendsto R (𝓝[>] 0) (𝓝 b))
    (hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∫ w, boundaryKernel r ε w ∂ν) = m / ε + R ε) :
    ν {r} = ENNReal.ofReal (m * r) := by
  let k (ε w : ℝ) := ε * boundaryKernel r ε w
  let f := ({r} : Set ℝ).indicator (fun w : ℝ => w⁻¹)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hm : Tendsto (fun ε => ∫ w, k ε w ∂ν) (𝓝[>] 0) (𝓝 m) := by
    have t := (tendsto_const_nhds (x := m)).add (ht.mul hR)
    rw [zero_mul, add_zero] at t
    refine t.congr' ?_
    filter_upwards [hp, self_mem_nhdsWithin] with ε he he'
    unfold k
    rw [integral_const_mul, he, mul_add, mul_div_cancel₀ _ (ne_of_gt he')]
  have hl : Tendsto (fun ε => ∫ w, k ε w ∂ν) (𝓝[>] 0) (𝓝 (∫ w, f w ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun w => w⁻¹)
      (.of_forall fun ε => Measurable.aestronglyMeasurable ?_) ?_ (s.first h).1 ?_
    · unfold k boundaryKernel
      fun_prop
    · filter_upwards [self_mem_nhdsWithin] with ε he
      change 0 < ε at he
      filter_upwards [s.positive] with w hw
      have hd : 0 < (w ^ 2 - r ^ 2) ^ 2 + ε ^ 2 := by positivity
      unfold k boundaryKernel
      rw [Real.norm_of_nonneg (by positivity)]
      field_simp
      nlinarith [sq_nonneg (w ^ 2 - r ^ 2)]
    · filter_upwards [s.positive] with w hw
      by_cases hw' : w = r
      · subst w
        simp only [f, indicator_of_mem (mem_singleton r)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε he
        change 0 < ε at he
        simp only [k, boundaryKernel, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add]
        field_simp
      · have hd : (w ^ 2 - r ^ 2) ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by
          have hn : w ^ 2 - r ^ 2 ≠ 0 := by
            rcases lt_or_gt_of_ne hw' with hwr | hwr <;> nlinarith
          positivity
        have hc := ht.mul ((tendsto_const_nhds (x := w⁻¹)).mul
          (ht.div ((tendsto_const_nhds (x := (w ^ 2 - r ^ 2) ^ 2)).add (ht.pow 2)) hd))
        simpa [k, boundaryKernel, f, hw'] using hc
  have eq := tendsto_nhds_unique hm hl
  unfold f at eq
  rw [integral_indicator (measurableSet_singleton r), integral_singleton,
    smul_eq_mul] at eq
  have hf : ν {r} < ∞ := by
    refine lt_of_le_of_lt (measure_mono ?_) ((s.first h).1.measure_ge_lt_top (inv_pos.mpr hr))
    exact singleton_subset_iff.mpr le_rfl
  rw [eq, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one, measureReal_def,
    ENNReal.ofReal_toReal hf.ne]

variable {ι : Type*} [Countable ι] {r m : ι → ℝ} {loss : ℝ → ℝ}

/-- Absolute continuity off the exceptional frequencies and a regular
complement at each one give the full measure decomposition. -/
theorem Spectrum.dark_decomposition (s : Spectrum ν F B) (h : StaticSlope F M D)
    (hr : Function.Injective r) (hrp : ∀ i, 0 < r i)
    (poles : ∀ i, ∃ (R : ℝ → ℝ) (b : ℝ), Tendsto R (𝓝[>] 0) (𝓝 b) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∫ w, boundaryKernel (r i) ε w ∂ν) = m i / ε + R ε)
    (off : ν.restrict (range r)ᶜ = smooth loss) :
    ν = smooth loss + Measure.sum (fun i => ENNReal.ofReal (m i * r i) • Measure.dirac (r i)) := by
  have hdj : Pairwise (Function.onFun Disjoint (fun i => ({r i} : Set ℝ))) :=
    fun _ _ hij => disjoint_singleton.mpr (hr.ne hij)
  have hrange : ν.restrict (range r) =
      Measure.sum (fun i => ENNReal.ofReal (m i * r i) • Measure.dirac (r i)) := by
    rw [← iUnion_singleton_eq_range, Measure.restrict_iUnion hdj
      (fun i => measurableSet_singleton (r i))]
    congr 1
    ext1 i
    obtain ⟨_, _, hR, he⟩ := poles i
    rw [Measure.restrict_singleton, s.atom h (hrp i) hR he]
  rw [← off, ← hrange, add_comm, Measure.restrict_add_restrict_compl
    (countable_range r).measurableSet]

/-- Removing the countably many possible poles leaves the smooth density.
The resulting series converges even for infinitely many active dark spaces. -/
theorem deficit {f : ℝ → ℝ} (hi : Integrable f ν)
    (hr : Function.Injective r) (hm : ∀ i, 0 ≤ m i * r i)
    (atoms : ∀ i, ν {r i} = ENNReal.ofReal (m i * r i))
    (off : ν.restrict (range r)ᶜ = smooth loss)
    (hl : Measurable loss) (hn : ∀ w, 0 ≤ loss w) :
    IntegrableOn (fun w => f w * loss w) (Ioi 0) ∧
    HasSum (fun i => m i * r i * f (r i))
      ((∫ w, f w ∂ν) - 2 / π * ∫ w in Ioi 0, f w * loss w) := by
  let c : ℝ := 2 / π
  have hc : 0 < c := by unfold c; positivity
  let d := fun w => ENNReal.ofReal (c * loss w)
  have hd : Measurable d := by unfold d; fun_prop
  have hfin : ∀ᵐ w ∂volume.restrict (Ioi (0 : ℝ)), d w < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have eq : (fun w => (d w).toReal • f w) = fun w => c * (f w * loss w) := by
    ext w
    rw [smul_eq_mul, show (d w).toReal = c * loss w from
      ENNReal.toReal_ofReal (mul_nonneg hc.le (hn w))]
    ring
  have hi' : Integrable f (ν.restrict (range r)ᶜ) := hi.restrict
  rw [off] at hi'
  have hv := (integrable_withDensity_iff_integrable_smul' hd hfin).mp hi'
  rw [eq] at hv
  constructor
  · have h := hv.const_mul c⁻¹
    simpa only [IntegrableOn, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using h
  have hs : MeasurableSet (range r) := (countable_range r).measurableSet
  have hspl := integral_add_compl hs hi
  rw [off, smooth, integral_withDensity_eq_integral_toReal_smul hd hfin,
    eq, integral_const_mul] at hspl
  rw [← hspl, add_sub_cancel_right]
  have ht : Integrable f (ν.restrict (range r)) := hi.restrict
  have hdj : Pairwise (Function.onFun Disjoint (fun i => ({r i} : Set ℝ))) :=
    fun _ _ hij => disjoint_singleton.mpr (hr.ne hij)
  rw [← iUnion_singleton_eq_range, Measure.restrict_iUnion hdj
    (fun i => measurableSet_singleton (r i))] at ht ⊢
  have H := hasSum_integral_measure ht
  simpa only [integral_singleton, smul_eq_mul, measureReal_def, atoms,
    ENNReal.toReal_ofReal (hm _)] using H

/-- Both smooth sum rules with the physical dispersion relation rᵢ² = g λᵢ.
Each listed boundary term has the form m/ε plus a remainder with finite
right limit. The off-list measure is given by its density. The mass m may vanish. -/
theorem Spectrum.dark_deficit (s : Spectrum ν F B) (h : StaticSlope F M D)
    {g : ℝ} {lam : ι → ℝ} (disp : ∀ i, r i ^ 2 = g * lam i)
    (hr : Function.Injective r) (hrp : ∀ i, 0 < r i) (hm : ∀ i, 0 ≤ m i)
    (poles : ∀ i, ∃ (R : ℝ → ℝ) (b : ℝ), Tendsto R (𝓝[>] 0) (𝓝 b) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∫ w, boundaryKernel (r i) ε w ∂ν) = m i / ε + R ε)
    (off : ν.restrict (range r)ᶜ = smooth loss)
    (hl : Measurable loss) (hn : ∀ w, 0 ≤ loss w) :
    Summable m ∧ Summable (fun i => m i / (g * lam i)) ∧
    2 / π * (∫ w in Ioi 0, w⁻¹ * loss w) = M - B - ∑' i, m i ∧
    2 / π * (∫ w in Ioi 0, (w ^ 3)⁻¹ * loss w) = D - ∑' i, m i / (g * lam i) := by
  have atoms (i) : ν {r i} = ENNReal.ofReal (m i * r i) := by
    obtain ⟨_, _, hR, he⟩ := poles i
    exact s.atom h (hrp i) hR he
  have hm' i := mul_nonneg (hm i) (hrp i).le
  have h1 := (deficit (s.first h).1 hr hm' atoms off hl hn).2
  have h3 := (deficit (s.third h).1 hr hm' atoms off hl hn).2
  have eq1 : (fun i => m i * r i * (r i)⁻¹) = m := by
    ext i
    rw [mul_inv_cancel_right₀ (hrp i).ne']
  have eq3 : (fun i => m i * r i * (r i ^ 3)⁻¹) = fun i => m i / (g * lam i) := by
    ext i
    rw [← disp i]
    have hp := hrp i
    field_simp
  rw [eq1, (s.first h).2] at h1
  rw [eq3, (s.third h).2] at h3
  exact ⟨h1.summable, h3.summable, by rw [h1.tsum_eq, sub_sub_cancel],
    by rw [h3.tsum_eq, sub_sub_cancel]⟩

/-! ## Migration and tail bounds -/

/-- A useful consequence of the third inverse moment at the low end. -/
theorem Spectrum.low (s : Spectrum ν F B) (h : StaticSlope F M D)
    {c : ℝ} (hc : 0 < c) : (∫ w in Iic c, w⁻¹ ∂ν) ≤ c ^ 2 * D := by
  rw [← (s.third h).2, ← integral_const_mul, ← integral_indicator measurableSet_Iic]
  refine integral_mono_ae ((s.first h).1.indicator measurableSet_Iic)
    ((s.third h).1.const_mul _) ?_
  filter_upwards [s.positive] with w hw
  by_cases he : w ∈ Iic c
  · rw [indicator_of_mem he]
    field_simp
    exact pow_le_pow_left₀ hw.le he _
  · rw [indicator_of_notMem he]
    positivity

/-- Quantitative bound on the third moment above an arbitrary threshold. -/
theorem Spectrum.tail (s : Spectrum ν F B) (h : StaticSlope F M D)
    {c : ℝ} (hc : 0 < c) :
    (∫ w in Ici c, (w ^ 3)⁻¹ ∂ν) ≤ (c ^ 2)⁻¹ * (M - B) := by
  rw [← (s.first h).2, ← integral_const_mul, ← integral_indicator measurableSet_Ici]
  refine integral_mono_ae ((s.third h).1.indicator measurableSet_Ici)
    ((s.first h).1.const_mul _) ?_
  filter_upwards [s.positive] with w hw
  by_cases he : w ∈ Ici c
  · rw [indicator_of_mem he]
    field_simp
    exact pow_le_pow_left₀ hc.le he _
  · rw [indicator_of_notMem he]
    positivity

/-- The estimate holds uniformly in the screen parameter. -/
theorem migrating_tail {N : ℝ → Measure ℝ} {A : ℝ → ℝ → ℝ}
    (s : ∀ a, 0 < a → Spectrum (N a) (A a) B)
    (h : ∀ a, 0 < a → StaticSlope (A a) M D)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun a => ∫ w in Ici (c * a), (w ^ 3)⁻¹ ∂N a) atTop (𝓝 0) := by
  have hl : Tendsto (fun a : ℝ => ((c * a) ^ 2)⁻¹ * (M - B)) atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp
      (tendsto_id.const_mul_atTop hc)
    simpa [Function.comp_def] using ht.inv_tendsto_atTop.mul_const (M - B)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    exact integral_nonneg_of_ae ((ae_restrict_of_ae (s a ha).positive).mono
      fun w hw => by positivity)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    exact (s a ha).tail (h a ha) (mul_pos hc ha)

theorem Spectrum.rescale_integral (s : Spectrum ν F B)
    (a : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x, f x ∂rescale ν a) = ∫ w, w⁻¹ * f (w / a) ∂ν := by
  rw [rescale, integral_map (by fun_prop) hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [s.positive] with w hw
  rw [ENNReal.toReal_ofReal (inv_pos.mpr hw).le, smul_eq_mul]

theorem Spectrum.rescale_finite (s : Spectrum ν F B) (h : StaticSlope F M D) (a : ℝ) :
    IsFiniteMeasure (rescale ν a) := by
  have : IsFiniteMeasure (ν.withDensity (fun w => ENNReal.ofReal w⁻¹)) := by
    apply isFiniteMeasure_withDensity
    rw [← ofReal_integral_eq_lintegral_ofReal (s.first h).1
      (s.positive.mono fun _ hw => (inv_pos.mpr hw).le)]
    exact ENNReal.ofReal_ne_top
  unfold rescale
  infer_instance

theorem Spectrum.rescale_mass (s : Spectrum ν F B) (h : StaticSlope F M D) (a : ℝ) :
    (rescale ν a).real univ = M - B := by
  simpa [(s.first h).2] using s.rescale_integral a (f := fun _ => 1) measurable_const

theorem probe_mem (u x : ℝ) : probe u x ∈ Icc (0 : ℝ) 1 :=
  ⟨by unfold probe; positivity,
    div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg u)) (by positivity)⟩

theorem Spectrum.rescale_transform (s : Spectrum ν F B) {a u : ℝ}
    (ha : 0 < a) (hu : 0 < u) :
    (∫ x, probe u x ∂rescale ν a) = F ((a * u) ^ 2) - B := by
  rw [s.rescale_integral a (by unfold probe; fun_prop),
    s.formula _ (by positivity), add_sub_cancel_left]
  apply integral_congr_ae
  filter_upwards [s.positive] with w hw
  unfold probe
  have h1 : 0 < (w / a) ^ 2 + u ^ 2 := by positivity
  have h2 : 0 < w ^ 2 + (a * u) ^ 2 := by positivity
  field_simp

/-- Test at a fixed scale for the unrescaled problem. -/
theorem Spectrum.fixed_transform (s : Spectrum ν F B) (h : StaticSlope F M D)
    {t : ℝ} (ht : 0 < t) :
    (∫ x, (x ^ 2 + t)⁻¹ ∂rescale ν 1) = (M - F t) / t := by
  rw [s.rescale_integral 1 (by fun_prop)]
  simpa only [div_eq_mul_inv, inv_one, mul_one] using (s.quotient h ht).2

theorem lorentz_mass {τ : ℝ} (ht : 0 < τ) :
    (∫ x in Ioi (0 : ℝ), lorentz τ x) = 1 := by
  have eq : lorentz τ = fun x => (2 / π * τ⁻¹) * (1 + (τ⁻¹ * x) ^ 2)⁻¹ := by
    ext x
    unfold lorentz
    have hd : 0 < x ^ 2 + τ ^ 2 := by positivity
    have he : 0 < 1 + (τ⁻¹ * x) ^ 2 := by positivity
    field_simp
    ring
  rw [eq, integral_const_mul, integral_comp_mul_left_Ioi (fun x => (1 + x ^ 2)⁻¹)
    0 (inv_pos.mpr ht), mul_zero, integral_Ioi_inv_one_add_sq, arctan_zero,
    sub_zero, smul_eq_mul]
  have hπ := pi_pos
  field_simp

theorem lorentz_integrable {τ : ℝ} (ht : 0 < τ) :
    IntegrableOn (lorentz τ) (Ioi 0) := integrable_of_integral_eq_one (lorentz_mass ht)

/-- Partial fractions for unequal positive scales. -/
theorem lorentz_probe_ne {u τ : ℝ} (hu : 0 < u) (ht : 0 < τ) (hne : u ≠ τ) :
    (∫ x in Ioi (0 : ℝ), lorentz τ x * probe u x) = τ / (u + τ) := by
  have hd : u ^ 2 - τ ^ 2 ≠ 0 := by
    rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
  have eq : (fun x => lorentz τ x * probe u x) =
      fun x => (τ * u * lorentz u x - τ ^ 2 * lorentz τ x) / (u ^ 2 - τ ^ 2) := by
    ext x
    unfold lorentz probe
    have h1 : 0 < x ^ 2 + u ^ 2 := by positivity
    have h2 : 0 < x ^ 2 + τ ^ 2 := by positivity
    have hπ := pi_pos
    field_simp
    ring
  rw [eq, integral_div, integral_sub ((lorentz_integrable hu).const_mul _)
    ((lorentz_integrable ht).const_mul _), integral_const_mul, integral_const_mul,
    lorentz_mass ht, lorentz_mass hu]
  have hs : 0 < u + τ := by positivity
  field_simp
  ring

/-- The coincident-scale case follows by dominated convergence in the probe. -/
theorem lorentz_probe {u τ : ℝ} (hu : 0 < u) (ht : 0 < τ) :
    (∫ x in Ioi (0 : ℝ), lorentz τ x * probe u x) = τ / (u + τ) := by
  by_cases h : u = τ
  · subst u
    have hlim : Tendsto (fun v : ℝ => v) (𝓝[>] τ) (𝓝 τ) := nhdsWithin_le_nhds
    have h1 : Tendsto (fun v => ∫ x in Ioi (0 : ℝ), lorentz τ x * probe v x)
        (𝓝[>] τ) (𝓝 (∫ x in Ioi (0 : ℝ), lorentz τ x * probe τ x)) := by
      refine tendsto_integral_filter_of_dominated_convergence (lorentz τ)
        (.of_forall fun v => Measurable.aestronglyMeasurable ?_) ?_ (lorentz_integrable ht) ?_
      · unfold lorentz probe
        fun_prop
      · refine .of_forall fun v => ae_of_all _ fun x => ?_
        have hp : 0 ≤ lorentz τ x := by unfold lorentz; positivity
        rw [Real.norm_of_nonneg (mul_nonneg hp (probe_mem v x).1)]
        exact mul_le_of_le_one_right hp (probe_mem v x).2
      · exact ae_of_all _ fun x => tendsto_const_nhds.mul
          (tendsto_const_nhds.div (tendsto_const_nhds.add (hlim.pow 2)) (by positivity))
    refine tendsto_nhds_unique h1 ?_
    refine (tendsto_const_nhds.div (hlim.add (tendsto_const_nhds (x := τ)))
      (by positivity)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact (lorentz_probe_ne (ht.trans hv) ht (ne_of_gt hv)).symm
  exact lorentz_probe_ne hu ht h

section Mixture

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {R : ℝ}

/-- Fubini for a continuum of relaxation rates. No inverse moment of μ
is needed, even if the density is unbounded at the origin. -/
theorem mixture_integral (hp : ∀ᵐ τ ∂μ, 0 < τ) {f : ℝ → ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    Integrable f (mixture μ) ∧ (∫ x, f x ∂mixture μ) =
      ∫ τ, (∫ x in Ioi (0 : ℝ), lorentz τ x * f x) ∂μ := by
  let d := fun x => ENNReal.ofReal (∫ τ, lorentz τ x ∂μ)
  have hd : Measurable d := by
    have h : StronglyMeasurable (Function.uncurry (fun x τ => lorentz τ x)) := by
      apply Measurable.stronglyMeasurable
      unfold Function.uncurry lorentz
      fun_prop
    exact h.integral_prod_right.measurable.ennreal_ofReal
  have hfin : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), d x < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hd' (x) : (d x).toReal = ∫ τ, lorentz τ x ∂μ := by
    apply ENNReal.toReal_ofReal
    exact integral_nonneg_of_ae (hp.mono fun τ hτ => by unfold lorentz; positivity)
  let V := volume.restrict (Ioi (0 : ℝ))
  have hL : Integrable (Function.uncurry lorentz) (μ.prod V) := by
    refine (integrable_prod_iff (Measurable.aestronglyMeasurable ?_)).mpr ⟨?_, ?_⟩
    · unfold Function.uncurry lorentz
      fun_prop
    · exact hp.mono fun _ ht => lorentz_integrable ht
    · refine (integrable_const (1 : ℝ)).congr ?_
      filter_upwards [hp] with τ ht
      refine (lorentz_mass ht).symm.trans ?_
      apply integral_congr_ae
      exact ae_of_all _ fun x => (Real.norm_of_nonneg
        (show 0 ≤ lorentz τ x by unfold lorentz; positivity)).symm
  let K := fun τ x => lorentz τ x * f x
  have hk : Integrable (Function.uncurry K) (μ.prod V) := by
    refine hL.mono (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun p => ?_)
    · unfold Function.uncurry K lorentz
      fun_prop
    · simp only [Function.uncurry, K, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb _)
  have eq : (fun x => (d x).toReal • f x) = fun x => ∫ τ, K τ x ∂μ := by
    ext x
    rw [hd', smul_eq_mul, ← integral_mul_const]
  constructor
  · rw [mixture, integrable_withDensity_iff_integrable_smul' hd hfin, eq]
    exact hk.integral_prod_right
  · rw [mixture, integral_withDensity_eq_integral_toReal_smul hd hfin, eq]
    exact (integral_integral_swap hk).symm

theorem mixture_mass (hp : ∀ᵐ τ ∂μ, 0 < τ) :
    IsFiniteMeasure (mixture μ) ∧ (mixture μ).real univ = μ.real univ := by
  obtain ⟨hi, he⟩ := mixture_integral hp (f := fun _ => 1) measurable_const (by simp)
  refine ⟨(integrable_const_iff_isFiniteMeasure one_ne_zero).mp hi, ?_⟩
  have eq : (fun τ => ∫ x in Ioi (0 : ℝ), lorentz τ x * 1) =ᵐ[μ] fun _ => 1 := by
    filter_upwards [hp] with τ ht
    simpa using lorentz_mass ht
  rw [integral_congr_ae eq] at he
  simpa using he

theorem profile_mass (hR : 0 ≤ R) (hp : ∀ᵐ τ ∂μ, 0 < τ) :
    IsFiniteMeasure (profile R μ) ∧ (profile R μ).real univ = R + μ.real univ ∧
    (profile R μ).real (Ioi 0) = μ.real univ := by
  obtain ⟨hfin, he⟩ := mixture_mass hp
  have hd : IsFiniteMeasure (ENNReal.ofReal R • Measure.dirac (0 : ℝ)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hv : (mixture μ).real (Ioi 0) = (mixture μ).real univ := by
    simp only [mixture, measureReal_def]
    rw [withDensity_apply _ measurableSet_Ioi, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_restrict measurableSet_Ioi, inter_self, Measure.restrict_univ]
  unfold profile
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [measureReal_add_apply, he]
    simp [measureReal_def, ENNReal.toReal_ofReal hR]
  · rw [measureReal_add_apply, hv, he]
    simp [measureReal_def]

theorem profile_probe (R : ℝ) (hp : ∀ᵐ τ ∂μ, 0 < τ) {u : ℝ} (hu : 0 < u) :
    (∫ x, probe u x ∂profile R μ) = ∫ τ, τ / (u + τ) ∂μ := by
  obtain ⟨hi, he⟩ := mixture_integral hp (f := probe u) (by unfold probe; fun_prop)
    (fun x => (abs_of_nonneg (probe_mem u x).1).trans_le (probe_mem u x).2)
  rw [profile, integral_add_measure ((integrable_dirac (by simp)).smul_measure
    ENNReal.ofReal_ne_top) hi, integral_smul_measure, integral_dirac, he]
  simp only [show probe u 0 = 0 by simp [probe], smul_zero, zero_add]
  exact integral_congr_ae (hp.mono fun _ ht => lorentz_probe hu ht)

end Mixture

/-! ## From Stieltjes transforms to measures

Use y = 1/(1+x²) as a compact coordinate. Divided differences of the
resolvent approximate its powers uniformly. Multiplication by y removes
the constant term at infinity, so fixed-scale escape of mass is allowed.
-/

section Convergence

variable {P : ℝ → Measure ℝ} {Q : Measure ℝ}

/-- A test function whose integrals converge and which is integrable against
every finite measure. -/
structure TestLimit (P : ℝ → Measure ℝ) (Q : Measure ℝ) (f : ℝ → ℝ) : Prop where
  integ : ∀ μ : Measure ℝ, IsFiniteMeasure μ → Integrable f μ
  lim : Tendsto (fun a => ∫ x, f x ∂P a) atTop (𝓝 (∫ x, f x ∂Q))

/-- Bounded mass and convergence only on the negative real axis suffice. -/
structure TransformLimit (P : ℝ → Measure ℝ) (Q : Measure ℝ) : Prop where
  finite : IsFiniteMeasure Q
  eventuallyFinite : ∀ᶠ a in atTop, IsFiniteMeasure (P a)
  bounded : ∃ C : ℝ, ∀ᶠ a in atTop, (P a).real univ ≤ C
  resolvent : ∀ t : ℝ, 0 < t →
    Tendsto (fun a => ∫ x, (x ^ 2 + t)⁻¹ ∂P a) atTop (𝓝 (∫ x, (x ^ 2 + t)⁻¹ ∂Q))

variable {f g : ℝ → ℝ}

theorem TestLimit.scale (hf : TestLimit P Q f) (c : ℝ) :
    TestLimit P Q (fun x => c * f x) := by
  refine ⟨fun μ h => (hf.integ μ h).const_mul _, ?_⟩
  simp only [integral_const_mul]
  exact hf.lim.const_mul c

theorem TransformLimit.add (T : TransformLimit P Q)
    (hf : TestLimit P Q f) (hg : TestLimit P Q g) :
    TestLimit P Q (fun x => f x + g x) := by
  refine ⟨fun μ h => (hf.integ μ h).add (hg.integ μ h), ?_⟩
  rw [integral_add (hf.integ Q T.finite) (hg.integ Q T.finite)]
  refine (hf.lim.add hg.lim).congr' ?_
  filter_upwards [T.eventuallyFinite] with a ha
  exact (integral_add (hf.integ _ ha) (hg.integ _ ha)).symm

/-- Uniform approximation is legitimate because the masses stay bounded. -/
theorem TransformLimit.approx (T : TransformLimit P Q) (hm : Measurable f)
    (approx : ∀ δ : ℝ, 0 < δ → ∃ g, TestLimit P Q g ∧ ∀ x, |f x - g x| ≤ δ) :
    TestLimit P Q f := by
  have hi (μ : Measure ℝ) (h : IsFiniteMeasure μ) : Integrable f μ := by
    obtain ⟨g, hg, hb⟩ := approx 1 one_pos
    refine ((integrable_const (1 : ℝ)).add (hg.integ μ h).norm).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    exact (norm_le_norm_sub_add (f x) (g x)).trans (add_le_add_left (hb x) _)
  refine ⟨hi, Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  obtain ⟨C, hC⟩ := T.bounded
  let L := |C| + Q.real univ + 1
  have hL : 0 < L := by unfold L; positivity
  let δ := ε / (3 * L)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨g, hg, hb⟩ := approx δ hd
  have herr (μ : Measure ℝ) (h : IsFiniteMeasure μ) (hμ : μ.real univ ≤ L) :
      dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ ε / 3 := by
    rw [dist_eq_norm, ← integral_sub (hi _ h) (hg.integ _ h)]
    refine (norm_integral_le_of_norm_le_const (C := δ) (ae_of_all _ hb)).trans ?_
    exact (mul_le_mul_of_nonneg_left hμ hd.le).trans_eq (by unfold δ; field_simp)
  filter_upwards [hC, T.eventuallyFinite, Metric.tendsto_nhds.mp hg.lim _ (by
    exact div_pos he (by norm_num : (0 : ℝ) < 3))] with a ha hfin hlim
  have hQ : 0 ≤ Q.real univ := measureReal_nonneg
  have hp := herr (P a) hfin (by unfold L; linarith [le_abs_self C])
  have hq := herr Q T.finite (by unfold L; linarith [abs_nonneg C])
  rw [Real.dist_eq] at hp hq hlim ⊢
  rw [abs_le] at hp hq
  rw [abs_lt] at hlim ⊢
  constructor <;> linarith

def coord (x : ℝ) : ℝ := (x ^ 2 + 1)⁻¹

theorem coord_mem (x : ℝ) : coord x ∈ Icc (0 : ℝ) 1 :=
  ⟨by unfold coord; positivity, inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])⟩

theorem TransformLimit.kernel (T : TransformLimit P Q) {t : ℝ} (ht : 0 < t) :
    TestLimit P Q (fun x => (x ^ 2 + t)⁻¹) := by
  refine ⟨fun μ h => (integrable_const t⁻¹).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_), T.resolvent _ ht⟩
  rw [Real.norm_of_nonneg (by positivity)]
  exact (inv_le_inv₀ (by positivity) ht).mpr (le_add_of_nonneg_left (sq_nonneg _))

/-- Powers are obtained without differentiating a limit. -/
theorem TransformLimit.powers (T : TransformLimit P Q) (n : ℕ) :
    TestLimit P Q (fun x => coord x ^ (n + 1)) ∧
      ∀ t : ℝ, 1 < t → TestLimit P Q (fun x => coord x ^ n * (x ^ 2 + t)⁻¹) := by
  induction n with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, one_mul]
    exact ⟨T.kernel one_pos, fun t ht => T.kernel (one_pos.trans ht)⟩
  | succ n ih =>
    have aux (t : ℝ) (ht : 1 < t) :
        TestLimit P Q (fun x => coord x ^ (n + 1) * (x ^ 2 + t)⁻¹) := by
      have h := (T.add ih.1 ((ih.2 t ht).scale (-1))).scale (t - 1)⁻¹
      convert h using 1
      ext x
      rw [pow_succ]
      unfold coord
      have h1 : 0 < x ^ 2 + 1 := by positivity
      have h2 : 0 < x ^ 2 + t := by nlinarith [sq_nonneg x]
      have h3 := sub_pos.mpr ht
      field_simp
      ring
    refine ⟨T.approx (by unfold coord; fun_prop) ?_, aux⟩
    intro δ hd
    refine ⟨_, aux (1 + δ) (by linarith), fun x => ?_⟩
    rw [pow_succ _ (n + 1), ← mul_sub, abs_mul,
      abs_of_nonneg (pow_nonneg (coord_mem x).1 _)]
    refine (mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ (coord_mem x).1 (coord_mem x).2)).trans ?_
    have h1 : 1 ≤ x ^ 2 + 1 := by nlinarith [sq_nonneg x]
    have h2 : 1 ≤ x ^ 2 + (1 + δ) := by linarith
    unfold coord
    rw [inv_sub_inv (by linarith : x ^ 2 + 1 ≠ 0) (by linarith : x ^ 2 + (1 + δ) ≠ 0),
      show x ^ 2 + (1 + δ) - (x ^ 2 + 1) = δ by ring,
      abs_of_nonneg (by positivity)]
    exact div_le_self hd.le (one_le_mul_of_one_le_of_one_le h1 h2)

theorem TransformLimit.poly (T : TransformLimit P Q) (p : Polynomial ℝ) :
    TestLimit P Q (fun x => coord x * p.eval (coord x)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, mul_add]
    exact T.add hp hq
  | monomial n c =>
    convert (T.powers n).1.scale c using 1
    ext x
    rw [Polynomial.eval_monomial, pow_succ]
    ring

theorem TransformLimit.continuous (T : TransformLimit P Q)
    (g : ℝ → ℝ) (hg : Continuous g) :
    TestLimit P Q (fun x => coord x * g (coord x)) := by
  apply T.approx (by unfold coord; fun_prop)
  intro δ hd
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg.continuousOn δ hd
  refine ⟨_, T.poly p, fun x => ?_⟩
  rw [← mul_sub, abs_mul, abs_of_nonneg (coord_mem x).1, abs_sub_comm]
  exact (mul_le_of_le_one_left (abs_nonneg _) (coord_mem x).2).trans (hp _ (coord_mem x)).le

/-- Compactly supported tests on the ray. Clamping the compact coordinate
keeps the change of variables continuous at zero. -/
theorem TransformLimit.compact (T : TransformLimit P Q) (hf : Continuous f)
    {c : ℝ} (hc : 0 < c) (hz : ∀ x, c ≤ x → f x = 0) :
    TestLimit P Q (fun x => f |x|) := by
  let d := coord c
  have hd : 0 < d := by unfold d coord; positivity
  let g := fun y : ℝ => f (√((max y d)⁻¹ - 1)) / max y d
  have hm (y : ℝ) : 0 < max y d := hd.trans_le (le_max_right _ _)
  have hg : Continuous g := by
    unfold g
    fun_prop (disch := exact fun y => (hm y).ne')
  have inv (x : ℝ) : √((coord x)⁻¹ - 1) = |x| := by
    simp [coord, Real.sqrt_sq_eq_abs]
  have eq : (fun x => f |x|) = fun x => coord x * g (coord x) := by
    ext x
    unfold g
    by_cases h : c ≤ |x|
    · have hx : coord x ≤ d := by
        apply (inv_le_inv₀ (by positivity : 0 < x ^ 2 + 1)
          (by positivity : 0 < c ^ 2 + 1)).mpr
        nlinarith [sq_abs x]
      rw [max_eq_right hx, hz _ h, show d = coord c from rfl, inv,
        abs_of_pos hc, hz _ le_rfl, zero_div, mul_zero]
    · have hx : d ≤ coord x := by
        apply (inv_le_inv₀ (by positivity : 0 < c ^ 2 + 1)
          (by positivity : 0 < x ^ 2 + 1)).mpr
        nlinarith [sq_abs x, abs_nonneg x]
      rw [max_eq_left hx, inv, mul_div_cancel₀ _ (hd.trans_le hx).ne']
  rw [eq]
  exact T.continuous g hg

/-- Linear cutoff with an inclusive left endpoint and transition width ε. -/
def ramp (c ε x : ℝ) : ℝ := max 0 (min 1 (1 + (c - x) / ε))

theorem ramp_mem (c ε x : ℝ) : ramp c ε x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem ramp_one {c ε x : ℝ} (he : 0 < ε) (hx : x ≤ c) : ramp c ε x = 1 := by
  unfold ramp
  rw [min_eq_left (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hx) he.le)),
    max_eq_right zero_le_one]

theorem ramp_zero {c ε x : ℝ} (he : 0 < ε) (hx : c + ε ≤ x) : ramp c ε x = 0 := by
  have h : (c - x) / ε ≤ -1 := (div_le_iff₀ he).mpr (by linarith)
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- Fixed-cutoff Portmanteau inequality, including atoms on the boundary. -/
theorem TransformLimit.cutoff (T : TransformLimit P Q)
    (hp : ∀ᶠ a in atTop, ∀ᵐ x ∂P a, 0 ≤ x) (hq : ∀ᵐ x ∂Q, 0 ≤ x)
    {c : ℝ} (hc : 0 < c) :
    limsup (fun a => (P a).real (Iic c)) atTop ≤ Q.real (Iic c) := by
  have hfin := T.finite
  have hl : Tendsto (fun ε => ∫ x, ramp c ε |x| ∂Q) (𝓝[>] 0) (𝓝 (Q.real (Iic c))) := by
    rw [← integral_indicator_one measurableSet_Iic]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (.of_forall fun ε => by unfold ramp; fun_prop) ?_ (integrable_const _) ?_
    · exact .of_forall fun ε => ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (ramp_mem _ _ _).1]
        exact (ramp_mem _ _ _).2
    · filter_upwards [hq] with x hx
      rw [abs_of_nonneg hx]
      refine tendsto_const_nhds.congr' ?_
      by_cases h : x ≤ c
      · filter_upwards [self_mem_nhdsWithin] with ε he
        rw [indicator_of_mem (mem_Iic.mpr h), Pi.one_apply, ramp_one he h]
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (gt_mem_nhds (sub_pos.mpr (lt_of_not_ge h)))] with ε he he'
        rw [indicator_of_notMem (mt mem_Iic.mp h), ramp_zero he
          (by change ε < x - c at he'; linarith)]
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  have he' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi 0 := self_mem_nhdsWithin
  obtain ⟨ε, he, hε⟩ := (he'.and (hl.eventually (gt_mem_nhds hb))).exists
  change 0 < ε at he
  have htest := T.compact (f := ramp c ε) (by unfold ramp; fun_prop) (add_pos hc he)
    (fun _ => ramp_zero he)
  refine limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun _ => measureReal_nonneg)) ?_
  filter_upwards [hp, T.eventuallyFinite, htest.lim.eventually (gt_mem_nhds hε)]
    with a ha hfa hba
  apply le_trans _ hba.le
  rw [← integral_indicator_one measurableSet_Iic]
  refine integral_mono_ae ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
    (htest.integ _ hfa) ?_
  filter_upwards [ha] with x hx
  by_cases h : x ∈ Iic c
  · rw [indicator_of_mem h, Pi.one_apply, abs_of_nonneg hx, ramp_one he h]
  · rw [indicator_of_notMem h]
    exact (ramp_mem _ _ _).1

theorem bounded_integrable {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Continuous f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hb)

/-- Lower semicontinuity for bounded nonnegative continuous tests. -/
theorem TransformLimit.lower (T : TransformLimit P Q)
    (hp : ∀ᶠ a in atTop, ∀ᵐ x ∂P a, 0 ≤ x) (hq : ∀ᵐ x ∂Q, 0 ≤ x)
    (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    {b : ℝ} (h : b < ∫ x, f x ∂Q) :
    ∀ᶠ a in atTop, b < ∫ x, f x ∂P a := by
  have hfin := T.finite
  let G := fun c x => ramp c 1 x * f x
  have hlim : Tendsto (fun c => ∫ x, G c |x| ∂Q) atTop (𝓝 (∫ x, f x ∂Q)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (.of_forall fun c => by unfold G ramp; fun_prop) ?_ (integrable_const _) ?_
    · refine .of_forall fun c => ae_of_all _ fun x => ?_
      unfold G
      rw [norm_mul, Real.norm_of_nonneg (ramp_mem _ _ _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ramp_mem _ _ _).2).trans (hb _)
    · filter_upwards [hq] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop x] with c hc
      simp [G, abs_of_nonneg hx, ramp_one one_pos hc]
  obtain ⟨c, hc, hbc⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hlim.eventually (lt_mem_nhds h))).exists
  have htest := T.compact (f := G c) (by unfold G ramp; fun_prop)
    (add_pos hc one_pos) (fun x hx => by simp [G, ramp_zero one_pos hx])
  filter_upwards [hp, T.eventuallyFinite, htest.lim.eventually (lt_mem_nhds hbc)]
    with a ha hfa hba
  refine hba.trans_le (integral_mono_ae (htest.integ _ hfa) (bounded_integrable hf hb) ?_)
  filter_upwards [ha] with x hx
  rw [abs_of_nonneg hx]
  exact mul_le_of_le_one_left (hn x) (ramp_mem _ _ _).2

/-- Conservation of total mass upgrades convergence to all bounded continuous
real tests. This is weak convergence on the full closed positive ray. -/
theorem TransformLimit.weak (T : TransformLimit P Q)
    (hp : ∀ᶠ a in atTop, ∀ᵐ x ∂P a, 0 ≤ x) (hq : ∀ᵐ x ∂Q, 0 ≤ x)
    (mass : ∀ᶠ a in atTop, (P a).real univ = Q.real univ)
    (hf : Continuous f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Tendsto (fun a => ∫ x, f x ∂P a) atTop (𝓝 (∫ x, f x ∂Q)) := by
  have hfin := T.finite
  have bounds (x : ℝ) := abs_le.mp (hb x)
  refine tendsto_order.mpr ⟨fun b h => ?_, fun b h => ?_⟩
  · have t := T.lower hp hq (f := fun x => C + f x) (by fun_prop)
      (fun x => by linarith [bounds x]) (C := 2 * C)
      (fun x => by rw [abs_le]; constructor <;> linarith [bounds x])
      (b := Q.real univ * C + b) (by
        rw [integral_add (integrable_const _) (bounded_integrable hf hb), integral_const,
          smul_eq_mul]; linarith)
    filter_upwards [T.eventuallyFinite, mass, t] with a ha hm h'
    rw [integral_add (integrable_const _) (bounded_integrable hf hb), integral_const,
      smul_eq_mul, hm] at h'
    linarith
  · have t := T.lower hp hq (f := fun x => C - f x) (by fun_prop)
      (fun x => by linarith [bounds x]) (C := 2 * C)
      (fun x => by rw [abs_le]; constructor <;> linarith [bounds x])
      (b := Q.real univ * C - b) (by
        rw [integral_sub (integrable_const _) (bounded_integrable hf hb), integral_const,
          smul_eq_mul]; linarith)
    filter_upwards [T.eventuallyFinite, mass, t] with a ha hm h'
    rw [integral_sub (integrable_const _) (bounded_integrable hf hb), integral_const,
      smul_eq_mul, hm] at h'
    linarith

end Convergence

theorem Spectrum.rescale_support (s : Spectrum ν F B) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ x ∂rescale ν a, 0 ≤ x := by
  rw [rescale, ae_map_iff (by fun_prop) measurableSet_Ici]
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (s.positive.mono fun w hw => (div_pos hw ha).le)

theorem profile_support (R : ℝ) (μ : Measure ℝ) :
    ∀ᵐ x ∂profile R μ, 0 ≤ x := by
  rw [profile, ae_add_measure_iff]
  refine ⟨Measure.ae_smul_measure (by simp) _, (withDensity_absolutelyContinuous _ _).ae_le ?_⟩
  exact (ae_restrict_mem measurableSet_Ioi).mono fun x hx => le_of_lt hx

theorem Spectrum.rescale_cut (s : Spectrum ν F B) (c : ℝ) :
    (rescale ν 1).real (Iic c) = ∫ w in Iic c, w⁻¹ ∂ν := by
  rw [← integral_indicator_one measurableSet_Iic,
    s.rescale_integral 1 (measurable_one.indicator measurableSet_Iic),
    ← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by by_cases hx : x ∈ Iic c <;> simp [hx]

variable {N : ℝ → Measure ℝ} {A : ℝ → ℝ → ℝ}

/-- The fixed-scale conclusion needs just pointwise rigid convergence at
negative arguments, not convergence off the entire cut. -/
theorem DarcyFamily.fixed_cutoff (d : DarcyFamily N A B M D)
    {Br : ℝ} (sr : Spectrum ν F Br) (hr : StaticSlope F M D)
    (rigid : ∀ t : ℝ, 0 < t → Tendsto (fun a => A a t) atTop (𝓝 (F t)))
    {c : ℝ} (hc : 0 < c) :
    limsup (fun a => ∫ w in Iic c, w⁻¹ ∂N a) atTop ≤ (∫ w in Iic c, w⁻¹ ∂ν) ∧
    (∫ w in Iic c, w⁻¹ ∂ν) ≤ M - Br := by
  have T : TransformLimit (fun a => rescale (N a) 1) (rescale ν 1) := by
    refine ⟨sr.rescale_finite hr _, ?_, ⟨M - B, ?_⟩, ?_⟩
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      exact (d.spectrum a ha).rescale_finite (d.slope a ha) _
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      exact ((d.spectrum a ha).rescale_mass (d.slope a ha) _).le
    · intro t ht
      rw [sr.fixed_transform hr ht]
      refine ((tendsto_const_nhds.sub (rigid t ht)).div_const t).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      exact ((d.spectrum a ha).fixed_transform (d.slope a ha) ht).symm
  rw [← sr.rescale_cut c]
  constructor
  · have he : (fun a => ∫ w in Iic c, w⁻¹ ∂N a) =ᶠ[atTop]
        fun a => (rescale (N a) 1).real (Iic c) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      exact ((d.spectrum a ha).rescale_cut c).symm
    rw [limsup_congr he]
    exact T.cutoff ((eventually_gt_atTop (0 : ℝ)).mono fun a ha =>
      (d.spectrum a ha).rescale_support one_pos) (sr.rescale_support one_pos) hc
  · have hfin := T.finite
    rw [← sr.rescale_mass hr 1]
    exact measureReal_mono (subset_univ _)

theorem regularized_limit {E : Measure ℝ} [IsFiniteMeasure E]
    (he : ∀ᵐ y ∂E, 0 ≤ y) {g : ℝ} (hg : 0 < g) :
    Tendsto (regularized E g) atTop (𝓝 (E.real univ)) := by
  have h1 : E.real univ = ∫ _ : ℝ, (1 : ℝ) ∂E := by simp
  rw [h1]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun s => Measurable.aestronglyMeasurable (by fun_prop))
    ?_ (integrable_const _) ?_
  · refine .of_forall fun s => he.mono fun y hy => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  · filter_upwards with y
    have ht := (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).inv_tendsto_atTop
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add (ht.const_mul (g * y))
    rw [mul_zero, add_zero] at h
    simpa only [div_eq_mul_inv, inv_one, Pi.inv_apply] using h.inv₀ one_ne_zero

/-- High-frequency endpoint by freezing one comparison form at a time.
There is no common eigenbasis assumption. Energies include the density factor. -/
theorem high_frequency {E : ℝ → Measure ℝ} {g L : ℝ} (hg : 0 < g)
    (fin : ∀ u, 0 < u → IsFiniteMeasure (E u))
    (pos : ∀ u, 0 < u → ∀ᵐ y ∂E u, 0 ≤ y)
    (exhaust : Tendsto (fun u => (E u).real univ) atTop (𝓝 L))
    (upper : ∀ s : ℝ, 0 < s → M - F (s ^ 2) ≤ L)
    (lower : ∀ u : ℝ, 0 < u → ∀ s, u ≤ s → regularized (E u) g s ≤ M - F (s ^ 2)) :
    Tendsto (fun s => F (s ^ 2)) atTop (𝓝 (M - L)) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    linarith [upper s hs]
  · obtain ⟨u, hu, he⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (exhaust.eventually (lt_mem_nhds (show M - b < L by linarith)))).exists
    have hi := fin u hu
    filter_upwards [eventually_ge_atTop u,
      (regularized_limit (pos u hu) hg).eventually (lt_mem_nhds he)] with s hs h'
    linarith [lower u hu s hs]

/-- Resolvent and probe data are equivalent in the presence of mass data. -/
theorem integral_resolvent {μ : Measure ℝ} [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    (∫ x, (x ^ 2 + t)⁻¹ ∂μ) = (μ.real univ - ∫ x, probe (√t) x ∂μ) / t := by
  have hi : Integrable (probe (√t)) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (Measurable.aestronglyMeasurable (by unfold probe; fun_prop)) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (probe_mem _ _).1]
    exact (probe_mem _ _).2
  have eq : μ.real univ = ∫ _ : ℝ, (1 : ℝ) ∂μ := by simp
  rw [eq, ← integral_sub (integrable_const _) hi, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [probe, Real.sq_sqrt ht.le]
  have hd : 0 < x ^ 2 + t := by positivity
  field_simp
  ring

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {R g : ℝ} {E : ℝ → Measure ℝ}

theorem DarcyFamily.probe_limit (d : DarcyFamily N A B M D)
    (S : ScaledForms A M R g μ E) (hp : ∀ᵐ τ ∂μ, 0 < τ)
    (balance : M - B = R + μ.real univ) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun a => ∫ x, probe u x ∂rescale (N a) a) atTop
      (𝓝 (∫ x, probe u x ∂profile R μ)) := by
  have hfin := S.finite u hu
  have he : (∫ τ, τ / (u + τ) ∂μ) = μ.real univ - ∫ τ, u / (u + τ) ∂μ := by
    have hi : Integrable (fun τ => u / (u + τ)) μ := by
      refine (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable
        (by fun_prop)) (hp.mono fun τ ht => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    rw [show μ.real univ = ∫ _ : ℝ, (1 : ℝ) ∂μ by simp, ← integral_sub (integrable_const _) hi]
    apply integral_congr_ae
    filter_upwards [hp] with τ ht using by
      have hx : 0 < u + τ := by positivity
      field_simp
      ring
  have lim := ((tendsto_const_nhds (x := M)).sub
    ((regularized_limit (S.support u hu) S.gravity).comp
      (tendsto_id.atTop_mul_const hu))).sub_const B
  rw [S.form u hu, show M - (R + ∫ τ, u / (u + τ) ∂μ) - B =
    μ.real univ - ∫ τ, u / (u + τ) ∂μ by linarith [balance]] at lim
  rw [profile_probe R hp hu, he]
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  rw [(d.spectrum a ha).rescale_transform ha hu, S.scale a u ha hu]
  rfl

/-- The exact Lorentzian migration law for a general continuum of rates.
The full mass of the positive part equals the convective deficit. -/
theorem DarcyFamily.migration (d : DarcyFamily N A B M D)
    (S : ScaledForms A M R g μ E) (hp : ∀ᵐ τ ∂μ, 0 < τ)
    (hR : 0 ≤ R) (balance : M - B = R + μ.real univ) :
    (profile R μ).real (Ioi 0) = M - B - R ∧
    ∀ f : ℝ → ℝ, Continuous f → ∀ C : ℝ, (∀ x, |f x| ≤ C) →
      Tendsto (fun a => ∫ x, f x ∂rescale (N a) a) atTop
        (𝓝 (∫ x, f x ∂profile R μ)) := by
  obtain ⟨hfin, hm, hc⟩ := profile_mass hR hp
  refine ⟨by rw [hc]; linarith, ?_⟩
  have hf : ∀ᶠ a in atTop, IsFiniteMeasure (rescale (N a) a) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    exact (d.spectrum a ha).rescale_finite (d.slope a ha) a
  have mass : ∀ᶠ a in atTop, (rescale (N a) a).real univ = (profile R μ).real univ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    rw [(d.spectrum a ha).rescale_mass (d.slope a ha), hm, balance]
  have T : TransformLimit (fun a => rescale (N a) a) (profile R μ) := by
    refine ⟨hfin, hf, ⟨_, mass.mono fun _ h => h.le⟩, ?_⟩
    intro t ht
    rw [integral_resolvent ht]
    refine (Tendsto.div_const (tendsto_const_nhds.sub
      (d.probe_limit S hp balance (Real.sqrt_pos.mpr ht))) _).congr' ?_
    filter_upwards [hf, mass] with a ha h
    rw [integral_resolvent ht, h]
  intro f hcont C hb
  exact T.weak ((eventually_gt_atTop (0 : ℝ)).mono fun a ha =>
    (d.spectrum a ha).rescale_support ha) (profile_support _ _) mass hcont hb

/-! ## Operator identities and passivity

Mathlib uses the inner product linear in its second entry. Thus ⟪ψ, y⟫
is the quadratic pairing written with y first in the paper.
-/

section Operators

open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If χ = L y for the inverse Dirichlet-to-Neumann map L, the forced
trace equation determines the dynamic response vector. -/
theorem trace_response {L : H →L[ℂ] H} {s : ℂ} {ψ χ y : H}
    (hs : s ≠ 0) (hχ : L y = χ)
    (force : (s ^ 2) • χ + (g : ℂ) • y = (s ^ 2) • ψ)
    (hu : IsUnit (L + ((g : ℂ) / s ^ 2) • (1 : H →L[ℂ] H))) :
    y = Ring.inverse (L + ((g : ℂ) / s ^ 2) • (1 : H →L[ℂ] H)) ψ := by
  let T := L + ((g : ℂ) / s ^ 2) • (1 : H →L[ℂ] H)
  have eq : T y = ψ := by
    apply smul_right_injective H (pow_ne_zero 2 hs)
    change (s ^ 2) • (L y + ((g : ℂ) / s ^ 2) • y) = _
    rw [hχ, smul_add, smul_smul, mul_div_cancel₀ _ (pow_ne_zero 2 hs), force]
  change y = Ring.inverse T ψ
  rw [← eq]
  change y = (Ring.inverse T * T) y
  rw [Ring.inverse_mul_cancel T hu]
  rfl

/-- The imaginary part of the inverse Dirichlet-to-Neumann map has the
right sign whenever its primal quadratic form has a positive spectral measure. -/
theorem inverse_sign {L : H →L[ℂ] H} {u : H} {s : ℂ} (hs : s.im < 0)
    {η : Measure ℝ} (hp : ∀ᵐ τ ∂η, 0 ≤ τ)
    (spec : (⟪L u, u⟫_ℂ).im = ∫ τ, τ * s.im / ‖s + τ‖ ^ 2 ∂η) :
    0 ≤ (⟪u, L u⟫_ℂ).im := by
  rw [← inner_conj_symm, Complex.conj_im, spec, neg_nonneg]
  exact integral_nonpos_of_ae (hp.mono fun τ ht =>
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht hs.le) (sq_nonneg _))

/-- Strict interior passivity for a nonzero drive. Only solvability on this
drive and the sign on the solution vector are used. -/
theorem strict_passivity {L : H →L[ℂ] H} {u ψ : H} {z : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hg : 0 < g) (hz : 0 < z.im) (hψ : ψ ≠ 0)
    (sign : 0 ≤ (⟪u, L u⟫_ℂ).im)
    (sol : L u - ((g : ℂ) / z) • u = ψ) :
    0 < ((M : ℂ) - ρ * ⟪ψ, u⟫_ℂ).im := by
  have hu : u ≠ 0 := by
    rintro rfl
    exact hψ (by simpa using sol.symm)
  have zn : z ≠ 0 := by rintro rfl; simp at hz
  have him : ((g : ℂ) / z).im < 0 := by
    rw [Complex.div_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, zero_div, zero_sub]
    exact neg_neg_of_pos (div_pos (mul_pos hg hz) (Complex.normSq_pos.mpr zn))
  have hpos : 0 < (⟪u, ψ⟫_ℂ).im := by
    have sq : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    rw [← sol, inner_sub_right, inner_smul_right, sq,
      Complex.sub_im, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re, mul_zero, zero_add]
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos him (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu))).trans_le sign)
  rw [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    zero_mul, add_zero, ← inner_conj_symm ψ u, Complex.conj_im]
  nlinarith [mul_pos hρ hpos]

variable [CompleteSpace H]

variable {L : ℂ → H →L[ℂ] H} {ρ : ℝ}

theorem shifted_analytic (h : AnalyticAt ℂ L 0) (g : ℝ) :
    AnalyticAt ℂ (shifted L g) 0 := by
  unfold shifted
  simp only [div_eq_mul_inv]
  exact analyticAt_const.add (((analyticAt_id.pow 2).mul analyticAt_const).smul h)

theorem response_analytic (h : AnalyticAt ℂ L 0) (g : ℝ) (ψ : H) :
    AnalyticAt ℂ (response L g ψ) 0 := by
  have hi : AnalyticAt ℂ Ring.inverse (shifted L g 0) := by
    simp only [shifted, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      zero_smul, add_zero]
    exact analyticAt_inverse (𝕜 := ℂ) (1 : (H →L[ℂ] H)ˣ)
  exact ((ContinuousLinearMap.apply ℂ H ψ).analyticAt _).comp
    (hi.comp (shifted_analytic h g))

theorem mass_analytic (h : AnalyticAt ℂ L 0) (M ρ g : ℝ) (ψ : H) :
    AnalyticAt ℂ (mass M ρ g L ψ) 0 := by
  have hp := ((innerSL ℂ ψ).analyticAt _).comp (response_analytic h g ψ)
  unfold mass
  simp only [div_eq_mul_inv]
  exact analyticAt_const.sub ((analyticAt_const.mul
    ((analyticAt_id.pow 2).mul analyticAt_const)).mul hp)

/-- The static slope used in both sum rules follows from the analytic
response on setting s = √t. -/
theorem mass_slope (h : AnalyticAt ℂ L 0) (g M ρ : ℝ) (ψ : H)
    (he : ∀ᶠ t in 𝓝[>] (0 : ℝ), F t = (mass M ρ g L ψ (√t)).re) :
    StaticSlope F M (ρ * ‖ψ‖ ^ 2 / g) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hs := (Complex.continuous_ofReal.tendsto _).comp ht.sqrt
  rw [Real.sqrt_zero, Complex.ofReal_zero] at hs
  have hv := (response_analytic h g ψ).continuousAt.tendsto.comp hs
  have h0 : response L g ψ 0 = ψ := by
    simp [response, shifted]
  rw [h0] at hv
  have hn : ⟪ψ, ψ⟫_ℂ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  have hl := (((Complex.continuous_re.tendsto _).comp
    ((tendsto_const_nhds (x := ψ)).inner (𝕜 := ℂ) hv)).const_mul ρ).div_const g
  rw [hn, Complex.ofReal_re] at hl
  refine hl.congr' ?_
  filter_upwards [he, self_mem_nhdsWithin] with t he' ht'
  change 0 < t at ht'
  simp only [he', mass, Function.comp_apply, ← Complex.ofReal_pow, Real.sq_sqrt ht'.le,
    ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, sub_sub_cancel]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  field_simp

/-- A second resolvent iteration gives an exact sixth-order remainder.
The input pairing has expansion a − bs + s²e(s) for positive gravity.
In the transmission application b is a squared weighted jump norm.
Writing the expansion in complex frequency ω expresses z^(5/2) as ω⁵. -/
theorem branch_expansion (h : AnalyticAt ℂ L 0) (M ρ g a b : ℝ) (ψ : H) (_hg : 0 < g)
    {e : ℂ → ℂ} (he : ContinuousAt e 0)
    (ht : ∀ᶠ s in 𝓝 (0 : ℂ),
      ⟪ψ, L s ψ⟫_ℂ = (a : ℂ) - s * b + s ^ 2 * e s) :
    ∃ E : ℂ → ℂ, ContinuousAt E 0 ∧ ∀ᶠ w in 𝓝 (0 : ℂ),
      mass M ρ g L ψ (-Complex.I * w) =
      M + (ρ : ℂ) * (‖ψ‖ : ℂ) ^ 2 / g * w ^ 2 +
        (ρ : ℂ) / (g : ℂ) ^ 2 * a * w ^ 4 +
        Complex.I * (ρ : ℂ) / (g : ℂ) ^ 2 * b * w ^ 5 + w ^ 6 * E w := by
  let Y := response L g ψ
  let q := fun s => ⟪ψ, L s (L s (Y s))⟫_ℂ
  let W := fun w : ℂ => -Complex.I * w
  have hy : ContinuousAt Y 0 := (response_analytic h g ψ).continuousAt
  have hq : ContinuousAt q 0 := continuousAt_const.inner
    (h.continuousAt.clm_apply (h.continuousAt.clm_apply hy))
  have hw : Tendsto W (𝓝 0) (𝓝 0) := by
    simpa [W] using (tendsto_id (x := 𝓝 (0 : ℂ))).const_mul (-Complex.I)
  have hinv : ∀ᶠ s in 𝓝 (0 : ℂ), IsUnit (shifted L g s) := by
    exact (shifted_analytic h g).continuousAt.tendsto.eventually
      (Units.isOpen.eventually_mem (show IsUnit (shifted L g 0) by simp [shifted]))
  refine ⟨fun w => -(ρ : ℂ) / (g : ℂ) ^ 2 * (e (W w) - q (W w) / g), ?_, ?_⟩
  · have hW : ContinuousAt W 0 := by unfold W; fun_prop
    have hWE : ContinuousAt (fun w => e (W w)) 0 := by
      apply ContinuousAt.comp (f := W) (g := e) _ hW
      simpa [W] using he
    have hWQ : ContinuousAt (fun w => q (W w)) 0 := by
      apply ContinuousAt.comp (f := W) (g := q) _ hW
      simpa [W] using hq
    exact continuousAt_const.mul (hWE.sub (hWQ.div_const _))
  filter_upwards [hw.eventually ht, hw.eventually hinv] with w hT hi
  let s := W w
  let t := s ^ 2 / (g : ℂ)
  have eq : Y s + t • L s (Y s) = ψ := by
    change (shifted L g s * Ring.inverse (shifted L g s)) ψ = ψ
    rw [Ring.mul_inverse_cancel _ hi]
    rfl
  have eq1 : ⟪ψ, Y s⟫_ℂ + t * ⟪ψ, L s (Y s)⟫_ℂ = (‖ψ‖ : ℂ) ^ 2 := by
    rw [← inner_smul_right, ← inner_add_right, eq, inner_self_eq_norm_sq_to_K]
    rfl
  have eq2 : ⟪ψ, L s (Y s)⟫_ℂ + t * q s = (a : ℂ) - s * b + s ^ 2 * e s := by
    change ⟪ψ, L s (Y s)⟫_ℂ + t * ⟪ψ, L s (L s (Y s))⟫_ℂ = _
    rw [← inner_smul_right, ← inner_add_right, ← map_smul, ← map_add, eq]
    exact hT
  have eq3 : ⟪ψ, Y s⟫_ℂ = (‖ψ‖ : ℂ) ^ 2 -
      t * ((a : ℂ) - s * b + s ^ 2 * e s - t * q s) := by
    rw [← eq2, add_sub_cancel_right, ← eq1, add_sub_cancel_right]
  change (M : ℂ) - ρ * t * ⟪ψ, Y s⟫_ℂ = _
  rw [eq3]
  have hs2 : s ^ 2 = -(w ^ 2) := by
    simp [s, W, mul_pow, Complex.I_sq]
  unfold t
  rw [hs2]
  simp only [s, W, div_eq_mul_inv]
  ring

variable {U : Submodule ℂ H} [U.HasOrthogonalProjection] {T : H →L[ℂ] H} {lam : ℝ}

omit [CompleteSpace H] in
theorem DarkSpace.reducing (d : DarkSpace U T lam) (hl : 0 < lam) (v : H) :
    T (U.starProjection v) = (lam : ℂ)⁻¹ • U.starProjection v ∧
    U.starProjection (T v) = T (U.starProjection v) := by
  have hm := U.starProjection_apply_mem v
  have hd := d.right _ hm
  refine ⟨hd, Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_⟩
  · rw [hd]
    exact U.smul_mem _ hm
  · rw [← map_sub]
    intro u hu
    apply mul_left_cancel₀ (show (lam : ℂ) ≠ 0 by exact_mod_cast hl.ne')
    rw [mul_zero, d.left u hu]
    exact Submodule.sub_starProjection_mem_orthogonal v u hu

omit [CompleteSpace H] in
/-- Solving (gI - zL)v = ψ gives the normalized transform ρ⟪ψ,v⟫.
The dark term m/(gλ − z) has a pole only if m is nonzero. -/
theorem DarkSpace.split (d : DarkSpace U T lam) (hl : 0 < lam)
    (ρ : ℝ) {z : ℂ} {v ψ : H} (hz : (g : ℂ) * lam - z ≠ 0)
    (sol : (g : ℂ) • v - z • T v = ψ) :
    (ρ : ℂ) * ⟪ψ, v⟫_ℂ = (darkMass ρ lam U ψ : ℂ) / ((g : ℂ) * lam - z) +
      (ρ : ℂ) * ⟪ψ - U.starProjection ψ, v - U.starProjection v⟫_ℂ := by
  have h : ((g : ℂ) * lam - z) • U.starProjection v = (lam : ℂ) • U.starProjection ψ := by
    obtain ⟨h₁, h₂⟩ := d.reducing hl v
    conv_rhs => rw [← sol, map_sub, map_smul, map_smul, h₂, h₁]
    rw [smul_sub, smul_smul, smul_smul, smul_smul, sub_smul,
      mul_comm (g : ℂ), mul_assoc (lam : ℂ) z, mul_left_comm (lam : ℂ) z, mul_inv_cancel₀
        (show (lam : ℂ) ≠ 0 by exact_mod_cast hl.ne'), mul_one]
  have hp := U.starProjection_apply_mem ψ
  have ho : ⟪U.starProjection ψ, v - U.starProjection v⟫_ℂ = 0 :=
    Submodule.sub_starProjection_mem_orthogonal v _ hp
  have ho' : ⟪ψ - U.starProjection ψ, U.starProjection v⟫_ℂ = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ (U.starProjection_apply_mem v)
  have hv : ⟪ψ, v⟫_ℂ = ⟪U.starProjection ψ, U.starProjection v⟫_ℂ +
      ⟪ψ - U.starProjection ψ, v - U.starProjection v⟫_ℂ := by
    rw [inner_sub_right] at ho
    rw [inner_sub_right (ψ - U.starProjection ψ), ho', sub_zero, inner_sub_left,
      sub_eq_zero.mp ho]
    ring
  rw [hv, mul_add]
  congr 1
  rw [eq_div_iff hz, mul_comm _ ((g : ℂ) * lam - z), mul_left_comm, ← inner_smul_right,
    h, inner_smul_right, inner_self_eq_norm_sq_to_K, darkMass, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]
  rfl

omit [CompleteSpace H] in
/-- On the vertical approach to a pole only the complementary solution
needs a limit. No bound on the full solution is required. -/
theorem dark_boundary {r : ℝ} {V : ℝ → H} {K : ℝ → H →L[ℂ] H} {ψ v₀ : H}
    (ρ : ℝ) (hl : 0 < lam) (disp : r ^ 2 = g * lam)
    (dark : ∀ᶠ ε in 𝓝[>] (0 : ℝ), DarkSpace U (K ε) lam)
    (sol : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (g : ℂ) • V ε -
      ((r : ℂ) ^ 2 + Complex.I * ε) • K ε (V ε) = ψ)
    (reg : Tendsto (fun ε => V ε - U.starProjection (V ε)) (𝓝[>] 0) (𝓝 v₀))
    (_hν : ∀ᵐ w ∂ν, 0 < w) (hmom : Integrable (fun w : ℝ => w⁻¹) ν)
    (rep : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ w, boundaryKernel r ε w ∂ν) = ((ρ : ℂ) * ⟪ψ, V ε⟫_ℂ).im) :
    ∃ (R : ℝ → ℝ) (b : ℝ), Tendsto R (𝓝[>] 0) (𝓝 b) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Integrable (boundaryKernel r ε) ν ∧
        (∫ w, boundaryKernel r ε w ∂ν) = darkMass ρ lam U ψ / ε + R ε := by
  let p := ψ - U.starProjection ψ
  refine ⟨fun ε => ((ρ : ℂ) * ⟪p, V ε - U.starProjection (V ε)⟫_ℂ).im,
    ((ρ : ℂ) * ⟪p, v₀⟫_ℂ).im, ?_, ?_⟩
  · exact (Complex.continuous_im.tendsto _).comp
      (((tendsto_const_nhds (x := p)).inner (𝕜 := ℂ) reg).const_mul (ρ : ℂ))
  filter_upwards [dark, sol, rep, self_mem_nhdsWithin] with ε hd hs hr he
  change 0 < ε at he
  refine ⟨boundary_integrable he hmom, ?_⟩
  have eq : (g : ℂ) * lam - ((r : ℂ) ^ 2 + Complex.I * ε) = -Complex.I * ε := by
    rw [← Complex.ofReal_pow, disp, Complex.ofReal_mul]
    ring
  have hz := eq.trans_ne (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr he.ne'))
  rw [hr, hd.split hl ρ hz hs, eq, Complex.add_im]
  congr 1
  have pole (m : ℝ) : (m : ℂ) / (-Complex.I * ε) = Complex.I * ((m / ε : ℝ) : ℂ) := by
    rw [div_eq_iff (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr he.ne')), Complex.ofReal_div]
    have hn := Complex.ofReal_ne_zero.mpr he.ne'
    field_simp
    simp [Complex.I_sq]
  rw [pole, Complex.mul_im]
  simp

/-- Pointwise strict Herglotz theorem. The hypotheses supply the analytic
inverse map and the imaginary Stieltjes form on its range. Coercivity,
invertibility of the shifted pencil and strict positivity are conclusions. -/
theorem herglotz {z s : ℂ} {ψ : H} (M : ℝ) (hρ : 0 < ρ) (hg : 0 < g)
    (hz : 0 < z.im) (hs : s.im < 0) (hψ : ψ ≠ 0) (hL : AnalyticAt ℂ L z)
    (spec : ∀ u : H, ∃ η : Measure ℝ, (∀ᵐ τ ∂η, 0 ≤ τ) ∧
      Integrable (fun τ : ℝ => τ * s.im / ‖s + τ‖ ^ 2) η ∧
      (⟪L z u, u⟫_ℂ).im = ∫ τ, τ * s.im / ‖s + τ‖ ^ 2 ∂η) :
    IsUnit (pencil L g z) ∧ AnalyticAt ℂ (interiorMass M ρ g L ψ) z ∧
      0 < (interiorMass M ρ g L ψ z).im := by
  have zn : z ≠ 0 := by rintro rfl; simp at hz
  have sign (u : H) : 0 ≤ (⟪u, L z u⟫_ℂ).im := by
    obtain ⟨_, hp, _, he⟩ := spec u
    exact inverse_sign hs hp he
  have hc : 0 < -((g : ℂ) / z).im := by
    rw [Complex.div_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, zero_div,
      zero_sub, neg_neg]
    exact div_pos (mul_pos hg hz) (Complex.normSq_pos.mpr zn)
  have hi : IsUnit (pencil L g z) := by
    refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _
      (c := ⟨_, hc.le⟩) hc (fun x => ?_)
    rw [norm_inner_symm]
    refine le_trans ?_ (Complex.im_le_norm _)
    change ‖x‖ ^ 2 * -((g : ℂ) / z).im ≤
      (⟪x, L z x - ((g : ℂ) / z) • x⟫_ℂ).im
    have sq : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    rw [inner_sub_right, inner_smul_right, sq, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_im, Complex.ofReal_re]
    linarith [sign x]
  refine ⟨hi, ?_, ?_⟩
  · have hp : AnalyticAt ℂ (pencil L g) z := by
      have hd : AnalyticAt ℂ (fun w => (g : ℂ) / w) z :=
        analyticAt_const.div analyticAt_id zn
      exact hL.sub (hd.smul analyticAt_const)
    have hv : AnalyticAt ℂ Ring.inverse (pencil L g z) :=
      analyticAt_inverse (𝕜 := ℂ) hi.unit
    have ha := ((ContinuousLinearMap.apply ℂ H ψ).analyticAt _).comp (hv.comp hp)
    exact analyticAt_const.sub (analyticAt_const.mul (((innerSL ℂ ψ).analyticAt _).comp ha))
  · refine strict_passivity (g := g) hρ hg hz hψ (sign _) ?_
    change (pencil L g z * Ring.inverse (pencil L g z)) ψ = ψ
    rw [Ring.mul_inverse_cancel _ hi]
    rfl

/-- On the real axis the even coefficients are real, so the quintic term
is the leading loss whenever its coefficient is positive. -/
theorem quintic_loss (h : AnalyticAt ℂ L 0) (M ρ g a b : ℝ) (ψ : H) (hg : 0 < g)
    {e : ℂ → ℂ} (he : ContinuousAt e 0)
    (ht : ∀ᶠ s in 𝓝 (0 : ℂ), ⟪ψ, L s ψ⟫_ℂ = (a : ℂ) - s * b + s ^ 2 * e s) :
    ∃ r : ℝ → ℝ, ContinuousAt r 0 ∧ ∀ᶠ w in 𝓝 (0 : ℝ),
      (mass M ρ g L ψ (-Complex.I * Complex.ofReal w)).im = ρ / g ^ 2 * b * w ^ 5 + w ^ 6 * r w := by
  obtain ⟨E, hE, hv⟩ := branch_expansion h M ρ g a b ψ hg he ht
  have hw : Tendsto (fun w : ℝ => (w : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  refine ⟨fun w => (E w).im, ?_, ?_⟩
  · have hcomp : ContinuousAt (fun w : ℝ => E w) 0 := by
      apply ContinuousAt.comp (f := Complex.ofReal) (g := E) _ Complex.continuous_ofReal.continuousAt
      simpa using hE
    exact Complex.continuous_im.continuousAt.comp hcomp
  filter_upwards [hw.eventually hv] with w h'
  rw [h', mul_div_assoc Complex.I (ρ : ℂ) ((g : ℂ) ^ 2)]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    mul_zero, zero_mul, one_mul, add_zero, zero_add]

/-- Start directly from the complex Stieltjes formula with a real rigid
term. No finiteness of the unweighted relaxation measure is assumed. -/
theorem herglotz_of_stieltjes {z w : ℂ} {ψ : H} (M : ℝ)
    (hρ : 0 < ρ) (hg : 0 < g) (hz : 0 < z.im) (hw : 0 < w.re)
    (hψ : ψ ≠ 0) (hL : AnalyticAt ℂ L z)
    (spec : ∀ u : H, ∃ (η : Measure ℝ) (a : ℝ), (∀ᵐ τ ∂η, 0 ≤ τ) ∧
      Integrable (fun τ : ℝ => (-Complex.I * w) / (-Complex.I * w + τ)) η ∧
      ⟪L z u, u⟫_ℂ = a + ∫ τ : ℝ, (-Complex.I * w) / (-Complex.I * w + τ) ∂η) :
    IsUnit (pencil L g z) ∧ AnalyticAt ℂ (interiorMass M ρ g L ψ) z ∧
      0 < (interiorMass M ρ g L ψ z).im := by
  let s := -Complex.I * w
  have hs : s.im < 0 := by simp [s, Complex.mul_im, hw]
  refine herglotz M hρ hg hz hs hψ hL ?_
  intro u
  obtain ⟨η, a, hp, hi, he⟩ := spec u
  have eq : (fun τ : ℝ => τ * s.im / ‖s + τ‖ ^ 2) =
      (fun τ : ℝ => RCLike.im (s / (s + τ))) := by
    ext τ
    change _ = (s / (s + τ)).im
    rw [Complex.div_im, Complex.add_im, Complex.ofReal_im, Complex.add_re,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    ring
  refine ⟨η, hp, ?_, ?_⟩
  · rw [eq]
    exact hi.im
  · rw [he, Complex.add_im, Complex.ofReal_im, zero_add, eq, integral_im hi]
    rfl

omit [CompleteSpace H] in
/-- The analytic regularization agrees with the physical inverse-pencil
expression whenever both inverses exist and the frequency is nonzero. -/
theorem mass_eq_resolvent (M ρ : ℝ) (ψ : H) {s : ℂ} (hs : s ≠ 0) (hg : 0 < g)
    (ha : IsUnit (shifted L g s))
    (hb : IsUnit (L s + ((g : ℂ) / s ^ 2) • (1 : H →L[ℂ] H))) :
    mass M ρ g L ψ s = M - (ρ : ℂ) *
      ⟪ψ, Ring.inverse (L s + ((g : ℂ) / s ^ 2) • (1 : H →L[ℂ] H)) ψ⟫_ℂ := by
  let t := s ^ 2 / (g : ℂ)
  let v := response L g ψ s
  have eq : v + t • L s v = ψ := by
    change (shifted L g s * Ring.inverse (shifted L g s)) ψ = ψ
    rw [Ring.mul_inverse_cancel _ ha]
    rfl
  have force : (s ^ 2) • L s (t • v) + (g : ℂ) • (t • v) = (s ^ 2) • ψ := by
    have hgt : (g : ℂ) * t = s ^ 2 :=
      mul_div_cancel₀ _ (show (g : ℂ) ≠ 0 by exact_mod_cast hg.ne')
    conv_rhs => rw [← eq, smul_add]
    rw [map_smul, smul_smul (g : ℂ), hgt, add_comm]
  have hy := trace_response hs rfl force hb
  rw [← hy, inner_smul_right, ← mul_assoc]
  rfl

end Operators

/-! ## Examples

The converse construction supplies actual examples of the input hypotheses.
Its use of prescribed moments is independent of the forward sum rules.
-/

namespace Examples

/-- Realization of the spectral and endpoint data from a positive measure. -/
theorem realize (hp : ∀ᵐ w ∂ν, 0 < w) (h1 : Integrable (fun w => w⁻¹) ν)
    (h3 : Integrable (fun w => (w ^ 3)⁻¹) ν) (B : ℝ) :
    ∃ F, Spectrum ν F B ∧ StaticSlope F (B + ∫ w, w⁻¹ ∂ν) (∫ w, (w ^ 3)⁻¹ ∂ν) := by
  let F := fun t => B + ∫ w, w / (w ^ 2 + t) ∂ν
  have s : Spectrum ν F B := by
    refine ⟨hp, fun t ht => ?_, fun _ _ => rfl⟩
    refine h1.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [hp] with w hw
    rw [Real.norm_of_nonneg (by positivity)]
    have hd : 0 < w ^ 2 + t := by positivity
    field_simp
    linarith
  refine ⟨F, s, ?_⟩
  have hl : Tendsto (fun t => ∫ w, w⁻¹ / (w ^ 2 + t) ∂ν)
      (𝓝[>] 0) (𝓝 (∫ w, (w ^ 3)⁻¹ ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun t =>
      Measurable.aestronglyMeasurable (by fun_prop)) ?_ h3 ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < t at ht
      filter_upwards [hp] with w hw
      rw [Real.norm_of_nonneg (by positivity)]
      have hd : 0 < w ^ 2 + t := by positivity
      field_simp
      linarith
    · filter_upwards [hp] with w hw
      have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      have hd := (tendsto_const_nhds (x := w ^ 2)).add ht
      rw [add_zero] at hd
      have eq : (w ^ 3)⁻¹ = w⁻¹ / w ^ 2 := by field_simp
      rw [eq]
      exact tendsto_const_nhds.div hd (by positivity)
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (s.quotient_of_first ⟨h1, by ring⟩ ht).2

/-- An absolutely continuous band of positive Lebesgue measure. -/
theorem band :
    ∃ (F : ℝ → ℝ) (M D : ℝ), Spectrum (volume.restrict (Icc 1 2)) F 1 ∧
      StaticSlope F M D ∧ 1 < M ∧ 0 < D := by
  let ν := volume.restrict (Icc (1 : ℝ) 2)
  have hp : ∀ᵐ w ∂ν, 0 < w :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hw => one_pos.trans_le hw.1
  have h1 : Integrable (fun w => w⁻¹) ν :=
    (show ContinuousOn (fun w : ℝ => w⁻¹) (Icc 1 2) from
      continuousOn_id.inv₀ (fun _ hw => (one_pos.trans_le hw.1).ne')).integrableOn_Icc
  have h3 : Integrable (fun w => (w ^ 3)⁻¹) ν :=
    (show ContinuousOn (fun w : ℝ => (w ^ 3)⁻¹) (Icc 1 2) from
      (continuousOn_id.pow 3).inv₀ (fun _ hw =>
        pow_ne_zero _ (one_pos.trans_le hw.1).ne')).integrableOn_Icc
  have hν : ν ≠ 0 := by
    intro hz
    have h := congrArg (fun μ : Measure ℝ => μ univ) hz
    norm_num [ν, Real.volume_Icc] at h
  have pos {f : ℝ → ℝ} (hf : Integrable f ν) (hn : ∀ᵐ w ∂ν, 0 < f w) :
      0 < ∫ w, f w ∂ν := by
    have he : 0 ≤ᵐ[ν] f := hn.mono fun _ hx => hx.le
    refine lt_of_le_of_ne (integral_nonneg_of_ae he) ?_
    intro hh
    have h := (integral_eq_zero_iff_of_nonneg_ae he hf).mp hh.symm
    have hf' : ∀ᵐ _ ∂ν, False := (hn.and h).mono fun _ hc => hc.1.ne hc.2.symm
    simp [ae_iff, hν] at hf'
  obtain ⟨F, s, hs⟩ := realize hp h1 h3 1
  exact ⟨F, _, _, s, hs, lt_add_of_pos_right _ (pos h1 (hp.mono fun _ hw => inv_pos.mpr hw)),
    pos h3 (hp.mono fun w hw => by positivity)⟩

/-- One unit point mass with independently computed endpoint data. -/
theorem single :
    Spectrum (Measure.dirac 1) (fun t => 1 + 1 / (1 + t)) 1 ∧
    StaticSlope (fun t => 1 + 1 / (1 + t)) 2 1 := by
  constructor
  · exact ⟨by simp, fun _ _ => integrable_dirac (by simp), fun t _ => by simp⟩
  · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add ht
    rw [add_zero] at h
    have hl := h.inv₀ one_ne_zero
    rw [inv_one] at hl
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    change 0 < t at ht'
    have he : 0 < 1 + t := by positivity
    field_simp
    ring

/-- The entire loss in the one-pole example is dark. -/
example :
    (2 / π * ∫ w in Ioi (0 : ℝ), w⁻¹ * (0 : ℝ)) = 2 - 1 - ∑' _ : Unit, (1 : ℝ) := by
  have h := single.1.dark_deficit single.2 (r := fun _ : Unit => 1)
    (m := fun _ => 1) (loss := fun _ => 0) (lam := fun _ => 1) (g := 1)
    (by simp) (Function.injective_of_subsingleton _) (by simp) (by simp)
  refine (h ?_ ?_ measurable_const (by simp)).2.2.1
  · intro i
    refine ⟨fun _ => 0, 0, tendsto_const_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε he
    change 0 < ε at he
    rw [integral_dirac]
    simp [boundaryKernel]
    field_simp
  · ext t ht
    rw [Measure.restrict_apply ht]
    simp [smooth, Measure.dirac_apply]

/-- A nonzero continuum profile even with just one relaxation rate. -/
example : (profile 2 (Measure.dirac 1)).real (Ioi 0) = 1 ∧
    (∫ x, probe 1 x ∂profile 2 (Measure.dirac 1)) = 1 / 2 := by
  have hp : ∀ᵐ τ ∂Measure.dirac (1 : ℝ), 0 < τ := by simp
  rw [(profile_mass (R := 2) (by norm_num) hp).2.2, profile_probe 2 hp one_pos]
  norm_num [measureReal_def]

/-- The whole migration theorem also specializes to a rigid one-mode family. -/
example (f : ℝ → ℝ) (hc : Continuous f) (C : ℝ) (hb : ∀ x, |f x| ≤ C) :
    Tendsto (fun a => ∫ x, f x ∂rescale (Measure.dirac 1) a) atTop
      (𝓝 (∫ x, f x ∂profile 1 0)) := by
  let A := fun _ t : ℝ => 1 + 1 / (1 + t)
  have d : DarcyFamily (fun _ => Measure.dirac 1) A 1 2 1 :=
    ⟨fun _ _ => single.1, fun _ _ => single.2⟩
  have S : ScaledForms A 2 1 1 0 (fun _ => Measure.dirac 1) := by
    refine ⟨one_pos, fun _ _ => inferInstance, by simp, ?_, by simp [measureReal_def]⟩
    intro a u ha hu
    simp only [A, regularized, integral_dirac]
    have hn : 0 < 1 + (a * u) ^ 2 := by positivity
    have hm : 0 < 1 + 1 * 1 / (a * u) ^ 2 := by positivity
    field_simp
    ring
  exact (d.migration S (by simp) zero_le_one (by norm_num [measureReal_def])).2 f hc C hb

/-- A nonzero fifth-order coefficient for an analytic scalar inverse map. -/
example :
    ∃ r : ℝ → ℝ, ContinuousAt r 0 ∧ ∀ᶠ w in 𝓝 (0 : ℝ),
      (mass 2 1 1 (fun s => (1 - s) • (1 : ℂ →L[ℂ] ℂ)) 1 (-Complex.I * Complex.ofReal w)).im =
        w ^ 5 + w ^ 6 * r w := by
  have h := quintic_loss (L := fun s => (1 - s) • (1 : ℂ →L[ℂ] ℂ))
    ((analyticAt_const.sub analyticAt_id).smul analyticAt_const)
    2 1 1 1 1 1 one_pos (e := fun _ => 0) continuousAt_const
  have he : ∀ᶠ s in 𝓝 (0 : ℂ), inner ℂ (1 : ℂ) (((1 - s) • (1 : ℂ →L[ℂ] ℂ)) 1) =
      ((1 : ℝ) : ℂ) - s * ((1 : ℝ) : ℂ) + s ^ 2 * (0 : ℂ) := by
    filter_upwards with s
    change inner ℂ (1 : ℂ) ((1 - s) • (1 : ℂ)) = _
    simp
  simpa using h he

end Examples

end Sloshing.Dissipation
