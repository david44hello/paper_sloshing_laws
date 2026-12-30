-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Damping
public import Sloshing.Signature

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Sloshing


open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Given the Stieltjes test on a kernel vector, compare its actual
pencil derivative with the signature of the scalar pencil. The real
parameter runs through the negative point in increasing order. -/
theorem signature_on_vector
    {u d a c K : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {T : ℝ → E →L[ℂ] E} {B : E →L[ℂ] E} {v : E}
    (hu : 0 < u) (hd : 0 < d) (hgap : ∀ᵐ t ∂μ, d ≤ |t - u|)
    (ha : 0 < a) (hc : 0 < c) (hK : K < 9) (hm : μ.real univ ≤ (K - 1) * a)
    (htest : ∀ᶠ x in 𝓝 (-u), (⟪v, T x v⟫_ℂ).re = c * realPencil μ a x)
    (hdiff : HasDerivAt (fun x => T x v) (B v) (-u)) (hker : T (-u) v = 0) :
    0 < (⟪v, B v⟫_ℂ).re := by
  have hz := htest.self_of_nhds
  rw [hker, inner_zero_right, Complex.zero_re] at hz
  have hr := (mul_eq_zero.mp hz.symm).resolve_left hc.ne'
  have hs := positive_signature hu hd hgap hr (by nlinarith)
  have hh := (realPencil_deriv a hu hd hgap).2
  have hleft : HasDerivAt (fun x => (⟪v, T x v⟫_ℂ).re) (⟪v, B v⟫_ℂ).re (-u) := by
    let f : E →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ v).restrictScalars ℝ)
    exact f.hasFDerivAt.comp_hasDerivAt _ hdiff
  have he := hleft.unique ((hh.const_mul c).congr_of_eventuallyEq htest)
  rw [he, ← hh.deriv]
  exact mul_pos hc hs

/-- Positive signature excludes every Jordan chain of length two or more,
without assuming that the kernel is one-dimensional. -/
theorem no_chain {A B : E →L[ℂ] E} (hA : A.toLinearMap.IsSymmetric)
    (hs : ∀ v ≠ 0, A v = 0 → 0 < (⟪v, B v⟫_ℂ).re)
    {v : E} (hv : v ≠ 0) (hker : A v = 0) (w : E) :
    A w + B v ≠ 0 := by
  intro h
  have hsym : ⟪v, A w⟫_ℂ = ⟪A v, w⟫_ℂ := (hA v w).symm
  have he := congrArg (fun x => ⟪v, x⟫_ℂ) h
  simp only [inner_add_right, hsym, hker, inner_zero_left, zero_add, inner_zero_right] at he
  have := hs v hv hker
  rw [he, Complex.zero_re] at this
  exact lt_irrefl _ this

/-- Positive real arguments have strictly positive pencil value, including
when the relaxation measure has no mass. -/
theorem positive_axis {μ : Measure ℝ} {a x : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hp : ∀ᵐ t ∂μ, 0 ≤ t) : modePencil μ a x ≠ 0 := by
  have hi : 0 ≤ ∫ t, x / (x+t) ∂μ :=
    integral_nonneg_of_ae (hp.mono fun t ht => div_nonneg hx.le (add_pos_of_pos_of_nonneg hx ht).le)
  have he : modePencil μ a x = (↑(realPencil μ a x) : ℂ) := by
    unfold modePencil realPencil
    push_cast
    rw [← integral_complex_ofReal]
    simp
  rw [he, Complex.ofReal_ne_zero]
  unfold realPencil
  positivity

/-- Exclusion of spectrum from the open disk and wedge in Law 3.2(a).
At a singular point the Fredholm input supplies a kernel vector. Each test
uses the corresponding normalised energy and finite relaxation measure. -/
theorem cut_plane_exclusion {s : ℂ} {L K : ℝ} (hL : 0 < L)
    (A : E →L[ℂ] E) (hs : s ∈ Complex.slitPlane)
    (hFred : ¬IsUnit A → ∃ v ≠ 0, A v = 0)
    (htest : ∀ v ≠ 0, ∃ (a κ c : ℝ) (μ : Measure ℝ), IsFiniteMeasure μ ∧
      (∀ᵐ t ∂μ, 0 ≤ t) ∧ L ≤ a ∧ κ ≤ K ∧ c ≠ 0 ∧ μ.real univ = (κ - 1) * a ∧
      ⟪v, A v⟫_ℂ = c * modePencil μ a s)
    (hex : ‖s‖ < Real.sqrt L ∨ (Real.sqrt K - 1) / 2 < -s.re / ‖s‖) :
    IsUnit A := by
  by_contra hnu
  obtain ⟨v, hv, he⟩ := hFred hnu
  obtain ⟨a, κ, c, μ, hf, hp, ha, hk, hc, hm, h⟩ := htest v hv
  rw [he, inner_zero_right] at h
  have hr := (mul_eq_zero.mp h.symm).resolve_left (Complex.ofReal_ne_zero.mpr hc)
  by_cases him : s.im = 0
  · have hpos : 0 < s.re := hs.resolve_right (not_not.mpr him)
    have es : (↑s.re : ℂ) = s := Complex.ext rfl (by simpa using him.symm)
    exact positive_axis (hL.trans_le ha) hpos hp (by rwa [es])
  obtain ⟨-, hz, hz', hlow, -⟩ := damping_ceiling hp (hL.trans_le ha) him hr hm hk
  rcases hex with hl | hu
  · exact (not_lt_of_ge ((Real.sqrt_le_iff.mpr ⟨norm_nonneg s, ha.trans hlow⟩))) hl
  · exact (not_lt_of_ge (hz.trans hz')) hu

/-- A single relaxation time with positive mass attains the ceiling at
spread four. The damping ratio is one half. -/
theorem sharp_oscillatory_example :
    ∃ (μ : Measure ℝ) (s : ℂ), IsFiniteMeasure μ ∧ (∀ᵐ t ∂μ, 0 < t) ∧
      μ.real univ = (4 - 1) * 2 ∧ s.im ≠ 0 ∧ modePencil μ 2 s = 0 ∧
      -s.re / ‖s‖ = (Real.sqrt 4 - 1) / 2 := by
  let s : ℂ := ⟨-1, Real.sqrt 3⟩
  have hs : s.im ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsr : s.re = -1 := rfl
  have hsn : ‖s‖ = 2 := by
    have h : ‖s‖ ^ 2 = 4 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hsr]
      nlinarith
    nlinarith [norm_nonneg s]
  have hne : s + 4 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num [hsr] at this
  refine ⟨(6 : ENNReal) • Measure.dirac (4 : ℝ), s, ⟨by norm_num⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact Measure.ae_smul_measure (by simp) _
  · norm_num [Measure.real_def]
  · intro h
    rw [h] at hs
    norm_num at hs
  · simp only [modePencil]
    norm_num [integral_smul_measure, integral_dirac, Complex.real_smul]
    field_simp
    apply Complex.ext <;> simp [pow_succ, hsr] <;> nlinarith [hs, congrArg (· * s.im) hs]
  · rw [hsn, hsr]
    norm_num


/-- At spread nine the strict signature conclusion fails. The mass is
positive and the root lies a distance six from the only relaxation pole. -/
theorem critical_signature_example :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ t ∂μ, 6 ≤ |t - 3|) ∧
      μ.real univ = (9 - 1) * 3 ∧ realPencil μ 3 (-3) = 0 ∧
      deriv (realPencil μ 3) (-3) = 0 := by
  let μ : Measure ℝ := (24 : ENNReal) • Measure.dirac 9
  have : IsFiniteMeasure μ := ⟨by norm_num [μ]⟩
  have hg : ∀ᵐ t ∂μ, 6 ≤ |t - 3| := Measure.ae_smul_measure (by norm_num) _
  refine ⟨μ, inferInstance, hg, ?_, ?_, ?_⟩
  · norm_num [μ, Measure.real_def]
  · norm_num [realPencil, μ, integral_smul_measure]
  · rw [(realPencil_deriv 3 (by norm_num) (by norm_num) hg).2.deriv]
    norm_num [μ, integral_smul_measure]

/-- A strictly positive signature at spread four. -/
theorem regular_signature_example :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ t ∂μ, 2 ≤ |t - 2|) ∧
      μ.real univ = (4 - 1) * 2 ∧ realPencil μ 2 (-2) = 0 ∧
      deriv (realPencil μ 2) (-2) = 2 := by
  let μ : Measure ℝ := (6 : ENNReal) • Measure.dirac 4
  have : IsFiniteMeasure μ := ⟨by norm_num [μ]⟩
  have hg : ∀ᵐ t ∂μ, 2 ≤ |t - 2| := Measure.ae_smul_measure (by norm_num) _
  refine ⟨μ, inferInstance, hg, ?_, ?_, ?_⟩
  · norm_num [μ, Measure.real_def]
  · norm_num [realPencil, μ, integral_smul_measure]
  · rw [(realPencil_deriv 2 (by norm_num) (by norm_num) hg).2.deriv]
    norm_num [μ, integral_smul_measure]

end Sloshing
