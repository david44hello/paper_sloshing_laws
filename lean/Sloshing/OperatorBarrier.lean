-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Master
public import Sloshing.Barrier

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Sloshing

/-! # Damping bounds directly on the rescaled operator pencil

Write y = (1+sK)⁻¹ Cv and w = Ky. The two relevant moments are the
quadratic pairing of y with w and the squared norm of w. All estimates
are on the original Hilbert spaces. -/

namespace OperatorBarrier

open Master ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {K : H →L[ℂ] H} {C : F →L[ℂ] H} {R : F →L[ℂ] F}
    {g : ℝ} {s : ℂ} {v : F}

theorem pencil_test (K : H →L[ℂ] H) (C : F →L[ℂ] H) (R : F →L[ℂ] F)
    (g : ℝ) (s : ℂ) (v : F) :
    ⟪v, pencil K C R g s v⟫_ℂ =
      g * ((‖v‖^2 : ℝ) + s * ⟪C v, K (Master.resolvent K s (C v))⟫_ℂ) +
      s ^ 2 * ⟪v, R v⟫_ℂ := by
  rw [pencil, add_apply, smul_apply, smul_apply, inner_add_right, inner_smul_right,
    inner_smul_right]
  change (g : ℂ) * ⟪v, v + adjoint C (s • K (Master.resolvent K s (C v)))⟫_ℂ + _ = _
  rw [inner_add_right, self_pair, adjoint_inner_right, inner_smul_right]

private theorem algebra {a m d u r w p : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hr : 0 < r) (hw : 0 ≤ w)
    (h1 : r^2 * d = a + r^2 * w) (h2 : p = 2*u*d)
    (hcs : (p - u*w)^2 + (r^2-u^2)*w^2 ≤ m*w) :
    let α := a / (r^2 * d)
    let κ := 1 + m / a
    α ≤ 1 ∧ 4 * α * (u / r)^2 ≤ (1-α)*(κ*α-1) := by
  have h3 : r^2 * d - a = r^2 * w := by linarith
  have h4 : 4 * d * u^2 * (d-w) ≤ w * (m-r^2*w) := by
    rw [h2] at hcs
    linarith only [hcs]
  have he : a = r^2 * (d-w) := by linarith
  have hd' : 0 < r^2 * d := by positivity
  refine ⟨(div_le_one hd').mpr (by nlinarith [mul_nonneg (sq_nonneg r) hw]), ?_⟩
  field_simp
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left h4 (sq_nonneg r)]

/-- The master inequality without a spectral-measure hypothesis. -/
theorem operator_moments (hk : K.IsPositive) (hg : 0 < g)
    (hi : s.im ≠ 0) (hv : v ≠ 0) {d : ℝ} (hd : 0 < d) (hdv : ⟪v, R v⟫_ℂ = d)
    (hroot : pencil K C R g s v = 0) :
    let α := g * ‖v‖ ^ 2 / (‖s‖ ^ 2 * d)
    let κ := 1 + g * ‖C v‖ ^ 2 / (g * ‖v‖ ^ 2)
    s.re ≤ 0 ∧ α ≤ 1 ∧ 4 * α * (-s.re/‖s‖)^2 ≤ (1-α)*(κ*α-1) := by
  let x := C v
  let y := Master.resolvent K s x
  let w := K y
  have hunit := resolvent_unit hk (s := s) (Or.inr hi)
  have hx : y + s • w = x := resolvent_eq hunit x
  obtain ⟨b, hb, hy⟩ := positive_pair hk y
  have he : ⟪x, w⟫_ℂ = (b : ℂ) + conj s * (‖w‖^2 : ℝ) := by
    rw [← hx, inner_add_left, inner_smul_left, self_pair]
    exact congrArg (· + _) hy
  have eq := pencil_test K C R g s v
  rw [hroot, inner_zero_right, hdv, he] at eq
  have him := congrArg Complex.im eq
  have hre := congrArg Complex.re eq
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.zero_im,
    Complex.zero_re, Complex.ofReal_im, Complex.ofReal_re, Complex.conj_im, Complex.conj_re,
    sq s, zero_mul, mul_zero, sub_zero, add_zero, zero_add] at him hre
  have hx' : g * b = 2 * -s.re * d := by
    apply mul_left_cancel₀ hi
    linarith only [him]
  have hr : 0 < ‖s‖ := norm_pos_iff.mpr (fun e => hi (by rw [e]; rfl))
  have hn : ‖s‖ ^ 2 = s.re^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hv' := norm_pos_iff.mpr hv
  have hm : ‖s‖^2 * d = g * ‖v‖^2 + ‖s‖^2 * (g * ‖w‖^2) := by
    rw [hn]
    linarith only [hre, congrArg (s.re * ·) hx']
  have hc := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm x w (𝕜 := ℂ)) 2
  rw [he, Complex.sq_norm, Complex.normSq_apply, mul_pow] at hc
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re, Complex.conj_im, Complex.conj_re] at hc
  have hcs : (g*b - -s.re*(g*‖w‖^2))^2 + (‖s‖^2 - (-s.re)^2)*(g*‖w‖^2)^2 ≤
      g*‖x‖^2 * (g*‖w‖^2) := by
    rw [hn]
    linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg g)]
  exact ⟨by nlinarith [mul_nonneg hg.le hb],
    algebra (by positivity) hd hr (by positivity) hm hx' hcs⟩

/-- A pointwise spread bound on the coupling excludes the open angular
wedge and the disk from the spectrum of the full operator pencil. No
eigenbasis for the relaxation operator is required. -/
theorem spectrum_barrier (hk : K.IsPositive) (hg : 0 < g)
    (hc : IsCompactOperator R) {L κ : ℝ} (_hl : 0 < L)
    (hR : ∀ v ≠ 0, ∃ d : ℝ, 0 < d ∧ ⟪v, R v⟫_ℂ = d ∧ L * d ≤ g * ‖v‖^2)
    (hC : ∀ v, ‖C v‖ ^ 2 ≤ (κ - 1) * ‖v‖ ^ 2)
    (hs : s ∈ Complex.slitPlane) (hn : ¬ IsUnit (pencil K C R g s)) :
    s.im ≠ 0 ∧ s.re ≤ 0 ∧ Real.sqrt L ≤ ‖s‖ ∧
    -s.re / ‖s‖ ≤ (Real.sqrt κ - 1) / 2 ∧
    (s.re < 0 → L < ‖s‖ ^ 2 ∧ ∃ v ≠ 0, ∃ d : ℝ, 0 < d ∧ ⟪v, R v⟫_ℂ = d ∧
      ‖s‖ ^ 2 * d < g * (‖v‖ ^ 2 + ‖C v‖ ^ 2)) := by
  obtain ⟨-, v, hv, hker⟩ := pencil_eigen C hk hg hc hs hn
  obtain ⟨d, hd, he, hlow⟩ := hR v hv
  have hvp := norm_pos_iff.mpr hv
  have hi : s.im ≠ 0 := by
    intro him
    have hpos := hs.resolve_right (not_not.mpr him)
    have ha := material_sector K C hk hs (p := 1) (by simp) (by simpa using hpos) v
    rw [one_mul] at ha
    have hzero : ⟪v, pencil K C R g s v⟫_ℂ = 0 := by rw [hker, inner_zero_right]
    rw [pencil, add_apply, smul_apply, smul_apply, inner_add_right,
      inner_smul_right, inner_smul_right, he] at hzero
    have h := congrArg Complex.re hzero
    simp only [sq s, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      him, mul_zero, zero_mul, sub_zero, Complex.zero_re] at h
    have hma := (sq_pos_of_pos hvp).trans_le ha
    exact (add_pos (mul_pos hg hma) (mul_pos (mul_pos hpos hpos) hd)).ne' h
  obtain ⟨hr, hα, hm⟩ := operator_moments hk hg hi hv hd he hker
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr (fun e => hi (by rw [e]; rfl))
  have hden : 0 < ‖s‖ ^ 2 * d := by positivity
  have hvd : 0 < g * ‖v‖ ^ 2 := by positivity
  have hratio : 1 ≤ 1 + g * ‖C v‖ ^ 2 / (g * ‖v‖ ^ 2) :=
    le_add_of_nonneg_right (by positivity)
  have hb : 1 + g * ‖C v‖ ^ 2 / (g * ‖v‖ ^ 2) ≤ κ := by
    rw [← le_sub_iff_add_le', div_le_iff₀ hvd]
    linarith only [mul_le_mul_of_nonneg_left (hC v) hg.le]
  obtain ⟨hζ, hp⟩ := optimise_ceiling (div_pos hvd hden) hα hratio hm
  refine ⟨hi, hr, Real.sqrt_le_iff.mpr ⟨hsn.le, (mul_le_mul_iff_left₀ hd).mp
    (hlow.trans ((div_le_one hden).mp hα))⟩, ?_, ?_⟩
  · linarith only [hζ, Real.sqrt_le_sqrt hb]
  intro hneg
  obtain ⟨ha', hm'⟩ := hp (div_pos (neg_pos.mpr hneg) hsn)
  refine ⟨(mul_lt_mul_iff_left₀ hd).mp (hlow.trans_lt ((div_lt_one hden).mp ha')),
    v, hv, d, hd, he, ?_⟩
  rw [← mul_div_assoc, one_lt_div hden, add_mul, one_mul, div_mul_cancel₀ _ hvd.ne'] at hm'
  linarith

omit [CompleteSpace H] in
/-- A divided difference at a real regular point. The complex parameter t
can approach from any direction. -/
private theorem pore_change {r : ℝ} (x : H) (hk : K.IsPositive)
    (hr : IsUnit (1 + (r : ℂ) • K)) {t : ℂ} (ht : IsUnit (1 + t • K)) :
    let y := Master.resolvent K r x
    let z := Master.resolvent K t x
    t * ⟪x, K z⟫_ℂ = r * ⟪x, K y⟫_ℂ + (t-r) * ⟪y, K z⟫_ℂ := by
  intro y z
  have hy : y + (r : ℂ) • K y = x := resolvent_eq hr x
  have hz : z + t • K z = x := resolvent_eq ht x
  have he : ⟪x, K z⟫_ℂ = ⟪y, K z⟫_ℂ + (r : ℂ) * ⟪K y, K z⟫_ℂ := by
    rw [← hy, inner_add_left, inner_smul_left, Complex.conj_ofReal]
  have hreal : ⟪x, K y⟫_ℂ = ⟪K y, x⟫_ℂ := by
    rw [← hy, inner_add_left, inner_add_right, inner_smul_right, inner_smul_left,
      Complex.conj_ofReal, show ⟪K y, y⟫_ℂ = ⟪y, K y⟫_ℂ from hk.isSymmetric y y]
  have hf : ⟪x, K y⟫_ℂ = ⟪y, K z⟫_ℂ + t * ⟪K y, K z⟫_ℂ := by
    rw [hreal, ← hz, inner_add_right, inner_smul_right, show ⟪K y, z⟫_ℂ = ⟪y, K z⟫_ℂ from hk.isSymmetric y z]
  rw [he, hf]
  ring

theorem pore_deriv {r : ℝ} (x : H) (hk : K.IsPositive)
    (hr : IsUnit (1 + (r : ℂ) • K)) :
    let y := Master.resolvent K r x
    HasDerivAt (fun t : ℂ => t * ⟪x, K (Master.resolvent K t x)⟫_ℂ) ⟪y, K y⟫_ℂ (r : ℂ) := by
  intro y
  let f := fun t : ℂ => ⟪y, K (Master.resolvent K t x)⟫_ℂ
  have hf : DifferentiableAt ℂ f (r : ℂ) := by
    have hv : AnalyticAt ℂ (fun z => Master.resolvent K z x) (r : ℂ) :=
      ((ContinuousLinearMap.apply ℂ H x).analyticAt _).comp (resolvent_analytic hr)
    exact ((innerSL ℂ y).differentiableAt.comp _ (K.differentiableAt.comp _ hv.differentiableAt))
  have hd := (((hasDerivAt_id' (r : ℂ)).sub_const (r : ℂ)).mul hf.hasDerivAt).const_add
    ((r : ℂ) * ⟪x, K y⟫_ℂ)
  simp only [sub_self, one_mul, zero_mul, add_zero] at hd
  apply hd.congr_of_eventuallyEq
  have hc : ContinuousAt (fun t : ℂ => 1 + t • K) (r : ℂ) := by fun_prop
  filter_upwards [hc.eventually (Units.isOpen.eventually_mem hr)] with t ht
  exact pore_change x hk hr ht

/-- The derivative is evaluated on the same vector as the original
quadratic test, without a choice of eigenvector branch. -/
theorem quadratic_deriv {r : ℝ} (C : F →L[ℂ] H) (R : F →L[ℂ] F) (g : ℝ)
    (v : F) (hk : K.IsPositive) (hr : IsUnit (1 + (r : ℂ) • K)) :
    let y := Master.resolvent K r (C v)
    HasDerivAt (fun t => ⟪v, pencil K C R g t v⟫_ℂ)
      ((g : ℂ) * ⟪y, K y⟫_ℂ + 2*r * ⟪v, R v⟫_ℂ) (r : ℂ) := by
  intro y
  have h1 := ((pore_deriv (C v) hk hr).const_add (↑(‖v‖^2 : ℝ) : ℂ)).const_mul (g : ℂ)
  have h2 := ((hasDerivAt_id' (r : ℂ)).pow 2).mul_const ⟪v, R v⟫_ℂ
  simp_rw [pencil_test]
  simpa [Pi.pow_def, Pi.add_def, y] using h1.add h2

/-- In a regular negative kernel direction, the derivative is bounded
below in terms of the coupling alone. -/
theorem signature_estimate {u : ℝ} (_hu : 0 < u)
    (hk : K.IsPositive) (hR : R.IsPositive) (hg : 0 < g)
    (hr : IsUnit (1 + (↑(-u) : ℂ) • K))
    (hker : pencil K C R g (-u) v = 0) :
    g * (2 * ‖v‖ ^ 2 - ‖C v‖ ^ 2 / 4) ≤
      u * (⟪v, deriv (pencil K C R g) (↑(-u) : ℂ) v⟫_ℂ).re := by
  let x := C v
  let y := Master.resolvent K (↑(-u) : ℂ) x
  let w := K y
  have hx : y + (↑(-u) : ℂ) • w = x := resolvent_eq hr x
  obtain ⟨b, -, hy⟩ := positive_pair hk y
  obtain ⟨d, -, he⟩ := positive_pair hR v
  have hp : ⟪x, w⟫_ℂ = (b : ℂ) - u * (‖w‖^2 : ℝ) := by
    rw [← hx, inner_add_left, inner_smul_left, self_pair, Complex.conj_ofReal,
      Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg, show ⟪y, w⟫_ℂ = b from hy]
  have hker' : pencil K C R g (↑(-u) : ℂ) v = 0 := by simpa using hker
  have eq := pencil_test K C R g (↑(-u) : ℂ) v
  rw [hker', inner_zero_right, he, hp] at eq
  have eq' : 0 = g * (‖v‖^2 + -u * (b - u * ‖w‖^2)) + (-u)^2*d := by
    exact_mod_cast eq
  have hineq : 0 ≤ ‖x‖^2 - 4*u*b + 8*u^2*‖w‖^2 := by
    have hcs := sq_nonneg ‖x - ((2*u : ℝ) : ℂ) • w‖
    rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, inner_smul_right, hp, norm_smul] at hcs
    simp only [Complex.mul_re, Complex.ofReal_im, Complex.sub_re, Complex.ofReal_re,
      Complex.norm_real, Real.norm_eq_abs, zero_mul, sub_zero,
      mul_pow, sq_abs] at hcs
    linarith only [hcs]
  have hdiff := (pencil_analytic K C R g hr).differentiableAt.hasDerivAt
  let f := (innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ F v)
  have hv := f.hasFDerivAt.comp_hasDerivAt _ hdiff
  have hd : ⟪v, deriv (pencil K C R g) (↑(-u) : ℂ) v⟫_ℂ =
      (g : ℂ) * b + 2 * (↑(-u) : ℂ) * d := by
    have hm := quadratic_deriv C R g v hk hr
    dsimp only at hm
    rw [he, show ⟪y, K y⟫_ℂ = b from hy] at hm
    exact hv.unique hm
  rw [hd]
  norm_num [Complex.add_re, Complex.mul_re]
  unfold x at hineq
  linarith only [eq', mul_nonneg hg.le hineq]

theorem regular_signature {u : ℝ} (hu : 0 < u) (hk : K.IsPositive)
    (hR : R.IsPositive) (hg : 0 < g) (hr : IsUnit (1 + (↑(-u) : ℂ) • K))
    (hC : ‖C‖^2 < 8) (hv : v ≠ 0) (hker : pencil K C R g (-u) v = 0) :
    0 < (⟪v, deriv (pencil K C R g) (↑(-u) : ℂ) v⟫_ℂ).re := by
  have hupp := pow_le_pow_left₀ (norm_nonneg _) (C.le_opNorm v) 2
  rw [mul_pow] at hupp
  have hp := mul_lt_mul_of_pos_right hC (sq_pos_of_pos (norm_pos_iff.mpr hv))
  have hlow : 0 < 2 * ‖v‖ ^ 2 - ‖C v‖ ^ 2 / 4 := by linarith only [hp, hupp]
  exact pos_of_mul_pos_right
    ((mul_pos hg hlow).trans_le (signature_estimate hu hk hR hg hr hker)) hu.le

/-- The regular real pencil is symmetric, including at rays meeting
a gap of the relaxation spectrum. -/
theorem real_symmetric (C : F →L[ℂ] H) (g : ℝ)
    (hk : K.IsPositive) (hR : R.IsPositive) {r : ℝ}
    (hr : IsUnit (1 + (r : ℂ) • K)) : (pencil K C R g r).toLinearMap.IsSymmetric := by
  intro v w
  let y := Master.resolvent K r (C v)
  let z := Master.resolvent K r (C w)
  have hy : y + (r : ℂ) • K y = C v := resolvent_eq hr _
  have hz : z + (r : ℂ) • K z = C w := resolvent_eq hr _
  have h : ⟪K y, C w⟫_ℂ = ⟪C v, K z⟫_ℂ := by
    rw [← hz, ← hy, inner_add_left, inner_add_right, inner_smul_right, inner_smul_left,
      Complex.conj_ofReal, show ⟪K y, z⟫_ℂ = ⟪y, K z⟫_ℂ from hk.isSymmetric y z]
  change ⟪pencil K C R g r v, w⟫_ℂ = ⟪v, pencil K C R g r w⟫_ℂ
  simp only [pencil, material, add_apply, smul_apply, comp_apply,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    map_pow, adjoint_inner_left, adjoint_inner_right, show ⟪R v, w⟫_ℂ = ⟪v, R w⟫_ℂ from
      hR.isSymmetric v w]
  exact congrArg (fun z => (g : ℂ) * (⟪v, w⟫_ℂ + (r : ℂ) * z) +
    (r : ℂ) ^ 2 * ⟪v, R w⟫_ℂ) h

/-- Law 3.2(b) on the bounded pencil. Every nonzero kernel vector has
positive signature and cannot start a nontrivial Jordan chain. -/
theorem no_overdamping {u : ℝ} (hu : 0 < u) (hk : K.IsPositive)
    (hR : R.IsPositive) (hg : 0 < g) (hr : IsUnit (1 + (↑(-u) : ℂ) • K))
    {κ : ℝ} (hκ : κ < 9) (hC : ‖C‖ ^ 2 ≤ κ - 1)
    (hv : v ≠ 0) (hker : pencil K C R g (↑(-u) : ℂ) v = 0) :
    0 < (⟪v, deriv (pencil K C R g) (↑(-u) : ℂ) v⟫_ℂ).re ∧
    ∀ w, pencil K C R g (↑(-u) : ℂ) w +
      deriv (pencil K C R g) (↑(-u) : ℂ) v ≠ 0 := by
  have hp (x : F) (hx : x ≠ 0) (he : pencil K C R g (↑(-u) : ℂ) x = 0) :
      0 < (⟪x, deriv (pencil K C R g) (↑(-u) : ℂ) x⟫_ℂ).re :=
    regular_signature hu hk hR hg hr (by linarith) hx (by simpa using he)
  exact ⟨hp v hv hker, no_chain (real_symmetric C g hk hR hr) hp hv hker⟩

end OperatorBarrier

end Sloshing
