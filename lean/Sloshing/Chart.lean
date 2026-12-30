-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Geometry

public import Sloshing.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real
namespace Sloshing.Chart

/-! ## Distance cutoff for a submerged slit -/

private theorem scale_lipschitz {X : Type*} [PseudoMetricSpace X] {f : X → ℝ}
    {K : ℝ≥0} (hf : LipschitzWith K f) {d : ℝ} (hd : 0 < d) :
    LipschitzWith ⟨K / d, div_nonneg K.coe_nonneg hd.le⟩ (fun x => f x / d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hd, ← Real.dist_eq]
  change _ ≤ (K : ℝ) / d * _
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hf.dist_le_mul x y) hd.le

section Distance
variable {X : Type*} [NormedAddCommGroup X]

theorem separation {F S : Set X} (hc : IsCompact F) (hf : F.Nonempty)
    (hs : S.Nonempty) (h : Disjoint F (closure S)) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ F, d ≤ Metric.infDist x S := by
  obtain ⟨p, hp, hm⟩ := hc.exists_isMinOn hf
    (Metric.continuous_infDist_pt (s := S)).continuousOn
  exact ⟨_, (Metric.infDist_pos_iff_notMem_closure hs).mp (Set.disjoint_left.mp h hp),
    fun _ hx => hm hx⟩

variable {S : Set X} {d : ℝ}

theorem eta_zero {x : X} (h : x ∈ closure S) : eta S d x = 0 := by
  simp [eta, Metric.infDist_zero_of_mem_closure h]

theorem eta_one (hd : 0 < d) {x : X} (h : d ≤ Metric.infDist x S) :
    eta S d x = 1 := min_eq_right ((one_le_div hd).mpr h)

theorem eta_range (hd : 0 < d) (S : Set X) (x : X) : eta S d x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min (div_nonneg Metric.infDist_nonneg hd.le) zero_le_one, min_le_right _ _⟩

theorem eta_lipschitz (S : Set X) (hd : 0 < d) :
    LipschitzWith ⟨1 / d, by positivity⟩ (eta S d) :=
  (scale_lipschitz (Metric.lipschitz_infDist_pt (s := S)) hd).min_const _

variable [NormedSpace ℝ X]

theorem eta_gradient (S : Set X) (hd : 0 < d) (x : X) :
    ‖fderiv ℝ (eta S d) x‖ ≤ 1 / d :=
  norm_fderiv_le_of_lipschitz ℝ (eta_lipschitz S hd)

/-- The trial rule expresses Sobolev multiplication, gluing across the
slit and the unbaffled Dirichlet principle. The two product terms are
specified almost everywhere. Their norm estimates are conclusions. -/
theorem submerged [MeasurableSpace X] {μ : Measure X} {F : Set X} {U C : ℝ}
    (hd : 0 < d) (hsep : ∀ x ∈ F, d ≤ Metric.infDist x S)
    (φ : Lp ℝ 2 μ) (v : Lp (X →L[ℝ] ℝ) 2 μ) (hp : ‖φ‖ ≤ C * ‖v‖)
    (trial : ∀ (f : X → ℝ) (K : ℝ≥0), LipschitzWith K f →
      (∀ x ∈ closure S, f x = 0) → (∀ x ∈ F, f x = 1) →
      ∃ A B : Lp (X →L[ℝ] ℝ) 2 μ, (∀ᵐ x ∂μ, A x = f x • v x) ∧
        (∀ᵐ x ∂μ, B x = φ x • fderiv ℝ f x) ∧ U ≤ ‖A + B‖ ^ 2) :
    U ≤ 2 * (1 + C ^ 2 / d ^ 2) * ‖v‖ ^ 2 := by
  obtain ⟨A, B, hA, hB, hu⟩ := trial _ _ (eta_lipschitz S hd) (fun _ h => eta_zero h)
    (fun x hx => eta_one hd (hsep x hx))
  apply submerged_cutoff hd v A B hu
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hA] with x hx
    obtain ⟨hl, hr⟩ := eta_range hd S x
    rw [hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg hl]
    exact mul_le_of_le_one_left (norm_nonneg _) hr
  · apply le_trans _ hp
    rw [← abs_of_pos hd, ← Real.norm_eq_abs, ← norm_smul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hB, Lp.coeFn_smul d B] with x hx hy
    simp only [hy, Pi.smul_apply, hx, norm_smul, Real.norm_eq_abs d, abs_of_pos hd]
    calc
      _ ≤ d * (‖φ x‖ * (1 / d)) := by gcongr; exact eta_gradient S hd x
      _ = _ := by field_simp

end Distance

/-! ## Vertical cutoff and the weak boundary term -/

namespace Layer

variable {r z : ℝ}

theorem chi_zero (hr : 0 < r) (hz : z ≤ -r) : chi r z = 0 := by
  exact max_eq_left (by linarith [(div_le_iff₀ hr).mpr (show z ≤ -1 * r by linarith)])

theorem chi_range (hr : 0 < r) (hz : z ≤ 0) : chi r z ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by linarith [div_nonpos_of_nonpos_of_nonneg hz hr.le])⟩

theorem chi_lipschitz (hr : 0 < r) :
    ∃ K : ℝ≥0, LipschitzWith K (chi r) := by
  have h : LipschitzWith 1 (fun z : ℝ => r + z) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp
  have h' : chi r = fun z => max 0 ((r + z) / r) := by
    ext z
    rw [chi, add_div, div_self hr.ne']
  rw [h']
  exact ⟨_, (scale_lipschitz h hr).const_max 0⟩

theorem weight_lipschitz (hr : 0 < r) :
    ∃ K : ℝ≥0, LipschitzWith K (weight r) := by
  obtain ⟨_, h⟩ := chi_lipschitz hr
  exact ⟨_, scale_lipschitz h hr⟩

theorem derivative (hr : 0 < r) (hz : z ≠ -r) :
    HasDerivAt (chi r) (slope r z) z := by
  rcases hz.lt_or_gt with h | h
  · rw [slope, ite_eq_right h.not_gt]
    refine (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with t ht using chi_zero hr ht.le
  · rw [slope, ite_eq_left h]
    refine (((hasDerivAt_id' z).div_const r).const_add 1).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with t ht
    exact max_eq_right (by linarith [(lt_div_iff₀ hr).mpr (show -1 * r < t by linarith)])

theorem chi_derivative (hr : 0 < r) :
    ∀ᵐ z ∂volume, HasDerivAt (chi r) (slope r z) z := by
  have h : ∀ᵐ z : ℝ ∂volume, z ≠ -r := by simp [ae_iff]
  filter_upwards [h] with z hz
  exact derivative hr hz

theorem weight_derivative (hr : 0 < r) :
    ∀ᵐ z ∂volume, HasDerivAt (weight r) (slope r z / r) z :=
  (chi_derivative hr).mono fun _ h => h.div_const r

/-- Vertical derivative of the boundary flux on each side of the kink. -/
theorem flux_derivative (hr : 0 < r) (hz : z ≠ -r) {f : ℝ → ℝ} {b : ℝ}
    (hf : HasDerivAt f b z) :
    HasDerivAt (fun t => weight r t * f t ^ 2)
      (slope r z / r * f z ^ 2 + weight r z * (2 * f z * b)) z := by
  have h := ((derivative hr hz).div_const r).mul (hf.pow 2)
  simpa [weight, Pi.pow_def, Pi.mul_def] using h

theorem density_identity (hr : 0 < r) (z u h v : ℝ) :
    trialDensity r z u h v - interior r z h v =
      slope r z / r * u ^ 2 + weight r z * (2 * u * v) := by
  unfold trialDensity interior energy weight slope
  split
  next => ring
  next ha => rw [chi_zero hr (le_of_not_gt ha)]; ring

variable {X W F : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace F]

variable {μ : Measure X} {σ : Measure W} {ν : Measure F} {d U : ℝ}
    {height u h v : X → ℝ} {zw w nz : W → ℝ} {ψ : F → ℝ}

theorem trial_identity (hr : 0 < r) (hd : r < d)
    (green : VerticalGreen μ σ ν d height u v zw w nz ψ)
    (hi : Integrable (fun x => interior r (height x) (h x) (v x)) μ)
    (ht : Integrable (fun x => trialDensity r (height x) (u x) (h x) (v x)) μ) :
    (∫ x, trialDensity r (height x) (u x) (h x) (v x) ∂μ) =
      (∫ x, interior r (height x) (h x) (v x) ∂μ) + (∫ p, ψ p ^ 2 ∂ν) / r +
      ∫ p, weight r (zw p) * w p ^ 2 * nz p ∂σ := by
  obtain ⟨K, hk⟩ := weight_lipschitz hr
  have eq := green _ _ K hk (weight_derivative hr)
    ⟨r, hd, fun t ht' => by rw [weight, chi_zero hr ht', zero_div]⟩
  have e := integral_sub ht hi
  simp only [density_identity hr] at e
  rw [eq.2, show weight r 0 = 1 / r by simp [weight, chi]] at e
  rw [div_mul_eq_mul_div, one_mul] at e
  linarith only [e]

theorem estimate {lam : ℝ} (hd : 0 < d) (hl : 0 < lam)
    (_hψ : Integrable (fun p => ψ p ^ 2) ν)
    (hr : 0 < ∫ x, energy (h x) (v x) ∂μ)
    (hlow : lam * (∫ p, ψ p ^ 2 ∂ν) ≤ ∫ x, energy (h x) (v x) ∂μ)
    (hz : ∀ᵐ x ∂μ, height x ≤ 0) (hn : ∀ᵐ p ∂σ, -d < zw p → nz p ≤ 0)
    (green : VerticalGreen μ σ ν d height u v zw w nz ψ)
    (hi : Integrable (fun x => energy (h x) (v x)) μ)
    (trial : TrialRule μ d U height u h v)
    (hmeas : Measurable height) :
    let R := ∫ x, energy (h x) (v x) ∂μ
    let N := ∫ p, ψ p ^ 2 ∂ν
    U ≤ R + N / d ∧ U / R ≤ 1 + 1 / (d * lam) ∧
      (1 / (8 * lam) < d → U / R < 9) := by
  apply top_layer hd hl hr hlow
  intro r hr' hrd
  let I := fun x => interior r (height x) (h x) (v x)
  have hnn (x : X) : 0 ≤ energy (h x) (v x) := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hib : ∀ᵐ x ∂μ, I x ≤ energy (h x) (v x) := by
    filter_upwards [hz] with x hx
    obtain ⟨hl', hu'⟩ := chi_range hr' hx
    exact mul_le_of_le_one_left (hnn x) (by nlinarith)
  have hI : Integrable I μ := by
    have hm : Measurable (fun x => chi r (height x) ^ 2) := by unfold chi; fun_prop
    apply hi.mono (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    filter_upwards [hib] with x hx
    simp only [Pi.mul_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hnn x)),
      Real.norm_eq_abs, abs_of_nonneg (hnn x)]
    exact hx
  obtain ⟨K, hk⟩ := chi_lipschitz hr'
  obtain ⟨ht, ht'⟩ := trial _ _ K hk (chi_derivative hr') (by simp [chi])
    ⟨r, hrd, fun _ hz' => chi_zero hr' hz'⟩
  refine ⟨_, _, integral_mono_ae hI hi hib, ?_, ht'.trans_eq (trial_identity hr' hrd green hI ht)⟩
  apply integral_nonpos_of_ae
  filter_upwards [hn] with p hp
  dsimp only [Pi.zero_apply]
  rcases le_or_gt (zw p) (-r) with he | he
  · simp [weight, chi_zero hr' he]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (div_nonneg (le_max_left _ _) hr'.le) (sq_nonneg _)) (hp (by linarith))

/-- The real and imaginary energies can be combined before taking the supremum. -/
theorem spread {ι : Type*} [Nonempty ι] {R U N : ι → ℝ} {lam : ℝ}
    (hd : 0 < d) (hl : 0 < lam) (hr : ∀ i, 0 < R i)
    (hlow : ∀ i, lam * N i ≤ R i)
    (h : ∀ i, U i ≤ R i + N i / d) :
    sSup (range fun i => U i / R i) ≤ 1 + 1 / (d * lam) := by
  apply spread_bound hr
  intro i
  apply (h i).trans
  have hn : N i ≤ R i / lam := (le_div_iff₀ hl).mpr (by linarith [hlow i])
  calc
    _ ≤ R i + (R i / lam) / d := by gcongr
    _ = _ := by field_simp

end Layer

/-! ## The singular cross term on the free face

Write x and y for the positive distances to the cut on opposite sides.
The tangential variables t and s range over the same interval. Thus the
normal separation is x + y and the tangential separation is s - t.
-/

namespace Cross

variable {d a ε : ℝ}

theorem length_pos (hd : 0 < d) (t : ℝ) : 0 < length d t := by unfold length; positivity

theorem length_deriv (hd : 0 < d) (t : ℝ) :
    HasDerivAt (length d) (ratio d t) t := by
  have h := (((hasDerivAt_id' t).pow 2).const_add (d ^ 2)).sqrt
    (show d ^ 2 + t ^ 2 ≠ 0 by positivity)
  simp only [Pi.pow_apply] at h
  unfold length ratio
  convert! h using 1
  norm_num [length]
  ring

theorem ratio_deriv (hd : 0 < d) (t : ℝ) :
    HasDerivAt (ratio d) (d ^ 2 * kernel d t) t := by
  have h := (hasDerivAt_id' t).div (length_deriv hd t) (length_pos hd t).ne'
  unfold ratio
  convert! h using 1
  unfold ratio kernel
  have hp := length_pos hd t
  field_simp
  have he : length d t ^ 2 = d ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
  linarith

theorem inner_integral (hd : 0 < d) (a t : ℝ) :
    (∫ s in -a..a, kernel d (s - t)) =
      (ratio d (a - t) - ratio d (-a - t)) / d ^ 2 := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => ratio d (s - t) / d ^ 2)
    (f' := fun s => kernel d (s - t)) _ _ |>.trans
  · ring
  · intro s _
    have h := ((ratio_deriv hd (s - t)).comp s ((hasDerivAt_id' s).sub_const t)).div_const
      (d ^ 2)
    simpa [Function.comp_def, hd.ne'] using h
  · apply Continuous.intervalIntegrable
    unfold kernel
    have hc : Continuous (length d) := by unfold length; fun_prop
    fun_prop (disch := intro x; exact pow_ne_zero _ (length_pos hd _).ne')

/-- Exact evaluation of both tangential integrations. -/
theorem tangent_eq (hd : 0 < d) (a : ℝ) :
    tangent a d = 2 * (length d (2 * a) - d) / d ^ 2 := by
  unfold tangent
  simp_rw [inner_integral hd]
  let F := fun t => (length d (-a - t) - length d (a - t)) / d ^ 2
  have h (t : ℝ) : HasDerivAt F ((ratio d (a - t) - ratio d (-a - t)) / d ^ 2) t := by
    have g (b : ℝ) := (length_deriv hd (b - t)).comp t ((hasDerivAt_id' t).const_sub b)
    have e := ((g (-a)).sub (g a)).div_const (d ^ 2)
    convert! e using 1
    ring
  have hc : Continuous (ratio d) := by
    unfold ratio
    exact continuous_id.div (by unfold length; fun_prop) fun t => (length_pos hd t).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun t _ => h t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  dsimp only [F, length]
  rw [sub_self, sub_self, show -a - a = -(2 * a) by ring, neg_sq,
    show a - -a = 2 * a by ring]
  simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero, Real.sqrt_sq hd.le]
  ring

theorem tangent_bounds (hd : 0 < d) (hle : d ≤ 2 * a) :
    a / d ^ 2 ≤ tangent a d ∧ tangent a d ≤ 4 * a / d ^ 2 := by
  have ha : 0 < a := by linarith
  have h : length d (2 * a) ^ 2 = d ^ 2 + (2 * a) ^ 2 := Real.sq_sqrt (by positivity)
  have hh := length_pos hd (2 * a)
  rw [tangent_eq hd]
  constructor <;> apply div_le_div_of_nonneg_right _ (sq_nonneg _) <;>
    nlinarith [mul_le_mul_of_nonneg_right hle ha.le]

private theorem outer_integrable (he : 0 < ε) (ha : ε ≤ a) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) :
    IntervalIntegrable (fun x => ∫ y in ε..a, f (x + y)) volume ε a := by
  have h : Continuous (fun x : ℝ => ∫ y in ε..a, f (max ε (x + y))) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact hf.comp_continuous (by fun_prop)
      (fun p => he.trans_le (le_max_left _ _))
  refine (h.intervalIntegrable ε a).congr ?_
  intro x hx
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIoc_of_le ha] at hx
  rw [uIcc_of_le ha] at hy
  dsimp only
  rw [max_eq_right (by linarith [hx.1, hy.1])]

theorem rectangle_mono (he : 0 < ε) (ha : ε ≤ a) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0))
    (h : ∀ d, 0 < d → d ≤ 2 * a → f d ≤ g d) :
    rectangle a ε f ≤ rectangle a ε g := by
  apply intervalIntegral.integral_mono_on ha (outer_integrable he ha hf) (outer_integrable he ha hg)
  intro x hx
  have hi {u : ℝ → ℝ} (hu : ContinuousOn u (Ioi 0)) :
      IntervalIntegrable (fun y => u (x + y)) volume ε a := by
    apply ContinuousOn.intervalIntegrable_of_Icc ha
    exact hu.comp (by fun_prop : ContinuousOn (fun y => x + y) (Icc ε a))
      (fun y hy => show 0 < x + y by linarith [hx.1, hy.1])
  apply intervalIntegral.integral_mono_on ha (hi hf) (hi hg)
  intro y hy
  exact h _ (by linarith [hx.1, hy.1]) (by linarith [hx.2, hy.2])

theorem tangent_continuous (a : ℝ) : ContinuousOn (tangent a) (Ioi 0) := by
  refine ContinuousOn.congr (f := fun d => 2 * (length d (2 * a) - d) / d ^ 2) ?_
    (fun d hd => tangent_eq hd a)
  unfold length
  fun_prop (disch := intro x hx; exact pow_ne_zero _ (ne_of_gt hx))

theorem normal_integral (he : 0 < ε) (ha : ε ≤ a) {x : ℝ} (hx : 0 < x) :
    (∫ y in ε..a, 1 / (x + y) ^ 2) = (x + ε)⁻¹ - (x + a)⁻¹ := by
  have hp (y : ℝ) (hy : y ∈ uIcc ε a) : x + y ≠ 0 := by
    rw [uIcc_of_le ha] at hy
    linarith [hy.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => -(x + y)⁻¹)]
  · ring
  · intro y hy
    convert! (((hasDerivAt_id' y).const_add x).inv (hp y hy)).neg using 1
    ring
  · apply ContinuousOn.intervalIntegrable
    fun_prop (disch := intro y hy; exact pow_ne_zero _ (hp y hy))

theorem normal_rectangle (he : 0 < ε) (ha : ε ≤ a) (c : ℝ) :
    rectangle a ε (fun d => c / d ^ 2) = c * logTerm a ε := by
  have ha' := he.trans_le ha
  have hi (b : ℝ) (hb : 0 < b) : IntervalIntegrable (fun x => (x + b)⁻¹) volume ε a := by
    apply ContinuousOn.intervalIntegrable_of_Icc ha
    fun_prop (disch := intro x hx; linarith [hx.1])
  have hc : (∫ x in ε..a, ∫ y in ε..a, c / (x + y) ^ 2) =
      ∫ x in ε..a, c * ((x + ε)⁻¹ - (x + a)⁻¹) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha]
    intro x hx
    dsimp only
    rw [← normal_integral he ha (he.trans_le hx.1), ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    ring
  rw [rectangle, hc, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hi ε he) (hi a ha'),
    intervalIntegral.integral_comp_add_right (fun z : ℝ => z⁻¹),
    intervalIntegral.integral_comp_add_right (fun z : ℝ => z⁻¹),
    integral_inv_of_pos (by positivity) (by positivity),
    integral_inv_of_pos (by positivity) (by positivity)]
  rfl

theorem patch_bounds (he : 0 < ε) (ha : ε ≤ a) :
    a * logTerm a ε ≤ patch a ε ∧ patch a ε ≤ (4 * a) * logTerm a ε := by
  have hc (b : ℝ) : ContinuousOn (fun x : ℝ => b / x ^ 2) (Ioi 0) := by
    fun_prop (disch := intro x hx; exact pow_ne_zero _ (ne_of_gt hx))
  rw [← normal_rectangle he ha, ← normal_rectangle he ha, patch]
  exact ⟨rectangle_mono he ha (hc _) (tangent_continuous a)
    (fun _ hd hl => (tangent_bounds hd hl).1),
    rectangle_mono he ha (tangent_continuous a) (hc _)
      (fun _ hd hl => (tangent_bounds hd hl).2)⟩

/-- The correction to log(a/ε) stays between -log 4 and zero. -/
theorem logarithm (he : 0 < ε) (ha : ε ≤ a) :
    Real.log a - Real.log ε - Real.log 4 ≤ logTerm a ε ∧
    logTerm a ε ≤ Real.log a - Real.log ε := by
  have hp := he.trans_le ha
  rw [logTerm, ← Real.log_div hp.ne' he.ne',
    ← Real.log_div (x := a / ε) (by positivity) (by positivity),
    ← Real.log_div (by positivity) (by positivity)]
  constructor <;> apply Real.log_le_log (by positivity) <;> field_simp <;>
    nlinarith [mul_le_mul_of_nonneg_right ha he.le]

theorem blowup (ha : 0 < a) : Tendsto (patch a) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [Ioc_mem_nhdsGT ha, Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_le_atBot (Real.log a - Real.log 4 - M / a))] with ε h hlog
  refine le_trans ?_ (patch_bounds h.1 h.2).1
  rw [mul_comm, ← div_le_iff₀ ha]
  exact le_trans (by linarith) (logarithm h.1 h.2).1

theorem plateau (he : 0 < ε) (ha : ε ≤ a) {ψ : ℝ → ℝ → ℝ} {c : ℝ}
    (h : ∀ x ∈ Icc ε a, ∀ t ∈ Icc (-a) a, ψ x t = 1 - c ∧ ψ (-x) t = -1 - c) :
    seminorm a ε ψ = 4 * patch a ε := by
  have hp : -a ≤ a := by linarith
  unfold seminorm patch rectangle tangent
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ha]
  intro x hx
  dsimp only
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ha]
  intro y hy
  dsimp only
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hp]
  intro t ht
  dsimp only
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hp]
  intro s hs
  dsimp only
  rw [(h x hx t ht).1, (h y hy s hs).2]
  ring

end Cross

/-! ## A Lipschitz slit transition

The chart uses the product norm. The transverse radius itself is Euclidean.
A piecewise linear ramp suffices for the Sobolev trial. The localization
equals one up to radius a in the product norm and vanishes from 2a on.
-/

namespace Slit

variable {a ε : ℝ}

theorem radial_sub (p q : Point) : |radial p - radial q| ≤ 2 * ‖p - q‖ := by
  apply (abs_norm_sub_norm_le (transverse p) (transverse q)).trans
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  change |p.1 - q.1| + |p.2.2 - q.2.2| ≤ _
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  rw [two_mul]
  exact add_le_add (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))

theorem radial_lipschitz : LipschitzWith 2 radial := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Real.dist_eq, dist_eq_norm]
  simpa using radial_sub p q

theorem cutoff_lipschitz (ha : 0 < a) : LipschitzWith ⟨1 / a, by positivity⟩ (cutoff a) := by
  have h : LipschitzWith 1 (fun p : Point => 2 * a - ‖p‖) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [Real.dist_eq, sub_sub_sub_cancel_left, dist_eq_norm]
    simpa [norm_sub_rev q p] using abs_norm_sub_norm_le q p
  exact ((scale_lipschitz h ha).const_max 0).min_const 1

theorem ramp_lipschitz (he : 0 < ε) :
    LipschitzWith ⟨2 / ε, by positivity⟩ (ramp ε) := by
  simpa [ramp] using! (scale_lipschitz radial_lipschitz he).min_const 1

theorem cutoff_range (a : ℝ) (p : Point) : cutoff a p ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min (le_max_left _ _) zero_le_one, min_le_right _ _⟩

theorem ramp_range (he : 0 < ε) (p : Point) : ramp ε p ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min (div_nonneg (norm_nonneg _) he.le) zero_le_one, min_le_right _ _⟩

theorem bounded (he : 0 < ε) (a : ℝ) (p : Point) : |trial a ε p| ≤ 1 := by
  obtain ⟨h0, h1⟩ := cutoff_range a p
  obtain ⟨k0, k1⟩ := ramp_range he p
  have h : |base a ε p| ≤ 1 := by
    rw [base, abs_of_nonneg (mul_nonneg h0 k0)]
    exact (mul_le_of_le_one_right h0 k1).trans h1
  unfold trial
  split <;> simpa using h

theorem localized (ha : 0 < a) (ε : ℝ) {p : Point} (hp : 2 * a ≤ ‖p‖) :
    trial a ε p = 0 := by
  have hc : cutoff a p = 0 := by
    rw [cutoff, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) ha.le)]
    norm_num
  simp [trial, base, hc]

theorem base_lipschitz (ha : 0 < a) (he : 0 < ε) :
    LipschitzWith ⟨1 / a + 2 / ε, by positivity⟩ (base a ε) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have h := (cutoff_lipschitz ha).dist_le_mul p q
  have k := (ramp_lipschitz he).dist_le_mul p q
  rw [Real.dist_eq] at h k ⊢
  change |base a ε p - base a ε q| ≤ (1 / a + 2 / ε) * dist p q
  rw [show base a ε p - base a ε q = (cutoff a p - cutoff a q) * ramp ε p +
    cutoff a q * (ramp ε p - ramp ε q) by unfold base; ring, add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (ramp_range he p).1, abs_of_nonneg (cutoff_range a q).1]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (ramp_range he p).2).trans h)
    ((mul_le_of_le_one_left (abs_nonneg _) (cutoff_range a q).2).trans k)

theorem face_plateau (he : 0 < ε) (ha : ε ≤ a) (c : ℝ)
    (x : ℝ) (hx : x ∈ Icc ε a) (t : ℝ) (ht : t ∈ Icc (-a) a) :
    face a ε c x t = 1 - c ∧ face a ε c (-x) t = -1 - c := by
  have hpos := he.trans_le ha
  have hp := he.trans_le hx.1
  have h (y : ℝ) (hy : |y| = x) : base a ε (y,t,0) = 1 := by
    have hm : ‖((y,t,0) : Point)‖ ≤ a := by
      simp only [Prod.norm_def, Real.norm_eq_abs, abs_zero, hy]
      exact max_le hx.2 (max_le (abs_le.mpr ht) hpos.le)
    have hc : cutoff a (y,t,0) = 1 := min_eq_right (le_max_of_le_right
      ((one_le_div hpos).mpr (by linarith)))
    have hr : ε ≤ radial (y,t,0) := (hx.1.trans_eq hy.symm).trans
      (Complex.abs_re_le_norm (transverse (y,t,0)))
    rw [base, hc, ramp, min_eq_right ((one_le_div he).mpr hr), one_mul]
  simp only [face, trial, ite_eq_right hp.not_gt, ite_eq_left (neg_neg_of_pos hp),
    h x (abs_of_pos hp), h (-x) (by rw [abs_neg, abs_of_pos hp]), and_self]

theorem box_measurable (a b : ℝ) : MeasurableSet (box a b) :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

theorem box_finite (a b : ℝ) : volume (box a b) ≠ ⊤ := by
  have hc : IsCompact (box a b) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  exact hc.measure_lt_top.ne

theorem box_volume (ha : 0 < a) {b : ℝ} (hb : 0 < b) :
    volume.real (box a b) = 8 * a * b ^ 2 := by
  simp only [box, Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Icc]
  rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

theorem differentiable_ae (ha : 0 < a) (he : 0 < ε) :
    ∀ᵐ p ∂volume.restrict (domain a), DifferentiableAt ℝ (trial a ε) p := by
  have hs : MeasurableSet (domain a) :=
    (box_measurable _ _).inter (isOpen_ne_fun continuous_fst continuous_const).measurableSet
  have : (volume : Measure Point).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)).IsAddHaarMeasure
    infer_instance
  have h : ∀ᵐ p ∂volume, DifferentiableAt ℝ (base a ε) p :=
    (base_lipschitz ha he).ae_differentiableAt
  filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae h] with p hp hd
  have hc : ContinuousAt (fun q : Point => q.1) p := continuous_fst.continuousAt
  rcases (show p.1 ≠ 0 from hp.2).lt_or_gt with ht | ht
  · apply hd.neg.congr_of_eventuallyEq
    filter_upwards [hc.eventually (gt_mem_nhds ht)] with q hq using ite_eq_left hq
  · apply hd.congr_of_eventuallyEq
    filter_upwards [hc.eventually (lt_mem_nhds ht)] with q hq using ite_eq_right hq.not_gt

theorem gradient_sign {p : Point} (hp : p.1 ≠ 0) (a ε : ℝ) :
    ‖fderiv ℝ (trial a ε) p‖ = ‖fderiv ℝ (base a ε) p‖ := by
  have hc : ContinuousAt (fun q : Point => q.1) p := continuous_fst.continuousAt
  rcases hp.lt_or_gt with h | h
  · have he : trial a ε =ᶠ[𝓝 p] -(base a ε) := by
      filter_upwards [hc.eventually (gt_mem_nhds h)] with q hq
      exact ite_eq_left hq
    rw [he.fderiv_eq, fderiv_neg, norm_neg]
  · have he : trial a ε =ᶠ[𝓝 p] base a ε := by
      filter_upwards [hc.eventually (lt_mem_nhds h)] with q hq
      exact ite_eq_right (not_lt_of_ge (le_of_lt hq))
    rw [he.fderiv_eq]

theorem outside {p : Point} (ha : 0 < a) (he : 0 < ε) (hp : p ∈ domain a)
    (hout : p ∉ box a ε) : ‖fderiv ℝ (trial a ε) p‖ ≤ 1 / a := by
  have hr : ε < radial p := by
    by_contra! h
    apply hout
    have hx : |p.1| ≤ ε := (Complex.abs_re_le_norm (transverse p)).trans h
    have hz : |p.2.2| ≤ ε := (Complex.abs_im_le_norm (transverse p)).trans h
    exact ⟨abs_le.mp hx, hp.1.2.1, (abs_le.mp hz).1, hp.1.2.2.2⟩
  have heq : base a ε =ᶠ[𝓝 p] cutoff a := by
    filter_upwards [radial_lipschitz.continuous.continuousAt.eventually
      (lt_mem_nhds hr)] with q hq
    rw [base, ramp, min_eq_right ((one_le_div he).mpr hq.le), mul_one]
  rw [gradient_sign hp.2, heq.fderiv_eq]
  exact norm_fderiv_le_of_lipschitz ℝ (cutoff_lipschitz ha)

theorem gradient_bound (ha : 0 < a) (he : 0 < ε) {p : Point} (hp : p ∈ domain a) :
    ‖fderiv ℝ (trial a ε) p‖ ^ 2 ≤
      2 / a ^ 2 + (box a ε).indicator (fun _ => 8 / ε ^ 2) p := by
  by_cases h : p ∈ box a ε
  · rw [indicator_of_mem h, gradient_sign hp.2]
    have hb : ‖fderiv ℝ (base a ε) p‖ ≤ 1 / a + 2 / ε :=
      norm_fderiv_le_of_lipschitz ℝ (base_lipschitz ha he)
    refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
    calc
      _ ≤ 2 * ((1 / a) ^ 2 + (2 / ε) ^ 2) := by nlinarith [sq_nonneg (1 / a - 2 / ε)]
      _ = _ := by ring
  · rw [indicator_of_notMem h, add_zero]
    apply (pow_le_pow_left₀ (norm_nonneg _) (outside ha he hp h) 2).trans
    rw [div_pow, one_pow]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

/-- The two contributions cost at most 64a each. This also establishes
integrability of the squared classical differential on the slit. -/
theorem uniform (ha : 0 < a) (he : 0 < ε) :
    IntegrableOn (fun p => ‖fderiv ℝ (trial a ε) p‖ ^ 2) (domain a) ∧
    energy a ε ≤ 128 * a := by
  have hs : MeasurableSet (domain a) :=
    (box_measurable _ _).inter (isOpen_ne_fun continuous_fst continuous_const).measurableSet
  have hf : volume (domain a) ≠ ⊤ := ne_top_of_le_ne_top (box_finite a (2 * a))
    (measure_mono inter_subset_left)
  have hc : Integrable (fun _ : Point => 2 / a ^ 2) (volume.restrict (domain a)) :=
    integrableOn_const hf
  have hi : Integrable ((box a ε).indicator (fun _ => 8 / ε ^ 2))
      (volume.restrict (domain a)) := (integrableOn_const hf).indicator (box_measurable _ _)
  have hb : ∀ᵐ p ∂volume.restrict (domain a), ‖fderiv ℝ (trial a ε) p‖ ^ 2 ≤
      2 / a ^ 2 + (box a ε).indicator (fun _ => 8 / ε ^ 2) p :=
    (ae_restrict_mem hs).mono (fun _ hp => gradient_bound ha he hp)
  have hI : IntegrableOn (fun p => ‖fderiv ℝ (trial a ε) p‖ ^ 2) (domain a) := by
    apply (hc.add hi).mono' ((measurable_fderiv ℝ _).norm.pow_const 2).aestronglyMeasurable
    simpa [Real.norm_eq_abs, abs_of_nonneg] using hb
  refine ⟨hI, (integral_mono_ae hI (hc.add hi) hb).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hc hi, setIntegral_indicator (box_measurable _ _),
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  have h1 := measureReal_mono (show domain a ⊆ box a (2 * a) from inter_subset_left)
    (box_finite _ _)
  have h2 := measureReal_mono (show domain a ∩ box a ε ⊆ box a ε from inter_subset_right)
    (box_finite _ _)
  rw [box_volume ha (by positivity)] at h1
  rw [box_volume ha he] at h2
  apply (add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 / a ^ 2))
    (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 8 / ε ^ 2))).trans
  exact le_of_eq (by field_simp; ring)

theorem contrast (ha : 0 < a) (c : ℝ → ℝ) :
    Tendsto (fun ε => Cross.seminorm a ε (face a ε (c ε))) (𝓝[>] 0) atTop := by
  apply ((Cross.blowup ha).const_mul_atTop (by norm_num : (0 : ℝ) < 4)).congr'
  filter_upwards [Ioc_mem_nhdsGT ha] with ε h
  exact (Cross.plateau h.1 h.2 (face_plateau h.1 h.2 (c ε))).symm

end Slit

namespace Slit

variable {a ε : ℝ}

theorem face_size (he : 0 < ε) (a x t : ℝ) :
    |trial a ε (x,t,0)| ≤ |x| / ε := by
  have hr : radial (x,t,0) = |x| := by
    change ‖(x : ℂ)‖ = _
    simp
  have h : |base a ε (x,t,0)| ≤ |x| / ε := by
    rw [base, abs_of_nonneg (mul_nonneg (cutoff_range _ _).1 (ramp_range he _).1)]
    refine (mul_le_of_le_one_left (ramp_range he _).1 (cutoff_range _ _).2).trans ?_
    rw [ramp, hr]
    exact min_le_left _ _
  unfold trial
  split <;> simpa using h

/-- The signed trace is Lipschitz across the cut for each fixed width. -/
theorem face_lipschitz (ha : 0 < a) (he : 0 < ε) (c : ℝ) :
    LipschitzWith ⟨1 / a + 2 / ε, by positivity⟩
      (fun p : ℝ × ℝ => face a ε c p.1 p.2) := by
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨x,t⟩ ⟨y,s⟩
  change dist (face a ε c x t) (face a ε c y s) ≤ (1 / a + 2 / ε) * dist (x,t) (y,s)
  rw [face, face, Real.dist_eq, sub_sub_sub_cancel_right]
  have hb := (base_lipschitz ha he).dist_le_mul (x,t,0) (y,s,0)
  rw [Real.dist_eq, Prod.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at hb
  have cross (h : |x| + |y| = |x - y|) :
      |trial a ε (x,t,0) - trial a ε (y,s,0)| ≤ (1 / a + 2 / ε) * dist (x,t) (y,s) := by
    apply (abs_sub _ _).trans
    apply (add_le_add (face_size he a x t) (face_size he a y s)).trans
    rw [← add_div, h, ← Real.dist_eq, div_eq_inv_mul, Prod.dist_eq]
    apply mul_le_mul _ (le_max_left _ _) dist_nonneg (by positivity)
    field_simp
    linarith
  by_cases hx : x < 0 <;> by_cases hy : y < 0
  · simp only [trial, ite_eq_left hx, ite_eq_left hy, neg_sub_neg, abs_sub_comm (base a ε (y,s,0))]
    exact hb
  · apply cross
    rw [abs_of_neg hx, abs_of_nonneg (le_of_not_gt hy), abs_of_neg (by linarith : x - y < 0)]
    ring
  · apply cross
    rw [abs_of_neg hy, abs_of_nonneg (le_of_not_gt hx), abs_of_pos (by linarith : 0 < x - y)]
    ring
  · simp only [trial, ite_eq_right hx, ite_eq_right hy]
    exact hb

theorem shift_energy (a ε c : ℝ) :
    (∫ p in domain a, ‖fderiv ℝ (fun q => trial a ε q - c) p‖ ^ 2) = energy a ε := by
  simp only [fderiv_sub_const, energy]

theorem center {F : Type*} [MeasurableSpace F] {ν : Measure F} [IsFiniteMeasure ν] [NeZero ν]
    {f : F → ℝ} (hf : Integrable f ν) (hb : ∀ᵐ x ∂ν, |f x| ≤ 1) :
    ∃ c : ℝ, |c| ≤ 1 ∧ (∫ p, f p - c ∂ν) = 0 := by
  have h := measureReal_univ_pos (μ := ν)
  refine ⟨(∫ p, f p ∂ν) / ν.real univ, ?_, ?_⟩
  · rw [abs_div, abs_of_pos h, div_le_iff₀ h]
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
      (μ := ν) (f := f) (C := 1) (by simpa [Real.norm_eq_abs] using hb)
  · rw [integral_sub hf (integrable_const _), integral_const, smul_eq_mul,
      mul_div_cancel₀ _ h.ne', sub_self]

end Slit

/-- Comparison on a full family of nonzero common traces. The lower
comparison transfers one chart patch of the fractional seminorm.
The upper comparison is the slit Dirichlet trial after chart transport.
An optional constant allows additional uniformly bounded energy. -/
theorem separating {ι : Type*} {U R : ι → ℝ} (ψ : ι → ℝ → ℝ → ℝ)
    {a K L B : ℝ} (ha : 0 < a) (hk : 0 ≤ K) (hl : 0 < L) (hr : ∀ i, 0 < R i)
    (lift : ∀ ε, 0 < ε → ε ≤ a → ∃ i c, ψ i = Slit.face a ε c ∧
      R i ≤ K * Slit.energy a ε + B ∧ L * Cross.seminorm a ε (ψ i) ≤ U i) :
    ¬BddAbove (range fun i => U i / R i) := by
  let e := fun n : ℕ => a * (1 / ((n : ℝ) + 1))
  have ep (n : ℕ) : 0 < e n := by unfold e; positivity
  have el (n : ℕ) : e n ≤ a :=
    mul_le_of_le_one_right ha.le ((div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr (by simp))
  have lim : Tendsto e atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall ep⟩
    simpa [e] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul a
  choose i c hface htrial lower using (fun n => lift (e n) (ep n) (el n))
  have hb (n : ℕ) : R (i n) ≤ K * (128 * a) + B :=
    (htrial n).trans (add_le_add_left (mul_le_mul_of_nonneg_left (Slit.uniform ha (ep n)).2 hk) _)
  have hu : Tendsto (fun n => U (i n)) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n => L * (4 * Cross.patch a (e n))) ?_
      (((Cross.blowup ha).comp lim).const_mul_atTop (by norm_num : (0 : ℝ) < 4)
        |>.const_mul_atTop hl)
    intro n
    have h := lower n
    rwa [hface n, Cross.plateau (ep n) (el n) (Slit.face_plateau (ep n) (el n) (c n))] at h
  intro h
  apply separating_traces (U := fun n => U (i n)) (R := fun n => R (i n))
    (fun n => hr _) hb hu
  apply h.mono
  rintro _ ⟨n, rfl⟩
  exact ⟨i n, rfl⟩

/-- A concrete family of face integrals over the unit patch, normalized
by the squared slit differential integral plus one. -/
theorem example_unbounded :
    ¬BddAbove (range fun e : Ioc (0 : ℝ) 1 =>
      Cross.seminorm 1 e (Slit.face 1 e 0) / (Slit.energy 1 e + 1)) := by
  apply separating (U := fun e : Ioc (0 : ℝ) 1 => Cross.seminorm 1 e (Slit.face 1 e 0))
    (R := fun e => Slit.energy 1 e + 1) (fun e => Slit.face 1 e 0)
    (a := 1) (K := 1) (L := 1) (B := 1) one_pos zero_le_one one_pos
  · intro e
    exact add_pos_of_nonneg_of_pos (integral_nonneg fun _ => sq_nonneg _) one_pos
  · intro ε he ha
    exact ⟨⟨ε, he, ha⟩, 0, rfl, by simp, by simp⟩

end Sloshing.Chart
