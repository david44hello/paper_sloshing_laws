-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Connected

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Sloshing


/-! # A nonconstant perturbation testing the hypotheses for the infimum

Here the index is a separated disk mode and an additive perturbation of the
relaxation parameter. This is a consistency test for the analytical conditions,
independent of the geometric realisation by an annular aperture. -/

namespace Crossings
open Connected
open scoped InnerProductSpace

def model : Connected.Class (Disk.Mode × ℝ) ℂ where
  spread p := p.1.ratio
  operator p γ t := (diskTest p.1 (γ + p.2) t : ℂ) • (1 : ℂ →L[ℂ] ℂ)
  regular p γ := {t | 0 < γ + p.2 ∧ t + (γ + p.2) / p.1.C ≠ 0}

theorem models_tests (p : Disk.Mode × ℝ) (γ : ℝ) :
    Tests (model.operator p γ) (model.regular p γ) (model.spread p) := by
  intro u hu h v hv _
  let t := (γ + p.2) / p.1.C
  let b := p.1.freqSq
  let k := p.1.ratio
  have hb : 0 < b := p.1.freqSq_pos
  have hk : 1 < k := p.1.ratio_gt
  have hn : -u + t ≠ 0 := h.2
  have hd : 0 < |t-u| := abs_pos.mpr (by rwa [sub_eq_add_neg, add_comm])
  let μ := ENNReal.ofReal ((k-1)*b) • Measure.dirac t
  have hmass : 0 < (k-1)*b := mul_pos (sub_pos.mpr hk) hb
  refine ⟨b, ‖v‖^2, |t-u|, μ, ⟨by simp [μ]⟩, hb, pow_pos (norm_pos_iff.mpr hv) 2,
    hd, Measure.ae_smul_measure (by simp) _, ?_, ?_⟩
  · change μ.real univ ≤ (k-1)*b
    simp [μ, Measure.real_def, ENNReal.toReal_ofReal hmass.le]
  · have hne : ∀ᶠ x in 𝓝 (-u), x + t ≠ 0 :=
      (continuousAt_id.add_const t).eventually (eventually_ne_nhds hn)
    filter_upwards [hne] with x hx
    have he : diskTest p.1 (γ+p.2) x = realPencil μ b x := by
      rw [realPencil, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hmass.le,
        smul_eq_mul]
      change (x^3 + t*x^2 + k*b*x + t*b)/(x+t) = _
      field_simp
      ring
    change (⟪v, (diskTest p.1 (γ+p.2) x : ℂ) • v⟫_ℂ).re = _
    rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K]
    change ((realPencil μ b x : ℂ) * (‖v‖ : ℂ)^2).re = _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

private theorem slope (m : Disk.Mode) (γ x : ℝ) (h : x + γ/m.C ≠ 0) :
    deriv (diskTest m γ) x =
      ((3*x^2 + 2*(γ/m.C)*x + m.ratio*m.freqSq)*(x+γ/m.C) -
         Disk.poly m.freqSq m.ratio (γ/m.C) x) / (x + γ/m.C)^2 := by
  have hd : HasDerivAt (Disk.poly m.freqSq m.ratio (γ/m.C))
      (3*x^2 + 2*(γ/m.C)*x + m.ratio*m.freqSq) x := by
    unfold Disk.poly
    convert (((((hasDerivAt_id' x).pow 3).add (((hasDerivAt_id' x).pow 2).const_mul
      (γ/m.C))).add ((hasDerivAt_id' x).const_mul (m.ratio*m.freqSq))).add_const
        (γ/m.C*m.freqSq)) using 1
    norm_num
    ring
  unfold diskTest
  simpa only [Pi.div_def, mul_one] using (hd.div ((hasDerivAt_id' x).add_const (γ/m.C)) h).deriv

private theorem family {m : Disk.Mode} {γ r : ℝ} (hr : r + γ/m.C ≠ 0) :
    Persistence.LocalFamily (fun e => diskTest m (γ+e)) r := by
  constructor
  · have hn : ∀ᶠ x in 𝓝 r, x + γ/m.C ≠ 0 :=
      (continuousAt_id.add_const _).eventually (eventually_ne_nhds hr)
    filter_upwards [hn] with x hx
    unfold diskTest Disk.poly
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa)
  · have hn : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,r), p.2 + (γ+p.1)/m.C ≠ 0 :=
      (show ContinuousAt (fun p : ℝ × ℝ => p.2 + (γ+p.1)/m.C) (0,r) by
        fun_prop).eventually (eventually_ne_nhds (by simpa using hr))
    have heq := hn.mono (fun p hp => slope m (γ+p.1) p.2 hp)
    apply ContinuousAt.congr _ (EventuallyEq.symm heq)
    unfold Disk.poly
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hr])

theorem model_realizes (k H g : ℝ) : Realizes model k H g := by
  intro m _ _ _ _ γ hγ r hr _ _
  have hr' : r + γ/m.C ≠ 0 := ne_of_gt (by linarith [hr.1])
  refine ⟨⟨fun e => (m,e), fun e => diskTest m (γ+e), by simp,
    family hr', Eventually.of_forall fun _ => le_rfl, ?_⟩⟩
  have hn : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,r), p.2 + (γ+p.1)/m.C ≠ 0 :=
    (show ContinuousAt (fun p : ℝ × ℝ => p.2 + (γ+p.1)/m.C) (0,r) by
      fun_prop).eventually (eventually_ne_nhds (by simpa using hr'))
  have hp : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,r), 0 < γ+p.1 :=
    (show ContinuousAt (fun p : ℝ × ℝ => γ+p.1) (0,r) by
      fun_prop).eventually (lt_mem_nhds (by simpa using hγ))
  rw [nhds_prod_eq] at hn hp
  apply Eventually.filter_mono (prod_mono nhdsWithin_le_nhds le_rfl)
  filter_upwards [hn, hp] with p hn hp
  refine ⟨⟨hp, hn⟩, ⟨⟨fun _ => 1, 1, by simp, differentiableAt_const _, ?_, ?_, ?_⟩⟩⟩
  · change DifferentiableAt ℝ (fun t => (diskTest m (γ+p.1) t : ℂ) • (1 : ℂ)) p.2
    unfold diskTest Disk.poly
    simp only [smul_eq_mul, mul_one]
    exact Complex.ofRealCLM.differentiableAt.comp _
      (DifferentiableAt.div (by fun_prop) (by fun_prop) hn)
  · filter_upwards with t
    intro x y
    change ⟪(diskTest m (γ+p.1) t : ℂ) • x, y⟫_ℂ =
      ⟪x, (diskTest m (γ+p.1) t : ℂ) • y⟫_ℂ
    simp
    ring
  · exact Eventually.of_forall fun _ => rfl

theorem sharp_model :
    (spreads model).Nonempty ∧ IsGLB (spreads model) 9 ∧ sInf (spreads model) = 9 :=
  sharp_infimum model (k := 1) (H := 1) (g := 1) one_pos one_pos one_pos
    (fun p γ _ => models_tests p γ) (model_realizes 1 1 1)

end Crossings

end Sloshing
