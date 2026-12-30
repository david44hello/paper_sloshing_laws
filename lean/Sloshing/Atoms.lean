-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Meromorphic.Order
public import Sloshing.Dark
public import Sloshing.Dissipation
public import Sloshing.Response

public import Sloshing.Definitions

@[expose] public section

noncomputable section

namespace Sloshing.Atoms

open ContinuousLinearMap Filter MeasureTheory Set Real
open scoped Topology ENNReal InnerProductSpace

/-! # Law 5 (5.2). Dark atoms and the two smooth deficits

`Dark.local_frequency` and `Dark.Boundary.pole_atom` use the same frequency
coordinate. The singleton mass is r times the projected modal mass. We
remove only positive-mass lines, even if the scalar representative has
additional removable exceptional points.

`decomposition` and `dark_deficit` use the normalized model. Only the
deficit identities need the negative-axis spectrum. `glued_deficit` gives
the same sums indexed by all eigenvalues of the glued weak problem.
-/

section Lines

variable {g : ℝ} {ν : Measure ℝ} {f : ℂ → ℂ}

variable {m : ℝ → ℝ}

theorem omega_pos (hg : 0 < g) (i : active m) : 0 < omega g m i :=
  sqrt_pos.mpr (mul_pos hg i.property.1)

theorem dispersion (hg : 0 < g) (i : active m) : omega g m i ^ 2 = g * i.val :=
  sq_sqrt (mul_pos hg i.property.1).le

theorem omega_injective (hg : 0 < g) (m : ℝ → ℝ) : Function.Injective (omega g m) := by
  intro i j he
  apply Subtype.ext
  apply mul_left_cancel₀ hg.ne'
  rw [← dispersion hg i, ← dispersion hg j, he]

/-- A regular point of a boundary response has no atom. The scalar
representative may fail to be analytic at other points of zero mass too. -/
theorem atoms_subset (b : Dark.Boundary ν f) :
    {r : ℝ | 0 < ν {r}} ⊆ Dark.exceptional f := by
  intro r hr
  change 0 < ν {r} at hr
  have hp : 0 < r := by
    by_contra hn
    have he : ν {r} ≤ ν {x | ¬ 0 < x} := measure_mono (singleton_subset_iff.mpr hn)
    exact hr.not_ge (he.trans (ae_iff.mp b.positive).le)
  refine ⟨hp, fun h => ?_⟩
  have hz := b.pole_atom (a := 0) hp h.2 (by simp)
  simp [hz] at hr

/-- Discarding just the actual atoms suffices. The other exceptional
singletons have zero mass even for the unweighted boundary measure. -/
theorem off_atoms (b : Dark.Boundary ν f) (hf : ∀ r : ℝ, 0 < r → MeromorphicAt f r) :
    ν.restrict {r : ℝ | 0 < ν {r}}ᶜ = Dissipation.smooth (Dark.loss f) := by
  let P := {r : ℝ | 0 < ν {r}}
  have hc := Dark.exceptional_countable hf
  have hz : ∀ᵐ x ∂ν, ∀ r ∈ Dark.exceptional f \ P, x ≠ r := by
    rw [ae_ball_iff (hc.mono sdiff_subset)]
    intro r hr
    have he : ν {r} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hr.2)
    simpa [ae_iff] using he
  rw [← b.off hc Subset.rfl]
  apply Measure.restrict_congr_set
  filter_upwards [hz] with x hx
  exact ⟨fun hn he => hx x ⟨he, hn⟩ rfl, fun he hn => he (atoms_subset b hn)⟩

theorem regular_ae (hf : ∀ r : ℝ, 0 < r → MeromorphicAt f r) :
    ∀ᵐ w ∂volume.restrict (Ioi (0 : ℝ)), w ∈ Dark.regular f := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae ((Dark.exceptional_countable hf).ae_notMem volume)] with w hw hn
  exact by_contradiction fun hh => hn ⟨hw, hh⟩

/-- Replace the measurable cutoff by the physical imaginary part in a
Lebesgue integral, omitting any countable collection of frequencies. -/
theorem integral_im {P : Set ℝ} (hc : P.Countable) (hf : ∀ r : ℝ, 0 < r → MeromorphicAt f r)
    {a : ℝ → ℝ} (hi : IntegrableOn (fun w => a w * Dark.loss f w) (Ioi 0)) :
    IntegrableOn (fun w : ℝ => a w * (f w).im) (Ioi 0 \ P) ∧
    (∫ w in Ioi 0 \ P, a w * (f w).im) = ∫ w in Ioi 0, a w * Dark.loss f w := by
  have hs : Ioi 0 \ P =ᵐ[volume] Ioi (0 : ℝ) := by
    filter_upwards [hc.ae_notMem volume] with w hw
    exact ⟨And.left, fun h => ⟨h, hw⟩⟩
  have he : (fun w : ℝ => a w * (f w).im) =ᵐ[volume.restrict (Ioi 0)]
      (fun w => a w * Dark.loss f w) := by
    filter_upwards [regular_ae hf] with w h
    simp only [Dark.loss, indicator_of_mem h]
  rw [integrableOn_congr_set_ae hs, setIntegral_congr_set hs]
  exact ⟨Integrable.congr hi he.symm, integral_congr_ae he⟩

theorem smoothLoss_regular {r : ℝ} (hr : r ∈ Dark.regular f) :
    smoothLoss f r = (f r).im := by
  have hc : ContinuousAt (fun w : ℝ => (f w).im) r :=
    Complex.continuous_im.continuousAt.comp
      (hr.2.continuousAt.comp Complex.continuous_ofReal.continuousAt)
  exact (hc.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

theorem smooth_eq (hf : ∀ r : ℝ, 0 < r → MeromorphicAt f r) :
    Dissipation.smooth (smoothLoss f) = Dissipation.smooth (Dark.loss f) := by
  apply withDensity_congr_ae
  filter_upwards [regular_ae hf] with w h
  rw [smoothLoss_regular h, Dark.loss, indicator_of_mem h]

private theorem ofReal_punctured (r : ℝ) :
    Tendsto Complex.ofReal (𝓝[≠] r) (𝓝[≠] (r : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact Complex.ofReal_injective.ne hx

/-- The regular term gives a real-analytic continuation of the loss even
at the pole itself, without assigning a value to the complex mass there. -/
theorem smoothLoss_local {G : ℂ → ℂ} {a r : ℝ}
    (hG : AnalyticAt ℂ G (r : ℂ)) (he : ∀ᶠ w in 𝓝[≠] (r : ℂ),
      f w = (a : ℂ) / (2 * (r - w)) + G w) :
    AnalyticAt ℝ (smoothLoss f) r := by
  have ha : AnalyticAt ℝ (fun x : ℝ => (G x).im) r :=
    (Complex.imCLM.analyticAt _).comp
      (hG.restrictScalars.comp (Complex.ofRealCLM.analyticAt r))
  have hreal : ∀ᶠ x : ℝ in 𝓝[≠] r, (G x).im = (f x).im := by
    filter_upwards [(ofReal_punctured r).eventually he] with x hx
    rw [hx]
    simp [Complex.div_im]
  apply ha.congr
  filter_upwards [ha.eventually_analyticAt, (eventually_nhdsWithin_iff.mp hreal).eventually_nhds]
    with x hx heq
  symm
  apply Tendsto.limUnder_eq
  refine (hx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  by_cases hxr : x = r
  · subst x
    exact hreal
  filter_upwards [heq.filter_mono nhdsWithin_le_nhds,
    (eventually_ne_nhds hxr).filter_mono nhdsWithin_le_nhds] with y hy hn
  exact hy hn

/-- A zero coefficient gives a removable germ, even when the chosen
value of the response at the center differs from the analytic extension. -/
theorem order_of_expansion {G : ℂ → ℂ} {a r : ℝ}
    (hf : MeromorphicAt f (r : ℂ)) (hG : AnalyticAt ℂ G (r : ℂ))
    (he : ∀ᶠ w in 𝓝[≠] (r : ℂ), f w = (a : ℂ) / (2 * (r - w)) + G w) :
    (a = 0 → 0 ≤ meromorphicOrderAt f (r : ℂ)) ∧
    (a ≠ 0 → meromorphicOrderAt f (r : ℂ) = ↑(-1 : ℤ)) := by
  constructor
  · intro ha
    have h : f =ᶠ[𝓝[≠] (r : ℂ)] G := by simpa [EventuallyEq, ha] using he
    rw [meromorphicOrderAt_congr h]
    exact hG.meromorphicOrderAt_nonneg
  · intro ha
    refine (meromorphicOrderAt_eq_int_iff hf).mpr
      ⟨fun w => -(a : ℂ) / 2 + (w - r) * G w,
        analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hG), ?_, ?_⟩
    · simp [ha]
    filter_upwards [he, self_mem_nhdsWithin] with w hw hn
    have hd : w - (r : ℂ) ≠ 0 := sub_ne_zero.mpr hn
    rw [hw, zpow_neg_one, smul_eq_mul, ← neg_sub w (r : ℂ)]
    field_simp

end Lines

section Surface

variable {V E H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : V →L[ℂ] E} {K S : H →L[ℂ] H} {C : V →L[ℂ] H}
  {M ρ g r lam : ℝ} {ψ : E} {ν : Measure ℝ}

/-- The absolutely continuous component has a real-analytic loss on
the whole positive ray, irrespective of the weight of the pure-point component. -/
theorem smoothLoss_analytic (hK : K.IsPositive) (hT : IsCompactOperator T)
    (hS : IsSelfAdjoint S) (hsq : S ∘L S = K) (hg : 0 < g) (M ρ : ℝ) (ψ : E) :
    AnalyticOnNhd ℝ (smoothLoss (Dark.frequency M ρ g (Response.surface K C T) ψ)) (Ioi 0) := by
  intro r hr
  obtain ⟨G, hG, he⟩ := Dark.local_frequency (C := C) hK hT hS hsq hg hr
    (div_pos (sq_pos_of_pos hr) hg) (mul_div_cancel₀ _ hg.ne').symm M ρ ψ
  exact smoothLoss_local hG he

variable (hK : K.IsPositive) (hT : IsCompactOperator T)
  (hS : IsSelfAdjoint S) (hsq : S ∘L S = K) (hg : 0 < g)
  (b : Dark.Boundary ν (Dark.frequency M ρ g (Response.surface K C T) ψ))

section Normalized

include hK hT hS hsq hg b

/-- Conversion from a local frequency pole to a singleton of the actual
boundary measure, also valid for a zero projection. -/
theorem atom (hr : 0 < r) (hl : 0 < lam) (disp : r ^ 2 = g * lam) :
    ν {r} = ENNReal.ofReal (modalMass T (S ∘L C) ρ ψ lam * r) := by
  obtain ⟨G, hG, he⟩ := Dark.local_frequency (C := C) hK hT hS hsq hg hr hl disp M ρ ψ
  exact b.pole_atom hr hG he

/-- No eigenvalue or singularity hypothesis at r is required. -/
theorem atom_at (hr : 0 < r) :
    ν {r} = ENNReal.ofReal (modalMass T (S ∘L C) ρ ψ (r ^ 2 / g) * r) :=
  atom hK hT hS hsq hg b hr (div_pos (sq_pos_of_pos hr) hg) (mul_div_cancel₀ _ hg.ne').symm

/-- Real-valued weight at a positive frequency. For nonnegative density
the atom formula involves no truncation by the conversion to ENNReal. -/
theorem atom_real (hρ : 0 ≤ ρ) (hr : 0 < r) :
    ν.real {r} = modalMass T (S ∘L C) ρ ψ (r ^ 2 / g) * r := by
  rw [measureReal_def, atom_at hK hT hS hsq hg b hr, ENNReal.toReal_ofReal]
  unfold modalMass Dissipation.darkMass
  positivity

theorem atom_iff_projection (hρ : 0 < ρ) (hr : 0 < r) :
    0 < ν {r} ↔ (Dark.space T (S ∘L C) (r ^ 2 / g)).starProjection ψ ≠ 0 := by
  rw [atom_at hK hT hS hsq hg b hr, ENNReal.ofReal_pos, mul_pos_iff_of_pos_right hr,
    modalMass, Dissipation.darkMass_pos_iff hρ (div_pos (sq_pos_of_pos hr) hg)]

/-- Equivalently there is a rigid eigenvector with zero jump and nonzero
coupling to the drive. This criterion is independent of an eigenbasis. -/
theorem atom_iff_mode (hρ : 0 < ρ) (hr : 0 < r) :
    0 < ν {r} ↔ ∃ u : E, T (adjoint T u) = ((r ^ 2 / g : ℝ) : ℂ)⁻¹ • u ∧
      S (C (adjoint T u)) = 0 ∧ ⟪ψ, u⟫_ℂ ≠ 0 := by
  rw [atom_iff_projection hK hT hS hsq hg b hρ hr]
  let D := Dark.space T (S ∘L C) (r ^ 2 / g)
  change D.starProjection ψ ≠ 0 ↔ _
  constructor
  · intro h
    have hu := D.starProjection_apply_mem ψ
    obtain ⟨ht, hj⟩ := Dark.mem_space.mp hu
    refine ⟨D.starProjection ψ, ht, hj, ?_⟩
    have hp := Submodule.starProjection_inner_eq_zero ψ _ hu
    rw [inner_sub_left, sub_eq_zero] at hp
    rw [hp, inner_self_ne_zero]
    exact h
  · rintro ⟨u, ht, hj, hu⟩ he
    have hm : u ∈ D := Dark.mem_space.mpr ⟨ht, hj⟩
    have hp := Submodule.starProjection_inner_eq_zero ψ u hm
    rw [he, sub_zero] at hp
    exact hu hp

/-- Genuine poles are simple and occur exactly at the atoms. In the
zero-mass case the order is nonnegative. -/
theorem pole_order (hρ : 0 ≤ ρ) (hr : 0 < r) :
    let f := Dark.frequency M ρ g (Response.surface K C T) ψ
    (0 < ν {r} ↔ meromorphicOrderAt f (r : ℂ) = ↑(-1 : ℤ)) ∧
    (ν {r} = 0 ↔ 0 ≤ meromorphicOrderAt f (r : ℂ)) := by
  intro f
  let lam := r ^ 2 / g
  have hl : 0 < lam := div_pos (sq_pos_of_pos hr) hg
  let a := modalMass T (S ∘L C) ρ ψ lam * r
  have ha : 0 ≤ a := by unfold a modalMass Dissipation.darkMass; positivity
  obtain ⟨G, hG, he⟩ := Dark.local_frequency (C := C) hK hT hS hsq hg hr hl
    (mul_div_cancel₀ _ hg.ne').symm M ρ ψ
  obtain ⟨hz, hp⟩ := order_of_expansion
    (Dark.frequency_meromorphic (C := C) hK hT hS hsq hg M ρ ψ hr) hG he
  have hneg : (↑(-1 : ℤ) : WithTop ℤ) < 0 :=
    WithTop.coe_lt_coe.mpr (show (-1 : ℤ) < 0 by decide)
  rw [atom_at hK hT hS hsq hg b hr]
  change (0 < ENNReal.ofReal a ↔ _) ∧ (ENNReal.ofReal a = 0 ↔ _)
  rcases ha.eq_or_lt with ha | ha
  · have hn : 0 ≤ meromorphicOrderAt f (r : ℂ) := hz ha.symm
    rw [← ha, ENNReal.ofReal_zero]
    exact ⟨iff_of_false (lt_irrefl _) (hneg.trans_le hn).ne', iff_of_true rfl hn⟩
  · have hn : meromorphicOrderAt f (r : ℂ) = ↑(-1 : ℤ) := hp ha.ne'
    rw [hn]
    have hw := ENNReal.ofReal_pos.mpr ha
    exact ⟨iff_of_true hw rfl, iff_of_false hw.ne' hneg.not_ge⟩

theorem smoothLoss_nonneg (hr : 0 < r) :
    0 ≤ smoothLoss (Dark.frequency M ρ g (Response.surface K C T) ψ) r := by
  let f := Dark.frequency M ρ g (Response.surface K C T) ψ
  have ha : AnalyticAt ℝ (smoothLoss f) r :=
    smoothLoss_analytic (C := C) hK hT hS hsq hg M ρ ψ r hr
  have ht : Tendsto (smoothLoss f) (𝓝[≠] r) (𝓝 (smoothLoss f r)) :=
    ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hm : MeromorphicAt f (r : ℂ) := Dark.frequency_meromorphic hK hT hS hsq hg M ρ ψ hr
  apply ge_of_tendsto ht
  filter_upwards [(ofReal_punctured r).eventually hm.eventually_analyticAt,
    (eventually_gt_nhds hr).filter_mono nhdsWithin_le_nhds] with w hw hp
  have h : w ∈ Dark.regular f := ⟨hp, hw⟩
  rw [smoothLoss_regular h]
  have hl : 0 ≤ Dark.loss f w := b.loss_nonneg w
  simpa only [Dark.loss, indicator_of_mem h] using hl

/-- Exact set of atoms on the entire real line. -/
theorem atom_set :
    {r : ℝ | 0 < ν {r}} = range (omega g (modalMass T (S ∘L C) ρ ψ)) := by
  ext r
  constructor
  · intro h
    have hr : 0 < r := (atoms_subset b h).1
    change 0 < ν {r} at h
    rw [atom_at hK hT hS hsq hg b hr, ENNReal.ofReal_pos, mul_pos_iff_of_pos_right hr] at h
    refine ⟨⟨r ^ 2 / g, div_pos (sq_pos_of_pos hr) hg, h⟩, ?_⟩
    change √(g * (r ^ 2 / g)) = r
    rw [mul_div_cancel₀ _ hg.ne', sqrt_sq hr.le]
  · rintro ⟨i, rfl⟩
    change 0 < ν {_}
    rw [atom hK hT hS hsq hg b (omega_pos hg i) i.property.1 (dispersion hg i),
      ENNReal.ofReal_pos]
    exact mul_pos i.property.2 (omega_pos hg i)

theorem active_countable : (active (modalMass T (S ∘L C) ρ ψ)).Countable := by
  let m := modalMass T (S ∘L C) ρ ψ
  have hc := (Dark.exceptional_countable
    (fun _ => Dark.frequency_meromorphic hK hT hS hsq hg M ρ ψ)).mono (atoms_subset b)
  rw [atom_set hK hT hS hsq hg b] at hc
  have hu : (univ : Set (active m)).Countable := by
    apply (hc.preimage (omega_injective hg m)).mono
    exact fun i _ => ⟨i, rfl⟩
  exact countable_coe_iff.mp (countable_univ_iff.mp hu)

theorem off_active :
    ν.restrict (range (omega g (modalMass T (S ∘L C) ρ ψ)))ᶜ =
      Dissipation.smooth (Dark.loss (Dark.frequency M ρ g (Response.surface K C T) ψ)) := by
  rw [← atom_set hK hT hS hsq hg b]
  exact off_atoms b fun _ => Dark.frequency_meromorphic hK hT hS hsq hg M ρ ψ

/-- The full measure is the smooth density plus the pure-point measure of
the active projections. No negative-axis representation is needed here. -/
theorem decomposition :
    let m := modalMass T (S ∘L C) ρ ψ
    let f := Dark.frequency M ρ g (Response.surface K C T) ψ
    ν = Dissipation.smooth (smoothLoss f) +
      Measure.sum (fun i : active m => ENNReal.ofReal (m i * omega g m i) •
        Measure.dirac (omega g m i)) := by
  intro m f
  have hc := active_countable hK hT hS hsq hg b
  let _ : Countable (active m) := hc.to_subtype
  let r := omega g m
  have hd : Pairwise (Function.onFun Disjoint (fun i => ({r i} : Set ℝ))) :=
    fun _ _ hij => disjoint_singleton.mpr ((omega_injective hg m).ne hij)
  have hp : ν.restrict (range r) = Measure.sum (fun i : active m =>
      ENNReal.ofReal (m i * r i) • Measure.dirac (r i)) := by
    rw [← iUnion_singleton_eq_range, Measure.restrict_iUnion hd
      (fun i => measurableSet_singleton (r i))]
    congr 1
    ext1 i
    rw [Measure.restrict_singleton, atom hK hT hS hsq hg b (omega_pos hg i)
      i.property.1 (dispersion hg i)]
  have ho : ν.restrict (range r)ᶜ = Dissipation.smooth (smoothLoss f) := by
    rw [smooth_eq (f := f) (fun _ => Dark.frequency_meromorphic hK hT hS hsq hg M ρ ψ)]
    exact off_active hK hT hS hsq hg b
  rw [← ho, ← hp, add_comm, Measure.restrict_add_restrict_compl (countable_range r).measurableSet]

/-- Weighted version of the deficit, starting from the actual singleton
masses. This also proves integrability of the smooth integrand. -/
theorem weighted_deficit {a : ℝ → ℝ} (hi : Integrable a ν) :
    let m := modalMass T (S ∘L C) ρ ψ
    let f := Dark.frequency M ρ g (Response.surface K C T) ψ
    IntegrableOn (fun w => a w * Dark.loss f w) (Ioi 0) ∧
    HasSum (fun i : active m => m i * omega g m i * a (omega g m i))
      ((∫ w, a w ∂ν) - 2 / π * ∫ w in Ioi 0, a w * Dark.loss f w) := by
  intro m f
  let _ : Countable (active m) := (active_countable hK hT hS hsq hg b).to_subtype
  exact Dissipation.deficit (m := fun i : active m => m i) hi (omega_injective hg m)
    (fun i => (mul_pos i.property.2 (omega_pos hg i)).le)
    (fun i => atom hK hT hS hsq hg b (omega_pos hg i) i.property.1 (dispersion hg i))
    (off_active hK hT hS hsq hg b) (Dark.loss_measurable f) b.loss_nonneg

/-- Both smooth sum rules of (5.2), including convergence of the series
and integrability on the positive ray minus exactly the active frequencies.
The static slope comes from the surface, with B the spectral offset. -/
theorem dark_deficit {B : ℝ}
    (sp : Dissipation.Spectrum ν (Response.axis K C T M ρ g ψ) B) :
    let m := modalMass T (S ∘L C) ρ ψ
    let f := Dark.frequency M ρ g (Response.surface K C T) ψ
    let U := Ioi 0 \ range (omega g m)
    Summable (fun i : active m => m i) ∧
    Summable (fun i : active m => m i / (g * i.val)) ∧
    IntegrableOn (fun w : ℝ => w⁻¹ * (f w).im) U ∧
    IntegrableOn (fun w : ℝ => (w ^ 3)⁻¹ * (f w).im) U ∧
    2 / π * (∫ w in U, w⁻¹ * (f w).im) = M - B - ∑' i : active m, m i ∧
    2 / π * (∫ w in U, (w ^ 3)⁻¹ * (f w).im) =
      ρ * ‖ψ‖ ^ 2 / g - ∑' i : active m, m i / (g * i.val) := by
  intro m f U
  have hs := Response.slope K C T M ρ g ψ
  obtain ⟨hi₁, h₁⟩ := weighted_deficit hK hT hS hsq hg b (sp.first hs).1
  obtain ⟨hi₃, h₃⟩ := weighted_deficit hK hT hS hsq hg b (sp.third hs).1
  have eq₁ : (fun i : active m => m i * omega g m i * (omega g m i)⁻¹) =
      fun i : active m => m i := by
    ext i
    rw [mul_inv_cancel_right₀ (omega_pos hg i).ne']
  have eq₃ : (fun i : active m => m i * omega g m i * (omega g m i ^ 3)⁻¹) =
      fun i : active m => m i / (g * i.val) := by
    ext i
    rw [← dispersion hg i]
    have hp := omega_pos hg i
    field_simp
  rw [eq₁, (sp.first hs).2] at h₁
  rw [eq₃, (sp.third hs).2] at h₃
  let _ : Countable (active m) := (active_countable hK hT hS hsq hg b).to_subtype
  have hc := countable_range (omega g m)
  have hf : ∀ w : ℝ, 0 < w → MeromorphicAt f w :=
    fun _ => Dark.frequency_meromorphic hK hT hS hsq hg M ρ ψ
  obtain ⟨ht₁, he₁⟩ := integral_im hc hf hi₁
  obtain ⟨ht₃, he₃⟩ := integral_im hc hf hi₃
  exact ⟨h₁.summable, h₃.summable, ht₁, ht₃,
    by rw [he₁, h₁.tsum_eq, sub_sub_cancel], by rw [he₃, h₃.tsum_eq, sub_sub_cancel]⟩

omit b in
/-- For a drive in the form range, injectivity identifies the first
total with the inertial form, even if the given spectral offset is abstract. -/
theorem form_deficit (hinj : Function.Injective T) {v : V} {B : ℝ}
    (bd : Dark.Boundary ν (Dark.frequency M ρ g (Response.surface K C T) (T v)))
    (sp : Dissipation.Spectrum ν (Response.axis K C T M ρ g (T v)) B) :
    let m := modalMass T (S ∘L C) ρ (T v)
    let f := Dark.frequency M ρ g (Response.surface K C T) (T v)
    let U := Ioi 0 \ range (omega g m)
    2 / π * (∫ w in U, w⁻¹ * (f w).im) =
      ρ * (‖v‖ ^ 2 + Master.energy S (C v)) - ∑' i : active m, m i ∧
    2 / π * (∫ w in U, (w ^ 3)⁻¹ * (f w).im) =
      ρ * ‖T v‖ ^ 2 / g - ∑' i : active m, m i / (g * i.val) := by
  have high := Response.high_limit K C T S hK hinj hS hsq M ρ hg one_pos v
  rw [show Response.scaled K 1 = K by simp [Response.scaled]] at high
  have hb := tendsto_nhds_unique (Response.offset sp) high
  obtain ⟨_, _, _, _, h₁, h₃⟩ := dark_deficit hK hT hS hsq hg bd sp
  rw [hb, sub_sub_cancel] at h₁
  exact ⟨h₁, h₃⟩

end Normalized

/-! ### Relating the normalized model to a slit energy space

In the slit energy space U the unbaffled problem is the weak equation on
the glued fields (kernel of J). Its trace P may have a kernel even when T
in the normalized model is injective. To compare masses it suffices to
match the rigid compliance and the vanishing of the jump on rigid lifts.
In particular, an injective resistance weight on the jump is harmless.
-/

variable {U G : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  {P : U →L[ℂ] E} {J : U →L[ℂ] G}

omit [CompleteSpace H] in
theorem modalMass_congr {X : V →L[ℂ] H}
    (hc : Master.compliance T = Master.compliance P)
    (hj : ∀ u, X (adjoint T u) = 0 ↔ J (adjoint P u) = 0) (ρ : ℝ) (ψ : E) :
    modalMass T X ρ ψ = modalMass P J ρ ψ := by
  funext lam
  have aux (D D' : Submodule ℂ E) [D.HasOrthogonalProjection] [D'.HasOrthogonalProjection]
      (h : D = D') : Dissipation.darkMass ρ lam D ψ = Dissipation.darkMass ρ lam D' ψ := by
    subst D'
    rfl
  apply aux
  ext u
  have he : T (adjoint T u) = P (adjoint P u) := congrArg (fun A : E →L[ℂ] E => A u) hc
  rw [Dark.mem_space, Dark.mem_space, he, hj]

/-- A nonzero dark projection gives an unbaffled eigenfield. Its weak
equation actually holds for every test field, so this direction needs
no density assumption on the sum of the two kernels. -/
theorem active_subset_glued (hρ : 0 < ρ) :
    active (modalMass P J ρ ψ) ⊆ gluedEigenvalues P J := by
  rintro lam ⟨hl, hm⟩
  let D := Dark.space P J lam
  let u := D.starProjection ψ
  have hu : u ≠ 0 := (Dissipation.darkMass_pos_iff hρ hl D ψ).mp hm
  obtain ⟨ht, hj⟩ := Dark.mem_space.mp (show u ∈ D from D.starProjection_apply_mem ψ)
  have hn : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  have hp : P ((lam : ℂ) • adjoint P u) = u := by
    rw [map_smul, ht, smul_inv_smul₀ hn]
  refine ⟨hl, (lam : ℂ) • adjoint P u, ne_of_eq_of_ne hp hu, ?_, ?_⟩
  · rw [map_smul, hj, smul_zero]
  · intro v _
    rw [hp, inner_smul_right, adjoint_inner_right]

include hK hT hS hsq hg b

/-- The weak conormal characterization also follows when glued and
zero-trace tests jointly determine continuous functionals on the slit space. -/
theorem atom_iff_unbaffled (hρ : 0 < ρ) (hr : 0 < r)
    (hc : Master.compliance T = Master.compliance P)
    (hj : ∀ u, S (C (adjoint T u)) = 0 ↔ J (adjoint P u) = 0)
    (hd : Dense ((J.ker ⊔ P.ker : Submodule ℂ U) : Set U)) :
    let lam := r ^ 2 / g
    0 < ν {r} ↔ ∃ u : E, ⟪ψ, u⟫_ℂ ≠ 0 ∧ ∃ p : U, P p = u ∧ J p = 0 ∧
      (∀ v, J v = 0 → ⟪v, p⟫_ℂ = (lam : ℂ) * ⟪P v, u⟫_ℂ) ∧
      (∀ v, P v = 0 → ⟪v, p⟫_ℂ = 0) := by
  intro lam
  have hl : 0 < lam := div_pos (sq_pos_of_pos hr) hg
  rw [atom_iff_mode hK hT hS hsq hg b hρ hr]
  apply exists_congr
  intro u
  have he : T (adjoint T u) = P (adjoint P u) := congrArg (fun A : E →L[ℂ] E => A u) hc
  rw [← Dark.unbaffled_iff hl hd, Dark.mem_space, hj, he, ← and_assoc, and_comm]

/-- With the slit-space realization specified, the two series may run
over all unbaffled eigenvalues, including those with zero projected mass.
The integral still excludes only the positive-mass frequencies. -/
theorem glued_deficit (hρ : 0 < ρ)
    (hc : Master.compliance T = Master.compliance P)
    (hj : ∀ u, S (C (adjoint T u)) = 0 ↔ J (adjoint P u) = 0)
    {B : ℝ} (sp : Dissipation.Spectrum ν (Response.axis K C T M ρ g ψ) B) :
    let m := modalMass P J ρ ψ
    let f := Dark.frequency M ρ g (Response.surface K C T) ψ
    let A := Ioi 0 \ range (omega g m)
    Summable (fun i : gluedEigenvalues P J => m i) ∧
    Summable (fun i : gluedEigenvalues P J => m i / (g * i.val)) ∧
    2 / π * (∫ w in A, w⁻¹ * (f w).im) = M - B - ∑' i : gluedEigenvalues P J, m i ∧
    2 / π * (∫ w in A, (w ^ 3)⁻¹ * (f w).im) =
      ρ * ‖ψ‖ ^ 2 / g - ∑' i : gluedEigenvalues P J, m i / (g * i.val) := by
  intro m f A
  have h := dark_deficit hK hT hS hsq hg b sp
  rw [modalMass_congr (X := S ∘L C) hc hj] at h
  obtain ⟨hs₁, hs₃, _, _, h₁, h₃⟩ := h
  have hsub : active m ⊆ gluedEigenvalues P J := active_subset_glued hρ
  have extend (a : ℝ → ℝ) (hz : ∀ x, m x = 0 → a x = 0) {L : ℝ}
      (hs : HasSum (fun i : active m => a i) L) :
      HasSum (fun i : gluedEigenvalues P J => a i) L := by
    refine ((inclusion_injective hsub).hasSum_iff ?_).mp hs
    intro i hi
    rw [range_inclusion] at hi
    have hp : 0 < i.val := i.property.1
    have hn : 0 ≤ m i := by
      unfold m modalMass Dissipation.darkMass
      positivity
    exact hz i (le_antisymm (not_lt.mp fun hpos => hi ⟨hp, hpos⟩) hn)
  have he₁ := extend m (fun _ h => h) hs₁.hasSum
  have he₃ := extend (fun x => m x / (g * x)) (fun _ h => by rw [h, zero_div]) hs₃.hasSum
  exact ⟨he₁.summable, he₃.summable, by rw [he₁.tsum_eq]; exact h₁,
    by rw [he₃.tsum_eq]; exact h₃⟩

end Surface

end Sloshing.Atoms
