-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Dissipation
public import Sloshing.Master

public import Sloshing.Definitions

@[expose] public section

noncomputable section
namespace Sloshing.Response

open ContinuousLinearMap Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal

/-! # From normalized transmission to the dynamic mass

F carries rigid form coordinates, E is the physical trace space and H is the
pore space. The embedding B sends a form vector to its trace. In the canonical
normalization B is the inverse square root of the rigid surface operator.
Nothing requires a bounded inverse of B or a discrete spectrum.
-/

variable {E H F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

open Master

variable (K : H →L[ℂ] H) (C : F →L[ℂ] H) (B : F →L[ℂ] E)

theorem surface_analytic {s : ℂ} (hu : IsUnit (1 + s • K)) (hv : IsUnit (material K C s)) :
    AnalyticAt ℂ (surface K C B) s := by
  have h := (analyticAt_inverse (𝕜 := ℂ) hv.unit).comp_of_eq (material_analytic K C hu) rfl
  exact postcompose_analytic (precompose_analytic h (adjoint B)) B

@[simp] theorem material_zero : material K C 0 = 1 := by
  ext x
  simp [material]

@[simp] theorem surface_zero : surface K C B 0 = compliance B := by
  simp [surface, compliance]
  rfl

theorem surface_at_zero : AnalyticAt ℂ (surface K C B) 0 :=
  surface_analytic K C B (by simp) (by simp)

theorem surface_at_regular (hK : K.IsPositive) {s : ℂ} (hs : s ∈ Complex.slitPlane) :
    AnalyticAt ℂ (surface K C B) s :=
  surface_analytic K C B (resolvent_unit hK hs) (material_unit K C hK hs)

/-- The normalized material equation and the physical response vector. -/
theorem solve {s : ℂ} (h : IsUnit (material K C s)) (ψ : E) :
    let y := Ring.inverse (material K C s) (adjoint B ψ)
    material K C s y = adjoint B ψ ∧ surface K C B s ψ = B y := by
  exact ⟨congrArg (fun T : F →L[ℂ] F => T (adjoint B ψ)) (Ring.mul_inverse_cancel _ h), rfl⟩

/-- A first-order expansion of the full inverse in form coordinates.
Both occurrences of the resolvent are retained in the exact remainder. -/
theorem inverse_expansion (x : F) :
    ∃ e : ℂ → F, ContinuousAt e 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
      Ring.inverse (material K C s) x =
        x - s • adjoint C (K (C x)) + s ^ 2 • e s := by
  let y := fun s => Ring.inverse (material K C s) x
  let q := fun s => Master.resolvent K s (C (y s))
  let d := fun s => K (q s) + C (adjoint C (K (q s)))
  have h0 : IsUnit (material K C 0) := by simp
  have ha := material_analytic K C (s := 0) (by simp)
  have hi := (analyticAt_inverse (𝕜 := ℂ) h0.unit).comp_of_eq ha rfl
  have hy : ContinuousAt y 0 :=
    (((ContinuousLinearMap.apply ℂ F x).analyticAt _).comp hi).continuousAt
  have hq : ContinuousAt q 0 := (resolvent_analytic (K := K) (s := 0)
    (by simp)).continuousAt.clm_apply (C.continuous.continuousAt.comp hy)
  have hd : ContinuousAt d 0 := by unfold d; fun_prop
  refine ⟨fun s => adjoint C (K (d s)), by fun_prop, ?_⟩
  have hu : ∀ᶠ s in 𝓝 (0 : ℂ), IsUnit (1 + s • K) :=
    (show ContinuousAt (fun s : ℂ => 1 + s • K) 0 by fun_prop).tendsto.eventually
      (Units.isOpen.eventually_mem (by simp))
  have hv : ∀ᶠ s in 𝓝 (0 : ℂ), IsUnit (material K C s) :=
    ha.continuousAt.tendsto.eventually (Units.isOpen.eventually_mem h0)
  filter_upwards [hu, hv] with s h1 h2
  have hy' : y s + s • adjoint C (K (q s)) = x := by
    rw [← map_smul]
    exact congrArg (fun T : F →L[ℂ] F => T x) (Ring.mul_inverse_cancel _ h2)
  have hq' : q s + s • d s = C x := by
    have he : q s + s • K (q s) = C (y s) := resolvent_eq h1 _
    unfold d
    rw [smul_add, ← add_assoc, he, ← map_smul, ← map_add, hy']
  change y s = _
  rw [← hq', map_add, map_smul, map_add, map_smul, smul_add, smul_smul, ← sq,
    ← sub_sub, sub_add_cancel, ← hy', add_sub_cancel_right]

/-- The linear coefficient is exactly minus the squared normalized jump.
S is the self-adjoint square root of K, and S C is the weighted jump. -/
theorem taylor (S : H →L[ℂ] H) (hS : IsSelfAdjoint S) (hsq : S ∘L S = K) (ψ : E) :
    ∃ e : ℂ → ℂ, ContinuousAt e 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
      ⟪ψ, surface K C B s ψ⟫_ℂ =
        ((‖adjoint B ψ‖ ^ 2 : ℝ) : ℂ) - s * (‖S (C (adjoint B ψ))‖ ^ 2 : ℝ) + s ^ 2 * e s := by
  let x := adjoint B ψ
  obtain ⟨e, he, h⟩ := inverse_expansion K C x
  refine ⟨fun s => ⟪x, e s⟫_ℂ, continuousAt_const.inner he, ?_⟩
  filter_upwards [h] with s hs
  have hc : ⟪x, adjoint C (K (C x))⟫_ℂ = ((‖S (C x)‖ ^ 2 : ℝ) : ℂ) := by
    rw [adjoint_inner_right, ← hsq, comp_apply, ← hS.adjoint_eq, adjoint_inner_right,
      hS.adjoint_eq, self_pair]
  change ⟪ψ, B (Ring.inverse (material K C s) x)⟫_ℂ = _
  rw [← adjoint_inner_left, hs, inner_add_right, inner_sub_right,
    inner_smul_right, inner_smul_right, self_pair]
  exact congrArg (fun z => ((‖x‖ ^ 2 : ℝ) : ℂ) - s * z + s ^ 2 * ⟪x, e s⟫_ℂ) hc

/-- Law 5 in the complex frequency variable. The linear inverse coefficient
and the continuous remainder are obtained from the normalized material. -/
theorem branch (S : H →L[ℂ] H) (hS : IsSelfAdjoint S) (hsq : S ∘L S = K)
    (M ρ g : ℝ) (ψ : E) (hg : 0 < g) :
    ∃ e : ℂ → ℂ, ContinuousAt e 0 ∧ ∀ᶠ w in 𝓝 (0 : ℂ),
      Dissipation.mass M ρ g (surface K C B) ψ (-Complex.I * w) =
      M + (ρ : ℂ) * (‖ψ‖ : ℂ) ^ 2 / g * w ^ 2 +
        (ρ : ℂ) / (g : ℂ) ^ 2 * (‖adjoint B ψ‖ ^ 2 : ℝ) * w ^ 4 +
        Complex.I * (ρ : ℂ) / (g : ℂ) ^ 2 *
          (‖S (C (adjoint B ψ))‖ ^ 2 : ℝ) * w ^ 5 + w ^ 6 * e w := by
  obtain ⟨_, he, ht⟩ := taylor K C B S hS hsq ψ
  exact Dissipation.branch_expansion (surface_at_zero K C B) M ρ g
    (‖adjoint B ψ‖ ^ 2) (‖S (C (adjoint B ψ))‖ ^ 2) ψ hg he ht

/-! ## Scaling the resistance -/

omit [CompleteSpace H] in
theorem resolvent_scale (a : ℝ) (s : ℂ) :
    Master.resolvent (scaled K a) s = Master.resolvent K (s / a) := by
  rw [Master.resolvent, Master.resolvent, scaled, smul_smul, div_eq_mul_inv]

theorem material_scale (a : ℝ) (s : ℂ) :
    material (scaled K a) C s = material K C (s / a) := by
  unfold material
  rw [resolvent_scale, scaled, smul_mul_assoc, smul_smul, div_eq_mul_inv]

theorem surface_scale (a : ℝ) (s : ℂ) :
    surface (scaled K a) C B s = surface K C B (s / a) := by
  rw [surface, surface, material_scale]

theorem exact_scale {a : ℝ} (ha : 0 < a) (u : ℂ) :
    surface (scaled K a) C B (a * u) = surface K C B u := by
  rw [surface_scale, mul_div_cancel_left₀ _ (show (a : ℂ) ≠ 0 by exact_mod_cast ha.ne')]

/-- Norm convergence of the inverse surface operator at each fixed frequency. -/
theorem rigid_limit (s : ℂ) :
    Tendsto (fun a => surface (scaled K a) C B s) atTop (𝓝 (compliance B)) := by
  have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [Complex.ofReal_zero] at ht
  have h := (surface_at_zero K C B).continuousAt.tendsto
  rw [surface_zero] at h
  have hl := ht.const_mul s
  rw [mul_zero] at hl
  simpa only [surface_scale, Function.comp_def, div_eq_mul_inv, Complex.ofReal_inv] using
    h.comp hl

/-- The expansion to first order also gives the operator-norm rate at
fixed frequency by differentiability at zero. -/
theorem rigid_rate (s : ℂ) :
    (fun a : ℝ => surface (scaled K a) C B s - compliance B)
      =O[atTop] (fun a : ℝ => s / (a : ℂ)) := by
  have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [Complex.ofReal_zero] at ht
  have hl := ht.const_mul s
  rw [mul_zero] at hl
  have h := (surface_at_zero K C B).differentiableAt.isBigO_sub
  simpa only [surface_scale, surface_zero, Function.comp_def, div_eq_mul_inv, Complex.ofReal_inv,
    sub_zero] using h.comp_tendsto hl

theorem slope (M ρ g : ℝ) (ψ : E) :
    Dissipation.StaticSlope (axis K C B M ρ g ψ) M (ρ * ‖ψ‖ ^ 2 / g) :=
  Dissipation.mass_slope (surface_at_zero K C B) g M ρ ψ (.of_forall fun _ => rfl)

theorem rigid_axis_limit (M ρ : ℝ) {g : ℝ} (hg : 0 < g) (ψ : E)
    (t : ℝ) (ht : 0 < t) :
    Tendsto (fun a => axis (scaled K a) C B M ρ g ψ t) atTop (𝓝 (rigid B M ρ g ψ t)) := by
  let s : ℂ := Real.sqrt t
  let c := s ^ 2 / (g : ℂ)
  have hu : IsUnit (1 + c • compliance B) := by
    have hc : c = ((t / g : ℝ) : ℂ) := by
      rw [Complex.ofReal_div]
      unfold c s
      rw [← Complex.ofReal_pow, Real.sq_sqrt ht.le]
    rw [hc]
    exact resolvent_unit (compliance_pos B) (Complex.ofReal_mem_slitPlane.mpr (div_pos ht hg))
  have hl := tendsto_const_nhds (x := (1 : E →L[ℂ] E)) |>.add
    ((rigid_limit K C B s).const_smul c)
  have hi : ContinuousAt Ring.inverse (1 + c • compliance B) :=
    (analyticAt_inverse (𝕜 := ℂ) hu.unit).continuousAt
  have hv := ((ContinuousLinearMap.apply ℂ E ψ).continuous.tendsto _).comp (hi.tendsto.comp hl)
  have hw := ((tendsto_const_nhds (x := ψ)).inner (𝕜 := ℂ) hv).const_mul ((ρ : ℂ) * c)
  exact (Complex.continuous_re.tendsto _).comp ((tendsto_const_nhds (x := (M : ℂ))).sub hw)

variable {M ρ g m : ℝ} {N : ℝ → Measure ℝ} {ψ : E}

theorem family
    (sp : ∀ a : ℝ, 0 < a →
      Dissipation.Spectrum (N a) (axis (scaled K a) C B M ρ g ψ) m) :
    Dissipation.DarcyFamily N (fun a => axis (scaled K a) C B M ρ g ψ)
      m M (ρ * ‖ψ‖ ^ 2 / g) :=
  ⟨sp, fun _ _ => slope _ _ _ _ _ _ _⟩

/-- The cutoff inequality needs only the spectral representations. The
operator convergence and the common static slopes follow from the model. -/
theorem fixed_cutoff {ν : Measure ℝ} {mr : ℝ} (_hK : K.IsPositive) (hg : 0 < g)
    (sp : ∀ a : ℝ, 0 < a →
      Dissipation.Spectrum (N a) (axis (scaled K a) C B M ρ g ψ) m)
    (sr : Dissipation.Spectrum ν (rigid B M ρ g ψ) mr) {c : ℝ} (hc : 0 < c) :
    limsup (fun a => ∫ w in Set.Iic c, w⁻¹ ∂N a) atTop ≤ (∫ w in Set.Iic c, w⁻¹ ∂ν) ∧
    (∫ w in Set.Iic c, w⁻¹ ∂ν) ≤ M - mr := by
  have hr : Dissipation.StaticSlope (rigid B M ρ g ψ) M (ρ * ‖ψ‖ ^ 2 / g) :=
    Dissipation.mass_slope (L := fun _ => compliance B) analyticAt_const
      g M ρ ψ (.of_forall fun _ => rfl)
  exact (family K C B sp).fixed_cutoff sr hr (rigid_axis_limit K C B M ρ hg ψ) hc

/-- The resistance multiplier acts on γ^(-1/2) by the inverse square root. -/
def resistance (W : H →L[ℂ] H) (a : ℝ) : H →L[ℂ] H :=
  ((Real.sqrt a : ℂ)⁻¹) • W

theorem compliance_scale (T : E →L[ℂ] H) (W : H →L[ℂ] H) {a : ℝ} (ha : 0 < a) :
    compliance (resistance W a ∘L T) = scaled (compliance (W ∘L T)) a := by
  let r := (Real.sqrt a : ℂ)⁻¹
  have h : resistance W a ∘L T = r • (W ∘L T) := rfl
  have hr : starRingEnd ℂ r = r := by simp [r]
  have hh : r * r = (a : ℂ)⁻¹ := by
    unfold r
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt ha.le]
  rw [h, compliance, map_smulₛₗ, hr, scaled, compliance]
  ext x
  rw [comp_apply, smul_apply, smul_apply, map_smul, smul_smul, hh]
  rfl

theorem relaxation_scale (J : E →L[ℂ] H) (D W : H →L[ℂ] H) {a : ℝ} (ha : 0 < a) :
    relaxation J D (resistance W a) = scaled (relaxation J D W) a :=
  compliance_scale (augmented J D) W ha

/-- The same C realizes the physically rescaled weighted jump. -/
theorem weighted_pair (S : H →L[ℂ] H) (hS : IsSelfAdjoint S) (hsq : S ∘L S = K)
    (X : F →L[ℂ] H) (W : H →L[ℂ] H) (hx : ∀ v, S (C v) = W (X v))
    {a : ℝ} (ha : 0 < a) {s : ℂ} (hu : IsUnit (1 + s • scaled K a)) (u v : F) :
    ⟪u, material (scaled K a) C s v⟫_ℂ = ⟪u, v⟫_ℂ +
      ⟪resistance W a (X u), flux (scaled K a) s (resistance W a (X v))⟫_ℂ := by
  have hs : IsSelfAdjoint (resistance S a) := by
    rw [isSelfAdjoint_iff, star_eq_adjoint, resistance, map_smulₛₗ, hS.adjoint_eq]
    simp
  have ht : resistance S a ∘L resistance S a = scaled K a := by
    ext x
    simp only [resistance, comp_apply, smul_apply, map_smul, smul_smul, ← mul_inv,
      ← Complex.ofReal_mul, Real.mul_self_sqrt ha.le, scaled, ← hsq]
  rw [material_pair _ _ _ hs ht hu]
  simp only [resistance, smul_apply, hx]

/-- A bounded lift as in the master lemma constructs the coupling and
identifies the physical quintic loss coefficient. -/
theorem from_lifts {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (T : G →L[ℂ] H) (W : H →L[ℂ] H) (X : F →L[ℂ] H)
    (hw : Function.Injective W) (hd : (W ∘L T).range.topologicalClosure = ⊤)
    {b : ℝ} (hb : 0 ≤ b)
    (lift : ∀ v, ∃ u, T u = X v ∧ energy T u ≤ b * ‖v‖ ^ 2) :
    ∃ C : F →L[ℂ] H, ‖C‖ ^ 2 ≤ b ∧
      (∀ v, (adjoint (W ∘L T)).abs (C v) = W (X v)) ∧
      ∀ (M ρ g : ℝ) (ψ : E), 0 < g → ∃ r : ℝ → ℝ, ContinuousAt r 0 ∧
        ∀ᶠ w in 𝓝 (0 : ℝ),
          (Dissipation.mass M ρ g (surface (compliance (W ∘L T)) C B) ψ
            (-Complex.I * Complex.ofReal w)).im =
            ρ / g ^ 2 * ‖W (X (adjoint B ψ))‖ ^ 2 * w ^ 5 + w ^ 6 * r w := by
  obtain ⟨C, hC, hx⟩ := bounded_coupling T W X hw hd hb lift
  refine ⟨C, hC, hx, fun M ρ g ψ hg => ?_⟩
  have hsq : (adjoint (W ∘L T)).abs ∘L (adjoint (W ∘L T)).abs = compliance (W ∘L T) := by
    rw [abs_comp_abs, adjoint_adjoint]
    rfl
  obtain ⟨e, he, ht⟩ := taylor _ C B _ (isSelfAdjoint_abs _) hsq ψ
  simp only [hx] at ht
  exact Dissipation.quintic_loss (surface_at_zero _ C B) M ρ g
    (‖adjoint B ψ‖ ^ 2) (‖W (X (adjoint B ψ))‖ ^ 2) ψ hg he ht

/-! ## The moving frequency scale

On the positive real axis the normalized material is positive and invertible.
Factoring it in form space lets the master response limit replace a separate
spectral representation for each frequency.
-/

theorem material_positive (hK : K.IsPositive) {u : ℝ} (hu : 0 < u) :
    (material K C u).IsPositive := by
  have hs := Complex.ofReal_mem_slitPlane.mpr hu
  rw [isPositive_iff_complex]
  intro v
  let y := Master.resolvent K u (C v)
  have hy : y + (u : ℂ) • K y = C v := resolvent_eq (resolvent_unit hK hs) _
  obtain ⟨a, ha, he⟩ := positive_pair hK y
  have eq : ⟪v, material K C u v⟫_ℂ =
      ((‖v‖ ^ 2 + u * a + ‖(u : ℂ) • K y‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪v, v + adjoint C ((u : ℂ) • K y)⟫_ℂ = _
    rw [inner_add_right, adjoint_inner_right, ← hy, inner_add_left, self_pair, self_pair,
      inner_smul_right, he, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_add,
      add_assoc]
  rw [← inner_conj_symm, eq]
  simp only [RCLike.re_to_complex, Complex.conj_ofReal, Complex.ofReal_re]
  exact ⟨trivial, by positivity⟩

/-- Square-root factorization on the actual form domain, with sharp energy
of the lifted drive. The trace map need only be injective. -/
theorem factor (hB : Function.Injective B) {A : F →L[ℂ] F}
    (hA : A.IsPositive) (hu : IsUnit A) (v : F) :
    ∃ (T : F →L[ℂ] E) (w : F), T w = B v ∧
      compliance T = B ∘L Ring.inverse A ∘L adjoint B ∧ energy T w = (⟪v, A v⟫_ℂ).re := by
  let P := CFC.sqrt A
  have hp : IsSelfAdjoint P := (CFC.sqrt_nonneg A).isSelfAdjoint
  have h2 : P * P = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hi : IsUnit P := isUnit_mul_self_iff.mp (h2.symm ▸ hu)
  let T := B ∘L Ring.inverse P
  have ht : Function.Injective T := hB.comp (fun x y h => by
    have he := congrArg P h
    change (P * Ring.inverse P) x = (P * Ring.inverse P) y at he
    rw [Ring.mul_inverse_cancel _ hi] at he
    exact he)
  refine ⟨T, P v, ?_, ?_, ?_⟩
  · change B ((Ring.inverse P * P) v) = B v
    rw [Ring.inverse_mul_cancel _ hi]
    rfl
  · have hev : Ring.inverse A = Ring.inverse P * Ring.inverse P := by
      apply (congrArg Ring.inverse h2.symm).trans
      exact Ring.inverse_mul (Or.inl hi)
    rw [compliance, show T = B ∘L Ring.inverse P from rfl, adjoint_comp,
      hp.ringInverse.adjoint_eq, hev]
    rfl
  · have hk : T.ker = ⊥ := LinearMap.ker_eq_bot.mpr ht
    rw [energy, (harmonic_fixed T).mpr (by simp [hk]), ← h2]
    change ‖P v‖ ^ 2 = (⟪v, P (P v)⟫_ℂ).re
    have he : ⟪P v, P v⟫_ℂ = ⟪v, P (P v)⟫_ℂ := by
      rw [← adjoint_inner_right P, hp.adjoint_eq]
    rw [← he, self_pair, Complex.ofReal_re]

/-- The analytic expression on the negative axis is a scalar multiple of
the master flux, evaluated at σ = s²/g. -/
theorem axis_flux {u : ℝ} (hu : 0 < u) (ψ : E) :
    axis K C B M ρ g ψ (u ^ 2) =
      M - ρ * (⟪ψ, flux (surface K C B u) ((↑(u ^ 2 / g : ℝ)) : ℂ) ψ⟫_ℂ).re := by
  unfold axis Dissipation.mass Dissipation.response Dissipation.shifted flux Master.resolvent
  rw [Real.sqrt_sq hu.le, Complex.ofReal_div, Complex.ofReal_pow, inner_smul_right, mul_assoc,
    Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

theorem scale_flux {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (ψ : E) :
    axis (scaled K a) C B M ρ g ψ ((a * u) ^ 2) =
      M - ρ * (⟪ψ, flux (surface K C B u) ((↑((a * u) ^ 2 / g : ℝ)) : ℂ) ψ⟫_ℂ).re := by
  rw [axis_flux _ _ _ (mul_pos ha hu), Complex.ofReal_mul a u, exact_scale K C B ha]

theorem moving_limit (hK : K.IsPositive) (hB : Function.Injective B)
    (M ρ : ℝ) (hg : 0 < g) {u : ℝ} (hu : 0 < u) (v : F) :
    Tendsto (fun a : ℝ => axis (scaled K a) C B M ρ g (B v) ((a * u) ^ 2)) atTop
      (𝓝 (M - ρ * (⟪v, material K C u v⟫_ℂ).re)) := by
  obtain ⟨T, w, hw, ht, he⟩ := factor B hB (material_positive K C hK hu)
    (material_unit K C hK (Complex.ofReal_mem_slitPlane.mpr hu)) v
  have hf := response_limit T w
  rw [hw, he, ht] at hf
  have ha : Tendsto (fun a : ℝ => (a * u) ^ 2 / g) atTop atTop := by
    simpa only [div_eq_mul_inv, Function.comp_def, id_eq] using
      ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp
        (tendsto_id.atTop_mul_const hu)).atTop_mul_const (inv_pos.mpr hg)
  have hl := (Complex.continuous_re.tendsto _).comp (hf.comp ha)
  rw [Complex.ofReal_re] at hl
  refine (tendsto_const_nhds.sub (hl.const_mul ρ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha'
  exact (scale_flux K C B ha' hu (B v)).symm

/-! ## Relaxation measure and exact migration -/

variable (S : H →L[ℂ] H) {v : F} {μ : Measure ℝ}

omit [CompleteSpace F] in
theorem rate_mass (hK : K.IsPositive) (hS : IsSelfAdjoint S) (hsq : S ∘L S = K)
    (hm : ScalarMeasure K (S (C v)) μ) (hρ : 0 ≤ ρ) :
    IsFiniteMeasure (rates ρ μ) ∧ (∀ᵐ τ ∂rates ρ μ, 0 < τ) ∧
      (rates ρ μ).real Set.univ = ρ * energy S (C v) := by
  have h := response_limit S (C v)
  rw [compliance, hS.adjoint_eq, hsq] at h
  have eq := stieltjes_mass hK hm h
  have hi : IsFiniteMeasure (stieltjes μ) := ⟨eq.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨Measure.smul_finite _ ENNReal.ofReal_ne_top,
    Measure.ae_smul_measure ((stieltjes_support hm).mono fun _ h => h.1) _, ?_⟩
  change (ENNReal.ofReal ρ * stieltjes μ Set.univ).toReal = _
  rw [eq, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hρ, ENNReal.toReal_ofReal (by unfold energy; positivity)]

/-- The deficit at a fixed positive Laplace parameter is the complementary
Stieltjes integral of the same measure as in the material form. -/
theorem form_deficit (hK : K.IsPositive) (hS : IsSelfAdjoint S) (hsq : S ∘L S = K)
    (hm : ScalarMeasure K (S (C v)) μ) (hρ : 0 ≤ ρ) {u : ℝ} (hu : 0 < u) :
    ρ * (‖v‖ ^ 2 + energy S (C v)) - ρ * (⟪v, material K C u v⟫_ℂ).re =
      ∫ τ, τ / (u + τ) ∂rates ρ μ := by
  obtain ⟨hi, hp, he⟩ := rate_mass K C S hK hS hsq hm hρ
  have hs := Complex.ofReal_mem_slitPlane.mpr hu
  obtain ⟨h1, h2⟩ := stieltjes_formula hK hm hs
  have hv : (⟪S (C v), flux K u (S (C v))⟫_ℂ).re =
      ∫ τ, u / (u + τ) ∂stieltjes μ := by
    rw [h2]
    refine (integral_re h1).symm.trans ?_
    apply integral_congr_ae
    filter_upwards with τ
    change ((u : ℂ) / ((u : ℂ) + τ)).re = _
    rw [← Complex.ofReal_add, ← Complex.ofReal_div, Complex.ofReal_re]
  have hk : Integrable (fun τ => u / (u + τ)) (rates ρ μ) := by
    refine (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (hp.mono fun τ ht => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have heq : (∫ τ, τ / (u + τ) ∂rates ρ μ) =
      ρ * energy S (C v) - ρ * ∫ τ, u / (u + τ) ∂stieltjes μ := by
    have hid : (fun τ => τ / (u + τ)) =ᵐ[rates ρ μ] fun τ => 1 - u / (u + τ) := by
      filter_upwards [hp] with τ ht
      have hx : 0 < u + τ := by positivity
      field_simp
      ring
    rw [integral_congr_ae hid, integral_sub (integrable_const _) hk, integral_const,
      smul_eq_mul, mul_one, he, rates, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal hρ]
  rw [material_pair K C S hS hsq (resolvent_unit hK hs), self_pair, Complex.add_re,
    Complex.ofReal_re, hv, heq]
  ring

/-- Migration directly from the normalized operators and the scalar spectral
measure of K. No energy measures for the frozen surface operators are inputs. -/
theorem migration (hK : K.IsPositive) (hB : Function.Injective B)
    (hS : IsSelfAdjoint S) (hsq : S ∘L S = K)
    (hm : ScalarMeasure K (S (C v)) μ) (hρ : 0 ≤ ρ) (hg : 0 < g)
    (sp : ∀ a : ℝ, 0 < a → Dissipation.Spectrum (N a) (axis (scaled K a) C B M ρ g (B v))
      (M - ρ * (‖v‖ ^ 2 + energy S (C v)))) :
    let Q := Dissipation.profile (ρ * ‖v‖ ^ 2) (rates ρ μ)
    Q.real (Set.Ioi 0) = ρ * energy S (C v) ∧
    ∀ f : ℝ → ℝ, Continuous f → ∀ c : ℝ, (∀ x, |f x| ≤ c) →
      Tendsto (fun a => ∫ x, f x ∂Dissipation.rescale (N a) a) atTop (𝓝 (∫ x, f x ∂Q)) := by
  intro Q
  let P := fun a => Dissipation.rescale (N a) a
  let R := ρ * ‖v‖ ^ 2
  obtain ⟨hi, hp, he⟩ := rate_mass K C S hK hS hsq hm hρ
  obtain ⟨hq, hmass, hpos⟩ := Dissipation.profile_mass (show 0 ≤ R by unfold R; positivity) hp
  refine ⟨hpos.trans he, ?_⟩
  have hf : ∀ᶠ a in atTop, IsFiniteMeasure (P a) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    exact (sp a ha).rescale_finite (slope _ _ _ _ _ _ _) _
  have mass : ∀ᶠ a in atTop, (P a).real Set.univ = Q.real Set.univ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    unfold P Q
    rw [(sp a ha).rescale_mass (slope _ _ _ _ _ _ _), hmass, he]
    unfold R
    ring
  have probe (u : ℝ) (hu : 0 < u) :
      Tendsto (fun a => ∫ x, Dissipation.probe u x ∂P a) atTop
        (𝓝 (∫ x, Dissipation.probe u x ∂Q)) := by
    have hl := (moving_limit K C B hK hB M ρ hg hu v).sub_const
      (M - ρ * (‖v‖ ^ 2 + energy S (C v)))
    unfold Q
    rw [Dissipation.profile_probe _ hp hu, ← form_deficit K C S hK hS hsq hm hρ hu,
      show ρ * (‖v‖ ^ 2 + energy S (C v)) - ρ * (⟪v, material K C u v⟫_ℂ).re =
        M - ρ * (⟪v, material K C u v⟫_ℂ).re - (M - ρ * (‖v‖ ^ 2 + energy S (C v))) by ring]
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    exact ((sp a ha).rescale_transform ha hu).symm
  have T : Dissipation.TransformLimit P Q := by
    refine ⟨hq, hf, ⟨_, mass.mono fun _ h => h.le⟩, ?_⟩
    intro t ht
    rw [Dissipation.integral_resolvent ht]
    refine (Tendsto.div_const (tendsto_const_nhds.sub (probe _ (Real.sqrt_pos.mpr ht))) _).congr' ?_
    filter_upwards [hf, mass] with a ha h
    rw [Dissipation.integral_resolvent ht, h]
  intro f hc c hb
  exact T.weak ((eventually_gt_atTop (0 : ℝ)).mono fun a ha =>
    (sp a ha).rescale_support ha) (Dissipation.profile_support _ _) mass hc hb

/-! ## High-frequency offset without simultaneous spectral convergence -/

/-- The regularized dual solution recovers the minimum-energy lift in norm. -/
theorem lift_limit (T : F →L[ℂ] H) (x : F) :
    Tendsto (fun u : ℝ => adjoint T (flux (compliance T) u (T x))) atTop
      (𝓝 (harmonic T x)) := by
  have h := (Complex.continuous_re.tendsto _).comp (response_limit T x)
  rw [Complex.ofReal_re] at h
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), h.eventually
    (lt_mem_nhds (sub_lt_self (energy T x) (sq_pos_of_pos hε)))] with u hu ha
  let q := flux (compliance T) u (T x)
  have he := dual_identity T ((trace_harmonic T x).trans (normal_eq T hu (T x))) q
  rw [trace_harmonic] at he
  change energy T x - ε ^ 2 < (⟪T x, q⟫_ℂ).re at ha
  change ‖harmonic T x - adjoint T q‖ ^ 2 + u⁻¹ * ‖q‖ ^ 2 =
    energy T x - (⟪T x, q⟫_ℂ).re +
      ‖adjoint T q - adjoint T q‖ ^ 2 + u⁻¹ * ‖q - q‖ ^ 2 at he
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero] at he
  rw [dist_eq_norm, norm_sub_rev]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (by
    change ‖harmonic T x - adjoint T q‖ ^ 2 < ε ^ 2
    linarith [mul_nonneg (inv_pos.mpr hu).le (sq_nonneg ‖q‖)])

theorem material_limit (hK : K.IsPositive) (hS : IsSelfAdjoint S) (hsq : S ∘L S = K)
    (v : F) :
    Tendsto (fun u : ℝ => material K C u v) atTop
      (𝓝 (v + adjoint C (harmonic S (C v)))) := by
  have hl := lift_limit S (C v)
  rw [compliance, hS.adjoint_eq, hsq] at hl
  refine (tendsto_const_nhds.add (((adjoint C).continuous.tendsto _).comp hl)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  apply ext_inner_left ℂ
  intro x
  rw [material_pair K C S hS hsq (resolvent_unit hK (Complex.ofReal_mem_slitPlane.mpr hu))]
  simp only [Function.comp_apply, inner_add_right, adjoint_inner_right]
  rw [← adjoint_inner_right S, hS.adjoint_eq]

/-- The regularization error is controlled by approximation in the range
of the trace adjoint. The approximating load p can be fixed before taking
either frequency limit. -/
theorem gap_bound {A : F →L[ℂ] F} (hA : A.IsPositive) (hi : IsUnit A)
    (hc : ∀ x : F, ‖x‖ ^ 2 ≤ (⟪x, A x⟫_ℂ).re)
    {σ : ℝ} (hs : 0 < σ) (v : F) (p : E) :
    let L := B ∘L Ring.inverse A ∘L adjoint B
    let r := (⟪v, A v⟫_ℂ).re - (⟪B v, flux L σ (B v)⟫_ℂ).re
    0 ≤ r ∧ r ≤ ‖A v - adjoint B p‖ ^ 2 + σ⁻¹ * ‖p‖ ^ 2 := by
  let P := CFC.sqrt A
  have hp : IsSelfAdjoint P := (CFC.sqrt_nonneg A).isSelfAdjoint
  have h2 : P * P = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hu : IsUnit P := isUnit_mul_self_iff.mp (h2.symm ▸ hi)
  let T := B ∘L Ring.inverse P
  have ht : compliance T = B ∘L Ring.inverse A ∘L adjoint B := by
    have hev : Ring.inverse A = Ring.inverse P * Ring.inverse P :=
      (congrArg Ring.inverse h2.symm).trans (Ring.inverse_mul (Or.inl hu))
    unfold T compliance
    rw [adjoint_comp, hp.ringInverse.adjoint_eq, hev]
    rfl
  have hv : T (P v) = B v := by
    change B ((Ring.inverse P * P) v) = _
    rw [Ring.inverse_mul_cancel _ hu]
    rfl
  have hn (x : F) : ‖P x‖ ^ 2 = (⟪x, A x⟫_ℂ).re := by
    have he : ⟪P x, P x⟫_ℂ = ⟪x, A x⟫_ℂ := by
      rw [← h2]
      change ⟪P x, P x⟫_ℂ = ⟪x, P (P x)⟫_ℂ
      rw [← adjoint_inner_right P, hp.adjoint_eq]
    rw [← he, self_pair, Complex.ofReal_re]
  have hb := (hc (P v - adjoint T p)).trans_eq (hn _).symm
  have hh : P (P v - adjoint T p) = A v - adjoint B p := by
    unfold T
    rw [map_sub, adjoint_comp, hp.ringInverse.adjoint_eq]
    change (P * P) v - (P * Ring.inverse P) (adjoint B p) = _
    rw [h2, Ring.mul_inverse_cancel _ hu]
    rfl
  rw [hh] at hb
  let q := flux (compliance T) σ (T (P v))
  have h (y : E) := dual_identity T (normal_eq T hs (T (P v))) y
  have hq := h q
  have hy := h p
  dsimp only
  rw [← ht, ← hv, ← hn]
  unfold q at hq
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero] at hq
  constructor
  · linarith [sq_nonneg ‖P v - adjoint T q‖, mul_nonneg (inv_pos.mpr hs).le (sq_nonneg ‖q‖)]
  · linarith [sq_nonneg ‖adjoint T q - adjoint T p‖,
      mul_nonneg (inv_pos.mpr hs).le (sq_nonneg ‖q - p‖)]

/-- The high-frequency offset follows for every resistance from the
operator equation alone. No uniform coercivity of the physical compliance
or boundedness of its inverse is needed. -/
theorem high_limit (hK : K.IsPositive) (hB : Function.Injective B)
    (hS : IsSelfAdjoint S) (hsq : S ∘L S = K)
    (M ρ : ℝ) (hg : 0 < g) {a : ℝ} (ha : 0 < a) (v : F) :
    Tendsto (fun s : ℝ => axis (scaled K a) C B M ρ g (B v) (s ^ 2)) atTop
      (𝓝 (M - ρ * (‖v‖ ^ 2 + energy S (C v)))) := by
  let L := ‖v‖ ^ 2 + energy S (C v)
  let w := v + adjoint C (harmonic S (C v))
  let A := fun s : ℝ => material K C (↑(s / a : ℝ))
  let q := fun s : ℝ => flux (surface (scaled K a) C B s) (↑(s ^ 2 / g : ℝ)) (B v)
  let f := fun s => (⟪B v, q s⟫_ℂ).re
  let b := fun s => (⟪v, A s v⟫_ℂ).re
  have ht : Tendsto (fun s : ℝ => s / a) atTop atTop := by
    simpa [div_eq_mul_inv] using tendsto_id.atTop_mul_const (inv_pos.mpr ha)
  have hw : Tendsto (fun s => A s v) atTop (𝓝 w) :=
    (material_limit K C S hK hS hsq v).comp ht
  have hb : Tendsto b atTop (𝓝 L) := by
    have hl := response_limit S (C v)
    rw [compliance, hS.adjoint_eq, hsq] at hl
    have hr := (Complex.continuous_re.tendsto _).comp (hl.comp ht)
    rw [Complex.ofReal_re] at hr
    refine (tendsto_const_nhds.add hr).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    unfold b A
    rw [material_pair K C S hS hsq (resolvent_unit hK
      (Complex.ofReal_mem_slitPlane.mpr (div_pos hs ha))), Complex.add_re,
      self_pair, Complex.ofReal_re]
    rfl
  have hgap (s : ℝ) (hs : 0 < s) (p : E) :
      0 ≤ b s - f s ∧ b s - f s ≤ ‖A s v - adjoint B p‖ ^ 2 +
        (s ^ 2 / g)⁻¹ * ‖p‖ ^ 2 := by
    have hsa := div_pos hs ha
    have hsl := Complex.ofReal_mem_slitPlane.mpr hsa
    have hc (x : F) : ‖x‖ ^ 2 ≤ (⟪x, A s x⟫_ℂ).re := by
      have he := material_sector K C hK hsl (p := 1) rfl (by simpa using hsa) x
      rwa [one_mul] at he
    unfold b f q
    rw [surface_scale, ← Complex.ofReal_div]
    exact gap_bound B (material_positive K C hK hsa) (material_unit K C hK hsl)
      hc (div_pos (sq_pos_of_pos hs) hg) v p
  have hf : Tendsto f atTop (𝓝 L) := by
    refine tendsto_order.mpr ⟨fun c hc => ?_, fun c hc => ?_⟩
    · have hmem : w ∈ (adjoint B).range.topologicalClosure := by
        rw [← B.orthogonal_ker, show B.ker = ⊥ from LinearMap.ker_eq_bot.mpr hB]
        simp
      obtain ⟨_, ⟨p, rfl⟩, hp⟩ := Metric.mem_closure_iff.mp
        (show w ∈ closure (Set.range (adjoint B)) from hmem)
        (Real.sqrt (L - c)) (Real.sqrt_pos.mpr (sub_pos.mpr hc))
      rw [dist_eq_norm, Real.lt_sqrt (norm_nonneg _)] at hp
      have hs : Tendsto (fun s : ℝ => (s ^ 2 / g)⁻¹) atTop (𝓝 0) := by
        have h' : Tendsto (fun s : ℝ => s ^ 2 / g) atTop atTop := by
          simpa only [div_eq_mul_inv] using
            (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).atTop_mul_const (inv_pos.mpr hg)
        exact h'.inv_tendsto_atTop
      have hl := hb.sub (((hw.sub_const (adjoint B p)).norm.pow 2).add (hs.mul_const (‖p‖ ^ 2)))
      rw [zero_mul, add_zero] at hl
      filter_upwards [eventually_gt_atTop (0 : ℝ), hl.eventually
        (lt_mem_nhds (show c < L - ‖w - adjoint B p‖ ^ 2 by linarith))] with s h h'
      exact h'.trans_le (sub_le_comm.mp (hgap s h p).2)
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hb.eventually (gt_mem_nhds hc)] with s hs h
      exact (sub_nonneg.mp (hgap s hs 0).1).trans_lt h
  refine (tendsto_const_nhds.sub (hf.const_mul ρ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  exact (axis_flux _ _ _ hs _).symm

/-- Even an unspecified offset in the spectral representation is unique.
The kernel at t = 1 dominates the tail without any moment assumptions. -/
theorem offset {ν : Measure ℝ} {f : ℝ → ℝ} (sp : Dissipation.Spectrum ν f m) :
    Tendsto (fun s : ℝ => f (s ^ 2)) atTop (𝓝 m) := by
  have hl : Tendsto (fun s : ℝ => ∫ w, w / (w ^ 2 + s ^ 2) ∂ν) atTop
      (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun s => Measurable.aestronglyMeasurable (by fun_prop))
      ?_ (sp.finiteKernel 1 one_pos) ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      filter_upwards [sp.positive] with w hw
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left hw.le (by positivity) (by nlinarith)
    · filter_upwards with w
      have ht := tendsto_atTop_add_const_left atTop (w ^ 2)
        (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0))
      simpa only [mul_zero, div_eq_mul_inv, Pi.inv_apply] using ht.inv_tendsto_atTop.const_mul w
  rw [integral_zero] at hl
  simpa using (hl.const_add m).congr' ((eventually_gt_atTop (0 : ℝ)).mono
    fun s hs => (sp.formula _ (sq_pos_of_pos hs)).symm)

/-- Both sum rules for any physical drive in the form range. -/
theorem sum_rules (hK : K.IsPositive) (hB : Function.Injective B)
    (hS : IsSelfAdjoint S) (hsq : S ∘L S = K)
    (hg : 0 < g) {a : ℝ} (ha : 0 < a) {ν : Measure ℝ}
    (sp : Dissipation.Spectrum ν (axis (scaled K a) C B M ρ g (B v)) m) :
    (∫ w, w⁻¹ ∂ν) = ρ * (‖v‖ ^ 2 + energy S (C v)) ∧
    (∫ w, (w ^ 3)⁻¹ ∂ν) = ρ * ‖B v‖ ^ 2 / g := by
  have hm := tendsto_nhds_unique (offset sp) (high_limit K C B S hK hB hS hsq M ρ hg ha v)
  have hs := slope (scaled K a) C B M ρ g (B v)
  rw [(sp.first hs).2, (sp.third hs).2, hm, sub_sub_cancel]
  exact ⟨rfl, rfl⟩

/-- The family may be supplied with arbitrary spectral offsets. All are
forced to have the same value. The mass on the positive ray equals
the pore correction, which may vanish. -/
theorem darcy (hK : K.IsPositive) (hB : Function.Injective B)
    (hS : IsSelfAdjoint S) (hsq : S ∘L S = K)
    (hm : ScalarMeasure K (S (C v)) μ) (hρ : 0 ≤ ρ) (hg : 0 < g)
    (sp : ∀ a : ℝ, 0 < a → ∃ b, Dissipation.Spectrum (N a)
      (axis (scaled K a) C B M ρ g (B v)) b) :
    let Q := Dissipation.profile (ρ * ‖v‖ ^ 2) (rates ρ μ)
    Q.real (Set.Ioi 0) = ρ * energy S (C v) ∧
    ∀ f : ℝ → ℝ, Continuous f → ∀ c : ℝ, (∀ x, |f x| ≤ c) →
      Tendsto (fun a => ∫ x, f x ∂Dissipation.rescale (N a) a) atTop (𝓝 (∫ x, f x ∂Q)) := by
  refine migration K C B S (M := M) hK hB hS hsq hm hρ hg ?_
  intro a ha
  obtain ⟨b, hs⟩ := sp a ha
  rw [← tendsto_nhds_unique (offset hs) (high_limit K C B S hK hB hS hsq M ρ hg ha v)]
  exact hs

/-- Interior passivity with the scalar form obtained from the same
normalized material. The physical branch is represented by the analytic
function ω, with positive real part at the point in question. -/
theorem interior (hK : K.IsPositive) (hS : IsSelfAdjoint S) (hsq : S ∘L S = K)
    (spec : ∀ y : F, ∃ μ, ScalarMeasure K (S (C y)) μ)
    {ω : ℂ → ℂ} {z : ℂ} (hω : AnalyticAt ℂ ω z) (hw : 0 < (ω z).re)
    (hz : 0 < z.im) (hψ : ψ ≠ 0) (M : ℝ) (hρ : 0 < ρ) (hg : 0 < g) :
    let L := fun t => surface K C B (-Complex.I * ω t)
    IsUnit (Dissipation.pencil L g z) ∧
      AnalyticAt ℂ (Dissipation.interiorMass M ρ g L ψ) z ∧
      0 < (Dissipation.interiorMass M ρ g L ψ z).im := by
  intro L
  let s := -Complex.I * ω z
  have hs : s ∈ Complex.slitPlane := by
    right
    simp [s, Complex.mul_im, hw.ne']
  have hω' : AnalyticAt ℂ (fun t => -Complex.I * ω t) z := analyticAt_const.mul hω
  have hL : AnalyticAt ℂ L z :=
    (surface_at_regular K C B hK hs).comp_of_eq hω' rfl
  refine Dissipation.herglotz_of_stieltjes M hρ hg hz hw hψ hL ?_
  intro u
  let y := Ring.inverse (material K C s) (adjoint B u)
  obtain ⟨η, hm⟩ := spec y
  obtain ⟨hi, hv⟩ := stieltjes_formula hK hm hs
  refine ⟨stieltjes η, ‖y‖ ^ 2, (stieltjes_support hm).mono fun _ h => h.1.le, hi, ?_⟩
  have hy : material K C s y = adjoint B u := (solve K C B (material_unit K C hK hs) u).1
  change ⟪B y, u⟫_ℂ = _
  rw [← adjoint_inner_right, ← hy, material_pair _ _ _ hS hsq (resolvent_unit hK hs),
    self_pair, hv]

/-! ## Example with a nonzero weighted jump -/

theorem unit_example :
    let I := (1 : ℂ →L[ℂ] ℂ)
    (∃ r : ℂ → ℂ, ContinuousAt r 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
      ⟪(1 : ℂ), surface I I I s 1⟫_ℂ = 1 - s + s ^ 2 * r s) ∧
    Tendsto (fun a : ℝ => axis (scaled I a) I I 3 1 1 1 (a ^ 2)) atTop (𝓝 (3 / 2)) ∧
    Tendsto (fun s : ℝ => axis I I I 3 1 1 1 (s ^ 2)) atTop (𝓝 1) := by
  intro I
  have hp : I.IsPositive := isPositive_one
  have hb : Function.Injective I := Function.injective_id
  have hS : IsSelfAdjoint I := hp.isSelfAdjoint
  have hsq : I ∘L I = I := rfl
  obtain ⟨r, hr, he⟩ := taylor I I I I hS hsq 1
  have hs : Master.resolvent I 1 (1 : ℂ) = 1 / 2 := by
    have h := resolvent_eq (resolvent_unit hp Complex.one_mem_slitPlane) (1 : ℂ)
    change Master.resolvent I 1 1 + (1 : ℂ) • Master.resolvent I 1 1 = 1 at h
    rw [one_smul] at h
    linear_combination (1 / 2 : ℂ) * h
  have hv : (⟪(1 : ℂ), material I I 1 1⟫_ℂ).re = 3 / 2 := by
    rw [material_pair _ _ _ hS hsq (resolvent_unit hp Complex.one_mem_slitPlane)]
    change (⟪(1 : ℂ), 1⟫_ℂ + ⟪(1 : ℂ), flux I 1 1⟫_ℂ).re = _
    rw [flux, hs]
    norm_num
  have hh : energy I 1 = 1 := by
    rw [energy, (harmonic_fixed I).mpr (by
      rw [show I.ker = ⊥ from LinearMap.ker_eq_bot.mpr hb]; simp)]
    simp
  refine ⟨⟨r, hr, ?_⟩, ?_, ?_⟩
  · simpa [I] using he
  · have h := moving_limit I I I hp hb 3 1 (g := 1) one_pos (u := 1) one_pos 1
    rw [Complex.ofReal_one, hv] at h
    norm_num [I] at h ⊢
    exact h
  · have h := high_limit I I I I hp hb hS hsq 3 1 (g := 1) one_pos (a := 1) one_pos 1
    rw [show I 1 = 1 from rfl, hh] at h
    norm_num [scaled, I] at h ⊢
    exact h

/-- Joint continuity also gives uniform convergence on compact sets in
the Laplace variable. The slit condition excludes the rigid poles. -/
theorem compact_rigid (M ρ g : ℝ) (ψ : E) {D : Set ℂ} (hc : IsCompact D)
    (hd : ∀ s ∈ D, s ^ 2 / (g : ℂ) ∈ Complex.slitPlane) :
    TendstoUniformlyOn (fun a => Dissipation.mass M ρ g (surface (scaled K a) C B) ψ)
      (Dissipation.mass M ρ g (fun _ => compliance B) ψ) atTop D := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro s hs
  let l : Filter (ℝ × ℂ) := atTop ×ˢ 𝓝[D] s
  have ht : Tendsto Prod.snd l (𝓝 s) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have ha : Tendsto (fun p : ℝ × ℂ => (↑(p.1⁻¹) : ℂ)) l (𝓝 0) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [Complex.ofReal_zero] at h
    exact h.comp tendsto_fst
  have hl : Tendsto (fun p : ℝ × ℂ => surface (scaled K p.1) C B p.2) l
      (𝓝 (compliance B)) := by
    have he := ht.mul ha
    rw [mul_zero] at he
    have h := (surface_at_zero K C B).continuousAt.tendsto.comp he
    simpa only [surface_scale, surface_zero, div_eq_mul_inv, Complex.ofReal_inv,
      Function.comp_def] using h
  have hu := resolvent_unit (compliance_pos B) (hd s hs)
  have hi : ContinuousAt Ring.inverse (1 + (s ^ 2 / (g : ℂ)) • compliance B) :=
    (analyticAt_inverse (𝕜 := ℂ) hu.unit).continuousAt
  let m := fun (w : ℂ) (L : E →L[ℂ] E) => (M : ℂ) - (ρ : ℂ) * (w ^ 2 / (g : ℂ)) *
    ⟪ψ, Ring.inverse ((1 : E →L[ℂ] E) + (w ^ 2 / (g : ℂ)) • L) ψ⟫_ℂ
  have h (L : ℝ × ℂ → E →L[ℂ] E) (hL : Tendsto L l (𝓝 (compliance B))) :
      Tendsto (fun p => m p.2 (L p)) l (𝓝 (m s (compliance B))) := by
    have hq := (ht.pow 2).div_const (g : ℂ)
    have hv := hi.tendsto.comp (tendsto_const_nhds.add (hq.smul hL))
    have hp := ((ContinuousLinearMap.apply ℂ E ψ).continuous.tendsto _).comp hv
    exact tendsto_const_nhds.sub ((tendsto_const_nhds.mul hq).mul
      ((tendsto_const_nhds (x := ψ)).inner (𝕜 := ℂ) hp))
  exact ((h _ tendsto_const_nhds).prodMk_nhds (h _ hl)).mono_right (nhds_le_uniformity _)

end Sloshing.Response
