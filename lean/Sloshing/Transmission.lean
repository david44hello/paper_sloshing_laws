-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Response

public import Sloshing.Definitions

@[expose] public section

noncomputable section
namespace Sloshing.Transmission

open ContinuousLinearMap Filter Topology MeasureTheory Master
open scoped InnerProductSpace ENNReal ComplexConjugate

/-!
## The forced surface problem without a finite spread assumption

B embeds the rigid form space F into the physical trace space E.
X is the weighted jump into H. We use X directly, even when there is
no bounded operator C with X = √K C. Only the particular drive in the
high-frequency and migration results needs a lift through T, where K = T T*.
-/

variable {E H F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

section Order

omit [CompleteSpace H] in
theorem compare {A D : H →L[ℂ] H} (hA : A.IsPositive)
    (hle : ∀ w : H, (⟪w, A w⟫_ℂ).re ≤ (⟪w, D w⟫_ℂ).re)
    {x y z : H} (hy : A y = x) (hz : D z = x) :
    (⟪x, z⟫_ℂ).re ≤ (⟪x, y⟫_ℂ).re := by
  have hr (u v : H) : (⟪u, v⟫_ℂ).re = (⟪v, u⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  obtain ⟨a, ha, he⟩ := positive_pair hA (y - z)
  have h := congrArg Complex.re he
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      ← hA.inner_left_eq_inner_right y z, hy, Complex.sub_re, Complex.sub_re,
      Complex.sub_re, hr y x, hr z x, Complex.ofReal_re] at h
  have hl := hle z
  rw [hz, hr z x] at hl
  linarith

variable {K L : H →L[ℂ] H} {u t : ℝ}

omit [CompleteSpace H] in
theorem id_eval (v : H) : (1 : H →L[ℂ] H) v = v := rfl

omit [CompleteSpace H] in
theorem shift_pos (hK : K.IsPositive) (hu : 0 < u) :
    (K + (↑u⁻¹ : ℂ) • (1 : H →L[ℂ] H)).IsPositive := by
  rw [isPositive_iff_complex]
  intro x
  obtain ⟨a, ha, he⟩ := positive_pair hK x
  rw [← inner_conj_symm, add_apply, smul_apply, id_eval, inner_add_right,
    inner_smul_right, self_pair, he, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  simp only [RCLike.re_to_complex, Complex.conj_ofReal, Complex.ofReal_re]
  exact ⟨trivial, by positivity⟩

theorem solve_flux (hK : K.IsPositive) (hu : 0 < u) (x : H) :
    (K + (↑u⁻¹ : ℂ) • (1 : H →L[ℂ] H)) (flux K u x) = x := by
  apply smul_right_injective H (show (u : ℂ) ≠ 0 by exact_mod_cast hu.ne')
  dsimp only
  rw [add_apply, smul_apply, id_eval, smul_add, Complex.ofReal_inv,
    smul_inv_smul₀ (by exact_mod_cast hu.ne'), add_comm]
  exact flux_eq (resolvent_unit hK (Complex.ofReal_mem_slitPlane.mpr hu)) x

/-- A larger compliance or a smaller regularization parameter gives a smaller flux pairing. -/
theorem flux_mono (hK : K.IsPositive) (hL : L.IsPositive)
    (hd : ∀ w : H, (⟪w, K w⟫_ℂ).re ≤ (⟪w, L w⟫_ℂ).re)
    (hu : 0 < u) (ht : u ≤ t) (x : H) :
    (⟪x, flux L u x⟫_ℂ).re ≤ (⟪x, flux K t x⟫_ℂ).re := by
  refine compare (shift_pos hK (hu.trans_le ht)) ?_
    (solve_flux hK (hu.trans_le ht) x) (solve_flux hL hu x)
  intro w
  simp only [add_apply, smul_apply, id_eval, inner_add_right, inner_smul_right,
    self_pair, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]
  exact add_le_add (hd w) (mul_le_mul_of_nonneg_right
    (show t⁻¹ ≤ u⁻¹ by simpa using one_div_le_one_div_of_le hu ht) (sq_nonneg _))

theorem flux_pair (hK : K.IsPositive) {s : ℂ} (hs : s ∈ Complex.slitPlane) (x : H) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ⟪x, flux K s x⟫_ℂ = s * a + b := by
  let y := Master.resolvent K s x
  have hy : y + s • K y = x := resolvent_eq (resolvent_unit hK hs) x
  obtain ⟨a, ha, he⟩ := positive_pair hK y
  refine ⟨‖y‖ ^ 2, ‖s‖ ^ 2 * a, sq_nonneg _, mul_nonneg (sq_nonneg _) ha, ?_⟩
  change ⟪x, s • y⟫_ℂ = _
  rw [← hy, inner_add_left, inner_smul_right, self_pair,
    inner_smul_left, inner_smul_right, hK.inner_left_eq_inner_right,
    he, ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]

end Order

variable (K : H →L[ℂ] H) (X : F →L[ℂ] H) (B : F →L[ℂ] E)

theorem pairing (s : ℂ) (v w : F) :
    ⟪v, form K X s w⟫_ℂ = ⟪v, w⟫_ℂ + ⟪X v, flux K s (X w)⟫_ℂ := by
  change ⟪v, w + adjoint X (flux K s (X w))⟫_ℂ = _
  rw [inner_add_right, adjoint_inner_right]

theorem form_unit (hK : K.IsPositive) {s : ℂ} (hs : s ∈ Complex.slitPlane) :
    IsUnit (form K X s) := by
  obtain ⟨p, hp, hps⟩ := sector hs
  refine unit_of_sector _ _ hp fun v => ?_
  rw [pairing]
  exact transmission_coercive X hK hs hp hps v

theorem form_pos (hK : K.IsPositive) {u : ℝ} (hu : 0 < u) :
    (form K X u).IsPositive := by
  rw [isPositive_iff_complex]
  intro v
  obtain ⟨a,b,ha,hb,he⟩ := flux_pair hK (Complex.ofReal_mem_slitPlane.mpr hu) (X v)
  rw [← inner_conj_symm, pairing, self_pair, he, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, ← Complex.ofReal_add]
  simp only [RCLike.re_to_complex, Complex.conj_ofReal, Complex.ofReal_re]
  exact ⟨trivial, by positivity⟩

theorem form_analytic {s : ℂ} (hu : IsUnit (1 + s • K)) :
    AnalyticAt ℂ (form K X) s := by
  have h : AnalyticAt ℂ (fun z : ℂ => z • Master.resolvent K z) s :=
    analyticAt_id.smul (resolvent_analytic hu)
  exact analyticAt_const.add (postcompose_analytic (precompose_analytic h X) (adjoint X))

theorem surface_analytic {s : ℂ} (hu : IsUnit (1 + s • K)) (hv : IsUnit (form K X s)) :
    AnalyticAt ℂ (surface K X B) s := by
  have h := (analyticAt_inverse (𝕜 := ℂ) hv.unit).comp_of_eq (form_analytic K X hu) rfl
  exact postcompose_analytic (precompose_analytic h (adjoint B)) B

@[simp] theorem form_zero : form K X 0 = 1 := by
  ext x
  simp [form]

@[simp] theorem surface_zero : surface K X B 0 = compliance B := by
  simp [surface, compliance]
  rfl

theorem at_zero : AnalyticAt ℂ (surface K X B) 0 :=
  surface_analytic K X B (by simp) (by simp)

section High

variable {u t : ℝ}

theorem surface_pos (hK : K.IsPositive) (hB : Function.Injective B) (hu : 0 < u) :
    (surface K X B u).IsPositive := by
  obtain ⟨T, _, _, he, _⟩ := Response.factor B hB (form_pos K X hK hu)
    (form_unit K X hK (Complex.ofReal_mem_slitPlane.mpr hu)) 0
  unfold surface
  rw [← he]
  exact compliance_pos _

/-- Freezing the material at a lower frequency increases compliance. -/
theorem surface_anti (hK : K.IsPositive) (hu : 0 < u) (ht : u ≤ t) (x : E) :
    (⟪x, surface K X B t x⟫_ℂ).re ≤ (⟪x, surface K X B u x⟫_ℂ).re := by
  have hs (a : ℝ) (ha : 0 < a) :
      form K X a (Ring.inverse (form K X a) (adjoint B x)) = adjoint B x :=
    congrArg (fun T : F →L[ℂ] F => T (adjoint B x)) (Ring.mul_inverse_cancel _
      (form_unit K X hK (Complex.ofReal_mem_slitPlane.mpr ha)))
  simp only [surface, comp_apply, ← adjoint_inner_left B]
  refine compare (form_pos K X hK hu) ?_ (hs u hu) (hs t (hu.trans_le ht))
  intro w
  rw [pairing, pairing, Complex.add_re, Complex.add_re]
  exact add_le_add le_rfl (flux_mono hK hK (fun _ => le_rfl) hu ht (X w))

/-- The frozen compliance gives the entire form in the limit. -/
theorem frozen (hK : K.IsPositive) (hB : Function.Injective B) (hu : 0 < u) (v : F) :
    Tendsto (fun t : ℝ => (⟪B v, flux (surface K X B u) t (B v)⟫_ℂ).re)
      atTop (𝓝 (⟪v, form K X u v⟫_ℂ).re) := by
  obtain ⟨T, w, hw, ht, he⟩ := Response.factor B hB (form_pos K X hK hu)
    (form_unit K X hK (Complex.ofReal_mem_slitPlane.mpr hu)) v
  have hf := response_limit T w
  rw [hw, he, ht] at hf
  have hr := (Complex.continuous_re.tendsto _).comp hf
  rw [Complex.ofReal_re] at hr
  exact hr

theorem bound (hK : K.IsPositive) (hu : 0 < u) (ht : 0 < t) (v : F) :
    (⟪B v, flux (surface K X B u) t (B v)⟫_ℂ).re ≤ (⟪v, form K X u v⟫_ℂ).re := by
  have hs := Complex.ofReal_mem_slitPlane.mpr hu
  have hc (x : F) : ‖x‖ ^ 2 ≤ (⟪x, form K X u x⟫_ℂ).re := by
    rw [pairing]
    simpa only [one_mul] using transmission_coercive X hK hs
      (p := 1) rfl (by simpa using hu) x
  exact sub_nonneg.mp (Response.gap_bound B (form_pos K X hK hu)
    (form_unit K X hK hs) hc ht v 0).1

variable {v : F} {T : G →L[ℂ] H} {d : G}

/-- One lift of X v suffices for this scalar endpoint. -/
theorem form_limit (hk : compliance T = K) (hx : X v = T d) :
    Tendsto (fun u : ℝ => (⟪v, form K X u v⟫_ℂ).re)
      atTop (𝓝 (‖v‖ ^ 2 + energy T d)) := by
  have h := (Complex.continuous_re.tendsto _).comp (response_limit T d)
  rw [Complex.ofReal_re] at h
  simp only [pairing, self_pair, Complex.add_re, Complex.ofReal_re, hx, ← hk]
  exact tendsto_const_nhds.add h

/-- Both scales may tend independently to infinity. The proof compares with
each fixed form from below and the current form from above. -/
theorem two_limits (hB : Function.Injective B) (hk : compliance T = K) (hx : X v = T d)
    {f q : ℝ → ℝ} (hf : Tendsto f atTop atTop) (hq : Tendsto q atTop atTop) :
    Tendsto (fun s => (⟪B v, flux (surface K X B (f s)) (q s) (B v)⟫_ℂ).re)
      atTop (𝓝 (‖v‖ ^ 2 + energy T d)) := by
  have hK : K.IsPositive := hk ▸ compliance_pos T
  have h := form_limit K X hk hx
  refine tendsto_order.mpr ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨u, hu, he⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (h.eventually (lt_mem_nhds hc))).exists
    filter_upwards [hf.eventually (eventually_ge_atTop u),
      hq.eventually (eventually_gt_atTop (0 : ℝ)),
      hq.eventually ((frozen K X B hK hB hu v).eventually (lt_mem_nhds he))] with s hs ht hh
    exact hh.trans_le (flux_mono (surface_pos K X B hK hB (hu.trans_le hs))
      (surface_pos K X B hK hB hu) (surface_anti K X B hK hu hs) ht le_rfl (B v))
  · filter_upwards [hf.eventually (eventually_gt_atTop (0 : ℝ)),
      hq.eventually (eventually_gt_atTop (0 : ℝ)), hf.eventually (h.eventually (gt_mem_nhds hc))]
      with s hs ht hh
    exact (bound K X B hK hs ht v).trans_lt hh

variable {g a : ℝ}

theorem mass_real (hK : K.IsPositive) (hB : Function.Injective B)
    (M ρ : ℝ) (hg : 0 < g) (ha : 0 < a) (hu : 0 < u) (ψ : E) :
    Dissipation.mass M ρ g (scaled K X B a) ψ u =
      ((M - ρ * (⟪ψ, flux (surface K X B (↑(u / a : ℝ))) (↑(u ^ 2 / g : ℝ)) ψ⟫_ℂ).re : ℝ) : ℂ) := by
  obtain ⟨p,b,_,_,he⟩ := flux_pair (surface_pos K X B hK hB (div_pos hu ha))
    (Complex.ofReal_mem_slitPlane.mpr (div_pos (sq_pos_of_pos hu) hg)) ψ
  have hr := congrArg Complex.ofReal (congrArg Complex.re he)
  rw [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re, Complex.ofReal_add, Complex.ofReal_mul, ← he] at hr
  rw [Complex.ofReal_sub, Complex.ofReal_mul, hr, flux, inner_smul_right,
    Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_pow, ← mul_assoc]
  rfl

/-- Full complex mass limit along the positive real Laplace axis, for
every resistance multiplier and any driven jump admitting one lift. -/
theorem high_limit (hB : Function.Injective B) (hk : compliance T = K) (hx : X v = T d)
    (M ρ : ℝ) (hg : 0 < g) (ha : 0 < a) :
    Tendsto (fun s : ℝ => Dissipation.mass M ρ g (scaled K X B a) (B v) s)
      atTop (𝓝 ((M - ρ * (‖v‖ ^ 2 + energy T d) : ℝ) : ℂ)) := by
  have hf : Tendsto (fun s : ℝ => s / a) atTop atTop := by
    simpa [div_eq_mul_inv] using tendsto_id.atTop_mul_const (inv_pos.mpr ha)
  have hq : Tendsto (fun s : ℝ => s ^ 2 / g) atTop atTop := by
    simpa only [div_eq_mul_inv] using
      (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).atTop_mul_const (inv_pos.mpr hg)
  have hl := two_limits K X B hB hk hx hf hq
  have hK : K.IsPositive := hk ▸ compliance_pos T
  refine ((Complex.continuous_ofReal.tendsto _).comp
    ((tendsto_const_nhds (x := M)).sub (hl.const_mul ρ))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  exact (mass_real K X B hK hB M ρ hg ha hs _).symm

end High

/-! ## Low frequency and passivity -/

/-- A first-order expansion of the full inverse in form coordinates.
Both occurrences of the resolvent are retained in the exact remainder. -/
theorem inverse_expansion (x : F) :
    ∃ e : ℂ → F, ContinuousAt e 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
      Ring.inverse (form K X s) x =
        x - s • adjoint X (X x) + s ^ 2 • e s := by
  let y := fun s => Ring.inverse (form K X s) x
  let q := fun s => Master.resolvent K s (X (y s))
  let d := fun s => K (q s) + X (adjoint X (q s))
  have h0 : IsUnit (form K X 0) := by simp
  have ha := form_analytic K X (s := 0) (by simp)
  have hi := (analyticAt_inverse (𝕜 := ℂ) h0.unit).comp_of_eq ha rfl
  have hy : ContinuousAt y 0 :=
    (((ContinuousLinearMap.apply ℂ F x).analyticAt _).comp hi).continuousAt
  have hq : ContinuousAt q 0 := (resolvent_analytic (K := K) (s := 0)
    (by simp)).continuousAt.clm_apply (X.continuous.continuousAt.comp hy)
  have hd : ContinuousAt d 0 := by unfold d; fun_prop
  refine ⟨fun s => adjoint X (d s), by fun_prop, ?_⟩
  have hu : ∀ᶠ s in 𝓝 (0 : ℂ), IsUnit (1 + s • K) :=
    (show ContinuousAt (fun s : ℂ => 1 + s • K) 0 by fun_prop).tendsto.eventually
      (Units.isOpen.eventually_mem (by simp))
  have hv : ∀ᶠ s in 𝓝 (0 : ℂ), IsUnit (form K X s) :=
    ha.continuousAt.tendsto.eventually (Units.isOpen.eventually_mem h0)
  filter_upwards [hu, hv] with s h1 h2
  have hy' : y s + s • adjoint X (q s) = x := by
    rw [← map_smul]
    exact congrArg (fun T : F →L[ℂ] F => T x) (Ring.mul_inverse_cancel _ h2)
  have hq' : q s + s • d s = X x := by
    have he : q s + s • K (q s) = X (y s) := resolvent_eq h1 _
    unfold d
    rw [smul_add, ← add_assoc, he, ← map_smul, ← map_add, hy']
  change y s = _
  rw [← hq', map_add, map_smul, smul_add, smul_smul, ← sq,
    ← sub_sub, sub_add_cancel, ← hy', add_sub_cancel_right]

theorem taylor (ψ : E) :
    ∃ e : ℂ → ℂ, ContinuousAt e 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
      ⟪ψ, surface K X B s ψ⟫_ℂ =
        ((‖adjoint B ψ‖ ^ 2 : ℝ) : ℂ) - s * (‖X (adjoint B ψ)‖ ^ 2 : ℝ) + s ^ 2 * e s := by
  let x := adjoint B ψ
  obtain ⟨e, he, h⟩ := inverse_expansion K X x
  refine ⟨fun s => ⟪x, e s⟫_ℂ, continuousAt_const.inner he, ?_⟩
  filter_upwards [h] with s hs
  change ⟪ψ, B (Ring.inverse (form K X s) x)⟫_ℂ = _
  rw [← adjoint_inner_left, hs, inner_add_right, inner_sub_right,
    inner_smul_right, inner_smul_right, self_pair, adjoint_inner_right, self_pair]

/-- Law 5 in the complex frequency variable. The linear inverse coefficient
and the continuous remainder are obtained from the weighted jump. -/
theorem branch
    (M ρ g : ℝ) (ψ : E) (hg : 0 < g) :
    ∃ e : ℂ → ℂ, ContinuousAt e 0 ∧ ∀ᶠ w in 𝓝 (0 : ℂ),
      Dissipation.mass M ρ g (surface K X B) ψ (-Complex.I * w) =
      M + (ρ : ℂ) * (‖ψ‖ : ℂ) ^ 2 / g * w ^ 2 +
        (ρ : ℂ) / (g : ℂ) ^ 2 * (‖adjoint B ψ‖ ^ 2 : ℝ) * w ^ 4 +
        Complex.I * (ρ : ℂ) / (g : ℂ) ^ 2 *
          (‖X (adjoint B ψ)‖ ^ 2 : ℝ) * w ^ 5 + w ^ 6 * e w := by
  obtain ⟨_, he, ht⟩ := taylor K X B ψ
  exact Dissipation.branch_expansion (at_zero K X B) M ρ g
    (‖adjoint B ψ‖ ^ 2) (‖X (adjoint B ψ)‖ ^ 2) ψ hg he ht

theorem quintic (M ρ g : ℝ) (ψ : E) (hg : 0 < g) :
    ∃ e : ℝ → ℝ, ContinuousAt e 0 ∧ ∀ᶠ w in 𝓝 (0 : ℝ),
      (Dissipation.mass M ρ g (surface K X B) ψ (-Complex.I * Complex.ofReal w)).im =
      ρ / g ^ 2 * ‖X (adjoint B ψ)‖ ^ 2 * w ^ 5 + w ^ 6 * e w := by
  obtain ⟨_, he, ht⟩ := taylor K X B ψ
  exact Dissipation.quintic_loss (at_zero K X B) M ρ g
    (‖adjoint B ψ‖ ^ 2) (‖X (adjoint B ψ)‖ ^ 2) ψ hg he ht

theorem interior (hK : K.IsPositive)
    (spec : ∀ y : F, ∃ μ, ScalarMeasure K (X y) μ)
    {ω : ℂ → ℂ} {z : ℂ} (hω : AnalyticAt ℂ ω z) (hw : 0 < (ω z).re)
    (hz : 0 < z.im) {ψ : E} (hψ : ψ ≠ 0) (M : ℝ) {ρ g : ℝ} (hρ : 0 < ρ) (hg : 0 < g) :
    let L := fun t => surface K X B (-Complex.I * ω t)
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
    (surface_analytic K X B (resolvent_unit hK hs) (form_unit K X hK hs)).comp_of_eq hω' rfl
  refine Dissipation.herglotz_of_stieltjes M hρ hg hz hw hψ hL ?_
  intro u
  let y := Ring.inverse (form K X s) (adjoint B u)
  obtain ⟨η, hm⟩ := spec y
  obtain ⟨hi, hv⟩ := stieltjes_formula hK hm hs
  refine ⟨stieltjes η, ‖y‖ ^ 2, (stieltjes_support hm).mono fun _ h => h.1.le, hi, ?_⟩
  have hy : form K X s y = adjoint B u :=
    congrArg (fun A : F →L[ℂ] F => A (adjoint B u)) (Ring.mul_inverse_cancel _ (form_unit K X hK hs))
  change ⟪B y, u⟫_ℂ = _
  rw [← adjoint_inner_right, ← hy, pairing, self_pair, hv]

/-- Physical rescaling of the relaxation operator and of both weighted jumps. -/
theorem resistance_scale {a : ℝ} (ha : 0 < a) (s : ℂ)
    (_hK : K.IsPositive) (_hs : s / a ∈ Complex.slitPlane) :
    surface (Response.scaled K a) (((Real.sqrt a : ℂ)⁻¹) • X) B s = scaled K X B a s := by
  let r := (Real.sqrt a : ℂ)⁻¹
  have hr : starRingEnd ℂ r = r := by simp [r]
  have hh : r * r = (a : ℂ)⁻¹ := by
    unfold r
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt ha.le]
  have hf : form (Response.scaled K a) (r • X) s = form K X (s / a) := by
    ext v
    simp only [form, Response.resolvent_scale, add_apply, comp_apply, map_smulₛₗ,
      smul_apply, RingHom.id_apply, hr, smul_smul]
    rw [div_eq_mul_inv, ← hh]
    congr 2
    ring
  unfold scaled surface
  rw [hf]

/-! ## Moment identities and fixed cutoffs -/

theorem scaled_zero (a : ℝ) : AnalyticAt ℂ (scaled K X B a) 0 :=
  (at_zero K X B).comp_of_eq (show AnalyticAt ℂ (fun z : ℂ => z / (a : ℂ)) 0 from analyticAt_id.div_const) (zero_div _)

theorem rigid_limit (s : ℂ) :
    Tendsto (fun a => scaled K X B a s) atTop (𝓝 (compliance B)) := by
  have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [Complex.ofReal_zero] at ht
  have h := (at_zero K X B).continuousAt.tendsto
  rw [surface_zero] at h
  have hl := ht.const_mul s
  rw [mul_zero] at hl
  simpa only [scaled, Function.comp_def, div_eq_mul_inv, Complex.ofReal_inv] using
    h.comp hl

theorem slope (a M ρ g : ℝ) (ψ : E) :
    Dissipation.StaticSlope (axis K X B a M ρ g ψ) M (ρ * ‖ψ‖ ^ 2 / g) :=
  Dissipation.mass_slope (scaled_zero K X B a) g M ρ ψ (.of_forall fun _ => rfl)

theorem rigid_axis_limit (M ρ : ℝ) {g : ℝ} (hg : 0 < g) (ψ : E)
    (t : ℝ) (ht : 0 < t) :
    Tendsto (fun a => axis K X B a M ρ g ψ t) atTop (𝓝 (Response.rigid B M ρ g ψ t)) := by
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
    ((rigid_limit K X B s).const_smul c)
  have hi : ContinuousAt Ring.inverse (1 + c • compliance B) :=
    (analyticAt_inverse (𝕜 := ℂ) hu.unit).continuousAt
  have hv := ((ContinuousLinearMap.apply ℂ E ψ).continuous.tendsto _).comp (hi.tendsto.comp hl)
  have hw := ((tendsto_const_nhds (x := ψ)).inner (𝕜 := ℂ) hv).const_mul ((ρ : ℂ) * c)
  exact (Complex.continuous_re.tendsto _).comp ((tendsto_const_nhds (x := (M : ℂ))).sub hw)

variable {M ρ g m : ℝ} {N : ℝ → Measure ℝ} {ψ : E}

variable {v : F} {T : G →L[ℂ] H} {d : G} {a : ℝ}

/-- The spectral constant for any drive lift is fixed independently of resistance. -/
theorem offset (hB : Function.Injective B) (hk : compliance T = K) (hx : X v = T d)
    (hg : 0 < g) (ha : 0 < a) {ν : Measure ℝ}
    (sp : Dissipation.Spectrum ν (axis K X B a M ρ g (B v)) m) :
    m = M - ρ * (‖v‖ ^ 2 + energy T d) := by
  have hl := (Complex.continuous_re.tendsto _).comp (high_limit K X B hB hk hx M ρ hg ha)
  rw [Complex.ofReal_re] at hl
  refine tendsto_nhds_unique (Response.offset sp) (hl.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  simp only [axis, Real.sqrt_sq hs.le, Function.comp_apply]

theorem sum_rules (hB : Function.Injective B) (hk : compliance T = K) (hx : X v = T d)
    (hg : 0 < g) (ha : 0 < a) {ν : Measure ℝ}
    (sp : Dissipation.Spectrum ν (axis K X B a M ρ g (B v)) m) :
    (∫ w, w⁻¹ ∂ν) = ρ * (‖v‖ ^ 2 + energy T d) ∧
    (∫ w, (w ^ 3)⁻¹ ∂ν) = ρ * ‖B v‖ ^ 2 / g := by
  have hs := slope K X B a M ρ g (B v)
  rw [(sp.first hs).2, (sp.third hs).2, offset K X B hB hk hx hg ha sp, sub_sub_cancel]
  exact ⟨rfl, rfl⟩

theorem family (hB : Function.Injective B) (hk : compliance T = K) (hx : X v = T d)
    (hg : 0 < g) (sp : ∀ a : ℝ, 0 < a → ∃ b, Dissipation.Spectrum (N a)
      (axis K X B a M ρ g (B v)) b) :
    Dissipation.DarcyFamily N (fun a => axis K X B a M ρ g (B v))
      (M - ρ * (‖v‖ ^ 2 + energy T d)) M (ρ * ‖B v‖ ^ 2 / g) := by
  refine ⟨?_, fun a _ => slope K X B a M ρ g (B v)⟩
  intro a ha
  obtain ⟨b, hs⟩ := sp a ha
  rw [← offset K X B hB hk hx hg ha hs]
  exact hs

/-- Inclusive fixed-frequency bound with no prescribed offsets for either law. -/
theorem fixed_cutoff (hB : Function.Injective B) (hk : compliance T = K) (hx : X v = T d)
    (hg : 0 < g) (sp : ∀ a : ℝ, 0 < a → ∃ b, Dissipation.Spectrum (N a)
      (axis K X B a M ρ g (B v)) b) {ν : Measure ℝ}
    (sr : Dissipation.Spectrum ν (Response.rigid B M ρ g (B v)) m) {c : ℝ} (hc : 0 < c) :
    limsup (fun a => ∫ w in Set.Iic c, w⁻¹ ∂N a) atTop ≤ (∫ w in Set.Iic c, w⁻¹ ∂ν) ∧
    (∫ w in Set.Iic c, w⁻¹ ∂ν) ≤ ρ * ‖v‖ ^ 2 := by
  have hr : Dissipation.StaticSlope (Response.rigid B M ρ g (B v)) M (ρ * ‖B v‖ ^ 2 / g) :=
    Dissipation.mass_slope (L := fun _ => compliance B) analyticAt_const
      g M ρ (B v) (.of_forall fun _ => rfl)
  have h := (family K X B hB hk hx hg sp).fixed_cutoff sr hr
    (rigid_axis_limit K X B M ρ hg (B v)) hc
  have hk0 : compliance (0 : H →L[ℂ] H) = 0 := by simp [compliance]
  have h0 : (0 : F →L[ℂ] H) v = (0 : H →L[ℂ] H) 0 := rfl
  have hs : Dissipation.Spectrum ν (axis (0 : H →L[ℂ] H) (0 : F →L[ℂ] H)
      B 1 M ρ g (B v)) m := by
    have eq : scaled (0 : H →L[ℂ] H) (0 : F →L[ℂ] H) B 1 = fun _ => compliance B := by
      funext s
      simp [scaled, surface, form, compliance]
      rfl
    unfold axis
    rw [eq]
    exact sr
  have he := offset _ _ B hB hk0 h0 hg one_pos hs
  simpa [he, energy] using h

/-! ## Rescaled mass -/

open Response (rates)

theorem moving_limit (hK : K.IsPositive) (hB : Function.Injective B)
    (M ρ : ℝ) (hg : 0 < g) {u : ℝ} (hu : 0 < u) (v : F) :
    Tendsto (fun a : ℝ => axis K X B a M ρ g (B v) ((a * u) ^ 2)) atTop
      (𝓝 (M - ρ * (⟪v, form K X u v⟫_ℂ).re)) := by
  have ha : Tendsto (fun a : ℝ => (a * u) ^ 2 / g) atTop atTop := by
    simpa only [div_eq_mul_inv, Function.comp_def, id_eq] using
      ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp
        (tendsto_id.atTop_mul_const hu)).atTop_mul_const (inv_pos.mpr hg)
  have hl := (frozen K X B hK hB hu v).comp ha
  refine (tendsto_const_nhds.sub (hl.const_mul ρ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha'
  rw [axis, Real.sqrt_sq (mul_pos ha' hu).le, mass_real K X B hK hB M ρ hg ha' (mul_pos ha' hu),
    Complex.ofReal_re, mul_div_cancel_left₀ _ ha'.ne']
  rfl

variable {μ : Measure ℝ}

omit [CompleteSpace F] in
theorem rate_mass (hk : compliance T = K) (hx : X v = T d)
    (hm : ScalarMeasure K (X v) μ) (hρ : 0 ≤ ρ) :
    IsFiniteMeasure (rates ρ μ) ∧ (∀ᵐ τ ∂rates ρ μ, 0 < τ) ∧
      (rates ρ μ).real Set.univ = ρ * energy T d := by
  have h := response_limit T d
  rw [hk, ← hx] at h
  have eq := stieltjes_mass (hk ▸ compliance_pos T : K.IsPositive) hm h
  have hi : IsFiniteMeasure (stieltjes μ) := ⟨eq.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨Measure.smul_finite _ ENNReal.ofReal_ne_top,
    Measure.ae_smul_measure ((stieltjes_support hm).mono fun _ h => h.1) _, ?_⟩
  change (ENNReal.ofReal ρ * stieltjes μ Set.univ).toReal = _
  rw [eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ,
    ENNReal.toReal_ofReal (by unfold energy; positivity)]

theorem form_deficit (hk : compliance T = K) (hx : X v = T d)
    (hm : ScalarMeasure K (X v) μ) (hρ : 0 ≤ ρ) {u : ℝ} (hu : 0 < u) :
    ρ * (‖v‖ ^ 2 + energy T d) - ρ * (⟪v, form K X u v⟫_ℂ).re =
      ∫ τ, τ / (u + τ) ∂rates ρ μ := by
  obtain ⟨hi, hp, he⟩ := rate_mass K X hk hx hm hρ
  have hs := Complex.ofReal_mem_slitPlane.mpr hu
  obtain ⟨h1, h2⟩ := stieltjes_formula (hk ▸ compliance_pos T : K.IsPositive) hm hs
  have hv : (⟪X v, flux K u (X v)⟫_ℂ).re =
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
      ρ * energy T d - ρ * ∫ τ, u / (u + τ) ∂stieltjes μ := by
    have hid : (fun τ => τ / (u + τ)) =ᵐ[rates ρ μ] fun τ => 1 - u / (u + τ) := by
      filter_upwards [hp] with τ ht
      have hx : 0 < u + τ := by positivity
      field_simp
      ring
    rw [integral_congr_ae hid, integral_sub (integrable_const _) hk, integral_const,
      smul_eq_mul, mul_one, he, rates, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal hρ]
  rw [pairing, self_pair, Complex.add_re, Complex.ofReal_re, hv, heq]
  ring

/-- Full weak migration from the driven spectral measure and scalar mass
representations. No common offset, frozen measure or mass balance is supplied. -/
theorem darcy (hB : Function.Injective B) (hk : compliance T = K) (hx : X v = T d)
    (hm : ScalarMeasure K (X v) μ) (hρ : 0 ≤ ρ) (hg : 0 < g)
    (sp : ∀ a : ℝ, 0 < a → ∃ b, Dissipation.Spectrum (N a)
      (axis K X B a M ρ g (B v)) b) :
    let Q := Dissipation.profile (ρ * ‖v‖ ^ 2) (rates ρ μ)
    Q.real (Set.Ioi 0) = ρ * energy T d ∧
    ∀ f : ℝ → ℝ, Continuous f → ∀ c : ℝ, (∀ x, |f x| ≤ c) →
      Tendsto (fun a => ∫ x, f x ∂Dissipation.rescale (N a) a) atTop (𝓝 (∫ x, f x ∂Q)) := by
  have hK : K.IsPositive := hk ▸ compliance_pos T
  have fam := family K X B hB hk hx hg sp
  intro Q
  let P := fun a => Dissipation.rescale (N a) a
  let R := ρ * ‖v‖ ^ 2
  obtain ⟨hi, hp, he⟩ := rate_mass K X hk hx hm hρ
  obtain ⟨hq, hmass, hpos⟩ := Dissipation.profile_mass (show 0 ≤ R by unfold R; positivity) hp
  refine ⟨hpos.trans he, ?_⟩
  have hf : ∀ᶠ a in atTop, IsFiniteMeasure (P a) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    exact (fam.spectrum a ha).rescale_finite (fam.slope a ha) _
  have mass : ∀ᶠ a in atTop, (P a).real Set.univ = Q.real Set.univ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    unfold P Q
    rw [(fam.spectrum a ha).rescale_mass (fam.slope a ha), hmass, he]
    unfold R
    ring
  have probe (u : ℝ) (hu : 0 < u) :
      Tendsto (fun a => ∫ x, Dissipation.probe u x ∂P a) atTop
        (𝓝 (∫ x, Dissipation.probe u x ∂Q)) := by
    have hl := (moving_limit K X B hK hB M ρ hg hu v).sub_const
      (M - ρ * (‖v‖ ^ 2 + energy T d))
    unfold Q
    rw [Dissipation.profile_probe _ hp hu, ← form_deficit K X hk hx hm hρ hu,
      show ρ * (‖v‖ ^ 2 + energy T d) - ρ * (⟪v, form K X u v⟫_ℂ).re =
        M - ρ * (⟪v, form K X u v⟫_ℂ).re - (M - ρ * (‖v‖ ^ 2 + energy T d)) by ring]
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    exact ((fam.spectrum a ha).rescale_transform ha hu).symm
  have T : Dissipation.TransformLimit P Q := by
    refine ⟨hq, hf, ⟨_, mass.mono fun _ h => h.le⟩, ?_⟩
    intro t ht
    rw [Dissipation.integral_resolvent ht]
    refine (Tendsto.div_const (tendsto_const_nhds.sub (probe _ (Real.sqrt_pos.mpr ht))) _).congr' ?_
    filter_upwards [hf, mass] with a ha h
    rw [Dissipation.integral_resolvent ht, h]
  intro f hc c hb
  exact T.weak ((eventually_gt_atTop (0 : ℝ)).mono fun a ha =>
    (fam.spectrum a ha).rescale_support ha) (Dissipation.profile_support _ _) mass hc hb

/-! ## The drive in the common trace domain -/

section Drive

variable (L : G →L[ℂ] E) (J : G →L[ℂ] H) (D W : H →L[ℂ] H)

omit [CompleteSpace E] in
/-- For the physical trace only the harmonic representative is retained. -/
theorem injective : Function.Injective (embedding L) := by
  intro x y h
  apply Subtype.ext
  change L x = L y at h
  have hh := (harmonic_eq_iff L).mpr h
  rwa [(harmonic_fixed L).mpr x.property, (harmonic_fixed L).mpr y.property] at hh

omit [CompleteSpace E] in
/-- A jump-free representative is enough. Its difference from the
rigid minimizer supplies a lift without any uniform cost assumption. -/
theorem drive (hw : Function.Injective W) {u : G} (hu : J u = 0) :
    ∃ (v : L.kerᗮ) (d : WithLp 2 (L.ker × H)),
      embedding L v = L u ∧ jump L J W v = lift L J D W d ∧ ‖v‖ ^ 2 = energy L u ∧
      ‖v‖ ^ 2 + energy (lift L J D W) d ≤ ‖unbaffled L J u‖ ^ 2 ∧
      (‖v‖ ^ 2 + energy (lift L J D W) d < ‖unbaffled L J u‖ ^ 2 ↔
        ∃ w : G, L w = 0 ∧ J w ∈ D.range ∧ ⟪w, unbaffled L J u⟫_ℂ ≠ 0) ∧
      (D = 0 → ‖v‖ ^ 2 + energy (lift L J D W) d = ‖unbaffled L J u‖ ^ 2) := by
  let p := unbaffled L J u
  let S := L.ker ⊓ J.ker
  have : CompleteSpace S := (L.isClosed_ker.inter J.isClosed_ker).completeSpace_coe
  have hz : L (S.starProjection u) = 0 ∧ J (S.starProjection u) = 0 :=
    S.starProjection_apply_mem u
  have hp : p = u - S.starProjection u := S.starProjection_orthogonal_val u
  have hl : L p = L u := by rw [hp, map_sub, hz.1, sub_zero]
  have hj : J p = 0 := by rw [hp, map_sub, hz.2, hu, sub_zero]
  have ho : p ∈ Sᗮ := Sᗮ.starProjection_apply_mem u
  obtain ⟨y, hy, horth, he, hp'⟩ := common_trace L J p hj
    (fun w ht hn => ho w ⟨ht, hn⟩)
  let v : L.kerᗮ := ⟨harmonic L p, harmonic_mem L p⟩
  let q := WithLp.toLp 2 (y, (0 : H))
  have eq : energy (lift L J D W) q = excess (J.domRestrict L.ker) D y :=
    weighted_energy _ W hw q
  refine ⟨v, q, (trace_harmonic L p).trans hl, ?_, ?_, ?_, ?_, ?_⟩
  · change W (J (harmonic L p)) = W ((J.domRestrict L.ker) y + D 0)
    rw [map_zero, add_zero, hy]
  · change ‖harmonic L p‖ ^ 2 = _
    rw [(harmonic_eq_iff L).mpr hl]
    rfl
  · change energy L p + energy (lift L J D W) q ≤ ‖p‖ ^ 2
    rw [eq, he]
    exact add_le_add le_rfl (excess_le _ _ _)
  · change energy L p + energy (lift L J D W) q < ‖p‖ ^ 2 ↔ _
    rw [eq, he, add_lt_add_iff_left, excess_lt_iff]
    constructor
    · rintro ⟨w, hw', hn⟩
      rw [hp', neg_ne_zero] at hn
      exact ⟨w, w.property, hw', hn⟩
    · rintro ⟨w, ht, hw', hn⟩
      exact ⟨⟨w,ht⟩, hw', by rw [hp', neg_ne_zero]; exact hn⟩
  · intro hd
    change energy L p + energy (lift L J D W) q = ‖p‖ ^ 2
    rw [eq, hd, zero_inertia _ horth, ← he]

/-- For pure Darcy flow the limiting mass on the positive ray is density
times the difference of unbaffled and rigid energies and can be zero. -/
theorem migration (hw : Function.Injective W) {u : G} (hu : J u = 0)
    (hρ : 0 ≤ ρ) (hg : 0 < g)
    (hm : ScalarMeasure (relaxation (J.domRestrict L.ker) 0 W) (W (J (harmonic L u))) μ)
    (sp : ∀ a : ℝ, 0 < a → ∃ b, Dissipation.Spectrum (N a)
      (axis (relaxation (J.domRestrict L.ker) 0 W) (jump L J W) (embedding L) a M ρ g (L u)) b) :
    let Q := Dissipation.profile (ρ * energy L u) (rates ρ μ)
    Q.real (Set.Ioi 0) = ρ * (‖unbaffled L J u‖ ^ 2 - energy L u) ∧
    ∀ f : ℝ → ℝ, Continuous f → ∀ c : ℝ, (∀ x, |f x| ≤ c) →
      Tendsto (fun a => ∫ x, f x ∂Dissipation.rescale (N a) a) atTop (𝓝 (∫ x, f x ∂Q)) := by
  obtain ⟨v,d,hv,hx,he,_,_,hd⟩ := drive L J 0 W hw hu
  have hj : (v : G) = harmonic L u := by
    rw [← (harmonic_fixed L).mpr v.property]
    exact (harmonic_eq_iff L).mpr hv
  have hm' : ScalarMeasure (relaxation (J.domRestrict L.ker) 0 W) (jump L J W v) μ := by
    change ScalarMeasure _ (W (J v)) μ
    rwa [hj]
  rw [← hv] at sp
  have h := darcy _ _ _ (injective L) (T := lift L J 0 W) rfl hx hm' hρ hg sp
  have hc : energy (lift L J 0 W) d = ‖unbaffled L J u‖ ^ 2 - energy L u := by
    linarith [hd rfl]
  rwa [he, hc] at h

end Drive

/-- A nonzero fifth coefficient obstructs analytic dependence on the
squared frequency. Even agreement on a set accumulating at zero fails. -/
theorem branch_point (M : ℝ) (hρ : 0 < ρ) (hg : 0 < g) (ψ : E)
    (hx : X (adjoint B ψ) ≠ 0) (G : ℂ → ℂ) (hG : AnalyticAt ℂ G 0) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ),
      Dissipation.mass M ρ g (surface K X B) ψ (-Complex.I * w) ≠ G (w ^ 2) := by
  let F := fun w : ℂ => Dissipation.mass M ρ g (surface K X B) ψ (-Complex.I * w)
  have hf : AnalyticAt ℂ F 0 :=
    (Dissipation.mass_analytic (at_zero K X B) M ρ g ψ).comp_of_eq
      (show AnalyticAt ℂ (fun w : ℂ => -Complex.I * w) 0 from analyticAt_const.mul analyticAt_id)
      (mul_zero _)
  have hsq : AnalyticAt ℂ (fun w : ℂ => G (w ^ 2)) 0 :=
    hG.comp_of_eq (analyticAt_id.pow 2) (by simp)
  refine (hf.eventually_eq_or_eventually_ne hsq).resolve_left ?_
  intro he
  obtain ⟨e, hc, h⟩ := branch K X B M ρ g ψ hg
  let c : ℂ := Complex.I * (ρ : ℂ) / (g : ℂ) ^ 2 * (‖X (adjoint B ψ)‖ ^ 2 : ℝ)
  have hne : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (div_ne_zero (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr hρ.ne')) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hg.ne')))
      (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)))
  have hn : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).neg
  have ht : Tendsto (fun w : ℂ => w * (e (-w) - e w)) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).mul ((hc.tendsto.comp hn).sub hc.tendsto)
  have ht' : Tendsto (fun _ : ℂ => 2 * c) (𝓝[≠] 0) (𝓝 0) := by
    refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [((h.and he).and (hn.eventually (h.and he))).filter_mono
      nhdsWithin_le_nhds, self_mem_nhdsWithin] with w ⟨⟨h₁,h₂⟩,h₃,h₄⟩ hw
    have eq : F w = F (-w) := by rw [h₂, h₄, neg_sq]
    unfold F at eq
    rw [h₁, h₃] at eq
    apply mul_right_cancel₀ (pow_ne_zero 5 (show w ≠ 0 from hw))
    unfold c
    linear_combination -eq
  exact (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hne)
    (tendsto_nhds_unique tendsto_const_nhds ht')

end Sloshing.Transmission
