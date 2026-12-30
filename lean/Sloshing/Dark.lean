-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Sloshing.Dissipation
public import Sloshing.Response

public import Sloshing.Definitions

@[expose] public section

noncomputable section

namespace Sloshing.Dark

open ContinuousLinearMap Filter MeasureTheory Set
open scoped InnerProductSpace Topology ENNReal

/-! # Law 5. Transmission, dark modes and boundary measures

The Hilbert space V can be the slit energy space or the rigid form space.
T is its trace into E. Lean pairs the test vector on the left. A is the
transmission operator in energy coordinates, J the jump, Q the pore law.
-/

section Transmission

variable {V E H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {T : V →L[ℂ] E} {J : V →L[ℂ] H} {Q : H → H} {A : V →L[ℂ] V}
  {lam : ℝ} {u : E}

theorem mem_space :
    u ∈ space T J lam ↔ T (adjoint T u) = (lam : ℂ)⁻¹ • u ∧ J (adjoint T u) = 0 := by
  change (_ - _ = (0 : E) ∧ _) ↔ _
  exact and_congr_left' sub_eq_zero

omit [CompleteSpace V] in
theorem Pairing.fixed (h : Pairing A J Q) {p : V} (hp : J p = 0) : A p = p := by
  apply ext_inner_left ℂ
  intro v
  rw [h.2, hp, h.1, inner_zero_right, add_zero]

theorem Pairing.reduces (h : Pairing A J Q) (ha : IsUnit A) (hl : 0 < lam) :
    Dissipation.DarkSpace (space T J lam) (inverseTrace T A) lam := by
  have hn : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  constructor
  · intro x hx
    obtain ⟨he, hj⟩ := mem_space.mp hx
    have e : Ring.inverse A (adjoint T x) = adjoint T x := by
      conv_lhs => rw [← h.fixed hj]
      exact congrArg (fun B : V →L[ℂ] V => B (adjoint T x)) (Ring.inverse_mul_cancel _ ha)
    change T (Ring.inverse A (adjoint T x)) = _
    rw [e, he]
  · intro x hx v
    obtain ⟨he, hj⟩ := mem_space.mp hx
    let w := Ring.inverse A (adjoint T v)
    have hw : A w = adjoint T v :=
      congrArg (fun B : V →L[ℂ] V => B (adjoint T v)) (Ring.mul_inverse_cancel _ ha)
    have hp := h.2 (adjoint T x) w
    rw [hj, inner_zero_left, add_zero, hw, adjoint_inner_right, he, inner_smul_left,
      map_inv₀, Complex.conj_ofReal] at hp
    change (lam : ℂ) * ⟪x, T w⟫_ℂ = _
    rw [← adjoint_inner_left, ← hp, mul_inv_cancel_left₀ hn]

/-- At a real eigenvalue the diagonal weak equation is real. Strict
dissipation then removes the transmission term against *every* test. -/
theorem Pairing.kernel (h : Pairing A J Q) (ha : IsUnit A) (hl : 0 < lam)
    (strict : ∀ j, (⟪j, Q j⟫_ℂ).im = 0 → j = 0) :
    (1 - (lam : ℂ) • inverseTrace T A).ker = space T J lam := by
  have hn : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  ext x
  change x - (lam : ℂ) • inverseTrace T A x = 0 ↔ _
  rw [sub_eq_zero, eq_comm, ← eq_inv_smul_iff₀ hn]
  refine ⟨fun hx => ?_, fun hx => (h.reduces ha hl).right x hx⟩
  let p := Ring.inverse A (adjoint T x)
  have he : T p = (lam : ℂ)⁻¹ • x := hx
  have hp : A p = adjoint T x :=
    congrArg (fun B : V →L[ℂ] V => B (adjoint T x)) (Ring.mul_inverse_cancel _ ha)
  have hj : J p = 0 := by
    apply strict
    have e := h.2 p p
    rw [hp, adjoint_inner_right, he, inner_smul_left, map_inv₀, Complex.conj_ofReal,
      Master.self_pair, Master.self_pair, ← Complex.ofReal_inv, ← Complex.ofReal_mul] at e
    simpa only [Complex.add_im, Complex.ofReal_im, zero_add] using (congrArg Complex.im e).symm
  have eq := hp.symm.trans (h.fixed hj)
  rw [mem_space, eq]
  exact ⟨he, hj⟩

/-- Physical screen, with the imaginary-part identity stated in the
measurable surface coordinates. No assumption about spectral mass. -/
theorem kernel_of_jump {X : Type*} [MeasurableSpace X] {σ : Measure X}
    (h : Pairing A J Q) (ha : IsUnit A) (hl : 0 < lam)
    {r : ℝ} (hr : 0 < r) (γ L : X → ℝ) (hg : ∀ᵐ x ∂σ, 0 < γ x)
    (j : H → X → ℂ) (sep : ∀ v, j v =ᵐ[σ] 0 → v = 0)
    (loss : ∀ v, let d := fun x => γ x / (γ x ^ 2 + r ^ 2 * L x ^ 2) * ‖j v x‖ ^ 2
                 Integrable d σ ∧ (⟪v, Q v⟫_ℂ).im = -r * ∫ x, d x ∂σ) :
    (1 - (lam : ℂ) • inverseTrace T A).ker = space T J lam := by
  apply h.kernel ha hl
  intro v hv
  obtain ⟨hi, he⟩ := loss v
  rw [he] at hv
  apply sep
  refine Dissipation.jump_zero ?_ hi ((mul_eq_zero.mp hv).resolve_left (neg_ne_zero.mpr hr.ne'))
  filter_upwards [hg] with x hx
  exact div_pos hx (add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (by positivity))

/-- On the glued subspace, the eigen-equation is tested against all
zero-jump fields. Vanishing weak conormal flux tests the zero-trace fields.
Density says the two classes jointly determine a continuous functional. -/
theorem unbaffled_iff (hl : 0 < lam)
    (hd : Dense ((J.ker ⊔ T.ker : Submodule ℂ V) : Set V)) :
    u ∈ space T J lam ↔ ∃ p : V, T p = u ∧ J p = 0 ∧
      (∀ v, J v = 0 → ⟪v, p⟫_ℂ = (lam : ℂ) * ⟪T v, u⟫_ℂ) ∧
      (∀ v, T v = 0 → ⟪v, p⟫_ℂ = 0) := by
  have hn : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  rw [mem_space]
  constructor
  · rintro ⟨he, hj⟩
    refine ⟨(lam : ℂ) • adjoint T u, ?_, ?_, ?_, ?_⟩
    · rw [map_smul, he, smul_inv_smul₀ hn]
    · rw [map_smul, hj, smul_zero]
    · intro v _
      rw [inner_smul_right, adjoint_inner_right]
    · intro v hv
      rw [inner_smul_right, adjoint_inner_right, hv, inner_zero_left, mul_zero]
  · rintro ⟨p, hp, hj, he, hf⟩
    have e : p = (lam : ℂ) • adjoint T u := by
      have eq : (fun v => ⟪v, p⟫_ℂ) = fun v => ⟪v, (lam : ℂ) • adjoint T u⟫_ℂ := by
        apply Continuous.ext_on hd (by fun_prop) (by fun_prop)
        intro v hv
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
        change ⟪a + b, p⟫_ℂ = ⟪a + b, (lam : ℂ) • adjoint T u⟫_ℂ
        rw [inner_add_left, he a ha, hf b hb, add_zero, inner_smul_right,
          adjoint_inner_right, map_add, show T b = 0 from hb, add_zero]
      exact ext_inner_left ℂ fun v => congrFun eq v
    rw [e, map_smul, ← eq_inv_smul_iff₀ hn] at hp
    rw [e, map_smul, smul_eq_zero, or_iff_right hn] at hj
    exact ⟨hp, hj⟩

variable [CompleteSpace H] {K S : H →L[ℂ] H} {C : V →L[ℂ] H} {s : ℂ}

theorem material_pairing (hK : K.IsPositive) (hs : s ∈ Complex.slitPlane)
    (hS : IsSelfAdjoint S) (hsq : S ∘L S = K) :
    Pairing (Master.material K C s) (S ∘L C) (Master.flux K s) :=
  ⟨by simp [Master.flux], Master.material_pair K C S hS hsq (Master.resolvent_unit hK hs)⟩

theorem surface_reduces (hK : K.IsPositive) (hs : s ∈ Complex.slitPlane)
    (hS : IsSelfAdjoint S) (hsq : S ∘L S = K) (hl : 0 < lam) :
    Dissipation.DarkSpace (space T (S ∘L C) lam) (Response.surface K C T s) lam :=
  (material_pairing hK hs hS hsq).reduces (Master.material_unit K C hK hs) hl

/-- The imaginary part is Im(s) times the squared norm after the pore
resolvent. This also covers non-injective K and infinite-dimensional H. -/
theorem flux_strict (hK : K.IsPositive) (hs : s.im ≠ 0) (v : H)
    (hv : (⟪v, Master.flux K s v⟫_ℂ).im = 0) : v = 0 := by
  let w := Master.resolvent K s v
  have he : w + s • K w = v :=
    Master.resolvent_eq (Master.resolvent_unit hK (Complex.mem_slitPlane_iff.mpr (.inr hs))) v
  obtain ⟨a, _, ha⟩ := Master.positive_pair hK w
  change (⟪v, s • w⟫_ℂ).im = 0 at hv
  rw [← he, inner_add_left, inner_smul_right, Master.self_pair, inner_smul_left,
      inner_smul_right, hK.inner_left_eq_inner_right, ha] at hv
  simp [-Complex.ofReal_pow, Complex.mul_re, Complex.mul_im] at hv
  have hw : ‖w‖ ^ 2 = 0 := by
    apply (mul_eq_zero.mp (show s.im * ‖w‖ ^ 2 = 0 by nlinarith)).resolve_left hs
  rw [sq_eq_zero_iff, norm_eq_zero] at hw
  rw [← he, hw, map_zero, smul_zero, add_zero]

theorem surface_kernel (hK : K.IsPositive) (hs : s.im ≠ 0)
    (hS : IsSelfAdjoint S) (hsq : S ∘L S = K) (hl : 0 < lam) :
    (1 - (lam : ℂ) • Response.surface K C T s).ker = space T (S ∘L C) lam := by
  have hz := Complex.mem_slitPlane_iff.mpr (Or.inr hs)
  exact (material_pairing hK hz hS hsq).kernel (Master.material_unit K C hK hz) hl
    (flux_strict hK hs)

/-! ## Force on the wall and screen -/

omit [CompleteSpace H] in
/-- The absolute-potential weak equation has driving field x and surface
load -y. The wall and screen functionals include the horizontal normals,
with the screen evaluated as minus-side pressure minus plus-side pressure.
The divergence identity is needed only on the normalized potential φ. -/
theorem pressure_force (h : Pairing A J Q) (ha : IsUnit A)
    (L : ℂ → E →L[ℂ] E) (hL : L s = inverseTrace T A)
    (x φ : V) (y : E) (X : ℂ) (wall screen : V →L[ℂ] ℂ)
    {M ρ g : ℝ} (hg : 0 < g) (hm : M = ρ * ‖x‖ ^ 2) (hx : J x = 0)
    (weak : ∀ v, ⟪v, A φ⟫_ℂ = ⟪v, x⟫_ℂ - ⟪T v, y⟫_ℂ)
    (free : (g : ℂ) • y = s ^ 2 • T φ)
    (div : wall φ + screen φ = ⟪x, φ⟫_ℂ)
    (hs : IsUnit (Dissipation.shifted L g s)) :
    let p := (-(ρ : ℂ) * s ^ 2 * X) • φ
    wall p + screen p = -s ^ 2 * X * Dissipation.mass M ρ g L (T x) s := by
  have eq : A (x - φ) = adjoint T y := by
    rw [map_sub, h.fixed hx]
    apply ext_inner_left ℂ
    intro v
    rw [inner_sub_right, weak, adjoint_inner_right, sub_sub_cancel]
  have chi : L s y = T x - T φ := by
    rw [hL, ← map_sub]
    change T (Ring.inverse A (adjoint T y)) = _
    rw [← eq]
    exact congrArg (fun B : V →L[ℂ] V => T (B (x - φ))) (Ring.inverse_mul_cancel _ ha)
  have hg' : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
  have hy : y = (s ^ 2 / (g : ℂ)) • Dissipation.response L g (T x) s := by
    let D := Dissipation.shifted L g s
    have he : D y = (s ^ 2 / (g : ℂ)) • T x := by
      change y + (s ^ 2 / (g : ℂ)) • L s y = _
      rw [chi, smul_sub]
      have ey : (s ^ 2 / (g : ℂ)) • T φ = y := by
        rw [div_eq_inv_mul, mul_smul, ← free, inv_smul_smul₀ hg']
      rw [ey, add_sub_cancel]
    change y = _ • Ring.inverse D (T x)
    rw [← map_smul, ← he]
    exact congrArg (fun B : E →L[ℂ] E => B y) (Ring.inverse_mul_cancel D hs).symm
  have hp := weak x
  rw [h.2, hx, inner_zero_left, add_zero, Master.self_pair, hy, inner_smul_right] at hp
  dsimp only
  rw [map_smul, map_smul, ← smul_add, div, hp, smul_eq_mul, Dissipation.mass, hm,
    Complex.ofReal_mul]
  ring

end Transmission

section Boundary

open Real

variable {ν : Measure ℝ} {f : ℂ → ℂ}

theorem regular_open (f : ℂ → ℂ) : IsOpen (regular f) :=
  isOpen_Ioi.inter ((isOpen_analyticAt ℂ f).preimage Complex.continuous_ofReal)

theorem exceptional_countable (hf : ∀ x : ℝ, 0 < x → MeromorphicAt f x) :
    (exceptional f).Countable := by
  have hm : MeromorphicOn f (Complex.ofReal '' Ioi 0) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hf x hx
  apply (hm.countable_compl_analyticAt_inter.preimage Complex.ofReal_injective).mono
  exact fun x hx => ⟨fun h => hx.2 ⟨hx.1, h⟩, ⟨x, hx.1, rfl⟩⟩

theorem loss_measurable (f : ℂ → ℂ) : Measurable (loss f) := by
  classical
  have hc : ContinuousOn (fun x : ℝ => (f x).im) (regular f) :=
    fun x hx => (Complex.continuous_im.continuousAt.comp
      (hx.2.continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  exact hc.measurable_piecewise continuous_zero.continuousOn (regular_open f).measurableSet

/-- A compact test with regular support admits evaluation at height zero.
A tube around the support provides a common range of heights. -/
theorem regular_limit {g : ℝ → ℝ} (hg : Continuous g)
    (hk : IsCompact (tsupport g)) (hs : tsupport g ⊆ regular f) :
    let G := fun ε x : ℝ => g x * (2 / π * (f (x + Complex.I * ε)).im)
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (G ε)) ∧
    Tendsto (fun ε => ∫ x, G ε x) (𝓝[>] 0) (𝓝 (∫ x : ℝ, g x * (2 / π * (f x).im))) := by
  let z (p : ℝ × ℝ) := (p.2 : ℂ) + Complex.I * p.1
  have hz : Continuous z := by unfold z; fun_prop
  have hall : ({0} : Set ℝ) ×ˢ tsupport g ⊆ z ⁻¹' {w | AnalyticAt ℂ f w} := by
    rintro ⟨ε, x⟩ ⟨he, hx⟩
    change ε = 0 at he
    simpa [z, he] using (hs hx).2
  obtain ⟨U, W, ho, _, hU, hW, hUW⟩ :=
    generalized_tube_lemma isCompact_singleton hk ((isOpen_analyticAt ℂ f).preimage hz) hall
  let G (ε x : ℝ) := g x * (2 / π * (f (z (ε, x))).im)
  have hzG (ε x : ℝ) (hx : x ∉ tsupport g) : G ε x = 0 := by
    simp [G, image_eq_zero_of_notMem_tsupport hx]
  have hc : ContinuousOn G.uncurry (U ×ˢ univ) := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    by_cases hx : p.2 ∈ tsupport g
    · have ha : AnalyticAt ℂ f (z p) := hUW ⟨hp.1, hW hx⟩
      exact (hg.continuousAt.comp continuous_snd.continuousAt).mul
        (continuousAt_const.mul (Complex.continuous_im.continuousAt.comp
          (ha.continuousAt.comp hz.continuousAt)))
    · apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (isClosed_tsupport g |>.isOpen_compl.mem_nhds hx)] with q hq
      exact (hzG _ _ hq).symm
  have h0 : ContinuousAt (fun ε => ∫ x, G ε x) 0 :=
    (continuousOn_integral_of_compact_support hk hc (fun ε x _ => hzG ε x)).continuousAt
      (ho.mem_nhds (hU (mem_singleton 0)))
  have hm := ho.mem_nhds (hU (mem_singleton 0))
  constructor
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hm] with ε hε
    have hcont : Continuous (G ε) := by
      rw [← continuousOn_univ]
      exact hc.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx => ⟨hε, hx⟩)
    apply hcont.integrable_of_hasCompactSupport
    exact hk.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun x hx => by_contradiction fun hn => hx (hzG ε x hn)) (isClosed_tsupport g))
  · have he : (∫ x, G 0 x) = ∫ x : ℝ, g x * (2 / π * (f x).im) := by simp [G, z]
    rw [← he]
    exact h0.tendsto.mono_left nhdsWithin_le_nhds

theorem Boundary.evaluate (b : Boundary ν f) {g : ℝ → ℝ} (hg : Continuous g)
    (hk : IsCompact (tsupport g)) (hs : tsupport g ⊆ regular f) :
    (∫ x, g x ∂ν) = ∫ x : ℝ, g x * (2 / π * (f x).im) :=
  tendsto_nhds_unique (b.test g hg hk (fun _ hx => (hs hx).1)).2 (regular_limit hg hk hs).2

/-- The cutoff times the boundary density is continuous even if the
mass has poles outside its support. -/
theorem continuous_cutoff {g : ℝ → ℝ} (hg : Continuous g) (hs : tsupport g ⊆ regular f) :
    Continuous (fun x : ℝ => g x * (2 / π * (f x).im)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ tsupport g
  · exact hg.continuousAt.mul (continuousAt_const.mul
      (Complex.continuous_im.continuousAt.comp
        ((hs hx).2.continuousAt.comp Complex.continuous_ofReal.continuousAt)))
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hx] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

/-- Equality against continuous tests forces the correct sign, even
without a separately assumed pointwise passivity inequality. -/
theorem Boundary.cutoff_nonneg (b : Boundary ν f) {g : ℝ → ℝ} (hg : Continuous g)
    (hk : IsCompact (tsupport g)) (hs : tsupport g ⊆ regular f) (hn : ∀ x, 0 ≤ g x) :
    ∀ x : ℝ, 0 ≤ g x * (2 / π * (f x).im) := by
  let d (x : ℝ) := g x * (2 / π * (f x).im)
  have hd : Continuous d := continuous_cutoff hg hs
  let n (x : ℝ) := min (d x) 0
  have hc : Continuous n := hd.min continuous_const
  have hgn : tsupport (fun x => g x * n x) ⊆ tsupport g := tsupport_mul_subset_left
  have eq := b.evaluate (g := fun x => g x * n x) (hg.mul hc)
    (hk.of_isClosed_subset (isClosed_tsupport _) hgn)
    (hgn.trans hs)
  have hle : (∫ x, d x * n x) ≤ 0 := by
    calc
      _ = ∫ x, g x * n x ∂ν := by
        rw [eq]
        apply integral_congr_ae
        filter_upwards with x
        dsimp [d]
        ring
      _ ≤ 0 := integral_nonpos fun x => mul_nonpos_of_nonneg_of_nonpos (hn x) (min_le_right _ _)
  intro x
  change 0 ≤ d x
  by_contra! hx
  have hdg : tsupport (fun y => d y * n y) ⊆ tsupport g :=
    tsupport_mul_subset_left.trans tsupport_mul_subset_left
  apply hle.not_gt
  apply (hd.mul hc).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (hk.of_isClosed_subset (isClosed_tsupport _) hdg) _ (x := x)
  · exact mul_ne_zero hx.ne (by simpa [n, min_eq_left hx.le] using hx.ne)
  · intro y
    change 0 ≤ d y * min (d y) 0
    rcases le_total (d y) 0 with h | h
    · rw [min_eq_left h]
      exact mul_self_nonneg _
    · rw [min_eq_right h, mul_zero]

theorem Boundary.loss_nonneg (b : Boundary ν f) (x : ℝ) : 0 ≤ loss f x := by
  by_cases hx : x ∈ regular f
  · obtain ⟨g, hg, hk, hs, hn⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (isCompact_singleton (x := x)) (regular_open f) (singleton_subset_iff.mpr hx)
    have hm := b.cutoff_nonneg g.continuous hk hs (fun t => (hn t).1) x
    rw [hg (mem_singleton x), Pi.one_apply, one_mul] at hm
    rw [loss, indicator_of_mem hx]
    exact nonneg_of_mul_nonneg_right hm (by positivity)
  · simp [loss, hx]

/-- Identify two finite measures after multiplication by a cutoff, then
restrict to the compact set on which the cutoff is one. -/
theorem Boundary.compact (b : Boundary ν f) {K : Set ℝ} (hk : IsCompact K)
    (hs : K ⊆ regular f) :
    ν.restrict K = (Dissipation.smooth (loss f)).restrict K := by
  obtain ⟨g, hg, hc, ht, hn⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hk (regular_open f) hs
  let d (x : ℝ) := g x * (2 / π * (f x).im)
  have hd : Continuous d := continuous_cutoff g.continuous ht
  have hp : ∀ x, 0 ≤ d x := b.cutoff_nonneg g.continuous hc ht (fun x => (hn x).1)
  have hi : Integrable d := hd.integrable_of_hasCompactSupport
    (hc.of_isClosed_subset (isClosed_tsupport d) tsupport_mul_subset_left)
  have hj := (b.test g g.continuous hc (fun _ hx => (ht hx).1)).1
  have := isFiniteMeasure_withDensity_ofReal hj.hasFiniteIntegral
  have := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  have eq : ν.withDensity (fun x => ENNReal.ofReal (g x)) =
      volume.withDensity (fun x => ENNReal.ofReal (d x)) := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro a
    rw [integral_withDensity_eq_integral_toReal_smul g.continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hd.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hn _).1, ENNReal.toReal_ofReal (hp _), smul_eq_mul]
    have hga : tsupport (fun x => g x * a x) ⊆ tsupport g := tsupport_mul_subset_left
    rw [b.evaluate (g := fun x => g x * a x) (g.continuous.mul a.continuous)
      (hc.of_isClosed_subset (isClosed_tsupport _) hga) (hga.trans ht)]
    apply integral_congr_ae
    filter_upwards with x
    dsimp [d]
    ring
  have hK := hk.measurableSet
  have hkg : (ν.restrict K).withDensity (fun x => ENNReal.ofReal (g x)) = ν.restrict K := by
    have he : (fun x => ENNReal.ofReal (g x)) =ᵐ[ν.restrict K] 1 := by
      filter_upwards [ae_restrict_mem hK] with x hx
      simp [hg hx]
    rw [withDensity_congr_ae he, withDensity_one]
  rw [← hkg, ← restrict_withDensity hK, eq, restrict_withDensity hK, Dissipation.smooth,
    restrict_withDensity hK, Measure.restrict_restrict_of_subset (show K ⊆ Ioi 0 from
      fun _ hx => (hs hx).1)]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hK] with x hx
  simp [d, hg hx, loss, hs hx]

theorem Boundary.on_regular (b : Boundary ν f) :
    ν.restrict (regular f) = Dissipation.smooth (loss f) := by
  have : LocallyCompactSpace (regular f) := (regular_open f).locallyCompactSpace
  obtain ⟨K, hK, hu⟩ := isSigmaCompact_iff_sigmaCompactSpace.mpr
    (inferInstance : SigmaCompactSpace (regular f))
  have e : ν.restrict (regular f) = (Dissipation.smooth (loss f)).restrict (regular f) := by
    rw [← hu, Measure.restrict_iUnion_congr]
    intro n
    apply b.compact (hK n)
    rw [← hu]
    exact subset_iUnion K n
  rw [e]
  apply Measure.restrict_eq_self_of_ae_mem
  have hm : Measurable (fun x => ENNReal.ofReal (2 / π * loss f x)) :=
    (measurable_const.mul (loss_measurable f)).ennreal_ofReal
  rw [Dissipation.smooth, ae_withDensity_iff hm]
  filter_upwards with x hx
  by_contra hn
  simp [loss, hn] at hx

/-- This is the off-pole hypothesis used in the two deficit identities.
The list may include frequencies whose projected mass vanishes. -/
theorem Boundary.off (b : Boundary ν f) {P : Set ℝ} (hc : P.Countable)
    (he : exceptional f ⊆ P) :
    ν.restrict Pᶜ = Dissipation.smooth (loss f) := by
  have ac : Dissipation.smooth (loss f) ≪ volume :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  have hm : ∀ᵐ x ∂Dissipation.smooth (loss f), x ∈ Pᶜ := by
    rw [ae_iff]
    simpa using ac (hc.measure_zero (volume : Measure ℝ))
  have hreg : ∀ᵐ x ∂ν.restrict Pᶜ, x ∈ regular f := by
    filter_upwards [ae_restrict_of_ae b.positive, ae_restrict_mem hc.measurableSet.compl]
      with x hx hxp
    exact by_contradiction fun h => hxp (he ⟨hx, h⟩)
  calc
    _ = (ν.restrict Pᶜ).restrict (regular f) :=
      (Measure.restrict_eq_self_of_ae_mem hreg).symm
    _ = _ := by
      rw [Measure.restrict_comm (regular_open f).measurableSet, b.on_regular,
        Measure.restrict_eq_self_of_ae_mem hm]

/-- Every atomless measure absolutely continuous with respect to ν and
singular with respect to Lebesgue measure vanishes. -/
theorem Boundary.no_singular_continuous (b : Boundary ν f)
    (hf : ∀ x : ℝ, 0 < x → MeromorphicAt f x) {μ : Measure ℝ} [NullSingletonClass μ]
    (ha : μ ≪ ν) (hs : μ ⟂ₘ volume) : μ = 0 := by
  have hc := exceptional_countable hf
  have hm : ∀ᵐ x ∂μ, x ∈ (exceptional f)ᶜ := by
    rw [ae_iff]
    simpa using hc.measure_zero μ
  have h := ha.restrict (exceptional f)ᶜ
  rw [Measure.restrict_eq_self_of_ae_mem hm, b.off hc Subset.rfl] at h
  exact Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular
    (h.trans ((withDensity_absolutelyContinuous _ _).trans
      Measure.restrict_le_self.absolutelyContinuous)) hs

end Boundary

section Continuation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : Submodule ℂ E} [U.HasOrthogonalProjection] {B : E →L[ℂ] E}

/-- The kernel projection repairs a compact perturbation of the identity.
Only annihilation of the range by the projection is needed. -/
theorem repair (hc : IsCompactOperator B) (hk : (1 + B).ker = U)
    (hp : ∀ x, U.starProjection ((1 + B) x) = 0) :
    IsUnit (1 + B + U.starProjection) := by
  have hfin : FiniteDimensional ℂ U := by
    rw [← hk]
    exact (Master.unit_add_compact_fredholm isUnit_one hc).finite_ker
  have hP : IsCompactOperator U.starProjection :=
    (isCompactOperator_of_locallyCompactSpace_dom U.orthogonalProjectionOnto).clm_comp U.subtypeL
  by_contra hu
  rw [add_assoc] at hu
  obtain ⟨v, hv, he⟩ := Master.compact_kernel (K := B + U.starProjection) (hc.add hP) hu
  rw [← add_assoc] at he
  change (1 + B) v + U.starProjection v = 0 at he
  have hz := congrArg U.starProjection he
  rw [map_add, hp, zero_add, Submodule.starProjection_eq_self_iff.mpr
    (U.starProjection_apply_mem v), map_zero] at hz
  rw [hz, add_zero] at he
  have hm : v ∈ U := hk ▸ (show v ∈ (1 + B).ker from he)
  exact hv ((Submodule.starProjection_eq_self_iff.mpr hm).symm.trans hz)

/-- Algebraic inverse formula on the punctured neighborhood. -/
theorem split_inverse (hc : IsCompactOperator B) {d : ℂ} (hd : d ≠ 0)
    (hr : ∀ x, (1 + B) (U.starProjection x) = d • U.starProjection x)
    (hl : ∀ x, U.starProjection ((1 + B) x) = d • U.starProjection x)
    (hu : IsUnit (1 + B + U.starProjection)) (x : E) :
    let y := Ring.inverse (1 + B + U.starProjection) x
    Ring.inverse (1 + B) x = d⁻¹ • U.starProjection x + (y - U.starProjection y) := by
  let A := 1 + B
  let P := U.starProjection
  let y := Ring.inverse (A + P) x
  have ha : IsUnit A := by
    by_contra h
    obtain ⟨v, hv, he⟩ := Master.compact_kernel hc h
    have hp := hl v
    rw [he, map_zero, eq_comm, smul_eq_zero, or_iff_right hd] at hp
    apply hv
    apply (isUnit_iff_bijective.mp hu).injective
    rw [map_zero, add_apply, he, hp, zero_add]
  have hy : A y + P y = x :=
    congrArg (fun D : E →L[ℂ] E => D x) (Ring.mul_inverse_cancel _ hu)
  have hp : P x = d • P y + P y := by
    rw [← hy, map_add, show P (A y) = d • P y from hl y,
      show P (P y) = P y from Submodule.starProjection_eq_self_iff.mpr
        (U.starProjection_apply_mem y)]
  change Ring.inverse A x = d⁻¹ • P x + (y - P y)
  apply (isUnit_iff_bijective.mp ha).injective
  rw [show A (Ring.inverse A x) = x from
      congrArg (fun D : E →L[ℂ] E => D x) (Ring.mul_inverse_cancel _ ha),
    map_add, map_smul, show A (P x) = d • P x from hr x, inv_smul_smul₀ hd, map_sub,
    show A (P y) = d • P y from hr y, hp, ← hy]
  abel

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : V →L[ℂ] E} {K S : H →L[ℂ] H} {C : V →L[ℂ] H} {g lam r : ℝ}

theorem laplace_slit (hr : 0 < r) : laplace r ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [laplace, hr.ne']))

theorem laplace_sq (w : ℂ) : laplace w ^ 2 = -w ^ 2 := by
  rw [laplace, mul_pow, neg_sq, Complex.I_sq, neg_one_mul]

/-- At each positive real frequency, the entire singular part of the
regularized response vector comes from the dark projection. -/
theorem local_response (hK : K.IsPositive) (hT : IsCompactOperator T)
    (hS : IsSelfAdjoint S) (hsq : S ∘L S = K)
    (hg : 0 < g) (hr : 0 < r) (hl : 0 < lam) (disp : r ^ 2 = g * lam) (ψ : E) :
    ∃ R : ℂ → E, AnalyticAt ℂ R (r : ℂ) ∧ ∀ᶠ w in 𝓝[≠] (r : ℂ),
      Dissipation.response (Response.surface K C T) g ψ (laplace w) =
        ((r : ℂ) ^ 2 / ((r : ℂ) ^ 2 - w ^ 2)) • (space T (S ∘L C) lam).starProjection ψ +
        R w := by
  let L := Response.surface K C T
  let D := space T (S ∘L C) lam
  let P := D.starProjection
  let B (w : ℂ) := (laplace w ^ 2 / (g : ℂ)) • L (laplace w)
  let A (w : ℂ) := 1 + B w + P
  let d (w : ℂ) := ((r : ℂ) ^ 2 - w ^ 2) / (r : ℂ) ^ 2
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hgc : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
  have hlc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  have hr2 : (r : ℂ) ^ 2 = (g : ℂ) * lam := by exact_mod_cast disp
  have hc (w) : IsCompactOperator (B w) := by
    exact (hT.comp_clm (Ring.inverse (Master.material K C (laplace w)) ∘L adjoint T)).smul _
  have red (w) (hw : laplace w ∈ Complex.slitPlane) (x : E) :
      (1 + B w) (P x) = d w • P x ∧ P ((1 + B w) x) = d w • P x := by
    have hD : Dissipation.DarkSpace D (L (laplace w)) lam := surface_reduces hK hw hS hsq hl
    obtain ⟨h₁, h₂⟩ := hD.reducing hl x
    have eq : 1 + (laplace w ^ 2 / (g : ℂ)) * (lam : ℂ)⁻¹ = d w := by
      unfold d
      rw [laplace_sq, hr2]
      field_simp
      ring
    change P x + (laplace w ^ 2 / (g : ℂ)) • L (laplace w) (P x) = _ ∧
      P (x + (laplace w ^ 2 / (g : ℂ)) • L (laplace w) x) = _
    rw [map_add, map_smul, show P (L (laplace w) x) = L (laplace w) (P x) from h₂,
      show L (laplace w) (P x) = (lam : ℂ)⁻¹ • P x from h₁, smul_smul, ← eq,
      add_smul, one_smul]
    exact ⟨rfl, rfl⟩
  have hsl := laplace_slit hr
  have hu : IsUnit (A r) := by
    have hk : (1 + B r).ker = D := by
      have eq : 1 + B r = 1 - (lam : ℂ) • L (laplace r) := by
        have he : laplace r ^ 2 / (g : ℂ) = -(lam : ℂ) := by
          rw [laplace_sq, hr2]; field_simp
        unfold B
        rw [he, neg_smul, sub_eq_add_neg]
      rw [eq]
      exact surface_kernel hK (by simp [laplace, hr.ne']) hS hsq hl
    apply repair (hc _) hk
    intro x
    exact (red r hsl x).2.trans (by simp [d])
  have hlap : AnalyticAt ℂ laplace (r : ℂ) := analyticAt_const.mul analyticAt_id
  have hL : AnalyticAt ℂ (fun w => L (laplace w)) (r : ℂ) :=
    (Response.surface_at_regular K C T hK hsl).comp hlap
  have hA : AnalyticAt ℂ A (r : ℂ) := by
    unfold A B
    simp only [div_eq_mul_inv]
    exact (analyticAt_const.add (((hlap.pow 2).mul analyticAt_const).smul hL)).add
      analyticAt_const
  let y (w : ℂ) := Ring.inverse (A w) ψ
  have hy : AnalyticAt ℂ y (r : ℂ) :=
    ((ContinuousLinearMap.apply ℂ E ψ).analyticAt _).comp
      ((analyticAt_inverse (𝕜 := ℂ) hu.unit).comp_of_eq hA rfl)
  refine ⟨fun w => y w - P (y w), hy.sub ((P.analyticAt _).comp hy), ?_⟩
  have hne : (r : ℂ) ≠ -(r : ℂ) := by
    intro e
    have h := congrArg Complex.re e
    simp at h
    linarith
  filter_upwards [self_mem_nhdsWithin,
    (hA.continuousAt.eventually (Units.isOpen.eventually_mem hu)).filter_mono nhdsWithin_le_nhds,
    (hlap.continuousAt.eventually (Complex.isOpen_slitPlane.eventually_mem hsl)).filter_mono
      nhdsWithin_le_nhds, (eventually_ne_nhds hne).filter_mono nhdsWithin_le_nhds]
    with w hw huw hsw hneg
  have hd : d w ≠ 0 := by
    apply div_ne_zero _ (pow_ne_zero 2 hrc)
    exact sub_ne_zero.mpr (Ne.symm fun he => (sq_eq_sq_iff_eq_or_eq_neg.mp he).elim hw hneg)
  have e := split_inverse (U := D) (hc w) hd (fun x => (red w hsw x).1)
    (fun x => (red w hsw x).2) huw ψ
  rw [show (d w)⁻¹ = (r : ℂ) ^ 2 / ((r : ℂ) ^ 2 - w ^ 2) from inv_div _ _] at e
  exact e

omit [CompleteSpace E] in
theorem frequency_eq (M ρ g : ℝ) (L : ℂ → E →L[ℂ] E) (ψ : E) (w : ℂ) :
    frequency M ρ g L ψ w = M + w ^ 2 * normalized ρ g L ψ w := by
  rw [frequency, Dissipation.mass, normalized, laplace_sq]
  ring

/-- A scalar pole with an analytic remainder. The coefficient includes the
whole orthogonal projection, even at degenerate eigenvalues. -/
theorem local_normalized (hK : K.IsPositive) (hT : IsCompactOperator T)
    (hS : IsSelfAdjoint S) (hsq : S ∘L S = K)
    (hg : 0 < g) (hr : 0 < r) (hl : 0 < lam) (disp : r ^ 2 = g * lam) (ρ : ℝ) (ψ : E) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R (r : ℂ) ∧ ∀ᶠ w in 𝓝[≠] (r : ℂ),
      normalized ρ g (Response.surface K C T) ψ w =
        (Dissipation.darkMass ρ lam (space T (S ∘L C) lam) ψ : ℂ) /
          ((r : ℂ) ^ 2 - w ^ 2) + R w := by
  obtain ⟨R, hR, he⟩ := local_response (C := C) hK hT hS hsq hg hr hl disp ψ
  refine ⟨fun w => ((ρ : ℂ) / g) * ⟪ψ, R w⟫_ℂ,
    analyticAt_const.mul (((innerSL ℂ ψ).analyticAt _).comp hR), ?_⟩
  let D := space T (S ∘L C) lam
  have hp : ⟪ψ, D.starProjection ψ⟫_ℂ = (↑(‖D.starProjection ψ‖ ^ 2) : ℂ) := by
    have ho : ⟪ψ - D.starProjection ψ, D.starProjection ψ⟫_ℂ = 0 :=
      Submodule.starProjection_inner_eq_zero _ _ (D.starProjection_apply_mem ψ)
    rw [inner_sub_left, Master.self_pair] at ho
    exact sub_eq_zero.mp ho
  have hr2 : (r : ℂ) ^ 2 = (g : ℂ) * lam := by exact_mod_cast disp
  have hgc := Complex.ofReal_ne_zero.mpr hg.ne'
  filter_upwards [he] with w hw
  rw [normalized, hw, inner_add_right, inner_smul_right, mul_add, Dissipation.darkMass,
    Complex.ofReal_mul, Complex.ofReal_mul]
  congr 1
  change _ * (_ * ⟪ψ, D.starProjection ψ⟫_ℂ) = _
  rw [hp, hr2, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  field_simp
  ring

theorem frequency_meromorphic (hK : K.IsPositive) (hT : IsCompactOperator T)
    (hS : IsSelfAdjoint S) (hsq : S ∘L S = K)
    (hg : 0 < g) (M ρ : ℝ) (ψ : E) (hr : 0 < r) :
    MeromorphicAt (frequency M ρ g (Response.surface K C T) ψ) (r : ℂ) := by
  let lam := r ^ 2 / g
  have hl : 0 < lam := div_pos (sq_pos_of_pos hr) hg
  have hd : r ^ 2 = g * lam := (mul_div_cancel₀ _ hg.ne').symm
  obtain ⟨R, hR, he⟩ := local_normalized (C := C) hK hT hS hsq hg hr hl hd ρ ψ
  let m := Dissipation.darkMass ρ lam (space T (S ∘L C) lam) ψ
  have hn : MeromorphicAt (normalized ρ g (Response.surface K C T) ψ) (r : ℂ) := by
    have h : MeromorphicAt (fun w : ℂ => (m : ℂ) / ((r : ℂ) ^ 2 - w ^ 2) + R w) (r : ℂ) :=
      ((MeromorphicAt.const (m : ℂ) _).div
        (analyticAt_const.sub (analyticAt_id.pow 2)).meromorphicAt).add hR.meromorphicAt
    exact h.congr (he.mono fun _ hw => hw.symm)
  have hm := (MeromorphicAt.const (M : ℂ) (r : ℂ)).add
    ((analyticAt_id.pow 2).meromorphicAt.mul hn)
  exact hm.congr (Eventually.of_forall fun w => (frequency_eq _ _ _ _ _ w).symm)

/-- No spectral theorem, scalar continuation or a priori off-pole
decomposition is needed in addition to the boundary measure limit. -/
theorem surface_no_singular_continuous (hK : K.IsPositive) (hT : IsCompactOperator T)
    (hS : IsSelfAdjoint S) (hsq : S ∘L S = K)
    (hg : 0 < g) {M ρ : ℝ} {ψ : E} {ν μ : Measure ℝ} [NullSingletonClass μ]
    (b : Boundary ν (frequency M ρ g (Response.surface K C T) ψ))
    (ha : μ ≪ ν) (hs : μ ⟂ₘ volume) : μ = 0 :=
  b.no_singular_continuous (fun _ => frequency_meromorphic hK hT hS hsq hg M ρ ψ) ha hs

/-- The coefficient of 1/(r-w) is r times the dark mass divided by two.
It can vanish. The opposite-frequency term is analytic near r. -/
theorem local_frequency (hK : K.IsPositive) (hT : IsCompactOperator T)
    (hS : IsSelfAdjoint S) (hsq : S ∘L S = K)
    (hg : 0 < g) (hr : 0 < r) (hl : 0 < lam) (disp : r ^ 2 = g * lam)
    (M ρ : ℝ) (ψ : E) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (r : ℂ) ∧ ∀ᶠ w in 𝓝[≠] (r : ℂ),
      frequency M ρ g (Response.surface K C T) ψ w =
        ((Dissipation.darkMass ρ lam (space T (S ∘L C) lam) ψ * r : ℝ) : ℂ) /
        (2 * ((r : ℂ) - w)) + G w := by
  obtain ⟨R, hR, he⟩ := local_normalized (C := C) hK hT hS hsq hg hr hl disp ρ ψ
  let m := Dissipation.darkMass ρ lam (space T (S ∘L C) lam) ψ
  have hn : (r : ℂ) + r ≠ 0 := by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have ha : AnalyticAt ℂ (fun w => (r : ℂ) + w) (r : ℂ) := analyticAt_const.add analyticAt_id
  refine ⟨fun w => ((M : ℂ) - m) + (m : ℂ) * r / 2 * ((r : ℂ) + w)⁻¹ + w ^ 2 * R w,
    (analyticAt_const.add (analyticAt_const.mul (ha.inv hn))).add
      ((analyticAt_id.pow 2).mul hR), ?_⟩
  filter_upwards [he, self_mem_nhdsWithin,
    (ha.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds] with w hw hne hplus
  have hminus : (r : ℂ) - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  change (r : ℂ) + w ≠ 0 at hplus
  rw [frequency_eq, hw, Complex.ofReal_mul, sq_sub_sq]
  dsimp [m]
  field_simp
  ring

end Continuation

section Atoms

open Real

/-- The Poisson kernel has unit mass in the limit on continuous tests.
The substitution x = r + ε t keeps the dominator independent of ε. -/
theorem poisson_limit {g : ℝ → ℝ} (hg : Continuous g) (hn : ∀ x, ‖g x‖ ≤ 1) (r : ℝ) :
    Tendsto (fun ε : ℝ => ∫ x : ℝ, g x * (ε / ((x - r) ^ 2 + ε ^ 2)))
      (𝓝[>] 0) (𝓝 (g r * π)) := by
  let F (ε t : ℝ) := g (r + ε * t) * (1 + t ^ 2)⁻¹
  have hd : Tendsto (fun ε => ∫ t, F ε t) (𝓝[>] (0 : ℝ)) (𝓝 (∫ t, F 0 t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => (1 + t ^ 2)⁻¹)
    · exact Eventually.of_forall fun ε => (show Continuous (F ε) by
        unfold F; fun_prop (disch := intro x; positivity)).aestronglyMeasurable
    · apply Eventually.of_forall
      intro ε
      filter_upwards with t
      unfold F
      rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ (1 + t ^ 2)⁻¹ by positivity)]
      exact mul_le_of_le_one_left (by positivity) (hn _)
    · exact integrable_inv_one_add_sq
    · filter_upwards with t
      exact (show Continuous (fun ε => F ε t) by unfold F; fun_prop).continuousWithinAt
  have he : (∫ t, F 0 t) = g r * π := by
    simp only [F, zero_mul, add_zero, integral_const_mul, integral_univ_inv_one_add_sq]
  rw [he] at hd
  apply hd.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  let p (x : ℝ) := g x * (ε / ((x - r) ^ 2 + ε ^ 2))
  have eq : (∫ t, p (r + ε * t)) = ε⁻¹ * ∫ x, p x := by
    rw [Measure.integral_comp_mul_left (fun y => p (r + y)), integral_add_left_eq_self,
      abs_of_pos (inv_pos.mpr hε), smul_eq_mul]
  calc
    (∫ t, F ε t) = ε * ∫ t, p (r + ε * t) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      simp only [F, p, add_sub_cancel_left]
      have h1 : 0 < 1 + t ^ 2 := by positivity
      have h2 : 0 < (ε * t) ^ 2 + ε ^ 2 := by positivity
      field_simp
      ring
    _ = ∫ x, p x := by rw [eq, mul_inv_cancel_left₀ hε.ne']

theorem pole_im (x r ε a : ℝ) :
    2 / π * ((a : ℂ) / (2 * ((r : ℂ) - (x + Complex.I * ε)))).im =
      a / π * (ε / ((x - r) ^ 2 + ε ^ 2)) := by
  rw [← div_div, ← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_div,
    Complex.div_im, Complex.normSq_apply]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  rw [show (x - r) ^ 2 = (r - x) ^ 2 by ring]
  ring

variable {f G : ℂ → ℂ} {ν : Measure ℝ} {a r : ℝ}

/-- Test the pole and the analytic part on a neighborhood in frequency. -/
theorem Boundary.pole_test (b : Boundary ν f) {U : Set ℂ} (ho : IsOpen U)
    (he : ∀ w ∈ U, w ≠ (r : ℂ) → f w = (a : ℂ) / (2 * (r - w)) + G w)
    {g : ℝ → ℝ} (hg : Continuous g) (hk : IsCompact (tsupport g))
    (hs : tsupport g ⊆ regular G) (hu : tsupport g ⊆ Complex.ofReal ⁻¹' U)
    (hn : ∀ x, ‖g x‖ ≤ 1) :
    (∫ x, g x ∂ν) = a * g r + ∫ x : ℝ, g x * (2 / π * (G x).im) := by
  let z (p : ℝ × ℝ) := (p.2 : ℂ) + Complex.I * p.1
  have hz : Continuous z := by unfold z; fun_prop
  have hall : ({0} : Set ℝ) ×ˢ tsupport g ⊆ z ⁻¹' U := by
    rintro ⟨ε, x⟩ ⟨hε, hx⟩
    change ε = 0 at hε
    simpa [z, hε] using hu hx
  obtain ⟨V, W, hv, _, hV, hW, hvw⟩ :=
    generalized_tube_lemma isCompact_singleton hk (ho.preimage hz) hall
  obtain ⟨hi, ht⟩ := regular_limit hg hk hs
  have hp := (poisson_limit hg hn r).const_mul (a / π)
  rw [show a / π * (g r * π) = a * g r by field_simp] at hp
  apply tendsto_nhds_unique (b.test g hg hk (fun _ hx => (hs hx).1)).2
  apply (hp.add ht).congr'
  filter_upwards [hi, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hv.mem_nhds (hV (mem_singleton 0)))] with ε hiε hε hεV
  change 0 < ε at hε
  let p (x : ℝ) := g x * (ε / ((x - r) ^ 2 + ε ^ 2))
  have hc : Continuous p := by
    unfold p
    fun_prop (disch := intro x; positivity)
  have hpi : Integrable p := hc.integrable_of_hasCompactSupport
    (hk.of_isClosed_subset (isClosed_tsupport p) tsupport_mul_subset_left)
  rw [← integral_const_mul, ← integral_add (hpi.const_mul _) hiε]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport g
  · have hzU : (ε, x) ∈ z ⁻¹' U := hvw ⟨hεV, hW hx⟩
    have hne : (x : ℂ) + Complex.I * ε ≠ r := by
      intro e
      have h := congrArg Complex.im e
      simp at h
      exact hε.ne' h
    rw [he _ (show (x : ℂ) + Complex.I * ε ∈ U from hzU) hne,
      Complex.add_im, mul_add (2 / π), pole_im]
    dsimp [p]
    ring
  · simp [p, image_eq_zero_of_notMem_tsupport hx]

def peak (r x : ℝ) : ℝ := (1 + (x - r) ^ 2)⁻¹

theorem peak_bounds (r x : ℝ) : peak r x ∈ Icc (0 : ℝ) 1 := by
  unfold peak
  exact ⟨by positivity, inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (x - r)])⟩

theorem peak_continuous (r : ℝ) : Continuous (peak r) := by
  unfold peak
  fun_prop (disch := intro x; positivity)

theorem peak_limit (r : ℝ) {g : ℝ → ℝ} (hi : Integrable g ν) :
    Tendsto (fun n : ℕ => ∫ x, g x * peak r x ^ n ∂ν) atTop (𝓝 (ν.real {r} * g r)) := by
  have eq : (∫ x, ({r} : Set ℝ).indicator g x ∂ν) = ν.real {r} * g r := by
    rw [integral_indicator (measurableSet_singleton _), integral_singleton, smul_eq_mul]
  rw [← eq]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
  · intro n
    exact hi.aestronglyMeasurable.mul ((peak_continuous r).pow n).aestronglyMeasurable
  · exact hi.norm
  · intro n
    filter_upwards with x
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (peak_bounds r x).1 n)]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (peak_bounds r x).1 (peak_bounds r x).2)
  · filter_upwards with x
    by_cases hx : x = r
    · simp [hx, peak]
    · have hlt : peak r x < 1 := inv_lt_one_of_one_lt₀
        (lt_add_of_pos_right _ (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)))
      simpa [hx] using (tendsto_pow_atTop_nhds_zero_of_lt_one (peak_bounds r x).1 hlt).const_mul
        (g x)

/-- The actual atom from a local Laurent expansion, including a zero
coefficient. This uses the same vague boundary identification as the
absolutely continuous part and no extra Stieltjes inversion formula. -/
theorem Boundary.pole_atom (b : Boundary ν f) (hr : 0 < r)
    (hG : AnalyticAt ℂ G (r : ℂ)) (he : ∀ᶠ w in 𝓝[≠] (r : ℂ),
      f w = (a : ℂ) / (2 * (r - w)) + G w) :
    ν {r} = ENNReal.ofReal a := by
  obtain ⟨U, hu, ho, hrU⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  let V := regular G ∩ (Complex.ofReal ⁻¹' U)
  have hv : IsOpen V := (regular_open G).inter (ho.preimage Complex.continuous_ofReal)
  have hrv : r ∈ V := ⟨⟨hr, hG⟩, hrU⟩
  obtain ⟨g, hg, hk, hs, hn⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    isCompact_singleton hv (singleton_subset_iff.mpr hrv)
  have hg1 : g r = 1 := hg (mem_singleton r)
  have hi := (b.test g g.continuous hk (fun _ hx => (hs hx).1.1)).1
  let d (x : ℝ) := g x * (2 / π * (G x).im)
  have hd : Integrable d :=
    (continuous_cutoff g.continuous (show tsupport g ⊆ regular G from fun _ hx => (hs hx).1)
      ).integrable_of_hasCompactSupport
        (hk.of_isClosed_subset (isClosed_tsupport d) tsupport_mul_subset_left)
  have hleft := peak_limit r hi
  have hright := (peak_limit r hd).const_add a
  rw [hg1, mul_one] at hleft
  rw [measureReal_def, Real.volume_singleton, ENNReal.toReal_zero, zero_mul, add_zero] at hright
  have eq : ν.real {r} = a := by
    apply tendsto_nhds_unique hleft
    refine hright.congr' (Eventually.of_forall fun n => ?_)
    let t (x : ℝ) := g x * peak r x ^ n
    have ht : tsupport t ⊆ tsupport g := tsupport_mul_subset_left
    have hc : Continuous t := g.continuous.mul ((peak_continuous r).pow n)
    have hb (x) : ‖t x‖ ≤ 1 := by
      unfold t
      rw [Real.norm_of_nonneg (mul_nonneg (hn x).1 (pow_nonneg (peak_bounds r x).1 _))]
      exact (mul_le_of_le_one_right (hn x).1
        (pow_le_one₀ (peak_bounds r x).1 (peak_bounds r x).2)).trans (hn x).2
    have h := b.pole_test (a := a) (r := r) (G := G) ho (fun _ hw => hu hw) hc
      (hk.of_isClosed_subset (isClosed_tsupport t) ht) (fun _ hx => (hs (ht hx)).1)
      (fun _ hx => (hs (ht hx)).2) hb
    have htr : t r = 1 := by simp [t, peak, hg1]
    change a + _ = ∫ x, t x ∂ν
    rw [h, htr, mul_one]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    dsimp [t, d]
    ring
  have hf : ν {r} < ∞ :=
    (measure_mono (singleton_subset_iff.mpr (show r ∈ {x | 1 ≤ g x} from hg1.ge))).trans_lt
      (hi.measure_ge_lt_top one_pos)
  rw [← eq, measureReal_def, ENNReal.ofReal_toReal hf.ne]

end Atoms

end Sloshing.Dark
