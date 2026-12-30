-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Thomson
public import Sloshing.Lift

public import Sloshing.Definitions

@[expose] public section
noncomputable section

namespace Sloshing.Shallow

open MeasureTheory Real Set Filter Sloshing.Thomson Sloshing.Lift
open scoped RealInnerProductSpace InnerProductSpace InnerProduct Topology

/-! # Law 2 (2.1) and (2.3). Vertical extension and the shallow family

The horizontal spaces carry Dirichlet norms. In the translated coordinate
`y = z + h`, vertical extension has constant horizontal gradient and zero
vertical derivative on each column.

* `horizontal` integrates the weight bound on the common weak form domain.
* `primal` constructs extensions via volume probes. An alternative
  `primal_of_dense_columns` only needs column identities on a dense set.
* `shallow` combines both with the complementary bound in `Lift.enclosure`.
* `shallow_family` scales the reference form and constructs the matched
  level. `shallow_limit` constructs the volume level as well.

The probe families, realization of the Sobolev spaces, smooth tests for
the flux lifting, and physical interpretation of the levels are inputs. -/

section Horizontal

variable {X F W H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure X} {J : W →L[ℝ] F} {w : X → ℝ}

/-- The form integrand is integrable, including at vanishing shores. -/
theorem dirichlet (A : Surface μ J w H) (u : W) :
    Integrable (fun x => w x * ‖A.grad u x‖^2) μ ∧
    (∫ x, w x * ‖A.grad u x‖^2 ∂μ) = ‖u‖^2 := by
  simpa only [real_inner_smul_left, real_inner_self_eq_norm_sq] using
    And.intro (A.dir_int u u) (A.dir u u)

private theorem surface_memLp (A : Surface μ J w H) (x : F) : MemLp (A.val x) 2 μ :=
  (memLp_two_iff_integrable_sq (A.val_int x).aestronglyMeasurable).mpr (load_mass A x).1

theorem trace_eq (A : Surface μ J w H) {x y : F} (he : A.val x =ᵐ[μ] A.val y) :
    x = y := by
  apply ext_inner_left ℝ
  intro z
  rw [← A.pair, ← A.pair]
  apply integral_congr_ae
  filter_upwards [he] with t ht
  rw [ht]

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {I : U →L[ℝ] F} {h : X → ℝ} {P : Set (Probe X H)} {c : ℝ}

/-- Integrating a comparison of weights first proves membership in the
second form domain, then bounds the norm of the same function there. -/
theorem transfer (A : Surface μ J w H) (B : Surface μ I h H)
    (same : ∀ x, A.val x =ᵐ[μ] B.val x) (rep : Represents A P) (full : Realizes B P)
    (meas : Measurable h) (order : ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ c * w x) (u : W) :
    ∃ v, I v = J u ∧ B.grad v =ᵐ[μ] A.grad u ∧ ‖v‖^2 ≤ c * ‖u‖^2 := by
  obtain ⟨hi, he⟩ := dirichlet A u
  have major : ∀ᵐ x ∂μ, ‖h x * ‖A.grad u x‖^2‖ ≤ c * (w x * ‖A.grad u x‖^2) := by
    filter_upwards [order] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg hx.1 (sq_nonneg _)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)
  have ht : Integrable (fun x => h x * ‖A.grad u x‖^2) μ :=
    (hi.const_mul c).mono' (meas.aestronglyMeasurable.mul ((rep u).meas.norm.pow 2)) major
  obtain ⟨v, hv, hg⟩ := full _ _ (rep u) (surface_memLp A _) (A.val_int _) (A.mean _) ht
  refine ⟨v, trace_eq B (hv.trans (same _)), hg, ?_⟩
  rw [← (dirichlet B v).2, ← he, ← integral_const_mul]
  apply integral_mono_ae (dirichlet B v).1 (hi.const_mul _)
  filter_upwards [hg, major] with x hx hm
  rw [hx]
  exact (le_norm_self _).trans hm

variable [CompleteSpace F] [CompleteSpace U] [CompleteSpace W]

/-- Quantitative horizontal comparison at the shallow wave number.
No positive lower bound on the depth enters the argument. -/
theorem horizontal {δ b s t : ℝ} {r : ℕ} (hδ : 0 < δ) (hs : 0 < s) (ht : 0 < t)
    (A : Surface μ J (fun x => weight (√δ)⁻¹ (h x)) H) (B : Surface μ I h H)
    (same : ∀ x, A.val x =ᵐ[μ] B.val x) (rep : Represents A P) (full : Realizes B P)
    (meas : Measurable h) (depth : ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ δ*b)
    (hj : Level (energy J) r (1/s)) (hi : Level (energy I) r (1/t)) :
    1/s ≤ (1 + δ*b^2) * (1/t) := by
  apply horizontalComparison hs ht (by positivity) hj hi
  intro u
  obtain ⟨v, hv, _, hv'⟩ := transfer (c := 1 + δ*b^2) A B same rep full meas
    (depth.mono fun _ hx => ⟨hx.1, shallowWeight hδ hx.1 hx.2⟩) u
  exact ⟨v, hv, hv'⟩

end Horizontal

section Scaling

variable {X F U H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure X} {I : U →L[ℝ] F} {h : X → ℝ} {P : Set (Probe X H)} {δ : ℝ}

/-- Use the original energy coordinates for the scaled form. A coordinate
`u` now represents the function previously represented by `u / √δ`. -/
def scaledTrace (δ : ℝ) (I : U →L[ℝ] F) := (√δ)⁻¹ • I

theorem scaled_apply (δ : ℝ) (I : U →L[ℝ] F) (u : U) :
    scaledTrace δ I u = I ((√δ)⁻¹ • u) := by simp [scaledTrace]

/-- Exact reparametrization at depth `δ h`. -/
def scaled (hδ : 0 < δ) (B : Surface μ I h H) :
    Surface μ (scaledTrace δ I) (fun x => δ * h x) H where
  val := B.val
  grad u := B.grad ((√δ)⁻¹ • u)
  val_int := B.val_int
  mean := B.mean
  pair_int := B.pair_int
  pair := B.pair
  dir_int u v := by
    simp only [mul_smul, real_inner_smul_left]
    simpa only [real_inner_smul_left] using
      (B.dir_int ((√δ)⁻¹ • u) ((√δ)⁻¹ • v)).const_mul δ
  dir u v := by
    have he := B.dir ((√δ)⁻¹ • u) ((√δ)⁻¹ • v)
    simp only [mul_smul, real_inner_smul_left, real_inner_smul_right] at he ⊢
    rw [integral_const_mul, he]
    have hr := Real.sqrt_pos.mpr hδ
    field_simp
    rw [Real.sq_sqrt hδ.le]

theorem scaled_rep (hδ : 0 < δ) (B : Surface μ I h H) (rep : Represents B P) :
    Represents (scaled hδ B) P := by
  intro u
  rw [scaled_apply]
  exact rep _

theorem scaled_full (hδ : 0 < δ) (B : Surface μ I h H) (full : Realizes B P) :
    Realizes (scaled hδ B) P := by
  intro f g hg hf hi' hz he
  have hi : Integrable (fun x => h x * ‖g x‖^2) μ := by
    simpa only [mul_assoc, inv_mul_cancel_left₀ hδ.ne'] using he.const_mul δ⁻¹
  obtain ⟨v, hv, hd⟩ := full f g hg hf hi' hz hi
  refine ⟨√δ • v, ?_⟩
  simp only [scaled_apply, scaled, inv_smul_smul₀ (Real.sqrt_pos.mpr hδ).ne']
  exact ⟨hv, hd⟩

variable [CompleteSpace U] [CompleteSpace F]

theorem scaled_energy (hδ : 0 < δ) (I : U →L[ℝ] F) (x : F) :
    energy (scaledTrace δ I) x = δ⁻¹ * energy I x := by
  simp [scaledTrace, energy, norm_smul, mul_pow, inv_pow, Real.sq_sqrt hδ.le]

/-- Transfer the reference level to the family. No optimizer or scaled
spectral identification is needed. -/
theorem scaled_level (hδ : 0 < δ) {r : ℕ} {m : ℝ} (hi : Level (energy I) r (1/m)) :
    Level (energy (scaledTrace δ I)) r (1/(δ*m)) := by
  rw [one_div, mul_inv, ← one_div m]
  constructor
  · rintro b ⟨L, hf, hr, hb⟩
    apply (inv_mul_le_iff₀ hδ).mpr
    apply hi.1
    refine ⟨L, hf, hr, fun x hx => ?_⟩
    have hu := hb x hx
    rw [scaled_energy hδ] at hu
    rw [mul_assoc]
    exact (inv_mul_le_iff₀ hδ).mp hu
  · intro b hb
    apply (le_inv_mul_iff₀ hδ).mpr
    apply hi.2
    rintro t ⟨L, hf, hr, ht⟩
    apply (le_inv_mul_iff₀ hδ).mp
    apply hb
    refine ⟨L, hf, hr, fun x hx => ?_⟩
    rw [scaled_energy hδ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ht x hx) (inv_pos.mpr hδ).le

end Scaling

section Columns

variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X} {h : X → ℝ}

omit [InnerProductSpace ℝ E] in
theorem vertical_measurable (mh : Measurable h) {f : X → E}
    (mf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (vertical h f) (μ.prod volume) := by
  let C := {p : X × ℝ | 0 < p.2 ∧ p.2 ≤ h p.1}
  have mc : MeasurableSet C := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (mh.comp measurable_fst))
  have he : vertical h f = C.indicator (fun p => f p.1) := by
    funext p
    by_cases hy : p.2 ∈ Ioc 0 (h p.1)
    · have hp : p ∈ C := hy
      simp [vertical, Lift.extend, hy, hp]
    · have hp : p ∉ C := hy
      simp [vertical, Lift.extend, hy, hp]
  rw [he]
  exact mf.comp_fst.indicator mc

variable [SFinite μ]

/-- Construct the L² element and compute its norm by Fubini. -/
theorem vertical_field (mh : Measurable h) (hh : ∀ᵐ x ∂μ, 0 ≤ h x) {f : X → E}
    (mf : AEStronglyMeasurable f μ) (hi : Integrable (fun x => h x * ‖f x‖^2) μ) :
    ∃ U : Bulk μ E, ⇑U =ᵐ[μ.prod volume] vertical h f ∧
      ‖U‖^2 = ∫ x, h x * ‖f x‖^2 ∂μ := by
  have hu : MemLp (vertical h f) 2 (μ.prod volume) := by
    apply memLp_extend (vertical_measurable mh mf) _ hh
    · simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hi
    · exact Eventually.of_forall fun _ => intervalIntegrable_const
  refine ⟨hu.toLp _, hu.coeFn_toLp, ?_⟩
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
    bulk_norm (q := fun x _ => f x) hu.coeFn_toLp hh

/-- Pair a column with an arbitrary L² test, retaining the physical interval. -/
theorem vertical_pair (hh : ∀ᵐ x ∂μ, 0 ≤ h x) {f : X → E} {U : Bulk μ E}
    (hu : ⇑U =ᵐ[μ.prod volume] vertical h f) (Y : Bulk μ E) :
    ⟪U, Y⟫_ℝ = ∫ x, (∫ y in (0:ℝ)..h x, ⟪f x, Y (x,y)⟫_ℝ) ∂μ := by
  rw [L2.inner_def, integral_prod _ (L2.integrable_inner (𝕜 := ℝ) U Y)]
  apply integral_congr_ae
  filter_upwards [hh, Measure.ae_ae_of_ae_prod hu] with x hx hu'
  rw [intervalIntegral.integral_of_le hx, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [hu'] with y hy
  rw [hy]
  by_cases ht : y ∈ Ioc 0 (h x) <;> simp [vertical, Lift.extend, ht]

end Columns

section Fields

variable {X F U H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure X} [SFinite μ] {I : U →L[ℝ] F} {h : X → ℝ}

/-- Volume L² estimate in (2.1). -/
theorem vertical_value (B : Surface μ I h H) {b : ℝ} (mh : Measurable h)
    (depth : ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ b) (x : F) :
    ∃ U : Bulk μ ℝ, ⇑U =ᵐ[μ.prod volume] vertical h (B.val x) ∧
      ‖U‖^2 ≤ b * ‖x‖^2 := by
  obtain ⟨hi, he⟩ := load_mass B x
  have major : ∀ᵐ z ∂μ, ‖h z * ‖B.val x z‖^2‖ ≤ b * (B.val x z)^2 := by
    filter_upwards [depth] with z hz
    rw [Real.norm_of_nonneg (mul_nonneg hz.1 (sq_nonneg _)), Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right hz.2 (sq_nonneg _)
  have hm := (B.val_int x).aestronglyMeasurable
  have hv : Integrable (fun z => h z * ‖B.val x z‖^2) μ :=
    (hi.const_mul b).mono' (mh.aestronglyMeasurable.mul (hm.norm.pow 2)) major
  obtain ⟨Y, hy, hn⟩ := vertical_field mh (depth.mono fun _ ht => ht.1) hm hv
  refine ⟨Y, hy, ?_⟩
  rw [hn, ← he, ← integral_const_mul]
  exact integral_mono_ae hv (hi.const_mul b) (major.mono fun _ ht => (le_norm_self _).trans ht)

omit [InnerProductSpace ℝ H] in
theorem flat_norm (g : H) : ‖flat g‖^2 = ‖g‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [flat]

/-- Dirichlet identity in (2.1), before identifying the weak derivative. -/
theorem vertical_gradient (B : Surface μ I h H) (mh : Measurable h)
    (hh : ∀ᵐ x ∂μ, 0 ≤ h x) (u : U) (mg : AEStronglyMeasurable (B.grad u) μ) :
    ∃ G : Bulk μ (Lift.Vector H),
      ⇑G =ᵐ[μ.prod volume] vertical h (fun x => flat (B.grad u x)) ∧ ‖G‖^2 = ‖u‖^2 := by
  have hm : AEStronglyMeasurable (fun x => flat (B.grad u x)) μ :=
    (WithLp.prod_continuous_toLp 2 H ℝ).comp_aestronglyMeasurable
      (mg.prodMk aestronglyMeasurable_const)
  obtain ⟨hi, he⟩ := dirichlet B u
  obtain ⟨G, hg, hn⟩ := vertical_field mh hh hm (by simpa only [flat_norm] using hi)
  exact ⟨G, hg, by simpa only [flat_norm, he] using hn⟩

end Fields

section Weak

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {μ : Measure X} {h : X → ℝ}

omit [InnerProductSpace ℝ H] in
/-- Square integrability of the volume probe gives integrability of
its horizontal component along almost every finite column. -/
theorem probe_integrable (p : BulkProbe μ H) (h : X → ℝ) :
    ∀ᵐ x ∂μ, IntervalIntegrable (fun y => (p.field (x,y)).ofLp.1) volume 0 (h x) := by
  have hp := Lp.memLp p.field
  have hi := (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp
  have hm := (WithLp.prod_continuous_ofLp 2 H ℝ).fst.comp_aestronglyMeasurable
    hp.aestronglyMeasurable
  filter_upwards [hm.prodMk_left, ((integrable_prod_iff hi.aestronglyMeasurable).mp hi).1]
    with x hx hg
  have part (a b : ℝ) :
      IntegrableOn (fun y => (p.field (x,y)).ofLp.1) (Ioc a b) volume := by
    have major : IntegrableOn (fun y => 1 + ‖p.field (x,y)‖^2) (Ioc a b) volume :=
      (integrableOn_const measure_Ioc_lt_top.ne).add hg.integrableOn
    apply Integrable.mono' major hx.restrict
    filter_upwards with y
    rw [WithLp.prod_norm_sq_eq_of_L2]
    let v := (p.field (x,y)).ofLp
    change ‖v.1‖ ≤ 1 + (‖v.1‖^2 + ‖v.2‖^2)
    nlinarith [sq_nonneg (‖v.1‖ - 1), sq_nonneg ‖v.2‖]
  exact ⟨part _ _, part _ _⟩

variable [SFinite μ] [CompleteSpace H] {P : Set (Probe X H)} {Q : Set (BulkProbe μ H)}

/-- Green's identity for the actual L² extensions. Fubini reduces the
horizontal part to the surface weak derivative and the divergence term
to its negative plus the free-surface integral. -/
theorem vertical_parts (hh : ∀ᵐ x ∂μ, 0 ≤ h x) (compat : Compatible h P Q)
    {f : X → ℝ} {g : X → H} (hf : MemLp f 2 μ) (hg : WeakGradient μ P f g)
    {Y : Bulk μ ℝ} {G : Bulk μ (Lift.Vector H)}
    (hy : ⇑Y =ᵐ[μ.prod volume] vertical h f)
    (hG : ⇑G =ᵐ[μ.prod volume] vertical h (fun x => flat (g x)))
    (p : BulkProbe μ H) (hp : p ∈ Q) :
    ⟪G, p.field⟫_ℝ + ⟪Y, p.div⟫_ℝ = ∫ x, f x * p.top x ∂μ := by
  obtain ⟨hd, _, he⟩ := hg.parts _ (compat p hp)
  have ht : Integrable (fun x => f x * p.top x) μ := hf.integrable_mul (Lp.memLp p.top)
  have h₁ : ⟪G, p.field⟫_ℝ = ∫ x, ⟪g x, (collapse h p).field x⟫_ℝ ∂μ := by
    rw [vertical_pair hh hG]
    apply integral_congr_ae
    filter_upwards [probe_integrable p h] with x hx
    simp only [flat, collapse]
    simpa using (innerSL ℝ (g x)).intervalIntegral_comp_comm hx
  have h₂ : ⟪Y, p.div⟫_ℝ = (∫ x, f x * (collapse h p).div x ∂μ) +
      ∫ x, f x * p.top x ∂μ := by
    rw [vertical_pair hh hy, ← integral_add hd ht]
    apply integral_congr_ae
    filter_upwards with x
    simp only [collapse, Real.inner_apply, intervalIntegral.integral_const_mul]
    ring
  rw [h₁, h₂, he, ← add_assoc, add_neg_cancel, zero_add]

end Weak

section Primal

variable {X H F U V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {μ : Measure X} {I : U →L[ℝ] F} {h : X → ℝ} {b : ℝ}
  {P : Set (Probe X H)} {Q : Set (BulkProbe μ H)}
  {T : V →L[ℝ] F} {D : V →ₗᵢ[ℝ] Bulk μ (Lift.Vector H)} {value : V → Bulk μ ℝ}

variable [SFinite μ] [CompleteSpace H]

/-- Vertical extension in the volume space. Both the trace and the exact
energy follow from the representative identities. -/
theorem extension (B : Surface μ I h H) (rep : Represents B P) (mh : Measurable h)
    (depth : ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ b) (compat : Compatible h P Q)
    (domain : VolumeDomain h Q B.val T D value) (u : U) :
    ∃ v, T v = I u ∧ ‖v‖^2 = ‖u‖^2 ∧ ‖value v‖^2 ≤ b * ‖I u‖^2 ∧
      ⇑(value v) =ᵐ[μ.prod volume] vertical h (B.val (I u)) ∧
      ⇑(D v) =ᵐ[μ.prod volume] vertical h (fun x => flat (B.grad u x)) := by
  have hh := depth.mono fun _ hx => hx.1
  have hf := surface_memLp B (I u)
  obtain ⟨Y, hy, hn⟩ := vertical_value B mh depth (I u)
  obtain ⟨G, hg, he⟩ := vertical_gradient B mh hh u (rep u).meas
  obtain ⟨v, hv, hd, ht⟩ := domain Y G _ ⟨_, hy⟩ ⟨_, hg⟩ hf (B.val_int _) (B.mean _)
    (vertical_parts hh compat hf (rep u) hy hg)
  refine ⟨v, trace_eq B ht, ?_⟩
  rw [← D.norm_map v, hd, hv]
  exact ⟨he, hn, hy, hg⟩

/-- Integration in the columns identifies the cross terms as well.
This constructs a *linear isometry* from the pointwise extensions. -/
theorem vertical_isometry (B : Surface μ I h H) (rep : Represents B P) (mh : Measurable h)
    (depth : ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ b) (compat : Compatible h P Q)
    (domain : VolumeDomain h Q B.val T D value) :
    ∃ E : U →ₗᵢ[ℝ] V, T ∘L E.toContinuousLinearMap = I ∧
      ∀ u, ⇑(value (E u)) =ᵐ[μ.prod volume] vertical h (B.val (I u)) ∧
        ⇑(D (E u)) =ᵐ[μ.prod volume] vertical h (fun x => flat (B.grad u x)) := by
  choose e ht hn _ hv hg using extension B rep mh depth compat domain
  have pair (u v : U) : ⟪e u, e v⟫_ℝ = ⟪u, v⟫_ℝ := by
    rw [← D.inner_map_map, bulk_inner (q := fun x _ => flat (B.grad u x))
      (v := fun x _ => flat (B.grad v x)) (hg u) (hg v) (depth.mono fun _ hx => hx.1),
      ← B.dir]
    simp [flat, intervalIntegral.integral_const, real_inner_smul_left]
  let L : U →ₗ[ℝ] V :=
    { toFun := e
      map_add' := by
        intro u v
        apply sub_eq_zero.mp
        rw [← inner_self_eq_zero (𝕜 := ℝ)]
        have hz (z : U) : ⟪e (u + v) - (e u + e v), e z⟫_ℝ = 0 := by
          rw [inner_sub_left, inner_add_left, pair, pair, pair, inner_add_left, sub_self]
        rw [inner_sub_right, inner_add_right, hz, hz, hz, add_zero, sub_zero]
      map_smul' := by
        intro c u
        change e (c • u) = c • e u
        apply sub_eq_zero.mp
        rw [← inner_self_eq_zero (𝕜 := ℝ)]
        have hz (z : U) : ⟪e (c • u) - c • e u, e z⟫_ℝ = 0 := by
          rw [inner_sub_left, real_inner_smul_left, pair, pair, real_inner_smul_left, sub_self]
        rw [inner_sub_right, real_inner_smul_right, hz, hz, mul_zero, sub_zero] }
  have norm (u : U) : ‖L u‖ = ‖u‖ := by
    exact (sq_eq_sq₀ (norm_nonneg (e u)) (norm_nonneg u)).mp (hn u)
  refine ⟨⟨L, norm⟩, ?_, fun u => ⟨hv u, hg u⟩⟩
  exact ContinuousLinearMap.ext ht

variable [CompleteSpace U] [CompleteSpace F] [CompleteSpace V]

/-- Law 2 (2.1), with a bounded nonnegative depth and no slope hypothesis. -/
theorem primal (B : Surface μ I h H) (rep : Represents B P) (mh : Measurable h)
    (depth : ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ b) (compat : Compatible h P Q)
    (domain : VolumeDomain h Q B.val T D value)
    {r : ℕ} {l t : ℝ} (hl : 0 < l) (ht : 0 < t)
    (vol : Level (energy T) r (1/l)) (sw : Level (energy I) r (1/t)) :
    l ≤ t := by
  apply Thomson.primal hl ht vol sw
  intro u
  obtain ⟨v, hv, he, _⟩ := extension B rep mh depth compat domain u
  exact ⟨v, hv, he.le⟩

omit [CompleteSpace H] in
/-- A second route to (2.1) when the column identities are known on a
dense set of horizontal tests. This needs neither a choice of extension
on the completed space nor a weak-domain characterization. -/
theorem primal_of_dense_columns (B : Surface μ I h H) (hh : ∀ᵐ x ∂μ, 0 ≤ h x)
    {core : Set U} (dense : Dense core)
    (columns : ∀ u ∈ core, ∃ v, B.val (T v) =ᵐ[μ] B.val (I u) ∧
      ⇑(D v) =ᵐ[μ.prod volume] vertical h (fun x => flat (B.grad u x)))
    {r : ℕ} {l t : ℝ} (hl : 0 < l) (ht : 0 < t)
    (vol : Level (energy T) r (1/l)) (sw : Level (energy I) r (1/t)) :
    l ≤ t := by
  apply (one_div_le_one_div ht hl).mp
  apply sw.mono vol
  intro x
  have closed : IsClosed {u : U | 2 * ⟪x, I u⟫_ℝ - ‖u‖^2 ≤ energy T x} :=
    isClosed_le (by fun_prop) continuous_const
  have estimate : 2 * ⟪x, I ((I†) x)⟫_ℝ - ‖(I†) x‖^2 ≤ energy T x := by
    apply closure_minimal _ closed (dense _)
    intro u hu
    obtain ⟨v, hv, hg⟩ := columns u hu
    have he : ‖v‖^2 = ‖u‖^2 := by
      rw [← D.norm_map v, bulk_norm (q := fun z _ => flat (B.grad u z)) hg hh]
      simp only [flat_norm, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        (dirichlet B u).2]
    have hn := sq_nonneg ‖(T†) x - v‖
    rw [norm_sub_sq_real, ContinuousLinearMap.adjoint_inner_left, trace_eq B hv, he] at hn
    change 2 * ⟪x, I u⟫_ℝ - ‖u‖^2 ≤ ‖(T†) x‖^2
    linarith
  rw [← energy_eq] at estimate
  unfold energy at estimate ⊢
  linarith

omit [CompleteSpace V] in
/-- Compact trace on the volume gives compactness of both the shallow
embedding and the shallow inverse, and a Poincaré bound with trace constant. -/
theorem compact (B : Surface μ I h H) (rep : Represents B P) (mh : Measurable h)
    (depth : ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ b) (compat : Compatible h P Q)
    (domain : VolumeDomain h Q B.val T D value) (ht : IsCompactOperator T) :
    IsCompactOperator I ∧ IsCompactOperator (I ∘L I†) ∧
      ∀ u, ‖I u‖ ≤ ‖T‖ * ‖u‖ := by
  obtain ⟨E, he, _⟩ := vertical_isometry B rep mh depth compat domain
  have hc := compactInverse T E.toContinuousLinearMap ht
  rw [he] at hc
  refine ⟨hc.1, hc.2.1, fun u => ?_⟩
  rw [← he]
  simpa using T.le_opNorm (E u)

end Primal

section Enclosure

variable {X H F U V W : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {μ : Measure X} {I : U →L[ℝ] F} {J : W →L[ℝ] F} {h : X → ℝ} {slope : X → H}
  {P : Set (Probe X H)} {Q : Set (BulkProbe μ H)}
  {T : V →L[ℝ] F} {D : V →ₗᵢ[ℝ] Bulk μ (Lift.Vector H)} {value : V → Bulk μ ℝ}
  {smooth : Set V} {r : ℕ} {a b S k δ m l s : ℝ}

private theorem measurable_weight (k : ℝ) (mh : Measurable h) :
    Measurable (fun x => weight k (h x)) := by
  simp only [weight, tanh_eq_sinh_div_cosh]
  fun_prop

/-- The matched solve has weight ratio one. -/
theorem matched_geometry (hk : 0 < k) (A : Surface μ J (fun x => weight k (h x)) H)
    (rep : Represents A P) (mh : Measurable h) (ms : AEStronglyMeasurable slope μ)
    (bounds : ∀ᵐ x ∂μ, 0 < h x ∧ h x ∈ Icc a b ∧ ‖slope x‖ ≤ S) :
    Geometry A h slope k a b S 1 := by
  refine ⟨mh, ms, (measurable_weight k mh).aestronglyMeasurable, fun u => (rep u).meas, ?_⟩
  filter_upwards [bounds] with x hx
  exact ⟨hx.1, hx.2.1, hx.2.2, weight_pos hk hx.1, by rw [one_mul]⟩

variable [SFinite μ] [CompleteSpace H] [CompleteSpace F] [CompleteSpace U]
  [CompleteSpace V] [CompleteSpace W]

/-- Law 2 (2.3), with the three variational levels supplied at the given
depth. The two upper comparisons and the complementary lower bound are
all derived. The latter uses the field construction in `Lift.enclosure`. -/
theorem shallow (hδ : 0 < δ) (h₁ : δ ≤ 1) (hb : 0 ≤ b)
    (ha : 0 ≤ a) (hab : a ≤ δ*b) (hm : 0 < m) (hl : 0 < l)
    (A : Surface μ J (fun x => weight (√δ)⁻¹ (h x)) H) (B : Surface μ I h H)
    (same : ∀ x, A.val x =ᵐ[μ] B.val x)
    (ra : Represents A P) (rb : Represents B P) (full : Realizes B P)
    (mh : Measurable h) (ms : AEStronglyMeasurable slope μ)
    (bounds : ∀ᵐ x ∂μ, 0 < h x ∧ h x ∈ Icc a (δ*b) ∧ ‖slope x‖ ≤ δ*S)
    (compat : Compatible h P Q) (domain : VolumeDomain h Q B.val T D value)
    (dense : Dense smooth) (tests : Tests A (hyperbolic (√δ)⁻¹) h slope T D smooth)
    (vol : Level (energy T) r (1/l)) (sw : Level (energy I) r (1/(δ*m)))
    (hs : 0 < s) (matched : Level (energy J) r (1/s)) :
    1 - shallowConstant b S m * δ ≤ l / (δ*m) ∧ l / (δ*m) ≤ 1 := by
  have depth := bounds.mono fun _ hx => And.intro hx.1.le hx.2.1.2
  have upper := primal B rb mh depth compat domain hl (mul_pos hδ hm) vol sw
  have compare := horizontal hδ hs (mul_pos hδ hm) A B same ra full mh depth matched sw
  have hk := inv_pos.mpr (Real.sqrt_pos.mpr hδ)
  have geo := matched_geometry hk A ra mh ms bounds
  have lower := Lift.enclosure A geo hk ha hab zero_lt_one dense tests hl hs vol matched
  exact Thomson.shallow hδ h₁ hb ha hab hm hl hs upper compare lower

omit [CompleteSpace V] [CompleteSpace H] [SFinite μ] in
/-- A comparison with a positive reference level gives a positive level
for any bounded trace dominating the reference inverse form. -/
theorem level_of_majorant {t : ℝ} (ht : 0 < t) (sw : Level (energy I) r (1/t))
    (le : ∀ x, energy I x ≤ energy J x) :
    0 < variational r J ∧ variational r J ≤ t ∧
      Level (energy J) r (1 / variational r J) := by
  have lower : 1/t ∈ lowerBounds (Thomson.bounds (energy J) r) := by
    rintro c ⟨L, hf, hr, hc⟩
    exact sw.1 ⟨L, hf, hr, fun x hx => (le x).trans (hc x hx)⟩
  have ne : (Thomson.bounds (energy I) r).Nonempty := by
    by_contra h'
    exact (lt_add_one (1/t)).not_ge (sw.2 fun z hz => (h' ⟨z, hz⟩).elim)
  obtain ⟨_, L, hf, hr, _⟩ := ne
  have upper : ‖(J†)‖^2 ∈ Thomson.bounds (energy J) r := by
    refine ⟨L, hf, hr, fun x _ => ?_⟩
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((J†).le_opNorm x) _
  let d := sInf (Thomson.bounds (energy J) r)
  have hj : Level (energy J) r d := isGLB_csInf ⟨_, upper⟩ ⟨_, lower⟩
  have hd : 0 < d := (one_div_pos.mpr ht).trans_le (hj.2 lower)
  change 0 < 1/d ∧ 1/d ≤ t ∧ Level (energy J) r (1/(1/d))
  refine ⟨one_div_pos.mpr hd, ?_, by rwa [one_div_one_div]⟩
  simpa only [one_div_one_div] using (one_div_le_one_div_of_le (one_div_pos.mpr ht) (hj.2 lower))

/-- At every index of a positive shallow level the volume variational
level exists as well. -/
theorem volume_level {t : ℝ} (B : Surface μ I h H) (rep : Represents B P)
    (mh : Measurable h) (depth : ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ b)
    (compat : Compatible h P Q) (domain : VolumeDomain h Q B.val T D value)
    (ht : 0 < t) (sw : Level (energy I) r (1/t)) :
    0 < variational r T ∧ variational r T ≤ t ∧
      Level (energy T) r (1 / variational r T) := by
  apply level_of_majorant ht sw
  intro x
  rw [← one_mul (energy T x)]
  apply trial zero_lt_one _ x
  intro u
  obtain ⟨v, hv, he, _⟩ := extension B rep mh depth compat domain u
  exact ⟨v, hv, by rw [one_mul, he]⟩

omit [CompleteSpace V] [CompleteSpace H] [SFinite μ] in
/-- In the other direction the matched weight is at most the depth.
Hence the matched inverse has a positive finite level whenever the
shallow inverse does. This needs no spectral input for the matched solve. -/
theorem matched_level {t : ℝ} (hk : 0 < k) (ht : 0 < t)
    (A : Surface μ J (fun x => weight k (h x)) H) (B : Surface μ I h H)
    (same : ∀ x, A.val x =ᵐ[μ] B.val x) (rb : Represents B P) (full : Realizes A P)
    (mh : Measurable h) (depth : ∀ᵐ x ∂μ, 0 < h x)
    (sw : Level (energy I) r (1/t)) :
    ∃ s, 0 < s ∧ s ≤ t ∧ Level (energy J) r (1/s) := by
  have order : ∀ᵐ x ∂μ, 0 ≤ weight k (h x) ∧ weight k (h x) ≤ 1 * h x := by
    filter_upwards [depth] with x hx
    rw [one_mul]
    exact ⟨(weight_pos hk hx).le, (weight_bounds hk hx.le le_rfl).1⟩
  have le (x : F) : energy I x ≤ energy J x := by
    rw [← one_mul (energy J x)]
    apply trial zero_lt_one _ x
    intro u
    obtain ⟨v, hv, _, hn⟩ := transfer B A (fun y => (same y).symm) rb full
      (measurable_weight k mh) order u
    exact ⟨v, hv, hn⟩
  exact ⟨variational r J, level_of_majorant ht sw le⟩

/-- The paper's family `hδ = δ h₀`, with reference depth ceiling `b` and
slope bound `S`. Only the volume level at δ and the fixed reference
shallow level enter. The lower depth bound can be zero. -/
theorem shallow_family (hδ : 0 < δ) (h₁ : δ ≤ 1) (hb : 0 ≤ b)
    (ha : 0 ≤ a) (hab : a ≤ b) (hm : 0 < m) (hl : 0 < l)
    (A : Surface μ J (fun x => weight (√δ)⁻¹ (δ * h x)) H) (B : Surface μ I h H)
    (same : ∀ x, A.val x =ᵐ[μ] B.val x)
    (ra : Represents A P) (rb : Represents B P) (fa : Realizes A P) (fb : Realizes B P)
    (mh : Measurable h) (ms : AEStronglyMeasurable slope μ)
    (bounds : ∀ᵐ x ∂μ, 0 < h x ∧ h x ∈ Icc a b ∧ ‖slope x‖ ≤ S)
    (compat : Compatible (fun x => δ * h x) P Q)
    (domain : VolumeDomain (fun x => δ * h x) Q B.val T D value)
    (dense : Dense smooth) (tests : Tests A (hyperbolic (√δ)⁻¹) (fun x => δ * h x)
      (fun x => δ • slope x) T D smooth)
    (vol : Level (energy T) r (1/l)) (base : Level (energy I) r (1/m)) :
    1 - shallowConstant b S m * δ ≤ l / (δ*m) ∧ l / (δ*m) ≤ 1 := by
  have sw := scaled_level hδ base
  have mh' : Measurable (fun x => δ * h x) := measurable_const.mul mh
  have ms' : AEStronglyMeasurable (fun x => δ • slope x) μ :=
    aestronglyMeasurable_const.smul ms
  have bounds' : ∀ᵐ x ∂μ, 0 < δ * h x ∧ δ * h x ∈ Icc (δ*a) (δ*b) ∧
      ‖δ • slope x‖ ≤ δ*S := by
    filter_upwards [bounds] with x hx
    rw [norm_smul, Real.norm_of_nonneg hδ.le]
    exact ⟨mul_pos hδ hx.1, ⟨mul_le_mul_of_nonneg_left hx.2.1.1 hδ.le,
      mul_le_mul_of_nonneg_left hx.2.1.2 hδ.le⟩, mul_le_mul_of_nonneg_left hx.2.2 hδ.le⟩
  have hk := inv_pos.mpr (Real.sqrt_pos.mpr hδ)
  have rb' := scaled_rep hδ B rb
  obtain ⟨s, hs, _, hj⟩ := matched_level hk (mul_pos hδ hm) A (scaled hδ B) same rb' fa
    mh' (bounds'.mono fun _ hx => hx.1) sw
  exact shallow hδ h₁ hb (mul_nonneg hδ.le ha) (mul_le_mul_of_nonneg_left hab hδ.le)
    hm hl A (scaled hδ B) same ra rb' (scaled_full hδ B fb) mh' ms' bounds'
    compat domain dense tests vol sw hs hj

end Enclosure

section Limit

open Asymptotics

variable {X H F U : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {μ : Measure X} [SFinite μ] {I : U →L[ℝ] F} {h : X → ℝ} {slope : X → H}
  {P : Set (Probe X H)} {r : ℕ} {b S m : ℝ}
  {V W : ℝ → Type*}
  [∀ δ, NormedAddCommGroup (V δ)] [∀ δ, InnerProductSpace ℝ (V δ)] [∀ δ, CompleteSpace (V δ)]
  [∀ δ, NormedAddCommGroup (W δ)] [∀ δ, InnerProductSpace ℝ (W δ)] [∀ δ, CompleteSpace (W δ)]
  {T : ∀ δ, V δ →L[ℝ] F} {J : ∀ δ, W δ →L[ℝ] F}

/-- Quantitative recovery of a fixed mode as the depth tends to zero.
The volume and matched spaces may vary with δ. The only supplied level
is that of the fixed reference surface. No uniformity in the index is used. -/
theorem shallow_limit (hb : 0 ≤ b) (hm : 0 < m)
    (B : Surface μ I h H) (rb : Represents B P) (fb : Realizes B P)
    (mh : Measurable h) (ms : AEStronglyMeasurable slope μ)
    (bounds : ∀ᵐ x ∂μ, 0 < h x ∧ h x ≤ b ∧ ‖slope x‖ ≤ S)
    (base : Level (energy I) r (1/m))
    (family : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∃ (A : Surface μ (J δ) (fun x => weight (√δ)⁻¹ (δ * h x)) H)
        (Q : Set (BulkProbe μ H)) (D : V δ →ₗᵢ[ℝ] Bulk μ (Lift.Vector H))
        (value : V δ → Bulk μ ℝ) (smooth : Set (V δ)),
      (∀ x, A.val x =ᵐ[μ] B.val x) ∧ Represents A P ∧ Realizes A P ∧
      Compatible (fun x => δ * h x) P Q ∧
      VolumeDomain (fun x => δ * h x) Q B.val (T δ) D value ∧ Dense smooth ∧
      Tests A (hyperbolic (√δ)⁻¹) (fun x => δ * h x) (fun x => δ • slope x) (T δ) D smooth) :
    (fun δ => 1 - variational r (T δ) / (δ*m)) =O[𝓝[>] (0 : ℝ)] (fun δ => δ) ∧
    Tendsto (fun δ => variational r (T δ) / (δ*m)) (𝓝[>] 0) (𝓝 1) ∧
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < variational r (T δ) ∧
      Level (energy (T δ)) r (1 / variational r (T δ)) ∧
      1 - shallowConstant b S m * δ ≤ variational r (T δ) / (δ*m) ∧
      variational r (T δ) / (δ*m) ≤ 1 := by
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have est : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < variational r (T δ) ∧
      Level (energy (T δ)) r (1 / variational r (T δ)) ∧
      1 - shallowConstant b S m * δ ≤ variational r (T δ) / (δ*m) ∧
      variational r (T δ) / (δ*m) ≤ 1 := by
    filter_upwards [family, hpos, (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds]
      with δ hfamily hδ h₁
    obtain ⟨A, Q, D, value, smooth, same, ra, fa, compat, domain, dense, tests⟩ := hfamily
    have depth : ∀ᵐ x ∂μ, 0 ≤ δ * h x ∧ δ * h x ≤ δ * b :=
      bounds.mono fun _ hx => ⟨(mul_pos hδ hx.1).le, mul_le_mul_of_nonneg_left hx.2.1 hδ.le⟩
    obtain ⟨hl, _, vol⟩ := volume_level (scaled hδ B) (scaled_rep hδ B rb)
      (measurable_const.mul mh) depth compat domain (mul_pos hδ hm) (scaled_level hδ base)
    refine ⟨hl, vol, shallow_family hδ h₁.le hb le_rfl hb hm hl A B same ra rb fa fb mh ms
      ?_ compat domain dense tests vol base⟩
    exact bounds.mono fun _ hx => ⟨hx.1, ⟨hx.1.le, hx.2.1⟩, hx.2.2⟩
  refine ⟨isBigO_iff.mpr ⟨shallowConstant b S m, ?_⟩, ?_, est⟩
  · filter_upwards [hpos, est] with δ hδ he
    rw [Real.norm_of_nonneg (sub_nonneg.mpr he.2.2.2), Real.norm_of_nonneg hδ.le]
    linarith only [he.2.2.1]
  · have hc : Continuous (fun δ : ℝ => 1 - shallowConstant b S m * δ) := by fun_prop
    have lim : Tendsto (fun δ => 1 - shallowConstant b S m * δ) (𝓝[>] 0) (𝓝 1) := by
      simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    exact lim.squeeze' tendsto_const_nhds (est.mono fun _ he => he.2.2.1)
      (est.mono fun _ he => he.2.2.2)

end Limit

end Sloshing.Shallow
