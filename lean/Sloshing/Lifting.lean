-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Master
public import Sloshing.Geometry

public import Sloshing.Definitions

@[expose] public section

noncomputable section
namespace Sloshing.Lifting

open ContinuousLinearMap Filter Topology MeasureTheory Master
open scoped InnerProductSpace NNReal

/-!
## From the submerged cutoff to the normalized pencil

The ambient slit space carries the Dirichlet norm. Its surface trace is
`T`, its full jump is `J`, and the jump on impulsive fields is
`J.domRestrict T.ker`. The trial need only glue and have the right trace.
Neither an unbaffled minimizer nor a jump right inverse is needed.
-/

section Poincare

variable {𝕜 V P G : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  (value : V →ₗ[𝕜] P) (grad : V →ₗ[𝕜] G)

/-- Connectedness makes a zero-gradient potential constant. The surface
mean fixes this constant, as expressed by `unique`. -/
theorem poincare (h : Rellich value grad)
    (unique : ∀ u, grad u = 0 → value u = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ u, ‖value u‖ ≤ C * ‖grad u‖ := by
  by_contra! hfail
  have bad (n : ℕ) : ∃ u, ‖value u‖ = 1 ∧ ‖grad u‖ ≤ 1 / ((n : ℝ) + 1) := by
    obtain ⟨w, hw⟩ := hfail (n + 1) (by positivity)
    have hp : 0 < ‖value w‖ := lt_of_le_of_lt (by positivity) hw
    refine ⟨(↑(‖value w‖⁻¹) : 𝕜) • w, ?_, ?_⟩
    · rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hp),
        inv_mul_cancel₀ hp.ne']
    · rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hp),
        inv_mul_le_iff₀ hp, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), mul_comm]
      exact hw.le
  choose u hu hg using bad
  have hzero : Tendsto (fun n => grad (u n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hg tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨p, k, hk, hp⟩ := h.compact u (fun n => (hu n).le) (fun n =>
    (hg n).trans (div_le_self zero_le_one (by simp)))
  have hm : (p, (0 : G)) ∈ Set.range (fun w => (value w, grad w)) :=
    h.closed.mem_of_tendsto (hp.prodMk_nhds (hzero.comp hk.tendsto_atTop))
      (Eventually.of_forall fun n => ⟨u (k n), rfl⟩)
  obtain ⟨w, hw⟩ := hm
  obtain ⟨hv, hd⟩ := Prod.mk.inj hw
  have hone : ‖p‖ = 1 := tendsto_nhds_unique hp.norm
    (tendsto_const_nhds.congr fun n => (hu (k n)).symm)
  simp [← hv, unique w hd] at hone

end Poincare

variable {E F H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Normalization

variable (T : E →L[ℂ] F)

private theorem abs_injective (ht : T.range.topologicalClosure = ⊤) :
    Function.Injective (adjoint T).abs := by
  have hk := Submodule.topologicalClosure_eq_top_iff.mp ht
  rw [orthogonal_range] at hk
  exact LinearMap.ker_eq_bot.mp ((ker_abs _).trans hk)

/-- Construct the normalization on the entire surface Hilbert space,
even for a nonclosed trace range. Factor T itself through |T*| using
the representative as its own lift. Taking adjoints then gives a
representative of |T*| v, whose harmonic projection has norm ‖v‖. -/
theorem exists_normalized (ht : T.range.topologicalClosure = ⊤) :
    ∃ N, Normalized T N := by
  have hi := abs_injective T ht
  obtain ⟨V, _, hV⟩ := bounded_coupling T 1 T (fun _ _ h => h) ht
    (show (0 : ℝ) ≤ 1 by exact zero_le_one)
    (fun u => ⟨u, rfl, by rw [one_mul]; exact energy_min T rfl⟩)
  change ∀ u, (adjoint T).abs (V u) = T u at hV
  have hVT : V ∘L adjoint T = (adjoint T).abs := by
    ext v
    apply hi
    rw [comp_apply, hV]
    change _ = ((adjoint T).abs ∘L (adjoint T).abs) v
    rw [abs_comp_abs, adjoint_adjoint, comp_apply]
  have hTV := congrArg adjoint hVT
  rw [adjoint_comp, adjoint_adjoint, (isSelfAdjoint_abs _).adjoint_eq] at hTV
  have he (v : F) : T (adjoint V v) = (adjoint T).abs v :=
    DFunLike.congr_fun hTV v
  refine ⟨harmonic T ∘L adjoint V, ?_, fun v => harmonic_mem T _, ?_⟩
  · intro v
    rw [comp_apply, trace_harmonic, he]
  · intro v
    obtain ⟨y, hy, hn⟩ := sqrt_lift T (adjoint V v)
    have ey := hi (hy.trans (he v))
    rw [ey, energy] at hn
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn.symm

/-- Every slit trace is represented, with the prescribed rigid energy. -/
theorem Normalized.covers {T : E →L[ℂ] F} {N : F →L[ℂ] E}
    (hn : Normalized T N) (u : E) :
    ∃ v : F, N v = Master.harmonic T u ∧ ‖v‖ ^ 2 = energy T u := by
  obtain ⟨v, ht, he⟩ := sqrt_lift T u
  refine ⟨v, ?_, he⟩
  exact ((harmonic_fixed T).mpr (hn.harmonic v)).symm.trans
    ((harmonic_eq_iff T).mpr ((hn.trace v).trans ht))

theorem Normalized.unique {T : E →L[ℂ] F} {N N' : F →L[ℂ] E}
    (hn : Normalized T N) (hn' : Normalized T N') : N = N' := by
  ext v
  have he := (harmonic_eq_iff T).mpr ((hn.trace v).trans (hn'.trace v).symm)
  rwa [(harmonic_fixed T).mpr (hn.harmonic v), (harmonic_fixed T).mpr (hn'.harmonic v)] at he

omit [CompleteSpace F] [CompleteSpace H] in
/-- The norm cost of rigid minus glued is exactly the trial excess,
without assuming stationarity of the glued trial. -/
theorem difference (J : E →L[ℂ] H) {r w : E}
    (hr : r ∈ T.kerᗮ) (ht : T w = T r) (hj : J w = 0) :
    ∃ z : T.ker, (z : E) = r - w ∧ J.domRestrict T.ker z = J r ∧
      ‖w‖ ^ 2 = ‖z‖ ^ 2 + ‖r‖ ^ 2 := by
  have hh : harmonic T w = r :=
    ((harmonic_eq_iff T).mpr ht).trans ((harmonic_fixed T).mpr hr)
  let z : T.ker := ⟨r - w, by
    change T (r - w) = 0
    rw [map_sub, ht, sub_self]⟩
  refine ⟨z, rfl, ?_, ?_⟩
  · change J (r - w) = J r
    rw [map_sub, hj, sub_zero]
  · have hz : (z : E) = -(T.ker.starProjection w) := by
      change r - w = _
      rw [← hh, harmonic_eq]
      abel
    change ‖w‖ ^ 2 = ‖(z : E)‖ ^ 2 + ‖r‖ ^ 2
    rw [hz, norm_neg, ← hh]
    exact (orthogonal_split T w).2.2.2

end Normalization

section Cutoff

variable {X : Type*} [NormedAddCommGroup X] {S B : Set X} {d : ℝ}

/-- B is the free surface, S the slit. A positive separation follows
from compactness of the closed surface and submergence. -/
theorem separation (hc : IsCompact (closure B)) (hb : B.Nonempty)
    (hs : S.Nonempty) (h : Disjoint (closure B) (closure S)) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ B, d ≤ Metric.infDist x S := by
  obtain ⟨p, hp, hm⟩ := hc.exists_isMinOn hb.closure
    (Metric.continuous_infDist_pt (s := S)).continuousOn
  exact ⟨_, (Metric.infDist_pos_iff_notMem_closure hs).mp (Set.disjoint_left.mp h hp),
    fun _ hx => hm (subset_closure hx)⟩

/-- A bounded Lipschitz multiplier with specified values on both sets. -/
theorem cutoff (hd : 0 < d) (hsep : ∀ x ∈ B, d ≤ Metric.infDist x S) :
    ∃ f : X → ℝ, LipschitzWith ⟨1 / d, by positivity⟩ f ∧
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x ∈ B, f x = 1) ∧
      (∀ x ∈ closure S, f x = 0) := by
  have hl : LipschitzWith ⟨1 / d, by positivity⟩ (fun x => Metric.infDist x S / d) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hd, ← Real.dist_eq]
    change _ ≤ 1 / d * dist x y
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      ((Metric.lipschitz_infDist_pt (s := S)).dist_le_mul x y) hd.le
  refine ⟨_, hl.min_const 1, fun _ => ⟨le_min (div_nonneg Metric.infDist_nonneg hd.le)
    zero_le_one, min_le_right _ _⟩, fun x hx => min_eq_right ((one_le_div hd).mpr (hsep x hx)),
    fun x hx => ?_⟩
  simp [Metric.infDist_zero_of_mem_closure hx]

end Cutoff

section Product

variable {𝕜 X G : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace 𝕜 G]

omit [BorelSpace X] in
private theorem product_terms (ι : (X →L[ℝ] ℝ) →ₗᵢ[ℝ] G)
    {d C : ℝ} (hd : 0 < d) {f : X → ℝ}
    (hl : LipschitzWith ⟨1 / d, by positivity⟩ f) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (φ : Lp 𝕜 2 μ) (v A B : Lp G 2 μ) (hp : ‖φ‖ ≤ C * ‖v‖)
    (hA : ∀ᵐ x ∂μ, A x = f x • v x) (hB : ∀ᵐ x ∂μ, B x = φ x • ι (fderiv ℝ f x)) :
    ‖A + B‖ ^ 2 ≤ 2 * (1 + C ^ 2 / d ^ 2) * ‖v‖ ^ 2 := by
  apply submerged_cutoff hd v A B le_rfl
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hA] with x hx
    rw [hx, norm_smul, Real.norm_of_nonneg (hf x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf x).2
  · apply le_trans _ hp
    rw [← Real.norm_of_nonneg hd.le, ← norm_smul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hB, Lp.coeFn_smul d B] with x hx hy
    simp only [hy, Pi.smul_apply, hx, norm_smul, Real.norm_of_nonneg hd.le, ι.norm_map]
    calc
      _ ≤ d * (‖φ x‖ * (1 / d)) := by
        gcongr
        exact norm_fderiv_le_of_lipschitz ℝ hl
      _ = _ := by field_simp

/-- Energy of the product, directly from the a.e. Leibniz rule. The
isometry `ι` includes real covectors into the gradient fiber. For complex
potentials this keeps the Euclidean norm of the complex gradient. -/
theorem product_bound (ι : (X →L[ℝ] ℝ) →ₗᵢ[ℝ] G)
    {d C : ℝ} (hd : 0 < d) {f : X → ℝ}
    (hl : LipschitzWith ⟨1 / d, by positivity⟩ f) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (φ : Lp 𝕜 2 μ) (v g : Lp G 2 μ) (hp : ‖φ‖ ≤ C * ‖v‖)
    (hprod : ∀ᵐ x ∂μ, g x = f x • v x + φ x • ι (fderiv ℝ f x)) :
    ‖g‖ ^ 2 ≤ 2 * (1 + C ^ 2 / d ^ 2) * ‖v‖ ^ 2 := by
  have hle (x : X) : ‖f x • v x‖ ≤ ‖v x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hf x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf x).2
  have ha : MemLp (fun x => f x • v x) 2 μ :=
    (Lp.memLp v).mono (hl.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable v))
      (Eventually.of_forall hle)
  let A := ha.toLp _
  have hA : ∀ᵐ x ∂μ, A x = f x • v x := ha.coeFn_toLp
  have hB : ∀ᵐ x ∂μ, (g - A) x = φ x • ι (fderiv ℝ f x) := by
    filter_upwards [hprod, hA, Lp.coeFn_sub g A] with x hx hy hz
    simp only [hz, Pi.sub_apply, hx, hy, add_sub_cancel_left]
  simpa only [add_sub_cancel] using product_terms ι hd hl hf φ v A (g - A) hp hA hB

omit [BorelSpace X] in
/-- Real Law 3.3(a) in the trial format of Chart.submerged. Rellich
compactness and uniqueness replace the input Poincaré bound, with
one constant for every representative of the mean-zero space. -/
theorem submerged {V : Type*} [AddCommGroup V] [Module ℝ V]
    (value : V →ₗ[ℝ] Lp ℝ 2 μ) (grad : V →ₗ[ℝ] Lp (X →L[ℝ] ℝ) 2 μ)
    (hr : Rellich value grad) (unique : ∀ u, grad u = 0 → value u = 0)
    {S B : Set X} {d : ℝ} (hd : 0 < d) (hsep : ∀ x ∈ B, d ≤ Metric.infDist x S)
    (U : V → ℝ)
    (trial : ∀ (u : V) (f : X → ℝ) (K : ℝ≥0), LipschitzWith K f →
      (∀ x ∈ closure S, f x = 0) → (∀ x ∈ B, f x = 1) →
      ∃ A Z : Lp (X →L[ℝ] ℝ) 2 μ, (∀ᵐ x ∂μ, A x = f x • grad u x) ∧
        (∀ᵐ x ∂μ, Z x = value u x • fderiv ℝ f x) ∧ U u ≤ ‖A + Z‖ ^ 2) :
    ∃ C : ℝ, 0 < C ∧ (∀ u, ‖value u‖ ≤ C * ‖grad u‖) ∧
      ∀ u, U u ≤ 2 * (1 + C ^ 2 / d ^ 2) * ‖grad u‖ ^ 2 := by
  obtain ⟨C, hC, hp⟩ := poincare value grad hr unique
  obtain ⟨f, hl, hf, hb, hs⟩ := cutoff hd hsep
  refine ⟨C, hC, hp, fun u => ?_⟩
  obtain ⟨A, Z, hA, hZ, hu⟩ := trial u f _ hl hs hb
  exact hu.trans (product_terms LinearIsometry.id hd hl hf
    (value u) (grad u) A Z (hp u) hA hZ)

end Product

theorem cost_nonneg (C d : ℝ) : 0 ≤ cost C d := by
  unfold cost
  linarith [div_nonneg (sq_nonneg C) (sq_nonneg d)]

section Slit

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
  {T : E →L[ℂ] F} {J : E →L[ℂ] H} {B S : Set X} {μ : Measure X}
  (M : Slit T J B S μ G) {C d : ℝ}

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace H] [BorelSpace X] in
/-- The gradient is faithful on this Dirichlet space. The value map
was only assumed linear, with no continuity in the Dirichlet norm. -/
theorem Slit.poincare (h : Rellich M.value M.grad.toLinearMap) :
    ∃ C : ℝ, 0 < C ∧ ∀ u, ‖M.value u‖ ≤ C * ‖M.grad u‖ := by
  apply Lifting.poincare M.value M.grad.toLinearMap h
  intro u hu
  have he := M.grad.injective (show M.grad u = M.grad 0 from hu.trans (map_zero M.grad).symm)
  rw [he, map_zero]

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace H] [BorelSpace X] in
/-- The Dirichlet completeness used by the orthogonal splitting can
itself be obtained after Poincaré, from the closed Sobolev graph.
Here G is the gradient fiber, E need not yet be complete. -/
theorem Slit.complete [CompleteSpace G] (h : Rellich M.value M.grad.toLinearMap) :
    CompleteSpace E := by
  obtain ⟨C, _, hp⟩ := M.poincare h
  let V := M.value.mkContinuous C (fun u => by simpa only [M.grad.norm_map] using hp u)
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨p, hv⟩ := cauchySeq_tendsto_of_complete (V.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete
    (M.grad.isometry.uniformContinuous.comp_cauchySeq hu)
  have hm : (p, g) ∈ Set.range (fun w => (M.value w, M.grad w)) :=
    h.closed.mem_of_tendsto (hv.prodMk_nhds hg)
      (Eventually.of_forall fun n => ⟨u n, rfl⟩)
  obtain ⟨w, hw⟩ := hm
  refine ⟨w, M.grad.isometry.tendsto_nhds_iff.mpr ?_⟩
  rwa [(Prod.mk.inj hw).2]

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace H] in
/-- The glued trial for any slit representative, in particular for
its rigid harmonic part. This also proves equality of trace ranges. -/
theorem Slit.trial (hd : 0 < d) (hsep : ∀ x ∈ B, d ≤ Metric.infDist x S)
    (hp : ∀ u, ‖M.value u‖ ≤ C * ‖M.grad u‖) (u : E) :
    ∃ w : E, T w = T u ∧ J w = 0 ∧
      ‖w‖ ^ 2 ≤ 2 * (1 + C ^ 2 / d ^ 2) * ‖u‖ ^ 2 := by
  obtain ⟨f, hl, hf, hb, hs⟩ := cutoff hd hsep
  obtain ⟨w, hw, hg⟩ := M.multiply u f _ hl hf hb
  obtain ⟨ht, hj⟩ := M.traces u w f _ hl hw
  refine ⟨w, ht hb, hj hs, ?_⟩
  simpa only [M.grad.norm_map] using
    product_bound M.incl hd hl hf (M.value u) (M.grad u) (M.grad w) (hp u) hg

omit [CompleteSpace F] in
/-- Form comparison on the entire slit trace range. The unbaffled
form is the minimum on the zero-jump subspace. Its minimizer supplies
the minimum jump lift for the rigid harmonic representative. The same
lift works as a competitor for every choice of inertia. -/
theorem Slit.comparison (hd : 0 < d) (hsep : ∀ x ∈ B, d ≤ Metric.infDist x S)
    (hp : ∀ u, ‖M.value u‖ ≤ C * ‖M.grad u‖) (u : E) :
    let U := T.domRestrict J.ker
    let A := J.domRestrict T.ker
    ∃ (w : J.ker) (z : T.ker), U w = T u ∧ A z = J (harmonic T u) ∧
      z ∈ A.kerᗮ ∧ energy U w ≤ 2 * (1 + C ^ 2 / d ^ 2) * energy T u ∧
      energy T u + excess A 0 z = energy U w ∧
      ∀ D, energy T u + excess A D z ≤ energy U w := by
  intro U A
  obtain ⟨p, ht, hj, hp'⟩ := M.trial hd hsep hp (harmonic T u)
  let w : J.ker := ⟨p, hj⟩
  have hw : U w = T u := ht.trans (trace_harmonic T u)
  let m : J.ker := harmonic U w
  have hm : T (m : E) = T u := (trace_harmonic U w).trans hw
  have hmin (v : E) (hv : T v = 0) (hjv : J v = 0) : ⟪v, (m : E)⟫_ℂ = 0 :=
    harmonic_mem U w (⟨v, hjv⟩ : J.ker) hv
  obtain ⟨z, hz, horth, he, _⟩ := common_trace T J m m.property hmin
  rw [(harmonic_eq_iff T).mpr hm] at hz
  change energy U w = ‖harmonic T (m : E)‖ ^ 2 + ‖z‖ ^ 2 at he
  rw [(harmonic_eq_iff T).mpr hm] at he
  refine ⟨w, z, hw, hz, horth, (energy_min U rfl).trans hp', ?_, fun D => ?_⟩
  · rw [zero_inertia A horth]
    exact he.symm
  · rw [he]
    exact add_le_add_right (excess_le A D z) _

omit [CompleteSpace F] in
/-- The two spread bounds in case (i). Index by all representatives
of positive rigid energy to take the suprema over all nonzero traces.
There is no prior common-trace or jump-lift hypothesis on this family. -/
theorem Slit.spread (hr : Rellich M.value M.grad.toLinearMap)
    (hc : IsCompact (closure B)) (hb : B.Nonempty) (hs : S.Nonempty)
    (hdis : Disjoint (closure B) (closure S))
    {I : Type*} [Nonempty I] (u : I → E) (hu : ∀ i, 0 < energy T (u i)) :
    let U := T.domRestrict J.ker
    let A := J.domRestrict T.ker
    ∃ (C d : ℝ) (w : I → J.ker) (z : I → T.ker), 0 < C ∧ 0 < d ∧
      (∀ v, ‖M.value v‖ ≤ C * ‖M.grad v‖) ∧ (∀ x ∈ B, d ≤ Metric.infDist x S) ∧
      (∀ i, U (w i) = T (u i) ∧ A (z i) = J (harmonic T (u i))) ∧
      let κ := sSup (Set.range fun i => energy U (w i) / energy T (u i))
      κ ≤ 2 * (1 + C ^ 2 / d ^ 2) ∧ ∀ D : H →L[ℂ] H,
        sSup (Set.range fun i =>
          (energy T (u i) + excess A D (z i)) / energy T (u i)) ≤ κ := by
  intro U A
  obtain ⟨C, hC, hp⟩ := M.poincare hr
  obtain ⟨d, hd, hsep⟩ := separation hc hb hs hdis
  choose w z hw hz _ hbound _ hD using fun i => M.comparison hd hsep hp (u i)
  refine ⟨C, d, w, z, hC, hd, hp, hsep, fun i => ⟨hw i, hz i⟩,
    spread_bound hu hbound, fun D => ?_⟩
  have hbd : BddAbove (Set.range fun i => energy U (w i) / energy T (u i)) := by
    refine ⟨2 * (1 + C ^ 2 / d ^ 2), ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (div_le_iff₀ (hu i)).mpr (hbound i)
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨i, rfl⟩
  exact (div_le_div_of_nonneg_right (hD i D) (hu i).le).trans (le_csSup hbd ⟨i, rfl⟩)

omit [CompleteSpace H] in
/-- Uniform zero-trace lift, with the unit rigid energy subtracted. -/
theorem Slit.correction (hd : 0 < d) (hsep : ∀ x ∈ B, d ≤ Metric.infDist x S)
    (hp : ∀ u, ‖M.value u‖ ≤ C * ‖M.grad u‖) {N : F →L[ℂ] E} (hn : Normalized T N) :
    ∀ v : F, ∃ z : T.ker, J.domRestrict T.ker z = (J ∘L N) v ∧
      ‖z‖ ^ 2 ≤ cost C d * ‖v‖ ^ 2 := by
  intro v
  obtain ⟨w, ht, hj, hw⟩ := M.trial hd hsep hp (N v)
  obtain ⟨z, _, hz, he⟩ := difference T J (hn.harmonic v) ht hj
  refine ⟨z, hz, ?_⟩
  rw [he, hn.norm] at hw
  rw [cost, sub_mul, one_mul, le_sub_iff_add_le]
  exact hw

/-- Input to Master.coupled_pencil for arbitrary inertia, including
zero or degenerate inertia. The inertial component can be taken zero. -/
theorem Slit.lift_bound (hd : 0 < d) (hsep : ∀ x ∈ B, d ≤ Metric.infDist x S)
    (hp : ∀ u, ‖M.value u‖ ≤ C * ‖M.grad u‖) {N : F →L[ℂ] E} (hn : Normalized T N)
    (D : H →L[ℂ] H) :
    let A := augmented (J.domRestrict T.ker) D
    ∀ v, ∃ u, A u = (J ∘L N) v ∧ energy A u ≤ cost C d * ‖v‖ ^ 2 :=
  Master.lift_bound _ D _ (.inl (M.correction hd hsep hp hn))

/-- All normalized surface data have a common-trace correction at
uniform cost. Both constants and the normalized harmonic map are
constructed before the inertia operator is chosen. -/
theorem submerged_lift (ht : T.range.topologicalClosure = ⊤)
    (hr : Rellich M.value M.grad.toLinearMap)
    (hc : IsCompact (closure B)) (hb : B.Nonempty) (hs : S.Nonempty)
    (hdis : Disjoint (closure B) (closure S)) :
    ∃ (N : F →L[ℂ] E) (C d : ℝ), Normalized T N ∧ 0 < C ∧ 0 < d ∧
      (∀ u, ‖M.value u‖ ≤ C * ‖M.grad u‖) ∧ (∀ x ∈ B, d ≤ Metric.infDist x S) ∧
      ∀ D : H →L[ℂ] H, let A := augmented (J.domRestrict T.ker) D
        ∀ v, ∃ u, A u = J (N v) ∧ energy A u ≤ cost C d * ‖v‖ ^ 2 := by
  obtain ⟨N, hn⟩ := exists_normalized T ht
  obtain ⟨C, hC, hp⟩ := M.poincare hr
  obtain ⟨d, hd, hsep⟩ := separation hc hb hs hdis
  exact ⟨N, C, d, hn, hC, hd, hp, hsep, M.lift_bound hd hsep hp hn⟩

end Slit

section Inertia

variable {D : H →L[ℂ] H} {l : ℝ}

/-- Alternative (ii) of Master Lemma 0, part (0.4). Coercivity of D D* gives
the finite-penalty preimages in Master.UniformInertia. -/
theorem uniform_inertia (hl : 0 < l) (hD : ∀ q, l * ‖q‖ ^ 2 ≤ ‖adjoint D q‖ ^ 2) :
    UniformInertia D l := by
  have hu : IsUnit (compliance D) := by
    apply isUnit_of_forall_le_norm_inner_map _ (c := ⟨l, hl.le⟩) hl
    intro q
    rw [norm_inner_symm]
    apply le_trans _ (Complex.re_le_norm _)
    rw [compliance_inner, ← Complex.ofReal_pow, Complex.ofReal_re]
    change ‖q‖ ^ 2 * l ≤ _
    rw [mul_comm]
    exact hD q
  refine ⟨hl, fun x => ?_⟩
  let q := Ring.inverse (compliance D) x
  have hq : compliance D q = x :=
    congrArg (fun A : H →L[ℂ] H => A x) (Ring.mul_inverse_cancel _ hu)
  refine ⟨adjoint D q, hq, ?_⟩
  have hle : ‖adjoint D q‖ ^ 2 ≤ ‖q‖ * ‖x‖ := by
    have h := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) q x)
    rwa [← hq, compliance_inner, ← Complex.ofReal_pow, Complex.ofReal_re, hq] at h
  by_cases hz : ‖adjoint D q‖ = 0
  · simp [hz]
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hz)
  calc
    _ = l * (‖adjoint D q‖ ^ 2) ^ 2 := by ring
    _ ≤ l * (‖q‖ * ‖x‖) ^ 2 := by gcongr
    _ = ‖x‖ ^ 2 * (l * ‖q‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hD q) (sq_nonneg _)

/-- The slit trace estimate follows from the full jump map's operator
norm. This route applies also to a surface-piercing screen. -/
theorem inertia_lift {T : E →L[ℂ] F} (J : E →L[ℂ] H)
    {N : F →L[ℂ] E} (hn : Normalized T N)
    (hl : 0 < l) (hD : ∀ q, l * ‖q‖ ^ 2 ≤ ‖adjoint D q‖ ^ 2) :
    let A := augmented (J.domRestrict T.ker) D
    ∀ v, ∃ u, A u = J (N v) ∧ energy A u ≤ ‖J‖ ^ 2 / l * ‖v‖ ^ 2 := by
  apply Master.lift_bound _ D (J ∘L N)
  refine .inr ⟨l, ‖J‖, uniform_inertia hl hD, le_rfl, fun v => ?_⟩
  rw [comp_apply, ← mul_pow, ← hn.norm v]
  exact pow_le_pow_left₀ (norm_nonneg _) (J.le_opNorm _) _

end Inertia

section Pencil

variable {T : E →L[ℂ] F} {J : E →L[ℂ] H} {D W : H →L[ℂ] H} {g : ℝ}

/-- Dense weighted range follows from either component having dense
range and the resistance weight having injective adjoint. -/
theorem weighted_dense (J : E →L[ℂ] H) (D W : H →L[ℂ] H)
    (hw : Function.Injective (adjoint W))
    (hd : J.range.topologicalClosure = ⊤ ∨ Function.Injective (adjoint D)) :
    (W ∘L augmented J D).range.topologicalClosure = ⊤ := by
  apply Submodule.topologicalClosure_eq_top_iff.mpr
  rw [orthogonal_range, LinearMap.ker_eq_bot, adjoint_comp]
  intro x y he
  change adjoint (augmented J D) (adjoint W x) = adjoint (augmented J D) (adjoint W y) at he
  rw [augmented_adjoint, augmented_adjoint] at he
  apply hw
  rcases hd with hj | hD
  · have hi := Submodule.topologicalClosure_eq_top_iff.mp hj
    rw [orthogonal_range, LinearMap.ker_eq_bot] at hi
    exact hi (congrArg (fun z : WithLp 2 (E × H) => z.fst) he)
  · exact hD (congrArg (fun z : WithLp 2 (E × H) => z.snd) he)

/-- The inverse-square-root formula of (0.4) before the Fredholm step.
The equation with |(W A)*| uniquely specifies the coupling on all of F.
Its vector norm squared equals the minimum lifting cost, even if A has
nonclosed range. Compactness of the surface trace is unnecessary here. -/
theorem submerged_coupling
    {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
    {B S : Set X} {μ : Measure X} (M : Slit T J B S μ G)
    (hr : Rellich M.value M.grad.toLinearMap)
    (hc : IsCompact (closure B)) (hb : B.Nonempty) (hs : S.Nonempty)
    (hdis : Disjoint (closure B) (closure S))
    (ht : T.range.topologicalClosure = ⊤)
    (hj : (J.domRestrict T.ker).range.topologicalClosure = ⊤)
    (hw : Function.Injective W) (hw' : Function.Injective (adjoint W)) :
    ∃ (N : F →L[ℂ] E) (C d : ℝ), Normalized T N ∧ 0 < C ∧ 0 < d ∧
      (∀ u, ‖M.value u‖ ≤ C * ‖M.grad u‖) ∧ (∀ x ∈ B, d ≤ Metric.infDist x S) ∧
      ∀ D : H →L[ℂ] H, let A := augmented (J.domRestrict T.ker) D
        ∃ L : F →L[ℂ] H, ‖L‖ ^ 2 ≤ cost C d ∧ ∀ v,
          (adjoint (W ∘L A)).abs (L v) = W (J (N v)) ∧
          ∃ u, A u = J (N v) ∧ ‖L v‖ ^ 2 = energy A u := by
  obtain ⟨N, C, d, hn, hC, hd, hp, hsep, hlift⟩ := submerged_lift M ht hr hc hb hs hdis
  refine ⟨N, C, d, hn, hC, hd, hp, hsep, ?_⟩
  intro D A
  have hA := weighted_dense (J.domRestrict T.ker) D W hw' (.inl hj)
  obtain ⟨L, hL, he⟩ := bounded_coupling A W (J ∘L N) hw hA (cost_nonneg C d) (hlift D)
  refine ⟨L, hL, fun v => ⟨he v, ?_⟩⟩
  obtain ⟨u, hu, _⟩ := hlift D v
  obtain ⟨y, hy, hnorm⟩ := sqrt_lift (W ∘L A) u
  change A u = J (N v) at hu
  rw [comp_apply, hu] at hy
  have ey : y = L v := abs_injective (W ∘L A) hA (hy.trans (he v).symm)
  rw [ey, weighted_energy A W hw] at hnorm
  exact ⟨u, hu, hnorm⟩

/-- Master Lemma 0, part (0.4)(i), with the Law 3 cutoff in (3.3a). The slit Sobolev
rules, compactness and constant uniqueness yield a uniform bound before
any choice of the inertia operator. -/
theorem submerged_pencil
    {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
    {B S : Set X} {μ : Measure X} (M : Slit T J B S μ G)
    (hr : Rellich M.value M.grad.toLinearMap)
    (hc : IsCompact (closure B)) (hb : B.Nonempty) (hs : S.Nonempty)
    (hdis : Disjoint (closure B) (closure S))
    (ht : T.range.topologicalClosure = ⊤) (hct : IsCompactOperator T)
    (hj : (J.domRestrict T.ker).range.topologicalClosure = ⊤)
    (hw : Function.Injective W) (hw' : Function.Injective (adjoint W)) (hg : 0 < g) :
    ∃ (N : F →L[ℂ] E) (C d : ℝ), Normalized T N ∧ 0 < C ∧ 0 < d ∧
      (∀ u, ‖M.value u‖ ≤ C * ‖M.grad u‖) ∧ (∀ x ∈ B, d ≤ Metric.infDist x S) ∧
      ∀ D : H →L[ℂ] H, PencilBound T J D W N g (cost C d) := by
  obtain ⟨N, C, d, hn, hC, hd, hp, hsep, hlift⟩ := submerged_lift M ht hr hc hb hs hdis
  refine ⟨N, C, d, hn, hC, hd, hp, hsep, fun D => ?_⟩
  exact Master.coupled_pencil (augmented (J.domRestrict T.ker) D) W (J ∘L N)
    hw (weighted_dense _ D W hw' (.inl hj)) (cost_nonneg C d) (hlift D)
    (compliance_compact T hct) (compliance_pos T) hg

/-- Master Lemma 0, part (0.4)(ii). Neither a submerged geometry nor density
of the zero-trace jumps is needed under this coercivity condition. -/
theorem inertia_pencil (J : E →L[ℂ] H)
    (ht : T.range.topologicalClosure = ⊤) (hct : IsCompactOperator T)
    {l : ℝ} (hl : 0 < l) (hD : ∀ q, l * ‖q‖ ^ 2 ≤ ‖adjoint D q‖ ^ 2)
    (hw : Function.Injective W) (hw' : Function.Injective (adjoint W)) (hg : 0 < g) :
    ∃ N : F →L[ℂ] E, Normalized T N ∧ PencilBound T J D W N g (‖J‖ ^ 2 / l) := by
  obtain ⟨N, hn⟩ := exists_normalized T ht
  have hi : Function.Injective (adjoint D) := by
    intro x y h
    have hle := hD (x - y)
    rw [map_sub, h, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hle
    by_contra hne
    exact (mul_pos hl (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))).not_ge hle
  exact ⟨N, hn, Master.coupled_pencil (augmented (J.domRestrict T.ker) D) W (J ∘L N)
    hw (weighted_dense _ D W hw' (.inr hi)) (div_nonneg (sq_nonneg _) hl.le)
    (inertia_lift J hn hl hD) (compliance_compact T hct) (compliance_pos T) hg⟩

end Pencil

end Sloshing.Lifting
