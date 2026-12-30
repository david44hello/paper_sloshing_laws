-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Master

@[expose] public section
noncomputable section
namespace Sloshing.Density

open ContinuousLinearMap Filter Topology MeasureTheory Master Set
open scoped InnerProductSpace ENNReal

/-! ## Density at the screen and the free surface

All norm limits are in the energy space, so the statement applies
before any compact embedding into the surface L² space. -/

variable {E F H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {X G : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

omit [CompleteSpace G] in
theorem sq_integral (u : Lp G 2 μ) :
    ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have h := L2.inner_def (𝕜 := ℂ) u u
  simp_rw [self_pair] at h
  rw [integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

omit [CompleteSpace G] in
/-- Gradient estimate for a bounded truncated field times a capacity
cutoff. The two terms are the cutoff multiplying the gradient and the
field multiplying the cutoff gradient. -/
theorem cutoff_limit {u : Lp G 2 μ} {v w : ℕ → Lp G 2 μ}
    {χ : ℕ → X → ℝ} (hχ : ∀ n, ∀ᵐ x ∂μ, χ n x ∈ Icc (0 : ℝ) 1)
    (hc : ∀ᵐ x ∂μ, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (hprod : ∀ n, ∀ᵐ x ∂μ, v n x = χ n x • u x + w n x)
    {a : ℕ → ℝ} (hz : Tendsto a atTop (𝓝 0)) {C : ℝ}
    (hw : ∀ n, ‖w n‖ ≤ C * a n) : Tendsto v atTop (𝓝 u) := by
  let e := fun n => v n - u - w n
  have he (n : ℕ) : ∀ᵐ x ∂μ, e n x = (χ n x - 1) • u x := by
    filter_upwards [hprod n, Lp.coeFn_sub (v n) u, Lp.coeFn_sub (v n - u) (w n)]
      with x hp h₁ h₂
    simp only [e, h₂, Pi.sub_apply, h₁, hp, sub_smul, one_smul]
    abel
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
  have h : Tendsto (fun n => ∫ x, ‖e n x‖ ^ 2 ∂μ) atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖u x‖ ^ 2)
      (.of_forall fun n => (Lp.memLp (e n)).aestronglyMeasurable.norm.pow 2)
      (.of_forall fun n => ?_) hi ?_
    · filter_upwards [hχ n, he n] with x hx hy
      rw [Real.norm_of_nonneg (sq_nonneg _), hy, norm_smul, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)) _
    · filter_upwards [hc, ae_all_iff.mpr he] with x hx hy
      simp_rw [hy]
      simpa using (((hx.sub_const 1).smul_const (u x)).norm.pow 2)
  simp only [← sq_integral, integral_zero] at h
  have he0 : Tendsto e atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Real.sqrt_sq (norm_nonneg _)] using h.sqrt
  have hw0 : Tendsto w atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hw (by simpa using hz.const_mul C)
  have hs := (he0.add hw0).add_const u
  simpa [e] using hs

omit [CompleteSpace E] [CompleteSpace G] in
/-- The smooth zero-capacity cutoffs vanish near the contact set.
Multiplication and recentering preserve the gradient product formula.
Gluing is needed only for traces of these localized competitors. -/
theorem joint (T : E →L[ℂ] F) (J : E →L[ℂ] H) (A : E →ₗᵢ[ℂ] Lp G 2 μ)
    {core : Set E} (hd : Dense core)
    {χ : ℕ → X → ℝ} (hχ : ∀ n, ∀ᵐ x ∂μ, χ n x ∈ Icc (0 : ℝ) 1)
    (hc : ∀ᵐ x ∂μ, Tendsto (fun n => χ n x) atTop (𝓝 1))
    {a : ℕ → ℝ} (hz : Tendsto a atTop (𝓝 0))
    (localize : ∀ u ∈ core, ∃ C : ℝ, ∀ n, ∃ (v z : E) (w : Lp G 2 μ),
      J z = 0 ∧ T v = T z ∧ ‖w‖ ≤ C * a n ∧
        ∀ᵐ x ∂μ, A v x = χ n x • A u x + w x) :
    Dense ((J.ker ⊔ T.ker : Submodule ℂ E) : Set E) := by
  intro y
  refine closure_minimal ?_ isClosed_closure (hd y)
  intro x hx
  obtain ⟨C,h⟩ := localize x hx
  choose v z w hj ht hb he using h
  have hl : Tendsto v atTop (𝓝 x) :=
    A.isometry.isEmbedding.tendsto_nhds_iff.mpr (cutoff_limit hχ hc he hz hb)
  apply mem_closure_of_tendsto hl
  refine .of_forall fun n => Submodule.mem_sup.mpr ⟨z n, hj n, v n - z n, ?_, by abel⟩
  change T (v n - z n) = 0
  rw [map_sub, ht, sub_self]

omit [CompleteSpace E] in
/-- The L² closure on the active portion is supplied by the dense
test class there. Each such test lifts through the jump and has support
where the multiplier is bounded away from zero. -/
theorem active (J : E →L[ℂ] Lp ℂ 2 μ) (D : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    {d : X → ℂ} (hm : AEStronglyMeasurable d μ)
    (hd : ∀ u, ∀ᵐ x ∂μ, D u x = d x * u x)
    {core : Set (Lp ℂ 2 μ)}
    (hc : ∀ u : Lp ℂ 2 μ, (∀ᵐ x ∂μ, d x = 0 → u x = 0) → u ∈ closure core)
    (hj : ∀ u ∈ core, ∃ w, J w = u)
    (hl : ∀ u ∈ core, ∃ b : ℝ, 0 < b ∧ ∀ᵐ x ∂μ, u x ≠ 0 → b ≤ ‖d x‖) :
    D.range ≤ (J.range ⊓ D.range).topologicalClosure := by
  rintro _ ⟨u, rfl⟩
  have h : D u ∈ closure core := hc _ ((hd u).mono fun x hx he => by rw [hx, he, zero_mul])
  change D u ∈ closure ((J.range ⊓ D.range : Submodule ℂ (Lp ℂ 2 μ)) : Set _)
  refine closure_mono ?_ h
  intro f hf
  obtain ⟨b, hb, hb'⟩ := hl f hf
  let q : X → ℂ := fun x => (d x)⁻¹ * f x
  have hq : MemLp q 2 μ := by
    apply (Lp.memLp f).of_le_mul (c := b⁻¹) (hm.aemeasurable.inv.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
    filter_upwards [hb'] with x hx
    by_cases hf' : f x = 0
    · simp [hf']
    change ‖(d x)⁻¹ * f x‖ ≤ b⁻¹ * ‖f x‖
    rw [norm_mul, norm_inv]
    exact mul_le_mul_of_nonneg_right (by simpa using one_div_le_one_div_of_le hb (hx hf'))
      (norm_nonneg _)
  refine ⟨hj f hf, hq.toLp q, Lp.ext ?_⟩
  filter_upwards [hd (hq.toLp q), hq.coeFn_toLp, hb'] with x hx hy hz
  change D (hq.toLp q) x = f x
  rw [hx, hy]
  by_cases h0 : f x = 0
  · simp [q,h0]
  exact mul_inv_cancel_left₀ (norm_pos_iff.mp (hb.trans_le (hz h0))) (f x)

/-- If the common domain is dense in rigid energy, a finite energy
comparison extends it to the whole trace range. -/
theorem common (T : E →L[ℂ] F) (J : E →L[ℂ] H)
    (hd : Dense ((J.ker ⊔ T.ker : Submodule ℂ E) : Set E))
    {K : ℝ} (hk : 0 < K)
    (hs : ∀ w : J.ker, energy (T.domRestrict J.ker) w ≤ K ^ 2 * energy T w) :
    ∀ u : E, ∃ w : E, J w = 0 ∧ T w = T u := by
  intro u
  let U := T.domRestrict J.ker
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp (hd u)
  have lift (n : ℕ) : ∃ w : J.ker, U w = T (v n) := by
    obtain ⟨w,hw,z,hz,he⟩ := Submodule.mem_sup.mp (hv n)
    refine ⟨⟨w,hw⟩, ?_⟩
    change T w = T (v n)
    rw [← he, map_add, show T z = 0 from hz, add_zero]
  choose w hw using lift
  let f := fun n => harmonic U (w n)
  have bound (n m : ℕ) : dist (f n) (f m) ≤ K * dist (v n) (v m) := by
    have he : T ((w n - w m : J.ker) : E) = T (v n - v m) := by
      change U (w n - w m) = _
      rw [map_sub, hw, hw, map_sub]
    rw [dist_eq_norm, dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow]
    have h := (hs (w n - w m)).trans
      (mul_le_mul_of_nonneg_left (energy_min T he) (sq_nonneg _))
    unfold energy at h
    rwa [map_sub] at h
  have hcf : CauchySeq f := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq _ (div_pos hε hk)
    exact ⟨N, fun n hn m hm =>
      (bound n m).trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hk).mp (hN n hn m hm))⟩
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcf
  refine ⟨y, y.property, ?_⟩
  change U y = T u
  exact tendsto_nhds_unique_of_eventuallyEq ((U.continuous.tendsto _).comp hy)
    ((T.continuous.tendsto _).comp ht)
    (.of_forall fun n => (trace_harmonic U (w n)).trans (hw n))

omit [CompleteSpace E] [CompleteSpace G] in
/-- Membership in the glued trace range is needed only after localizing
a bounded field away from the contact set. The cutoff gradients tend to
zero in the ambient L² space, independently of the field. -/
theorem capacity (T : E →L[ℂ] F) (J : E →L[ℂ] H) (A : E →ₗᵢ[ℂ] Lp G 2 μ)
    (value : E → X → ℂ)
    (hd : Dense {u : E | ∃ C : ℝ, ∀ᵐ x ∂μ, ‖value u x‖ ≤ C})
    {χ : ℕ → X → ℝ} (hm : ∀ n, AEStronglyMeasurable (χ n) μ)
    (hχ : ∀ n, ∀ᵐ x ∂μ, χ n x ∈ Icc (0 : ℝ) 1)
    (hc : ∀ᵐ x ∂μ, Tendsto (fun n => χ n x) atTop (𝓝 1))
    {dχ : ℕ → Lp G 2 μ} (hz : Tendsto dχ atTop (𝓝 0))
    (localize : ∀ (u : E) (C : ℝ), (∀ᵐ x ∂μ, ‖value u x‖ ≤ C) → ∀ n, ∃ (v z : E),
      J z = 0 ∧ T v = T z ∧ ∀ᵐ x ∂μ, A v x = χ n x • A u x + value u x • dχ n x) :
    Dense ((J.ker ⊔ T.ker : Submodule ℂ E) : Set E) := by
  refine joint T J A hd hχ hc (tendsto_zero_iff_norm_tendsto_zero.mp hz) ?_
  rintro u ⟨C,hC⟩
  refine ⟨|C|, fun n => ?_⟩
  obtain ⟨v,z,hj,ht,hv⟩ := localize u C hC n
  have hw : MemLp (fun x => χ n x • A u x) 2 μ := by
    apply (Lp.memLp (A u)).of_le_mul (c := 1) ((hm n).smul (Lp.memLp (A u)).aestronglyMeasurable)
    filter_upwards [hχ n] with x hx
    change ‖χ n x • A u x‖ ≤ 1 * ‖A u x‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact mul_le_mul_of_nonneg_right hx.2 (norm_nonneg _)
  let w := A v - hw.toLp _
  have he : ∀ᵐ x ∂μ, w x = value u x • dχ n x := by
    filter_upwards [hv, Lp.coeFn_sub (A v) (hw.toLp _), hw.coeFn_toLp] with x hx h₁ h₂
    simp only [w, h₁, Pi.sub_apply, h₂, hx, add_sub_cancel_left]
  refine ⟨v,z,w,hj,ht,?_,?_⟩
  · rw [← Real.norm_eq_abs, ← norm_smul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [he,hC,Lp.coeFn_smul C (dχ n)] with x hw' hu hmul
    rw [hw', hmul, Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hu.trans (le_abs_self C)) (norm_nonneg _)
  · filter_upwards [he,hv] with x hw' hv'
    rw [hv', hw']

end Sloshing.Density
