-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Schur
public import Sloshing.Coincidence

public import Sloshing.Definitions

@[expose] public section
noncomputable section
namespace Sloshing.Uniform

/-!
## Corollary 1. Persistence on compact resistance sets

The two coordinates of p are resistance and aperture. At a disk root we
work along arbitrary maps q into this plane continuous at zero. This lets
us reuse the one-parameter Schur reduction and real crossing theorems.
Only continuity at zero is needed, so a choice of bad points in shrinking
balls would itself give such a map. Compactness is used after obtaining
all three crossings locally, with no choice of global branches.
-/

open Filter Topology Set ContinuousLinearMap
open scoped InnerProductSpace

section Neighborhoods

/-- A property holding eventually along every such map holds on a neighborhood. -/
theorem of_curves {X : Type*} [MetricSpace X] {x : X} {P : X → Prop}
    (h : ∀ q : ℝ → X, q 0 = x → ContinuousAt q 0 → ∀ᶠ t in 𝓝 0, P (q t)) :
    ∀ᶠ y in 𝓝 x, P y := by
  by_contra hn
  have bad (t : ℝ) : ∃ y, dist y x ≤ |t| ∧ (t ≠ 0 → ¬ P y) := by
    by_cases ht : t = 0
    · exact ⟨x, by simp, fun hne => (hne ht).elim⟩
    rw [Metric.eventually_nhds_iff] at hn
    push Not at hn
    obtain ⟨y, hy, hp⟩ := hn |t| (abs_pos.mpr ht)
    exact ⟨y, hy.le, fun _ => hp⟩
  choose q hdist hbad using bad
  have h0 : q 0 = x := dist_le_zero.mp (by simpa using hdist 0)
  have hc : ContinuousAt q 0 := by
    rw [Metric.continuousAt_iff, h0]
    exact fun δ hδ => ⟨δ, hδ, fun {t} ht =>
      (hdist t).trans_lt (by simpa [Real.dist_eq] using ht)⟩
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hp⟩ := (hpos.and
    ((h q h0 hc).filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  exact hbad t (ne_of_gt ht) hp

/-- Compactness gives one aperture for the entire resistance set. -/
theorem compact_aperture {J : Set ℝ} (hJ : IsCompact J) {P : ℝ × ℝ → Prop}
    (h : ∀ γ ∈ J, ∀ᶠ p in 𝓝 γ ×ˢ 𝓝[>] (0 : ℝ), P p) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, ∀ γ ∈ J, P (γ, ε) := by
  have hu : ∀ᶠ p in 𝓝ˢ J ×ˢ 𝓝[>] (0 : ℝ), P p :=
    hJ.mem_nhdsSet_prod_of_forall h
  obtain ⟨U, hU, V, hV, hsub⟩ := eventually_prod_iff.mp hu
  obtain ⟨δ, hd, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hV
  exact ⟨δ, hd, fun _ he _ hγ => hsub (mem_of_mem_nhds
    (nhds_le_nhdsSet hγ hU)) (hs he)⟩

end Neighborhoods

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : ℝ → E →L[ℂ] E} {s : ℝ} {down : Bool}

theorem Sign.ne {d : ℝ} (h : Sign down d) : d ≠ 0 := by
  cases down
  · exact (show 0 < d from h).ne'
  · exact (show d < 0 from h).ne

theorem Sign.mul {d a : ℝ} (h : Sign down d) (ha : 0 < a) : Sign down (d * a) := by
  cases down
  · exact mul_pos h ha
  · exact mul_neg_of_neg_of_pos h ha

omit [CompleteSpace E] in
/-- Algebraic simplicity in the chain formulation, for either sign. -/
theorem Simple.no_chain (h : Simple T s down) {u : E} (hu : u ≠ 0)
    (hk : T s u = 0) (w : E) : T s w + deriv T s u ≠ 0 := by
  obtain ⟨v, _, hv, hs, hline⟩ := h.witness
  obtain ⟨a, rfl⟩ := hline u hk
  have ha : a ≠ 0 := fun he => hu (by rw [he, zero_smul])
  have hd : HasDerivAt (fun t => T t v) (deriv T s v) s := by
    let F := (ContinuousLinearMap.apply ℂ E v).restrictScalars ℝ
    exact F.hasFDerivAt.comp_hasDerivAt _ h.diff.hasDerivAt
  let L := Complex.reCLM.comp ((innerSL ℂ v).restrictScalars ℝ)
  have he : deriv (Connected.test T v) s = (⟪v, deriv T s v⟫_ℂ).re :=
    (L.hasFDerivAt.comp_hasDerivAt _ hd).deriv
  intro hchain
  have hi := congrArg (fun x => ⟪v, x⟫_ℂ) hchain
  have hw : ⟪v, T s w⟫_ℂ = 0 := by rw [← h.symm.apply_clm, hv, inner_zero_left]
  simp only [inner_add_right, hw, map_smul, inner_smul_right, zero_add, inner_zero_right] at hi
  exact hs.ne (by rw [he, (mul_eq_zero.mp hi).resolve_left ha, Complex.zero_re])

private theorem persist {f : ℝ → ℝ → ℝ} {r : ℝ} {S : Set ℝ}
    (h : Persistence.LocalFamily f r) (hz : f 0 r = 0)
    (hd : Sign down (deriv (f 0) r)) (hS : S ∈ 𝓝 r) :
    ∀ᶠ ε in 𝓝 0, ∃ x ∈ S, f ε x = 0 ∧ Sign down (deriv (f ε) x) := by
  cases down
  · exact Persistence.up h hz hd hS
  · exact Persistence.down h hz hd hS

/-- Transfer a simple scalar zero back to the operator at a nearby point. -/
theorem simple_of_reduction {e : E} {b : ℝ} (he : ‖e‖ = 1) (hb : 0 < b)
    (hd : DifferentiableAt ℝ T s) (hu : IsUnit (Schur.block e (T s)))
    (hs : ∀ᶠ t in 𝓝 s, (T t).toLinearMap.IsSymmetric)
    (hz : Schur.scalar e b (T s) = 0)
    (hsg : Sign down (deriv (fun t => Schur.scalar e b (T t)) s)) :
    Simple T s down := by
  obtain ⟨red⟩ := Schur.reduction_at (A := fun _ => T) (ε := 0) he hb hd hu hs
    (B := T) EventuallyEq.rfl
  obtain ⟨hv, hk, htest⟩ := red.signature hz hsg.ne
  refine ⟨hs.self_of_nhds, hd, ?_, red.u s, hv, hk, ?_, ?_⟩
  · have ha : AnalyticAt ℝ (Schur.block e) (T s) :=
      (Schur.block_analytic e _).restrictScalars
    have hn := hd.continuousAt.eventually
      (ha.continuousAt.eventually (Units.isOpen.eventually_mem hu))
    have hne : ∀ᶠ t in 𝓝[≠] s, Schur.scalar e b (T t) ≠ 0 :=
      (differentiableAt_of_deriv_ne_zero hsg.ne).hasDerivAt.eventually_ne hsg.ne
    filter_upwards [hne, (hs.and hn).filter_mono nhdsWithin_le_nhds] with t ht ht'
    intro v hker
    by_contra hv'
    exact ht ((Schur.scalar_zero_iff he ht'.2 ht'.1 hb).mpr ⟨v, hv', hker⟩)
  · rw [htest]
    exact hsg.mul red.pos
  · have hline := ((Schur.kernel_iff he hu _).mp hk).1
    have hn : ⟪e, red.u s⟫_ℂ ≠ 0 := fun h => hv (hline.trans (by rw [h, zero_smul]))
    intro u hker
    refine ⟨⟪e, u⟫_ℂ / ⟪e, red.u s⟫_ℂ, ?_⟩
    exact ((Schur.kernel_iff he hu _).mp hker).1.trans (by
      conv_rhs => arg 2; rw [hline]
      rw [smul_smul, div_mul_cancel₀ _ hn])

variable {A : ℝ × ℝ → ℝ → E →L[ℂ] E} {γ r : ℝ} {f : ℝ → ℝ}

omit [CompleteSpace E] in
/-- The joint criterion in resistance, aperture and spectral variable.
No differentiation in resistance or aperture is needed. -/
theorem AtRoot.of_joint {e : E} {b : ℝ} (he : ‖e‖ = 1) (hb : 0 < b)
    (hc : ∀ᶠ p : (ℝ × ℝ) × ℝ in 𝓝 ((γ, 0), r),
      ContinuousAt (fun z : (ℝ × ℝ) × ℝ => A z.1 z.2) p)
    (hd : ∀ᶠ p : (ℝ × ℝ) × ℝ in 𝓝 ((γ, 0), r), DifferentiableAt ℝ (A p.1) p.2)
    (hs : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => deriv (A z.1) z.2) ((γ, 0), r))
    (hsym : ∀ᶠ p : (ℝ × ℝ) × ℝ in 𝓝 ((γ, 0), r), (A p.1 p.2).toLinearMap.IsSymmetric)
    (hcl : IsClosed ((A (γ, 0) r).range : Set E))
    (hk : ∀ v, A (γ, 0) r v = 0 → ∃ a : ℂ, v = a • e)
    (hdiag : ∀ᶠ s in 𝓝 r, A (γ, 0) s e = ((f s / b : ℝ) : ℂ) • e) :
    AtRoot A γ r f := by
  intro q hq hcont
  have ht : Tendsto (fun p : ℝ × ℝ => (q p.1, p.2)) (𝓝 (0, r)) (𝓝 ((γ, 0), r)) := by
    rw [← hq]
    exact (hcont.comp (f := Prod.fst) continuousAt_fst).prodMk_nhds continuousAt_snd
  refine ⟨e, b, he, hb, ?_, ht.eventually hsym, by rwa [hq], by rwa [hq], by rwa [hq]⟩
  refine ⟨?_, ?_, ht.eventually hd, ?_⟩
  · unfold ContinuousAt
    simpa only [Function.comp_def, hq] using hc.self_of_nhds.tendsto.comp ht
  · have hfix : Tendsto (fun t => ((γ, (0 : ℝ)), t)) (𝓝 r) (𝓝 ((γ, 0), r)) :=
      continuousAt_const.prodMk_nhds continuousAt_id
    filter_upwards [hfix.eventually hc] with t h
    unfold ContinuousAt
    simpa only [Function.comp_def, hq] using
      h.tendsto.comp ((show Tendsto q (𝓝 0) (𝓝 (γ, 0)) by rwa [← hq]).prodMk_nhds
        (tendsto_const_nhds (x := t)))
  · unfold ContinuousAt
    simpa only [Function.comp_def, hq] using hs.tendsto.comp ht

/-- A single signed crossing persists in any prescribed neighborhood. -/
theorem AtRoot.crossing (h : AtRoot A γ r f) (hz : f r = 0)
    (hd : Sign down (deriv f r)) {S : Set ℝ} (hS : S ∈ 𝓝 r) :
    ∀ᶠ p in 𝓝 (γ, (0 : ℝ)), ∃ s ∈ S, Simple (A p) s down := by
  apply of_curves
  intro q hq hc
  obtain ⟨e, b, H⟩ := h q hq hc
  have hu := H.invertible hz
  have hf := H.limit_eq hz
  have hnear := H.regular.diff.and
    ((Schur.block_near H.regular hu).and (eventually_eventually_nhds.mpr H.symmetric))
  rw [nhds_prod_eq] at hnear
  obtain ⟨U, hU, V, hV, hsub⟩ := eventually_prod_iff.mp hnear
  have hroots := persist (Schur.persistence H.regular hu b) (hf.self_of_nhds.trans hz)
    (down := down) (by rwa [hf.deriv_eq]) (inter_mem hS hV)
  filter_upwards [hU, hroots] with t ht hr
  obtain ⟨s, ⟨hs, hV'⟩, hzero, hsign⟩ := hr
  obtain ⟨hdiff, hi, hsym⟩ := hsub ht hV'
  have hts : Tendsto (fun u => (t, u)) (𝓝 s) (𝓝 (t, s)) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  exact ⟨s, hs, simple_of_reduction H.unit H.pos hdiff hi (hts.eventually hsym) hzero hsign⟩

theorem Ordered.mono {P Q : ℝ → Bool → Prop} {τ σ : ℝ}
    (h : Ordered P τ σ) (hPQ : ∀ s ∈ Ioo (-τ) (-σ), ∀ d, P s d → Q s d) :
    Ordered Q τ σ := by
  obtain ⟨x, y, z, hx, hxy, hyz, hz, hn, h₁, h₂, h₃⟩ := h
  exact ⟨x, y, z, hx, hxy, hyz, hz, hn,
    hPQ x ⟨hx, hxy.trans (hyz.trans hz)⟩ _ h₁,
    hPQ y ⟨hx.trans hxy, hyz.trans hz⟩ _ h₂,
    hPQ z ⟨(hx.trans hxy).trans hyz, hz⟩ _ h₃⟩

omit [CompleteSpace E] in
theorem negative {S : Set ℝ} {τ σ : ℝ}
    (h : Ordered (fun s d => s ∈ S ∧ Simple T s d) τ σ) :
    Connected.Negative T S := by
  obtain ⟨_, y, _, _, _, hyz, _, hz, _, ⟨hy, hs⟩, _⟩ := h
  obtain ⟨v, hv, hk, hd, _⟩ := hs.witness
  exact ⟨y, hy, hyz.trans hz, v, hv, hk, hd⟩

open Disk (Mode low high poly)
open Connected (diskTest)

variable {m : Mode} {small : ℝ → ℝ} {J : Set ℝ}

/-- Both exterior slopes follow from the factorization, including
the positive denominator of the rational disk test. -/
theorem disk_crossings (h9 : 9 < m.ratio) (hi : γ ∈ interval m) :
    Ordered (fun s d => Coincidence.Root m γ s ∧ Sign d (deriv (diskTest m γ) s))
      (γ / m.C) 0 := by
  obtain ⟨x, y, z, hx, hxy, hyz, hz, hf, hd⟩ := m.middle_signature h9 hi
  have hdx : 0 < x + γ / m.C := by linarith
  have hdz : 0 < z + γ / m.C := by linarith
  have hder (s : ℝ) (hp : 0 < s + γ / m.C) :=
    ((((hasDerivAt_id' s).sub_const x).mul ((hasDerivAt_id' s).sub_const y)).mul
      ((hasDerivAt_id' s).sub_const z)).div ((hasDerivAt_id' s).add_const (γ / m.C)) hp.ne'
  refine ⟨x, y, z, hx, hxy, hyz, by simpa, hz, ⟨?_, ?_⟩, ⟨?_, hd⟩, ⟨?_, ?_⟩⟩
  · simp [Coincidence.Root, hf]
  · change 0 < deriv (fun s => poly m.freqSq m.ratio (γ / m.C) s / (s + γ / m.C)) x
    have hx' := hder x hdx
    simp only [Pi.mul_apply, sub_self, zero_mul, add_zero, sub_zero,
      one_mul, mul_one] at hx'
    simp_rw [hf]
    refine lt_of_lt_of_eq ?_ hx'.deriv.symm
    exact div_pos (mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hxy)
      (sub_neg.mpr (hxy.trans hyz))) hdx) (by positivity)
  · simp [Coincidence.Root, hf]
  · simp [Coincidence.Root, hf]
  · change 0 < deriv (fun s => poly m.freqSq m.ratio (γ / m.C) s / (s + γ / m.C)) z
    have hz' := hder z hdz
    simp only [Pi.mul_apply, sub_self, mul_zero, zero_add, sub_zero,
      one_mul, mul_one] at hz'
    simp_rw [hf]
    refine lt_of_lt_of_eq ?_ hz'.deriv.symm
    exact div_pos (mul_pos (mul_pos (sub_pos.mpr (hxy.trans hyz))
      (sub_pos.mpr hyz)) hdz) (by positivity)

/-- Start at just one resistance. Choose four separating points there.
The first relaxation rate is γ times a quantity tending to zero from
the positive-aperture side. No rate of convergence is used. -/
theorem local_three (h9 : 9 < m.ratio) (hi : γ ∈ interval m)
    (h : DiskData A m γ) (hs : Tendsto small (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ p in 𝓝 γ ×ˢ 𝓝[>] (0 : ℝ),
      Ordered (Simple (A p)) (p.1 / m.C) (p.1 * small p.2) := by
  obtain ⟨x, y, z, hx, hxy, hyz, _, hz, ha, hb, hc⟩ := disk_crossings h9 hi
  obtain ⟨l, hl, hlx⟩ := exists_between hx
  obtain ⟨u, hxu, huy⟩ := exists_between hxy
  obtain ⟨v, hyv, hvz⟩ := exists_between hyz
  obtain ⟨w, hzw, hw⟩ := exists_between hz
  have cross (s : ℝ) {d : Bool}
      (hr : Coincidence.Root m γ s ∧ Sign d (deriv (diskTest m γ) s))
      {S : Set ℝ} (hS : S ∈ 𝓝 s) :
      ∀ᶠ p in 𝓝 γ ×ˢ 𝓝[>] (0 : ℝ), ∃ t ∈ S, Simple (A p) t d := by
    have he := (h s hr.1).crossing (by simp only [diskTest, div_eq_zero_iff]; exact Or.inl hr.1)
      hr.2 hS
    rw [nhds_prod_eq] at he
    exact he.filter_mono (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
  have hγ : Tendsto Prod.fst (𝓝 γ ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 γ) := tendsto_fst
  have ht : Tendsto (fun p : ℝ × ℝ => -(p.1 * small p.2))
      (𝓝 γ ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, neg_zero, Function.comp_def] using
      (hγ.mul (hs.comp tendsto_snd)).neg
  filter_upwards [cross x ha (Ioo_mem_nhds hlx hxu), cross y hb (Ioo_mem_nhds huy hyv),
    cross z hc (Ioo_mem_nhds hvz hzw), ((hγ.div_const m.C).neg).eventually (gt_mem_nhds hl),
    ht.eventually (lt_mem_nhds hw)] with p h₁ h₂ h₃ hleft hright
  obtain ⟨a, ⟨ha₁, ha₂⟩, sa⟩ := h₁
  obtain ⟨b, ⟨hb₁, hb₂⟩, sb⟩ := h₂
  obtain ⟨c, ⟨hc₁, hc₂⟩, sc⟩ := h₃
  exact ⟨a, b, c, lt_trans hleft ha₁, ha₂.trans hb₁, hb₂.trans hc₁,
    hc₂.trans hright, hc₂.trans hw, sa, sb, sc⟩

/-- Uniform persistence for any compact subset of the overdamping interval.
The quantifier on δ precedes both aperture and resistance. -/
theorem uniform_three (h9 : 9 < m.ratio) (hJ : IsCompact J) (hi : J ⊆ interval m)
    (h : ∀ γ ∈ J, DiskData A m γ) (hs : Tendsto small (𝓝[>] 0) (𝓝 0)) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, ∀ γ ∈ J,
      Ordered (Simple (A (γ, ε))) (γ / m.C) (γ * small ε) :=
  compact_aperture (P := fun p => Ordered (Simple (A p)) (p.1 / m.C) (p.1 * small p.2))
    hJ fun _ hγ => local_three h9 (hi hγ) (h _ hγ) hs

section Sectors
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {B : ℝ → F →L[ℂ] F}

omit [CompleteSpace E] in
/-- The sine copy inherits the very same root, sign and simplicity.
The intertwining identity need only hold locally in the spectral variable. -/
theorem Simple.transport (h : Simple T s down) (U : E ≃ₗᵢ[ℂ] F)
    (he : ∀ᶠ t in 𝓝 s, ∀ v, B t (U v) = U (T t v)) :
    Simple B s down := by
  have hs := he.self_of_nhds
  have hk (v : E) : B s (U v) = 0 ↔ T s v = 0 := by rw [hs, map_eq_zero_iff _ U.injective]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨v, rfl⟩ := U.surjective x
    obtain ⟨w, rfl⟩ := U.surjective y
    change ⟪B s (U v), U w⟫_ℂ = ⟪U v, B s (U w)⟫_ℂ
    rw [hs, hs, U.inner_map_map, U.inner_map_map, h.symm.apply_clm]
  · let L := (compL ℂ F E F U.toLinearIsometry.toContinuousLinearMap) ∘L
      ((compL ℂ F E E).flip U.symm.toLinearIsometry.toContinuousLinearMap)
    apply ((L.restrictScalars ℝ).differentiableAt.comp s h.diff).congr_of_eventuallyEq
    filter_upwards [he] with t ht
    ext w
    change B t w = U (T t (U.symm w))
    rw [← ht, U.apply_symm_apply]
  · filter_upwards [he.filter_mono nhdsWithin_le_nhds, h.isolated] with t ht hi
    intro w
    obtain ⟨v, rfl⟩ := U.surjective w
    rw [ht, map_eq_zero_iff _ U.injective, map_eq_zero_iff _ U.injective]
    exact hi v
  · obtain ⟨v, hv, hker, hd, hl⟩ := h.witness
    refine ⟨U v, (map_ne_zero_iff _ U.injective).mpr hv, (hk _).mpr hker, ?_, ?_⟩
    · have htest : Connected.test B (U v) =ᶠ[𝓝 s] Connected.test T v := by
        filter_upwards [he] with t ht
        rw [Connected.test, Connected.test, ht, U.inner_map_map]
      rwa [htest.deriv_eq]
    · intro w
      obtain ⟨u, rfl⟩ := U.surjective w
      intro hw
      obtain ⟨a, rfl⟩ := hl u ((hk _).mp hw)
      exact ⟨a, map_smul U _ _⟩

omit [CompleteSpace E] in
/-- Pointwise use of full-space spectral exclusion, e.g. from the
codimension-one bound, and the isometric relation of the two harmonics. -/
theorem sectors {τ σ : ℝ} {spectrum : Set ℝ} (h : Ordered (Simple T) τ σ)
    (hg : Disjoint (Ioo (-τ) (-σ)) spectrum) (U : E ≃ₗᵢ[ℂ] F)
    (he : ∀ s ∈ Ioo (-τ) (-σ), ∀ v, B s (U v) = U (T s v)) :
    Ordered (fun s d => s ∉ spectrum ∧ Simple T s d ∧ Simple B s d) τ σ := by
  apply h.mono
  intro s hs d hd
  exact ⟨Set.disjoint_left.mp hg hs, hd, hd.transport U
    ((eventually_mem_set.mpr (isOpen_Ioo.mem_nhds hs)).mono he)⟩

/-- Uniform ordered roots in both sectors off the full-space spectrum.
A single positive aperture works even at both endpoints of a compact interval. -/
theorem uniform_sectors (h9 : 9 < m.ratio) (hJ : IsCompact J) (hi : J ⊆ interval m)
    (h : ∀ γ ∈ J, DiskData A m γ) (hs : Tendsto small (𝓝[>] 0) (𝓝 0))
    (spectrum : ℝ → ℝ → Set ℝ) (B : ℝ × ℝ → ℝ → F →L[ℂ] F)
    (U : E ≃ₗᵢ[ℂ] F)
    (hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ γ ∈ J,
      Disjoint (Ioo (-(γ / m.C)) (-(γ * small ε))) (spectrum ε γ) ∧
      ∀ s ∈ Ioo (-(γ / m.C)) (-(γ * small ε)), ∀ v,
        B (γ, ε) s (U v) = U (A (γ, ε) s v)) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, ∀ γ ∈ J,
      Ordered (fun s d => s ∉ spectrum ε γ ∧ Simple (A (γ, ε)) s d ∧ Simple (B (γ, ε)) s d)
        (γ / m.C) (γ * small ε) := by
  obtain ⟨δ, hd, hδ⟩ := uniform_three h9 hJ hi h hs
  obtain ⟨η, hη, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hg
  refine ⟨min δ η, lt_min hd hη, fun ε he γ hγ => ?_⟩
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp he.2
  obtain ⟨hgap, heq⟩ := hsub (show ε ∈ Ioo 0 η from ⟨he.1, h₂⟩) γ hγ
  exact sectors (hδ ε ⟨he.1, h₁⟩ γ hγ) hgap U heq

omit [CompleteSpace E] in
/-- A reducing inclusion preserves the fixed-vector signature. -/
theorem Simple.embed (h : Simple T s down) (U : E →ₗᵢ[ℂ] F)
    (he : ∀ᶠ t in 𝓝 s, ∀ v, B t (U v) = U (T t v)) :
    ∃ v, U v ≠ 0 ∧ B s (U v) = 0 ∧ Sign down (deriv (Connected.test B (U v)) s) := by
  obtain ⟨v, hv, hk, hd, _⟩ := h.witness
  have htest : Connected.test B (U v) =ᶠ[𝓝 s] Connected.test T v := by
    filter_upwards [he] with t ht
    rw [Connected.test, Connected.test, ht, U.inner_map_map]
  exact ⟨v, (map_ne_zero_iff _ U.injective).mpr hv, by rw [he.self_of_nhds, hk, map_zero],
    by rwa [htest.deriv_eq]⟩

omit [CompleteSpace E] in
/-- With orthogonal reducing inclusions the common roots have at least
two nonzero orthogonal kernel directions in the full pencil. In particular
the middle root gives the negative signature used by Connected. -/
theorem full_space {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {τ σ : ℝ} {spectrum : Set ℝ} {P : ℝ → W →L[ℂ] W}
    (h : Ordered (fun s d => s ∉ spectrum ∧ Simple T s d ∧ Simple B s d) τ σ)
    (U : E →ₗᵢ[ℂ] W) (V : F →ₗᵢ[ℂ] W) (ho : ∀ v w, ⟪U v, V w⟫_ℂ = 0)
    (he : ∀ t ∈ Ioo (-τ) (-σ),
      (∀ v, P t (U v) = U (T t v)) ∧ (∀ w, P t (V w) = V (B t w))) :
    Ordered (fun s d => s ∉ spectrum ∧ ∃ v w, v ≠ 0 ∧ w ≠ 0 ∧ ⟪v, w⟫_ℂ = 0 ∧
      P s v = 0 ∧ P s w = 0 ∧ Sign d (deriv (Connected.test P v) s) ∧
      Sign d (deriv (Connected.test P w) s)) τ σ ∧ Connected.Negative P spectrumᶜ := by
  suffices hp : Ordered (fun s d => s ∉ spectrum ∧ ∃ v w, v ≠ 0 ∧ w ≠ 0 ∧ ⟪v, w⟫_ℂ = 0 ∧
      P s v = 0 ∧ P s w = 0 ∧ Sign d (deriv (Connected.test P v) s) ∧
      Sign d (deriv (Connected.test P w) s)) τ σ by
    refine ⟨hp, ?_⟩
    obtain ⟨_, y, _, _, _, hyz, _, hz, _, ⟨hy, v, _, hv, _, _, hk, _, hd, _⟩, _⟩ := hp
    exact ⟨y, hy, hyz.trans hz, v, hv, hk, hd⟩
  apply h.mono
  rintro s hs d ⟨hreg, ha, hb⟩
  have hn := (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds hs)).mono he
  obtain ⟨v, hv, hvk, hvd⟩ := ha.embed U (B := P) (hn.mono fun _ ht => ht.1)
  obtain ⟨w, hw, hwk, hwd⟩ := hb.embed V (B := P) (hn.mono fun _ ht => ht.2)
  exact ⟨hreg, U v, V w, hv, hw, ho v w, hvk, hwk, hvd, hwd⟩

end Sectors

/-! ## The resistance-dependent resolvent -/

section Resolvent
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R : E →L[ℂ] E) (G : E →L[ℂ] H) (g : ℝ)

/-- The resistance factor outside the resolvent varies as well. -/
theorem operator_analytic {D : H →L[ℂ] H} (hu : IsUnit (1 + r • D)) :
    AnalyticAt ℝ (fun p : (ℝ × (H →L[ℂ] H)) × ℝ =>
      Schur.operator R G g p.1.1 (p.1.2, p.2)) ((γ, D), r) := by
  let x := ((γ, D), r)
  have hγ : AnalyticAt ℝ (fun p => p.1.1) x :=
    (analyticAt_fst (𝕜 := ℝ) (p := x.1)).comp analyticAt_fst
  have hD : AnalyticAt ℝ (fun p => p.1.2) x :=
    (analyticAt_snd (𝕜 := ℝ) (p := x.1)).comp analyticAt_fst
  have ha : AnalyticAt ℝ (fun p => 1 + p.2 • p.1.2) x :=
    analyticAt_const.add (analyticAt_snd.smul hD)
  have hi : AnalyticAt ℝ (fun p => Ring.inverse (1 + p.2 • p.1.2)) x :=
    (analyticAt_inverse (𝕜 := ℝ) hu.unit).comp_of_eq ha rfl
  let L := (compL ℂ E H E (adjoint G)) ∘L ((compL ℂ E H H).flip G)
  have hL : AnalyticAt ℝ L (D * Ring.inverse (1 + r • D)) :=
    (L.analyticAt _).restrictScalars
  have hq := hL.comp_of_eq (hD.mul hi) rfl
  exact ((analyticAt_const (v := g • (1 : E →L[ℂ] E))).add
    ((analyticAt_snd.pow 2).smul (analyticAt_const (v := R)))).sub
      (((analyticAt_const (v := g)).mul hγ).smul hq)

private theorem regular_pair {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : ℝ → V} (hL : ContinuousAt L 0) (r : ℝ) :
    Schur.Regular (fun t s => (L t, s)) r := by
  constructor
  · exact (hL.comp (f := Prod.fst) continuousAt_fst).prodMk_nhds continuousAt_snd
  · exact Eventually.of_forall fun _ => hL.prodMk_nhds continuousAt_const
  · exact Eventually.of_forall fun p => (differentiableAt_const (L p.1)).prodMk differentiableAt_id
  · have he : (fun p : ℝ × ℝ => deriv (fun s => (L p.1, s)) p.2) =
        fun _ => (0, (1 : ℝ)) := by
      funext p
      exact ((hasDerivAt_const p.2 (L p.1)).prodMk (hasDerivAt_id' p.2)).deriv
    rw [he]
    exact continuousAt_const

variable {K : ℝ → H →L[ℂ] H} {R G g}

omit [CompleteSpace H] in
theorem scaled_bound (hg : 0 < γ) (hK : ‖K 0‖ ≤ m.C)
    (hr : r ∈ Ioo (-(γ / m.C)) 0) : |r| * ‖γ⁻¹ • K 0‖ < 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hg]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hK (inv_nonneg.mpr hg.le)) (abs_nonneg r)) ?_
  rw [abs_of_neg hr.2, ← div_eq_inv_mul, ← mul_div_assoc, div_lt_one hg]
  exact (lt_div_iff₀ m.C_pos).mp (neg_lt.mp hr.1)

/-- A norm bound at the fundamental mode supplies a unit usable for all modes. -/
theorem resolvent_unit {D : H →L[ℂ] H} (hr : |r| * ‖D‖ < 1) : IsUnit (1 + r • D) := by
  have hn : ‖-(r • D)‖ < 1 := by rw [norm_neg, norm_smul, Real.norm_eq_abs]; exact hr
  simpa only [Units.val_oneSub, sub_neg_eq_add] using (Units.oneSub _ hn).isUnit

/-- For the printed pencil, only one-sided norm convergence of the
unscaled compliance is needed. This proves all the local regularity,
including the derivative limit along simultaneous perturbations. -/
theorem aperture_atRoot {e : E} {b : ℝ} (he : ‖e‖ = 1) (hb : 0 < b)
    (hg : 0 < g) (hγ : 0 < γ) (hR : IsSelfAdjoint R) (hc : IsCompactOperator R)
    (hk : Tendsto K (𝓝[>] 0) (𝓝 (K 0))) (hs : ∀ ε ≥ 0, IsSelfAdjoint (K ε))
    (h0 : IsCompactOperator (K 0)) (hr : |r| * ‖γ⁻¹ • K 0‖ < 1)
    (hker : ∀ v, pencil R G g K (γ, 0) r v = 0 → ∃ a : ℂ, v = a • e)
    (hdiag : ∀ᶠ s in 𝓝 r, pencil R G g K (γ, 0) s e = ((f s / b : ℝ) : ℂ) • e) :
    AtRoot (pencil R G g K) γ r f := by
  have hu := resolvent_unit hr
  intro q hq hcont
  let L := fun t => ((q t).1, (q t).1⁻¹ • K |(q t).2|)
  have hL : ContinuousAt L 0 := by
    have hK : ContinuousAt (fun t => K |(q t).2|) 0 :=
      (show ContinuousAt (fun ε => K |ε|) (q 0).2 by
        rw [hq]; exact Schur.even_continuous hk).comp (f := fun t => (q t).2) hcont.snd
    exact hcont.fst.prodMk_nhds ((hcont.fst.inv₀ (by rw [hq]; exact hγ.ne')).smul hK)
  refine ⟨e, b, he, hb, ?_, ?_, ?_, by rwa [hq], by rwa [hq]⟩
  · have hi : IsUnit (1 + r • (L 0).2) := by simpa only [L, hq, abs_zero] using hu
    exact (regular_pair hL r).comp (operator_analytic R G g (γ := (L 0).1) hi)
  · exact Eventually.of_forall fun p => Schur.operator_symmetric R G g _ hR
      ((IsSelfAdjoint.all _).smul (hs _ (abs_nonneg _))) _
  · simp only [pencil, hq, abs_zero]
    exact (Schur.operator_fredholm R G g γ hg hc (h0.smul γ⁻¹) r).isClosed_range

/-- The unbaffled reference eigenvalue is a valid Schur normalization. -/
theorem free_pos (m : Mode) : 0 < m.free :=
  pos_of_mul_pos_right (m.frequency ▸ mul_pos (zero_lt_one.trans m.ratio_gt) m.freqSq_pos)
    m.hg.le

/-- The only root-specific operator inputs are the reference kernel
containment and the local diagonal law, each at aperture zero. -/
theorem aperture_data {e : E} (he : ‖e‖ = 1) (hγ : 0 < γ)
    (hR : IsSelfAdjoint R) (hc : IsCompactOperator R)
    (hk : Tendsto K (𝓝[>] 0) (𝓝 (K 0))) (hs : ∀ ε ≥ 0, IsSelfAdjoint (K ε))
    (h0 : IsCompactOperator (K 0)) (hK : ‖K 0‖ ≤ m.C)
    (hker : ∀ r, Coincidence.Root m γ r → ∀ v,
      pencil R G m.g K (γ, 0) r v = 0 → ∃ a : ℂ, v = a • e)
    (hdiag : ∀ s ∈ Ioo (-(γ / m.C)) 0,
      pencil R G m.g K (γ, 0) s e = ((diskTest m γ s / m.free : ℝ) : ℂ) • e) :
    DiskData (pencil R G m.g K) m γ := by
  intro r hr
  have hi := hr.mem hγ
  exact aperture_atRoot he (free_pos m) m.hg hγ hR hc hk hs h0 (scaled_bound hγ hK hi)
    (hker r hr) ((eventually_mem_set.mpr (isOpen_Ioo.mem_nhds hi)).mono hdiag)

/-- The closed-subinterval version for the resolvent pencil.
The comparison at the left and right endpoints is strict only against
the two critical resistances. The conclusion includes both endpoints. -/
theorem aperture_interval {e : E} {a b : ℝ} (h9 : 9 < m.ratio)
    (ha : low m.freqSq m.ratio m.C < a) (hb : b < high m.freqSq m.ratio m.C)
    (he : ‖e‖ = 1) (hR : IsSelfAdjoint R) (hc : IsCompactOperator R)
    (hk : Tendsto K (𝓝[>] 0) (𝓝 (K 0))) (hs : ∀ ε ≥ 0, IsSelfAdjoint (K ε))
    (h0 : IsCompactOperator (K 0)) (hK : ‖K 0‖ ≤ m.C)
    (hker : ∀ γ ∈ Icc a b, ∀ r, Coincidence.Root m γ r → ∀ v,
      pencil R G m.g K (γ, 0) r v = 0 → ∃ z : ℂ, v = z • e)
    (hdiag : ∀ γ ∈ Icc a b, ∀ s ∈ Ioo (-(γ / m.C)) 0,
      pencil R G m.g K (γ, 0) s e = ((diskTest m γ s / m.free : ℝ) : ℂ) • e)
    (ht : Tendsto small (𝓝[>] 0) (𝓝 0)) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, ∀ γ ∈ Icc a b,
      Ordered (Simple (pencil R G m.g K (γ, ε))) (γ / m.C) (γ * small ε) := by
  refine uniform_three h9 isCompact_Icc (Icc_subset_Ioo ha hb) (fun γ hγ => ?_) ht
  exact aperture_data he (((m.interval h9).1.trans ha).trans_le hγ.1) hR hc hk hs h0 hK
    (hker γ hγ) (hdiag γ hγ)

private theorem disk_scalar (hs : -(γ / m.C) < s) :
    m.g + s ^ 2 * m.free⁻¹ - m.g * γ * ((s + γ / m.C)⁻¹ * fluxSq m) =
      diskTest m γ s / m.free := by
  have hc := m.C_pos
  have hf := free_pos m
  have hpos : 0 < s * m.C + γ := by
    linarith [(lt_div_iff₀ hc).mp (neg_lt.mp hs)]
  rw [diskTest, poly, m.frequency, Disk.Mode.freqSq, fluxSq]
  field_simp [hpos.ne']
  ring

/-- The response on a single flux eigenvector given an invertible resolvent. -/
theorem response_mode {w : H} (hγ : 0 < γ) (hu : IsUnit (1 + s • γ⁻¹ • K 0))
    (hs : s ∈ Ioo (-(γ / m.C)) 0) (hw : K 0 w = m.C • w) :
    let D := γ⁻¹ • K 0
    (D * Ring.inverse (1 + s • D)) w = (s + γ / m.C)⁻¹ • w := by
  intro D
  have hc := m.C_pos
  have hp : 0 < s + γ / m.C := by linarith [hs.1]
  change IsUnit (1 + s • D) at hu
  have hd : D w = (γ⁻¹ * m.C) • w := by
    change γ⁻¹ • K 0 w = _
    rw [hw, smul_smul]
  let z := (s + γ / m.C)⁻¹ * (γ / m.C)
  have h₁ : z * (γ⁻¹ * m.C) = (s + γ / m.C)⁻¹ := by unfold z; field_simp
  have h₂ : z + s * (s + γ / m.C)⁻¹ = 1 := by
    unfold z
    rw [mul_comm _ (γ / m.C), ← add_mul, add_comm, mul_inv_cancel₀ hp.ne']
  have hsol : (1 + s • D) (z • w) = w := by
    change z • w + s • D (z • w) = w
    rw [LinearMapClass.map_smul_of_tower, hd, smul_smul z, h₁, smul_smul, ← add_smul, h₂, one_smul]
  have hinv : Ring.inverse (1 + s • D) w = z • w := by
    apply (isUnit_iff_bijective.mp hu).injective
    rw [hsol]
    change ((1 + s • D) * Ring.inverse (1 + s • D)) w = w
    rw [Ring.mul_inverse_cancel _ hu]
    rfl
  change D (Ring.inverse (1 + s • D) w) = _
  rw [hinv, LinearMapClass.map_smul_of_tower, hd, smul_smul, h₁]

/-- The same global resolvent unit works even when the current mode
has smaller compliance than the operator norm. -/
theorem modal_diagonal_unit {e : E} (hγ : 0 < γ) (hu : IsUnit (1 + s • γ⁻¹ • K 0))
    (hR : R e = m.free⁻¹ • e) (hw : K 0 (G e) = m.C • G e)
    (hG : adjoint G (G e) = fluxSq m • e) (hs : s ∈ Ioo (-(γ / m.C)) 0) :
    pencil R G m.g K (γ, 0) s e = ((diskTest m γ s / m.free : ℝ) : ℂ) • e := by
  have hone : (1 : E →L[ℂ] E) e = e := rfl
  simp only [pencil, abs_zero, Schur.operator, sub_apply, add_apply,
    smul_apply, hone, comp_apply, hR]
  rw [response_mode hγ hu hs hw, LinearMapClass.map_smul_of_tower, hG, smul_smul,
    smul_smul, smul_smul, mul_assoc (m.g * γ), ← add_smul, ← sub_smul, disk_scalar hs.1,
    Complex.coe_smul]

/-- A sufficient modal calculation for the diagonal-law argument of
`aperture_data`. It only concerns the chosen reference vector. -/
theorem modal_diagonal {e : E} (hγ : 0 < γ) (hK : ‖K 0‖ ≤ m.C)
    (hR : R e = m.free⁻¹ • e) (hw : K 0 (G e) = m.C • G e)
    (hG : adjoint G (G e) = fluxSq m • e) (hs : s ∈ Ioo (-(γ / m.C)) 0) :
    pencil R G m.g K (γ, 0) s e = ((diskTest m γ s / m.free : ℝ) : ℂ) • e :=
  modal_diagonal_unit hγ (resolvent_unit (scaled_bound hγ hK hs)) hR hw hG hs

end Resolvent

/-! ## A one-mode example with varying compliance -/

namespace Example

private theorem real_identity (a : ℝ) : IsSelfAdjoint (a • (1 : E →L[ℂ] E)) :=
  (IsSelfAdjoint.all a).smul (IsSelfAdjoint.one _)

def R (m : Mode) : ℂ →L[ℂ] ℂ := m.free⁻¹ • (1 : ℂ →L[ℂ] ℂ)

def G (m : Mode) : ℂ →L[ℂ] ℂ := Real.sqrt (fluxSq m) • (1 : ℂ →L[ℂ] ℂ)

def K (m : Mode) (ε : ℝ) : ℂ →L[ℂ] ℂ := (m.C / (1 + |ε|)) • (1 : ℂ →L[ℂ] ℂ)

def family (m : Mode) := pencil (R m) (G m) m.g (K m)

theorem data (hγ : 0 < γ) (m : Mode) : DiskData (family m) m γ := by
  have hc : ContinuousAt (K m) 0 := by
    unfold K
    fun_prop (disch := positivity)
  have h0 : K m 0 = m.C • (1 : ℂ →L[ℂ] ℂ) := by simp [K]
  have hn : ‖K m 0‖ ≤ m.C := by simp [h0, norm_smul, abs_of_pos m.C_pos]
  have hgg : adjoint (G m) (G m 1) = fluxSq m • (1 : ℂ) := by
    have hsa : IsSelfAdjoint (G m) := real_identity _
    have hp : 0 ≤ fluxSq m := by
      have hd : m.rigid ≤ m.free := by
        rw [← m.stiffness_jump]
        exact le_add_of_nonneg_right (div_nonneg (by positivity) m.C_pos.le)
      exact div_nonneg (sub_nonneg.mpr hd) (mul_pos m.C_pos (free_pos m)).le
    rw [hsa.adjoint_eq]
    change Real.sqrt (fluxSq m) • Real.sqrt (fluxSq m) • (1 : ℂ) = _
    rw [smul_smul, Real.mul_self_sqrt hp]
  refine aperture_data (e := (1 : ℂ)) (R := R m) (G := G m) (K := K m) norm_one hγ
    (real_identity _)
    (isCompactOperator_of_locallyCompactSpace_dom _) hc.continuousWithinAt
    (fun _ _ => real_identity _)
    (isCompactOperator_of_locallyCompactSpace_dom _) hn
    (fun _ _ v _ => ⟨v, by simp⟩) ?_
  exact fun _ hs => modal_diagonal hγ hn rfl (by rw [h0]; rfl) hgg hs

/-- Model relaxation points, one vanishing and one receding as the aperture opens. -/
def excluded (m : Mode) (ε γ : ℝ) : Set ℝ := {-(γ * ε), -(γ / m.C * (1 + ε))}

theorem compact (h9 : 9 < m.ratio) (hJ : IsCompact J) (hi : J ⊆ interval m) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, ∀ γ ∈ J,
      Ordered (fun s d => s ∉ excluded m ε γ ∧ Simple (family m (γ, ε)) s d)
        (γ / m.C) (γ * ε) := by
  have hg (γ : ℝ) (hγ : γ ∈ J) := (m.interval h9).1.trans (hi hγ).1
  obtain ⟨δ, hd, h⟩ := uniform_three h9 hJ hi (fun γ hγ => data (hg γ hγ) m)
    (small := id) (tendsto_id.mono_left nhdsWithin_le_nhds)
  refine ⟨δ, hd, fun ε he γ hγ => (h ε he γ hγ).mono ?_⟩
  intro s hs d hsd
  refine ⟨?_, hsd⟩
  have hpos := mul_pos (div_pos (hg γ hγ) m.C_pos) he.1
  simp only [excluded, mem_insert_iff, mem_singleton_iff]
  exact not_or.mpr ⟨hs.2.ne, ne_of_gt (by linarith [hs.1])⟩

/-- Exact example with k = g = 1, H = 3 and spread 11. The middle
third of the resistance interval is nondegenerate. -/
theorem spread_eleven :
    ∃ m : Mode, m.k = 1 ∧ m.H = 3 ∧ m.g = 1 ∧ m.ratio = 11 ∧
      ∃ a b : ℝ, 0 < a ∧ a < b ∧ Icc a b ⊆ interval m ∧
        ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, ∀ γ ∈ Icc a b,
          Ordered (fun s d => s ∉ excluded m ε γ ∧ Simple (family m (γ, ε)) s d)
            (γ / m.C) (γ * ε) := by
  obtain ⟨m, hk, hH, hg, _, hr⟩ := Mode.realize (k := 1) (H := 3) (g := 1) (κ := 11)
    one_pos (by norm_num) one_pos (by norm_num)
  have h9 : 9 < m.ratio := by rw [hr]; norm_num
  obtain ⟨hl, hu, _⟩ := m.interval h9
  let l := low m.freqSq m.ratio m.C
  let u := high m.freqSq m.ratio m.C
  have ha : l < (2 * l + u) / 3 := by unfold l u; linarith
  have hb : (l + 2 * u) / 3 < u := by unfold l u; linarith
  have hi := Icc_subset_Ioo ha hb
  exact ⟨m, hk, hH, hg, hr, _, _, hl.trans ha, by linarith, hi, compact h9 isCompact_Icc hi⟩

end Example

end Sloshing.Uniform
