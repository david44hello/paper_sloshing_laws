-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Perforation
public import Sloshing.OperatorBarrier

public import Sloshing.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace

namespace Sloshing.Threshold
open Disk Connected

/-!
## The infimum from the two normalizations

Every member of the class uses a fixed full-space pencil and energy
quotient. The lower bound uses the rigid normalization, possibly in
different coordinates. For the upper bound it suffices to identify the
cosine harmonic in each perforated disk. Neither scalar reductions nor
the eventual spread bound are inputs.
-/

variable {Y W H : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : Class Y W} {j : Y} {γ : ℝ}

variable {A : Energies P}

theorem lower (L : Rigid A j γ H) (h : Negative (P.operator j γ) (P.regular j γ)) :
    9 ≤ P.spread j := by
  obtain ⟨r, hr, hn, v, hv, hk, hd⟩ := h
  obtain ⟨u, hu, rfl⟩ : ∃ u > 0, r = -u := ⟨-r, neg_pos.mpr hn, by simp⟩
  have ht := L.model _ hr
  let Q := Master.pencil L.K L.C L.R L.g
  let w := L.U v
  have he : Q (↑(-u) : ℂ) w = 0 := by
    apply ext_inner_left ℂ
    intro x
    obtain ⟨y, rfl⟩ := L.U.surjective x
    exact (ht.self_of_nhds y v).symm.trans (by rw [hk, inner_zero_right, inner_zero_right])
  have hs := OperatorBarrier.signature_estimate hu L.positive L.compliance L.gravity
    (L.regular _ hr) (v := w) (by simpa using he)
  have hdiff := (Master.pencil_analytic L.K L.C L.R L.g (L.regular _ hr)).differentiableAt.hasDerivAt
  let f := (innerSL ℂ w).comp (ContinuousLinearMap.apply ℂ W w)
  have hf : HasDerivAt (fun z : ℂ => ⟪w, Q z w⟫_ℂ)
      ⟪w, deriv Q (↑(-u) : ℂ) w⟫_ℂ (↑(-u) : ℂ) :=
    f.hasFDerivAt.comp_hasDerivAt _ hdiff
  have ht' : test (P.operator j γ) v =ᶠ[𝓝 (-u)] fun s : ℝ => (⟪w, Q s w⟫_ℂ).re :=
    ht.mono fun _ h => congrArg Complex.re (h v v)
  rw [ht'.deriv_eq, hf.real_of_complex.deriv] at hd
  have hn' := lt_of_le_of_lt hs (mul_neg_of_pos_of_neg hu hd)
  have hneg := neg_of_mul_neg_right hn' L.gravity.le
  refine le_trans ?_ ((A.ratio j).1 (show A.free j v / A.rigid j v ∈
    {r | ∃ x ≠ 0, r = A.free j x / A.rigid j x} from ⟨v, hv, rfl⟩))
  rw [le_div_iff₀ (A.pos j v hv), L.total, L.base]
  unfold w at hneg
  linarith

omit [CompleteSpace W] in
theorem upper {κ : Type*} {full : Cylinder κ} {i : κ}
    (hk : ∀ q, full.k i ≤ full.k q) (h : Restriction A j full) :
    P.spread j ≤ (full.mode i).ratio := by
  apply (A.ratio j).2
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨w, L, hw, hf, hl, hr⟩ := h v hv
  exact (div_le_iff₀ (A.pos j v hv)).mpr
    (Radial.annular_comparison full.hd full.hH (full.hk i) full.k w hk hw hf hl hr)

variable {ι κ E X D V : Type*} {Z B : ℝ → Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [∀ r, NormedAddCommGroup (Z r)] [∀ r, InnerProductSpace ℂ (Z r)] [∀ r, CompleteSpace (Z r)]
    [∀ r, NormedAddCommGroup (B r)] [∀ r, InnerProductSpace ℂ (B r)] [∀ r, CompleteSpace (B r)]
    {m : Mode}

omit [CompleteSpace W] in
/-- The aperture can be chosen uniformly on a compact interior resistance interval. -/
theorem window (L : Disks A m ι κ E H X D V Z B)
    (h9 : 9 < m.ratio) {a b : ℝ} (ha : low m.freqSq m.ratio m.C < a)
    (hab : a < b) (hb : b < high m.freqSq m.ratio m.C) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), P.spread (L.index ε) ≤ m.ratio ∧
      ∀ γ ∈ Icc a b, Negative (P.operator (L.index ε) γ) (P.regular (L.index ε) γ) := by
  have h := Perforation.trace_interval L.core L.J L.e (c := L.c) (k := L.i)
    (G := L.G) (T := L.T) L.I L.trace L.lowest (by rwa [L.main])
    (by rwa [L.main]) hab (by rwa [L.main]) L.adj L.compact L.compactJ
    (by rw [L.main]; exact L.norm) L.reference L.jump L.flux L.first
    (by rw [L.global, L.main]) L.pos L.gluing L.compare
  rw [L.main] at h
  filter_upwards [h.2, L.energy, L.identify] with ε hs he hi
  refine ⟨(upper L.first he).trans_eq (congrArg Mode.ratio L.global), ?_⟩
  intro γ hγ
  obtain ⟨hr, ht⟩ := hi γ (((m.interval h9).1.trans ha).trans_le hγ.1)
  obtain ⟨x,y,z,hx,hxy,hyz,hz,hn,_,⟨hy,hs'⟩,_⟩ := hs γ hγ
  have hy' : y ∈ Ioo (-(γ / m.C)) (-(γ * Gap.first (L.T ε))) :=
    ⟨hx.trans hxy, hyz.trans hz⟩
  obtain ⟨v,hv,hker,hd⟩ := hs'.embed L.inclusion (B := P.operator (L.index ε) γ)
    ((eventually_mem_set.mpr (isOpen_Ioo.mem_nhds hy')).mono ht)
  rw [hr]
  exact ⟨y,hy,hyz.trans hn,_,hv,hker,hd⟩

/-- One family at each depth of disk spread above nine suffices. The regular
signature test and the persistence of a negative direction are conclusions
of the operator calculations on the supplied geometric data. -/
theorem infimum {k h g : ℝ} (hk : 0 < k) (hh : 0 < h) (hg : 0 < g)
    (rigid : ∀ j γ, 0 < γ → Nonempty (Rigid A j γ H))
    (disks : ∀ m : Mode, m.k = k → m.H = h → m.g = g → 9 < m.ratio →
      Nonempty (Disks A m ι κ E H X D V Z B)) :
    (spreads P).Nonempty ∧ IsGLB (spreads P) 9 ∧ sInf (spreads P) = 9 := by
  have close (δ : ℝ) (hδ : 0 < δ) : ∃ x ∈ spreads P, x < 9 + δ := by
    obtain ⟨m, hmk, hmh, hmg, ⟨h9, hm⟩, _⟩ := Mode.arbitrarily_close hk hh hg hδ
    obtain ⟨L⟩ := disks m hmk hmh hmg h9
    obtain ⟨hp, hi, _⟩ := m.interval h9
    obtain ⟨a,ha,ha'⟩ := exists_between hi
    obtain ⟨b,hab,hb⟩ := exists_between ha'
    obtain ⟨ε,he,hn⟩ := (window L h9 ha hab hb).exists
    exact ⟨_, ⟨L.index ε, rfl, a, hp.trans ha, hn a ⟨le_rfl, hab.le⟩⟩, he.trans_lt hm⟩
  obtain ⟨x, hx, _⟩ := close 1 one_pos
  have hne : (spreads P).Nonempty := ⟨x, hx⟩
  have hglb : IsGLB (spreads P) 9 := by
    constructor
    · rintro _ ⟨j,rfl,γ,hγ,hneg⟩
      obtain ⟨L⟩ := rigid j γ hγ
      exact lower L hneg
    · intro b hb
      by_contra! h'
      obtain ⟨q, hq, he⟩ := close _ (sub_pos.mpr h')
      linarith [show b ≤ q from hb hq]
  exact ⟨hne, hglb, hglb.sInf_eq⟩

end Sloshing.Threshold
