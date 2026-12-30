-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Assembly
public import Sloshing.Uniform
public import Sloshing.Gap

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Sloshing

/-! # Real crossings with a full-space relaxation gap

The horizontal spectral family on a reducing harmonic has a simple
first mode. The spectral family used for the jump comparison is the
full horizontal family, which need not have a simple first mode. -/

namespace Annulus
open Disk Connected
open scoped InnerProductSpace

variable {ι κ E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : Cylinder ι} {i : ι} (e : HilbertBasis ι ℂ E)
    {R : E →L[ℂ] E} {G : E →L[ℂ] H} {K : ℝ → H →L[ℂ] H}
    {a b : ℝ}

/-- Diagonalising the reference operator at every wavenumber uses a
single resolvent for the fundamental disk, including for higher modes. -/
theorem diagonal (hk : ∀ q, q ≠ i → c.k i < c.k q)
    (hn : ‖K 0‖ ≤ (c.mode i).C)
    (hdiag : ∀ q, R (e q) = (c.mode q).free⁻¹ • e q)
    (hw : ∀ q, K 0 (G (e q)) = (c.mode q).C • G (e q))
    (hf : ∀ q, ContinuousLinearMap.adjoint G (G (e q)) = Uniform.fluxSq (c.mode q) • e q)
    {γ s : ℝ} (hg : 0 < γ) (hs : s ∈ Ioo (-(γ / (c.mode i).C)) 0) (q : ι) :
    Uniform.pencil R G c.g K (γ,0) s (e q) =
      ((diskTest (c.mode q) γ s / (c.mode q).free : ℝ) : ℂ) • e q := by
  have hnorm : ‖-(s • γ⁻¹ • K 0)‖ < 1 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs]
    exact Uniform.scaled_bound hg hn hs
  have hu : IsUnit (1 + s • γ⁻¹ • K 0) := by
    simpa using (Units.oneSub _ hnorm).isUnit
  have hq : s ∈ Ioo (-(γ / (c.mode q).C)) 0 :=
    ⟨by linarith [Assembly.separated hk hg hs.1 q], hs.2⟩
  exact Uniform.modal_diagonal_unit (m := c.mode q) hg hu (hdiag q) (hw q) (hf q) hq

private theorem one_kernel (hk : ∀ j, j ≠ i → c.k i < c.k j)
    (hR : IsSelfAdjoint R) (hs : IsSelfAdjoint (K 0))
    {γ r : ℝ} (hg : 0 < γ) (hz : Coincidence.Root (c.mode i) γ r)
    (diag : ∀ j, Uniform.pencil R G c.g K (γ,0) r (e j) =
      ((diskTest (c.mode j) γ r / (c.mode j).free : ℝ) : ℂ) • e j) :
    ∀ v, Uniform.pencil R G c.g K (γ,0) r v = 0 → ∃ z : ℂ, v = z • e i := by
  have h : diskTest (c.mode i) γ r = 0 := by
    unfold diskTest
    exact div_eq_zero_iff.mpr (Or.inl hz)
  have hs' : (Uniform.pencil R G c.g K (γ,0) r).toLinearMap.IsSymmetric := by
    simp only [Uniform.pencil, abs_zero]
    exact Schur.operator_symmetric R G c.g γ hR ((IsSelfAdjoint.all _).smul hs) r
  exact Assembly.disk_kernel e hk hg (hz.mem hg).1 h hs' diag

variable {A B : ℝ → Type*}
  [∀ r, NormedAddCommGroup (A r)] [∀ r, InnerProductSpace ℂ (A r)] [∀ r, CompleteSpace (A r)]
  [∀ r, NormedAddCommGroup (B r)] [∀ r, InnerProductSpace ℂ (B r)] [∀ r, CompleteSpace (B r)]
  {T : ∀ r, A r →L[ℂ] B r}
  {D V : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Corollary 1 for an annular family with a diagonal disk limit.
The three real kernel crossings have a common aperture bound over
the entire closed resistance interval. Each is regular relative to the
full jump operator, including the lower-chamber mode. -/
theorem interval {full : Cylinder κ} {j : κ} {Ω : Set Gap.Space} {radius : ℝ}
    (hk : ∀ q, q ≠ i → c.k i < c.k q)
    (h9 : 9 < (c.mode i).ratio)
    (ha : low (c.mode i).freqSq (c.mode i).ratio (c.mode i).C < a)
    (hab : a < b)
    (hb : b < high (c.mode i).freqSq (c.mode i).ratio (c.mode i).C)
    (hR : IsSelfAdjoint R) (hc : IsCompactOperator R)
    (hl : Tendsto K (𝓝[>] 0) (𝓝 (K 0))) (hs : ∀ ε ≥ 0, IsSelfAdjoint (K ε))
    (h0 : IsCompactOperator (K 0)) (hn : ‖K 0‖ ≤ (c.mode i).C)
    (hdiag : ∀ q, R (e q) = (c.mode q).free⁻¹ • e q)
    (hw : ∀ q, K 0 (G (e q)) = (c.mode q).C • G (e q))
    (hf : ∀ q, ContinuousLinearMap.adjoint G (G (e q)) = Uniform.fluxSq (c.mode q) • e q)
    (hk' : ∀ q, full.k j ≤ full.k q) (hm : (full.mode j).C = (c.mode i).C)
    (hrad : 0 < radius) (ht : ∀ᶠ r in 𝓝[>] (0 : ℝ), Gap.Gluing (T r) Ω radius r)
    (hj : ∀ᶠ r in 𝓝[>] (0 : ℝ), IsCompactOperator (T r) ∧
      Nonempty (Gap.Comparison (T r) full D V)) :
    (Ioo a b).Nonempty ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ γ ∈ Icc a b,
      Uniform.Ordered (fun s d => s ∉ Gap.fullSpectrum (T ε) γ ∧
        Uniform.Simple (Uniform.pencil R G c.g K (γ,ε)) s d)
        (γ / (c.mode i).C) (γ * Gap.first (T ε)) := by
  have hsmall : Tendsto (fun t => Gap.first (T t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (Gap.first_relaxation hrad ht zero_lt_one).2.1
  have hg (γ) (hγ : γ ∈ Icc a b) : 0 < γ :=
    (((c.mode i).interval h9).1.trans ha).trans_le hγ.1
  obtain ⟨δ, hδ, Hδ⟩ := Uniform.aperture_interval h9 ha hb (e.orthonormal.1 i)
    hR hc hl hs h0 hn (G := G)
    (fun γ hγ r hr => one_kernel e hk hR (hs 0 le_rfl) (hg γ hγ) hr
      (diagonal e hk hn hdiag hw hf (hg γ hγ) (hr.mem (hg γ hγ))))
      (fun γ hγ s hs => diagonal e hk hn hdiag hw hf (hg γ hγ) hs i) hsmall
  refine ⟨Set.nonempty_Ioo.mpr hab, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ, Gap.full_gap hk' hrad ht hj] with ε hε hgap
  intro γ hγ
  have h := (hgap γ (hg γ hγ)).2.2.2
  rw [hm] at h
  exact (Hδ ε hε γ hγ).mono (fun _ hmem _ hd => ⟨Set.disjoint_left.mp h hmem, hd⟩)

end Annulus

end Sloshing
