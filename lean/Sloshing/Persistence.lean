-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Definitions

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
namespace Sloshing

namespace Persistence

variable {f : ℝ → ℝ → ℝ} {r : ℝ}

/-- Real perturbations preserve a simple negative crossing. Only the
slope limit is joint in the aperture and spectral parameter. -/
theorem down (h : LocalFamily f r) (hz : f 0 r = 0) (hs : deriv (f 0) r < 0)
    {S : Set ℝ} (hS : S ∈ 𝓝 r) :
    ∀ᶠ e in 𝓝 0, ∃ x ∈ S, f e x = 0 ∧ deriv (f e) x < 0 := by
  have hneg : ∀ᶠ p in 𝓝 (0 : ℝ) ×ˢ 𝓝 r, deriv (f p.1) p.2 < 0 := by
    rw [← nhds_prod_eq]
    exact h.slopes.eventually (gt_mem_nhds hs)
  obtain ⟨pe, he, px, hx, hn⟩ := eventually_prod_iff.mp hneg
  have hnear : ∀ᶠ x in 𝓝 r, px x ∧ x ∈ S ∧ ContinuousAt (fun e => f e x) 0 :=
    hx.and ((eventually_mem_set.mpr hS).and h.values)
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := hnear.exists_Ioo_subset
  obtain ⟨a, hla, har⟩ := exists_between hl
  obtain ⟨b, hrb, hbu⟩ := exists_between hu
  have hi := Icc_subset_Ioo hla hbu
  have hab := har.trans hrb
  have hneg' (e : ℝ) (hem : pe e) (x : ℝ) (hxm : x ∈ Icc a b) :
      deriv (f e) x < 0 := hn hem (hsub (hi hxm)).1
  have hc (e : ℝ) (hem : pe e) : ContinuousOn (f e) (Icc a b) :=
    fun x hxm => (differentiableAt_of_deriv_ne_zero
      (hneg' e hem x hxm).ne).continuousAt.continuousWithinAt
  have he0 := he.self_of_nhds
  have hanti := strictAntiOn_of_deriv_neg (convex_Icc a b) (hc 0 he0)
    (fun x hx' => hneg' 0 he0 x (interior_subset hx'))
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  have hr : r ∈ Icc a b := ⟨har.le, hrb.le⟩
  have ha' : 0 < f 0 a := by simpa only [hz] using hanti ha hr har
  have hb' : f 0 b < 0 := by simpa only [hz] using hanti hr hb hrb
  filter_upwards [he, (hsub (hi ha)).2.2.eventually (lt_mem_nhds ha'),
    (hsub (hi hb)).2.2.eventually (gt_mem_nhds hb')] with e hem hae hbe
  obtain ⟨x, hx', heq⟩ := intermediate_value_Icc' hab.le (hc e hem)
    (show (0 : ℝ) ∈ Icc (f e b) (f e a) from ⟨le_of_lt hbe, le_of_lt hae⟩)
  exact ⟨x, (hsub (hi hx')).2.1, heq, hneg' e hem x hx'⟩

theorem up (h : LocalFamily f r) (hz : f 0 r = 0) (hs : 0 < deriv (f 0) r)
    {S : Set ℝ} (hS : S ∈ 𝓝 r) :
    ∀ᶠ e in 𝓝 0, ∃ x ∈ S, f e x = 0 ∧ 0 < deriv (f e) x := by
  have hn : LocalFamily (fun e x => -f e x) r := by
    refine ⟨?_, ?_⟩
    · filter_upwards [h.values] with x hx
      exact hx.neg
    · simpa using h.slopes.neg
  simpa [deriv.neg] using down hn (by simp [hz]) (by simpa [deriv.neg]) hS

/-- Three disjoint simple crossings, with the middle signature negative.
The small relaxation frequency can tend to zero at any rate. -/
theorem three {x y z τ : ℝ} (hx : -τ < x) (hxy : x < y) (hyz : y < z) (hz : z < 0)
    {A B C : ℝ → ℝ → ℝ}
    (ha : LocalFamily A x) (hb : LocalFamily B y) (hc : LocalFamily C z)
    (hA : A 0 x = 0) (hB : B 0 y = 0) (hC : C 0 z = 0)
    (da : 0 < deriv (A 0) x) (db : deriv (B 0) y < 0) (dc : 0 < deriv (C 0) z)
    {small : ℝ → ℝ} (hs : Tendsto small (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∃ a b c : ℝ, -τ < a ∧ a < b ∧ b < c ∧ c < -small e ∧
      c < 0 ∧ A e a = 0 ∧ B e b = 0 ∧ C e c = 0 ∧
      0 < deriv (A e) a ∧ deriv (B e) b < 0 ∧ 0 < deriv (C e) c := by
  obtain ⟨l, hxl, hly⟩ := exists_between hxy
  obtain ⟨u, hyu, huz⟩ := exists_between hyz
  obtain ⟨w, hzw, hw⟩ := exists_between hz
  have h₁ := up ha hA da (Ioo_mem_nhds hx hxl)
  have h₂ := down hb hB db (Ioo_mem_nhds hly hyu)
  have h₃ := up hc hC dc (Ioo_mem_nhds huz hzw)
  filter_upwards [h₁.filter_mono nhdsWithin_le_nhds, h₂.filter_mono nhdsWithin_le_nhds,
    h₃.filter_mono nhdsWithin_le_nhds, hs.eventually (gt_mem_nhds (neg_pos.mpr hw))]
    with e he₁ he₂ he₃ hse
  obtain ⟨a, ⟨ha₁, ha₂⟩, heq, hd⟩ := he₁
  obtain ⟨b, ⟨hb₁, hb₂⟩, heq', hd'⟩ := he₂
  obtain ⟨c, ⟨hc₁, hc₂⟩, heq'', hd''⟩ := he₃
  exact ⟨a, b, c, ha₁, ha₂.trans hb₁, hb₂.trans hc₁, by linarith, hc₂.trans hw,
    heq, heq', heq'', hd, hd', hd''⟩

end Persistence

end Sloshing
