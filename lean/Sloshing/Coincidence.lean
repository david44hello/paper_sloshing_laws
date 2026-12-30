-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Disk
public import Sloshing.Radial

public import Sloshing.Definitions

@[expose] public section
noncomputable section

namespace Sloshing.Coincidence

open Sloshing.Disk Set Filter Topology

/-! # Avoiding coincidences of full-disk radial modes

First we separate the finiteness argument from the physical dependence on the
wavenumber. In the common cylinder a stronger strict ordering holds.
The fundamental mode has index zero and the higher radial modes have indices
`n + 1`. The indexing imposes no order among the higher modes.
-/

/-- The resistance required to have a zero at `s`. -/
def resistance (m : Mode) (s : ℝ) : ℝ :=
  -s * (m.C * (s ^ 2 + m.ratio * m.freqSq) / (s ^ 2 + m.freqSq))

/-- Positive resistances at which two modes have a common real zero. -/
def collisions (m n : Mode) : Set ℝ :=
  {γ | 0 < γ ∧ ∃ s, Root m γ s ∧ Root n γ s}

variable {m n : Mode} {γ s : ℝ}

theorem Root.mem (h : Root m γ s) (hg : 0 < γ) : s ∈ Ioo (-(γ / m.C)) 0 :=
  root_mem m.freqSq_pos m.ratio_gt (div_pos hg m.C_pos) h

theorem root_iff (m : Mode) (γ s : ℝ) : Root m γ s ↔ γ = resistance m s := by
  have hb := m.freqSq_pos
  have hc := m.C_pos
  unfold Root poly resistance
  field_simp
  constructor <;> intro h <;> linear_combination h

theorem Root.decay (h : Root m γ s) :
    -s = (γ / m.C) * (s ^ 2 + m.freqSq) / (s ^ 2 + m.ratio * m.freqSq) := by
  have hk : 0 < m.ratio := lt_trans zero_lt_one m.ratio_gt
  have hb := m.freqSq_pos
  rw [eq_div_iff (by positivity)]
  unfold Root poly at h
  linear_combination -h

/-- Lower bound uniform in the spectral variable. -/
theorem Root.lower (h : Root m γ s) (hg : 0 < γ) :
    γ / m.C / m.ratio ≤ -s := by
  have hk : 0 < m.ratio := lt_trans zero_lt_one m.ratio_gt
  have hb := m.freqSq_pos
  rw [h.decay, div_le_div_iff₀ hk (by positivity)]
  linarith only [mul_nonneg (div_pos hg m.C_pos).le
    (mul_nonneg (sub_pos.mpr m.ratio_gt).le (sq_nonneg s))]

section Elimination

open Polynomial

/-- Cross multiplication in the variable `X = s²`. -/
def eliminant (m n : Mode) : ℝ[X] :=
  C m.C * (X + C (m.ratio * m.freqSq)) * (X + C n.freqSq) -
  C n.C * (X + C (n.ratio * n.freqSq)) * (X + C m.freqSq)

/-- The rigid pole of the first rational function cannot cancel. Evaluation
at negative squared frequency avoids choosing either imaginary square root. -/
theorem eliminant_ne_zero (hd : m.freqSq ≠ n.freqSq) : eliminant m n ≠ 0 := by
  intro h
  have he := congrArg (eval (-m.freqSq)) h
  have ht : -m.freqSq + m.ratio * m.freqSq ≠ 0 := by
    exact (show 0 < -m.freqSq + m.ratio * m.freqSq by
      linarith [mul_pos (sub_pos.mpr m.ratio_gt) m.freqSq_pos]).ne'
  have hu : -m.freqSq + n.freqSq ≠ 0 := by intro hz; apply hd; linarith
  simp [eliminant, ht, hu, m.C_pos.ne'] at he

theorem eliminant_root (hs : s ≠ 0) (he : resistance m s = resistance n s) :
    (eliminant m n).IsRoot (s ^ 2) := by
  have hb := m.freqSq_pos
  have hb' := n.freqSq_pos
  unfold resistance at he
  have h := (div_eq_div_iff (by positivity) (by positivity)).mp
    (mul_left_cancel₀ (neg_ne_zero.mpr hs) he)
  simp only [Polynomial.IsRoot, eliminant, eval_sub, eval_mul, eval_add, eval_C, eval_X]
  exact sub_eq_zero.mpr h

theorem pair_finite (hd : m.freqSq ≠ n.freqSq) : (collisions m n).Finite := by
  apply ((finite_setOfPred_isRoot (eliminant_ne_zero hd)).image
    (fun t => resistance m (-√t))).subset
  rintro γ ⟨hg, s, hm, hn⟩
  have hs := (hm.mem hg).2
  have ha := (root_iff m γ s).mp hm
  have hb := (root_iff n γ s).mp hn
  refine ⟨s ^ 2, eliminant_root hs.ne (ha.symm.trans hb), ?_⟩
  dsimp only
  rw [Real.sqrt_sq_eq_abs, abs_of_neg hs, neg_neg, ← ha]

end Elimination

/-! ## Uniform exclusion of the tail -/

/-- For a family with bounded spreads and vanishing compliance, the lower
bound on decay tends to infinity for each fixed positive resistance. -/
theorem decay_tendsto {f : ℕ → Mode} {K : ℝ}
    (hr : ∀ i, (f i).ratio ≤ K) (hc : Tendsto (fun i => (f i).C) atTop (𝓝 0))
    (hg : 0 < γ) : Tendsto (fun i => γ / (f i).C / (f i).ratio) atTop atTop := by
  have hp : 0 < K := (zero_lt_one.trans (f 0).ratio_gt).trans_le (hr 0)
  have hc' : Tendsto (fun i => (f i).C) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc, Eventually.of_forall fun i => (f i).C_pos⟩
  have h := (hc'.inv_tendsto_nhdsGT_zero.const_mul_atTop hg).atTop_div_const hp
  apply tendsto_atTop_mono _ h
  intro i
  simp only [Pi.inv_apply, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (div_pos hg (f i).C_pos).le
    (zero_lt_one.trans (f i).ratio_gt) (hr i)

/-- A positive lower bound on resistance suffices to exclude all but finitely
many indices from any prescribed bounded window of real frequencies. -/
theorem finite_window {f : ℕ → Mode} {K a : ℝ}
    (hr : ∀ i, (f i).ratio ≤ K) (hc : Tendsto (fun i => (f i).C) atTop (𝓝 0))
    (ha : 0 < a) (B : ℝ) :
    {i | ∃ γ ≥ a, ∃ s ≥ -B, Root (f i) γ s}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((decay_tendsto hr hc ha).eventually (eventually_gt_atTop B))
  apply (Set.finite_Iio N).subset
  rintro i ⟨γ, hg, s, hs, he⟩
  change i < N
  by_contra! hi
  have hl := he.lower (ha.trans_le hg)
  have hh := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hg (f i).C_pos.le)
    (zero_lt_one.trans (f i).ratio_gt).le
  have hu := hN i hi
  linarith

/-- Cancellation of the common positive resistance in the root bounds even
makes the set of potential competitors finite over all positive resistances. -/
theorem finite_competitors {f : ℕ → Mode} {K : ℝ}
    (m : Mode) (hr : ∀ i, (f i).ratio ≤ K)
    (hc : Tendsto (fun i => (f i).C) atTop (𝓝 0)) :
    {i | (collisions m (f i)).Nonempty}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((decay_tendsto hr hc zero_lt_one).eventually (eventually_gt_atTop (1 / m.C)))
  apply (Set.finite_Iio N).subset
  rintro i ⟨γ, hg, s, hm, hn⟩
  change i < N
  by_contra! hi
  have hu := mul_lt_mul_of_pos_left (hN i hi) hg
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, mul_one] at hu
  linarith only [hu, (hm.mem hg).1, hn.lower hg]

/-- Finiteness by the pole argument, without using monotonicity of the
compliance or requiring distinct wavenumbers among the higher modes. -/
theorem finite_collisions {f : ℕ → Mode} {K : ℝ}
    (hr : ∀ i, (f i).ratio ≤ K) (hc : Tendsto (fun i => (f i).C) atTop (𝓝 0))
    (hd : ∀ i, m.freqSq ≠ (f i).freqSq) :
    (⋃ i, collisions m (f i)).Finite := by
  apply ((finite_competitors m hr hc).biUnion (t := fun i => collisions m (f i))
    (fun i _ => pair_finite (hd i))).subset
  intro γ hγ
  obtain ⟨i, hi⟩ := mem_iUnion.mp hγ
  exact mem_biUnion ⟨γ, hi⟩ hi

/-- Shrink an open interval past a finite exceptional set. The closed
subinterval avoids every exception, including at the new endpoints. -/
theorem avoid_finite {S : Set ℝ} (hS : S.Finite) {a b : ℝ} (hab : a < b) :
    ∃ l u : ℝ, a < l ∧ l < u ∧ u < b ∧ Icc l u ⊆ Ioo a b \ S := by
  have hn : (Ioo a b \ S).Nonempty := by
    by_contra h
    exact Ioo_infinite hab (hS.subset (fun x hx => by
      by_contra h'
      exact h ⟨x, hx, h'⟩))
  obtain ⟨x, y, hxy, h⟩ := (isOpen_Ioo.sdiff hS.isClosed).exists_Ioo_subset hn
  obtain ⟨l, hxl, hly⟩ := exists_between hxy
  obtain ⟨u, hlu, huy⟩ := exists_between hly
  exact ⟨l, u, (h ⟨hxl, hly⟩).1.1, hlu, (h ⟨hxl.trans hlu, huy⟩).1.2,
    fun _ hz => h ⟨hxl.trans_le hz.1, hz.2.trans_lt huy⟩⟩

/-- A version for arbitrary modal data, including families in which actual
coincidences cannot be ruled out before shrinking the interval. -/
theorem avoid_collisions {f : ℕ → Mode} {K a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hr : ∀ i, (f i).ratio ≤ K) (hc : Tendsto (fun i => (f i).C) atTop (𝓝 0))
    (hd : ∀ i, m.freqSq ≠ (f i).freqSq) :
    ∃ l u : ℝ, a < l ∧ l < u ∧ u < b ∧
      ∀ γ ∈ Icc l u, ∀ s, Root m γ s → ∀ i, ¬ Root (f i) γ s := by
  obtain ⟨l, u, hl, hlu, hu, h⟩ := avoid_finite (finite_collisions hr hc hd) hab
  exact ⟨l, u, hl, hlu, hu, fun γ hg s hs i hi =>
    (h hg).2 (mem_iUnion.mpr ⟨i, ha.trans (h hg).1.1, s, hs, hi⟩)⟩

/-! ## Physical coefficients -/

section Physical

variable {ι : Type*} {c : Cylinder ι} {i j : ι}

theorem rigid_lt (hk : c.k i < c.k j) : (c.mode i).freqSq < (c.mode j).freqSq := by
  apply mul_lt_mul_of_pos_left _ c.hg
  exact mul_lt_mul_of_pos_of_nonneg' hk
    (tanh_strict (mul_lt_mul_of_pos_right hk c.hd)).le
    (tanh_pos (mul_pos (c.hk i) c.hd)) (c.hk j).le

theorem ratio_lt (hk : c.k i < c.k j) : (c.mode j).ratio < (c.mode i).ratio :=
  Sloshing.Radial.ratio_strictAnti c.hd c.hH (c.hk i) (c.hk j) hk

theorem compliance_lt (hk : c.k i < c.k j) : (c.mode j).C < (c.mode i).C :=
  Sloshing.Radial.compliance_strictAnti c.hd c.hH (c.hk i) (c.hk j) hk

/-- The jump in squared frequency times the compliance simplifies to a
positive residue which decreases with the wavenumber. -/
theorem residue (m : Mode) :
    m.C * (m.ratio * m.freqSq - m.freqSq) = m.g / Real.cosh m.a ^ 2 := by
  rw [m.frequency, Mode.freqSq, ← m.stiffness_jump]
  have h₁ := m.C_pos.ne'
  have h₂ := (Real.cosh_pos m.a).ne'
  field_simp
  ring

theorem resistance_eq (m : Mode) (s : ℝ) :
    resistance m s = -s * (m.C + (m.g / Real.cosh m.a ^ 2) / (s ^ 2 + m.freqSq)) := by
  rw [resistance, ← residue]
  have hb := m.freqSq_pos
  field_simp
  ring

/-- For a fixed negative spectral parameter the resistance required by a
higher mode is strictly smaller. -/
theorem resistance_lt (hk : c.k i < c.k j) (hs : s < 0) :
    resistance (c.mode j) s < resistance (c.mode i) s := by
  rw [resistance_eq, resistance_eq]
  refine mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le (compliance_lt hk) ?_) (neg_pos.mpr hs)
  have ha : (c.mode i).a < (c.mode j).a := mul_lt_mul_of_pos_right hk c.hd
  have hc := Real.cosh_strictMonoOn (c.mode i).a_pos.le (c.mode j).a_pos.le ha
  have hf := (c.mode i).freqSq_pos
  have hsq : Real.cosh (c.mode i).a ^ 2 ≤ Real.cosh (c.mode j).a ^ 2 :=
    pow_le_pow_left₀ (Real.cosh_pos _).le hc.le _
  have hd : (c.mode j).g / Real.cosh (c.mode j).a ^ 2 ≤
      (c.mode i).g / Real.cosh (c.mode i).a ^ 2 :=
    div_le_div_of_nonneg_left c.hg.le (pow_pos (Real.cosh_pos _) _) hsq
  exact div_le_div₀ (div_nonneg (c.mode i).hg.le (sq_nonneg _)) hd
    (by positivity) (by linarith only [rigid_lt hk])

/-- In the full physical cylinder there are no shared real zeros at all.
This conclusion needs no limit hypothesis on the sequence of wavenumbers. -/
theorem no_common_root (hk : c.k i < c.k j) (hg : 0 < γ)
    (hi : Root (c.mode i) γ s) : ¬ Root (c.mode j) γ s := by
  intro hj
  have he := ((root_iff _ _ _).mp hj).symm.trans ((root_iff _ _ _).mp hi)
  exact (resistance_lt hk (hi.mem hg).2).ne he

theorem collisions_empty (hk : c.k i < c.k j) :
    collisions (c.mode i) (c.mode j) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro γ ⟨hg, s, hi, hj⟩
  exact no_common_root hk hg hi hj

end Physical

section Sequence

variable {c : Cylinder ℕ}

/-- Positive compliance tends to zero since the numerator is eventually
bounded by 1 + coth(H-d) once the wavenumber exceeds one. -/
theorem compliance_tendsto (ht : Tendsto c.k atTop atTop) :
    Tendsto (fun i => (c.mode i).C) atTop (𝓝 0) := by
  let D := c.H - c.d
  have hd : 0 < D := sub_pos.mpr c.hH
  let f := fun i => Real.tanh (c.k i * c.d) + (Real.tanh (c.k i * D))⁻¹
  have h₀ : ∀ᶠ i in atTop, 0 ≤ f i :=
    Eventually.of_forall fun i => (add_pos (tanh_pos (mul_pos (c.hk i) c.hd))
      (inv_pos.mpr (tanh_pos (mul_pos (c.hk i) hd)))).le
  have h₁ : ∀ᶠ i in atTop, f i ≤ 1 + (Real.tanh D)⁻¹ := by
    filter_upwards [ht.eventually (eventually_ge_atTop 1)] with i hi
    have he : D ≤ c.k i * D := le_mul_of_one_le_left hd.le hi
    apply add_le_add (Real.tanh_lt_one _).le
    simpa only [one_div] using one_div_le_one_div_of_le (tanh_pos hd) (tanh_strict.monotone he)
  have h := tendsto_bdd_div_atTop_nhds_zero h₀ h₁ ht
  simpa only [Mode.C_eq, Cylinder.mode, Real.coth_eq_inv_tanh, D, f] using h

/-- All higher modes have the required uniform spread bound. -/
theorem ratio_bound (hk : ∀ n, c.k 0 < c.k (n + 1)) (n : ℕ) :
    (c.mode (n + 1)).ratio ≤ (c.mode 0).ratio := (ratio_lt (hk n)).le

theorem higher_compliance (ht : Tendsto c.k atTop atTop) :
    Tendsto (fun n => (c.mode (n + 1)).C) atTop (𝓝 0) :=
  (compliance_tendsto ht).comp (tendsto_add_atTop_nat 1)

/-- The growth in the decay estimate of Corollary 1. -/
theorem higher_decay (hk : ∀ n, c.k 0 < c.k (n + 1)) (ht : Tendsto c.k atTop atTop)
    (hg : 0 < γ) :
    Tendsto (fun n => γ / (c.mode (n + 1)).C / (c.mode (n + 1)).ratio) atTop atTop :=
  decay_tendsto (f := fun n => c.mode (n + 1)) (ratio_bound hk) (higher_compliance ht) hg

/-- Finitely many higher radial modes meet the entire window in the proof. -/
theorem finite_radial_window (hk : ∀ n, c.k 0 < c.k (n + 1)) (ht : Tendsto c.k atTop atTop)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    {n | ∃ γ ∈ Icc a b, ∃ s ∈ Ico (-(b / (c.mode 0).C)) 0, Root (c.mode (n + 1)) γ s}.Finite := by
  apply (finite_window (f := fun n => c.mode (n + 1)) (ratio_bound hk)
    (higher_compliance ht) ha (b / (c.mode 0).C)).subset
  rintro n ⟨γ, hg, s, hs, h⟩
  exact ⟨γ, hg.1, s, hs.1, h⟩

/-- The finite-exception argument specialized to physical modal data. -/
theorem finite_radial_collisions (hk : ∀ n, c.k 0 < c.k (n + 1))
    (ht : Tendsto c.k atTop atTop) (a b : ℝ) :
    (Icc a b ∩ ⋃ n, collisions (c.mode 0) (c.mode (n + 1))).Finite :=
  (finite_collisions (f := fun n => c.mode (n + 1)) (ratio_bound hk)
    (higher_compliance ht) (fun i => (rigid_lt (hk i)).ne)).subset inter_subset_right

/-- Choose an open interval with closure strictly inside any given positive
interval, excluding all simultaneous real zeros on the closure. -/
theorem radial_subinterval (hk : ∀ n, c.k 0 < c.k (n + 1)) (ht : Tendsto c.k atTop atTop)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ l u : ℝ, a < l ∧ l < u ∧ u < b ∧
      ∀ γ ∈ Icc l u, ∀ s, Root (c.mode 0) γ s → ∀ n, ¬ Root (c.mode (n + 1)) γ s :=
  avoid_collisions (f := fun n => c.mode (n + 1)) ha hab (ratio_bound hk)
    (higher_compliance ht) (fun i => (rigid_lt (hk i)).ne)

/-- All three distinct fundamental roots avoid every higher radial cubic
throughout the original open interval. No tail assumption is needed here. -/
theorem separated (hk : ∀ n, c.k 0 < c.k (n + 1)) (h9 : 9 < (c.mode 0).ratio)
    (hi : γ ∈ Ioo (low (c.mode 0).freqSq (c.mode 0).ratio (c.mode 0).C)
      (high (c.mode 0).freqSq (c.mode 0).ratio (c.mode 0).C)) :
    Three (poly (c.mode 0).freqSq (c.mode 0).ratio (γ / (c.mode 0).C)) ∧
      ∀ s, Root (c.mode 0) γ s → ∀ n, ¬ Root (c.mode (n + 1)) γ s := by
  obtain ⟨hl, _, h⟩ := (c.mode 0).interval h9
  have hg := hl.trans hi.1
  exact ⟨(h γ hg).mpr hi, fun _ hs n => no_common_root (hk n) hg hs⟩

/-- A nondegenerate compact subinterval of the overdamping range, with
three distinct negative roots and no radial coincidences even at its ends. -/
theorem overdamped_subinterval (hk : ∀ n, c.k 0 < c.k (n + 1))
    (ht : Tendsto c.k atTop atTop) (h9 : 9 < (c.mode 0).ratio) :
    let m := c.mode 0
    ∃ a b : ℝ, low m.freqSq m.ratio m.C < a ∧ a < b ∧ b < high m.freqSq m.ratio m.C ∧
      ∀ γ ∈ Icc a b, 0 < γ ∧ Three (poly m.freqSq m.ratio (γ / m.C)) ∧
        ∀ s, Root m γ s → ∀ n, ¬ Root (c.mode (n + 1)) γ s := by
  obtain ⟨hl, hu, h⟩ := (c.mode 0).interval h9
  obtain ⟨a, b, ha, hab, hb, he⟩ := radial_subinterval hk ht hl hu
  refine ⟨a, b, ha, hab, hb, fun γ hγ => ?_⟩
  have hg := (hl.trans ha).trans_le hγ.1
  exact ⟨hg, (h γ hg).mpr ⟨ha.trans_le hγ.1, hγ.2.trans_lt hb⟩, he γ hγ⟩

/-- A common real eigenvalue on the two specified basis traces is impossible
in the strong Hilbert space problem. -/
theorem disjoint_traces {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (e : HilbertBasis ℕ ℂ E) (hk : ∀ n, c.k 0 < c.k (n + 1)) (hg : 0 < γ)
    (h : c.Problem e γ s (e 0)) (n : ℕ) : ¬ c.Problem e γ s (e (n + 1)) := by
  rw [c.basis_iff, Mode.p_real, Complex.ofReal_eq_zero] at h ⊢
  exact no_common_root (hk n) hg h

end Sequence

/-! ## Examples -/

theorem sample_tendsto : Tendsto sample.k atTop atTop :=
  tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
    (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

/-- An infinite radial sequence satisfying the limit hypotheses. -/
example : Tendsto (fun n => (sample.mode (n + 1)).C) atTop (𝓝 0) :=
  higher_compliance sample_tendsto

/-- An infinite family at spread eleven, with a positive interval of
overdamping and separation on its entire closure. -/
example : ∃ c : Cylinder ℕ, c.k = sample.k ∧ (c.mode 0).ratio = 11 ∧
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ γ ∈ Icc a b,
      Three (poly (c.mode 0).freqSq (c.mode 0).ratio (γ / (c.mode 0).C)) ∧
      ∀ s, Root (c.mode 0) γ s → ∀ n, ¬ Root (c.mode (n + 1)) γ s := by
  obtain ⟨c, he, _, _, _, h⟩ := sample.set_ratio 0 (by norm_num : (1 : ℝ) < 11)
  have hk (n : ℕ) : c.k 0 < c.k (n + 1) := by
    rw [he]
    simp [sample]
    positivity
  have ht : Tendsto c.k atTop atTop := by
    rw [he]
    exact sample_tendsto
  have h9 : 9 < (c.mode 0).ratio := by rw [h]; norm_num
  obtain ⟨a, b, ha, hab, _, hs⟩ := overdamped_subinterval hk ht h9
  exact ⟨c, he, h, a, b, ((c.mode 0).interval h9).1.trans ha, hab, fun γ hg => (hs γ hg).2⟩

end Sloshing.Coincidence
