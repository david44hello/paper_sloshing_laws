-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Definitions

@[expose] public section
noncomputable section
namespace Sloshing.Disk

open Set

/-! # The full horizontal Darcy disk

We use the rigid squared frequency `b`, the stiffness ratio `κ`, and the relaxation
rate `τ = γ / C`. The scalar analysis below will be applied to the exact separated
boundary problem, with no bound on the number of horizontal modes.
-/

theorem delta_eq (b κ τ : ℝ) :
    delta b κ τ = -4 * b * (τ ^ 2) ^ 2 + middle b κ * τ ^ 2 - 4 * (κ * b) ^ 3 := by
  unfold delta Cubic.discr middle
  ring

theorem second_discriminant (b κ : ℝ) :
    discrim (-4 * b) (middle b κ) (-4 * (κ * b) ^ 3) = spreadDisc b κ := by
  unfold discrim middle spreadDisc
  ring

theorem completed_square (b κ τ : ℝ) :
    16 * b * delta b κ τ =
      spreadDisc b κ - (8 * b * τ ^ 2 - middle b κ) ^ 2 := by
  rw [delta_eq, ← second_discriminant]
  unfold discrim
  ring

variable {b κ τ : ℝ}

/-- No real zero can reach or cross either end of the physical interval. -/
theorem root_mem (hb : 0 < b) (hk : 1 < κ) (ht : 0 < τ)
    {x : ℝ} (hx : poly b κ τ x = 0) : x ∈ Ioo (-τ) 0 := by
  have hκ : 0 < κ := by linarith
  have hn : x < 0 := by
    by_contra! h
    unfold poly at hx
    exact (show 0 < x ^ 3 + τ * x ^ 2 + κ * b * x + τ * b by positivity).ne' hx
  refine ⟨?_, hn⟩
  by_contra! h
  have ha : x + τ ≤ 0 := by linarith
  have hc := mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hk) hb) hn
  unfold poly at hx
  linarith only [hx, hc, mul_nonpos_of_nonpos_of_nonneg ha (add_nonneg (sq_nonneg x) hb.le)]

theorem exists_root (hb : 0 < b) (hk : 1 < κ) (ht : 0 < τ) :
    ∃ r ∈ Ioo (-τ) 0, poly b κ τ r = 0 := by
  have h : Continuous (poly b κ τ) := by unfold poly; fun_prop
  apply intermediate_value_Ioo (neg_nonpos.mpr ht.le) h.continuousOn
  constructor
  · unfold poly
    linarith only [mul_pos (mul_pos (sub_pos.mpr hk) hb) ht]
  · simpa [poly] using mul_pos ht hb

theorem factor {r : ℝ} (hr : poly b κ τ r = 0) (x : ℝ) :
    poly b κ τ x = (x - r) * quotient b κ τ r x := by
  unfold poly at *
  unfold quotient
  linear_combination hr

theorem delta_factor {r : ℝ} (hr : poly b κ τ r = 0) :
    delta b κ τ = discrim 1 (τ + r) (κ * b + r * (τ + r)) * quotient b κ τ r r ^ 2 := by
  have he : τ * b = -(r ^ 3 + τ * r ^ 2 + κ * b * r) := by unfold poly at hr; linarith
  unfold delta Cubic.discr discrim quotient
  simp only [he]
  ring

/-- In the negative-discriminant regime the cofactor is everywhere positive. -/
theorem one_root (hb : 0 < b) (hk : 1 < κ) (ht : 0 < τ) (hd : delta b κ τ < 0) :
    ∃ r ∈ Ioo (-τ) 0, (∀ x, poly b κ τ x = 0 ↔ x = r) ∧
      HasDerivAt (poly b κ τ) (quotient b κ τ r r) r ∧ 0 < quotient b κ τ r r := by
  obtain ⟨r, hr, he⟩ := exists_root hb hk ht
  rw [delta_factor he] at hd
  have hq : discrim 1 (τ + r) (κ * b + r * (τ + r)) < 0 := by
    by_contra! h
    exact hd.not_ge (mul_nonneg h (sq_nonneg _))
  have hp (x : ℝ) : 0 < quotient b κ τ r x := by
    unfold quotient
    unfold discrim at hq
    linarith only [hq, sq_nonneg (2 * x + (τ + r))]
  refine ⟨r, hr, fun x => ?_, ?_, hp r⟩
  · rw [factor he, mul_eq_zero, or_iff_left (hp x).ne', sub_eq_zero]
  · have h := ((hasDerivAt_id' r).sub_const r).mul
      (show DifferentiableAt ℝ (quotient b κ τ r) r by unfold quotient; fun_prop).hasDerivAt
    rw [funext (factor he)]
    simp only [sub_self, zero_mul, add_zero, one_mul] at h
    exact h

/-- At a zero discriminant the two displayed roots may coincide. -/
theorem repeated_root (hb : 0 < b) (hk : 1 < κ) (ht : 0 < τ) (hd : delta b κ τ = 0) :
    ∃ u ∈ Ioo (-τ) 0, ∃ v ∈ Ioo (-τ) 0,
      ∀ x, poly b κ τ x = (x - u) ^ 2 * (x - v) := by
  obtain ⟨r, _, he⟩ := exists_root hb hk ht
  suffices ∃ u v : ℝ, ∀ x, poly b κ τ x = (x - u) ^ 2 * (x - v) by
    obtain ⟨u, v, h⟩ := this
    exact ⟨u, root_mem hb hk ht (by simp [h]), v, root_mem hb hk ht (by simp [h]), h⟩
  rw [delta_factor he, mul_eq_zero] at hd
  rcases hd with h | h
  · refine ⟨-(τ + r) / 2, r, fun x => ?_⟩
    rw [factor he]
    unfold quotient
    unfold discrim at h
    linear_combination -(x - r) / 4 * h
  · have hz := sq_eq_zero_iff.mp h
    refine ⟨r, -(τ + 2 * r), fun x => ?_⟩
    rw [factor he]
    unfold quotient at *
    linear_combination (x - r) * hz

/-- Positive discriminant gives a full ordered factorization, including simplicity. -/
theorem three_factors (hb : 0 < b) (hk : 1 < κ) (ht : 0 < τ) (hd : 0 < delta b κ τ) :
    ∃ x y z : ℝ, -τ < x ∧ x < y ∧ y < z ∧ z < 0 ∧
      ∀ s, poly b κ τ s = (s - x) * (s - y) * (s - z) := by
  obtain ⟨r, _, he⟩ := exists_root hb hk ht
  rw [delta_factor he] at hd
  let D := discrim 1 (τ + r) (κ * b + r * (τ + r))
  have hp : 0 < D := by
    by_contra! h
    exact hd.not_ge (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _))
  let u := (-(τ + r) - √D) / 2
  let v := (-(τ + r) + √D) / 2
  have huv : u < v := by dsimp [u, v]; linarith [Real.sqrt_pos.mpr hp]
  have hfac (s : ℝ) : quotient b κ τ r s = (s - u) * (s - v) := by
    have hs : (√D) ^ 2 = (τ + r) ^ 2 - 4 * 1 * (κ * b + r * (τ + r)) := by
      rw [Real.sq_sqrt hp.le]
      unfold D discrim
      ring
    unfold quotient u v
    linear_combination hs / 4
  have hne : (r - u) * (r - v) ≠ 0 := by
    rw [← hfac]
    intro h
    simp [h] at hd
  have hu := sub_ne_zero.mp (left_ne_zero_of_mul hne)
  have hv := sub_ne_zero.mp (right_ne_zero_of_mul hne)
  suffices ∃ x y z : ℝ, x < y ∧ y < z ∧
      ∀ s, poly b κ τ s = (s - x) * (s - y) * (s - z) by
    obtain ⟨x, y, z, hxy, hyz, h⟩ := this
    exact ⟨x, y, z, (root_mem hb hk ht (x := x) (by simp [h])).1, hxy, hyz,
      (root_mem hb hk ht (x := z) (by simp [h])).2, h⟩
  rcases lt_or_gt_of_ne hu with hlu | hgu
  · refine ⟨r, u, v, hlu, huv, fun s => ?_⟩
    rw [factor he, hfac, mul_assoc]
  rcases lt_or_gt_of_ne hv with hlv | hgv
  · refine ⟨u, r, v, hgu, hlv, fun s => ?_⟩
    rw [factor he, hfac]
    ring
  · refine ⟨u, v, r, huv, hgv, fun s => ?_⟩
    rw [factor he, hfac, mul_comm]

theorem three_iff (hb : 0 < b) (hk : 1 < κ) (ht : 0 < τ) :
    Three (poly b κ τ) ↔ 0 < delta b κ τ := by
  constructor
  · rintro ⟨x, y, z, hxy, hyz, _, hx, hy, hz⟩
    by_contra! hd
    rcases hd.eq_or_lt with hd | hd
    · obtain ⟨u, _, v, _, h⟩ := repeated_root hb hk ht hd
      simp only [h, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero] at hx hy hz
      grind
    · obtain ⟨r, _, h, _⟩ := one_root hb hk ht hd
      exact hxy.ne (((h x).mp hx).trans ((h y).mp hy).symm)
  · intro hd
    obtain ⟨x, y, z, _, hxy, hyz, hz, h⟩ := three_factors hb hk ht hd
    exact ⟨x, y, z, hxy, hyz, hz, by simp [h], by simp [h], by simp [h]⟩

/-- The critical factorization is a polynomial identity. -/
theorem triple_root (hb : 0 < b) (s : ℝ) :
    poly b 9 (3 * √(3 * b)) s = (s + √(3 * b)) ^ 3 := by
  have h := Real.sq_sqrt (show 0 ≤ 3 * b by positivity)
  unfold poly
  linear_combination -(3 * s + √(3 * b)) * h

/-- No triple root is possible at another spread or positive rate. -/
theorem triple_iff (hb : 0 < b) (ht : 0 < τ) :
    (∃ r : ℝ, ∀ s, poly b κ τ s = (s - r) ^ 3) ↔
      κ = 9 ∧ τ = 3 * √(3 * b) := by
  constructor
  · rintro ⟨r, h⟩
    have h₀ := h 0
    have h₁ := h 1
    have hm := h (-1)
    unfold poly at h₀ h₁ hm
    have ht' : τ = -3 * r := by linarith only [h₀, h₁, hm]
    have hk' : κ * b = 3 * r ^ 2 := by linarith only [h₁, hm]
    have hr : r < 0 := by linarith only [ht, ht']
    have hs : r ^ 2 = 3 * b := by
      apply mul_left_cancel₀ hr.ne
      linear_combination h₀ - b * ht'
    constructor
    · apply mul_right_cancel₀ hb.ne'
      linarith only [hk', hs]
    · rw [← hs, Real.sqrt_sq_eq_abs, abs_of_neg hr, ht']
      ring
  · rintro ⟨rfl, rfl⟩
    exact ⟨-√(3 * b), fun s => by rw [sub_neg_eq_add, triple_root hb]⟩

theorem subcritical (hb : 0 < b) (hk : 1 < κ) (h9 : κ < 9) (τ : ℝ) :
    delta b κ τ < 0 := by
  have hn : spreadDisc b κ < 0 := by
    unfold spreadDisc
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity) (by
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ]
        exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_neg.mpr h9).ne) (sub_neg.mpr h9)))
      (sub_pos.mpr hk)
  by_contra! h
  linarith only [mul_nonneg (show 0 ≤ 16 * b by positivity) h, completed_square b κ τ, hn,
    sq_nonneg (8 * b * τ ^ 2 - middle b κ)]

theorem critical_delta (b τ : ℝ) :
    delta b 9 τ = -4 * b * (τ ^ 2 - 27 * b) ^ 2 := by
  rw [delta_eq]
  unfold middle
  ring

theorem critical_only (hb : 0 < b) (ht : 0 < τ) (hne : τ ≠ 3 * √(3 * b)) :
    delta b 9 τ < 0 := by
  have hp : 0 < 3 * √(3 * b) := by positivity
  have hs : τ ^ 2 - 27 * b ≠ 0 := by
    intro he
    have h : (τ - 3 * √(3 * b)) * (τ + 3 * √(3 * b)) = 0 := by
      linear_combination he - 9 * Real.sq_sqrt (show 0 ≤ 3 * b by positivity)
    exact hne (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (add_pos ht hp).ne'))
  rw [critical_delta]
  exact mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero hs)

/-! ## Explicit resistance interval -/

theorem spread_pos (hb : 0 < b) (h9 : 9 < κ) : 0 < spreadDisc b κ := by
  have hp : 0 < κ - 9 := by linarith
  have hq : 0 < κ - 1 := by linarith
  unfold spreadDisc
  positivity

theorem sq_bounds (hb : 0 < b) (h9 : 9 < κ) : 0 < lowSq b κ ∧ lowSq b κ < highSq b κ := by
  have hp := spread_pos hb h9
  have hm : 0 < middle b κ := mul_pos (by positivity) (by nlinarith [sq_nonneg κ])
  have hv : √(spreadDisc b κ) < middle b κ := by
    rw [Real.sqrt_lt' hm, ← second_discriminant]
    unfold discrim
    have hk : 0 < κ := by linarith
    linarith only [show 0 < b * (κ * b) ^ 3 by positivity]
  exact ⟨div_pos (sub_pos.mpr hv) (by positivity),
    div_lt_div_of_pos_right (by linarith [Real.sqrt_pos.mpr hp]) (by positivity)⟩

theorem interval_bounds (hb : 0 < b) (h9 : 9 < κ) {C : ℝ} (hc : 0 < C) :
    0 < low b κ C ∧ low b κ C < high b κ C := by
  obtain ⟨hl, hu⟩ := sq_bounds hb h9
  exact ⟨mul_pos hc (Real.sqrt_pos.mpr hl), mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hl.le hu) hc⟩

theorem delta_split (hb : 0 < b) (h9 : 9 < κ) (τ : ℝ) :
    delta b κ τ = 4 * b * (τ ^ 2 - lowSq b κ) * (highSq b κ - τ ^ 2) := by
  apply mul_left_cancel₀ (show 16 * b ≠ 0 by positivity)
  rw [completed_square]
  unfold lowSq highSq
  have h := Real.sq_sqrt (spread_pos hb h9).le
  field_simp
  linear_combination -64 * h

theorem delta_pos_iff (hb : 0 < b) (h9 : 9 < κ) (τ : ℝ) :
    0 < delta b κ τ ↔ τ ^ 2 ∈ Ioo (lowSq b κ) (highSq b κ) := by
  have hu := (sq_bounds hb h9).2
  rw [delta_split hb h9, mul_assoc, mul_pos_iff_of_pos_left (by positivity : 0 < 4 * b),
    mul_pos_iff, mem_Ioo]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact ⟨sub_pos.mp h, sub_pos.mp h'⟩
    · linarith
  · exact fun ⟨h, h'⟩ => Or.inl ⟨sub_pos.mpr h, sub_pos.mpr h'⟩

theorem resistance_iff (hb : 0 < b) (h9 : 9 < κ) {C γ : ℝ} (hc : 0 < C) (hg : 0 < γ) :
    Three (poly b κ (γ / C)) ↔ γ ∈ Ioo (low b κ C) (high b κ C) := by
  rw [three_iff hb (by linarith) (div_pos hg hc), delta_pos_iff hb h9, mem_Ioo, mem_Ioo,
    low, high, mul_comm C, mul_comm C, ← lt_div_iff₀ hc, ← div_lt_iff₀ hc,
    Real.sqrt_lt' (div_pos hg hc), Real.lt_sqrt (div_pos hg hc).le]

theorem endpoints (hb : 0 < b) (h9 : 9 < κ) {C γ : ℝ} (hc : 0 < C) (hg : 0 < γ) :
    delta b κ (γ / C) = 0 ↔ γ = low b κ C ∨ γ = high b κ C := by
  obtain ⟨hl, hu⟩ := sq_bounds hb h9
  have ht := div_pos hg hc
  have aux (a : ℝ) (ha : 0 < a) : (γ / C) ^ 2 = a ↔ γ = C * √a := by
    rw [mul_comm C, ← div_eq_iff hc.ne']
    constructor
    · intro h
      rw [← h, Real.sqrt_sq ht.le]
    · intro h
      rw [h, Real.sq_sqrt ha.le]
  rw [delta_split hb h9, mul_assoc, mul_eq_zero,
    or_iff_right (show 4 * b ≠ 0 by positivity), mul_eq_zero, sub_eq_zero, sub_eq_zero,
    show highSq b κ = (γ / C) ^ 2 ↔ (γ / C) ^ 2 = highSq b κ from eq_comm,
    aux _ hl, aux _ (hl.trans hu)]
  rfl

/-- Outside the closed interval the conjugate pair remains nonreal. -/
theorem exterior (hb : 0 < b) (h9 : 9 < κ) {C γ : ℝ} (hc : 0 < C) (hg : 0 < γ) :
    delta b κ (γ / C) < 0 ↔ γ < low b κ C ∨ high b κ C < γ := by
  have hp := (three_iff hb (show 1 < κ by linarith) (div_pos hg hc)).symm.trans
    (resistance_iff hb h9 hc hg)
  have hz := endpoints hb h9 hc hg
  have hu := (interval_bounds hb h9 hc).2
  rw [mem_Ioo] at hp
  grind

/-- The two endpoints are ordinary double roots, never triple roots. -/
theorem endpoint_roots (hb : 0 < b) (h9 : 9 < κ) {C γ : ℝ} (hc : 0 < C)
    (h : γ = low b κ C ∨ γ = high b κ C) :
    ∃ u ∈ Ioo (-(γ / C)) 0, ∃ v ∈ Ioo (-(γ / C)) 0, u ≠ v ∧
      ∀ s, poly b κ (γ / C) s = (s - u) ^ 2 * (s - v) := by
  obtain ⟨hl, hu⟩ := interval_bounds hb h9 hc
  have hg : 0 < γ := by rcases h with rfl | rfl <;> linarith
  have ht := div_pos hg hc
  obtain ⟨u, hu', v, hv, hf⟩ := repeated_root hb (by linarith : 1 < κ) ht
    ((endpoints hb h9 hc hg).mpr h)
  refine ⟨u, hu', v, hv, ?_, hf⟩
  rintro rfl
  exact h9.ne' ((triple_iff (κ := κ) hb ht).mp
    ⟨u, fun s => by rw [hf]; ring⟩).1

/-- The barrier is sharp even when requiring a whole interval of resistance values. -/
theorem sharp (hb : 0 < b) (hk : 1 < κ) {C : ℝ} (hc : 0 < C) :
    (∃ γ : ℝ, 0 < γ ∧ Three (poly b κ (γ / C))) ↔ 9 < κ := by
  constructor
  · rintro ⟨γ, hg, h⟩
    have hd := (three_iff hb hk (div_pos hg hc)).mp h
    by_contra! hle
    rcases hle.eq_or_lt with rfl | hlt
    · rw [critical_delta] at hd
      exact hd.not_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    · exact hd.not_ge (subcritical hb hk hlt _).le
  · intro h9
    obtain ⟨hl, hu⟩ := interval_bounds hb h9 hc
    obtain ⟨γ, hlγ, hγu⟩ := exists_between hu
    exact ⟨γ, hl.trans hlγ, (resistance_iff hb h9 hc (hl.trans hlγ)).mpr ⟨hlγ, hγu⟩⟩

/-! ## Physical coefficients and the critical submergence -/

open Real (tanh cosh sinh artanh)

theorem tanh_strict : StrictMono tanh := by
  intro x y h
  rw [← Real.artanh_lt_artanh_iff
    (show tanh x ∈ Ioo (-1) 1 from ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩)
    (show tanh y ∈ Ioo (-1) 1 from ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩)]
  simpa only [Real.artanh_tanh] using h

theorem tanh_pos {x : ℝ} (hx : 0 < x) : 0 < tanh x := by
  simpa only [Real.tanh_zero] using tanh_strict hx

theorem realize_depth {k H : ℝ} (hk : 0 < k) (hh : 0 < H) (hκ : 1 < κ) :
    depth k H κ ∈ Ioo 0 H ∧ tanh (k * depth k H κ) = tanh (k * H) / κ := by
  have hp := tanh_pos (mul_pos hk hh)
  have hκ' : 0 < κ := by linarith
  have ht := div_pos hp hκ'
  have hl := div_lt_self hp hκ
  have he : tanh (k * depth k H κ) = tanh (k * H) / κ := by
    rw [depth, mul_div_cancel₀ _ hk.ne', Real.tanh_artanh]
    exact ⟨by linarith, hl.trans (Real.tanh_lt_one _)⟩
  refine ⟨⟨?_, ?_⟩, he⟩
  · exact div_pos (Real.artanh_pos ⟨ht, hl.trans (Real.tanh_lt_one _)⟩) hk
  · apply (mul_lt_mul_iff_right₀ hk).mp
    exact tanh_strict.lt_iff_lt.mp (he ▸ hl)

open Filter Topology in
/-- Deep-water limit of the critical submergence for fixed wavenumber. -/
theorem depth_limit {k : ℝ} (hk : 0 < k) :
    Tendsto (fun H => depth k H 9) atTop (𝓝 (artanh (1 / 9) / k)) := by
  have ht : Tendsto (fun H => tanh (k * H)) atTop (𝓝 1) := by
    refine tendsto_order.mpr ⟨fun y hy => ?_, fun y hy => ?_⟩
    · let w := max y 0
      have hw : w ∈ Ioo (-1) 1 :=
        ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _), max_lt hy (by norm_num)⟩
      filter_upwards [eventually_gt_atTop (artanh w / k)] with H hH
      apply lt_of_le_of_lt (le_max_left y 0)
      have hr := (div_lt_iff₀ hk).mp hH
      rw [mul_comm H] at hr
      simpa only [Real.tanh_artanh hw] using tanh_strict hr
    · exact Eventually.of_forall fun H => (Real.tanh_lt_one _).trans hy
  have ha : ContinuousAt artanh (1 / 9) := by
    unfold Real.artanh
    fun_prop (disch := norm_num)
  exact (ha.tendsto.comp (ht.div_const 9)).div_const k

namespace Mode

variable (m : Mode)

theorem C_eq : m.C = (tanh (m.k * m.d) + Real.coth (m.k * (m.H - m.d))) / m.k := by
  rw [Real.coth_eq_cosh_div_sinh]
  rfl

theorem a_pos : 0 < m.a := mul_pos m.hk m.hd
theorem l_pos : 0 < m.l := mul_pos m.hk (sub_pos.mpr m.hH)
theorem sinh_pos : 0 < sinh m.l := Real.sinh_pos_iff.mpr m.l_pos

theorem C_pos : 0 < m.C :=
  div_pos (add_pos (tanh_pos m.a_pos) (div_pos (Real.cosh_pos _) m.sinh_pos)) m.hk

theorem freqSq_pos : 0 < m.freqSq := mul_pos m.hg (mul_pos m.hk (tanh_pos m.a_pos))

theorem ratio_gt : 1 < m.ratio := by
  rw [ratio, one_lt_div (tanh_pos m.a_pos)]
  exact tanh_strict (mul_lt_mul_of_pos_left m.hH m.hk)

theorem stiffness : m.ratio = m.free / m.rigid := by
  unfold ratio free rigid
  rw [mul_div_mul_left _ _ m.hk.ne']

theorem frequency : m.ratio * m.freqSq = m.g * m.free := by
  rw [stiffness, freqSq]
  have hp : 0 < m.rigid := mul_pos m.hk (tanh_pos m.a_pos)
  field_simp

theorem subcritical_iff : m.ratio < 9 ↔ depth m.k m.H 9 < m.d := by
  have he := (realize_depth m.hk (m.hd.trans m.hH) (by norm_num : (1 : ℝ) < 9)).2
  rw [ratio, div_lt_iff₀ (tanh_pos m.a_pos), mul_comm (9 : ℝ),
    ← div_lt_iff₀ (by norm_num : (0 : ℝ) < 9), ← he, tanh_strict.lt_iff_lt,
    a, mul_lt_mul_iff_right₀ m.hk]

theorem ratio_iff (hκ : 1 < κ) : m.ratio = κ ↔ m.d = depth m.k m.H κ := by
  have he := (realize_depth m.hk (m.hd.trans m.hH) hκ).2
  have hp : 0 < κ := by linarith
  rw [ratio, div_eq_iff (tanh_pos m.a_pos).ne', mul_comm κ, ← div_eq_iff hp.ne', he.symm,
    tanh_strict.injective.eq_iff, a, mul_right_inj' m.hk.ne', eq_comm]

/-- Hyperbolic addition gives the exact increase in stiffness across the pole. -/
theorem stiffness_jump : m.rigid + (1 / cosh m.a ^ 2) / m.C = m.free := by
  have ha := (Real.cosh_pos m.a).ne'
  have hl := m.sinh_pos.ne'
  have hk := m.hk.ne'
  have hh : m.k * m.H = m.a + m.l := by unfold a l; ring
  have hn : cosh m.a * cosh m.l + sinh m.a * sinh m.l ≠ 0 := by
    rw [← Real.cosh_add]
    exact (Real.cosh_pos _).ne'
  have he : m.C = (cosh m.a * cosh m.l + sinh m.a * sinh m.l) /
      (m.k * cosh m.a * sinh m.l) := by
    rw [C, Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring
  rw [he, rigid, free, hh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_add, Real.cosh_add]
  field_simp
  linear_combination -sinh m.l * Real.cosh_sq_sub_sinh_sq m.a

/-- Any spread greater than one is realized with the same horizontal mode,
total depth and gravity, by changing the position of the disk alone. -/
theorem realize {k H g : ℝ} (hk : 0 < k) (hh : 0 < H) (hg : 0 < g) (hκ : 1 < κ) :
    ∃ m : Mode, m.k = k ∧ m.H = H ∧ m.g = g ∧ m.d = depth k H κ ∧ m.ratio = κ := by
  obtain ⟨⟨hd, hd'⟩, _⟩ := realize_depth hk hh hκ
  refine ⟨⟨k, H, depth k H κ, g, hk, hd, hd', hg⟩, rfl, rfl, rfl, rfl, ?_⟩
  exact (ratio_iff _ hκ).mpr rfl

/-- With all other physical parameters fixed, the lower bound nine is optimal. -/
theorem arbitrarily_close {k H g ε : ℝ} (hk : 0 < k) (hh : 0 < H) (hg : 0 < g)
    (hε : 0 < ε) :
    ∃ m : Mode, m.k = k ∧ m.H = H ∧ m.g = g ∧ m.ratio ∈ Ioo 9 (9 + ε) ∧
      ∃ γ : ℝ, 0 < γ ∧ Three (poly m.freqSq m.ratio (γ / m.C)) := by
  obtain ⟨m, he, he', he'', _, h⟩ := realize hk hh hg (by linarith : 1 < 9 + ε / 2)
  exact ⟨m, he, he', he'', ⟨by linarith, by linarith⟩,
    (sharp m.freqSq_pos m.ratio_gt m.C_pos).mpr (by linarith)⟩

end Mode

/-! ## Exact transfer across a layer

The upward coordinate starts at the bottom of each layer. The second state is
velocity divided by the horizontal wavenumber. Both states can be complex.
-/

@[simp] theorem ch_zero (k : ℝ) : ch k 0 = 1 := by simp [ch]
@[simp] theorem sh_zero (k : ℝ) : sh k 0 = 0 := by simp [sh]

theorem ch_deriv (k z : ℝ) : HasDerivAt (ch k) (k * sh k z) z := by
  simpa only [mul_one, Complex.ofReal_mul, mul_comm _ (k : ℂ)] using!
    (((hasDerivAt_id' z).const_mul k).cosh.ofReal_comp)

theorem sh_deriv (k z : ℝ) : HasDerivAt (sh k) (k * ch k z) z := by
  simpa only [mul_one, Complex.ofReal_mul, mul_comm _ (k : ℂ)] using!
    (((hasDerivAt_id' z).const_mul k).sinh.ofReal_comp)

@[simp] theorem wave_zero (k : ℝ) (A B : ℂ) : wave k A B 0 = A := by simp [wave]

theorem wave_deriv (k : ℝ) (A B : ℂ) (z : ℝ) :
    HasDerivAt (wave k A B) (k * wave k B A z) z := by
  have h := ((ch_deriv k z).const_mul A).add ((sh_deriv k z).const_mul B)
  rw [show (k : ℂ) * wave k B A z = A * (k * sh k z) + B * (k * ch k z) by
    unfold wave; ring]
  exact h

theorem wave_flow (k L : ℝ) (A B : ℂ) : Flow k L (wave k A B) (wave k B A) :=
  fun z _ => ⟨(wave_deriv k A B z).hasDerivWithinAt, (wave_deriv k B A z).hasDerivWithinAt⟩

namespace Flow

variable {k L : ℝ} {u v : ℝ → ℂ}

theorem swap (h : Flow k L u v) : Flow k L v u := fun z hz => (h z hz).symm

/-- Propagate to any height by differentiating the backward transfer identity. -/
theorem transfer (h : Flow k L u v) {x : ℝ} (hx : x ∈ Icc 0 L) :
    u x = wave k (u 0) (v 0) x := by
  let F := fun z => u z * ch k (x - z) + v z * sh k (x - z)
  have hd (z : ℝ) (hz : z ∈ Icc 0 x) : HasDerivWithinAt F 0 (Icc 0 L) z := by
    obtain ⟨hu, hv⟩ := h z ⟨hz.1, hz.2.trans hx.2⟩
    have ha := (ch_deriv k (x - z)).scomp z ((hasDerivAt_id' z).const_sub x)
    have hb := (sh_deriv k (x - z)).scomp z ((hasDerivAt_id' z).const_sub x)
    have he := (hu.mul ha.hasDerivWithinAt).add (hv.mul hb.hasDerivWithinAt)
    simp only [Function.comp_apply, neg_smul, one_smul] at he
    convert he using 1 <;> first | rfl | ring
  have hc : ContinuousOn F (Icc 0 x) := fun z hz =>
    ((hd z hz).mono (Icc_subset_Icc_right hx.2)).continuousWithinAt
  have he := constant_of_has_deriv_right_zero hc (fun z hz =>
    (hd z (mem_Icc_of_Ico hz)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem (show z ∈ Ico 0 L from ⟨hz.1, hz.2.trans_le hx.2⟩)))
      x (right_mem_Icc.mpr hx.1)
  simpa [F, wave] using he

/-- Zero velocity at the top, together with either zero potential there or
zero velocity at the bottom, forces a positive mode to vanish. -/
theorem vanish (h : Flow k L u v) (hk : 0 < k) (hL : 0 < L)
    (ht : v L = 0) (hb : u L = 0 ∨ v 0 = 0) {z : ℝ} (hz : z ∈ Icc 0 L) :
    u z = 0 ∧ v z = 0 := by
  have he := h.swap.transfer (right_mem_Icc.mpr hL.le)
  rw [ht, wave] at he
  have hv : v 0 = 0 := by
    rcases hb with ha | ha
    · have hf := h.transfer (right_mem_Icc.mpr hL.le)
      rw [ha, wave] at hf
      have hid : ch k L ^ 2 - sh k L ^ 2 = 1 := by
        unfold ch sh
        exact_mod_cast Real.cosh_sq_sub_sinh_sq (k * L)
      linear_combination sh k L * hf - ch k L * he - v 0 * hid
    · exact ha
  have hs : sh k L ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr (mul_pos hk hL)).ne'
  rw [hv, zero_mul, zero_add] at he
  have hu := (mul_eq_zero.mp he.symm).resolve_right hs
  rw [h.transfer hz, h.swap.transfer hz, hu, hv]
  simp [wave]

end Flow

/-- The graph of the exact layer propagator, characterized by its four traces. -/
theorem layer_iff {k L : ℝ} (hL : 0 < L) (A B F V : ℂ) :
    (∃ u v : ℝ → ℂ, Flow k L u v ∧ u 0 = A ∧ v 0 = B ∧ u L = F ∧ v L = V) ↔
      F = wave k A B L ∧ V = wave k B A L := by
  constructor
  · rintro ⟨u, v, h, rfl, rfl, rfl, rfl⟩
    exact ⟨h.transfer (right_mem_Icc.mpr hL.le), h.swap.transfer (right_mem_Icc.mpr hL.le)⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, _, wave_flow k L A B, wave_zero .., wave_zero .., rfl, rfl⟩

namespace Mode

variable (m : Mode)

theorem matching_iff (γ : ℝ) (s F N : ℂ) :
    m.Boundary γ s F N ↔ m.Matching γ s F N := by
  constructor
  · rintro ⟨A, B, P, D, ⟨u, v, h, ha, hb, hf, hn⟩, hl, he⟩
    have ht := right_mem_Icc.mpr m.hd.le
    have hw := h.transfer ht
    have hv := h.swap.transfer ht
    rw [ha, hb, hf] at hw
    rw [hb, ha] at hv
    obtain ⟨hp, hb'⟩ := (layer_iff (sub_pos.mpr m.hH) D 0 P B).mp hl
    simp only [wave, zero_mul, add_zero, zero_add] at hp hb'
    exact ⟨A, B, D, hw, hn.symm.trans (congrArg _ hv), hb', hp ▸ he⟩
  · rintro ⟨A, B, D, rfl, rfl, hb, he⟩
    refine ⟨A, B, D * ch m.k (m.H - m.d), D,
      ⟨_, _, wave_flow _ _ A B, wave_zero .., wave_zero .., rfl, rfl⟩,
      (layer_iff (sub_pos.mpr m.hH) _ _ _ _).mpr ?_, he⟩
    simp [wave, hb]

theorem ch_ne : ch m.k m.d ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'

theorem sh_ne : sh m.k (m.H - m.d) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr m.sinh_pos.ne'

theorem k_ne : (m.k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr m.hk.ne'

theorem upper_flux (A B : ℂ) :
    ((m.k : ℂ) * wave m.k B A m.d - m.rigid * wave m.k A B m.d) * ch m.k m.d = m.k * B := by
  have he : (m.rigid : ℂ) * ch m.k m.d = m.k * sh m.k m.d := by
    unfold rigid a ch sh
    rw [Real.tanh_eq_sinh_div_cosh, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    rw [mul_assoc, div_mul_cancel₀ _ (Real.cosh_pos _).ne']
  have hh : ch m.k m.d ^ 2 - sh m.k m.d ^ 2 = 1 := by
    unfold ch sh
    exact_mod_cast Real.cosh_sq_sub_sinh_sq (m.k * m.d)
  unfold wave
  linear_combination (m.k : ℂ) * B * hh - (A * ch m.k m.d + B * sh m.k m.d) * he

theorem jump_term {B D : ℂ} (hb : B = D * sh m.k (m.H - m.d)) :
    (m.C : ℂ) * m.k * B * ch m.k m.d =
      B * sh m.k m.d + D * ch m.k (m.H - m.d) * ch m.k m.d := by
  have h : m.C * m.k * sinh m.l * cosh m.a =
      sinh m.l * sinh m.a + cosh m.l * cosh m.a := by
    rw [C, div_mul_cancel₀ _ m.hk.ne', Real.tanh_eq_sinh_div_cosh]
    have h₁ := (Real.cosh_pos m.a).ne'
    have h₂ := m.sinh_pos.ne'
    field_simp
  have he : (m.C : ℂ) * m.k * sh m.k (m.H - m.d) * ch m.k m.d =
      sh m.k (m.H - m.d) * sh m.k m.d + ch m.k (m.H - m.d) * ch m.k m.d := by
    unfold ch sh
    exact_mod_cast h
  rw [hb]
  linear_combination D * he

/-- Elimination without dividing by the pole factor, valid also at resonance. -/
theorem boundary_iff (γ : ℝ) (s F N : ℂ) :
    m.Boundary γ s F N ↔
      (γ + (m.C : ℂ) * s) * (N - m.rigid * F) * ch m.k m.d ^ 2 = s * F := by
  have aux (A B D : ℂ) (hf : F = wave m.k A B m.d)
      (hn : N = m.k * wave m.k B A m.d) (hb : B = D * sh m.k (m.H - m.d)) :
      (γ + (m.C : ℂ) * s) * (N - m.rigid * F) * ch m.k m.d ^ 2 - s * F =
        ch m.k m.d * ((γ : ℂ) * m.k * B - s * (A - D * ch m.k (m.H - m.d))) := by
    have hv := m.upper_flux A B
    rw [← hf, ← hn] at hv
    unfold wave at hf
    linear_combination (γ + (m.C : ℂ) * s) * ch m.k m.d * hv + s * m.jump_term hb - s * hf
  rw [matching_iff]
  constructor
  · rintro ⟨A, B, D, hf, hn, hb, hd⟩
    rw [← sub_eq_zero, aux A B D hf hn hb, hd, sub_self, mul_zero]
  · intro h
    let B := (N - m.rigid * F) * ch m.k m.d / m.k
    let A := (F - B * sh m.k m.d) / ch m.k m.d
    let D := B / sh m.k (m.H - m.d)
    have hf : F = wave m.k A B m.d := by
      unfold wave A
      rw [div_mul_cancel₀ _ m.ch_ne, sub_add_cancel]
    have hn : N = m.k * wave m.k B A m.d := by
      have hv := m.upper_flux A B
      rw [← hf, show (m.k : ℂ) * B = (N - m.rigid * F) * ch m.k m.d from
        mul_div_cancel₀ _ m.k_ne] at hv
      exact sub_left_inj.mp (mul_right_cancel₀ m.ch_ne hv.symm)
    have hb : B = D * sh m.k (m.H - m.d) := (div_mul_cancel₀ _ m.sh_ne).symm
    have he := aux A B D hf hn hb
    rw [h, sub_self] at he
    exact ⟨A, B, D, hf, hn, hb,
      sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left m.ch_ne)⟩

theorem dtn_iff {γ : ℝ} {s : ℂ} (h : γ + (m.C : ℂ) * s ≠ 0) (F N : ℂ) :
    m.Boundary γ s F N ↔ N = m.lambda γ s * F := by
  rw [boundary_iff, lambda]
  have hc := m.ch_ne
  field_simp
  constructor <;> intro he <;> linear_combination he

theorem p_explicit (γ : ℝ) (s : ℂ) :
    m.p γ s = s ^ 3 + ↑(γ / m.C) * s ^ 2 + ↑(m.g * m.k * tanh (m.k * m.H)) * s +
      ↑(γ / m.C) * ↑(m.g * m.k * tanh (m.k * m.d)) := by
  have h : m.ratio * m.freqSq = m.g * m.k * tanh (m.k * m.H) := by
    rw [frequency, free, mul_assoc]
  have hb : m.freqSq = m.g * m.k * tanh (m.k * m.d) := by
    rw [freqSq, rigid, a, mul_assoc]
  unfold p poly
  rw [← Complex.ofReal_mul, h, hb]

theorem p_real (γ s : ℝ) :
    m.p γ s = ↑(poly m.freqSq m.ratio (γ / m.C) s) := by simp [p, poly]

theorem residue :
    (m.C : ℂ) * ch m.k m.d ^ 2 * ((m.ratio : ℂ) * m.freqSq - m.freqSq) = m.g := by
  have hr : m.C * cosh m.a ^ 2 * (m.ratio * m.freqSq - m.freqSq) = m.g := by
    rw [frequency, freqSq, ← m.stiffness_jump]
    have hc := m.C_pos.ne'
    have ha := (Real.cosh_pos m.a).ne'
    field_simp
    ring
  unfold ch
  exact_mod_cast hr

/-- Polynomial identity before any pole cancellation. -/
theorem cleared (γ : ℝ) (s : ℂ) :
    (m.C : ℂ) * ch m.k m.d ^ 2 * m.p γ s =
      ch m.k m.d ^ 2 * (γ + m.C * s) * (s ^ 2 + (m.freqSq : ℂ)) + m.g * s := by
  have ht : (m.C : ℂ) * ↑(γ / m.C) = γ := by
    exact_mod_cast mul_div_cancel₀ γ m.C_pos.ne'
  unfold p poly
  linear_combination s * m.residue + ch m.k m.d ^ 2 * (s ^ 2 + (m.freqSq : ℂ)) * ht

theorem C_ne : (m.C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr m.C_pos.ne'

theorem g_ne : (m.g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr m.hg.ne'

theorem pole_factor (γ : ℝ) (s : ℂ) :
    γ + (m.C : ℂ) * s = m.C * (s + ↑(γ / m.C)) := by
  rw [mul_add, Complex.ofReal_div, mul_div_cancel₀ _ m.C_ne, add_comm]

theorem dispersion {γ : ℝ} {s : ℂ} (h : s + ↑(γ / m.C) ≠ 0) :
    s ^ 2 + m.g * m.lambda γ s = m.p γ s / (s + ↑(γ / m.C)) := by
  have he := m.cleared γ s
  rw [pole_factor, freqSq, Complex.ofReal_mul] at he
  rw [lambda, pole_factor]
  have h₁ := m.C_ne
  have h₂ := m.ch_ne
  field_simp
  linear_combination -he

theorem pole_not_root {γ : ℝ} (hg : 0 < γ) : m.p γ (-↑(γ / m.C)) ≠ 0 := by
  intro hp
  have he := m.cleared γ (-↑(γ / m.C))
  rw [hp, pole_factor, neg_add_cancel] at he
  simp [m.g_ne, hg.ne', m.C_ne] at he

/-- This trace relation retains zero modal coefficients. In particular it can
be applied to every component of an infinite superposition at once. -/
theorem surface_iff (γ : ℝ) (s F : ℂ) : m.Surface γ s F ↔ m.p γ s * F = 0 := by
  have aux (N : ℂ) (hn : s ^ 2 * F + m.g * N = 0) :
      (m.C : ℂ) * ch m.k m.d ^ 2 * (m.p γ s * F) =
        -(m.g : ℂ) * ((γ + (m.C : ℂ) * s) * (N - m.rigid * F) * ch m.k m.d ^ 2 - s * F) := by
    have he := m.cleared γ s
    rw [freqSq, Complex.ofReal_mul] at he
    linear_combination F * he + ch m.k m.d ^ 2 * (γ + (m.C : ℂ) * s) * hn
  constructor
  · rintro ⟨N, h, hn⟩
    have he := aux N hn
    rw [(m.boundary_iff ..).mp h, sub_self, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero m.C_ne (pow_ne_zero _ m.ch_ne))
  · intro hp
    let N := -(s ^ 2 * F) / (m.g : ℂ)
    have hn : s ^ 2 * F + m.g * N = 0 := by
      unfold N
      rw [mul_div_cancel₀ _ m.g_ne, add_neg_cancel]
    have he := aux N hn
    rw [hp, mul_zero] at he
    exact ⟨N, (m.boundary_iff ..).mpr
      (sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (neg_ne_zero.mpr m.g_ne))), hn⟩

theorem modal_iff (γ : ℝ) (s : ℂ) :
    (∃ F : ℂ, F ≠ 0 ∧ m.Surface γ s F) ↔ m.p γ s = 0 := by
  simp only [surface_iff, mul_eq_zero]
  exact ⟨fun ⟨_, hf, h⟩ => h.resolve_right hf, fun h => ⟨1, one_ne_zero, Or.inl h⟩⟩

theorem real_modal_iff (γ s : ℝ) :
    (∃ F : ℂ, F ≠ 0 ∧ m.Surface γ s F) ↔ poly m.freqSq m.ratio (γ / m.C) s = 0 := by
  rw [modal_iff, p_real, Complex.ofReal_eq_zero]

end Mode

/-! ## Hilbert space formulation

The horizontal Neumann operator on the mean-zero space is specified by a
Hilbert basis and positive wavenumbers. We use its graph, allowing unbounded
eigenvalues. The vertical derivatives here are derivatives in the Hilbert norm.
-/

open scoped InnerProductSpace

namespace Cylinder

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (c : Cylinder ι) (e : HilbertBasis ι ℂ E)

theorem project_layer {u v : ℝ → E} {L : ℝ} (h : c.Harmonic e L u v) (i : ι) :
    Flow (c.k i) L (fun z => ⟪e i, u z⟫_ℂ) (fun z => ⟪e i, v z⟫_ℂ / c.k i) := by
  intro z hz
  obtain ⟨hu, w, hv, hw⟩ := h z hz
  have h₀ := hasDerivWithinAt_const z (Icc 0 L) (e i)
  have hk := (c.mode i).k_ne
  change (c.k i : ℂ) ≠ 0 at hk
  constructor
  · rw [mul_div_cancel₀ _ hk]
    simpa only [inner_zero_left, add_zero] using h₀.inner ℂ hu
  · have hd := (h₀.inner ℂ hv).div_const (c.k i : ℂ)
    rw [inner_zero_left, add_zero, hw i, sq, mul_assoc, mul_div_cancel_left₀ _ hk] at hd
    exact hd

theorem zero_of_coefficients {u : E} (h : ∀ i, ⟪e i, u⟫_ℂ = 0) : u = 0 := by
  apply e.repr.injective
  ext : 1
  funext i
  rw [map_zero, e.repr_apply_apply]
  exact h i

theorem vanish_layer {L : ℝ} {u v : ℝ → E} (h : c.Harmonic e L u v) (hL : 0 < L)
    (ht : v L = 0) (hb : u L = 0 ∨ v 0 = 0) {z : ℝ} (hz : z ∈ Icc 0 L) :
    u z = 0 ∧ v z = 0 := by
  have hc (i : ι) : ⟪e i, u z⟫_ℂ = 0 ∧ ⟪e i, v z⟫_ℂ / c.k i = 0 :=
    (c.project_layer e h i).vanish (c.hk i) hL (by simp [ht])
      (by rcases hb with hb | hb <;> simp [hb]) hz
  exact ⟨zero_of_coefficients e (fun i => (hc i).1), zero_of_coefficients e fun i =>
    (div_eq_zero_iff.mp (hc i).2).resolve_right (c.mode i).k_ne⟩

/-- The nonconstant sector has no hidden modes with zero surface trace.
Only the bottom, continuity of velocity, and free-surface conditions are needed. -/
theorem zero_trace {u v p w : ℝ → E} {s : ℂ} (hu : c.Harmonic e c.d u v)
    (hp : c.Harmonic e (c.H - c.d) p w) (hw : w 0 = 0) (hv : v 0 = w (c.H - c.d))
    (hs : s ^ 2 • u c.d + (c.g : ℂ) • v c.d = 0) (hf : u c.d = 0) :
    (∀ z ∈ Icc 0 c.d, u z = 0 ∧ v z = 0) ∧
      ∀ z ∈ Icc 0 (c.H - c.d), p z = 0 ∧ w z = 0 := by
  have hg : (c.g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.hg.ne'
  rw [hf, smul_zero, zero_add, smul_eq_zero, or_iff_right hg] at hs
  have ht := fun z hz => c.vanish_layer e hu c.hd hs (Or.inl hf) (z := z) hz
  have hj := (ht 0 (left_mem_Icc.mpr c.hd.le)).2
  rw [hv] at hj
  exact ⟨ht, fun z hz => c.vanish_layer e hp (sub_pos.mpr c.hH) hj (Or.inr hw) hz⟩

theorem project {γ : ℝ} {s : ℂ} {F : E} (h : c.Problem e γ s F) (i : ι) :
    (c.mode i).Surface γ s ⟪e i, F⟫_ℂ := by
  obtain ⟨u, v, p, w, hu, hp, hw, hv, hd, hf, hs⟩ := h
  have hk : (c.k i : ℂ) ≠ 0 := (c.mode i).k_ne
  refine ⟨⟪e i, v c.d⟫_ℂ, ⟨⟪e i, u 0⟫_ℂ, ⟪e i, v 0⟫_ℂ / c.k i,
    ⟪e i, p (c.H - c.d)⟫_ℂ, ⟪e i, p 0⟫_ℂ, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨_, _, c.project_layer e hu i, rfl, rfl, congrArg _ hf, mul_div_cancel₀ _ hk⟩
  · exact ⟨_, _, c.project_layer e hp i, rfl, by simp [hw], rfl, by rw [hv]; rfl⟩
  · have hd' := congrArg (fun y => ⟪e i, y⟫_ℂ) hd
    simp only [inner_smul_right, inner_sub_right] at hd'
    change (γ : ℂ) * c.k i * _ = _
    rw [mul_assoc, mul_div_cancel₀ _ hk]
    exact hd'
  · have hs' := congrArg (fun y => ⟪e i, y⟫_ℂ) hs
    simpa only [inner_add_right, inner_smul_right, inner_zero_right, mode] using hs'

theorem lift_layer {u v : ℝ → ℂ} {L : ℝ} (i : ι) (h : Flow (c.k i) L u v) :
    c.Harmonic e L (fun z => u z • e i) (fun z => ((c.k i : ℂ) * v z) • e i) := by
  intro z hz
  obtain ⟨hu, hv⟩ := h z hz
  refine ⟨hu.smul_const _, _, (hv.const_mul (c.k i : ℂ)).smul_const _, ?_⟩
  intro j
  rw [inner_smul_right, inner_smul_right]
  by_cases hji : j = i
  · subst j
    ring
  · rw [e.orthonormal.2 hji, mul_zero, mul_zero, mul_zero]

/-- Every mode can be lifted without a truncation or an inverse at a pole. -/
theorem lift_surface {γ : ℝ} {s F : ℂ} (i : ι) (h : (c.mode i).Surface γ s F) :
    c.Problem e γ s (F • e i) := by
  obtain ⟨N, ⟨A, B, P, D, ⟨u, v, hu, ha, hb, hf, hn⟩,
    ⟨p, w, hp, _, hw, hP, hv⟩, hd⟩, hs⟩ := h
  simp only [mode] at *
  refine ⟨_, _, _, _, c.lift_layer e i hu, c.lift_layer e i hp, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hw]
  · rw [hb, hv]
  · rw [ha, hb, hP, ← sub_smul, smul_smul, smul_smul, ← mul_assoc, hd]
  · rw [hf]
  · rw [hn, smul_smul, smul_smul, ← add_smul, hs, zero_smul]

/-- The exact point spectrum of the strong problem with nonzero surface trace
is the union of the modal zero sets, with arbitrary index set. -/
theorem spectrum_iff (γ : ℝ) (s : ℂ) :
    (∃ F : E, F ≠ 0 ∧ c.Problem e γ s F) ↔ ∃ i, (c.mode i).p γ s = 0 := by
  constructor
  · rintro ⟨F, hn, h⟩
    by_contra! he
    apply hn
    apply zero_of_coefficients e
    intro i
    have hi := ((c.mode i).surface_iff ..).mp (c.project e h i)
    exact (mul_eq_zero.mp hi).resolve_left (he i)
  · rintro ⟨i, hi⟩
    obtain ⟨F, hn, h⟩ := ((c.mode i).modal_iff ..).mpr hi
    exact ⟨_, smul_ne_zero hn (e.orthonormal.ne_zero i), c.lift_surface e i h⟩

end Cylinder

/-! ## Spectral consequences -/

/-- In the one-real-root case the other two roots form a strictly decaying
nonreal conjugate pair. The factorization holds at every complex argument. -/
theorem oscillatory_pair (hb : 0 < b) (hk : 1 < κ) (ht : 0 < τ) (hd : delta b κ τ < 0) :
    ∃ r ∈ Ioo (-τ) 0, ∃ σ : ℝ, 0 < σ ∧ ∃ ω : ℝ, 0 < ω ∧
      ∀ s : ℂ, poly (b : ℂ) κ τ s =
        (s - r) * (s + σ - Complex.I * ω) * (s + σ + Complex.I * ω) := by
  obtain ⟨r, hr, he⟩ := exists_root hb hk ht
  let D := discrim 1 (τ + r) (κ * b + r * (τ + r))
  have hn : D < 0 := by
    rw [delta_factor he] at hd
    by_contra! h
    exact hd.not_ge (mul_nonneg h (sq_nonneg _))
  refine ⟨r, hr, (τ + r) / 2, by linarith [hr.1], √(-D) / 2,
    div_pos (Real.sqrt_pos.mpr (neg_pos.mpr hn)) (by norm_num), fun s => ?_⟩
  have hc : (r : ℂ) ^ 3 + τ * (r : ℂ) ^ 2 + (κ : ℂ) * b * r + (τ : ℂ) * b = 0 := by
    unfold poly at he
    exact_mod_cast he
  have hs : ((↑(√(-D)) : ℂ)) ^ 2 =
      -(((τ : ℂ) + r) ^ 2 - 4 * ((κ : ℂ) * b + (r : ℂ) * (τ + (r : ℂ)))) := by
    have hd' : √(-D) ^ 2 = -((τ + r) ^ 2 - 4 * (κ * b + r * (τ + r))) := by
      rw [Real.sq_sqrt (by linarith)]
      unfold D discrim
      ring
    exact_mod_cast hd'
  unfold poly
  rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat]
  linear_combination hc + (s - r) * (↑(√(-D)) : ℂ) ^ 2 / 4 * Complex.I_sq - (s - r) / 4 * hs

/-- An ordinary solid bottom at depth L gives the multiplier k tanh(k L). -/
theorem solid_bottom {k L : ℝ} (hL : 0 < L) (F N : ℂ) :
    (∃ u v : ℝ → ℂ, Flow k L u v ∧ v 0 = 0 ∧ u L = F ∧ k * v L = N) ↔
      N = ↑(k * tanh (k * L)) * F := by
  have hc : ch k L ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have ht : (↑(k * tanh (k * L)) : ℂ) = k * (sh k L / ch k L) := by
    rw [Real.tanh_eq_sinh_div_cosh, Complex.ofReal_mul, Complex.ofReal_div]
    rfl
  rw [ht]
  constructor
  · rintro ⟨u, v, h, hv, rfl, rfl⟩
    have hL' := right_mem_Icc.mpr hL.le
    rw [h.transfer hL', h.swap.transfer hL', hv]
    simp only [wave, zero_mul, add_zero, zero_add]
    field_simp
  · intro hn
    refine ⟨_, _, wave_flow k L (F / ch k L) 0, wave_zero .., ?_, ?_⟩
    · simp only [wave, zero_mul, add_zero, div_mul_cancel₀ _ hc]
    · rw [hn]
      simp only [wave, zero_mul, zero_add]
      field_simp

namespace Mode

variable (m : Mode)

/-- Below the barrier there is precisely one real surface frequency. The
surface equation has positive slope there after division by the pole factor. -/
theorem below {γ : ℝ} (hg : 0 < γ) (h : m.ratio < 9) :
    ∃ r ∈ Ioo (-(γ / m.C)) 0,
      (∀ x : ℝ, (∃ F : ℂ, F ≠ 0 ∧ m.Surface γ x F) ↔ x = r) ∧
      0 < deriv (fun x => poly m.freqSq m.ratio (γ / m.C) x / (x + γ / m.C)) r := by
  have ht := div_pos hg m.C_pos
  obtain ⟨r, hr, hu, hd, hp⟩ := one_root m.freqSq_pos m.ratio_gt ht
    (subcritical m.freqSq_pos m.ratio_gt h _)
  have hr' : 0 < r + γ / m.C := by linarith [hr.1]
  refine ⟨r, hr, fun x => (m.real_modal_iff γ x).trans (hu x), ?_⟩
  have he := hd.div ((hasDerivAt_id' r).add_const (γ / m.C)) hr'.ne'
  refine lt_of_lt_of_eq ?_ he.deriv.symm
  rw [(hu r).mpr rfl]
  simp only [zero_mul, sub_zero]
  positivity

/-- The triple root is an identity in the complex spectral variable. -/
theorem critical (h : m.ratio = 9) (s : ℂ) :
    m.p (m.C * (3 * √(3 * m.freqSq))) s = (s + ↑(√(3 * m.freqSq))) ^ 3 := by
  have hp := m.freqSq_pos
  have hs : (↑(√(3 * m.freqSq)) : ℂ) ^ 2 = 3 * (m.freqSq : ℂ) := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ 3 * m.freqSq by positivity)
  rw [p, h, mul_div_cancel_left₀ _ m.C_pos.ne', poly,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_ofNat]
  linear_combination -(3 * s + ↑(√(3 * m.freqSq))) * hs

/-- At a supercritical spread this is the exact interval, in resistance units. -/
theorem interval (h : 9 < m.ratio) :
    0 < low m.freqSq m.ratio m.C ∧
    low m.freqSq m.ratio m.C < high m.freqSq m.ratio m.C ∧
    ∀ γ : ℝ, 0 < γ → (Three (poly m.freqSq m.ratio (γ / m.C)) ↔
      γ ∈ Ioo (low m.freqSq m.ratio m.C) (high m.freqSq m.ratio m.C)) := by
  obtain ⟨hl, hu⟩ := interval_bounds m.freqSq_pos h m.C_pos
  exact ⟨hl, hu, fun _ => resistance_iff m.freqSq_pos h m.C_pos⟩

/-- Inside the interval the middle zero has negative slope for the rational
dispersion function. All three zeros lie strictly between the pole and zero. -/
theorem middle_signature {γ : ℝ} (h : 9 < m.ratio)
    (hi : γ ∈ Ioo (low m.freqSq m.ratio m.C) (high m.freqSq m.ratio m.C)) :
    ∃ x y z : ℝ, -(γ / m.C) < x ∧ x < y ∧ y < z ∧ z < 0 ∧
      (∀ s, poly m.freqSq m.ratio (γ / m.C) s = (s - x) * (s - y) * (s - z)) ∧
      deriv (fun s => poly m.freqSq m.ratio (γ / m.C) s / (s + γ / m.C)) y < 0 := by
  have hg := (m.interval h).1.trans hi.1
  have ht := div_pos hg m.C_pos
  have hd := (three_iff m.freqSq_pos m.ratio_gt ht).mp (((m.interval h).2.2 γ hg).mpr hi)
  obtain ⟨x, y, z, hx, hxy, hyz, hz, hf⟩ := three_factors m.freqSq_pos m.ratio_gt ht hd
  refine ⟨x, y, z, hx, hxy, hyz, hz, hf, ?_⟩
  have hy : 0 < y + γ / m.C := by linarith
  have he := ((((hasDerivAt_id' y).sub_const x).mul ((hasDerivAt_id' y).sub_const y)).mul
    ((hasDerivAt_id' y).sub_const z)).div ((hasDerivAt_id' y).add_const (γ / m.C)) hy.ne'
  simp only [Pi.mul_apply, sub_self, zero_mul, mul_zero, zero_add, add_zero, sub_zero,
    mul_one] at he
  simp_rw [hf]
  refine lt_of_eq_of_lt he.deriv ?_
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (sub_pos.mpr hxy) (sub_neg.mpr hyz)) hy) (by positivity)

end Mode

namespace Cylinder

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (c : Cylinder ι) (e : HilbertBasis ι ℂ E)

/-- The same horizontal mode gives both implications, even if other modes
have coincident roots. -/
theorem basis_iff (i : ι) (γ : ℝ) (s : ℂ) :
    c.Problem e γ s (e i) ↔ (c.mode i).p γ s = 0 := by
  constructor
  · intro h
    classical
    have he := ((c.mode i).surface_iff ..).mp (c.project e h i)
    simpa only [orthonormal_iff_ite.mp e.orthonormal i i, ite_true, mul_one] using he
  · intro h
    have hs : (c.mode i).Surface γ s 1 := ((c.mode i).surface_iff ..).mpr (by rw [h, zero_mul])
    simpa only [one_smul] using c.lift_surface e i hs

theorem overdamped_iff (i : ι) (γ : ℝ) :
    c.Overdamped e i γ ↔ Three (poly (c.mode i).freqSq (c.mode i).ratio (γ / (c.mode i).C)) := by
  simp only [Overdamped, Three, basis_iff, Mode.p_real, Complex.ofReal_eq_zero]

theorem barrier (i : ι) :
    (∃ γ : ℝ, 0 < γ ∧ c.Overdamped e i γ) ↔ 9 < (c.mode i).ratio := by
  simp only [overdamped_iff]
  exact sharp (c.mode i).freqSq_pos (c.mode i).ratio_gt (c.mode i).C_pos

/-- For any fixed horizontal spectrum, height, gravity, and mode, the disk
can be placed to give any prescribed stiffness spread greater than one. -/
theorem set_ratio (i : ι) (hκ : 1 < κ) :
    ∃ c' : Cylinder ι, c'.k = c.k ∧ c'.H = c.H ∧ c'.g = c.g ∧
      c'.d = depth (c.k i) c.H κ ∧ (c'.mode i).ratio = κ := by
  obtain ⟨⟨hd, hd'⟩, _⟩ := realize_depth (c.hk i) (c.hd.trans c.hH) hκ
  refine ⟨{ c with d := depth (c.k i) c.H κ, hd := hd, hH := hd' }, rfl, rfl, rfl, rfl, ?_⟩
  exact (Mode.ratio_iff _ hκ).mpr rfl

/-- The exact critical mode and a nonzero vector solution at its triple root. -/
theorem critical (i : ι) (h : (c.mode i).ratio = 9) :
    let m := c.mode i
    let r := √(3 * m.freqSq)
    let γ := m.C * (3 * r)
    0 < γ ∧ 0 < r ∧ c.Problem e γ (-↑r) (e i) ∧
      ∀ s : ℂ, m.p γ s = (s + ↑r) ^ 3 := by
  let m := c.mode i
  have hp := m.freqSq_pos
  have hc := m.C_pos
  change 0 < m.C * (3 * √(3 * m.freqSq)) ∧ 0 < √(3 * m.freqSq) ∧ _
  refine ⟨by positivity, by positivity, ?_, m.critical h⟩
  rw [basis_iff, Mode.critical _ h, neg_add_cancel]
  norm_num

/-- Sharpness for the vector equations, with an open interval of resistances
at every chosen supercritical spread, arbitrarily close to nine. -/
theorem sharpness (i : ι) (h9 : 9 < κ) :
    ∃ c' : Cylinder ι, c'.k = c.k ∧ c'.H = c.H ∧ c'.g = c.g ∧
      (c'.mode i).ratio = κ ∧
      ∃ l u : ℝ, 0 < l ∧ l < u ∧
        ∀ γ : ℝ, 0 < γ → (c'.Overdamped e i γ ↔ γ ∈ Ioo l u) := by
  obtain ⟨c', hk, hh, hg, _, hr⟩ := c.set_ratio i (by linarith : 1 < κ)
  obtain ⟨hl, hu, hi⟩ := (c'.mode i).interval (hr.symm ▸ h9)
  exact ⟨c', hk, hh, hg, hr, _, _, hl, hu, fun γ hp =>
    (c'.overdamped_iff e i γ).trans (hi γ hp)⟩

end Cylinder

/-! ## Examples -/

/-- The integer example factors as (s+1)(s+2)(s+3). -/
example : (6 : ℝ) ∈ Ioo (low 1 11 1) (high 1 11 1) := by
  apply (resistance_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp
  exact ⟨-3, -2, -1, by norm_num, by norm_num, by norm_num, by norm_num [poly],
    by norm_num [poly], by norm_num [poly]⟩

example : ∃! x : ℝ, poly 1 8 5 x = 0 := by
  obtain ⟨r, _, h, _⟩ := one_root (b := 1) (κ := 8) (τ := 5) (by norm_num) (by norm_num)
    (by norm_num) (subcritical (by norm_num) (by norm_num) (by norm_num) _)
  exact ⟨r, (h r).mpr rfl, fun x => (h x).mp⟩

example (s : ℝ) : poly 3 9 9 s = (s + 3) ^ 3 := by unfold poly; ring

open scoped lp

/-- An infinite sequence of unbounded horizontal wavenumbers, with unit gravity. -/
def sample : Cylinder ℕ where
  k n := n + 1
  H := 3
  d := 1
  g := 1
  hk := fun n => by positivity
  hd := by norm_num
  hH := by norm_num
  hg := by norm_num

/-- A nonempty resistance interval of strong solutions in the Hilbert space ℓ². -/
example :
    ∃ c : Cylinder ℕ, c.k = sample.k ∧ c.H = 3 ∧ c.g = 1 ∧
      (c.mode 0).ratio = 11 ∧ ∃ l u : ℝ, 0 < l ∧ l < u ∧
      ∀ γ : ℝ, 0 < γ → (c.Overdamped (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) 0 γ ↔ γ ∈ Ioo l u) :=
  sample.sharpness _ 0 (by norm_num : (9 : ℝ) < 11)

example :
    ∃ c : Cylinder ℕ, c.k = sample.k ∧ (c.mode 0).ratio = 9 ∧
      ∃ γ r : ℝ, 0 < γ ∧ 0 < r ∧
      c.Problem (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) γ (-↑r)
        ((default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) 0) ∧
      ∀ s : ℂ, (c.mode 0).p γ s = (s + ↑r) ^ 3 := by
  obtain ⟨c, hk, _, _, _, hr⟩ := sample.set_ratio 0 (by norm_num : (1 : ℝ) < 9)
  exact ⟨c, hk, hr, _, _, c.critical (default : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ)) 0 hr⟩

end Sloshing.Disk
