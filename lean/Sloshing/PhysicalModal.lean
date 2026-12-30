-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Modal

public import Sloshing.Definitions

@[expose] public section
noncomputable section
namespace Sloshing.PhysicalModal

/-! # Mass and frequency bounds

The test is the centered horizontal coordinate times depth. All modal
witnesses are specified by equality of their two data fields.
-/

open Sloshing.Modal Sloshing.Modal.Troesch MeasureTheory
open scoped RealInnerProductSpace Real

/-- The test vanishes on the whole top plane. Its vertical derivative
drops out of the pairing with a horizontal coordinate. -/
theorem product_gradients {u v : ℝ} (he : u ^ 2 + v ^ 2 = 1) (b x y z : ℝ) :
    depthProduct u v b x y 0 = 0 ∧
    dx (depthProduct u v b) x y z = u * (-z) ∧
    dy (depthProduct u v b) x y z = v * (-z) ∧
    dz (depthProduct u v b) x y z = -coordinate u v b x y z ∧
    flux (coordinate u v b) (coordinate u v b) x y z = 1 ∧
    flux (coordinate u v b) (depthProduct u v b) x y z = -z := by
  have cx : dx (coordinate u v b) x y z = u := by simp [dx, coordinate]
  have cy : dy (coordinate u v b) x y z = v := by simp [dy, coordinate]
  have cz : dz (coordinate u v b) x y z = 0 := by simp [dz, coordinate]
  have px : dx (depthProduct u v b) x y z = u * (-z) := by
    simp [dx, depthProduct, coordinate]
  have py : dy (depthProduct u v b) x y z = v * (-z) := by
    simp [dy, depthProduct, coordinate]
  have pz : dz (depthProduct u v b) x y z = -coordinate u v b x y z := by
    simp [dz, depthProduct, coordinate]
  refine ⟨by simp [depthProduct], px, py, pz, ?_, ?_⟩
  · simpa [flux, cx, cy, cz, sq] using he
  · rw [flux, cx, cy, cz, px, py, zero_mul, add_zero, ← mul_assoc, ← mul_assoc,
      ← add_mul, ← sq, ← sq, he, one_mul]

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : E →L[ℝ] H}

/-- Only two Dirichlet pairings and the test's surface norm are needed
from the realization of the polynomials as energy vectors X and W. -/
theorem impulse {X W : E} {u v b : ℝ} (he : u ^ 2 + v ^ 2 = 1)
    {μ : Measure Point} [IsFiniteMeasure μ] (hm : μ ≠ 0)
    (hd : ∀ᵐ p ∂μ, p.2.2 < 0) (hi : Integrable (fun p => -p.2.2) μ)
    {ν : Measure (ℝ × ℝ)}
    (ht : ‖T W‖ ^ 2 = ∫ p, depthProduct u v b p.1 p.2 0 ^ 2 ∂ν)
    (hxx : ⟪X, X⟫ = ∫ p, flux (coordinate u v b) (coordinate u v b) p.1 p.2.1 p.2.2 ∂μ)
    (hxw : ⟪X, W⟫ = ∫ p, flux (coordinate u v b) (depthProduct u v b) p.1 p.2.1 p.2.2 ∂μ) :
    T W = 0 ∧ ‖X‖ ^ 2 = μ.real Set.univ ∧
    ⟪X, W⟫ = (∫ p, -p.2.2 ∂μ) ∧ 0 < ⟪X, W⟫ ∧
    0 < ‖T.ker.starProjection X‖ ^ 2 := by
  have hw : T W = 0 := by
    simpa [depthProduct] using ht
  have hV : ‖X‖ ^ 2 = μ.real Set.univ := by
    rw [real_inner_self_eq_norm_sq] at hxx
    refine hxx.trans ?_
    calc
      _ = ∫ _ : Point, (1 : ℝ) ∂μ := integral_congr_ae <| Filter.Eventually.of_forall
        fun p => (product_gradients he b p.1 p.2.1 p.2.2).2.2.2.2.1
      _ = _ := by simp [integral_const]
  have hp : ⟪X, W⟫ = ∫ p, -p.2.2 ∂μ := hxw.trans <| integral_congr_ae <|
    Filter.Eventually.of_forall fun p => (product_gradients he b p.1 p.2.1 p.2.2).2.2.2.2.2
  have hpos : 0 < ⟪X, W⟫ := by
    rw [hp]
    have := ae_neBot.mpr hm
    have h : ∀ᵐ p ∂μ, 0 < -p.2.2 := hd.mono fun _ hz => neg_pos.mpr hz
    have hnn : 0 ≤ᵐ[μ] fun p => -p.2.2 := h.mono fun _ hz => hz.le
    refine (integral_nonneg_of_ae hnn).lt_of_ne fun hz => ?_
    obtain ⟨p, hlt, heq⟩ := (h.and ((integral_eq_zero_iff_of_nonneg_ae hnn hi).mp hz.symm)).exists
    exact hlt.ne' heq
  exact ⟨hw, hV, hp, hpos, impulse_pos hw hpos.ne'⟩

/-- Law 1.1 with volume obtained by integration. The first listed rate is
the global minimum, even if its entire eigenspace is inactive. -/
theorem Steklov.ceilings (S : Steklov T) {X W : E} {ρ u v b : ℝ}
    (hρ : 0 < ρ) (hx : T X ≠ 0) (he : u ^ 2 + v ^ 2 = 1)
    {μ : Measure Point} [IsFiniteMeasure μ] (hm : μ ≠ 0)
    (hd : ∀ᵐ p ∂μ, p.2.2 < 0) (hi : Integrable (fun p => -p.2.2) μ)
    {ν : Measure (ℝ × ℝ)}
    (ht : ‖T W‖ ^ 2 = ∫ p, depthProduct u v b p.1 p.2 0 ^ 2 ∂ν)
    (hxx : ⟪X, X⟫ = ∫ p, flux (coordinate u v b) (coordinate u v b) p.1 p.2.1 p.2.2 ∂μ)
    (hxw : ⟪X, W⟫ = ∫ p, flux (coordinate u v b) (depthProduct u v b) p.1 p.2.1 p.2.2 ∂μ) :
    let V := μ.real Set.univ
    let I := ‖T X‖ ^ 2
    let P := ρ * ‖T.ker.starProjection X‖ ^ 2
    ∃ D : Modes, D.rate = S.rate ∧ D.mass = S.modalMass X ρ ∧
      HasSum D.mass (ρ * V - P) ∧ HasSum (fun n => D.mass n / D.rate n) (ρ * I) ∧
      IsLeast {a | ∃ y, TraceEigen T y a} (S.rate 0) ∧
      IsLeast {a | ∃ n, 0 < D.mass n ∧ D.rate n = a} D.first ∧
      (S.rate 0 = D.first ↔ ∃ n, 0 < D.mass n ∧ D.rate n = S.rate 0) ∧
      0 < P ∧ S.rate 0 ≤ D.first ∧ D.first ≤ (ρ * V - P) / (ρ * I) ∧
      (ρ * V - P) / (ρ * I) < V / I ∧ P ≤ ρ * V - D.first * (ρ * I) ∧
      (D.first = (ρ * V - P) / (ρ * I) ↔ TraceEigen T X D.first) ∧
      (P = ρ * V - D.first * (ρ * I) ↔ TraceEigen T X D.first) := by
  obtain ⟨hw, hV, _, hp, _⟩ := impulse he hm hd hi ht hxx hxw
  let D := S.modes hx hρ
  refine ⟨D, rfl, rfl, ?_, S.compliance_sum X ρ, S.global_min, D.first_least,
    D.global_eq_iff, S.ceilings hx hρ _ hV hw hp.ne'⟩
  rw [← (S.sum_rules hx hρ _ hV).1]
  exact D.finiteMass.hasSum

/-- Law 1.2. Both upper contacts and the finite second-level lower
contact are stated for the same data, including repeated rates. -/
theorem Steklov.contacts (S : Steklov T) {X : E} {ρ : ℝ} (hx : T X ≠ 0) (hρ : 0 < ρ) :
    let C := ρ * ‖X - T.ker.starProjection X‖ ^ 2
    let A := ρ * ‖T X‖ ^ 2
    ∃ D : Modes, D.rate = S.rate ∧ D.mass = S.modalMass X ρ ∧
      D.total = C ∧ D.compliance = A ∧
      D.fundamental ≤ D.first * A ∧ D.first * A ≤ C ∧
      (D.fundamental = D.first * A ↔ TraceEigen T X D.first) ∧
      (D.first * A = C ↔ TraceEigen T X D.first) ∧
      (D.second = ⊤ ↔ TraceEigen T X D.first) ∧
      (∀ b : ℝ, D.second = ↑b →
        IsLeast {a | ∃ n, D.higher n ∧ D.rate n = a} b ∧ D.first < b ∧
        A ≤ D.fundamental / D.first + (C - D.fundamental) / b ∧
        D.first * (b * A - C) / (b - D.first) ≤ D.fundamental ∧
        (D.first * (b * A - C) / (b - D.first) = D.fundamental ↔
          ∀ n, b < D.rate n → D.mass n = 0)) := by
  let D := S.modes hx hρ
  obtain ⟨hl, hu, el, eu, ht⟩ := S.contacts hx hρ
  refine ⟨D, rfl, rfl, S.total_eq hx hρ, S.compliance_eq hx hρ, hl, hu, el, eu, ht, ?_⟩
  intro b hb
  have hc : D.total = ρ * ‖X - T.ker.starProjection X‖ ^ 2 := S.total_eq hx hρ
  have ha : D.compliance = ρ * ‖T X‖ ^ 2 := S.compliance_eq hx hρ
  rw [← hc, ← ha]
  exact ⟨D.second_least hb, D.gap hb, (D.split_compliance hb).1, D.lower hb⟩

private theorem next_le {D F : Modes} (hf : D.first = F.first)
    (he : ∀ a, D.block a = F.block a) : D.second ≤ F.second := by
  by_cases ht : F.second = ⊤
  · rw [ht]
    exact le_top
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp ht
  symm at hb
  obtain ⟨n, hn, hrate⟩ := (F.second_least hb).1
  have hp : 0 < D.block b := by
    rw [he, Modes.block_pos]
    exact ⟨n, hn.1, hrate⟩
  obtain ⟨m, hm, hr⟩ := (D.block_pos b).mp hp
  have hg : D.first < D.rate m := by rw [hf, hr]; exact F.gap hb
  have hne : D.second ≠ ⊤ := fun h => hg.ne ((D.second_top.mp h) m hm).symm
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hne
  symm at ha
  rw [hb, ha, WithTop.coe_le_coe]
  exact (D.second_least ha).2 ⟨m, ⟨hm, hg⟩, hr⟩

/-- Changing the weak eigenbasis preserves all block masses and both
active rates, including infinity when there is no higher active level. -/
theorem Steklov.invariance (S U : Steklov T) {X : E} {ρ : ℝ} (hx : T X ≠ 0) (hρ : 0 < ρ) :
    ∃ D F : Modes, D.rate = S.rate ∧ D.mass = S.modalMass X ρ ∧
      F.rate = U.rate ∧ F.mass = U.modalMass X ρ ∧
      (∀ a, D.block a = F.block a) ∧ D.first = F.first ∧
      D.fundamental = F.fundamental ∧ D.second = F.second := by
  have hb (a : ℝ) := (S.block_eq hx hρ a).trans (U.block_eq hx hρ a).symm
  have hf := S.first_invariant hx hρ U
  exact ⟨S.modes hx hρ, U.modes hx hρ, rfl, rfl, rfl, rfl, hb, hf,
    S.fundamental_invariant hx hρ U,
    le_antisymm (next_le hf hb) (next_le hf.symm fun a => (hb a).symm)⟩

/-- Law 1.3. The two norm identifications fix the volume and the
directional second moment. OddFundamental supplies the global mode. -/
theorem Troesch.family (S : Steklov T) {X U : E} {a R u v ρ : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hm : a * R ≤ 1) (hρ : 0 < ρ)
    (G : Green T X U a u v) (K : OddFundamental S X u v)
    (hV : ‖X‖ ^ 2 = vol a R) (hI : ‖T X‖ ^ 2 = moment R) :
    let P := ρ * ‖T.ker.starProjection X‖ ^ 2
    ∃ D : Modes, D.rate = S.rate ∧ D.mass = S.modalMass X ρ ∧
      S.rate 0 = a ∧ D.first = a ∧ D.second = ⊤ ∧ TraceEigen T X a ∧
      D.fundamental = D.total ∧ D.total = ρ * vol a R - P ∧
      D.total = a * (ρ * moment R) ∧ 0 < P ∧ a < vol a R / moment R ∧
      (a * R = 1 → P / (ρ * vol a R) = 1 / 4 ∧
        vol a R / moment R = 4 / (3 * R) ∧ a = 1 / R) := by
  obtain ⟨hg, hf, hs, he, ht, hp, hl, hc⟩ :=
    Sloshing.Modal.Troesch.family S ha hR hm hρ G K hV hI
  exact ⟨S.modes K.trace_ne hρ, rfl, rfl, hg, hf, hs, eigen G K.trace_ne,
    he, (S.sum_rules K.trace_ne hρ _ hV).1, ht, hp, hl, hc⟩

open Sloshing.Modal.Compartments

omit [CompleteSpace E] in
/-- A surface realization in L² gives the coordinate moment, test norm
and coefficients used in the ceiling. The coordinate varies on a set
of positive measure relative to the chosen axis b. -/
theorem Steklov.surface (S : Steklov T) {X W : E} {u v b : ℝ} (ρ : ℝ)
    {ν : Measure (ℝ × ℝ)} (r : H → ℝ × ℝ → ℝ)
    (hr : ∀ y z, ⟪y, z⟫ = ∫ p, r y p * r z p ∂ν)
    (hi : ∀ y, MemLp (r y) 2 ν)
    (hx : ∀ᵐ p ∂ν, r (T X) p = coordinate u v b p.1 p.2 0)
    (hw : ∀ᵐ p ∂ν, r (T W) p = depthProduct u v b p.1 p.2 0)
    (hs : ¬ ∀ᵐ p ∂ν, u * p.1 + v * p.2 = b) :
    T X ≠ 0 ∧ ‖T X‖ ^ 2 = inertia ν (fun p => u * p.1 + v * p.2) b ∧
    ‖T W‖ ^ 2 = (∫ p, depthProduct u v b p.1 p.2 0 ^ 2 ∂ν) ∧
    (∀ n, S.modalMass X ρ n = ρ * S.rate n *
      (∫ p, coordinate u v b p.1 p.2 0 * r (S.basis n) p ∂ν) ^ 2) ∧
    HasSum (fun n => S.modalMass X ρ n / S.rate n)
      (ρ * inertia ν (fun p => u * p.1 + v * p.2) b) := by
  have norm (Y : E) : ‖T Y‖ ^ 2 = ∫ p, r (T Y) p ^ 2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, hr]
    simp only [sq]
  have hI : ‖T X‖ ^ 2 = inertia ν (fun p => u * p.1 + v * p.2) b := by
    rw [norm, inertia]
    exact integral_congr_ae (hx.mono fun p h => congrArg (· ^ 2) h)
  refine ⟨?_, hI, ?_, ?_, ?_⟩
  · intro hz
    have hzero : (∫ p, r (T X) p ^ 2 ∂ν) = 0 := by rw [← norm, hz]; simp
    have h := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun p => sq_nonneg (r (T X) p)) (hi (T X)).integrable_sq).mp hzero
    apply hs
    filter_upwards [hx, h] with p hp he
    exact sub_eq_zero.mp (hp.symm.trans (sq_eq_zero_iff.mp he))
  · rw [norm]
    exact integral_congr_ae (hw.mono fun p h => congrArg (· ^ 2) h)
  · intro n
    rw [Steklov.modalMass, real_inner_comm, hr]
    have eq := integral_congr_ae (μ := ν) (f := fun p => r (T X) p * r (S.basis n) p)
      (g := fun p => coordinate u v b p.1 p.2 0 * r (S.basis n) p)
      (hx.mono fun p h => congrArg (· * r (S.basis n) p) h)
    rw [eq]
  · rw [← hI]
    exact S.compliance_sum X ρ

/-- Law 1.4. The local spectra, trace maps and spaces can all differ.
The same witnesses give the double sum and the fundamental bound. -/
theorem Compartments.spectral {A : Type*} [MeasurableSpace A] {J : Type*} [Fintype J]
    (m : J → Measure A) [∀ j, IsFiniteMeasure (m j)] {f : A → ℝ}
    (_hn : ∀ j, m j ≠ 0) (_hf : ∀ j, MemLp f 2 (m j)) {ρ : ℝ} (hρ : 0 < ρ)
    {V F : J → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, InnerProductSpace ℝ (V j)]
    [∀ j, CompleteSpace (V j)] [∀ j, NormedAddCommGroup (F j)] [∀ j, InnerProductSpace ℝ (F j)]
    {L : ∀ j, V j →L[ℝ] F j} (B : ∀ j, Steklov (L j)) (X : ∀ j, V j)
    (hx : ∀ j, L j (X j) ≠ 0)
    (hi : ∀ j, ‖L j (X j)‖ ^ 2 = inertia (m j) f (center (m j) f)) :
    ∃ D : J → Modes, (∀ j, (D j).rate = (B j).rate) ∧
      (∀ j, (D j).mass = (B j).modalMass (X j) ρ) ∧
      (∀ j, HasSum (fun n => (D j).mass n / (D j).rate n)
        (ρ * inertia (m j) f (center (m j) f))) ∧
      (∑ j, ∑' n, (D j).mass n / (D j).rate n) = ρ * localSum m f ∧
      (∑ j, (D j).fundamental / (D j).first) ≤ ρ * localSum m f := by
  refine ⟨fun j => (B j).modes (hx j) hρ, fun _ => rfl, fun _ => rfl, ?_,
    Sloshing.Modal.Compartments.spectral m hρ B X hx hi⟩
  intro j
  rw [← hi j]
  exact (B j).compliance_sum (X j) ρ

/-- A discrete realization of the two primitive volume pairings.
With unit density, two unit masses at rates 1 and 4 give strict upper
bounds and sharp lower contact. The volume measure here is atomic. -/
theorem two_levels :
    let μ := (3 : ENNReal) • Measure.dirac ((0, 0, -(1 / 3)) : Point)
    ∃ (L : Model.Energy →L[ℝ] Model.Surface) (S : Steklov L) (X W : Model.Energy) (D : Modes),
      L W = 0 ∧ L X ≠ 0 ∧
      ⟪X, X⟫ = (∫ p, flux (coordinate 1 0 0) (coordinate 1 0 0) p.1 p.2.1 p.2.2 ∂μ) ∧
      ⟪X, W⟫ = (∫ p, flux (coordinate 1 0 0) (depthProduct 1 0 0) p.1 p.2.1 p.2.2 ∂μ) ∧
      ‖X‖ ^ 2 = 3 ∧ ‖L X‖ ^ 2 = 5 / 4 ∧ ‖L.ker.starProjection X‖ ^ 2 = 1 ∧
      D.rate = S.rate ∧ D.mass = S.modalMass X 1 ∧
      (∀ n, D.rate n = (n + 1 : ℝ) ^ 2) ∧
      (∀ n, D.mass n = (if n = 0 then 1 else 0) + (if n = 1 then 1 else 0)) ∧
      D.first = 1 ∧ D.second = ↑(4 : ℝ) ∧ D.total = 2 ∧ D.compliance = 5 / 4 ∧
      D.fundamental = 1 ∧
      D.fundamental < D.first * D.compliance ∧ D.first * D.compliance < D.total ∧
      D.first * (4 * D.compliance - D.total) / (4 - D.first) = D.fundamental := by
  let X := Model.input Model.pair
  let W := Model.input 0
  let D := Model.data Model.pair_zero
  have hw : Model.traceMap W = 0 := by
    ext n
    rw [Model.coord]
    exact zero_div _
  have hx := Model.trace_ne Model.pair_zero
  have hxx : ⟪X, X⟫ = 3 := by
    rw [WithLp.prod_inner_apply]
    change ⟪(1 : ℝ), (1 : ℝ)⟫ + ⟪Model.pair, Model.pair⟫ = 3
    rw [Model.pair, inner_add_left, Model.read, Model.read]
    norm_num [Model.basis_apply]
  have hV : ‖X‖ ^ 2 = 3 := (real_inner_self_eq_norm_sq X).symm.trans hxx
  have hmass (n : ℕ) : D.mass n = (if n = 0 then 1 else 0) + (if n = 1 then 1 else 0) := by
    rw [show D.mass n = Model.pair n ^ 2 from Model.mass Model.pair_zero n]
    by_cases h : n = 0
    · norm_num [h, Model.pair, Model.basis_apply]
    by_cases k : n = 1
    · norm_num [k, Model.pair, Model.basis_apply]
    simp [Model.pair, Model.basis_apply, lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ k, h, k]
  have ht : D.total = 2 := by
    rw [Modes.total, tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · norm_num [hmass]
    · intro n hn
      simp at hn
      simp [hmass, hn.1, hn.2]
  have hc : D.compliance = 5 / 4 := by
    rw [Modes.compliance, tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · have hr (n : ℕ) : D.rate n = (n + 1 : ℝ) ^ 2 := rfl
      norm_num [Modes.weight, hmass, hr]
    · intro n hn
      simp at hn
      simp [Modes.weight, hmass, hn.1, hn.2]
  have hsum := Model.system.sum_rules hx one_pos _ hV
  change D.total = _ ∧ D.compliance = _ at hsum
  have hf : D.first = 1 := Model.first Model.pair_zero
  obtain ⟨hs, hl, hu, he⟩ := Model.pair_example
  have hfund : D.fundamental = 1 := by
    rw [← show D.first * (4 * D.compliance - D.total) / (4 - D.first) = D.fundamental from he,
      hf, hc, ht]
    norm_num
  refine ⟨Model.traceMap, Model.system, X, W, D, hw, hx, ?_, ?_, hV, ?_, ?_,
    rfl, rfl, fun _ => rfl, hmass, hf, hs, ht, hc, hfund, hl, hu, he⟩
  · rw [hxx, integral_smul_measure, integral_dirac]
    norm_num [(product_gradients (u := 1) (v := 0) (by norm_num) 0 0 0 (-(1 / 3))).2.2.2.2.1]
  · have hp : ⟪X, W⟫ = 1 := by
      rw [WithLp.prod_inner_apply]
      change ⟪(1 : ℝ), (1 : ℝ)⟫ + ⟪Model.pair, (0 : Model.Surface)⟫ = 1
      simp
    rw [hp, integral_smul_measure, integral_dirac]
    norm_num [(product_gradients (u := 1) (v := 0) (by norm_num) 0 0 0 (-(1 / 3))).2.2.2.2.2]
  · simpa using hsum.2.symm.trans hc
  · linarith only [hsum.1, ht]

end Sloshing.PhysicalModal
