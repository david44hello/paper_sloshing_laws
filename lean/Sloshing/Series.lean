-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Master
public import Mathlib.Order.Monotone.MonovaryOrder
public import Mathlib.Order.Northcott

public import Sloshing.Definitions

@[expose] public section

noncomputable section
namespace Sloshing.Series

open ContinuousLinearMap Filter Topology Module Module.End
open scoped InnerProductSpace

/-!
## Master Lemma 0 (0.3), the discrete Darcy representation

We keep multiplicities by taking a basis of each eigenspace. Compactness
gives finite rate sublevel sets. In infinite dimension we can therefore
enumerate all modes in order, independently of the vector and the frequency.
Inner products are linear in the second slot.
-/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : H →L[ℂ] H} {ι : Type*}

namespace Modes

variable (M : Modes K ι)

theorem rate_pos (i : ι) : 0 < M.rate i := inv_pos.mpr (M.pos i)

theorem coeff_nonneg (x : H) (i : ι) : 0 ≤ M.coeff x i :=
  mul_nonneg (M.rate_pos i).le (sq_nonneg _)

/-- The masses divided by their rates always sum to the squared norm. -/
theorem hasSum_coeff_div_rate (x : H) :
    HasSum (fun i => M.coeff x i / M.rate i) (‖x‖ ^ 2) := by
  refine (M.basis.hasSum_norm_inner_sq x).congr_fun fun i => ?_
  exact mul_div_cancel_left₀ _ (M.rate_pos i).ne'

theorem rate_bound (i : ι) : ‖K‖⁻¹ ≤ M.rate i := by
  apply inv_anti₀ (M.pos i)
  simpa [M.eigen i, norm_smul, M.basis.orthonormal.norm_eq_one,
    Real.norm_of_nonneg (M.pos i).le] using K.le_opNorm (M.basis i)

section Resolvent
variable [CompleteSpace H]

/-- Project the resolvent equation onto one mode. -/
theorem coordinate (hK : K.IsPositive) (x : H) {s : ℂ} (hs : s ∈ Complex.slitPlane)
    (i : ι) :
    (s + M.rate i) * ⟪M.basis i, Master.resolvent K s x⟫_ℂ =
      (M.rate i : ℂ) * ⟪M.basis i, x⟫_ℂ := by
  have h := congrArg (fun y => ⟪M.basis i, y⟫_ℂ)
    (Master.resolvent_eq (Master.resolvent_unit hK hs) x)
  rw [inner_add_right, inner_smul_right, ← hK.inner_left_eq_inner_right, M.eigen,
    inner_smul_left, Complex.conj_ofReal] at h
  have ht : (M.t i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (M.pos i).ne'
  rw [← h, rate, Complex.ofReal_inv]
  field_simp
  ring

/-- Parseval applied to x and the resolvent vector proves convergence
directly. The unweighted sum of the masses need not be finite. -/
theorem hasSum (hK : K.IsPositive) (x : H) {s : ℂ} (hs : s ∈ Complex.slitPlane) :
    HasSum (fun i => s / (s + M.rate i) * (M.coeff x i : ℂ))
      (s * ⟪x, Master.resolvent K s x⟫_ℂ) := by
  refine ((M.basis.hasSum_inner_mul_inner x (Master.resolvent K s x)).mul_left s).congr_fun ?_
  intro i
  have hn : s + (M.rate i : ℂ) ≠ 0 := by
    intro hz
    have he := eq_neg_of_add_eq_zero_left hz
    rw [he, Complex.mem_slitPlane_iff, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, neg_zero] at hs
    exact hs.elim (fun h => (neg_nonpos.mpr (M.rate_pos i).le).not_gt h) (· rfl)
  rw [coeff, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul',
    inner_conj_symm, div_mul_eq_mul_div, div_eq_iff hn]
  symm
  linear_combination s * ⟪x, M.basis i⟫_ℂ * M.coordinate hK x hs i

end Resolvent

/-- Approximate the images of the unit vectors by a finite net. For every
net point its Fourier coefficients tend to zero by Parseval. -/
theorem t_tendsto (hc : IsCompactOperator K) : Tendsto M.t cofinite (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨C, hC, hsub⟩ := hc.image_closedBall_subset_compact 1
  obtain ⟨F, -, hF, hcover⟩ := hC.finite_cover_balls (half_pos hε)
  have hsmall : ∀ᶠ i in cofinite, ∀ y ∈ F, ‖⟪M.basis i, y⟫_ℂ‖ < ε / 2 := by
    refine hF.eventually_all.mpr fun y _ => ?_
    filter_upwards [(M.basis.summable_norm_inner_sq y).tendsto_cofinite_zero.eventually_lt_const
      (sq_pos_of_pos (half_pos hε))] with i hi
    nlinarith [half_pos hε]
  filter_upwards [hsmall] with i hi
  have hu := M.basis.orthonormal.norm_eq_one i
  have hmem : K (M.basis i) ∈ C :=
    hsub ⟨M.basis i, by simp [Metric.mem_closedBall, hu], rfl⟩
  obtain ⟨y, hy, hd⟩ := Set.mem_iUnion₂.mp (hcover hmem)
  rw [Metric.mem_ball, dist_eq_norm] at hd
  have he : ⟪M.basis i, K (M.basis i)⟫_ℂ = (M.t i : ℂ) := by
    rw [M.eigen, inner_smul_right, Master.self_pair, hu]
    simp
  have hb := norm_inner_le_norm (𝕜 := ℂ) (M.basis i) (K (M.basis i) - y)
  rw [inner_sub_right, he, hu, one_mul] at hb
  rw [dist_zero_right, Real.norm_of_nonneg (M.pos i).le]
  have ht := norm_sub_norm_le (M.t i : ℂ) ⟪M.basis i, y⟫_ℂ
  rw [Complex.norm_real, Real.norm_of_nonneg (M.pos i).le] at ht
  linarith [hi y hy]

/-- Only finitely many modes lie below any fixed rate, with multiplicities. -/
theorem rate_tendsto (hc : IsCompactOperator K) : Tendsto M.rate cofinite atTop :=
  tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨M.t_tendsto hc, Eventually.of_forall M.pos⟩)

end Modes

variable [CompleteSpace H]

/-- Mathlib's compact spectral theorem gives completeness. The zero
eigenspace is trivial by injectivity, all the others are finite dimensional. -/
theorem exists_modes (hc : IsCompactOperator K) (hp : K.IsPositive)
    (hi : Function.Injective K) : ∃ ι : Type, Nonempty (Modes K ι) := by
  classical
  let V := fun z : ℂ => eigenspace K.toLinearMap z
  have hfin (z : ℂ) : FiniteDimensional ℂ (V z) := by
    by_cases hz : z = 0
    · rw [hz, show V 0 = ⊥ from (eigenspace_zero _).trans (LinearMap.ker_eq_bot.mpr hi)]
      infer_instance
    exact finite_dimensional_eigenspace hc z hz
  let I := fun z => Fin (finrank ℂ (V z))
  let b : ∀ z, OrthonormalBasis (I z) ℂ (V z) := fun z => stdOrthonormalBasis ℂ (V z)
  let v : (Σ z, I z) → H := fun i => (b i.1 i.2 : H)
  have ho : Orthonormal ℂ v :=
    hp.isSymmetric.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      (v_family := fun z => b z) (fun z => (b z).orthonormal)
  have hspan : (⨆ z, V z) ≤ Submodule.span ℂ (Set.range v) := by
    refine iSup_le fun z y hy => ?_
    have he := congrArg (V z).subtype ((b z).sum_repr ⟨y, hy⟩)
    rw [map_sum] at he
    change (∑ j, _) = y at he
    rw [← he]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨z, j⟩, rfl⟩)
  have hfull : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ :=
    eq_bot_iff.mpr ((Submodule.orthogonal_le hspan).trans_eq
      (orthogonalComplement_iSup_eigenspaces_eq_bot hc hp.isSymmetric))
  have hdiag (i : Σ z, I z) : K (v i) = i.1 • v i :=
    mem_eigenspace_iff.mp (b i.1 i.2).property
  have hreal (i : Σ z, I z) : ∃ t : ℝ, 0 < t ∧ K (v i) = (t : ℂ) • v i := by
    obtain ⟨t, ht, he⟩ := Master.positive_pair hp (v i)
    rw [hdiag, inner_smul_right, Master.self_pair, ho.norm_eq_one] at he
    simp only [one_pow, Complex.ofReal_one, mul_one] at he
    have ha := (hdiag i).trans (congrArg (fun z : ℂ => z • v i) he)
    refine ⟨t, ht.lt_of_ne ?_, ha⟩
    intro hz
    have hv : v i = 0 := hi (by simpa [← hz] using ha)
    simpa [hv] using ho.norm_eq_one i
  choose t ht he using hreal
  refine ⟨Σ z, I z, ⟨⟨HilbertBasis.mkOfOrthogonalEqBot ho hfull, t, ht, ?_⟩⟩⟩
  simpa only [HilbertBasis.coe_mkOfOrthogonalEqBot] using he

/-! ### Ordered enumeration -/

/-- Break ties by any linear order making the rates monotone. Each index
then has only finitely many predecessors, so its position embeds into ℕ. -/
private theorem enumerate [Infinite ι] {r : ι → ℝ} (hr : Tendsto r cofinite atTop) :
    ∃ e : ℕ ≃ ι, Monotone (r ∘ e) := by
  obtain ⟨ord, hm, -⟩ := (monovary_self r).exists_monotone
  have hf := (northcott_iff_tendsto r).mpr hr
  have hfin (i : ι) : (Set.Iic i).Finite :=
    (hf.finite_le (r i)).subset fun _ hj => hm hj
  let n := fun i : ι => (Set.Iic i).ncard
  have hn : StrictMono n := fun _ j h =>
    Set.ncard_lt_ncard (Set.Iic_ssubset_Iic.mpr h) (hfin j)
  let d := hn.orderIso n
  have : Infinite (Set.range n) := Infinite.of_injective d d.injective
  let e := (Nat.Subtype.orderIsoOfNat (Set.range n)).trans d.symm
  exact ⟨e.toEquiv, hm.comp e.monotone⟩

/-- In all dimensions the discrete representation is absolutely convergent.
The cofinite limit expresses finiteness of the number of rates below any
bound and also covers a finite or empty basis. -/
theorem compact_formula (hc : IsCompactOperator K) (hp : K.IsPositive)
    (hi : Function.Injective K) :
    ∃ (ι : Type) (M : Modes K ι), Countable ι ∧ Tendsto M.rate cofinite atTop ∧
      (∀ j, 0 < M.rate j ∧ ‖K‖⁻¹ ≤ M.rate j) ∧ (∀ x j, 0 ≤ M.coeff x j) ∧
      ∀ x : H, ∀ s ∈ Complex.slitPlane,
        Summable (fun j => ‖s / (s + M.rate j) * (M.coeff x j : ℂ)‖) ∧
        s * ⟪x, Master.resolvent K s x⟫_ℂ =
          ∑' j, s / (s + M.rate j) * (M.coeff x j : ℂ) := by
  obtain ⟨ι, ⟨M⟩⟩ := exists_modes hc hp hi
  refine ⟨ι, M, ?_, M.rate_tendsto hc, fun j => ⟨M.rate_pos j, M.rate_bound j⟩,
    M.coeff_nonneg, fun x _ hs => ?_⟩
  · rcases finite_or_infinite ι with h | h
    · infer_instance
    obtain ⟨e, -⟩ := enumerate (M.rate_tendsto hc)
    exact Countable.of_equiv ℕ e
  · have h := M.hasSum hp x hs
    exact ⟨h.summable.norm, h.tsum_eq.symm⟩

/-- In infinite dimension the rates can be listed in nondecreasing order.
The order on the original index type is immaterial. -/
theorem exists_ordered_modes (hc : IsCompactOperator K) (hp : K.IsPositive)
    (hi : Function.Injective K) (hd : ¬ FiniteDimensional ℂ H) :
    ∃ M : Modes K ℕ, Monotone M.rate := by
  obtain ⟨ι, ⟨M⟩⟩ := exists_modes hc hp hi
  have : Infinite ι := by
    refine ⟨fun h => hd ?_⟩
    let := Fintype.ofFinite ι
    exact M.basis.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  obtain ⟨e, he⟩ := enumerate (M.rate_tendsto hc)
  refine ⟨⟨M.basis.reindex e.symm, M.t ∘ e, fun i => M.pos (e i), ?_⟩, he⟩
  intro i
  simpa only [HilbertBasis.reindex_apply, Equiv.symm_symm, Function.comp_apply] using
    M.eigen (e i)

omit [CompleteSpace H] in
/-- The ordered sum, oriented for rewriting the resolvent term of (0.3). -/
theorem OrderedSeries.formula {M : Modes K ℕ} (h : OrderedSeries M) (x : H)
    {s : ℂ} (hs : s ∈ Complex.slitPlane) :
    s * ⟪x, Master.resolvent K s x⟫_ℂ =
      ∑' j, s / (s + M.rate j) * (M.coeff x j : ℂ) :=
  (h.sum x s hs).tsum_eq.symm

/-- Compact positive injective case. Infinite dimension is needed only
for the infinite enumeration. For arbitrary dimension use `compact_formula`. -/
theorem compact_series (hc : IsCompactOperator K) (hp : K.IsPositive)
    (hi : Function.Injective K) (hd : ¬ FiniteDimensional ℂ H) :
    ∃ M : Modes K ℕ, OrderedSeries M := by
  obtain ⟨M, hm⟩ := exists_ordered_modes hc hp hi hd
  refine ⟨M, ?_, ?_, hm, ?_, M.rate_pos, M.rate_bound, M.coeff_nonneg,
    fun x _ hs => M.hasSum hp x hs⟩
  · exact fun i j hij => (inv_le_inv₀ (M.pos i) (M.pos j)).mp (hm hij)
  · rw [← Nat.cofinite_eq_atTop]
    exact M.t_tendsto hc
  · nth_rw 1 [← Nat.cofinite_eq_atTop]
    exact M.rate_tendsto hc

/-- Pure Darcy relaxation with jump map J and resistance change W.
Dense jump range and injectivity of W* give strict positivity. -/
theorem darcy_series {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (J : E →L[ℂ] H) (W : H →L[ℂ] H) (hc : IsCompactOperator J)
    (hj : J.range.topologicalClosure = ⊤) (hw : Function.Injective (adjoint W))
    (hd : ¬ FiniteDimensional ℂ H) :
    ∃ M : Modes (Master.relaxation J 0 W) ℕ, OrderedSeries M := by
  refine compact_series (Master.relaxation_compact J W hc) (Master.compliance_pos _) ?_ hd
  intro x y he
  by_contra h
  have hp := Master.relaxation_strict J 0 W hj hw (sub_ne_zero.mpr h)
  rw [map_sub, he, sub_self, inner_zero_right, Complex.zero_re] at hp
  exact lt_irrefl _ hp

/-! ### Nonvacuity and the distinction between convergence and finite mass -/

/-- Even a vector with infinite total mass has a convergent series at every
slit-plane frequency. Pick modes with rates at least 4^n and use Fourier
coefficients 2^(-n) on this subsequence. -/
theorem OrderedSeries.exists_infinite_mass {M : Modes K ℕ} (h : OrderedSeries M) :
    ∃ x : H, x ≠ 0 ∧ ¬ Summable (M.coeff x) := by
  let a := fun n : ℕ => (1 / 2 : ℂ) ^ n
  obtain ⟨φ, hφ, hlarge⟩ := extraction_forall_of_eventually
    (fun n => h.divergent.eventually (eventually_ge_atTop ((‖a n‖ ^ 2)⁻¹)))
  let v := fun n => a n • M.basis (φ n)
  have hv : Summable v := by
    apply Summable.of_norm
    simpa [v, a, norm_smul, norm_pow, M.basis.orthonormal.norm_eq_one] using
      summable_geometric_two
  let x := ∑' n, v n
  have hx (n : ℕ) : ⟪M.basis (φ n), x⟫_ℂ = a n := by
    change innerSL ℂ (M.basis (φ n)) (∑' k, v k) = _
    rw [ContinuousLinearMap.map_tsum _ hv, tsum_eq_single n]
    · simp [v, M.basis.orthonormal.norm_eq_one]
    · intro k hk
      simp [v, orthonormal_iff_ite.mp M.basis.orthonormal,
        hφ.injective.ne (Ne.symm hk)]
  refine ⟨x, ?_, fun hs => ?_⟩
  · intro hz
    simpa [hz, a] using hx 0
  obtain ⟨n, hn⟩ := ((hs.comp_injective hφ.injective).tendsto_atTop_zero.eventually_lt_const
    zero_lt_one).exists
  change M.coeff x (φ n) < 1 at hn
  rw [Modes.coeff, hx] at hn
  have ha : 0 < ‖a n‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (pow_ne_zero n (by norm_num : (1 / 2 : ℂ) ≠ 0)))
  exact hn.not_ge ((inv_le_iff_one_le_mul₀ ha).mp (hlarge n))

open scoped lp
open InnerProductSpace

/-- An infinite-dimensional test of the actual Darcy specialization.
The jump map is the norm-convergent sum of rank-one projections weighted
by 2^(-n), with dense range. Even at the nonreal frequency i the series
converges for a datum of infinite mass. -/
theorem geometric_example :
    ∃ J : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ), IsCompactOperator J ∧
      J.range.topologicalClosure = ⊤ ∧
      ∃ M : Modes (Master.relaxation J 0 1) ℕ, OrderedSeries M ∧
        ∃ x, x ≠ 0 ∧ ¬ Summable (M.coeff x) ∧
          HasSum (fun j => Complex.I / (Complex.I + M.rate j) * (M.coeff x j : ℂ))
            (Complex.I * ⟪x, Master.resolvent (Master.relaxation J 0 1) Complex.I x⟫_ℂ) := by
  let b : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ) := default
  let a := fun n : ℕ => (1 / 2 : ℂ) ^ n
  let P := fun n => a n • rankOne ℂ (b n) (b n)
  have hs : Summable P := by
    apply Summable.of_norm
    simpa [P, a, norm_smul, norm_pow, b.orthonormal.norm_eq_one] using summable_geometric_two
  let J := ∑' n, P n
  have hc : IsCompactOperator J := by
    refine isCompactOperator_of_tendsto hs.hasSum (Eventually.of_forall fun F => ?_)
    apply (compactOperator (RingHom.id ℂ) ℓ²(ℕ, ℂ) ℓ²(ℕ, ℂ)).sum_mem
    intro n _
    have h := isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (b n))
    exact (h.clm_comp (toSpanSingleton ℂ (b n))).smul (a n)
  have he (n : ℕ) : J (b n) = a n • b n := by
    unfold J
    rw [tsum_apply hs, tsum_eq_single n]
    · simp [P, b.orthonormal.norm_eq_one]
    · intro k hk
      simp [P, orthonormal_iff_ite.mp b.orthonormal, hk]
  have hj : J.range.topologicalClosure = ⊤ := by
    refine eq_top_iff.mpr (b.dense_span.ge.trans
      (Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)))
    rintro _ ⟨n, rfl⟩
    refine ⟨(a n)⁻¹ • b n, ?_⟩
    change J ((a n)⁻¹ • b n) = b n
    have ha : a n ≠ 0 := pow_ne_zero _ (by norm_num : (1 / 2 : ℂ) ≠ 0)
    rw [map_smul, he, inv_smul_smul₀ ha]
  have hd : ¬ FiniteDimensional ℂ ℓ²(ℕ, ℂ) :=
    fun _ => Module.Finite.not_linearIndependent_of_infinite _ b.orthonormal.linearIndependent
  obtain ⟨M, hM⟩ := darcy_series J 1 hc hj (by simp [Function.Injective]) hd
  obtain ⟨x, hne, hx⟩ := hM.exists_infinite_mass
  exact ⟨J, hc, hj, M, hM, x, hne, hx, hM.sum x Complex.I (by simp [Complex.mem_slitPlane_iff])⟩

end Sloshing.Series
