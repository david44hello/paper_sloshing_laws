-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Sloshing.Thomson
public import Sloshing.Lift
public import Sloshing.Shore

public import Sloshing.Definitions

@[expose] public section
noncomputable section

namespace Sloshing.Banks

/-! # Law 2 (2.2), bounded lifting at one or two power-law banks
Version 1.00, 2026-12-29.

Work on the physical surface, with distance coordinates only on the banks.
The two angular densities allow a real disk harmonic and its angular
derivative to have different pointwise squares. For a canal both densities
are one and the tangential current vanishes. All bounds refer to the same
adjoint solve, and the bulk field is the zero extension in y = z + h.

The main results are sector (a single real harmonic), sector_pair (independent
sine and cosine amplitudes), and canal (two banks). They all return BoundedLift.
Realizes.sector_parts and Realizes.canal_parts give exactly the decompositions
in Shore. The physical test reduction in Chart.reduce is horizontal. Lift.Tests
is separately required for the trace and auxiliary test of the bulk pairing. -/

open MeasureTheory Set Filter Sloshing.Thomson Sloshing.Shore
open scoped RealInnerProductSpace InnerProductSpace InnerProduct

variable {X : Type*} [MeasurableSpace X]

section Density
variable {μ : Measure X} {ν : Measure ℝ} {d a b : X → ℝ} {ρ f g : ℝ → ℝ}

/-- Change variables before knowing whether the new integrand is integrable. -/
theorem Density.change (h : Density μ ν d a ρ) (hf : Measurable f) :
    (Integrable (fun z => a z ^ 2 * f (d z)) μ ↔ Integrable (fun r => ρ r * f r) ν) ∧
    (∫ z, a z ^ 2 * f (d z) ∂μ) = ∫ r, ρ r * f r ∂ν := by
  have ha := (h.angle.pow_const 2).ennreal_ofReal
  have hρ := h.jac.ennreal_ofReal
  have h₁ : ∀ᵐ z ∂μ, ENNReal.ofReal (a z ^ 2) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have h₂ : ∀ᵐ r ∂ν, ENNReal.ofReal (ρ r) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have e : (fun r => (ENNReal.ofReal (ρ r)).toReal • f r) =ᵐ[ν] fun r => ρ r * f r := by
    filter_upwards [h.pos] with r hr
    rw [ENNReal.toReal_ofReal hr, smul_eq_mul]
  constructor
  · rw [← integrable_congr e, ← integrable_withDensity_iff_integrable_smul' hρ h₂,
      ← h.push, integrable_map_measure hf.aestronglyMeasurable h.dist.aemeasurable,
      integrable_withDensity_iff_integrable_smul' ha h₁]
    simp only [Function.comp_apply, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  · rw [← integral_congr_ae e, ← integral_withDensity_eq_integral_toReal_smul hρ h₂,
      ← h.push, integral_map h.dist.aemeasurable hf.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul ha h₁]
    simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]

private theorem split_sum {i j : X → ℝ} (hi : Measurable i) (hj : Measurable j)
    (pi : ∀ᵐ z ∂μ, 0 ≤ i z) (pj : ∀ᵐ z ∂μ, 0 ≤ j z) :
    Integrable (fun z => i z + j z) μ ↔ Integrable i μ ∧ Integrable j μ := by
  refine ⟨fun h => ⟨h.mono' hi.aestronglyMeasurable ?_, h.mono' hj.aestronglyMeasurable ?_⟩,
    fun h => h.1.fun_add h.2⟩
  · filter_upwards [pi, pj] with z h₁ h₂
    rw [Real.norm_of_nonneg h₁]
    exact le_add_of_nonneg_right h₂
  · filter_upwards [pi, pj] with z h₁ h₂
    rw [Real.norm_of_nonneg h₂]
    exact le_add_of_nonneg_left h₁

/-- Two different angular factors, with integrability transferred in either direction.
Use the forward direction for the current and the reverse one for the lift. -/
theorem Density.pair (ha : Density μ ν d a ρ) (hb : Density μ ν d b ρ)
    (hf : Measurable f) (hg : Measurable g) (pf : ∀ r, 0 ≤ f r) (pg : ∀ r, 0 ≤ g r)
    {i : X → ℝ} {j : ℝ → ℝ}
    (hi : ∀ᵐ z ∂μ, i z = a z ^ 2 * f (d z) + b z ^ 2 * g (d z))
    (hj : ∀ᵐ r ∂ν, j r = ρ r * (f r + g r)) :
    (Integrable i μ ↔ Integrable j ν) ∧
    (Integrable i μ → (∫ z, i z ∂μ) = ∫ r, j r ∂ν) := by
  have hi' : i =ᵐ[μ] fun z => a z ^ 2 * f (d z) + b z ^ 2 * g (d z) := hi
  have hj' : j =ᵐ[ν] fun r => ρ r * f r + ρ r * g r := by
    filter_upwards [hj] with r hr
    rw [hr, mul_add]
  have si := split_sum (μ := μ) ((ha.angle.pow_const 2).mul (hf.comp ha.dist))
    ((hb.angle.pow_const 2).mul (hg.comp ha.dist))
    (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (pf _))
    (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (pg _))
  have sj := split_sum (μ := ν) (ha.jac.mul hf) (ha.jac.mul hg)
    (ha.pos.mono fun r hr => mul_nonneg hr (pf r))
    (ha.pos.mono fun r hr => mul_nonneg hr (pg r))
  obtain ⟨if', ef⟩ := ha.change hf
  obtain ⟨ig, eg⟩ := hb.change hg
  refine ⟨(integrable_congr hi').trans (si.trans ((and_congr if' ig).trans
    (sj.symm.trans (integrable_congr hj'.symm)))), fun h => ?_⟩
  obtain ⟨h₁, h₂⟩ := si.mp (h.congr hi')
  change Integrable (fun z => a z ^ 2 * f (d z)) μ at h₁
  change Integrable (fun z => b z ^ 2 * g (d z)) μ at h₂
  rw [integral_congr_ae hi', integral_congr_ae hj', integral_add h₁ h₂,
    integral_add (if'.mp h₁) (ig.mp h₂), ef, eg]

/-- For either orientation of a canal it suffices that inward distance
pushes the bank measure to length on the collar. -/
theorem Density.canal (hd : Measurable d) (e : μ.map d = ν) :
    Density μ ν d (fun _ => 1) (fun _ => 1) := by
  refine ⟨hd, measurable_const, measurable_const, Eventually.of_forall fun _ => zero_le_one, ?_⟩
  simp [e]

/-- Ordinary polar disintegration suffices for the density hypotheses.
Apply separately to the normalized harmonic and its shifted phase. -/
theorem Density.of_product {Y : Type*} [MeasurableSpace Y] {η : Measure Y} [SFinite η]
    {θ : X → Y} {v : Y → ℝ} (hd : Measurable d) (ht : Measurable θ)
    (hm : Measurable ρ) (hp : ∀ᵐ r ∂ν, 0 ≤ ρ r)
    (prod : μ.map (fun z => (d z, θ z)) =
      (ν.withDensity (fun r => ENNReal.ofReal (ρ r))).prod η)
    (hv : Measurable v) (norm : (∫ y, v y ^ 2 ∂η) = 1) :
    Density μ ν d (fun z => v (θ z)) ρ := by
  refine ⟨hd, hv.comp ht, hm, hp, ?_⟩
  have hi : Integrable (fun y => v y ^ 2) η := by
    by_contra hn
    rw [integral_undef hn] at norm
    exact zero_ne_one norm
  have hnorm : (∫⁻ y, ENNReal.ofReal (v y ^ 2) ∂η) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _),
      norm, ENNReal.ofReal_one]
  ext U hU
  let F := fun p : ℝ × Y => U.indicator (fun _ => ENNReal.ofReal (v p.2 ^ 2)) p.1
  have hF : Measurable F := by
    change Measurable ((Prod.fst ⁻¹' U).indicator
      (fun p : ℝ × Y => ENNReal.ofReal (v p.2 ^ 2)))
    exact (((hv.comp measurable_snd).pow_const 2).ennreal_ofReal).indicator (measurable_fst hU)
  have hmap := lintegral_map hF (hd.prodMk ht) (μ := μ)
  rw [prod, lintegral_prod _ hF.aemeasurable] at hmap
  rw [Measure.map_apply hd hU, withDensity_apply _ (hd hU), ← lintegral_indicator (hd hU)]
  calc
    _ = ∫⁻ z, F (d z, θ z) ∂μ := rfl
    _ = _ := hmap.symm
    _ = _ := by
      have he : (fun r => ∫⁻ y, F (r,y) ∂η) = U.indicator (fun _ => (1 : ENNReal)) := by
        funext r
        by_cases hr : r ∈ U <;> simp [F, hr, hnorm]
      rw [he, lintegral_indicator hU, setLIntegral_one]

end Density

section Columns

theorem slice_nonneg (k h n q ψ : ℝ) : 0 ≤ slice k h n q ψ :=
  integral_nonneg fun _ => by positivity

theorem slice_eq {h : ℝ} (hh : 0 ≤ h) (k n q ψ : ℝ) :
    slice k h n q ψ = full k h n q ψ := by
  rw [full, intervalIntegral.integral_of_le hh, slice]

theorem measurable_slice (k : ℝ) {h n q ψ : ℝ → ℝ} (hh : Measurable h)
    (hn : Measurable n) (hq : Measurable q) (hψ : Measurable ψ) :
    Measurable fun r => slice k (h r) (n r) (q r) (ψ r) := by
  let F := fun x : ℝ × ℝ => n x.1 ^ 2 * ((shape k).Z (h x.1) x.2)^2 +
    ((shape k).B (h x.1) x.2 * ψ x.1 - (shape k).D (h x.1) x.2 * q x.1)^2
  let S := {x : ℝ × ℝ | x.2 ∈ Ioc 0 (h x.1)}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hh.comp measurable_fst))
  have hF : Measurable F := by
    unfold F shape
    split_ifs <;> simp only [Lift.linear, Lift.hyperbolic, dz, beta, dh] <;> fun_prop
  simp only [slice, ← integral_indicator measurableSet_Ioc]
  exact (hF.indicator hS).stronglyMeasurable.integral_prod_right'.measurable

theorem slice_split (k h n j t q ψ a b : ℝ)
    (hn : n ^ 2 = a ^ 2 * j ^ 2 + b ^ 2 * t ^ 2) :
    slice k h n (a*q) (a*ψ) =
      a^2 * slice k h j q ψ + b^2 * slice k h t 0 0 := by
  let F := fun (m v u y : ℝ) => m^2 * ((shape k).Z h y)^2 +
    ((shape k).B h y * u - (shape k).D h y * v)^2
  have hi (m v u : ℝ) : IntegrableOn (F m v u) (Ioc 0 h) := by
    apply Continuous.integrableOn_Ioc
    unfold F shape
    split_ifs <;> simp only [Lift.linear, Lift.hyperbolic, dz, beta, dh] <;> fun_prop
  unfold slice
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi j q ψ).const_mul (a^2)) ((hi t 0 0).const_mul (b^2))]
  apply integral_congr_ae
  filter_upwards with y
  dsimp only [F]
  rw [hn]
  ring

end Columns

variable {F W H : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ σ ι : Measure X} {J : W →L[ℝ] F} {w h : X → ℝ} {s : X → H}
  {A : Lift.Surface μ J w H} {p : Law} {k : ℝ}

/-- The two weight choices of (2.2) both give the global geometric bounds.
At zero wavenumber the two choices coincide. -/
theorem Geometry.of_weights (hk : 0 ≤ k) (hh : Measurable h) (hp : ∀ᵐ z ∂μ, 0 < h z)
    (hs : AEStronglyMeasurable s μ) (hg : ∀ u, AEStronglyMeasurable (A.grad u) μ)
    (hw : w =ᵐ[μ] h ∨ w =ᵐ[μ] fun z => matched k (h z)) : Geometry A h s := by
  have plain (e : w =ᵐ[μ] h) : Geometry A h s := by
    refine ⟨hh, hs, hh.aestronglyMeasurable.congr e.symm, hg, ?_⟩
    filter_upwards [hp, e] with z hz he
    exact ⟨he.symm ▸ hz, he.le⟩
  rcases hw with e | e
  · exact plain e
  rcases hk.eq_or_lt with h0 | hpos
  · subst k
    exact plain (by simpa [matched] using e)
  simp only [matched, ite_eq_right hpos.ne'] at e
  have hm : Measurable (fun z => Thomson.weight k (h z)) := by
    simp only [Thomson.weight, Real.tanh_eq_sinh_div_cosh]
    fun_prop
  refine ⟨hh, hs, hm.aestronglyMeasurable.congr e.symm, hg, ?_⟩
  filter_upwards [hp, e] with z hz he
  rw [he]
  exact ⟨weight_pos hpos hz, (weight_bounds hpos hz.le le_rfl).1⟩

section Cost
variable [CompleteSpace F] [CompleteSpace W]

theorem cost_eq (A : Lift.Surface μ J w H) (h : X → ℝ) (s : X → H)
    (k : ℝ) (x : F) (z : X) :
    cost A h s k x z =
      full k (h z) ‖Lift.current A x z‖ ⟪Lift.current A x z, s z⟫_ℝ (A.val x z) :=
  full_eq _ _ _ _ _

theorem column_integrable (A : Lift.Surface μ J w H) (h : X → ℝ) (s : X → H)
    (k : ℝ) (x : F) (z : X) :
    IntervalIntegrable (fun y => ‖Lift.field A (shape k) h s x z y‖^2) volume 0 (h z) := by
  simp only [Lift.field, Lift.flux_sq]
  apply Continuous.intervalIntegrable
  unfold shape
  split_ifs <;> simp only [Lift.linear, Lift.hyperbolic, dz, beta, dh] <;> fun_prop

end Cost

namespace Chart
variable (c : Chart A h s σ p)

def n (u : W) (r : ℝ) := Real.sqrt (c.j u r ^ 2 + c.t u r ^ 2)

theorem mn (u : W) : Measurable (c.n u) :=
  (((c.mj u).pow_const 2).add ((c.mt u).pow_const 2)).sqrt

theorem n_sq (u : W) (r : ℝ) : c.n u r ^ 2 = c.j u r ^ 2 + c.t u r ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Transport the two horizontal L² terms separately. -/
theorem scalar_mass (hσ : σ ≤ μ) (x : F) :
    Integrable (fun r => c.ρ r * c.val x r ^ 2) (interval p) ∧
    (∫ r, c.ρ r * c.val x r ^ 2 ∂interval p) ≤ ‖x‖^2 := by
  obtain ⟨hi, he⟩ := Lift.load_mass A x
  obtain ⟨hi', he'⟩ := c.radial.change ((c.mv x).pow_const 2)
  have ha : (fun z => A.val x z ^ 2) =ᵐ[σ] fun z => c.a z ^ 2 * c.val x (c.d z) ^ 2 := by
    filter_upwards [c.scalar x] with z hz
    rw [hz, mul_pow]
  refine ⟨hi'.mp ((hi.mono_measure hσ).congr ha), ?_⟩
  exact (he'.symm.trans (integral_congr_ae ha.symm)).le.trans
    ((integral_mono_measure hσ (Eventually.of_forall fun _ => sq_nonneg _) hi).trans_eq he)

variable [CompleteSpace F] [CompleteSpace W]

/-- Transport the *whole* horizontal current, including the angular energy. -/
theorem current_energy (g : Geometry A h s) (hσ : σ ≤ μ) (x : F) :
    Integrable (fun r => c.ρ r * (c.n ((J†) x) r ^ 2 / c.wt r)) (interval p) ∧
    (∫ r, c.ρ r * (c.n ((J†) x) r ^ 2 / c.wt r) ∂interval p) ≤ energy J x := by
  have hw := g.bounds.mono fun _ hz => hz.1
  obtain ⟨hi, he⟩ := Lift.current_energy A x hw
  let u := (J†) x
  let f := fun r => c.j u r ^ 2 / |c.wt r|
  let l := fun r => c.t u r ^ 2 / |c.wt r|
  have hi' : ∀ᵐ z ∂σ, ‖Lift.current A x z‖^2 / w z =
      c.a z ^ 2 * f (c.d z) + c.b z ^ 2 * l (c.d z) := by
    filter_upwards [c.vector u, c.geom, ae_mono hσ hw] with z hv hg hz
    change ‖w z • A.grad u z‖^2 / w z = _
    rw [hv.1]
    dsimp only [f, l]
    rw [← hg.2, abs_of_pos hz]
    ring
  have hj : ∀ᵐ r ∂interval p, c.ρ r * (c.n u r ^ 2 / c.wt r) = c.ρ r * (f r + l r) := by
    filter_upwards [c.bounds] with r hr
    dsimp only [f, l]
    rw [c.n_sq, abs_of_pos hr.2.2.2.2.2.1, add_div]
  obtain ⟨ht, eq⟩ := c.radial.pair c.angular (f := f) (g := l) (((c.mj u).pow_const 2).div (continuous_abs.measurable.comp c.mw))
    (((c.mt u).pow_const 2).div (continuous_abs.measurable.comp c.mw)) (fun _ => by dsimp only [f]; positivity)
    (fun _ => by dsimp only [l]; positivity) hi' hj
  refine ⟨ht.mp (hi.mono_measure hσ), (eq (hi.mono_measure hσ)).symm.le.trans ?_⟩
  exact (integral_mono_measure hσ (hw.mono fun _ hz =>
    div_nonneg (sq_nonneg _) hz.le) hi).trans_eq he

/-- Radial flux is integrable by the weighted energy and the area of the
bank. No value of the current is required at the endpoint. -/
theorem flux_integrable (g : Geometry A h s) (hσ : σ ≤ μ) (x : F) :
    IntervalIntegrable (fun r => c.ρ r * c.j ((J†) x) r) volume 0 p.δ := by
  let u := (J†) x
  have hw : Integrable (fun r => c.ρ r * c.wt r) (interval p) :=
    c.weighted.1.mono_set (Ioc_subset_Ioc_right c.width)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le p.width.le]
  apply ((c.current_energy g hσ x).1.fun_add hw).mono'
    (c.radial.jac.mul (c.mj u)).aestronglyMeasurable
  filter_upwards [c.bounds] with r hr
  have hρ := p.jac.trans_le hr.1
  have hwt := hr.2.2.2.2.2.1
  rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_pos hρ, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hρ.le
  change |c.j u r| ≤ c.n u r ^ 2 / c.wt r + c.wt r
  rw [c.n_sq, ← sub_le_iff_le_add, le_div_iff₀ hwt]
  nlinarith only [sq_nonneg (|c.j u r| - c.wt r), sq_abs (c.j u r),
    sq_nonneg (c.t u r), sq_nonneg (c.j u r), sq_nonneg (c.wt r)]

/-- The collar is made from the original load and the adjoint solution. -/
def collar (g : Geometry A h s) (hσ : σ ≤ μ) (x : F) : Collar p where
  ρ := c.ρ
  h := c.depth
  s := c.slope
  w := c.wt
  j := c.j ((J†) x)
  ψ := c.val x
  u := c.val (J ((J†) x))
  measρ := c.radial.jac
  meash := c.mh
  meass := c.ms
  measw := c.mw
  measj := c.mj _
  measψ := c.mv _
  measu := c.mv _
  bounds := c.bounds
  current := c.flux_integrable g hσ x
  surface := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le p.width.le]
    simp_rw [mul_add]
    exact (c.scalar_mass hσ x).1.fun_add (c.scalar_mass hσ (J ((J†) x))).1

/-- Use the full weak equation on the pulled-back test, before applying ramps. -/
theorem solved (g : Geometry A h s) (hσ : σ ≤ μ) (x : F) :
    (c.collar g hσ x).Solves c.D := by
  refine ⟨c.width, c.area, c.weighted, ?_⟩
  intro v hv
  obtain ⟨y, hy, hu⟩ := c.reduce v hv
  have e := Lift.horizontal A x y
  unfold Lift.work Lift.current at e
  rw [A.dir, (hu ((J†) x)).2, (hy x).2] at e
  dsimp only [Collar.J, Collar.f, Collar.V, collar]
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (hy x).1 (hu ((J†) x)).1]
  exact eq_sub_of_add_eq e

def bank (g : Geometry A h s) (hσ : σ ≤ μ) (x : F) : Bank p where
  z := c.collar g hσ x
  D := c.D
  solve := c.solved g hσ x
  n := c.n ((J†) x)
  meas := c.mn _
  energy := (c.current_energy g hσ x).1

/-- Exact cost identification on the bank. First use the two angular
densities on the independent squares. Then apply Shore's Hardy bound to
prove integrability, which licenses the integral identity. -/
theorem bank_cost (g : Geometry A h s) (hσ : σ ≤ μ) (x : F) :
    Integrable (cost A h s p.k x) σ ∧
    (∫ z, cost A h s p.k x z ∂σ) = (c.bank g hσ x).total := by
  let u := (J†) x
  let f := fun r => slice p.k (c.depth r) (c.j u r) (c.slope r * c.j u r) (c.val x r)
  let l := fun r => slice p.k (c.depth r) (c.t u r) 0 0
  let B := c.bank g hσ x
  have hi : ∀ᵐ z ∂σ, cost A h s p.k x z =
      c.a z ^ 2 * f (c.d z) + c.b z ^ 2 * l (c.d z) := by
    filter_upwards [c.vector u, c.geom, c.scalar x, ae_mono hσ g.bounds] with z hv hg hx hz
    rw [cost_eq, ← slice_eq (hz.1.le.trans hz.2)]
    change slice _ _ ‖w z • A.grad u z‖ ⟪w z • A.grad u z, s z⟫_ℝ _ = _
    rw [hv.2, hx, hg.1]
    exact slice_split _ _ _ _ _ _ _ _ _ hv.1
  have hj : ∀ᵐ r ∂interval p, B.z.columnCost B.n r = c.ρ r * (f r + l r) := by
    filter_upwards [c.bounds] with r hr
    obtain ⟨_, _, _, _, _, hw, hh⟩ := hr
    change c.ρ r * full p.k (c.depth r) (c.n u r) (c.slope r * c.j u r) (c.val x r) = _
    rw [← slice_eq (hw.le.trans hh)]
    have e := slice_split p.k (c.depth r) (c.n u r) (c.j u r) (c.t u r)
      (c.slope r * c.j u r) (c.val x r) 1 1 (by simp [c.n_sq])
    simpa only [one_mul, one_pow] using congrArg (c.ρ r * ·) e
  obtain ⟨ht, eq⟩ := c.radial.pair c.angular (f := f) (g := l)
    (measurable_slice _ c.mh (c.mj u) (c.ms.mul (c.mj u)) (c.mv x))
    (measurable_slice _ c.mh (c.mt u) measurable_const measurable_const)
    (fun _ => slice_nonneg ..) (fun _ => slice_nonneg ..) hi hj
  have hcost := ht.mpr B.integrable
  exact ⟨hcost, eq hcost⟩

end Chart

variable [CompleteSpace F] [CompleteSpace W]

theorem energy_bound (J : W →L[ℝ] F) (x : F) : energy J x ≤ ‖J‖^2 * ‖x‖^2 := by
  have e := pow_le_pow_left₀ (norm_nonneg _) ((J†).le_opNorm x) 2
  rwa [ContinuousLinearMap.adjoint.norm_map, mul_pow] at e

section Interior

/-- In particular this includes the linear profile. No division by k in
the zero branch. -/
theorem field_measurable (g : Geometry A h s) (k : ℝ) (x : F) :
    AEStronglyMeasurable (Lift.extend h (Lift.field A (shape k) h s x)) (μ.prod volume) := by
  have hj : AEStronglyMeasurable (Lift.current A x) μ := g.weight.smul (g.grad _)
  have hu := (A.val_int x).aestronglyMeasurable
  unfold shape
  split
  · let C := {p : X × ℝ | p.2 ∈ Ioc 0 (h p.1)}
    have hh : Measurable (fun p : X × ℝ => h p.1) := g.depth.comp measurable_fst
    have hc : MeasurableSet C := (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd hh)
    let q := fun p : X × ℝ => Lift.field A Lift.linear h s x p.1 p.2
    have he : Lift.extend h (Lift.field A Lift.linear h s x) = C.indicator q := by
      funext p
      by_cases ht : p.2 ∈ Ioc 0 (h p.1)
      · have hp : p ∈ C := ht
        simp [Lift.extend, ht, hp, q]
      · have hp : p ∉ C := ht
        simp [Lift.extend, ht, hp]
    rw [he]
    apply AEStronglyMeasurable.indicator _ hc
    have hb : Measurable (fun p : X × ℝ => p.2 / h p.1) := measurable_snd.div hh
    have hz : Measurable (fun p : X × ℝ => 1 / h p.1) := measurable_const.div hh
    have hd : Measurable (fun p : X × ℝ => (h p.1 - p.2) / h p.1 ^ 2) :=
      (hh.sub measurable_snd).div (hh.pow_const 2)
    exact (WithLp.prod_continuous_toLp 2 H ℝ).comp_aestronglyMeasurable
      ((hz.aestronglyMeasurable.smul hj.comp_fst).prodMk
        ((hb.aestronglyMeasurable.mul hu.comp_fst).sub
          (hd.aestronglyMeasurable.mul (hj.inner (𝕜 := ℝ) g.slope).comp_fst)))
  · exact Lift.measurable_flux _ g.depth g.slope hj hu

theorem cost_measurable (g : Geometry A h s) (k : ℝ) (x : F) :
    AEStronglyMeasurable (cost A h s k x) μ := by
  apply ((field_measurable g k x).norm.pow 2).integral_prod_right'.congr
  filter_upwards [g.bounds] with z hz
  simp only [Pi.pow_apply, Lift.slice_norm (hz.1.le.trans hz.2), cost]

/-- The regular pointwise estimate including the bounded slope contribution. -/
theorem interior_column {B S h w n q ψ : ℝ} (hk : 0 ≤ k) (hw : 0 < w) (hh : w ≤ h)
    (hb : h ≤ B) (hs : q^2 ≤ S^2 * n^2) :
    full k h n q ψ ≤ (1 + 2*S^2) * (1 + k*B) * (n^2 / w) + B * ψ^2 := by
  have hp := hw.trans_le hh
  have hm : 0 < matched k h ∧ h ≤ (1 + k*B) * matched k h := by
    rcases hk.eq_or_lt with h0 | hpos
    · subst k
      simp [matched, hp]
    · simp only [matched, ite_eq_right hpos.ne']
      exact ⟨weight_pos hpos hp, (weight_bounds hpos hp.le hb).2.1⟩
  have hn : n^2 / matched k h ≤ (1 + k*B) * (n^2 / w) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hm.1 hw]
    exact (mul_le_mul_of_nonneg_left (hh.trans hm.2) (sq_nonneg n)).trans_eq (by ring)
  have ha : A2 (k*h) ≤ 1 := (A2_range (mul_nonneg hk hp.le)).2.trans (by norm_num)
  have hq : q^2 * (A2 (k*h) / matched k h) ≤ S^2 * (n^2 / matched k h) := by
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left ha (sq_nonneg q)).trans (by simpa using hs)) hm.1.le
  apply (full_le hk hp n q ψ).trans
  linarith only [hq, mul_le_mul_of_nonneg_right hb (sq_nonneg ψ),
    mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 1 + 2*S^2)]

namespace Interior
variable (i : Interior ι h s)

omit [CompleteSpace F] [CompleteSpace W] [InnerProductSpace ℝ H] in
theorem nonneg (J : W →L[ℝ] F) (hk : 0 ≤ k) : 0 ≤ i.factor J k := by
  have := i.ceiling
  unfold factor
  positivity

/-- The cost on the interior is integrable with a uniform quadratic bound. -/
theorem estimate (g : Geometry A h s) (hι : ι ≤ μ) (hk : 0 ≤ k) (x : F) :
    Integrable (cost A h s k x) ι ∧ (∫ z, cost A h s k x z ∂ι) ≤ i.factor J k * ‖x‖^2 := by
  let M := (1 + 2*i.S^2) * (1 + k*i.B)
  have hb := i.ceiling
  have hm : 0 ≤ M := by unfold M; positivity
  let r := fun z => M * (‖Lift.current A x z‖^2 / w z) + i.B * (A.val x z ^ 2)
  obtain ⟨he, be⟩ := Lift.current_energy A x (g.bounds.mono fun _ hz => hz.1)
  obtain ⟨hx, bx⟩ := Lift.load_mass A x
  have hr : Integrable r μ := (he.const_mul M).fun_add (hx.const_mul i.B)
  have hpos : 0 ≤ᵐ[μ] r := by
    filter_upwards [g.bounds] with z hz
    exact add_nonneg (mul_nonneg hm (div_nonneg (sq_nonneg _) hz.1.le))
      (mul_nonneg hb.le (sq_nonneg _))
  have hz : ∀ᵐ z ∂ι, 0 ≤ cost A h s k x z ∧ cost A h s k x z ≤ r z := by
    filter_upwards [i.bounds, ae_mono hι g.bounds] with z hi hg
    rw [cost_eq]
    exact ⟨full_nonneg (hg.1.trans_le hg.2) _ _ _ _,
      interior_column hk hg.1 hg.2 hi.1 (Lift.slope_bound _ hi.2)⟩
  have hc : Integrable (cost A h s k x) ι := by
    apply (hr.mono_measure hι).mono' ((cost_measurable g k x).mono_measure hι)
    filter_upwards [hz] with z hpos
    rw [Real.norm_of_nonneg hpos.1]
    exact hpos.2
  refine ⟨hc, (integral_mono_ae hc (hr.mono_measure hι) (hz.mono fun _ h => h.2)).trans
    ((integral_mono_measure hι hpos hr).trans ?_)⟩
  unfold r
  rw [integral_add (he.const_mul M) (hx.const_mul i.B), integral_const_mul, integral_const_mul,
    be, bx]
  exact (add_le_add_left (mul_le_mul_of_nonneg_left (energy_bound J x) hm) _).trans_eq
    (by unfold factor M; ring)

end Interior
end Interior

omit [CompleteSpace F] [CompleteSpace W] in
theorem massFactor_nonneg (J : W →L[ℝ] F) : 0 ≤ massFactor J := by
  unfold massFactor
  positivity

omit [CompleteSpace F] [CompleteSpace W] in
theorem regularFactor_nonneg (J : W →L[ℝ] F) (p : Law) : 0 ≤ regularFactor J p := by
  have := p.wave
  have := p.ceiling
  unfold regularFactor
  positivity

namespace Chart
variable (c : Chart A h s σ p)

/-- Mass of load and solution in the collar, with two uses of the embedding. -/
theorem mass (g : Geometry A h s) (hσ : σ ≤ μ) (x : F) :
    (c.bank g hσ x).z.mass ≤ massFactor J * ‖x‖^2 := by
  let u := (J†) x
  obtain ⟨hx, bx⟩ := c.scalar_mass hσ x
  obtain ⟨hu, bu⟩ := c.scalar_mass hσ (J u)
  rw [Collar.mass, intervalIntegral.integral_of_le p.width.le]
  change (∫ r, c.ρ r * (c.val x r ^ 2 + c.val (J u) r ^ 2) ∂interval p) ≤ _
  simp_rw [mul_add]
  rw [integral_add hx hu]
  have hv : ‖J u‖^2 ≤ ‖J‖^2 * (‖J‖^2 * ‖x‖^2) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (J.le_opNorm u) 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (energy_bound J x) (sq_nonneg _)
  exact (add_le_add bx (bu.trans hv)).trans_eq (by unfold massFactor; ring)

theorem regular (g : Geometry A h s) (hσ : σ ≤ μ) (x : F) :
    (c.bank g hσ x).regular ≤ regularFactor J p * ‖x‖^2 := by
  obtain ⟨he, be⟩ := c.current_energy g hσ x
  obtain ⟨hx, bx⟩ := c.scalar_mass hσ x
  dsimp only [Bank.regular, Collar.regular, bank, collar]
  rw [integral_add (he.const_mul (1+p.k*p.H)) (hx.const_mul p.H),
    integral_const_mul, integral_const_mul]
  have h₁ := add_nonneg zero_le_one (mul_nonneg p.wave p.ceiling.le)
  exact (add_le_add (mul_le_mul_of_nonneg_left (be.trans (energy_bound J x)) h₁)
    (mul_le_mul_of_nonneg_left bx p.ceiling.le)).trans_eq (by unfold regularFactor; ring)

end Chart

section Linearity

/-- No pointwise choice of *linear* representatives is needed. The two
Dirichlet/mass identities force linearity modulo null sets. -/
private theorem rep_linear {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (L : E → X → U) (hw : ∀ᵐ z ∂μ, 0 < w z)
    (hi : ∀ x y, Integrable (fun z => ⟪w z • L x z, L y z⟫_ℝ) μ)
    (pair : ∀ x y, (∫ z, ⟪w z • L x z, L y z⟫_ℝ ∂μ) = ⟪x, y⟫_ℝ)
    (x y r : E) (a b : ℝ) (hr : r = a • x + b • y) :
    ∀ᵐ z ∂μ, L r z = a • L x z + b • L y z := by
  let R := fun z => L r z - (a • L x z + b • L y z)
  have test (v : E) :
      Integrable (fun z => ⟪w z • L v z, R z⟫_ℝ) μ ∧
      (∫ z, ⟪w z • L v z, R z⟫_ℝ ∂μ) = 0 := by
    simp only [R, inner_sub_right, inner_add_right, real_inner_smul_right]
    have h := ((hi v x).const_mul a).fun_add ((hi v y).const_mul b)
    refine ⟨(hi v r).sub h, ?_⟩
    rw [integral_sub (hi v r) h, integral_add ((hi v x).const_mul a) ((hi v y).const_mul b),
      integral_const_mul, integral_const_mul, pair, pair, pair, hr, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, sub_self]
  have e : (fun z => ⟪w z • R z, R z⟫_ℝ) = fun z =>
      ⟪w z • L r z, R z⟫_ℝ - (a * ⟪w z • L x z, R z⟫_ℝ + b * ⟪w z • L y z, R z⟫_ℝ) := by
    funext z
    change ⟪w z • (L r z - (a • L x z + b • L y z)), R z⟫_ℝ = _
    rw [smul_sub, smul_add, smul_comm (w z) a, smul_comm (w z) b, inner_sub_left,
      inner_add_left]
    simp only [real_inner_smul_left]
  have ht := ((test x).1.const_mul a).fun_add ((test y).1.const_mul b)
  have it : Integrable (fun z => ⟪w z • R z, R z⟫_ℝ) μ := by
    rw [e]
    exact (test r).1.sub ht
  have iz : (∫ z, ⟪w z • R z, R z⟫_ℝ ∂μ) = 0 := by
    rw [e, integral_sub (test r).1 ht, integral_add ((test x).1.const_mul a)
      ((test y).1.const_mul b), integral_const_mul, integral_const_mul,
      (test r).2, (test x).2, (test y).2]
    ring
  have ip : ∀ᵐ z ∂μ, 0 ≤ ⟪w z • R z, R z⟫_ℝ := by
    filter_upwards [hw] with z hz
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact mul_nonneg hz.le (sq_nonneg _)
  filter_upwards [hw, (integral_eq_zero_iff_of_nonneg_ae ip it).mp iz] with z hz he
  change ⟪w z • R z, R z⟫_ℝ = 0 at he
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, mul_eq_zero, sq_eq_zero_iff,
    norm_eq_zero] at he
  exact sub_eq_zero.mp (he.resolve_left hz.ne')

theorem field_linear (g : Geometry A h s) (k : ℝ) (x y r : F) (a b : ℝ)
    (hr : r = a • x + b • y) :
    ∀ᵐ z ∂μ, ∀ v, Lift.field A (shape k) h s r z v =
      a • Lift.field A (shape k) h s x z v + b • Lift.field A (shape k) h s y z v := by
  have hv := rep_linear A.val (μ := μ) (w := fun _ => 1)
    (Eventually.of_forall fun _ => zero_lt_one)
    (by simpa [Real.inner_apply, mul_comm] using A.pair_int)
    (by simpa [Real.inner_apply, mul_comm] using A.pair) x y r a b hr
  have hu := rep_linear A.grad (g.bounds.mono fun _ hz => hz.1) A.dir_int A.dir
    ((J†) x) ((J†) y) ((J†) r) a b (by rw [hr, map_add, map_smul, map_smul])
  filter_upwards [hv, hu] with z hz hgrad
  have hc : Lift.current A r z = a • Lift.current A x z + b • Lift.current A y z := by
    unfold Lift.current
    rw [hgrad, smul_add, smul_comm (w z) a, smul_comm (w z) b]
  intro v
  simp only [Lift.field, Lift.flux, hc, hz, inner_add_left, real_inner_smul_left]
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · change _ • (a • Lift.current A x z + b • Lift.current A y z) =
      a • ((shape k).Z (h z) v • Lift.current A x z) +
      b • ((shape k).Z (h z) v • Lift.current A y z)
    rw [smul_add, smul_comm _ a, smul_comm _ b]
  · let f := fun u => (shape k).B (h z) v * A.val u z -
      (shape k).D (h z) v * ⟪Lift.current A u z, s z⟫_ℝ
    change (shape k).B (h z) v * (a * A.val x z + b * A.val y z) -
      (shape k).D (h z) v * (a * ⟪Lift.current A x z, s z⟫_ℝ +
        b * ⟪Lift.current A y z, s z⟫_ℝ) = a * f x + b * f y
    unfold f
    ring

end Linearity

section Lift

variable [SFinite μ] [CompleteSpace H]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {T : V →L[ℝ] F} {D : V →ₗᵢ[ℝ] Lift.Bulk μ (Lift.Vector H)} {smooth : Set V}

/-- Build the actual field from integrable column costs. In particular the
choice of an L² class for each load is unique and respects linear combinations. -/
theorem linear_lift (g : Geometry A h s) (hk : 0 ≤ k)
    (dense : Dense smooth) (tests : Lift.Tests A (shape k) h s T D smooth)
    (hc : ∀ x, Integrable (cost A h s k x) μ) :
    ∃ Q : F →ₗ[ℝ] Lift.Bulk μ (Lift.Vector H), Realizes A h s k T D Q := by
  have hr : ∀ᵐ z ∂μ, 0 < h z ∧ Lift.Regular (shape k) (h z) := by
    filter_upwards [g.bounds] with z hz
    have hh := hz.1.trans_le hz.2
    refine ⟨hh, ?_⟩
    rcases hk.eq_or_lt with hzero | hp
    · subst k
      simpa [shape] using Lift.regular_linear hh
    · simpa [shape, hp.ne'] using Lift.regular_hyperbolic hp hh
  have hh := hr.mono fun _ hz => hz.1.le
  let f := fun x => Lift.extend h (Lift.field A (shape k) h s x)
  have hi (x : F) : MemLp (f x) 2 (μ.prod volume) := by
    apply Lift.memLp_extend (field_measurable g k x) _ hh (hc x)
    exact Eventually.of_forall (column_integrable A h s k x)
  let q := fun x => (hi x).toLp (f x)
  have he (x : F) : ⇑(q x) =ᵐ[μ.prod volume] f x := (hi x).coeFn_toLp
  have hl (x y r : F) (a b : ℝ) (hr : r = a • x + b • y) :
      q r = a • q x + b • q y := by
    apply Lp.ext
    have hp : ∀ᵐ p ∂μ.prod (volume : Measure ℝ), ∀ v,
        Lift.field A (shape k) h s r p.1 v =
          a • Lift.field A (shape k) h s x p.1 v + b • Lift.field A (shape k) h s y p.1 v :=
      Measure.quasiMeasurePreserving_fst.ae (field_linear g k x y r a b hr)
    filter_upwards [he r, he x, he y, Lp.coeFn_add (a • q x) (b • q y),
      Lp.coeFn_smul a (q x), Lp.coeFn_smul b (q y), hp] with p er ex ey ea em en ep
    simp only [er, ea, Pi.add_apply, em, en, Pi.smul_apply, ex, ey]
    by_cases hmem : p.2 ∈ Ioc 0 (h p.1) <;> simp [f, Lift.extend, hmem, ep]
  let Q : F →ₗ[ℝ] Lift.Bulk μ (Lift.Vector H) :=
    { toFun := q
      map_add' := fun x y => by simpa using hl x y (x+y) 1 1 (by simp)
      map_smul' := fun a x => by simpa using hl x x (a • x) a 0 (by simp) }
  refine ⟨Q, he, fun x => Lift.weak A dense tests hr x (he x), hc, fun x => ?_⟩
  exact Lift.bulk_norm (he x) hh

end Lift

section Parts

variable {τ : Measure X} {q : Law}

private theorem sum_integral {f : X → ℝ} (e : μ = ι + σ) (hi : Integrable f ι)
    (hc : Integrable f σ) :
    Integrable f μ ∧ (∫ z, f z ∂μ) = (∫ z, f z ∂ι) + ∫ z, f z ∂σ := by
  rw [e]
  exact ⟨integrable_add_measure.mpr ⟨hi, hc⟩, integral_add_measure hi hc⟩

/-- The interior and regular bank costs are estimated separately from the
Hardy term. The integral is the one appearing in Realizes.norm. -/
theorem sector_parts (g : Geometry A h s) (i : Interior ι h s) (c : Chart A h s σ p)
    (split : μ = ι + σ) (x : F) :
    Integrable (cost A h s p.k x) μ ∧
    ∃ (b : Bank p) (I : ℝ),
      (∫ z, cost A h s p.k x z ∂μ) = I + b.total ∧
      I + b.regular ≤ (i.factor J p.k + regularFactor J p) * ‖x‖^2 ∧
      b.z.mass ≤ massFactor J * ‖x‖^2 := by
  have hι : ι ≤ μ := split ▸ Measure.le_add_right le_rfl
  have hσ : σ ≤ μ := split ▸ Measure.le_add_left le_rfl
  obtain ⟨hi, bi⟩ := i.estimate g hι p.wave x
  obtain ⟨hc, ec⟩ := c.bank_cost g hσ x
  obtain ⟨ht, et⟩ := sum_integral split hi hc
  refine ⟨ht, c.bank g hσ x, ∫ z, cost A h s p.k x z ∂ι, et.trans ?_, ?_, c.mass g hσ x⟩
  · rw [ec]
  · rw [add_mul]
    exact add_le_add bi (c.regular g hσ x)

/-- The two charts share the load, horizontal solve and profile. No equality
of widths, exponents, Jacobian bounds or depth constants is required. -/
theorem canal_parts (g : Geometry A h s) (i : Interior ι h s)
    (c : Chart A h s σ p) (e : Chart A h s τ q)
    (wave : q.k = p.k) (split : μ = ι + σ + τ) (x : F) :
    Integrable (cost A h s p.k x) μ ∧
    ∃ (a : Bank p) (b : Bank q) (I : ℝ),
      (∫ z, cost A h s p.k x z ∂μ) = I + a.total + b.total ∧
      I + a.regular + b.regular ≤
        (i.factor J p.k + regularFactor J p + regularFactor J q) * ‖x‖^2 ∧
      a.z.mass ≤ massFactor J * ‖x‖^2 ∧ b.z.mass ≤ massFactor J * ‖x‖^2 := by
  have hiσ : ι + σ ≤ μ := split ▸ Measure.le_add_right le_rfl
  have hι : ι ≤ μ := (Measure.le_add_right le_rfl).trans hiσ
  have hσ : σ ≤ μ := (Measure.le_add_left le_rfl).trans hiσ
  have hτ : τ ≤ μ := split ▸ Measure.le_add_left le_rfl
  obtain ⟨hi, bi⟩ := i.estimate g hι p.wave x
  obtain ⟨hc, ec⟩ := c.bank_cost g hσ x
  obtain ⟨he, ee⟩ := e.bank_cost g hτ x
  rw [wave] at he ee
  obtain ⟨h₁, e₁⟩ := sum_integral rfl hi hc
  obtain ⟨h₂, e₂⟩ := sum_integral split h₁ he
  refine ⟨h₂, c.bank g hσ x, e.bank g hτ x, ∫ z, cost A h s p.k x z ∂ι,
    e₂.trans ?_, ?_, c.mass g hσ x, e.mass g hτ x⟩
  · rw [e₁, ec, ee]
  · rw [add_mul, add_mul]
    exact add_le_add (add_le_add bi (c.regular g hσ x)) (e.regular g hτ x)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {T : V →L[ℝ] F} {D : V →ₗᵢ[ℝ] Lift.Bulk μ (Lift.Vector H)}
  {Q : F →ₗ[ℝ] Lift.Bulk μ (Lift.Vector H)}

/-- The exact parts hypothesis in Shore.sector for the constructed map. -/
theorem Realizes.sector_parts (R : Realizes A h s p.k T D Q) (g : Geometry A h s)
    (i : Interior ι h s) (c : Chart A h s σ p) (split : μ = ι + σ) (x : F) :
    ∃ (b : Bank p) (I : ℝ), ‖Q x‖^2 = I + b.total ∧
      I + b.regular ≤ (i.factor J p.k + regularFactor J p) * ‖x‖^2 ∧
      b.z.mass ≤ massFactor J * ‖x‖^2 := by
  rw [R.norm]
  exact (Banks.sector_parts g i c split x).2

/-- The exact parts hypothesis in Shore.canal with the same embedding
constant on each bank. -/
theorem Realizes.canal_parts (R : Realizes A h s p.k T D Q) (g : Geometry A h s)
    (i : Interior ι h s) (c : Chart A h s σ p) (e : Chart A h s τ q)
    (wave : q.k = p.k) (split : μ = ι + σ + τ) (x : F) :
    ∃ (a : Bank p) (b : Bank q) (I : ℝ), ‖Q x‖^2 = I + a.total + b.total ∧
      I + a.regular + b.regular ≤
        (i.factor J p.k + regularFactor J p + regularFactor J q) * ‖x‖^2 ∧
      a.z.mass ≤ massFactor J * ‖x‖^2 ∧ b.z.mass ≤ massFactor J * ‖x‖^2 := by
  rw [R.norm]
  exact (Banks.canal_parts g i c e wave split x).2

end Parts

omit [CompleteSpace F] [CompleteSpace W] in
theorem bankFactor_nonneg (J : W →L[ℝ] F) (p : Law) : 0 ≤ bankFactor J p :=
  add_nonneg (regularFactor_nonneg J p) (mul_nonneg p.hardyFactor_nonneg (massFactor_nonneg J))

theorem sector_cost (g : Geometry A h s) (i : Interior ι h s) (c : Chart A h s σ p)
    (split : μ = ι + σ) (x : F) :
    Integrable (cost A h s p.k x) μ ∧ (∫ z, cost A h s p.k x z ∂μ) ≤
      (i.factor J p.k + bankFactor J p) * ‖x‖^2 := by
  obtain ⟨hc, b, I, eq, reg, mass⟩ := sector_parts g i c split x
  refine ⟨hc, eq.trans_le ?_⟩
  unfold bankFactor
  linarith only [b.bound, reg, mul_le_mul_of_nonneg_left mass p.hardyFactor_nonneg]

section Operators
variable {G V : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem comparison {T : V →L[ℝ] F} (D : V →ₗᵢ[ℝ] G) (Q : F →L[ℝ] G)
    (weak : ∀ x v, ⟪Q x, D v⟫_ℝ = ⟪x, T v⟫_ℝ) : Comparison T Q := by
  let P := (Q†).comp Q
  have hp := ContinuousLinearMap.isPositive_adjoint_comp_self Q
  have he (x : F) : ⟪P x, x⟫_ℝ = ‖Q x‖^2 := by
    rw [show P x = (Q†) (Q x) from rfl, ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq]
  refine ⟨hp, hp.isSelfAdjoint, he, ?_, ?_⟩
  · intro x
    rw [he, defect D (weak x)]
    exact sub_le_self _ (sq_nonneg _)
  · intro r l hl ht
    change ∃ m, IsGLB (suprema (fun x => ⟪P x, x⟫_ℝ) r) m ∧ _
    simp_rw [he]
    exact operatorLevel D Q weak hl ht P he

end Operators

section Assembly
variable [SFinite μ] [CompleteSpace H]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {T : V →L[ℝ] F} {D : V →ₗᵢ[ℝ] Lift.Bulk μ (Lift.Vector H)} {smooth : Set V}
  {τ : Measure X} {q : Law}

private theorem assemble (g : Geometry A h s) (hk : 0 ≤ k)
    (dense : Dense smooth) (tests : Lift.Tests A (shape k) h s T D smooth)
    {C : ℝ} (hC : 0 ≤ C)
    (hcost : ∀ x, Integrable (cost A h s k x) μ ∧
      (∫ z, cost A h s k x z ∂μ) ≤ C * ‖x‖^2) : BoundedLift A h s k T D C := by
  obtain ⟨Q, hQ⟩ := linear_lift g hk dense tests fun x => (hcost x).1
  have bound (x : F) : ‖Q x‖^2 ≤ C * ‖x‖^2 := (hQ.norm x).trans_le (hcost x).2
  have norm (x : F) : ‖Q x‖ ≤ Real.sqrt C * ‖x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hC]
    exact bound x
  let R := Q.mkContinuous (Real.sqrt C) norm
  exact ⟨R, hQ, R.opNorm_le_bound (Real.sqrt_nonneg _) norm, bound, comparison D R hQ.weak⟩

/-- One power-law bank, including every fixed harmonic of the disk under
its physical reduction. For p.k = 0 use the linear shape, and for p.k > 0
the hyperbolic shape. No linear lift or estimate is an input. -/
theorem sector (g : Geometry A h s) (i : Interior ι h s) (c : Chart A h s σ p)
    (split : μ = ι + σ) (dense : Dense smooth)
    (tests : Lift.Tests A (shape p.k) h s T D smooth) :
    BoundedLift A h s p.k T D (i.factor J p.k + bankFactor J p) := by
  exact assemble g p.wave dense tests (add_nonneg (i.nonneg J p.wave) (bankFactor_nonneg J p))
    (sector_cost g i c split)

/-- Two power-law banks for one canal solve. The norms on the right are
global, so the estimate remains valid with different local constants. -/
theorem canal (g : Geometry A h s) (i : Interior ι h s)
    (c : Chart A h s σ p) (e : Chart A h s τ q)
    (wave : q.k = p.k) (split : μ = ι + σ + τ) (dense : Dense smooth)
    (tests : Lift.Tests A (shape p.k) h s T D smooth) :
    BoundedLift A h s p.k T D (i.factor J p.k + bankFactor J p + bankFactor J q) := by
  apply assemble g p.wave dense tests
    (add_nonneg (add_nonneg (i.nonneg J p.wave) (bankFactor_nonneg J p)) (bankFactor_nonneg J q))
  intro x
  obtain ⟨hc, a, b, I, eq, reg, ma, mb⟩ := canal_parts g i c e wave split x
  refine ⟨hc, eq.trans_le ?_⟩
  unfold bankFactor
  linarith only [a.bound, b.bound, reg, mul_le_mul_of_nonneg_left ma p.hardyFactor_nonneg,
    mul_le_mul_of_nonneg_left mb q.hardyFactor_nonneg]

end Assembly

section Harmonics

variable {E U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {K : U →L[ℝ] E} {A₁ A₂ : Lift.Surface μ K w H}

/-- The radial data for cosine and sine may be independent. Their copies
share the same radial spaces and embedding K. P and R extract coefficients
in the surface and energy spaces respectively. Compatibility says that
including an energy function and then embedding gives its surface inclusion. -/
structure Harmonics (A : Lift.Surface μ J w H) (A₁ A₂ : Lift.Surface μ K w H) where
  P₁ : F →L[ℝ] E
  P₂ : F →L[ℝ] E
  R₁ : W →L[ℝ] U
  R₂ : W →L[ℝ] U
  embed₁ : ∀ v, J ((R₁†) v) = (P₁†) (K v)
  embed₂ : ∀ v, J ((R₂†) v) = (P₂†) (K v)
  val : ∀ x, ∀ᵐ z ∂μ, A.val x z = A₁.val (P₁ x) z + A₂.val (P₂ x) z
  grad : ∀ u, ∀ᵐ z ∂μ, A.grad u z = A₁.grad (R₁ u) z + A₂.grad (R₂ u) z

/-- Compatibility of the embeddings implies compatibility of the weak solves. -/
theorem solve_component (P : F →L[ℝ] E) (R : W →L[ℝ] U)
    (incl : ∀ v, J ((R†) v) = (P†) (K v)) (x : F) : R ((J†) x) = (K†) (P x) := by
  apply ext_inner_right ℝ
  intro v
  rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left,
    incl, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]

namespace Harmonics
variable (M : Harmonics A A₁ A₂)

theorem field (h : X → ℝ) (s : X → H) (k : ℝ) (x : F) :
    ∀ᵐ z ∂μ, ∀ y, Lift.field A (shape k) h s x z y =
      Lift.field A₁ (shape k) h s (M.P₁ x) z y + Lift.field A₂ (shape k) h s (M.P₂ x) z y := by
  filter_upwards [M.val x, M.grad ((J†) x)] with z hx hu
  rw [solve_component _ _ M.embed₁, solve_component _ _ M.embed₂] at hu
  have hj : Lift.current A x z = Lift.current A₁ (M.P₁ x) z + Lift.current A₂ (M.P₂ x) z := by
    unfold Lift.current
    rw [hu, smul_add]
  intro y
  simp only [Lift.field, Lift.flux, hx, hj, smul_add, inner_add_left]
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · rfl
  · simp only [WithLp.equiv_apply, WithLp.ofLp_add, Prod.snd_add]
    ring

/-- A coarse two-copy estimate suffices. Cross terms remain in the exact
norm of the realized field, so orthogonality of the lifted fields is not
required. -/
theorem column (g : Geometry A h s) (k : ℝ) (x : F) :
    ∀ᵐ z ∂μ, 0 ≤ cost A h s k x z ∧ cost A h s k x z ≤
      2 * (cost A₁ h s k (M.P₁ x) z + cost A₂ h s k (M.P₂ x) z) := by
  filter_upwards [g.bounds, M.field h s k x] with z hz hsum
  have hh := hz.1.le.trans hz.2
  refine ⟨by rw [cost_eq]; exact full_nonneg (hz.1.trans_le hz.2) _ _ _ _, ?_⟩
  have h₁ := column_integrable A₁ h s k (M.P₁ x) z
  have h₂ := column_integrable A₂ h s k (M.P₂ x) z
  unfold cost
  rw [← intervalIntegral.integral_add h₁ h₂, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hh (column_integrable A h s k x z)
    ((h₁.add h₂).const_mul 2)
  intro y _
  rw [hsum]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  nlinarith only [sq_nonneg (‖Lift.field A₁ (shape k) h s (M.P₁ x) z y‖ -
    ‖Lift.field A₂ (shape k) h s (M.P₂ x) z y‖)]

/-- Bound the full-sector cost from the two one-copy estimates. -/
theorem estimate (g : Geometry A h s)
    (m₁ : ∀ u, AEStronglyMeasurable (A₁.grad u) μ)
    (m₂ : ∀ u, AEStronglyMeasurable (A₂.grad u) μ)
    (i : Interior ι h s) (c₁ : Chart A₁ h s σ p) (c₂ : Chart A₂ h s σ p)
    (split : μ = ι + σ) (x : F) :
    Integrable (cost A h s p.k x) μ ∧
    (∫ z, cost A h s p.k x z ∂μ) ≤
      2 * (i.factor K p.k + bankFactor K p) * (‖M.P₁‖^2 + ‖M.P₂‖^2) * ‖x‖^2 := by
  have g₁ : Geometry A₁ h s := ⟨g.depth, g.slope, g.weight, m₁, g.bounds⟩
  have g₂ : Geometry A₂ h s := ⟨g.depth, g.slope, g.weight, m₂, g.bounds⟩
  obtain ⟨h₁, e₁⟩ := sector_cost g₁ i c₁ split (M.P₁ x)
  obtain ⟨h₂, e₂⟩ := sector_cost g₂ i c₂ split (M.P₂ x)
  have hsum := (h₁.fun_add h₂).const_mul (2:ℝ)
  have hc : Integrable (cost A h s p.k x) μ := by
    apply hsum.mono' (cost_measurable g p.k x)
    filter_upwards [M.column g p.k x] with z hz
    rw [Real.norm_of_nonneg hz.1]
    exact hz.2
  refine ⟨hc, (integral_mono_ae hc hsum ((M.column g p.k x).mono fun _ hz => hz.2)).trans ?_⟩
  rw [integral_const_mul, integral_add h₁ h₂]
  have hK := add_nonneg (i.nonneg K p.wave) (bankFactor_nonneg K p)
  have hp (P : F →L[ℝ] E) : ‖P x‖^2 ≤ ‖P‖^2 * ‖x‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (P.le_opNorm x) _
  have le₁ := e₁.trans (mul_le_mul_of_nonneg_left (hp M.P₁) hK)
  have le₂ := e₂.trans (mul_le_mul_of_nonneg_left (hp M.P₂) hK)
  exact (mul_le_mul_of_nonneg_left (add_le_add le₁ le₂) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

end Harmonics

variable [SFinite μ] [CompleteSpace H]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {T : V →L[ℝ] F} {D : V →ₗᵢ[ℝ] Lift.Bulk μ (Lift.Vector H)} {smooth : Set V}

/-- A full real disk harmonic with independent sine and cosine data.
Only the full sector needs bulk tests. The one-copy surfaces and charts
are used solely on the horizontal side. -/
theorem sector_pair (M : Harmonics A A₁ A₂) (g : Geometry A h s)
    (m₁ : ∀ u, AEStronglyMeasurable (A₁.grad u) μ)
    (m₂ : ∀ u, AEStronglyMeasurable (A₂.grad u) μ)
    (i : Interior ι h s) (c₁ : Chart A₁ h s σ p) (c₂ : Chart A₂ h s σ p)
    (split : μ = ι + σ) (dense : Dense smooth)
    (tests : Lift.Tests A (shape p.k) h s T D smooth) :
    BoundedLift A h s p.k T D
      (2 * (i.factor K p.k + bankFactor K p) * (‖M.P₁‖^2 + ‖M.P₂‖^2)) := by
  have hK := add_nonneg (i.nonneg K p.wave) (bankFactor_nonneg K p)
  exact assemble g p.wave dense tests (by positivity) (M.estimate g m₁ m₂ i c₁ c₂ split)

end Harmonics

end Sloshing.Banks
