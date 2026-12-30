-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Tactic
public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.InnerProductSpace.Abs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Normed.Operator.Fredholm.Open
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public section
noncomputable section

/-! ## Master -/

section
namespace Sloshing.Master
open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace ComplexConjugate NNReal
variable {E H F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
section Traces
variable (T : E →L[ℂ] H)
section
omit [CompleteSpace H]

def harmonic : E →L[ℂ] E := T.kerᗮ.starProjection

theorem orthogonal_split (x : E) :
    IsCompl T.ker T.kerᗮ ∧ x = T.ker.starProjection x + harmonic T x ∧
    ⟪T.ker.starProjection x, harmonic T x⟫_ℂ = 0 ∧
    ‖x‖ ^ 2 = ‖T.ker.starProjection x‖ ^ 2 + ‖harmonic T x‖ ^ 2 := by sorry

def energy (x : E) : ℝ := ‖harmonic T x‖ ^ 2

theorem energy_min {x y : E} (h : T x = T y) : energy T x ≤ ‖y‖ ^ 2 := by sorry

theorem trace_coercivity (x : E) : ‖T x‖ ^ 2 ≤ ‖T‖ ^ 2 * energy T x := by sorry

end

def compliance : H →L[ℂ] H := T ∘L adjoint T

theorem compliance_compact (hc : IsCompactOperator T) : IsCompactOperator (compliance T) := by sorry

theorem compliance_strict (hd : T.range.topologicalClosure = ⊤) {q : H} (hq : q ≠ 0) :
    0 < (⟪q, compliance T q⟫_ℂ).re := by sorry

end Traces
section Resolvent
variable {K L : H →L[ℂ] H} {s : ℂ}

def resolvent (K : H →L[ℂ] H) (s : ℂ) : H →L[ℂ] H := Ring.inverse (1 + s • K)

def flux (K : H →L[ℂ] H) (s : ℂ) (x : H) : H := s • resolvent K s x

variable (J : E →L[ℂ] H)

def Weak (L : H →L[ℂ] H) (s : ℂ) (x : H) (w : E) (q : H) : Prop :=
  (∀ v, ⟪v, w⟫_ℂ + ⟪J v, q⟫_ℂ = 0) ∧ q + s • L q = s • (x + J w)

theorem weak_solution (hL : L.IsPositive) (x : H) :
    ∃ w : ℂ → E, ∃ q : ℂ → H,
      AnalyticOnNhd ℂ w Complex.slitPlane ∧ AnalyticOnNhd ℂ q Complex.slitPlane ∧
      ∀ z ∈ Complex.slitPlane, ∀ v r, Weak J L z x v r ↔ v = w z ∧ r = q z := by sorry

end Resolvent
section Inertia
variable (J : E →L[ℂ] H) (D : H →L[ℂ] H)

def augmented : WithLp 2 (E × H) →L[ℂ] H :=
  (J ∘L WithLp.fstL 2 ℂ E H) + (D ∘L WithLp.sndL 2 ℂ E H)

def excess (d : E) : ℝ := energy (augmented J D) (WithLp.toLp 2 (d, 0))

theorem excess_lt_iff (d : E) :
    excess J D d < ‖d‖ ^ 2 ↔ ∃ w : E, J w ∈ D.range ∧ ⟪w, d⟫_ℂ ≠ 0 := by sorry

def UniformInertia (l : ℝ) : Prop :=
  0 < l ∧ ∀ x : H, ∃ y, D y = x ∧ l * ‖y‖ ^ 2 ≤ ‖x‖ ^ 2

theorem tightening {l c : ℝ} (hl : UniformInertia D l) (hc : 0 < c)
    (d : E) (hd : c * ‖J d‖ ^ 2 ≤ ‖d‖ ^ 2) :
    excess J D d ≤ ‖d‖ ^ 2 / (1 + l * c) := by sorry

theorem slit_tightening {l C A : ℝ} (hl : UniformInertia D l)
    (v : WithLp 2 (E × H)) (hb : ‖augmented J D v‖ ^ 2 ≤ C ^ 2 * A) :
    energy (augmented J D) v ≤ C ^ 2 / l * A := by sorry

end Inertia
section Pencil
variable (K : H →L[ℂ] H) (C : F →L[ℂ] H) (R : F →L[ℂ] F) (g : ℝ)

def material (s : ℂ) : F →L[ℂ] F :=
  1 + adjoint C ∘L (s • (K * resolvent K s)) ∘L C

def pencil (s : ℂ) : F →L[ℂ] F := (g : ℂ) • material K C s + s ^ 2 • R

end Pencil
section Spectrum
variable {K : H →L[ℂ] H} (C : F →L[ℂ] H) {R : F →L[ℂ] F} {g : ℝ}

theorem pencil_finite_order (hK : K.IsPositive) (hg : 0 < g) (hc : IsCompactOperator R)
    (hR : R.IsPositive) {s : ℂ} (hs : s ∈ Complex.slitPlane)
    (hn : ¬ IsUnit (pencil K C R g s)) :
    ∃ V : Submodule ℂ F, ∃ _ : FiniteDimensional ℂ V, ∃ Q : F →L[ℂ] V,
      let S := fun t => pencil K C R g t - V.subtypeL ∘L Q
      let δ := fun t => LinearMap.det (1 + Q ∘L Ring.inverse (S t) ∘L V.subtypeL).toLinearMap
      (∀ᶠ t in 𝓝 s, IsUnit (S t) ∧ (IsUnit (pencil K C R g t) ↔ δ t ≠ 0)) ∧
      AnalyticAt ℂ δ s ∧ analyticOrderAt δ s ≠ 0 ∧ analyticOrderAt δ s ≠ ⊤ := by sorry

end Spectrum
open MeasureTheory
open scoped ENNReal

structure ScalarMeasure (K : H →L[ℂ] H) (x : H) (μ : Measure ℝ) : Prop where
  support : ∀ᵐ t ∂μ, 0 < t ∧ t ≤ ‖K‖
  calculus : ∀ f : ℂ → ℂ, ContinuousOn f (spectrum ℂ K) →
    Integrable (fun t : ℝ => f t) μ ∧ ⟪x, cfc f K x⟫_ℂ = ∫ t : ℝ, f t ∂μ

def stieltjes (μ : Measure ℝ) : Measure ℝ :=
  (μ.withDensity (fun t => ENNReal.ofReal t⁻¹)).map (fun t => t⁻¹)

section Measure
variable {K : H →L[ℂ] H} {x : H} {μ : Measure ℝ} {s : ℂ}

theorem stieltjes_formula (hK : K.IsPositive) (h : ScalarMeasure K x μ)
    (hs : s ∈ Complex.slitPlane) :
    Integrable (fun τ : ℝ => s / (s + τ)) (stieltjes μ) ∧
    ⟪x, flux K s x⟫_ℂ = ∫ τ : ℝ, s / (s + τ) ∂stieltjes μ := by sorry

end Measure
section Assembly
variable (J : E →L[ℂ] H) (D W : H →L[ℂ] H)

def relaxation : H →L[ℂ] H := compliance (W ∘L augmented J D)

theorem master_jump (hw : Function.Injective W) (d : E) {μ : Measure ℝ}
    (hm : ScalarMeasure (relaxation J D W) (W (J d)) μ) :
    let K := relaxation J D W
    let x := W (J d)
    let a := excess J D d
    (∀ s ∈ Complex.slitPlane, ∀ w q,
      Weak (W ∘L J) (compliance (W ∘L D)) s x w q →
      (↑(‖w‖ ^ 2) : ℂ) + ⟪x + W (J w), q⟫_ℂ = s * ⟪x, resolvent K s x⟫_ℂ ∧
      s * ⟪x, resolvent K s x⟫_ℂ = ∫ τ : ℝ, s / (s + τ) ∂stieltjes μ) ∧
    Tendsto (fun σ : ℝ => ⟪x, flux K σ x⟫_ℂ) atTop (𝓝 (a : ℂ)) ∧
    stieltjes μ Set.univ = ENNReal.ofReal a ∧
    (∃ y, (adjoint (augmented J D)).abs y = J d ∧ ‖y‖ ^ 2 = a) ∧
    a ≤ ‖d‖ ^ 2 ∧ (a < ‖d‖ ^ 2 ↔ ∃ w : E, J w ∈ D.range ∧ ⟪w, d⟫_ℂ ≠ 0) := by sorry

end Assembly
section Continuation
variable {K : H →L[ℂ] H}

theorem compact_continuation (hK : K.IsPositive) (hc : IsCompactOperator K)
    (C : F →L[ℂ] H) {R : F →L[ℂ] F} (hR : IsCompactOperator R) {g : ℝ} (hg : 0 < g)
    (s : ℂ) :
    MeromorphicAt (pencil K C R g) s ∧
    (IsUnit (1 + s • K) → AnalyticAt ℂ (pencil K C R g) s ∧
      (pencil K C R g s).IsFredholm ∧ (pencil K C R g s).index = 0) := by sorry

end Continuation

theorem strict_flux (J : E →L[ℂ] H) (D : H →L[ℂ] H) {d : E} {g : H}
    (hg : ∀ w, ⟪w, d⟫_ℂ = ⟪J w, g⟫_ℂ)
    (hd : D.range ≤ (J.range ⊓ D.range).topologicalClosure) :
    excess J D d < ‖d‖ ^ 2 ↔ adjoint D g ≠ 0 := by sorry

theorem relaxation_pole_location {K : H →L[ℂ] H} (hc : IsCompactOperator K)
    (hK : K.IsPositive) {s : ℂ} (hn : ¬ IsUnit (1 + s • K)) :
    ∃ t : ℝ, 0 < t ∧ s = -(t : ℂ)⁻¹ ∧ ∃ v : H, v ≠ 0 ∧ K v = (t : ℂ) • v := by sorry

omit [CompleteSpace F] in
theorem lift_bound (J : E →L[ℂ] H) (D : H →L[ℂ] H) (X : F →L[ℂ] H) {b : ℝ}
    (hb : (∀ v, ∃ d, J d = X v ∧ ‖d‖ ^ 2 ≤ b * ‖v‖ ^ 2) ∨
      ∃ l c : ℝ, UniformInertia D l ∧ c ^ 2 / l ≤ b ∧
        ∀ v, ‖X v‖ ^ 2 ≤ c ^ 2 * ‖v‖ ^ 2) :
    ∀ v, ∃ u, augmented J D u = X v ∧ energy (augmented J D) u ≤ b * ‖v‖ ^ 2 := by sorry

theorem coupled_pencil (T : E →L[ℂ] H) (W : H →L[ℂ] H) (X : F →L[ℂ] H)
    (hw : Function.Injective W) (hd : (W ∘L T).range.topologicalClosure = ⊤)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ v, ∃ u, T u = X v ∧ energy T u ≤ b * ‖v‖ ^ 2)
    {R : F →L[ℂ] F} (hc : IsCompactOperator R) (hR : R.IsPositive)
    {g : ℝ} (hg : 0 < g) :
    let K := compliance (W ∘L T)
    ∃ C : F →L[ℂ] H, ‖C‖ ^ 2 ≤ b ∧ ∀ s ∈ Complex.slitPlane,
      (∀ u v, ⟪u, pencil K C R g s v⟫_ℂ =
        g * (⟪u, v⟫_ℂ + ⟪W (X u), flux K s (W (X v))⟫_ℂ) + s ^ 2 * ⟪u, R v⟫_ℂ) ∧
      AnalyticAt ℂ (pencil K C R g) s ∧ (pencil K C R g s).IsFredholm ∧
      (pencil K C R g s).index = 0 ∧ ∀ᶠ z in 𝓝[≠] s, IsUnit (pencil K C R g z) := by sorry

omit [CompleteSpace F] in
theorem inertial_energy (T : E →L[ℂ] F) (J : E →L[ℂ] H) (D W : H →L[ℂ] H)
    (hw : Function.Injective W) (u : E) (hu : J u = 0)
    (hmin : ∀ w : E, T w = 0 → J w = 0 → ⟪w, u⟫_ℂ = 0)
    {μ : Measure ℝ} (hm : ScalarMeasure (relaxation (J.domRestrict T.ker) D W)
      (W (J (harmonic T u))) μ) :
    let a := energy T u + (stieltjes μ Set.univ).toReal
    IsFiniteMeasure (stieltjes μ) ∧ a ≤ ‖u‖ ^ 2 ∧
      (a < ‖u‖ ^ 2 ↔ ∃ w : E, T w = 0 ∧ J w ∈ D.range ∧ ⟪w, u⟫_ℂ ≠ 0) ∧
      (D = 0 → a = ‖u‖ ^ 2) := by sorry

end Sloshing.Master
end

/-! ## Modal -/

section
namespace Sloshing.Modal
open scoped RealInnerProductSpace Real
open MeasureTheory

structure Modes where
  rate : ℕ → ℝ
  mass : ℕ → ℝ
  positive : ∀ n, 0 < rate n
  ordered : Monotone rate
  nn : ∀ n, 0 ≤ mass n
  finiteMass : Summable mass
  excited : ∃ n, 0 < mass n

namespace Modes
variable (D : Modes)

def total := ∑' n, D.mass n

def weight (n : ℕ) := D.mass n / D.rate n

def compliance := ∑' n, D.weight n

def first : ℝ := by
  classical
  exact D.rate (Nat.find D.excited)

def Single := ∀ n, 0 < D.mass n → D.rate n = D.first

def higher (n : ℕ) := 0 < D.mass n ∧ D.first < D.rate n

def second : WithTop ℝ := by
  classical
  exact if h : ∃ n, D.higher n then ↑(D.rate (Nat.find h)) else ⊤

def part (a : ℝ) (n : ℕ) := if D.rate n = a then D.mass n else 0

def block (a : ℝ) := ∑' n, D.part a n

def fundamental := D.block D.first

theorem weighted :
    D.first * D.compliance ≤ D.total ∧ (D.first * D.compliance = D.total ↔ D.Single) := by sorry

theorem enclosure :
    D.fundamental ≤ D.first * D.compliance ∧
    (D.fundamental = D.first * D.compliance ↔ D.Single) := by sorry

theorem lower {b : ℝ} (hb : D.second = ↑b) :
    D.first * (b * D.compliance - D.total) / (b - D.first) ≤ D.fundamental ∧
    (D.first * (b * D.compliance - D.total) / (b - D.first) = D.fundamental ↔
      ∀ n, b < D.rate n → D.mass n = 0) := by sorry

end Modes
open Submodule
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Steklov (T : E →L[ℝ] H) where
  rate : ℕ → ℝ
  pos : ∀ n, 0 < rate n
  mono : Monotone rate
  basis : HilbertBasis ℕ ℝ H
  lift : ℕ → E
  boundary : ∀ n, T (lift n) = basis n
  weak : ∀ n v, ⟪lift n, v⟫ = rate n * ⟪basis n, T v⟫

variable {T : E →L[ℝ] H}

def TraceEigen (T : E →L[ℝ] H) (x : E) (a : ℝ) : Prop :=
  T x ≠ 0 ∧ ∃ u, T u = T x ∧ ∀ v, ⟪u, v⟫ = a * ⟪T x, T v⟫

namespace Steklov
variable (S : Steklov T)

def modalMass (x : E) (ρ : ℝ) (n : ℕ) := ρ * S.rate n * ⟪S.basis n, T x⟫ ^ 2

variable {x : E} {ρ : ℝ} (hx : T x ≠ 0) (hρ : 0 < ρ)
end Steklov
namespace Troesch

abbrev Point := ℝ × ℝ × ℝ

def wall (a x y z : ℝ) := (1 + a * z) ^ 2 - a ^ 2 * (x ^ 2 + y ^ 2)

def tank (a R : ℝ) : Set Point :=
  {p | p.2.2 < 0 ∧ 0 < 1 + a * p.2.2 ∧ 1 - a ^ 2 * R ^ 2 < wall a p.1 p.2.1 p.2.2}

def depth (a R r : ℝ) := (1 - √(1 - a ^ 2 * (R ^ 2 - r ^ 2))) / a

theorem convex {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hm : a * R ≤ 1) :
    Convex ℝ (tank a R) := by sorry

def phi (a u v x y z : ℝ) := (u * x + v * y) * (1 + a * z)

def dx (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) := deriv (fun s => f s y z) x

def dy (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) := deriv (fun s => f x s z) y

def dz (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) := deriv (fun s => f x y s) z

def laplace (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) :=
  dx (dx f) x y z + dy (dy f) x y z + dz (dz f) x y z

def flux (f g : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) :=
  dx f x y z * dx g x y z + dy f x y z * dy g x y z + dz f x y z * dz g x y z

theorem harmonic (a u v x y z : ℝ) : laplace (phi a u v) x y z = 0 := by sorry

theorem free (a u v x y : ℝ) :
    phi a u v x y 0 = u * x + v * y ∧ dz (phi a u v) x y 0 = a * phi a u v x y 0 := by sorry

theorem tangent (a u v x y z : ℝ) : flux (phi a u v) (wall a) x y z = 0 := by sorry

structure Green (T : E →L[ℝ] H) (X U : E) (a u v : ℝ) where
  top : Measure (ℝ × ℝ)
  side : Measure Point
  bulk : Measure Point
  surfaceTest : E → ℝ × ℝ → ℝ
  wallTest : E → Point → ℝ
  volumeTest : E → Point → ℝ
  trace : T U = T X
  integrable : ∀ w, Integrable (fun p => (u * p.1 + v * p.2) * surfaceTest w p) top
  pairing : ∀ w, ⟪T X, T w⟫ =
    ∫ p, (u * p.1 + v * p.2) * surfaceTest w p ∂top
  green : ∀ w, ⟪U, w⟫ =
    (∫ p, dz (phi a u v) p.1 p.2 0 * surfaceTest w p ∂top) +
    (∫ p, flux (phi a u v) (wall a) p.1 p.2.1 p.2.2 * wallTest w p ∂side) -
    (∫ p, laplace (phi a u v) p.1 p.2.1 p.2.2 * volumeTest w p ∂bulk)

structure OddFundamental (S : Steklov T) (X : E) (u v : ℝ) where
  Y : E
  eig : TraceEigen T Y (S.rate 0)
  half : Measure (ℝ × ℝ)
  nonzero : half ≠ 0
  g : ℝ × ℝ → ℝ
  pos : ∀ᵐ p ∂half, 0 < u * p.1 + v * p.2 ∧ 0 < g p
  integrable : Integrable (fun p => (u * p.1 + v * p.2) * g p) half
  reflection : ⟪T X, T Y⟫ = 2 * ∫ p, (u * p.1 + v * p.2) * g p ∂half

def moment (R : ℝ) :=
  (∫ θ in (0 : ℝ)..2 * π, Real.cos θ ^ 2) * ∫ r in (0 : ℝ)..R, r ^ 3

def vol (a R : ℝ) := 2 * π * ∫ r in (0 : ℝ)..R, r * depth a R r

theorem cone_volume {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (h : a * R = 1) :
    vol a R = π * R ^ 3 / 3 := by sorry

end Troesch
namespace Compartments
variable {A : Type*} [MeasurableSpace A]

def center (μ : Measure A) (f : A → ℝ) :=
  (∫ x, f x ∂μ) / μ.real Set.univ

def inertia (μ : Measure A) (f : A → ℝ) (b : ℝ) :=
  ∫ x, (f x - b) ^ 2 ∂μ

variable {μ : Measure A} [IsFiniteMeasure μ] {f : A → ℝ}
variable {J : Type*} [Fintype J] (m : J → Measure A)
    [∀ j, IsFiniteMeasure (m j)] [∀ j, NeZero (m j)]

def localSum (f : A → ℝ) := ∑ j, inertia (m j) f (center (m j) f)

theorem parallel_axis (hf : ∀ j, MemLp f 2 (m j)) (b : ℝ)
    {i j : J} {t : ℝ} (hl : ∀ᵐ x ∂m i, f x < t) (hr : ∀ᵐ x ∂m j, t < f x) :
    localSum m f = inertia (∑ k, m k) f b -
      (∑ k, (m k).real Set.univ * (center (m k) f - b) ^ 2) ∧
    localSum m f < inertia (∑ k, m k) f b := by sorry

def rect (w l : ℝ) := l * ∫ x in -(w / 2)..w / 2, x ^ 2

theorem strips (w l : ℝ) (N : ℕ) (hN : 0 < N) :
    rect (w / N) l = rect w l / (N : ℝ) ^ 3 ∧
    ∑ _ : Fin N, rect (w / N) l = rect w l / (N : ℝ) ^ 2 := by sorry

def halfArea (R : ℝ) := π * ∫ r in (0 : ℝ)..R, r

def rightFirst (R : ℝ) :=
  (∫ θ in -(π / 2)..π / 2, Real.cos θ) * ∫ r in (0 : ℝ)..R, r ^ 2

def leftFirst (R : ℝ) :=
  (∫ θ in π / 2..3 * π / 2, Real.cos θ) * ∫ r in (0 : ℝ)..R, r ^ 2

theorem bisected_disk {R : ℝ} (hr : 0 < R) :
    (Troesch.moment R - (halfArea R * (rightFirst R / halfArea R) ^ 2 +
      halfArea R * (leftFirst R / halfArea R) ^ 2)) / Troesch.moment R =
      1 - 64 / (9 * π ^ 2) := by sorry

theorem rounded_ratio :
    0.279485 < 1 - 64 / (9 * π ^ 2) ∧ 1 - 64 / (9 * π ^ 2) < 0.279495 := by sorry

end Compartments
namespace Model

abbrev Surface := lp (fun _ : ℕ => ℝ) 2

abbrev Energy := WithLp 2 (ℝ × Surface)

end Model
end Sloshing.Modal
end

/-! ## Thomson -/

section
namespace Sloshing.Thomson
open Real Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace InnerProductSpace InnerProduct Topology
section Levels
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def bounds (q : F → ℝ) (r : ℕ) : Set ℝ :=
  {b | ∃ U : Submodule ℝ F, FiniteDimensional ℝ U ∧ Module.finrank ℝ U = r ∧
      ∀ x ∈ Uᗮ, q x ≤ b * ‖x‖ ^ 2}

def Level (q : F → ℝ) (r : ℕ) (b : ℝ) : Prop := IsGLB (bounds q r) b

variable {p q : F → ℝ} {r : ℕ} {a b c d : ℝ}
end Levels
section Energy
variable {F V W G : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

def energy (T : V →L[ℝ] F) (x : F) : ℝ := ‖(T†) x‖ ^ 2

theorem primal {T : V →L[ℝ] F} {J : W →L[ℝ] F} {r : ℕ} {l s : ℝ}
    (hl : 0 < l) (hs : 0 < s) (ht : Level (energy T) r (1 / l))
    (hj : Level (energy J) r (1 / s))
    (lift : ∀ u, ∃ v, T v = J u ∧ ‖v‖ ^ 2 ≤ ‖u‖ ^ 2) : l ≤ s := by sorry

theorem complementary {T : V →L[ℝ] F} (D : V →ₗᵢ[ℝ] G) (Q : F → G)
    (weak : ∀ x v, ⟪Q x, D v⟫_ℝ = ⟪x, T v⟫_ℝ)
    {r : ℕ} {l m : ℝ} (hl : 0 < l) (ht : Level (energy T) r (1 / l))
    (hq : Level (fun x => ‖Q x‖ ^ 2) r m) : 0 < m ∧ 1 / m ≤ l := by sorry

end Energy
section Coefficients

def A0 (x : ℝ) : ℝ := (sinh x * cosh x - x) / (2 * sinh x ^ 2)

def A1 (x : ℝ) : ℝ :=
  if x = 0 then 1 else (sinh x * cosh x + x) / (2 * sinh x * cosh x)

def A2 (x : ℝ) : ℝ :=
  if x = 0 then 1 / 3 else (sinh x * cosh x - x) / (2 * sinh x ^ 3 * cosh x)

def weight (k h : ℝ) := tanh (k * h) / k

variable {x y k h : ℝ}

theorem A0_range (hx : 0 ≤ x) : 0 ≤ A0 x ∧ A0 x < 1 / 2 ∧ A0 x ≤ x / 2 := by sorry

theorem A1_range (hx : 0 ≤ x) : 1 / 2 < A1 x ∧ A1 x ≤ 1 := by sorry

theorem A2_range (hx : 0 ≤ x) : 0 < A2 x ∧ A2 x ≤ 1 / 3 := by sorry

end Coefficients
section Columns
open intervalIntegral
variable {k h ε : ℝ}

def beta (k h y : ℝ) := sinh (k * y) / sinh (k * h)

def dz (k h y : ℝ) := k * cosh (k * y) / sinh (k * h)

def dh (k h y : ℝ) := k * sinh (k * (h - y)) / sinh (k * h) ^ 2

def column (k h j p u : ℝ) :=
  ∫ y in (0 : ℝ)..h, j^2 * dz k h y ^ 2 + (beta k h y * u - dh k h y * p)^2

end Columns
section Enclosure
variable {k a b S ε h : ℝ}

def factor (S ε x : ℝ) := A1 x + (1 + ε) * S^2 * A2 x

def peak (k a b S ε : ℝ) := sSup (factor S ε '' Icc (k*a) (k*b))

def offset (k b ε : ℝ) := (1 + ε⁻¹) / k * A0 (k*b)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def Columns (μ : Measure X) (k a b S R e m q : ℝ) : Prop :=
  ∃ h j p u : X → ℝ,
    (∀ᵐ t ∂μ, 0 < h t ∧ h t ∈ Icc a b ∧ (p t)^2 ≤ S^2 * (j t)^2) ∧
    Integrable (fun t => j t ^ 2 / weight k (h t)) μ ∧
    Integrable (fun t => u t ^ 2) μ ∧
    Integrable (fun t => column k (h t) (j t) (p t) (u t)) μ ∧
    (∫ t, j t ^ 2 / weight k (h t) ∂μ) ≤ R * e ∧
    (∫ t, u t ^ 2 ∂μ) = m ∧
    (∫ t, column k (h t) (j t) (p t) (u t) ∂μ) = q

variable {F V W G : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

theorem allDepth {T : V →L[ℝ] F} {J : W →L[ℝ] F} (D : V →ₗᵢ[ℝ] G)
    (Q : F → G) (weak : ∀ x v, ⟪Q x, D v⟫_ℝ = ⟪x, T v⟫_ℝ)
    (data : ∀ x, Columns μ k a b S 1 (energy J x) (‖x‖^2) (‖Q x‖^2))
    (hk : 0 < k) (ha : 0 ≤ a) (hab : a ≤ b) (he : 0 < ε)
    {r : ℕ} {l s : ℝ} (_hl : 0 < l) (_hs : 0 < s)
    (ht : Level (energy T) r (1 / l)) (hj : Level (energy J) r (1 / s)) :
    1 / l ≤ peak k a b S ε / s + offset k b ε := by sorry

end Enclosure
section Subspaces
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [CompleteSpace F]
end Subspaces
section Cylinder
variable {k h : ℝ}

def separated (k h P M : ℝ) :=
  ∫ y in (0 : ℝ)..h, P * (cosh (k*y) / cosh (k*h))^2 +
    M * (k * sinh (k*y) / cosh (k*h))^2

end Cylinder
section Equality
variable {F V W G X : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [MeasurableSpace X]

theorem cylinder {μ : Measure X} {T : V →L[ℝ] F} {J : W →L[ℝ] F}
    (D : V →ₗᵢ[ℝ] G) (Q : F → G) (weak : ∀ x v, ⟪Q x, D v⟫_ℝ = ⟪x, T v⟫_ℝ)
    {k h l : ℝ} {r : ℕ} (hk : 0 < k) (hh : 0 < h) (hl : 0 < l)
    (data : ∀ x, Columns μ k h h 0 1 (energy J x) (‖x‖^2) (‖Q x‖^2))
    (ht : Level (energy T) r (1/l)) (hj : Level (energy J) r (1/(weight k h * k^2)))
    (L : Submodule ℝ F) (hL : r < Module.finrank ℝ L)
    (trials : ∀ x ∈ L, ∃ (v : V) (P : ℝ), T v = x ∧ P ≤ k^2 * ‖x‖^2 ∧
      ‖v‖^2 = separated k h P (‖x‖^2)) :
    l = k * tanh (k*h) := by sorry

end Equality
section Floor
variable {F : Type*} [NormedAddCommGroup F]

def Minimum (s : Set F) (N D : F → ℝ) (a : ℝ) : Prop :=
  IsGLB {b | ∃ x ∈ s, x ≠ 0 ∧ N x / D x = b} a

def mass (x : F) := ‖x‖^2

def potential (g ρ σ : ℝ) (G K : F → ℝ) (x : F) :=
  g * mass x + σ / ρ * (G x - K x)

variable {s t : Set F} {G K D N : F → ℝ} {g ρ σ μ w w₀ : ℝ}

theorem pinned {d : ℝ} (hst : s ⊆ t) (hd : Minimum t G mass d)
    (hm : Minimum s G mass μ) : d ≤ μ := by sorry

theorem floorBound (hg : 0 < g) (hr : 0 < ρ) (hs : 0 ≤ σ) (hm : 0 ≤ μ)
    (hd : ∀ x ≠ 0, 0 < D x) (hk : ∀ x ∈ s, K x ≤ 0)
    (base : Minimum univ (fun x => g * mass x) D w₀)
    (grad : Minimum s G mass μ) (cap : Minimum s (potential g ρ σ G K) D w) :
    w₀ * (1 + σ / (ρ * g) * μ) ≤ w := by sorry

theorem floorEquality (hg : 0 < g) (hr : 0 < ρ) (hs : 0 ≤ σ) (hm : 0 ≤ μ)
    (hd : ∀ x ≠ 0, 0 < D x) (hk : ∀ x ∈ s, K x ≤ 0)
    (base : Minimum univ (fun x => g * mass x) D w₀)
    (grad : Minimum s G mass μ) (cap : Minimum s (potential g ρ σ G K) D w)
    {x : F} (hx : x ∈ s) (hn : x ≠ 0) (he : K x = 0)
    (hb : g * mass x = w₀ * D x) (hu : G x = μ * mass x) :
    w = w₀ * (1 + σ / (ρ * g) * μ) := by sorry

theorem zeroTension (dense : Dense s) (cont : Continuous D) (hz : D 0 = 0)
    (hd : ∀ x ≠ 0, 0 < D x) (hk : ∀ x ∈ s, K x ≤ 0) (hG : ∀ x ∈ s, 0 ≤ G x)
    (hr : 0 < ρ) (base : Minimum univ (fun x => g * mass x) D w₀)
    {freq : ℝ → ℝ} (cap : ∀ σ, 0 < σ → Minimum s (potential g ρ σ G K) D (freq σ)) :
    Tendsto freq (𝓝[>] 0) (𝓝 w₀) := by sorry

end Floor
section Operators
variable {F V W G : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

def quotients (q : F → ℝ) (U : Submodule ℝ F) : Set ℝ :=
  {b | ∃ x ∈ Uᗮ, x ≠ 0 ∧ q x / ‖x‖^2 = b}

def suprema (q : F → ℝ) (r : ℕ) : Set ℝ :=
  {b | ∃ U : Submodule ℝ F, FiniteDimensional ℝ U ∧ Module.finrank ℝ U = r ∧
    IsLUB (quotients q U) b}

end Operators
section Weights
variable {x y h k B : ℝ}

theorem shallowWeight {δ : ℝ} (hδ : 0 < δ) (hh : 0 ≤ h) (hb : h ≤ δ*B) :
    h ≤ (1 + δ*B^2) * weight (√δ)⁻¹ h := by sorry

end Weights
section Shallow
variable {F V W : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

theorem horizontalComparison {J : W →L[ℝ] F} {I : V →L[ℝ] F} {c s t : ℝ} {r : ℕ}
    (_hs : 0 < s) (_ht : 0 < t) (hc : 0 < c) (hj : Level (energy J) r (1/s)) (hi : Level (energy I) r (1/t))
    (lift : ∀ u, ∃ v, I v = J u ∧ ‖v‖^2 ≤ c * ‖u‖^2) :
    1/s ≤ c * (1/t) := by sorry

def shallowConstant (B S m : ℝ) := B^2 + (2*S^2/3) * (1+B^2) + B*m

theorem shallow {δ B S m l s a : ℝ} (hδ : 0 < δ) (h₁ : δ ≤ 1) (hb : 0 ≤ B)
    (ha : 0 ≤ a) (hab : a ≤ δ*B) (hm : 0 < m) (hl : 0 < l)
    (_hs : 0 < s) (upper : l ≤ δ*m) (compare : 1/s ≤ (1 + δ*B^2) * (1/(δ*m)))
    (lower : 1/l ≤ peak (√δ)⁻¹ a (δ*B) (δ*S) 1 / s + offset (√δ)⁻¹ (δ*B) 1) :
    1 - shallowConstant B S m * δ ≤ l / (δ*m) ∧ l / (δ*m) ≤ 1 := by sorry

end Shallow
section Sector
variable {F G : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

theorem sectorLift (Q : F →ₗ[ℝ] G) {δ α C B L : ℝ}
    (hδ : 0 < δ) (ha : 0 < α) (hc : 0 ≤ C) (hb : 0 ≤ B) (hl : 0 ≤ L)
    (parts : ∀ x, ∃ f e : ℝ → ℝ, IntervalIntegrable f volume 0 δ ∧
      IntervalIntegrable (fun t => f t ^ 2) volume 0 δ ∧
      (∫ t in (0:ℝ)..δ, f t ^ 2) ≤ L * ‖x‖^2 ∧
      AEStronglyMeasurable e (volume.restrict (Ioc 0 δ)) ∧
      (∀ᵐ d ∂volume.restrict (Ioc 0 δ),
        0 ≤ e d ∧ e d ≤ C * d^(α-2) * (∫ t in (0:ℝ)..d, f t)^2) ∧
      (IntegrableOn e (Ioc 0 δ) → ‖Q x‖^2 ≤ B * ‖x‖^2 + ∫ d in Ioc 0 δ, e d)) :
    ∃ A : F →L[ℝ] F, A.IsPositive ∧ IsSelfAdjoint A ∧
      ∀ x, ⟪A x, x⟫_ℝ = ‖Q x‖^2 := by sorry

end Sector
section Examples
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [Nontrivial F]
end Examples
section ShorelineValues

theorem shoreline :
    Tendsto A0 (𝓝[>] 0) (𝓝 0) ∧ Tendsto A1 (𝓝[>] 0) (𝓝 1) ∧
      Tendsto A2 (𝓝[>] 0) (𝓝 (1/3)) := by sorry

end ShorelineValues
section Hardy
variable {α δ r x : ℝ} {f : ℝ → ℝ}

def primitive (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, f t

theorem weightedHardy (hδ : 0 < δ) (ha : 0 < α) (ha' : α < 1)
    (hf : IntervalIntegrable f volume 0 δ)
    (hs : IntervalIntegrable (fun t => f t ^ 2) volume 0 δ) :
    IntervalIntegrable (fun d : ℝ => d^(α-2) * primitive f d ^ 2) volume 0 δ ∧
    (∫ d in (0:ℝ)..δ, d^(α-2) * primitive f d ^ 2) ≤
      4 / (1-α)^2 * (∫ d in (0:ℝ)..δ, d^α * f d ^ 2) := by sorry

end Hardy

theorem hardyCollar {δ α : ℝ} {f : ℝ → ℝ} (hδ : 0 < δ) (ha : 1/2 ≤ α) (ha' : α < 1)
    (hf : IntervalIntegrable f volume 0 δ)
    (hs : IntervalIntegrable (fun t => f t ^ 2) volume 0 δ) :
    (∫ d in (0:ℝ)..δ, d^(α-2) * primitive f d ^ 2) ≤
      4 / (1-α)^2 * (∫ d in (0:ℝ)..δ, d^α * f d ^ 2) ∧
    4 / (1-α)^2 * (∫ d in (0:ℝ)..δ, d^α * f d ^ 2) ≤
      4 / (1-α)^2 * δ^α * (∫ d in (0:ℝ)..δ, f d ^ 2) := by sorry

section Containers
variable {F V W Z : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

theorem overhang {I : V →L[ℝ] F} {T : W →L[ℝ] F} {O : Z →L[ℝ] F}
    {r : ℕ} {i l o : ℝ} (hi : 0 < i) (hl : 0 < l) (ho : 0 < o)
    (inn : Level (energy I) r (1/i)) (mid : Level (energy T) r (1/l))
    (out : Level (energy O) r (1/o))
    (resI : ∀ u, ∃ v, I v = T u ∧ ‖v‖^2 ≤ ‖u‖^2)
    (resT : ∀ u, ∃ v, T v = O u ∧ ‖v‖^2 ≤ ‖u‖^2) :
    i ≤ l ∧ l ≤ o ∧ ∀ b, 1/i ≤ b → 1/l ≤ b := by sorry

end Containers
end Sloshing.Thomson
end

/-! ## Damping -/

section
open MeasureTheory Set Filter Topology
namespace Sloshing

def modePencil (μ : Measure ℝ) (a : ℝ) (s : ℂ) : ℂ :=
  s ^ 2 + a + ∫ t : ℝ, s / (s + t) ∂μ

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ} {s : ℂ}

theorem oscillatory_master (hi : s.im ≠ 0)
    (h : modePencil μ a s = 0)
    {κ α ζ : ℝ} (hm : μ.real univ = (κ - 1) * a)
    (hα : α = a / ‖s‖ ^ 2) (hζ : ζ = -s.re / ‖s‖) :
    α ≤ 1 ∧ 4 * α * ζ ^ 2 ≤ (1 - α) * (κ * α - 1) := by sorry

theorem damping_ceiling (hp : ∀ᵐ t ∂μ, 0 ≤ t)
    (ha : 0 < a) (hi : s.im ≠ 0) (h : modePencil μ a s = 0)
    {κ K : ℝ} (hm : μ.real univ = (κ - 1) * a) (hK : κ ≤ K) :
    0 ≤ -s.re / ‖s‖ ∧ -s.re / ‖s‖ ≤ (Real.sqrt κ - 1) / 2 ∧
    (Real.sqrt κ - 1) / 2 ≤ (Real.sqrt K - 1) / 2 ∧
    a ≤ ‖s‖ ^ 2 ∧
    (s.re < 0 → a < ‖s‖ ^ 2 ∧ ‖s‖ ^ 2 < κ * a) ∧
    (K < 9 → (Real.sqrt K - 1) / 2 < 1) := by sorry

end Sloshing
end

/-! ## Signature -/

section
open MeasureTheory Set Filter Topology
namespace Sloshing

def realPencil (μ : Measure ℝ) (a s : ℝ) : ℝ :=
  s ^ 2 + a + ∫ t, s / (s + t) ∂μ

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {a u d : ℝ}

theorem signature_bound (hu : 0 < u) (hd : 0 < d) (hg : ∀ᵐ t ∂μ, d ≤ |t - u|)
    (h : realPencil μ a (-u) = 0) :
    2 * a - μ.real univ / 4 ≤ u * deriv (realPencil μ a) (-u) := by sorry

theorem positive_signature (hu : 0 < u) (hd : 0 < d)
    (hg : ∀ᵐ t ∂μ, d ≤ |t - u|) (h : realPencil μ a (-u) = 0)
    (hm : μ.real univ < 8 * a) :
    0 < deriv (realPencil μ a) (-u) := by sorry

end Sloshing
end

/-! ## OperatorBarrier -/

section
open MeasureTheory Set Filter Topology
namespace Sloshing
namespace OperatorBarrier
open Master ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {K : H →L[ℂ] H} {C : F →L[ℂ] H} {R : F →L[ℂ] F}
    {g : ℝ} {s : ℂ} {v : F}

theorem operator_moments (hk : K.IsPositive) (hg : 0 < g)
    (hi : s.im ≠ 0) (hv : v ≠ 0) {d : ℝ} (hd : 0 < d) (hdv : ⟪v, R v⟫_ℂ = d)
    (hroot : pencil K C R g s v = 0) :
    let α := g * ‖v‖ ^ 2 / (‖s‖ ^ 2 * d)
    let κ := 1 + g * ‖C v‖ ^ 2 / (g * ‖v‖ ^ 2)
    s.re ≤ 0 ∧ α ≤ 1 ∧ 4 * α * (-s.re/‖s‖)^2 ≤ (1-α)*(κ*α-1) := by sorry

theorem spectrum_barrier (hk : K.IsPositive) (hg : 0 < g)
    (hc : IsCompactOperator R) {L κ : ℝ} (_hl : 0 < L)
    (hR : ∀ v ≠ 0, ∃ d : ℝ, 0 < d ∧ ⟪v, R v⟫_ℂ = d ∧ L * d ≤ g * ‖v‖^2)
    (hC : ∀ v, ‖C v‖ ^ 2 ≤ (κ - 1) * ‖v‖ ^ 2)
    (hs : s ∈ Complex.slitPlane) (hn : ¬ IsUnit (pencil K C R g s)) :
    s.im ≠ 0 ∧ s.re ≤ 0 ∧ Real.sqrt L ≤ ‖s‖ ∧
    -s.re / ‖s‖ ≤ (Real.sqrt κ - 1) / 2 ∧
    (s.re < 0 → L < ‖s‖ ^ 2 ∧ ∃ v ≠ 0, ∃ d : ℝ, 0 < d ∧ ⟪v, R v⟫_ℂ = d ∧
      ‖s‖ ^ 2 * d < g * (‖v‖ ^ 2 + ‖C v‖ ^ 2)) := by sorry

theorem signature_estimate {u : ℝ} (_hu : 0 < u)
    (hk : K.IsPositive) (hR : R.IsPositive) (hg : 0 < g)
    (hr : IsUnit (1 + (↑(-u) : ℂ) • K))
    (hker : pencil K C R g (-u) v = 0) :
    g * (2 * ‖v‖ ^ 2 - ‖C v‖ ^ 2 / 4) ≤
      u * (⟪v, deriv (pencil K C R g) (↑(-u) : ℂ) v⟫_ℂ).re := by sorry

theorem no_overdamping {u : ℝ} (hu : 0 < u) (hk : K.IsPositive)
    (hR : R.IsPositive) (hg : 0 < g) (hr : IsUnit (1 + (↑(-u) : ℂ) • K))
    {κ : ℝ} (hκ : κ < 9) (hC : ‖C‖ ^ 2 ≤ κ - 1)
    (hv : v ≠ 0) (hker : pencil K C R g (↑(-u) : ℂ) v = 0) :
    0 < (⟪v, deriv (pencil K C R g) (↑(-u) : ℂ) v⟫_ℂ).re ∧
    ∀ w, pencil K C R g (↑(-u) : ℂ) w +
      deriv (pencil K C R g) (↑(-u) : ℂ) v ≠ 0 := by sorry

end OperatorBarrier
end Sloshing
end

/-! ## Geometry -/

section
open MeasureTheory Set Filter Topology
namespace Sloshing
open scoped InnerProductSpace

theorem top_layer {d lam U R N : ℝ} (hd : 0 < d) (hl : 0 < lam) (hr : 0 < R)
    (hlow : lam * N ≤ R)
    (htrial : ∀ r : ℝ, 0 < r → r < d →
      ∃ interior wall : ℝ, interior ≤ R ∧ wall ≤ 0 ∧ U ≤ interior + N / r + wall) :
    U ≤ R + N / d ∧ U / R ≤ 1 + 1 / (d * lam) ∧
      (1 / (8 * lam) < d → U / R < 9) := by sorry

theorem tightened_spread {ι : Type*} [Nonempty ι] {U R P : ι → ℝ}
    (hr : ∀ i, 0 < R i) {K b : ℝ} (hk : 1 < K) (hb : 0 < b)
    (hU : ∀ i, U i ≤ K * R i)
    (hp : ∀ i, P i - R i ≤ (U i - R i) / (1 + b)) :
    sSup (Set.range fun i => P i / R i) < K := by sorry

section Schur
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [AddCommGroup H] [Module ℂ H]

def InverseJump (V : Submodule ℂ E) (J : E →ₗ[ℂ] H) (g : H → ℂ) (j : H) : Prop :=
  ∃ δ ∈ V, J δ = j ∧ ∀ w ∈ V, ⟪w, δ⟫_ℂ = g (J w)

theorem rigid_schur (V : Submodule ℂ E) (J : E →ₗ[ℂ] H)
    (g : H → ℂ) (U R : E) {ρ : ℝ} (hρ : 0 < ρ) (hd : R - U ∈ V)
    (hr : ∀ w ∈ V, ⟪w, R⟫_ℂ = 0)
    (hg : ∀ w ∈ V, g (J w) = -⟪w, U⟫_ℂ)
    (hs : ∀ j, ∃ w ∈ V, J w = j) :
    InverseJump V J g (J (R-U)) ∧
    ρ * ‖U‖^2 - ρ * ‖R‖^2 = ρ * (g (J (R-U))).re ∧
    0 ≤ ρ * ‖U‖^2 - ρ * ‖R‖^2 ∧
    (ρ * ‖U‖^2 - ρ * ‖R‖^2 = 0 ↔ g = 0) := by sorry

end Schur
end Sloshing
end

/-! ## Disk -/

section
namespace Sloshing.Disk
open Set

def poly {R : Type*} [CommRing R] (b κ τ s : R) : R :=
  s ^ 3 + τ * s ^ 2 + κ * b * s + τ * b

def delta (b κ τ : ℝ) : ℝ := (⟨1, τ, κ * b, τ * b⟩ : Cubic ℝ).discr

def middle (b κ : ℝ) := b ^ 2 * (κ ^ 2 + 18 * κ - 27)

def spreadDisc (b κ : ℝ) := b ^ 4 * (κ - 9) ^ 3 * (κ - 1)

theorem second_discriminant (b κ : ℝ) :
    discrim (-4 * b) (middle b κ) (-4 * (κ * b) ^ 3) = spreadDisc b κ := by sorry

variable {b κ τ : ℝ}

def Three (f : ℝ → ℝ) : Prop :=
  ∃ x y z : ℝ, x < y ∧ y < z ∧ z < 0 ∧ f x = 0 ∧ f y = 0 ∧ f z = 0

def quotient (b κ τ r x : ℝ) := x ^ 2 + (τ + r) * x + (κ * b + r * (τ + r))

theorem triple_root (hb : 0 < b) (s : ℝ) :
    poly b 9 (3 * √(3 * b)) s = (s + √(3 * b)) ^ 3 := by sorry

def lowSq (b κ : ℝ) := (middle b κ - √(spreadDisc b κ)) / (8 * b)

def highSq (b κ : ℝ) := (middle b κ + √(spreadDisc b κ)) / (8 * b)

def low (b κ C : ℝ) := C * √(lowSq b κ)

def high (b κ C : ℝ) := C * √(highSq b κ)

open Real (tanh cosh sinh artanh)

def depth (k H κ : ℝ) := artanh (tanh (k * H) / κ) / k

structure Mode where
  k : ℝ
  H : ℝ
  d : ℝ
  g : ℝ
  hk : 0 < k
  hd : 0 < d
  hH : d < H
  hg : 0 < g

namespace Mode
variable (m : Mode)

def a := m.k * m.d

def l := m.k * (m.H - m.d)

def rigid := m.k * tanh m.a

def free := m.k * tanh (m.k * m.H)

def C := (tanh m.a + cosh m.l / sinh m.l) / m.k

def ratio := tanh (m.k * m.H) / tanh m.a

def freqSq := m.g * m.rigid

end Mode

def ch (k z : ℝ) : ℂ := cosh (k * z)

def sh (k z : ℝ) : ℂ := sinh (k * z)

def Flow (k L : ℝ) (u v : ℝ → ℂ) : Prop :=
  ∀ z ∈ Icc 0 L, HasDerivWithinAt u (k * v z) (Icc 0 L) z ∧
    HasDerivWithinAt v (k * u z) (Icc 0 L) z

def wave (k : ℝ) (A B : ℂ) (z : ℝ) := A * ch k z + B * sh k z

namespace Mode
variable (m : Mode)

def Boundary (γ : ℝ) (s F N : ℂ) : Prop :=
  ∃ A B P D : ℂ,
    (∃ u v : ℝ → ℂ, Flow m.k m.d u v ∧ u 0 = A ∧ v 0 = B ∧ u m.d = F ∧ m.k * v m.d = N) ∧
    (∃ u v : ℝ → ℂ, Flow m.k (m.H - m.d) u v ∧ u 0 = D ∧ v 0 = 0 ∧
      u (m.H - m.d) = P ∧ v (m.H - m.d) = B) ∧
    (γ : ℂ) * m.k * B = s * (A - P)

def Matching (γ : ℝ) (s F N : ℂ) : Prop :=
  ∃ A B D : ℂ, F = wave m.k A B m.d ∧ N = m.k * wave m.k B A m.d ∧
    B = D * sh m.k (m.H - m.d) ∧
    (γ : ℂ) * m.k * B = s * (A - D * ch m.k (m.H - m.d))

def lambda (γ : ℝ) (s : ℂ) : ℂ :=
  m.rigid + (1 / ch m.k m.d ^ 2) * s / (γ + m.C * s)

def p (γ : ℝ) (s : ℂ) := poly (m.freqSq : ℂ) m.ratio (↑(γ / m.C)) s

def Surface (γ : ℝ) (s F : ℂ) : Prop :=
  ∃ N : ℂ, m.Boundary γ s F N ∧ s ^ 2 * F + m.g * N = 0

theorem modal_iff (γ : ℝ) (s : ℂ) :
    (∃ F : ℂ, F ≠ 0 ∧ m.Surface γ s F) ↔ m.p γ s = 0 := by sorry

end Mode
open scoped InnerProductSpace

structure Cylinder (ι : Type*) where
  k : ι → ℝ
  H : ℝ
  d : ℝ
  g : ℝ
  hk : ∀ i, 0 < k i
  hd : 0 < d
  hH : d < H
  hg : 0 < g

namespace Cylinder
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (c : Cylinder ι) (e : HilbertBasis ι ℂ E)

def mode (i : ι) : Mode := ⟨c.k i, c.H, c.d, c.g, c.hk i, c.hd, c.hH, c.hg⟩

def Horizontal (u w : E) : Prop :=
  ∀ i, ⟪e i, w⟫_ℂ = (c.k i : ℂ) ^ 2 * ⟪e i, u⟫_ℂ

def Harmonic (L : ℝ) (u v : ℝ → E) : Prop :=
  ∀ z ∈ Icc 0 L, HasDerivWithinAt u (v z) (Icc 0 L) z ∧
    ∃ w, HasDerivWithinAt v w (Icc 0 L) z ∧ c.Horizontal e (u z) w

def Problem (γ : ℝ) (s : ℂ) (F : E) : Prop :=
  ∃ u v p w : ℝ → E, c.Harmonic e c.d u v ∧ c.Harmonic e (c.H - c.d) p w ∧
    w 0 = 0 ∧ v 0 = w (c.H - c.d) ∧
    (γ : ℂ) • v 0 = s • (u 0 - p (c.H - c.d)) ∧
    u c.d = F ∧ (s ^ 2) • F + (c.g : ℂ) • v c.d = 0

theorem spectrum_iff (γ : ℝ) (s : ℂ) :
    (∃ F : E, F ≠ 0 ∧ c.Problem e γ s F) ↔ ∃ i, (c.mode i).p γ s = 0 := by sorry

end Cylinder
namespace Mode
variable (m : Mode)

theorem below {γ : ℝ} (hg : 0 < γ) (h : m.ratio < 9) :
    ∃ r ∈ Ioo (-(γ / m.C)) 0,
      (∀ x : ℝ, (∃ F : ℂ, F ≠ 0 ∧ m.Surface γ x F) ↔ x = r) ∧
      0 < deriv (fun x => poly m.freqSq m.ratio (γ / m.C) x / (x + γ / m.C)) r := by sorry

theorem critical (h : m.ratio = 9) (s : ℂ) :
    m.p (m.C * (3 * √(3 * m.freqSq))) s = (s + ↑(√(3 * m.freqSq))) ^ 3 := by sorry

theorem interval (h : 9 < m.ratio) :
    0 < low m.freqSq m.ratio m.C ∧
    low m.freqSq m.ratio m.C < high m.freqSq m.ratio m.C ∧
    ∀ γ : ℝ, 0 < γ → (Three (poly m.freqSq m.ratio (γ / m.C)) ↔
      γ ∈ Ioo (low m.freqSq m.ratio m.C) (high m.freqSq m.ratio m.C)) := by sorry

theorem middle_signature {γ : ℝ} (h : 9 < m.ratio)
    (hi : γ ∈ Ioo (low m.freqSq m.ratio m.C) (high m.freqSq m.ratio m.C)) :
    ∃ x y z : ℝ, -(γ / m.C) < x ∧ x < y ∧ y < z ∧ z < 0 ∧
      (∀ s, poly m.freqSq m.ratio (γ / m.C) s = (s - x) * (s - y) * (s - z)) ∧
      deriv (fun s => poly m.freqSq m.ratio (γ / m.C) s / (s + γ / m.C)) y < 0 := by sorry

end Mode
namespace Cylinder
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (c : Cylinder ι) (e : HilbertBasis ι ℂ E)

def Overdamped (i : ι) (γ : ℝ) : Prop :=
  ∃ x y z : ℝ, x < y ∧ y < z ∧ z < 0 ∧
    c.Problem e γ x (e i) ∧ c.Problem e γ y (e i) ∧ c.Problem e γ z (e i)

theorem sharpness (i : ι) (h9 : 9 < κ) :
    ∃ c' : Cylinder ι, c'.k = c.k ∧ c'.H = c.H ∧ c'.g = c.g ∧
      (c'.mode i).ratio = κ ∧
      ∃ l u : ℝ, 0 < l ∧ l < u ∧
        ∀ γ : ℝ, 0 < γ → (c'.Overdamped e i γ ↔ γ ∈ Ioo l u) := by sorry

end Cylinder
open scoped lp
end Sloshing.Disk
end

/-! ## Radial -/

section
open MeasureTheory Set Filter Topology
namespace Sloshing
namespace Radial
open Real (sinh cosh tanh)

theorem ratio_strictAnti {d H : ℝ} (hd : 0 < d) (hh : d < H) :
    StrictAntiOn (fun k => tanh (k * H) / tanh (k * d)) (Ioi 0) := by sorry

theorem annular_comparison {ι : Type*} {d H k₁ U R : ℝ}
    (hd : 0 < d) (hh : d < H) (hk : 0 < k₁)
    (k w : ι → ℝ) (hf : ∀ i, k₁ ≤ k i) (hw : ∀ i, 0 ≤ w i)
    (hU : HasSum (fun i => k i * tanh (k i * H) * w i) U)
    {L : ℝ} (hL : HasSum (fun i => k i * tanh (k i * d) * w i) L)
    (hR : L ≤ R) :
    U ≤ tanh (k₁ * H) / tanh (k₁ * d) * R := by sorry

theorem compliance_strictAnti {d H : ℝ} (hd : 0 < d) (hh : d < H) :
    StrictAntiOn (fun k => (tanh (k*d) + cosh (k*(H-d)) / sinh (k*(H-d))) / k)
      (Ioi 0) := by sorry

theorem second_relaxation {ι J : Type*} {C₁ γ lam₂ : ℝ}
    (_hC : 0 < C₁) (hg : 0 < γ) (C : ι → ℝ) (hc : ∀ i, 0 < C i ∧ C i ≤ C₁)
    (w : J → ι → ℝ) (hw : ∀ j i, 0 ≤ w j i)
    (N Q : J → ℝ) (hn : ∀ j, HasSum (w j) (N j))
    (he : ∀ j, ∃ b ≤ Q j, HasSum (fun i => w j i / C i) b)
    (hmin : ∀ l : ℝ, (∀ j, l * N j ≤ Q j) → l ≤ lam₂) :
    γ / C₁ ≤ γ * lam₂ := by sorry

theorem first_relaxation {r E N : ℝ → ℝ} {C c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 ≤ r e ∧ r e * N e ≤ E e ∧
      E e ≤ C * e ∧ c ≤ N e) :
    Tendsto r (𝓝[>] 0) (𝓝 0) := by sorry

end Radial
end Sloshing
end

/-! ## Aperture -/

section
open MeasureTheory Set Filter Topology
namespace Sloshing
namespace Aperture
open scoped InnerProductSpace ComplexOrder CStarAlgebra
open ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} {l : Filter ι} {D : ι → H →L[ℂ] H} {K : H →L[ℂ] H}

theorem dominated_norm_limit (hc : IsCompactOperator K)
    (hd : ∀ᶠ i in l, 0 ≤ D i ∧ D i ≤ K)
    (hs : ∀ x, Tendsto (fun i => D i x) l (𝓝 (K x))) :
    Tendsto D l (𝓝 K) := by sorry

section Jump
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def compliance (J : E →L[ℂ] H) (V : Submodule ℂ E) [V.HasOrthogonalProjection] :
    H →L[ℂ] H := J ∘L V.starProjection ∘L adjoint J

theorem compression_limit (J : E →L[ℂ] H) (hc : IsCompactOperator (J ∘L adjoint J))
    (V : ι → Submodule ℂ E) [∀ i, (V i).HasOrthogonalProjection]
    (hd : ∀ y : E, ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∃ z ∈ V i, dist y z < ε) :
    Tendsto (fun i => compliance J (V i)) l (𝓝 (J ∘L adjoint J)) := by sorry

end Jump

theorem response_bound {A B : H →L[ℂ] H} {s : ℂ} {b : ℝ} (hb : b < 1)
    (ha : ‖s‖ * ‖A‖ ≤ b) (hc : ‖s‖ * ‖B‖ ≤ b) :
    ‖A * Ring.inverse (1 + s • A) - B * Ring.inverse (1 + s • B)‖ ≤
      (1 / (1-b)) ^ 2 * ‖A-B‖ := by sorry

end Aperture
end Sloshing
end

/-! ## Persistence -/

section
open MeasureTheory Set Filter Topology
namespace Sloshing
namespace Persistence

structure LocalFamily (f : ℝ → ℝ → ℝ) (r : ℝ) : Prop where
  values : ∀ᶠ x in 𝓝 r, ContinuousAt (fun e => f e x) 0
  slopes : ContinuousAt (fun p : ℝ × ℝ => deriv (f p.1) p.2) (0, r)

variable {f : ℝ → ℝ → ℝ} {r : ℝ}

theorem three {x y z τ : ℝ} (hx : -τ < x) (hxy : x < y) (hyz : y < z) (hz : z < 0)
    {A B C : ℝ → ℝ → ℝ}
    (ha : LocalFamily A x) (hb : LocalFamily B y) (hc : LocalFamily C z)
    (hA : A 0 x = 0) (hB : B 0 y = 0) (hC : C 0 z = 0)
    (da : 0 < deriv (A 0) x) (db : deriv (B 0) y < 0) (dc : 0 < deriv (C 0) z)
    {small : ℝ → ℝ} (hs : Tendsto small (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∃ a b c : ℝ, -τ < a ∧ a < b ∧ b < c ∧ c < -small e ∧
      c < 0 ∧ A e a = 0 ∧ B e b = 0 ∧ C e c = 0 ∧
      0 < deriv (A e) a ∧ deriv (B e) b < 0 ∧ 0 < deriv (C e) c := by sorry

end Persistence
end Sloshing
end

/-! ## Connected -/

section
open MeasureTheory Set Filter Topology
namespace Sloshing
namespace Connected
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def test (T : ℝ → E →L[ℂ] E) (v : E) (t : ℝ) : ℝ := (⟪v, T t v⟫_ℂ).re

def Negative (T : ℝ → E →L[ℂ] E) (S : Set ℝ) : Prop :=
  ∃ x ∈ S, x < 0 ∧ ∃ v ≠ 0, T x v = 0 ∧ deriv (test T v) x < 0

structure Reduction (T : ℝ → E →L[ℂ] E) (f : ℝ → ℝ) (x : ℝ) where
  u : ℝ → E
  e : E
  pos : 0 < (⟪u x, e⟫_ℂ).re
  vector : DifferentiableAt ℝ u x
  op : DifferentiableAt ℝ (fun t => T t (u x)) x
  symm : ∀ᶠ t in 𝓝 x, (T t).toLinearMap.IsSymmetric
  eqn : ∀ᶠ t in 𝓝 x, T t (u t) = (f t : ℂ) • e

def Tests (T : ℝ → E →L[ℂ] E) (S : Set ℝ) (K : ℝ) : Prop :=
  ∀ u > 0, -u ∈ S → ∀ v ≠ 0, T (-u) v = 0 →
    ∃ (a c d : ℝ) (μ : Measure ℝ), IsFiniteMeasure μ ∧ 0 < a ∧ 0 < c ∧ 0 < d ∧
      (∀ᵐ t ∂μ, d ≤ |t-u|) ∧ μ.real univ ≤ (K - 1) * a ∧
      (∀ᶠ x in 𝓝 (-u), test T v x = c * realPencil μ a x)

structure Class (X E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  spread : X → ℝ
  operator : X → ℝ → ℝ → E →L[ℂ] E
  regular : X → ℝ → Set ℝ

variable {X : Type*} (C : Class X E)

def spreads : Set ℝ :=
  {k | ∃ j : X, C.spread j = k ∧ ∃ γ > 0, Negative (C.operator j γ) (C.regular j γ)}

def diskTest (m : Disk.Mode) (γ s : ℝ) : ℝ :=
  Disk.poly m.freqSq m.ratio (γ / m.C) s / (s + γ / m.C)

structure Approximation (m : Disk.Mode) (γ r : ℝ) where
  index : ℝ → X
  scalar : ℝ → ℝ → ℝ
  limit_eq : scalar 0 =ᶠ[𝓝 r] diskTest m γ
  convergence : Persistence.LocalFamily scalar r
  bound : ∀ᶠ e in 𝓝[>] (0 : ℝ), C.spread (index e) ≤ m.ratio
  offSpectrum : ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 r,
    p.2 ∈ C.regular (index p.1) γ ∧
    Nonempty (Reduction (C.operator (index p.1) γ) (scalar p.1) p.2)

def Realizes (k H g : ℝ) : Prop :=
  ∀ m : Disk.Mode, m.k = k → m.H = H → m.g = g → 9 < m.ratio →
    ∀ γ > 0, ∀ r ∈ Ioo (-(γ/m.C)) 0, diskTest m γ r = 0 →
      deriv (diskTest m γ) r < 0 → Nonempty (Approximation C m γ r)

theorem sharp_infimum {k H g : ℝ} (hk : 0 < k) (hh : 0 < H) (hg : 0 < g)
    (ht : ∀ j γ, 0 < γ → Tests (C.operator j γ) (C.regular j γ) (C.spread j))
    (hm : Realizes C k H g) :
    (spreads C).Nonempty ∧ IsGLB (spreads C) 9 ∧ sInf (spreads C) = 9 := by sorry

end Connected
end Sloshing
end

/-! ## Vehicle -/

section
namespace Sloshing.Vehicle
open Filter Topology Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

abbrev Square (ι : Type) := Matrix ι ι ℝ

def mass (A : Square ι) (B : Matrix (Fin N) ι ℝ) : Square (ι ⊕ Fin N) :=
  fromBlocks (A + Bᵀ * B) Bᵀ B 1

def stiffness (R : Square ι) (a : Fin N → ℝ) : Square (ι ⊕ Fin N) :=
  fromBlocks R 0 0 (diagonal a)

def Modes (A R : Square ι) (B : Matrix (Fin N) ι ℝ) (a : Fin N → ℝ)
    (w : ι → ℝ) (y : Fin N → ℝ) : Prop :=
  ∃ V : Square (ι ⊕ Fin N), mass A B = Vᵀ * V ∧
    stiffness R a = Vᵀ * diagonal (Sum.elim w y) * V

variable {A R : Square ι} {B : Matrix (Fin N) ι ℝ}
  {a y : Fin N → ℝ} {w : ι → ℝ}

def rows (b : ℕ → ι → ℝ) (n : ℕ) : Matrix (Fin n) ι ℝ :=
  Matrix.of fun i j => b i j

def cut (u : ℕ → ℝ) (n : ℕ) : Fin n → ℝ := fun i => u i

structure Sections (A R : Square ι) (b : ℕ → ι → ℝ) (x z : ℕ → ℝ)
    (W : ℕ → ι → ℝ) (Z : ℕ → ℕ → ℝ) (w : ι → ℝ) : Prop where
  pos : ∀ i, 0 < x i
  mono : Monotone x
  unbounded : Tendsto x atTop atTop
  inertia : A.det ≠ 0
  gram : ∀ i j, Summable (fun k => b k i * b k j)
  modes : ∀ n, Modes A R (rows b n) (cut x n) (W n) (cut (Z n) n)
  order : ∀ n, Monotone (cut (Z n) n)
  before : ∀ n j i, W n j ≤ cut (Z n) n i
  nonneg : ∀ n j, 0 ≤ W n j
  headLimit : ∀ j, Tendsto (fun n => W n j) atTop (𝓝 (w j))
  limit : ∀ i, Tendsto (fun n => Z n i) atTop (𝓝 (z i))

variable {b : ℕ → ι → ℝ} {x z : ℕ → ℝ} {W : ℕ → ι → ℝ} {Z : ℕ → ℕ → ℝ}

structure Moments (A D H : Square ι) (b : ℕ → ι → ℝ) (x : ℕ → ℝ) : Prop where
  total : ∀ i j, HasSum (fun k => b k i * b k j) (D i j - A i j)
  surface : ∀ i j, HasSum (fun k => (x k)⁻¹ * (b k i * b k j)) (H i j)

variable {D H : Square ι}

abbrev Three := Fin 3

abbrev Six := Three ⊕ Three

theorem law42 {dry zhuk impulse surface : Square Three} {ρ g : ℝ} (_hg : 0 < g)
    {coupling : ℕ → Three → ℝ}
    (h : Sections (dry + impulse) 0 coupling x z 0 Z 0)
    (m : Moments (dry + impulse) (dry + zhuk) ((ρ / g) • surface) coupling x)
    (hp : 0 < (dry + zhuk).det / (dry + impulse).det) :
    (∀ i, x i ≤ z i) ∧
    HasProd (fun i => z i / x i) ((dry + zhuk).det / (dry + impulse).det) ∧
    HasSum (fun i => (x i)⁻¹ - (z i)⁻¹) (ρ / g * ((dry + zhuk)⁻¹ * surface).trace) := by sorry

def restoring (K : Square Three) : Square Six := fromBlocks 0 0 0 K

def cyclicBlock (M : Square Six) : Square Three := M.submatrix Sum.inl Sum.inl

def head6 (v : Three → ℝ) : Six → ℝ := Sum.elim 0 v

theorem law43 {dry impulse : Square Six} {zhuk K : Square Three}
    {coupling : ℕ → Six → ℝ} {v : Three → ℝ} {V : ℕ → Three → ℝ}
    (h : Sections (dry + impulse) (restoring K) coupling x z
      (fun n => head6 (V n)) Z (head6 v))
    (hm : ∀ i j : Three, HasSum (fun k => coupling k (.inl i) * coupling k (.inl j))
      (zhuk i j - cyclicBlock impulse i j))
    (hp : 0 < (cyclicBlock dry + zhuk).det * K.det / (dry + impulse).det) :
    (∀ j, 0 < v j) ∧ (∀ j i, v j ≤ z i) ∧ (∀ i, x i ≤ z i) ∧
    Monotone z ∧ Tendsto z atTop atTop ∧
    ∃ p, HasProd (fun i => z i / x i) p ∧
      (∏ j, v j) * p = (cyclicBlock dry + zhuk).det * K.det / (dry + impulse).det := by sorry

section Scalar

def scalar (m : ℝ) : Square Unit := Matrix.of fun _ _ => m

variable {m : ℝ} {C : Matrix (Fin N) Unit ℝ}
end Scalar

theorem law41finite {dry total impulse ρ moment g : ℝ} {C : Matrix (Fin N) Unit ℝ} (_hg : 0 < g)
    (h : Modes (scalar (dry + impulse)) 0 C a 0 y)
    (ha : ∀ i, 0 < a i) (hs : StrictMono a) (hc : ∀ i, C i () ≠ 0)
    (hy : Monotone y) (hp : ∀ i, 0 ≤ y i)
    (hm : ∑ i, C i () * C i () = total - impulse)
    (hf : ∑ i, (a i)⁻¹ * (C i () * C i ()) = ρ * moment / g)
    (hn : 0 < dry + impulse) :
    (∀ i, a i < y i) ∧ (∀ i j : Fin N, j.val = i.val + 1 → y i < a j) ∧
    (∏ i, y i / a i) = (dry + total) / (dry + impulse) ∧
    (∑ i, ((a i)⁻¹ - (y i)⁻¹)) = ρ * moment / (g * (dry + total)) := by sorry

section Bare
variable {M : Square Six} {K : Square Three} {τ v : Three → ℝ}
  {V : ℕ → Three → ℝ} {c : ℕ → Six → ℝ}
end Bare
section ActiveSpectrum
variable {b : ℕ → Unit → ℝ} {m : ℝ}

theorem law41exists {dry total impulse ρ moment g : ℝ}
    (hx : ∀ i, 0 < x i) (hs : StrictMono x) (hu : Tendsto x atTop atTop)
    (hb : ∀ i, b i () ≠ 0)
    (hm : HasSum (fun i => b i () * b i ()) (total - impulse))
    (hf : HasSum (fun i => (x i)⁻¹ * (b i () * b i ())) (ρ * moment / g))
    (ha : 0 < dry + impulse) :
    ∃ z : ℕ → ℝ, (∀ k, HasSum (fun i => x i / (x i - z k) * (b i () * b i ()))
      (-(dry + impulse))) ∧
    (∀ i, x i < z i ∧ z i < x (i+1)) ∧
    HasProd (fun i => z i / x i) ((dry + total) / (dry + impulse)) ∧
    HasSum (fun i => (x i)⁻¹ - (z i)⁻¹) (ρ * moment / (g * (dry + total))) := by sorry

end ActiveSpectrum

theorem law43_order {M : Square Six} {K : Square Three} {c : ℕ → Six → ℝ}
    {μ : ℕ → ℝ} {V : ℕ → Three → ℝ}
    (s : Sections M (restoring K) c x (fun n => μ (n+3))
      (fun n => head6 (V n)) Z (head6 fun j => μ j))
    (ho : ∀ n, Monotone (V n))
    (hp : ∀ j : Three, 0 < μ j) :
    Monotone μ ∧ (∀ i, 0 < μ i) ∧ Tendsto μ atTop atTop ∧ (∀ i, x i ≤ μ (i+3)) := by sorry

end Sloshing.Vehicle
end

/-! ## Dissipation -/

section
namespace Sloshing.Dissipation
open MeasureTheory Filter Set Real
open scoped Topology ENNReal

structure Spectrum (ν : Measure ℝ) (F : ℝ → ℝ) (B : ℝ) : Prop where
  positive : ∀ᵐ w ∂ν, 0 < w
  finiteKernel : ∀ t : ℝ, 0 < t → Integrable (fun w => w / (w ^ 2 + t)) ν
  formula : ∀ t : ℝ, 0 < t → F t = B + ∫ w, w / (w ^ 2 + t) ∂ν

def StaticSlope (F : ℝ → ℝ) (M D : ℝ) : Prop :=
  Tendsto (fun t => (M - F t) / t) (𝓝[>] 0) (𝓝 D)

variable {ν : Measure ℝ} {F : ℝ → ℝ} {B M D : ℝ}

theorem Spectrum.first (s : Spectrum ν F B) (h : StaticSlope F M D) :
    Integrable (fun w => w⁻¹) ν ∧ (∫ w, w⁻¹ ∂ν) = M - B := by sorry

theorem Spectrum.third (s : Spectrum ν F B) (h : StaticSlope F M D) :
    Integrable (fun w => (w ^ 3)⁻¹) ν ∧ (∫ w, (w ^ 3)⁻¹ ∂ν) = D := by sorry

theorem no_zero_atom {μ : Measure ℝ} (hp : ∀ᵐ x ∂μ, 0 ≤ x)
    (hi : ∀ t : ℝ, 0 < t → Integrable (fun x => (x + t)⁻¹) μ)
    (hl : Tendsto (fun t => ∫ x, (x + t)⁻¹ ∂μ) (𝓝[>] 0) (𝓝 M)) :
    μ {0} = 0 := by sorry

theorem compare_screens {ν' : Measure ℝ} {F' : ℝ → ℝ} {ρ a b : ℝ}
    (s : Spectrum ν F (M - ρ * a)) (s' : Spectrum ν' F' (M - ρ * b))
    (h : StaticSlope F M D) (h' : StaticSlope F' M D)
    (hρ : 0 < ρ) (hab : a < b) :
    (∫ w, w⁻¹ ∂ν) < (∫ w, w⁻¹ ∂ν') ∧
    (∫ w, (w ^ 3)⁻¹ ∂ν) = ∫ w, (w ^ 3)⁻¹ ∂ν' := by sorry

def darkMass {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ lam : ℝ) (U : Submodule ℂ H) [U.HasOrthogonalProjection] (ψ : H) : ℝ :=
  ρ * lam * ‖U.starProjection ψ‖ ^ 2

def boundaryKernel (r ε w : ℝ) : ℝ :=
  w⁻¹ * (ε / ((w ^ 2 - r ^ 2) ^ 2 + ε ^ 2))

def smooth (loss : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun w => ENNReal.ofReal (2 / π * loss w))

variable {ι : Type*} [Countable ι] {r m : ι → ℝ} {loss : ℝ → ℝ}

theorem Spectrum.dark_deficit (s : Spectrum ν F B) (h : StaticSlope F M D)
    {g : ℝ} {lam : ι → ℝ} (disp : ∀ i, r i ^ 2 = g * lam i)
    (hr : Function.Injective r) (hrp : ∀ i, 0 < r i) (hm : ∀ i, 0 ≤ m i)
    (poles : ∀ i, ∃ (R : ℝ → ℝ) (b : ℝ), Tendsto R (𝓝[>] 0) (𝓝 b) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∫ w, boundaryKernel (r i) ε w ∂ν) = m i / ε + R ε)
    (off : ν.restrict (range r)ᶜ = smooth loss)
    (hl : Measurable loss) (hn : ∀ w, 0 ≤ loss w) :
    Summable m ∧ Summable (fun i => m i / (g * lam i)) ∧
    2 / π * (∫ w in Ioi 0, w⁻¹ * loss w) = M - B - ∑' i, m i ∧
    2 / π * (∫ w in Ioi 0, (w ^ 3)⁻¹ * loss w) = D - ∑' i, m i / (g * lam i) := by sorry

theorem migrating_tail {N : ℝ → Measure ℝ} {A : ℝ → ℝ → ℝ}
    (s : ∀ a, 0 < a → Spectrum (N a) (A a) B)
    (h : ∀ a, 0 < a → StaticSlope (A a) M D)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun a => ∫ w in Ici (c * a), (w ^ 3)⁻¹ ∂N a) atTop (𝓝 0) := by sorry

def rescale (ν : Measure ℝ) (a : ℝ) : Measure ℝ :=
  (ν.withDensity (fun w => ENNReal.ofReal w⁻¹)).map (fun w => w / a)

def probe (u x : ℝ) : ℝ := x ^ 2 / (x ^ 2 + u ^ 2)

def lorentz (τ x : ℝ) : ℝ := (2 / π) * (τ / (x ^ 2 + τ ^ 2))

def mixture (μ : Measure ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity
    (fun x => ENNReal.ofReal (∫ τ, lorentz τ x ∂μ))

def profile (R : ℝ) (μ : Measure ℝ) :=
  ENNReal.ofReal R • Measure.dirac (0 : ℝ) + mixture μ

structure DarcyFamily (N : ℝ → Measure ℝ) (A : ℝ → ℝ → ℝ) (B M D : ℝ) : Prop where
  spectrum : ∀ a, 0 < a → Spectrum (N a) (A a) B
  slope : ∀ a, 0 < a → StaticSlope (A a) M D

variable {N : ℝ → Measure ℝ} {A : ℝ → ℝ → ℝ}

def regularized (E : Measure ℝ) (g s : ℝ) : ℝ :=
  ∫ y, (1 + (g * y) / s ^ 2)⁻¹ ∂E

theorem high_frequency {E : ℝ → Measure ℝ} {g L : ℝ} (hg : 0 < g)
    (fin : ∀ u, 0 < u → IsFiniteMeasure (E u))
    (pos : ∀ u, 0 < u → ∀ᵐ y ∂E u, 0 ≤ y)
    (exhaust : Tendsto (fun u => (E u).real univ) atTop (𝓝 L))
    (upper : ∀ s : ℝ, 0 < s → M - F (s ^ 2) ≤ L)
    (lower : ∀ u : ℝ, 0 < u → ∀ s, u ≤ s → regularized (E u) g s ≤ M - F (s ^ 2)) :
    Tendsto (fun s => F (s ^ 2)) atTop (𝓝 (M - L)) := by sorry

structure ScaledForms (A : ℝ → ℝ → ℝ) (M R g : ℝ) (μ : Measure ℝ)
    (E : ℝ → Measure ℝ) : Prop where
  gravity : 0 < g
  finite : ∀ u, 0 < u → IsFiniteMeasure (E u)
  support : ∀ u, 0 < u → ∀ᵐ y ∂E u, 0 ≤ y
  scale : ∀ a u : ℝ, 0 < a → 0 < u →
    A a ((a * u) ^ 2) = M - regularized (E u) g (a * u)
  form : ∀ u : ℝ, 0 < u → (E u).real univ = R + ∫ τ, u / (u + τ) ∂μ

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {R g : ℝ} {E : ℝ → Measure ℝ}

theorem DarcyFamily.migration (d : DarcyFamily N A B M D)
    (S : ScaledForms A M R g μ E) (hp : ∀ᵐ τ ∂μ, 0 < τ)
    (hR : 0 ≤ R) (balance : M - B = R + μ.real univ) :
    (profile R μ).real (Ioi 0) = M - B - R ∧
    ∀ f : ℝ → ℝ, Continuous f → ∀ C : ℝ, (∀ x, |f x| ≤ C) →
      Tendsto (fun a => ∫ x, f x ∂rescale (N a) a) atTop
        (𝓝 (∫ x, f x ∂profile R μ)) := by sorry

section Operators
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem trace_response {L : H →L[ℂ] H} {s : ℂ} {ψ χ y : H}
    (hs : s ≠ 0) (hχ : L y = χ)
    (force : (s ^ 2) • χ + (g : ℂ) • y = (s ^ 2) • ψ)
    (hu : IsUnit (L + ((g : ℂ) / s ^ 2) • (1 : H →L[ℂ] H))) :
    y = Ring.inverse (L + ((g : ℂ) / s ^ 2) • (1 : H →L[ℂ] H)) ψ := by sorry

variable [CompleteSpace H]

def shifted (L : ℂ → H →L[ℂ] H) (g : ℝ) (s : ℂ) : H →L[ℂ] H :=
  1 + (s ^ 2 / (g : ℂ)) • L s

def response (L : ℂ → H →L[ℂ] H) (g : ℝ) (ψ : H) (s : ℂ) : H :=
  Ring.inverse (shifted L g s) ψ

def mass (M ρ g : ℝ) (L : ℂ → H →L[ℂ] H) (ψ : H) (s : ℂ) : ℂ :=
  M - (ρ : ℂ) * (s ^ 2 / (g : ℂ)) * ⟪ψ, response L g ψ s⟫_ℂ

variable {L : ℂ → H →L[ℂ] H} {ρ : ℝ}

theorem branch_expansion (h : AnalyticAt ℂ L 0) (M ρ g a b : ℝ) (ψ : H) (_hg : 0 < g)
    {e : ℂ → ℂ} (he : ContinuousAt e 0)
    (ht : ∀ᶠ s in 𝓝 (0 : ℂ),
      ⟪ψ, L s ψ⟫_ℂ = (a : ℂ) - s * b + s ^ 2 * e s) :
    ∃ E : ℂ → ℂ, ContinuousAt E 0 ∧ ∀ᶠ w in 𝓝 (0 : ℂ),
      mass M ρ g L ψ (-Complex.I * w) =
      M + (ρ : ℂ) * (‖ψ‖ : ℂ) ^ 2 / g * w ^ 2 +
        (ρ : ℂ) / (g : ℂ) ^ 2 * a * w ^ 4 +
        Complex.I * (ρ : ℂ) / (g : ℂ) ^ 2 * b * w ^ 5 + w ^ 6 * E w := by sorry

structure DarkSpace (U : Submodule ℂ H) (L : H →L[ℂ] H) (lam : ℝ) : Prop where
  right : ∀ u ∈ U, L u = (lam : ℂ)⁻¹ • u
  left : ∀ u ∈ U, ∀ v, (lam : ℂ) * ⟪u, L v⟫_ℂ = ⟪u, v⟫_ℂ

variable {U : Submodule ℂ H} [U.HasOrthogonalProjection] {T : H →L[ℂ] H} {lam : ℝ}

omit [CompleteSpace H] in
theorem DarkSpace.reducing (d : DarkSpace U T lam) (hl : 0 < lam) (v : H) :
    T (U.starProjection v) = (lam : ℂ)⁻¹ • U.starProjection v ∧
    U.starProjection (T v) = T (U.starProjection v) := by sorry

omit [CompleteSpace H] in
theorem DarkSpace.split (d : DarkSpace U T lam) (hl : 0 < lam)
    (ρ : ℝ) {z : ℂ} {v ψ : H} (hz : (g : ℂ) * lam - z ≠ 0)
    (sol : (g : ℂ) • v - z • T v = ψ) :
    (ρ : ℂ) * ⟪ψ, v⟫_ℂ = (darkMass ρ lam U ψ : ℂ) / ((g : ℂ) * lam - z) +
      (ρ : ℂ) * ⟪ψ - U.starProjection ψ, v - U.starProjection v⟫_ℂ := by sorry

omit [CompleteSpace H] in
theorem dark_boundary {r : ℝ} {V : ℝ → H} {K : ℝ → H →L[ℂ] H} {ψ v₀ : H}
    (ρ : ℝ) (hl : 0 < lam) (disp : r ^ 2 = g * lam)
    (dark : ∀ᶠ ε in 𝓝[>] (0 : ℝ), DarkSpace U (K ε) lam)
    (sol : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (g : ℂ) • V ε -
      ((r : ℂ) ^ 2 + Complex.I * ε) • K ε (V ε) = ψ)
    (reg : Tendsto (fun ε => V ε - U.starProjection (V ε)) (𝓝[>] 0) (𝓝 v₀))
    (_hν : ∀ᵐ w ∂ν, 0 < w) (hmom : Integrable (fun w : ℝ => w⁻¹) ν)
    (rep : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ w, boundaryKernel r ε w ∂ν) = ((ρ : ℂ) * ⟪ψ, V ε⟫_ℂ).im) :
    ∃ (R : ℝ → ℝ) (b : ℝ), Tendsto R (𝓝[>] 0) (𝓝 b) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Integrable (boundaryKernel r ε) ν ∧
        (∫ w, boundaryKernel r ε w ∂ν) = darkMass ρ lam U ψ / ε + R ε := by sorry

def pencil (L : ℂ → H →L[ℂ] H) (g : ℝ) (z : ℂ) : H →L[ℂ] H :=
  L z - ((g : ℂ) / z) • (1 : H →L[ℂ] H)

def interiorMass (M ρ g : ℝ) (L : ℂ → H →L[ℂ] H) (ψ : H) (z : ℂ) : ℂ :=
  M - (ρ : ℂ) * ⟪ψ, Ring.inverse (pencil L g z) ψ⟫_ℂ

theorem herglotz_of_stieltjes {z w : ℂ} {ψ : H} (M : ℝ)
    (hρ : 0 < ρ) (hg : 0 < g) (hz : 0 < z.im) (hw : 0 < w.re)
    (hψ : ψ ≠ 0) (hL : AnalyticAt ℂ L z)
    (spec : ∀ u : H, ∃ (η : Measure ℝ) (a : ℝ), (∀ᵐ τ ∂η, 0 ≤ τ) ∧
      Integrable (fun τ : ℝ => (-Complex.I * w) / (-Complex.I * w + τ)) η ∧
      ⟪L z u, u⟫_ℂ = a + ∫ τ : ℝ, (-Complex.I * w) / (-Complex.I * w + τ) ∂η) :
    IsUnit (pencil L g z) ∧ AnalyticAt ℂ (interiorMass M ρ g L ψ) z ∧
      0 < (interiorMass M ρ g L ψ z).im := by sorry

omit [CompleteSpace H] in
theorem mass_eq_resolvent (M ρ : ℝ) (ψ : H) {s : ℂ} (hs : s ≠ 0) (hg : 0 < g)
    (ha : IsUnit (shifted L g s))
    (hb : IsUnit (L s + ((g : ℂ) / s ^ 2) • (1 : H →L[ℂ] H))) :
    mass M ρ g L ψ s = M - (ρ : ℂ) *
      ⟪ψ, Ring.inverse (L s + ((g : ℂ) / s ^ 2) • (1 : H →L[ℂ] H)) ψ⟫_ℂ := by sorry

end Operators
end Sloshing.Dissipation
end

/-! ## Chart -/

section
open MeasureTheory Set Filter Topology
open scoped NNReal Real
namespace Sloshing.Chart
section Distance
variable {X : Type*} [NormedAddCommGroup X]

def eta (S : Set X) (d : ℝ) (x : X) := min (Metric.infDist x S / d) 1

theorem separation {F S : Set X} (hc : IsCompact F) (hf : F.Nonempty)
    (hs : S.Nonempty) (h : Disjoint F (closure S)) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ F, d ≤ Metric.infDist x S := by sorry

variable {S : Set X} {d : ℝ}
variable [NormedSpace ℝ X]

theorem submerged [MeasurableSpace X] {μ : Measure X} {F : Set X} {U C : ℝ}
    (hd : 0 < d) (hsep : ∀ x ∈ F, d ≤ Metric.infDist x S)
    (φ : Lp ℝ 2 μ) (v : Lp (X →L[ℝ] ℝ) 2 μ) (hp : ‖φ‖ ≤ C * ‖v‖)
    (trial : ∀ (f : X → ℝ) (K : ℝ≥0), LipschitzWith K f →
      (∀ x ∈ closure S, f x = 0) → (∀ x ∈ F, f x = 1) →
      ∃ A B : Lp (X →L[ℝ] ℝ) 2 μ, (∀ᵐ x ∂μ, A x = f x • v x) ∧
        (∀ᵐ x ∂μ, B x = φ x • fderiv ℝ f x) ∧ U ≤ ‖A + B‖ ^ 2) :
    U ≤ 2 * (1 + C ^ 2 / d ^ 2) * ‖v‖ ^ 2 := by sorry

end Distance
namespace Layer

def chi (r z : ℝ) := max 0 (1 + z / r)

def slope (r z : ℝ) := if -r < z then 1 / r else 0

def weight (r z : ℝ) := chi r z / r

variable {r z : ℝ}

def energy (h v : ℝ) := h ^ 2 + v ^ 2

def trialDensity (r z u h v : ℝ) :=
  energy (chi r z * h) (chi r z * v + slope r z * u)

def interior (r z h v : ℝ) := chi r z ^ 2 * energy h v

variable {X W F : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace F]

def VerticalGreen (μ : Measure X) (σ : Measure W) (ν : Measure F) (d : ℝ)
    (height u v : X → ℝ) (zw w nz : W → ℝ) (ψ : F → ℝ) : Prop :=
  ∀ (f g : ℝ → ℝ) (K : ℝ≥0), LipschitzWith K f → (∀ᵐ t ∂volume, HasDerivAt f (g t) t) →
    (∃ b < d, ∀ t ≤ -b, f t = 0) →
    Integrable (fun p => f (zw p) * w p ^ 2 * nz p) σ ∧
    (∫ x, g (height x) * u x ^ 2 + f (height x) * (2 * u x * v x) ∂μ) =
      f 0 * (∫ p, ψ p ^ 2 ∂ν) + ∫ p, f (zw p) * w p ^ 2 * nz p ∂σ

variable {μ : Measure X} {σ : Measure W} {ν : Measure F} {d U : ℝ}
    {height u h v : X → ℝ} {zw w nz : W → ℝ} {ψ : F → ℝ}

def TrialRule (μ : Measure X) (d U : ℝ) (height u h v : X → ℝ) : Prop :=
  ∀ (f g : ℝ → ℝ) (K : ℝ≥0), LipschitzWith K f → (∀ᵐ t ∂volume, HasDerivAt f (g t) t) →
    f 0 = 1 → (∃ b < d, ∀ t ≤ -b, f t = 0) →
    let Q := fun x => energy (f (height x) * h x)
      (f (height x) * v x + g (height x) * u x)
    Integrable Q μ ∧ U ≤ ∫ x, Q x ∂μ

theorem estimate {lam : ℝ} (hd : 0 < d) (hl : 0 < lam)
    (_hψ : Integrable (fun p => ψ p ^ 2) ν)
    (hr : 0 < ∫ x, energy (h x) (v x) ∂μ)
    (hlow : lam * (∫ p, ψ p ^ 2 ∂ν) ≤ ∫ x, energy (h x) (v x) ∂μ)
    (hz : ∀ᵐ x ∂μ, height x ≤ 0) (hn : ∀ᵐ p ∂σ, -d < zw p → nz p ≤ 0)
    (green : VerticalGreen μ σ ν d height u v zw w nz ψ)
    (hi : Integrable (fun x => energy (h x) (v x)) μ)
    (trial : TrialRule μ d U height u h v)
    (hmeas : Measurable height) :
    let R := ∫ x, energy (h x) (v x) ∂μ
    let N := ∫ p, ψ p ^ 2 ∂ν
    U ≤ R + N / d ∧ U / R ≤ 1 + 1 / (d * lam) ∧
      (1 / (8 * lam) < d → U / R < 9) := by sorry

theorem spread {ι : Type*} [Nonempty ι] {R U N : ι → ℝ} {lam : ℝ}
    (hd : 0 < d) (hl : 0 < lam) (hr : ∀ i, 0 < R i)
    (hlow : ∀ i, lam * N i ≤ R i)
    (h : ∀ i, U i ≤ R i + N i / d) :
    sSup (range fun i => U i / R i) ≤ 1 + 1 / (d * lam) := by sorry

end Layer
namespace Cross

def length (d t : ℝ) := √(d ^ 2 + t ^ 2)

def ratio (d t : ℝ) := t / length d t

def kernel (d t : ℝ) := 1 / length d t ^ 3

def tangent (a d : ℝ) :=
  ∫ t in -a..a, ∫ s in -a..a, kernel d (s - t)

variable {d a ε : ℝ}

def rectangle (a ε : ℝ) (f : ℝ → ℝ) :=
  ∫ x in ε..a, ∫ y in ε..a, f (x + y)

def patch (a ε : ℝ) := rectangle a ε (tangent a)

def logTerm (a ε : ℝ) :=
  Real.log ((a + ε) / (ε + ε)) - Real.log ((a + a) / (ε + a))

def seminorm (a ε : ℝ) (ψ : ℝ → ℝ → ℝ) :=
  ∫ x in ε..a, ∫ y in ε..a, ∫ t in -a..a, ∫ s in -a..a,
    (ψ x t - ψ (-y) s) ^ 2 * kernel (x + y) (s - t)

end Cross
namespace Slit

abbrev Point := ℝ × ℝ × ℝ

def transverse (p : Point) : ℂ := ⟨p.1, p.2.2⟩

def radial (p : Point) := ‖transverse p‖

def ramp (ε : ℝ) (p : Point) := min (radial p / ε) 1

def cutoff (a : ℝ) (p : Point) := min (max 0 ((2 * a - ‖p‖) / a)) 1

def base (a ε : ℝ) (p : Point) := cutoff a p * ramp ε p

def trial (a ε : ℝ) (p : Point) := if p.1 < 0 then -base a ε p else base a ε p

def face (a ε c x t : ℝ) := trial a ε (x,t,0) - c

variable {a ε : ℝ}

def box (a b : ℝ) : Set Point :=
  Icc (-b) b ×ˢ Icc (-(2 * a)) (2 * a) ×ˢ Icc (-b) 0

def domain (a : ℝ) : Set Point := box a (2 * a) ∩ {p | p.1 ≠ 0}

def energy (a ε : ℝ) := ∫ p in domain a, ‖fderiv ℝ (trial a ε) p‖ ^ 2

end Slit

theorem separating {ι : Type*} {U R : ι → ℝ} (ψ : ι → ℝ → ℝ → ℝ)
    {a K L B : ℝ} (ha : 0 < a) (hk : 0 ≤ K) (hl : 0 < L) (hr : ∀ i, 0 < R i)
    (lift : ∀ ε, 0 < ε → ε ≤ a → ∃ i c, ψ i = Slit.face a ε c ∧
      R i ≤ K * Slit.energy a ε + B ∧ L * Cross.seminorm a ε (ψ i) ≤ U i) :
    ¬BddAbove (range fun i => U i / R i) := by sorry

end Sloshing.Chart
end

/-! ## Coincidence -/

section
namespace Sloshing.Coincidence
open Sloshing.Disk Set Filter Topology

def Root (m : Mode) (γ s : ℝ) : Prop :=
  poly m.freqSq m.ratio (γ / m.C) s = 0

variable {m n : Mode} {γ s : ℝ}
section Physical
variable {ι : Type*} {c : Cylinder ι} {i j : ι}

theorem no_common_root (hk : c.k i < c.k j) (hg : 0 < γ)
    (hi : Root (c.mode i) γ s) : ¬ Root (c.mode j) γ s := by sorry

end Physical
section Sequence
variable {c : Cylinder ℕ}

theorem overdamped_subinterval (hk : ∀ n, c.k 0 < c.k (n + 1))
    (ht : Tendsto c.k atTop atTop) (h9 : 9 < (c.mode 0).ratio) :
    let m := c.mode 0
    ∃ a b : ℝ, low m.freqSq m.ratio m.C < a ∧ a < b ∧ b < high m.freqSq m.ratio m.C ∧
      ∀ γ ∈ Icc a b, 0 < γ ∧ Three (poly m.freqSq m.ratio (γ / m.C)) ∧
        ∀ s, Root m γ s → ∀ n, ¬ Root (c.mode (n + 1)) γ s := by sorry

end Sequence
end Sloshing.Coincidence
end

/-! ## Galerkin -/

section
namespace Sloshing.Galerkin
open Sloshing.Vehicle Matrix Filter Topology Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {n r : ℕ} {A R : Square I} {b : ℕ → I → ℝ} {x : ℕ → ℝ}
section Consequences

theorem cyclic_rules {dry impulse zhuk surface : Square Three} {ρ g : ℝ} (hg : 0 < g)
    {b : ℕ → Three → ℝ} (ha : (dry + impulse).PosDef)
    (hx : ∀ i, 0 < x i) (ho : Monotone x) (hu : Tendsto x atTop atTop)
    (hm : Moments (dry + impulse) (dry + zhuk) ((ρ / g) • surface) b x) :
    ∃ z Z, Sections (dry + impulse) 0 b x z 0 Z 0 ∧
      (∀ i, x i ≤ z i) ∧
      HasProd (fun i => z i / x i) ((dry + zhuk).det / (dry + impulse).det) ∧
      HasSum (fun i => (x i)⁻¹ - (z i)⁻¹) (ρ / g * ((dry + zhuk)⁻¹ * surface).trace) := by sorry

theorem restored_rules {dry impulse : Square Six} {K zhuk : Square Three} {b : ℕ → Six → ℝ}
    (ha : (dry + impulse).PosDef) (hk : K.PosDef)
    (hx : ∀ i, 0 < x i) (ho : Monotone x) (hu : Tendsto x atTop atTop)
    (hb : ∀ j : Three, Summable (fun i => (b i (.inr j))^2))
    (hm : ∀ i j : Three, HasSum (fun k => b k (.inl i) * b k (.inl j))
      (zhuk i j - cyclicBlock impulse i j)) :
    ∃ (v : Three → ℝ) (V : ℕ → Three → ℝ) (z : ℕ → ℝ) (Z : ℕ → ℕ → ℝ),
      Sections (dry + impulse) (restoring K) b x z (fun n => head6 (V n)) Z (head6 v) ∧
      (∀ n, Monotone (V n)) ∧ Monotone v ∧ (∀ j, 0 < v j) ∧ (∀ j i, v j ≤ z i) ∧
      (∀ i, x i ≤ z i) ∧ Monotone z ∧ Tendsto z atTop atTop ∧
      ∃ p, HasProd (fun i => z i / x i) p ∧ (∏ j, v j) * p =
        (cyclicBlock dry + zhuk).det * K.det / (dry + impulse).det := by sorry

end Consequences
end Sloshing.Galerkin
end

/-! ## Lift -/

section
namespace Sloshing.Lift
open Sloshing.Thomson Real Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace InnerProductSpace InnerProduct Topology

structure Shape where
  B : ℝ → ℝ → ℝ
  Z : ℝ → ℝ → ℝ
  D : ℝ → ℝ → ℝ

structure Regular (P : Shape) (h : ℝ) : Prop where
  bottom : P.B h 0 = 0
  top : P.B h h = 1
  vertical : ∀ y, HasDerivAt (P.B h) (P.Z h y) y
  depth : ∀ y, HasDerivAt (fun t => P.B t (y-h+t)) (P.D h y) h
  continuousZ : Continuous (P.Z h)
  continuousD : Continuous (P.D h)

def hyperbolic (k : ℝ) : Shape := ⟨beta k, dz k, dh k⟩

def linear : Shape := ⟨fun h y => y / h, fun h _ => 1/h, fun h y => (h-y)/h^2⟩

abbrev Vector (H : Type*) := WithLp 2 (H × ℝ)

structure Test (H : Type*) where
  grad : ℝ → H
  vert : ℝ → ℝ
  mixed : ℝ → H

section Column
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : Shape} {h : ℝ}

structure Smooth (v : Test H) (h : ℝ) : Prop where
  grad : ContinuousOn v.grad (Icc 0 h)
  vert : ContinuousOn v.vert (Icc 0 h)
  mixed : ContinuousOn v.mixed (Icc 0 h)
  cross : ∀ y ∈ Ioo 0 h, HasDerivAt v.grad (v.mixed y) y

def Test.gradient (v : Test H) (y : ℝ) : Vector H := WithLp.toLp 2 (v.grad y, v.vert y)

def flux (P : Shape) (h : ℝ) (s j : H) (u y : ℝ) : Vector H :=
  WithLp.toLp 2 (P.Z h y • j, P.B h y * u - P.D h y * ⟪j, s⟫_ℝ)

def phi (P : Shape) (h : ℝ) (v : Test H) := ∫ y in (0:ℝ)..h, P.B h y * v.vert y

def integrand (P : Shape) (h : ℝ) (s : H) (v : Test H) (y : ℝ) :=
  (P.D h y * v.vert y) • s + P.B h y • v.mixed y

def leibniz (P : Shape) (h : ℝ) (s : H) (v : Test H) :=
  (P.B h 0 * v.vert 0) • s + ∫ y in (0:ℝ)..h, integrand P h s v y

variable [CompleteSpace H]

def Directions (P : Shape) (h : ℝ) (s : H) (v : Test H) (g : H) : Prop :=
  ∀ e : H, ∃ (d : ℝ → ℝ) (f : ℝ → ℝ → ℝ),
    d 0 = h ∧ HasDerivAt d ⟪e, s⟫_ℝ 0 ∧
    (∀ y ∈ Icc 0 h, f 0 y = v.vert y ∧
      HasDerivAt (fun τ => f τ y) ⟪e, v.mixed y⟫_ℝ 0) ∧
    ⟪e, g⟫_ℝ = P.B h 0 * f 0 0 * deriv d 0 +
      ∫ y in (0:ℝ)..h, deriv (fun τ => P.B (d τ) (y - h + d τ) * f τ y) 0

end Column
section Product
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {μ : Measure X} {h : X → ℝ}

abbrev Bulk (μ : Measure X) (E : Type*) [NormedAddCommGroup E] :=
  Lp E 2 (μ.prod (volume : Measure ℝ))

def extend (h : X → ℝ) (q : X → ℝ → E) (p : X × ℝ) :=
  (Ioc 0 (h p.1)).indicator (q p.1) p.2

variable [SFinite μ]
end Product
section Surface
variable {X F W H V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure Surface (μ : Measure X) (J : W →L[ℝ] F) (w : X → ℝ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  val : F → X → ℝ
  grad : W → X → H
  val_int : ∀ x, Integrable (val x) μ
  mean : ∀ x, (∫ t, val x t ∂μ) = 0
  pair_int : ∀ x y, Integrable (fun t => val x t * val y t) μ
  pair : ∀ x y, (∫ t, val x t * val y t ∂μ) = ⟪x, y⟫_ℝ
  dir_int : ∀ u v, Integrable (fun t => ⟪w t • grad u t, grad v t⟫_ℝ) μ
  dir : ∀ u v, (∫ t, ⟪w t • grad u t, grad v t⟫_ℝ ∂μ) = ⟪u, v⟫_ℝ

variable {μ : Measure X} {J : W →L[ℝ] F} {w h : X → ℝ}
  (A : Surface μ J w H) {s : X → H} {P : Shape}

def Admissible (A : Surface μ J w H) (P : Shape) (h : X → ℝ) (s : X → H)
    (t φ : W) (v : X → Test H) : Prop :=
  ∃ c : ℝ, ∀ᵐ z ∂μ, Smooth (v z) (h z) ∧
    A.grad t z = (v z).grad (h z) ∧
    A.val (J φ) z = phi P (h z) (v z) - c ∧
    Directions P (h z) (s z) (v z) (A.grad φ z)

def Tests (A : Surface μ J w H) (P : Shape) (h : X → ℝ) (s : X → H)
    (T : V →L[ℝ] F) (D : V →ₗᵢ[ℝ] Bulk μ (Vector H)) (smooth : Set V) : Prop :=
  ∀ v ∈ smooth, ∃ (t φ : W) (b : X → Test H), J t = T v ∧
    ⇑(D v) =ᵐ[μ.prod volume] extend h (fun z => (b z).gradient) ∧
    Admissible A P h s t φ b

variable [CompleteSpace F] [CompleteSpace W]

def current (A : Surface μ J w H) (x : F) (z : X) := w z • A.grad ((J†) x) z

def field (A : Surface μ J w H) (P : Shape) (h : X → ℝ) (s : X → H) (x : F) (z : X) :=
  flux P (h z) (s z) (current A x z) (A.val x z)

variable [CompleteSpace H] [SFinite μ]
end Surface
section Construction
variable {X F W H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure X} {J : W →L[ℝ] F} {w h : X → ℝ} {s : X → H} {k a b S R : ℝ}
variable (A : Surface μ J w H)

structure Geometry (A : Surface μ J w H) (h : X → ℝ) (s : X → H) (k a b S R : ℝ) : Prop where
  depth : Measurable h
  slope : AEStronglyMeasurable s μ
  weightMeas : AEStronglyMeasurable w μ
  gradient : ∀ u, AEStronglyMeasurable (A.grad u) μ
  bounds : ∀ᵐ z ∂μ, 0 < h z ∧ h z ∈ Icc a b ∧ ‖s z‖ ≤ S ∧
    0 < w z ∧ w z ≤ R * weight k (h z)

end Construction
section Assembly
variable {X F W H V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {μ : Measure X} [SFinite μ] {J : W →L[ℝ] F} {w h : X → ℝ} {s : X → H}
  {k a b S R : ℝ} (A : Surface μ J w H)
variable [CompleteSpace H] {T : V →L[ℝ] F} {D : V →ₗᵢ[ℝ] Bulk μ (Vector H)}
  {smooth : Set V}

omit [CompleteSpace V] in
theorem lifting (g : Geometry A h s k a b S R) (hk : 0 < k) (ha : 0 ≤ a)
    (dense : Dense smooth) (tests : Tests A (hyperbolic k) h s T D smooth) :
    ∃ Q : F → Bulk μ (Vector H),
      (∀ x v, ⟪Q x, D v⟫_ℝ = ⟪x, T v⟫_ℝ) ∧
      (∀ x, Columns μ k a b S R (energy J x) (‖x‖^2) (‖Q x‖^2)) ∧
      ∀ x, ⇑(Q x) =ᵐ[μ.prod volume] extend h (field A (hyperbolic k) h s x) := by sorry

theorem enclosure (g : Geometry A h s k a b S 1) (hk : 0 < k)
    (ha : 0 ≤ a) (hab : a ≤ b) {ε : ℝ} (he : 0 < ε)
    (dense : Dense smooth) (tests : Tests A (hyperbolic k) h s T D smooth)
    {r : ℕ} {l σ : ℝ} (hl : 0 < l) (hσ : 0 < σ) (ht : Level (energy T) r (1/l)) (hj : Level (energy J) r (1/σ)) :
    1/l ≤ peak k a b S ε / σ + offset k b ε := by sorry

omit [CompleteSpace V] in
theorem fromCost {P : Shape} (x : F) (dense : Dense smooth) (tests : Tests A P h s T D smooth)
    (hr : ∀ᵐ z ∂μ, 0 < h z ∧ Regular P (h z))
    (hm : AEStronglyMeasurable (extend h (field A P h s x)) (μ.prod volume))
    (hc : Integrable (fun z => ∫ y in (0:ℝ)..h z, ‖field A P h s x z y‖^2) μ) :
    ∃ Q : Bulk μ (Vector H), (∀ v, ⟪Q, D v⟫_ℝ = ⟪x, T v⟫_ℝ) ∧
      ⇑Q =ᵐ[μ.prod volume] extend h (field A P h s x) ∧
      ‖Q‖^2 = ∫ z, (∫ y in (0:ℝ)..h z, ‖field A P h s x z y‖^2) ∂μ := by sorry

end Assembly
section Bounds
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {k h M N : ℝ} {v : Test H}
end Bounds
end Sloshing.Lift
end

/-! ## Schur -/

section
open Filter Topology Set ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexConjugate
namespace Sloshing.Schur
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {e : E} {T : E →L[ℂ] E}
section Regularity
variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {r : ℝ} {A : ℝ → ℝ → V}

structure Regular (A : ℝ → ℝ → V) (r : ℝ) : Prop where
  joint : ContinuousAt (fun p : ℝ × ℝ => A p.1 p.2) (0, r)
  fixed : ∀ᶠ s in 𝓝 r, ContinuousAt (fun ε => A ε s) 0
  diff : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, r), DifferentiableAt ℝ (A p.1) p.2
  slope : ContinuousAt (fun p : ℝ × ℝ => deriv (A p.1) p.2) (0, r)

end Regularity
variable {A : ℝ → ℝ → E →L[ℂ] E} {r b : ℝ}

structure DiskLimit (A : ℝ → ℝ → E →L[ℂ] E) (e : E) (b r : ℝ) (f : ℝ → ℝ) : Prop where
  unit : ‖e‖ = 1
  pos : 0 < b
  regular : Regular A r
  symmetric : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, r), (A p.1 p.2).toLinearMap.IsSymmetric
  closed : IsClosed ((A 0 r).range : Set E)
  simple : ∀ v, A 0 r v = 0 → ∃ a : ℂ, v = a • e
  diagonal : ∀ᶠ s in 𝓝 r, A 0 s e = ((f s / b : ℝ) : ℂ) • e

section Aperture
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R : E →L[ℂ] E) (G : E →L[ℂ] H) (g γ : ℝ)

def operator (p : (H →L[ℂ] H) × ℝ) : E →L[ℂ] E :=
  g • (1 : E →L[ℂ] E) + p.2 ^ 2 • R -
    (g * γ) • (adjoint G ∘L (p.1 * Ring.inverse (1 + p.2 • p.1)) ∘L G)

variable {K : ℝ → H →L[ℂ] H}

theorem aperture_limit {f : ℝ → ℝ} (he : ‖e‖ = 1) (hb : 0 < b) (hg : 0 < g)
    (hR : IsSelfAdjoint R) (hc : IsCompactOperator R)
    (hk : Tendsto K (𝓝[>] 0) (𝓝 (K 0))) (hs : ∀ ε ≥ 0, IsSelfAdjoint (K ε))
    (h0 : IsCompactOperator (K 0)) (hr : |r| * ‖K 0‖ < 1)
    (hker : ∀ v, operator R G g γ (K 0, r) v = 0 → ∃ a : ℂ, v = a • e)
    (hdiag : ∀ᶠ s in 𝓝 r, operator R G g γ (K 0, s) e = ((f s / b : ℝ) : ℂ) • e) :
    DiskLimit (fun ε s => operator R G g γ (K |ε|, s)) e b r f := by sorry

end Aperture
end Sloshing.Schur
end

/-! ## Response -/

section
namespace Sloshing.Response
open ContinuousLinearMap Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal
variable {E H F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
open Master
variable (K : H →L[ℂ] H) (C : F →L[ℂ] H) (B : F →L[ℂ] E)

def surface (s : ℂ) : E →L[ℂ] E :=
  B ∘L Ring.inverse (material K C s) ∘L adjoint B

theorem taylor (S : H →L[ℂ] H) (hS : IsSelfAdjoint S) (hsq : S ∘L S = K) (ψ : E) :
    ∃ e : ℂ → ℂ, ContinuousAt e 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
      ⟪ψ, surface K C B s ψ⟫_ℂ =
        ((‖adjoint B ψ‖ ^ 2 : ℝ) : ℂ) - s * (‖S (C (adjoint B ψ))‖ ^ 2 : ℝ) + s ^ 2 * e s := by sorry

def scaled (a : ℝ) : H →L[ℂ] H := (a : ℂ)⁻¹ • K

def axis (M ρ g : ℝ) (ψ : E) (t : ℝ) : ℝ :=
  (Dissipation.mass M ρ g (surface K C B) ψ (Real.sqrt t)).re

def rigid (B : F →L[ℂ] E) (M ρ g : ℝ) (ψ : E) (t : ℝ) : ℝ :=
  (Dissipation.mass M ρ g (fun _ => compliance B) ψ (Real.sqrt t)).re

variable {M ρ g m : ℝ} {N : ℝ → Measure ℝ} {ψ : E}

theorem fixed_cutoff {ν : Measure ℝ} {mr : ℝ} (_hK : K.IsPositive) (hg : 0 < g)
    (sp : ∀ a : ℝ, 0 < a →
      Dissipation.Spectrum (N a) (axis (scaled K a) C B M ρ g ψ) m)
    (sr : Dissipation.Spectrum ν (rigid B M ρ g ψ) mr) {c : ℝ} (hc : 0 < c) :
    limsup (fun a => ∫ w in Set.Iic c, w⁻¹ ∂N a) atTop ≤ (∫ w in Set.Iic c, w⁻¹ ∂ν) ∧
    (∫ w in Set.Iic c, w⁻¹ ∂ν) ≤ M - mr := by sorry

theorem from_lifts {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (T : G →L[ℂ] H) (W : H →L[ℂ] H) (X : F →L[ℂ] H)
    (hw : Function.Injective W) (hd : (W ∘L T).range.topologicalClosure = ⊤)
    {b : ℝ} (hb : 0 ≤ b)
    (lift : ∀ v, ∃ u, T u = X v ∧ energy T u ≤ b * ‖v‖ ^ 2) :
    ∃ C : F →L[ℂ] H, ‖C‖ ^ 2 ≤ b ∧
      (∀ v, (adjoint (W ∘L T)).abs (C v) = W (X v)) ∧
      ∀ (M ρ g : ℝ) (ψ : E), 0 < g → ∃ r : ℝ → ℝ, ContinuousAt r 0 ∧
        ∀ᶠ w in 𝓝 (0 : ℝ),
          (Dissipation.mass M ρ g (surface (compliance (W ∘L T)) C B) ψ
            (-Complex.I * Complex.ofReal w)).im =
            ρ / g ^ 2 * ‖W (X (adjoint B ψ))‖ ^ 2 * w ^ 5 + w ^ 6 * r w := by sorry

variable (S : H →L[ℂ] H) {v : F} {μ : Measure ℝ}

def rates (ρ : ℝ) (μ : Measure ℝ) : Measure ℝ := ENNReal.ofReal ρ • stieltjes μ

theorem high_limit (hK : K.IsPositive) (hB : Function.Injective B)
    (hS : IsSelfAdjoint S) (hsq : S ∘L S = K)
    (M ρ : ℝ) (hg : 0 < g) {a : ℝ} (ha : 0 < a) (v : F) :
    Tendsto (fun s : ℝ => axis (scaled K a) C B M ρ g (B v) (s ^ 2)) atTop
      (𝓝 (M - ρ * (‖v‖ ^ 2 + energy S (C v)))) := by sorry

theorem sum_rules (hK : K.IsPositive) (hB : Function.Injective B)
    (hS : IsSelfAdjoint S) (hsq : S ∘L S = K)
    (hg : 0 < g) {a : ℝ} (ha : 0 < a) {ν : Measure ℝ}
    (sp : Dissipation.Spectrum ν (axis (scaled K a) C B M ρ g (B v)) m) :
    (∫ w, w⁻¹ ∂ν) = ρ * (‖v‖ ^ 2 + energy S (C v)) ∧
    (∫ w, (w ^ 3)⁻¹ ∂ν) = ρ * ‖B v‖ ^ 2 / g := by sorry

theorem darcy (hK : K.IsPositive) (hB : Function.Injective B)
    (hS : IsSelfAdjoint S) (hsq : S ∘L S = K)
    (hm : ScalarMeasure K (S (C v)) μ) (hρ : 0 ≤ ρ) (hg : 0 < g)
    (sp : ∀ a : ℝ, 0 < a → ∃ b, Dissipation.Spectrum (N a)
      (axis (scaled K a) C B M ρ g (B v)) b) :
    let Q := Dissipation.profile (ρ * ‖v‖ ^ 2) (rates ρ μ)
    Q.real (Set.Ioi 0) = ρ * energy S (C v) ∧
    ∀ f : ℝ → ℝ, Continuous f → ∀ c : ℝ, (∀ x, |f x| ≤ c) →
      Tendsto (fun a => ∫ x, f x ∂Dissipation.rescale (N a) a) atTop (𝓝 (∫ x, f x ∂Q)) := by sorry

theorem interior (hK : K.IsPositive) (hS : IsSelfAdjoint S) (hsq : S ∘L S = K)
    (spec : ∀ y : F, ∃ μ, ScalarMeasure K (S (C y)) μ)
    {ω : ℂ → ℂ} {z : ℂ} (hω : AnalyticAt ℂ ω z) (hw : 0 < (ω z).re)
    (hz : 0 < z.im) (hψ : ψ ≠ 0) (M : ℝ) (hρ : 0 < ρ) (hg : 0 < g) :
    let L := fun t => surface K C B (-Complex.I * ω t)
    IsUnit (Dissipation.pencil L g z) ∧
      AnalyticAt ℂ (Dissipation.interiorMass M ρ g L ψ) z ∧
      0 < (Dissipation.interiorMass M ρ g L ψ z).im := by sorry

end Sloshing.Response
end

/-! ## Shear -/

section
open MeasureTheory Set Filter Topology
namespace Sloshing
namespace Shear
open scoped ComplexConjugate

def FiniteEnergy (ω : ℕ → ℝ) (β : ℕ → ℂ) : Prop :=
  Summable fun n => ω n ^ 2 * ‖β n‖ ^ 2

def shift (ω : ℕ → ℝ) (g : ℝ) (d : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((g / ω n^2 : ℝ) : ℂ) * d n

def coupling (ω : ℕ → ℝ) (g : ℝ) (b d : ℕ → ℂ) (n : ℕ) : ℂ :=
  (ω n : ℂ) * b n - ((g / ω n : ℝ) : ℂ) * d n

variable {ω : ℕ → ℝ} {g : ℝ} {b d β : ℕ → ℂ}

theorem energy_iff (hw : ∀ n, 0 < ω n)
    (hd : Summable fun n => g^2 / (ω n)^2 * ‖d n‖^2) :
    FiniteEnergy ω (fun n => β n + shift ω g d n) ↔ FiniteEnergy ω β := by sorry

theorem kinetic (hw : ∀ n, 0 < ω n) (g : ℝ) (b d β : ℕ → ℂ) (n : ℕ) :
    β n + b n = (β n + shift ω g d n) + coupling ω g b d n / (ω n : ℂ) := by sorry

theorem potential (hw : ∀ n, 0 < ω n) (hb : FiniteEnergy ω β)
    {I : ℝ} (hd : HasSum (fun n => g^2 / (ω n)^2 * ‖d n‖^2) I) (dry : ℝ) :
    Summable (fun n => 2*g * (β n * conj (d n)).re) ∧
    dry + (∑' n, ω n^2 * ‖β n‖^2) + (∑' n, 2*g * (β n * conj (d n)).re) =
      (dry-I) + ∑' n, ω n^2 * ‖β n + shift ω g d n‖^2 := by sorry

def Domain (ω : ℕ → ℝ) (y : ℕ → ℂ) : Prop :=
  Summable (fun n => (ω n ^ 2)^2 * ‖y n‖^2)

theorem domain_iff (g : ℝ) (hw : ∀ n, 0 < ω n)
    (hd : Summable fun n => ‖d n‖^2) :
    Domain ω (fun n => β n + shift ω g d n) ↔ Domain ω β := by sorry

theorem weighted_summable {l : ℝ} (hl : 0 < l) (hw : ∀ n, l ≤ ω n)
    (g : ℝ) (hd : Summable fun n => ‖d n‖^2) :
    Summable (fun n => g^2 / (ω n)^2 * ‖d n‖^2) := by sorry

theorem effective {l : ℝ} (hl : 0 < l) (hw : ∀ n, l ≤ ω n)
    (g : ℝ) (hb : Summable fun n => ‖b n‖^2) (hd : Summable fun n => ‖d n‖^2) :
    Summable fun n => ‖coupling ω g b d n / (ω n : ℂ)‖^2 := by sorry

end Shear
end Sloshing
end

/-! ## PhysicalModal -/

section
namespace Sloshing.PhysicalModal
open Sloshing.Modal Sloshing.Modal.Troesch MeasureTheory
open scoped RealInnerProductSpace Real

def coordinate (u v b x y _z : ℝ) := u * x + v * y - b

def depthProduct (u v b x y z : ℝ) := coordinate u v b x y z * (-z)

theorem product_gradients {u v : ℝ} (he : u ^ 2 + v ^ 2 = 1) (b x y z : ℝ) :
    depthProduct u v b x y 0 = 0 ∧
    dx (depthProduct u v b) x y z = u * (-z) ∧
    dy (depthProduct u v b) x y z = v * (-z) ∧
    dz (depthProduct u v b) x y z = -coordinate u v b x y z ∧
    flux (coordinate u v b) (coordinate u v b) x y z = 1 ∧
    flux (coordinate u v b) (depthProduct u v b) x y z = -z := by sorry

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : E →L[ℝ] H}

theorem impulse {X W : E} {u v b : ℝ} (he : u ^ 2 + v ^ 2 = 1)
    {μ : Measure Point} [IsFiniteMeasure μ] (hm : μ ≠ 0)
    (hd : ∀ᵐ p ∂μ, p.2.2 < 0) (hi : Integrable (fun p => -p.2.2) μ)
    {ν : Measure (ℝ × ℝ)}
    (ht : ‖T W‖ ^ 2 = ∫ p, depthProduct u v b p.1 p.2 0 ^ 2 ∂ν)
    (hxx : ⟪X, X⟫ = ∫ p, flux (coordinate u v b) (coordinate u v b) p.1 p.2.1 p.2.2 ∂μ)
    (hxw : ⟪X, W⟫ = ∫ p, flux (coordinate u v b) (depthProduct u v b) p.1 p.2.1 p.2.2 ∂μ) :
    T W = 0 ∧ ‖X‖ ^ 2 = μ.real Set.univ ∧
    ⟪X, W⟫ = (∫ p, -p.2.2 ∂μ) ∧ 0 < ⟪X, W⟫ ∧
    0 < ‖T.ker.starProjection X‖ ^ 2 := by sorry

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
      (P = ρ * V - D.first * (ρ * I) ↔ TraceEigen T X D.first) := by sorry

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
          ∀ n, b < D.rate n → D.mass n = 0)) := by sorry

theorem Steklov.invariance (S U : Steklov T) {X : E} {ρ : ℝ} (hx : T X ≠ 0) (hρ : 0 < ρ) :
    ∃ D F : Modes, D.rate = S.rate ∧ D.mass = S.modalMass X ρ ∧
      F.rate = U.rate ∧ F.mass = U.modalMass X ρ ∧
      (∀ a, D.block a = F.block a) ∧ D.first = F.first ∧
      D.fundamental = F.fundamental ∧ D.second = F.second := by sorry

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
        vol a R / moment R = 4 / (3 * R) ∧ a = 1 / R) := by sorry

open Sloshing.Modal.Compartments

omit [CompleteSpace E] in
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
      (ρ * inertia ν (fun p => u * p.1 + v * p.2) b) := by sorry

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
      (∑ j, (D j).fundamental / (D j).first) ≤ ρ * localSum m f := by sorry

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
      D.first * (4 * D.compliance - D.total) / (4 - D.first) = D.fundamental := by sorry

end Sloshing.PhysicalModal
end

/-! ## Assembly -/

section
open MeasureTheory Set Filter Topology
namespace Sloshing
namespace Assembly
open Connected Disk
open scoped InnerProductSpace
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {c : Cylinder ι} {i : ι} {γ r : ℝ}

theorem disk_kernel (e : HilbertBasis ι ℂ E)
    (hk : ∀ j, j ≠ i → c.k i < c.k j) (hg : 0 < γ)
    (hr : -(γ / (c.mode i).C) < r) (hz : diskTest (c.mode i) γ r = 0)
    {A : E →L[ℂ] E} (hs : A.toLinearMap.IsSymmetric)
    (diag : ∀ j, A (e j) = ((diskTest (c.mode j) γ r / (c.mode j).free : ℝ) : ℂ) • e j)
    (v : E) (hv : A v = 0) : ∃ a : ℂ, v = a • e i := by sorry

variable [CompleteSpace E]

theorem nearby {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (C : Connected.Class X E) (j : ℝ → X)
    (R : E →L[ℂ] E) (G : E →L[ℂ] H) (K : ℝ → H →L[ℂ] H)
    (e : HilbertBasis ι ℂ E)
    (hk : ∀ q, q ≠ i → c.k i < c.k q) (hg : 0 < γ)
    (hr : r ∈ Ioo (-(γ / (c.mode i).C)) 0) (hz : diskTest (c.mode i) γ r = 0)
    (hd : deriv (diskTest (c.mode i) γ) r < 0)
    (hR : IsSelfAdjoint R) (hc : IsCompactOperator R)
    (hl : Tendsto K (𝓝[>] 0) (𝓝 (K 0))) (hs : ∀ ε ≥ 0, IsSelfAdjoint (K ε))
    (h0 : IsCompactOperator (K 0)) (hn : ‖K 0‖ ≤ (c.mode i).C / γ)
    (diag : ∀ᶠ s in 𝓝 r, ∀ q, Schur.operator R G c.g γ (K 0,s) (e q) =
      ((diskTest (c.mode q) γ s / (c.mode q).free : ℝ) : ℂ) • e q)
    (bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C.spread (j ε) ≤ (c.mode i).ratio)
    (matchOp : ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 r, p.2 ∈ C.regular (j p.1) γ ∧
      C.operator (j p.1) γ p.2 = Schur.operator R G c.g γ (K p.1, p.2)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), C.spread (j ε) ∈ spreads C ∧ C.spread (j ε) ≤ (c.mode i).ratio := by sorry

end Assembly
end Sloshing
end

/-! ## Gap -/

section
namespace Sloshing.Gap
open Filter Topology Set MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ComplexOrder CStarAlgebra NNReal
variable {E H D V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

structure Comparison (J : E →L[ℂ] H) (c : Disk.Cylinder ι) (D V : Type*)
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  extend : H →ₗᵢ[ℂ] D
  basis : HilbertBasis (Option ι) ℂ D
  inclusion : E →ₗᵢ[ℂ] V
  tests : ι → V
  ortho : Orthonormal ℂ tests
  mode : ∀ w i, ⟪basis (some i), extend (J w)⟫_ℂ =
    (Real.sqrt (c.mode i).C : ℂ) * ⟪tests i, inclusion w⟫_ℂ

variable {J : E →L[ℂ] H} {c : Disk.Cylinder ι} {i₁ : ι} {γ t u : ℝ}

def first (J : E →L[ℂ] H) : ℝ := (‖J‖ ^ 2)⁻¹

variable {x y : E}

def fullSpectrum (J : E →L[ℂ] H) (γ : ℝ) : Set ℝ :=
  {s | ¬ IsUnit (1 + (s : ℂ) • ((γ : ℂ)⁻¹ • Master.compliance J))}

open Metric
open scoped ContDiff

abbrev Space := EuclideanSpace ℝ (Fin 3)

abbrev Face := EuclideanSpace ℝ (Fin 2)

def bump : ContDiffBump (0 : Space) := ⟨1, 2, by norm_num, by norm_num⟩

def cutoff (e : ℝ) (p : Space) : ℝ := 1 - bump (e⁻¹ • p)

variable {e R : ℝ} {p : Space}

def density (e : ℝ) (p : Space) := ‖fderiv ℝ (cutoff e) p‖ ^ 2

def trialEnergy (Ω : Set Space) (e : ℝ) := ∫ p in Ω, density e p

def plane (q : Face) : Space := !₂[q 0, q 1, 0]

def screen (R e : ℝ) : Set Face := ball 0 R \ ball 0 e

def jumpMass (R e : ℝ) := ∫ q in screen R e, cutoff e (plane q) ^ 2

def Gluing (J : E →L[ℂ] H) (Ω : Set Space) (R e : ℝ) : Prop :=
  MeasurableSet Ω ∧
  ∀ f : Space → ℝ, ContDiff ℝ ∞ f → (∀ q : Face, ‖q‖ ≤ e → f (plane q) = 0) →
    ∃ w : E, ‖w‖ ^ 2 = ∫ p in Ω, ‖fderiv ℝ f p‖ ^ 2 ∧
      ‖J w‖ ^ 2 = ∫ q in screen R e, f (plane q) ^ 2

section Family
variable {A B : ℝ → Type*}
  [∀ r, NormedAddCommGroup (A r)] [∀ r, InnerProductSpace ℂ (A r)]
  [∀ r, CompleteSpace (A r)]
  [∀ r, NormedAddCommGroup (B r)] [∀ r, InnerProductSpace ℂ (B r)]
  [∀ r, CompleteSpace (B r)]
  {T : ∀ r, A r →L[ℂ] B r} {Ω : Set Space}
open Asymptotics

omit [∀ r, CompleteSpace (A r)] [∀ r, CompleteSpace (B r)] in
theorem first_relaxation (hR : 0 < R)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), Gluing (T r) Ω R r) (hg : 0 < γ) :
    (fun r => γ * first (T r)) =O[𝓝[>] (0 : ℝ)] (fun r => r) ∧
    Tendsto (fun r => γ * first (T r)) (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ r in 𝓝[>] (0 : ℝ), T r ≠ 0 ∧ 0 < γ * first (T r) := by sorry

theorem full_gap (hk : ∀ i, c.k i₁ ≤ c.k i) (hR : 0 < R)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), Gluing (T r) Ω R r)
    (hc : ∀ᶠ r in 𝓝[>] (0 : ℝ), IsCompactOperator (T r) ∧
      Nonempty (Comparison (T r) c D V)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ, 0 < γ →
      0 < γ * first (T r) ∧ γ * first (T r) < γ / (c.mode i₁).C ∧
      IsGreatest (fullSpectrum (T r) γ) (-(γ * first (T r))) ∧
      Disjoint (Ioo (-(γ / (c.mode i₁).C)) (-(γ * first (T r)))) (fullSpectrum (T r) γ) := by sorry

end Family
end Sloshing.Gap
end

/-! ## Uniform -/

section
namespace Sloshing.Uniform
open Filter Topology Set ContinuousLinearMap
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : ℝ → E →L[ℂ] E} {s : ℝ} {down : Bool}

def Sign (down : Bool) (d : ℝ) : Prop := if down then d < 0 else 0 < d

structure Simple (T : ℝ → E →L[ℂ] E) (s : ℝ) (down : Bool) : Prop where
  symm : (T s).toLinearMap.IsSymmetric
  diff : DifferentiableAt ℝ T s
  isolated : ∀ᶠ t in 𝓝[≠] s, ∀ v, T t v = 0 → v = 0
  witness : ∃ v ≠ 0, T s v = 0 ∧ Sign down (deriv (Connected.test T v) s) ∧
    ∀ u, T s u = 0 → ∃ a : ℂ, u = a • v

def AtRoot (A : ℝ × ℝ → ℝ → E →L[ℂ] E) (γ r : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ q : ℝ → ℝ × ℝ, q 0 = (γ, 0) → ContinuousAt q 0 →
    ∃ e b, Schur.DiskLimit (fun t => A (q t)) e b r f

variable {A : ℝ × ℝ → ℝ → E →L[ℂ] E} {γ r : ℝ} {f : ℝ → ℝ}

def Ordered (P : ℝ → Bool → Prop) (τ σ : ℝ) : Prop :=
  ∃ x y z : ℝ, -τ < x ∧ x < y ∧ y < z ∧ z < -σ ∧ z < 0 ∧
    P x false ∧ P y true ∧ P z false

open Disk (Mode low high poly)
open Connected (diskTest)

def interval (m : Mode) : Set ℝ :=
  Ioo (low m.freqSq m.ratio m.C) (high m.freqSq m.ratio m.C)

variable {m : Mode} {small : ℝ → ℝ} {J : Set ℝ}

def DiskData (A : ℝ × ℝ → ℝ → E →L[ℂ] E) (m : Mode) (γ : ℝ) : Prop :=
  ∀ r, Coincidence.Root m γ r → AtRoot A γ r (diskTest m γ)

section Sectors
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {B : ℝ → F →L[ℂ] F}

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
        (γ / m.C) (γ * small ε) := by sorry

omit [CompleteSpace E] in
theorem full_space {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {τ σ : ℝ} {spectrum : Set ℝ} {P : ℝ → W →L[ℂ] W}
    (h : Ordered (fun s d => s ∉ spectrum ∧ Simple T s d ∧ Simple B s d) τ σ)
    (U : E →ₗᵢ[ℂ] W) (V : F →ₗᵢ[ℂ] W) (ho : ∀ v w, ⟪U v, V w⟫_ℂ = 0)
    (he : ∀ t ∈ Ioo (-τ) (-σ),
      (∀ v, P t (U v) = U (T t v)) ∧ (∀ w, P t (V w) = V (B t w))) :
    Ordered (fun s d => s ∉ spectrum ∧ ∃ v w, v ≠ 0 ∧ w ≠ 0 ∧ ⟪v, w⟫_ℂ = 0 ∧
      P s v = 0 ∧ P s w = 0 ∧ Sign d (deriv (Connected.test P v) s) ∧
      Sign d (deriv (Connected.test P w) s)) τ σ ∧ Connected.Negative P spectrumᶜ := by sorry

end Sectors
section Resolvent
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R : E →L[ℂ] E) (G : E →L[ℂ] H) (g : ℝ)

def pencil (K : ℝ → H →L[ℂ] H) (p : ℝ × ℝ) (s : ℝ) : E →L[ℂ] E :=
  Schur.operator R G g p.1 (p.1⁻¹ • K |p.2|, s)

variable {K : ℝ → H →L[ℂ] H} {R G g}

def fluxSq (m : Mode) : ℝ := (m.free - m.rigid) / (m.C * m.free)

end Resolvent
end Sloshing.Uniform
end

/-! ## Annulus -/

section
open MeasureTheory Set Filter Topology
namespace Sloshing
namespace Annulus
open Disk Connected
open scoped InnerProductSpace
variable {ι κ E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : Cylinder ι} {i : ι} (e : HilbertBasis ι ℂ E)
    {R : E →L[ℂ] E} {G : E →L[ℂ] H} {K : ℝ → H →L[ℂ] H}
    {a b : ℝ}

theorem diagonal (hk : ∀ q, q ≠ i → c.k i < c.k q)
    (hn : ‖K 0‖ ≤ (c.mode i).C)
    (hdiag : ∀ q, R (e q) = (c.mode q).free⁻¹ • e q)
    (hw : ∀ q, K 0 (G (e q)) = (c.mode q).C • G (e q))
    (hf : ∀ q, ContinuousLinearMap.adjoint G (G (e q)) = Uniform.fluxSq (c.mode q) • e q)
    {γ s : ℝ} (hg : 0 < γ) (hs : s ∈ Ioo (-(γ / (c.mode i).C)) 0) (q : ι) :
    Uniform.pencil R G c.g K (γ,0) s (e q) =
      ((diskTest (c.mode q) γ s / (c.mode q).free : ℝ) : ℂ) • e q := by sorry

variable {A B : ℝ → Type*}
  [∀ r, NormedAddCommGroup (A r)] [∀ r, InnerProductSpace ℂ (A r)] [∀ r, CompleteSpace (A r)]
  [∀ r, NormedAddCommGroup (B r)] [∀ r, InnerProductSpace ℂ (B r)] [∀ r, CompleteSpace (B r)]
  {T : ∀ r, A r →L[ℂ] B r}
  {D V : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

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
        (γ / (c.mode i).C) (γ * Gap.first (T ε)) := by sorry

end Annulus
end Sloshing
end

/-! ## Shore -/

section
namespace Sloshing.Shore
open MeasureTheory Set Filter Sloshing.Thomson
open scoped Topology RealInnerProductSpace InnerProductSpace InnerProduct
section Ramps
variable {a b δ : ℝ} {J f v : ℝ → ℝ}

def Test (δ : ℝ) (v : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval v 0 δ ∧ v δ = 0 ∧
    IntervalIntegrable (fun t => deriv v t ^ 2) volume 0 δ

def Weak (δ : ℝ) (J f : ℝ → ℝ) : Prop :=
  ∀ v, Test δ v →
    (∫ t in (0:ℝ)..δ, J t * (-deriv v t)) = ∫ t in (0:ℝ)..δ, f t * v t

def pulse (a b : ℝ) := (Ioc a b).indicator (fun _ => (b-a)⁻¹)

def ramp (a b t : ℝ) := 1 - primitive (pulse a b) t

def RampTests (δ : ℝ) (J f : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → b ≤ δ →
    (∫ t in (0:ℝ)..δ, J t * (-deriv (ramp a b) t)) = ∫ t in (0:ℝ)..δ, f t * ramp a b t

end Ramps
section Equation
variable {a b δ D : ℝ} {ρ A V J f v : ℝ → ℝ}

def Admissible (D : ℝ) (ρ A V v : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval v 0 D ∧
  IntervalIntegrable (fun t => ρ t * v t ^ 2) volume 0 D ∧
  IntervalIntegrable (fun t => A t * deriv v t ^ 2) volume 0 D ∧
  IntervalIntegrable (fun t => V t * v t ^ 2) volume 0 D

def Equation (D : ℝ) (ρ A V J f : ℝ → ℝ) : Prop :=
  ∀ v, Admissible D ρ A V v →
    (∫ t in (0:ℝ)..D, J t * (-deriv v t)) = ∫ t in (0:ℝ)..D, f t * v t

end Equation

structure Law where
  δ : ℝ
  α : ℝ
  k : ℝ
  H : ℝ
  c : ℝ
  S : ℝ
  ℓ : ℝ
  U : ℝ
  m : ℕ
  width : 0 < δ
  lower : 1/2 ≤ α
  upper : α < 1
  wave : 0 ≤ k
  ceiling : 0 < H
  depth : 0 < c
  slope : 0 ≤ S
  jac : 0 < ℓ
  range : ℓ ≤ U

def matched (k h : ℝ) : ℝ := if k = 0 then h else weight k h

namespace Law
variable (p : Law)

def K := (1 + p.k * p.H) / p.c

def C := 2 * (p.S ^ 2 * p.K) / p.ℓ

def M := (p.U ^ 2 + ((p.m:ℝ) ^ 2 * p.H / p.ℓ) ^ 2) / p.ℓ

def cost (ρ h s j : ℝ) := 2 * ρ * ((s * j)^2 * (A2 (p.k*h) / matched p.k h))

end Law

structure Collar (p : Law) where
  ρ : ℝ → ℝ
  h : ℝ → ℝ
  s : ℝ → ℝ
  w : ℝ → ℝ
  j : ℝ → ℝ
  ψ : ℝ → ℝ
  u : ℝ → ℝ
  measρ : Measurable ρ
  meash : Measurable h
  meass : Measurable s
  measw : Measurable w
  measj : Measurable j
  measψ : Measurable ψ
  measu : Measurable u
  bounds : ∀ᵐ d ∂volume.restrict (Ioc 0 p.δ),
    p.ℓ ≤ ρ d ∧ ρ d ≤ p.U ∧ p.c * d^p.α ≤ h d ∧ h d ≤ p.H ∧
    |s d| ≤ p.S * d^(p.α-1) ∧ 0 < w d ∧ w d ≤ h d
  current : IntervalIntegrable (fun d => ρ d * j d) volume 0 p.δ
  surface : IntervalIntegrable (fun d => ρ d * (ψ d ^ 2 + u d ^ 2)) volume 0 p.δ

namespace Collar
variable {p : Law} (z : Collar p)

def J (d : ℝ) := z.ρ d * z.j d

def V (d : ℝ) := (p.m:ℝ)^2 * z.w d / z.ρ d

def f (d : ℝ) := z.ρ d * z.ψ d - z.V d * z.u d

def e (d : ℝ) := p.cost (z.ρ d) (z.h d) (z.s d) (z.j d)

def mass := ∫ d in (0:ℝ)..p.δ, z.ρ d * (z.ψ d ^ 2 + z.u d ^ 2)

def Solves (D : ℝ) : Prop :=
  p.δ ≤ D ∧ IntervalIntegrable z.ρ volume 0 D ∧
  IntervalIntegrable (fun d => z.ρ d * z.w d) volume 0 D ∧
  Equation D z.ρ (fun d => z.ρ d * z.w d) z.V z.J z.f

end Collar
section Columns

def shape (k : ℝ) := if k = 0 then Lift.linear else Lift.hyperbolic k

def full (k h n q ψ : ℝ) := ∫ y in (0:ℝ)..h,
  n^2 * ((shape k).Z h y)^2 + ((shape k).B h y * ψ - (shape k).D h y * q)^2

namespace Collar
variable {p : Law} (z : Collar p)

def columnCost (n : ℝ → ℝ) (d : ℝ) :=
  z.ρ d * full p.k (z.h d) (n d) (z.s d * z.j d) (z.ψ d)

def regular (n : ℝ → ℝ) (d : ℝ) :=
  (1+p.k*p.H) * (z.ρ d * (n d ^ 2 / z.w d)) + p.H * (z.ρ d * z.ψ d ^ 2)

end Collar
end Columns

structure Bank (p : Law) where
  z : Collar p
  D : ℝ
  solve : z.Solves D
  n : ℝ → ℝ
  meas : Measurable n
  energy : IntegrableOn (fun d => z.ρ d * (n d ^ 2 / z.w d)) (Ioc 0 p.δ)

def Law.hardyFactor (p : Law) := p.C * (4 / (1-p.α)^2 * p.δ^p.α * p.M)

namespace Bank
variable {p : Law} (b : Bank p)

def total := ∫ d in Ioc 0 p.δ, b.z.columnCost b.n d

def regular := ∫ d in Ioc 0 p.δ, b.z.regular b.n d

theorem bound : b.total ≤ b.regular + p.hardyFactor * b.z.mass := by sorry

end Bank
section Sector
variable {F G V : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem sector (Q : F →ₗ[ℝ] G) (p : Law) {B L : ℝ} (hb : 0 ≤ B) (hl : 0 ≤ L)
    (parts : ∀ x, ∃ (b : Bank p) (I : ℝ), ‖Q x‖^2 = I + b.total ∧
      I + b.regular ≤ B * ‖x‖^2 ∧ b.z.mass ≤ L * ‖x‖^2) :
    ∃ A : F →L[ℝ] F, A.IsPositive ∧ IsSelfAdjoint A ∧
      ∀ x, ⟪A x, x⟫_ℝ = ‖Q x‖^2 := by sorry

theorem canal (Q : F →ₗ[ℝ] G) (p q : Law) {B L N : ℝ}
    (hb : 0 ≤ B) (hl : 0 ≤ L) (hn : 0 ≤ N)
    (parts : ∀ x, ∃ (a : Bank p) (b : Bank q) (I : ℝ), ‖Q x‖^2 = I + a.total + b.total ∧
      I + a.regular + b.regular ≤ B * ‖x‖^2 ∧
      a.z.mass ≤ L * ‖x‖^2 ∧ b.z.mass ≤ N * ‖x‖^2) :
    ∃ A : F →L[ℝ] F, A.IsPositive ∧ IsSelfAdjoint A ∧
      ∀ x, ⟪A x, x⟫_ℝ = ‖Q x‖^2 := by sorry

end Sector
section Coordinates
variable {δ R : ℝ} {j ψ w u : ℝ → ℝ}

theorem radial (m : ℕ) (hδ : 0 < δ)
    (hj : IntervalIntegrable (fun d => (R-d) * j (R-d)) volume 0 δ)
    (hf : IntervalIntegrable
      (fun d => (R-d) * ψ (R-d) - (m:ℝ)^2 * w (R-d) / (R-d) * u (R-d)) volume 0 δ)
    (h : RampTests δ (fun d => (R-d) * j (R-d))
      (fun d => (R-d) * ψ (R-d) - (m:ℝ)^2 * w (R-d) / (R-d) * u (R-d))) :
    ∀ᵐ d ∂volume.restrict (Ioc 0 δ), (R-d) * j (R-d) =
      ∫ r in (R-d)..R, r * ψ r - (m:ℝ)^2 * w r / r * u r := by sorry

theorem Collar.abs_current {p : Law} (z : Collar p) (h : RampTests p.δ z.J z.f) :
    ∀ᵐ d ∂volume.restrict (Ioc 0 p.δ), |z.j d| ≤
      (∫ t in (0:ℝ)..d, |z.f t|) / p.ℓ := by sorry

end Coordinates
end Sloshing.Shore
end

/-! ## Infinite -/

section
namespace Sloshing.Infinite
open Sloshing.Vehicle Sloshing.Galerkin Matrix Filter Topology Finset
variable {I : Type} {x : ℕ → ℝ} {n k r : ℕ}

abbrev State (I : Type) := (I → ℝ) × (ℕ → ℝ)

abbrev Sq (u : ℕ → ℝ) : Prop := Summable (fun i => (u i)^2)

abbrev RowsSq (b : ℕ → I → ℝ) : Prop := ∀ j, Sq (fun i => b i j)

section Domains
variable {u v w : ℕ → ℝ}

def Weighted (w u : ℕ → ℝ) : Prop := Summable (fun i => |w i| * (u i)^2)

def OperatorDom (x : ℕ → ℝ) (p : State I) : Prop :=
  Sq p.2 ∧ Sq (fun i => x i * p.2 i)

variable [Fintype I] {b : ℕ → I → ℝ}

def velocity (b : ℕ → I → ℝ) (p : State I) (i : ℕ) := b i ⬝ᵥ p.1 + p.2 i

end Domains
variable [Fintype I] {A R : Square I} {b : ℕ → I → ℝ}

def massPair (A : Square I) (b : ℕ → I → ℝ) (p q : State I) : ℝ :=
  p.1 ⬝ᵥ A *ᵥ q.1 + ∑' i, velocity b p i * velocity b q i

section Pencil

def rigidMass (A : Square I) (b : ℕ → I → ℝ) (q : State I) (j : I) : ℝ :=
  (A *ᵥ q.1) j + ∑' i, b i j * velocity b q i

def Pencil (A R : Square I) (b : ℕ → I → ℝ) (x : ℕ → ℝ) (z : ℝ) (q : State I) : Prop :=
  OperatorDom x q ∧ R *ᵥ q.1 = z • rigidMass A b q ∧
    ∀ i, x i * q.2 i = z * velocity b q i

theorem passive (A R : Square I) (b : ℕ → I → ℝ) (x : ℕ → ℝ)
    (n : ℕ) (hb : b n = 0) :
    ∃ q : State I, q ≠ 0 ∧ q.1 = 0 ∧ q.2 n = 1 ∧ Pencil A R b x (x n) q := by sorry

end Pencil
section Shear
variable {d : ℕ → I → ℝ} {g : ℝ}

def shiftRows (x : ℕ → ℝ) (g : ℝ) (d : ℕ → I → ℝ) : ℕ → I → ℝ :=
  fun i => (g / x i) • d i

def corrected (x : ℕ → ℝ) (g : ℝ) (b d : ℕ → I → ℝ) : ℕ → I → ℝ :=
  b - shiftRows x g d

end Shear
section Original
variable {D : Square I} {d : ℕ → I → ℝ} {g z : ℝ}

def Static (D R : Square I) (x : ℕ → ℝ) (g : ℝ) (d : ℕ → I → ℝ) : Prop :=
  ∀ j k, HasSum (fun i => g^2 / x i * (d i j * d i k)) (D j k - R j k)

def Original (A D : Square I) (b d : ℕ → I → ℝ) (x : ℕ → ℝ) (g z : ℝ)
    (p : State I) : Prop :=
  OperatorDom x p ∧
  (∀ j, (D *ᵥ p.1) j + ∑' i, g * d i j * p.2 i = z * rigidMass A b p j) ∧
  ∀ i, x i * p.2 i + g * (d i ⬝ᵥ p.1) = z * velocity b p i

end Original
section Physical
variable {A D : Square Six} {K : Square Three} {b d : ℕ → Six → ℝ} {g : ℝ}

theorem original_zero (hb : RowsSq b) (hd : RowsSq d) (hx : ∀ i, 0 < x i)
    (ho : Monotone x) (hk : K.PosDef) (hs : Static D (restoring K) x g d)
    (hc : ∀ i (j : Three), d i (.inl j) = 0) (p : State Six) :
    Original A D b d x g 0 p ↔ ∃ c : Three → ℝ, p = (Sum.elim c 0, 0) := by sorry

end Physical
end Sloshing.Infinite
end

/-! ## Mechanical -/

section
open MeasureTheory Set Filter Topology
namespace Sloshing
namespace Mechanical
open Vehicle Sloshing.Infinite Filter Matrix

structure Basis {I : Type} [Fintype I] (A R : Square I) (b : ℕ → I → ℝ)
    (x : ℕ → ℝ) where
  value : ℕ → ℝ
  order : Monotone value
  modes : ℕ → State I
  strong : ∀ n, Pencil A R b x (value n) (modes n)
  orthogonal : ∀ n j, massPair A b (modes n) (modes j) = if n = j then 1 else 0
  complete : ∀ p : State I, Sq p.2 → Weighted x p.2 →
    HasSum (fun n => massPair A b p (modes n) ^ 2) (massPair A b p p)

variable {x : ℕ → ℝ}

theorem cyclic {dry impulse zhuk surface : Square Three} {ρ g : ℝ}
    {b : ℕ → Three → ℝ} (_hg : 0 < g) (_hρ : 0 < ρ)
    (s : Basis (dry + impulse) 0 b x) (ha : (dry + impulse).PosDef)
    (hx : ∀ i, 0 < x i) (ho : Monotone x) (hu : Tendsto x atTop atTop)
    (hm : Moments (dry + impulse) (dry + zhuk) ((ρ / g) • surface) b x) :
    (∀ j : Three, s.value j = 0) ∧ (∀ i, x i ≤ s.value (3+i)) ∧
    HasProd (fun i => s.value (3+i) / x i) ((dry + zhuk).det / (dry + impulse).det) ∧
    HasSum (fun i => (x i)⁻¹ - (s.value (3+i))⁻¹) (ρ / g * ((dry + zhuk)⁻¹ * surface).trace) := by sorry

theorem restored {dry impulse D : Square Six} {K zhuk : Square Three}
    {b d : ℕ → Six → ℝ} {g : ℝ} (_hg : 0 < g)
    (hb : RowsSq b) (hd : RowsSq d)
    (hx : ∀ i, 0 < x i) (ho : Monotone x) (hu : Tendsto x atTop atTop)
    (ha : (dry + impulse).PosDef) (hk : K.PosDef)
    (hs : Static D (restoring K) x g d) (hc : ∀ i (j : Three), d i (.inl j) = 0)
    (hm : ∀ i j : Three, HasSum (fun k => b k (.inl i) * b k (.inl j))
      (zhuk i j - cyclicBlock impulse i j))
    (s : Basis (dry + impulse) (restoring K) (corrected x g b d) x) :
    (∀ p, Original (dry + impulse) D b d x g 0 p ↔ ∃ q : Three → ℝ, p = (Sum.elim q 0, 0)) ∧
    (∀ z, (∃ p ≠ 0, Original (dry + impulse) D b d x g z p) ↔ ∃ i, s.value i = z) ∧
    (∀ j : Three, s.value j = 0) ∧ (∀ i, 0 < s.value (3+i)) ∧
    Tendsto s.value atTop atTop ∧ (∀ i, x i ≤ s.value (6+i)) ∧
    ∃ p, HasProd (fun i => s.value (6+i) / x i) p ∧
      (∏ j : Three, s.value (3+j.val)) * p =
        (cyclicBlock dry + zhuk).det * K.det / (dry + impulse).det := by sorry

end Mechanical
end Sloshing
end

/-! ## Dark -/

section
namespace Sloshing.Dark
open ContinuousLinearMap Filter MeasureTheory Set
open scoped InnerProductSpace Topology ENNReal
section Transmission
variable {V E H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def inverseTrace (T : V →L[ℂ] E) (A : V →L[ℂ] V) : E →L[ℂ] E :=
  T ∘L Ring.inverse A ∘L adjoint T

def Pairing (A : V →L[ℂ] V) (J : V →L[ℂ] H) (Q : H → H) : Prop :=
  Q 0 = 0 ∧ ∀ v w, ⟪v, A w⟫_ℂ = ⟪v, w⟫_ℂ + ⟪J v, Q (J w)⟫_ℂ

def space (T : V →L[ℂ] E) (J : V →L[ℂ] H) (lam : ℝ) : Submodule ℂ E :=
  (Master.compliance T - (lam : ℂ)⁻¹ • (1 : E →L[ℂ] E)).ker ⊓ (J ∘L adjoint T).ker

variable {T : V →L[ℂ] E} {J : V →L[ℂ] H} {Q : H → H} {A : V →L[ℂ] V}
  {lam : ℝ} {u : E}

theorem kernel_of_jump {X : Type*} [MeasurableSpace X] {σ : Measure X}
    (h : Pairing A J Q) (ha : IsUnit A) (hl : 0 < lam)
    {r : ℝ} (hr : 0 < r) (γ L : X → ℝ) (hg : ∀ᵐ x ∂σ, 0 < γ x)
    (j : H → X → ℂ) (sep : ∀ v, j v =ᵐ[σ] 0 → v = 0)
    (loss : ∀ v, let d := fun x => γ x / (γ x ^ 2 + r ^ 2 * L x ^ 2) * ‖j v x‖ ^ 2
                 Integrable d σ ∧ (⟪v, Q v⟫_ℂ).im = -r * ∫ x, d x ∂σ) :
    (1 - (lam : ℂ) • inverseTrace T A).ker = space T J lam := by sorry

variable [CompleteSpace H] {K S : H →L[ℂ] H} {C : V →L[ℂ] H} {s : ℂ}

theorem surface_reduces (hK : K.IsPositive) (hs : s ∈ Complex.slitPlane)
    (hS : IsSelfAdjoint S) (hsq : S ∘L S = K) (hl : 0 < lam) :
    Dissipation.DarkSpace (space T (S ∘L C) lam) (Response.surface K C T s) lam := by sorry

theorem surface_kernel (hK : K.IsPositive) (hs : s.im ≠ 0)
    (hS : IsSelfAdjoint S) (hsq : S ∘L S = K) (hl : 0 < lam) :
    (1 - (lam : ℂ) • Response.surface K C T s).ker = space T (S ∘L C) lam := by sorry

omit [CompleteSpace H] in
theorem pressure_force (h : Pairing A J Q) (ha : IsUnit A)
    (L : ℂ → E →L[ℂ] E) (hL : L s = inverseTrace T A)
    (x φ : V) (y : E) (X : ℂ) (wall screen : V →L[ℂ] ℂ)
    {M ρ g : ℝ} (hg : 0 < g) (hm : M = ρ * ‖x‖ ^ 2) (hx : J x = 0)
    (weak : ∀ v, ⟪v, A φ⟫_ℂ = ⟪v, x⟫_ℂ - ⟪T v, y⟫_ℂ)
    (free : (g : ℂ) • y = s ^ 2 • T φ)
    (div : wall φ + screen φ = ⟪x, φ⟫_ℂ)
    (hs : IsUnit (Dissipation.shifted L g s)) :
    let p := (-(ρ : ℂ) * s ^ 2 * X) • φ
    wall p + screen p = -s ^ 2 * X * Dissipation.mass M ρ g L (T x) s := by sorry

end Transmission
section Boundary
open Real

def regular (f : ℂ → ℂ) : Set ℝ := {x | 0 < x ∧ AnalyticAt ℂ f (x : ℂ)}

def exceptional (f : ℂ → ℂ) : Set ℝ := Ioi 0 \ regular f

def loss (f : ℂ → ℂ) : ℝ → ℝ := (regular f).indicator fun x => (f x).im

structure Boundary (ν : Measure ℝ) (f : ℂ → ℂ) : Prop where
  positive : ∀ᵐ x ∂ν, 0 < x
  test : ∀ g : ℝ → ℝ, Continuous g → IsCompact (tsupport g) → tsupport g ⊆ Ioi 0 →
    Integrable g ν ∧ Tendsto
      (fun ε : ℝ => ∫ x : ℝ, g x * (2 / π * (f (x + Complex.I * ε)).im))
      (𝓝[>] 0) (𝓝 (∫ x, g x ∂ν))

variable {ν : Measure ℝ} {f : ℂ → ℂ}

theorem Boundary.off (b : Boundary ν f) {P : Set ℝ} (hc : P.Countable)
    (he : exceptional f ⊆ P) :
    ν.restrict Pᶜ = Dissipation.smooth (loss f) := by sorry

end Boundary
section Continuation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : Submodule ℂ E} [U.HasOrthogonalProjection] {B : E →L[ℂ] E}
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : V →L[ℂ] E} {K S : H →L[ℂ] H} {C : V →L[ℂ] H} {g lam r : ℝ}

omit [CompleteSpace H] in
instance spaceProjection (T : V →L[ℂ] E) (J : V →L[ℂ] H) (lam : ℝ) :
    (space T J lam).HasOrthogonalProjection := by
  have hc : IsClosed (space T J lam : Set E) :=
    (isClosed_ker (Master.compliance T - (lam : ℂ)⁻¹ • (1 : E →L[ℂ] E))).inter
      (isClosed_ker (J ∘L adjoint T))
  have := hc.completeSpace_coe
  infer_instance

def laplace (w : ℂ) := -Complex.I * w

def normalized (ρ g : ℝ) (L : ℂ → E →L[ℂ] E) (ψ : E) (w : ℂ) : ℂ :=
  ((ρ : ℂ) / g) * ⟪ψ, Dissipation.response L g ψ (laplace w)⟫_ℂ

def frequency (M ρ g : ℝ) (L : ℂ → E →L[ℂ] E) (ψ : E) (w : ℂ) : ℂ :=
  Dissipation.mass M ρ g L ψ (laplace w)

theorem surface_no_singular_continuous (hK : K.IsPositive) (hT : IsCompactOperator T)
    (hS : IsSelfAdjoint S) (hsq : S ∘L S = K)
    (hg : 0 < g) {M ρ : ℝ} {ψ : E} {ν μ : Measure ℝ} [NullSingletonClass μ]
    (b : Boundary ν (frequency M ρ g (Response.surface K C T) ψ))
    (ha : μ ≪ ν) (hs : μ ⟂ₘ volume) : μ = 0 := by sorry

theorem local_frequency (hK : K.IsPositive) (hT : IsCompactOperator T)
    (hS : IsSelfAdjoint S) (hsq : S ∘L S = K)
    (hg : 0 < g) (hr : 0 < r) (hl : 0 < lam) (disp : r ^ 2 = g * lam)
    (M ρ : ℝ) (ψ : E) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (r : ℂ) ∧ ∀ᶠ w in 𝓝[≠] (r : ℂ),
      frequency M ρ g (Response.surface K C T) ψ w =
        ((Dissipation.darkMass ρ lam (space T (S ∘L C) lam) ψ * r : ℝ) : ℂ) /
        (2 * ((r : ℂ) - w)) + G w := by sorry

end Continuation
section Atoms
open Real
variable {f G : ℂ → ℂ} {ν : Measure ℝ} {a r : ℝ}

theorem Boundary.pole_atom (b : Boundary ν f) (hr : 0 < r)
    (hG : AnalyticAt ℂ G (r : ℂ)) (he : ∀ᶠ w in 𝓝[≠] (r : ℂ),
      f w = (a : ℂ) / (2 * (r - w)) + G w) :
    ν {r} = ENNReal.ofReal a := by sorry

end Atoms
end Sloshing.Dark
end

/-! ## Transmission -/

section
namespace Sloshing.Transmission
open ContinuousLinearMap Filter Topology MeasureTheory Master
open scoped InnerProductSpace ENNReal ComplexConjugate
variable {E H F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
variable (K : H →L[ℂ] H) (X : F →L[ℂ] H) (B : F →L[ℂ] E)

def form (s : ℂ) : F →L[ℂ] F :=
  1 + adjoint X ∘L (s • Master.resolvent K s) ∘L X

def surface (s : ℂ) : E →L[ℂ] E :=
  B ∘L Ring.inverse (form K X s) ∘L adjoint B

def scaled (a : ℝ) (s : ℂ) : E →L[ℂ] E := surface K X B (s / a)

def axis (a M ρ g : ℝ) (ψ : E) (t : ℝ) : ℝ :=
  (Dissipation.mass M ρ g (scaled K X B a) ψ (Real.sqrt t)).re

section High
variable {u t : ℝ}
variable {v : F} {T : G →L[ℂ] H} {d : G}
variable {g a : ℝ}

theorem high_limit (hB : Function.Injective B) (hk : compliance T = K) (hx : X v = T d)
    (M ρ : ℝ) (hg : 0 < g) (ha : 0 < a) :
    Tendsto (fun s : ℝ => Dissipation.mass M ρ g (scaled K X B a) (B v) s)
      atTop (𝓝 ((M - ρ * (‖v‖ ^ 2 + energy T d) : ℝ) : ℂ)) := by sorry

end High

theorem branch
    (M ρ g : ℝ) (ψ : E) (hg : 0 < g) :
    ∃ e : ℂ → ℂ, ContinuousAt e 0 ∧ ∀ᶠ w in 𝓝 (0 : ℂ),
      Dissipation.mass M ρ g (surface K X B) ψ (-Complex.I * w) =
      M + (ρ : ℂ) * (‖ψ‖ : ℂ) ^ 2 / g * w ^ 2 +
        (ρ : ℂ) / (g : ℂ) ^ 2 * (‖adjoint B ψ‖ ^ 2 : ℝ) * w ^ 4 +
        Complex.I * (ρ : ℂ) / (g : ℂ) ^ 2 *
          (‖X (adjoint B ψ)‖ ^ 2 : ℝ) * w ^ 5 + w ^ 6 * e w := by sorry

theorem quintic (M ρ g : ℝ) (ψ : E) (hg : 0 < g) :
    ∃ e : ℝ → ℝ, ContinuousAt e 0 ∧ ∀ᶠ w in 𝓝 (0 : ℝ),
      (Dissipation.mass M ρ g (surface K X B) ψ (-Complex.I * Complex.ofReal w)).im =
      ρ / g ^ 2 * ‖X (adjoint B ψ)‖ ^ 2 * w ^ 5 + w ^ 6 * e w := by sorry

theorem interior (hK : K.IsPositive)
    (spec : ∀ y : F, ∃ μ, ScalarMeasure K (X y) μ)
    {ω : ℂ → ℂ} {z : ℂ} (hω : AnalyticAt ℂ ω z) (hw : 0 < (ω z).re)
    (hz : 0 < z.im) {ψ : E} (hψ : ψ ≠ 0) (M : ℝ) {ρ g : ℝ} (hρ : 0 < ρ) (hg : 0 < g) :
    let L := fun t => surface K X B (-Complex.I * ω t)
    IsUnit (Dissipation.pencil L g z) ∧
      AnalyticAt ℂ (Dissipation.interiorMass M ρ g L ψ) z ∧
      0 < (Dissipation.interiorMass M ρ g L ψ z).im := by sorry

theorem resistance_scale {a : ℝ} (ha : 0 < a) (s : ℂ)
    (_hK : K.IsPositive) (_hs : s / a ∈ Complex.slitPlane) :
    surface (Response.scaled K a) (((Real.sqrt a : ℂ)⁻¹) • X) B s = scaled K X B a s := by sorry

variable {M ρ g m : ℝ} {N : ℝ → Measure ℝ} {ψ : E}
variable {v : F} {T : G →L[ℂ] H} {d : G} {a : ℝ}

theorem sum_rules (hB : Function.Injective B) (hk : compliance T = K) (hx : X v = T d)
    (hg : 0 < g) (ha : 0 < a) {ν : Measure ℝ}
    (sp : Dissipation.Spectrum ν (axis K X B a M ρ g (B v)) m) :
    (∫ w, w⁻¹ ∂ν) = ρ * (‖v‖ ^ 2 + energy T d) ∧
    (∫ w, (w ^ 3)⁻¹ ∂ν) = ρ * ‖B v‖ ^ 2 / g := by sorry

theorem fixed_cutoff (hB : Function.Injective B) (hk : compliance T = K) (hx : X v = T d)
    (hg : 0 < g) (sp : ∀ a : ℝ, 0 < a → ∃ b, Dissipation.Spectrum (N a)
      (axis K X B a M ρ g (B v)) b) {ν : Measure ℝ}
    (sr : Dissipation.Spectrum ν (Response.rigid B M ρ g (B v)) m) {c : ℝ} (hc : 0 < c) :
    limsup (fun a => ∫ w in Set.Iic c, w⁻¹ ∂N a) atTop ≤ (∫ w in Set.Iic c, w⁻¹ ∂ν) ∧
    (∫ w in Set.Iic c, w⁻¹ ∂ν) ≤ ρ * ‖v‖ ^ 2 := by sorry

open Response (rates)
variable {μ : Measure ℝ}

theorem darcy (hB : Function.Injective B) (hk : compliance T = K) (hx : X v = T d)
    (hm : ScalarMeasure K (X v) μ) (hρ : 0 ≤ ρ) (hg : 0 < g)
    (sp : ∀ a : ℝ, 0 < a → ∃ b, Dissipation.Spectrum (N a)
      (axis K X B a M ρ g (B v)) b) :
    let Q := Dissipation.profile (ρ * ‖v‖ ^ 2) (rates ρ μ)
    Q.real (Set.Ioi 0) = ρ * energy T d ∧
    ∀ f : ℝ → ℝ, Continuous f → ∀ c : ℝ, (∀ x, |f x| ≤ c) →
      Tendsto (fun a => ∫ x, f x ∂Dissipation.rescale (N a) a) atTop (𝓝 (∫ x, f x ∂Q)) := by sorry

section Drive
variable (L : G →L[ℂ] E) (J : G →L[ℂ] H) (D W : H →L[ℂ] H)

def unbaffled (u : G) : G := (L.ker ⊓ J.ker)ᗮ.starProjection u

def embedding : L.kerᗮ →L[ℂ] E := L.domRestrict L.kerᗮ

def jump : L.kerᗮ →L[ℂ] H := W ∘L J.domRestrict L.kerᗮ

def lift : WithLp 2 (L.ker × H) →L[ℂ] H := W ∘L augmented (J.domRestrict L.ker) D

omit [CompleteSpace E] in
theorem drive (hw : Function.Injective W) {u : G} (hu : J u = 0) :
    ∃ (v : L.kerᗮ) (d : WithLp 2 (L.ker × H)),
      embedding L v = L u ∧ jump L J W v = lift L J D W d ∧ ‖v‖ ^ 2 = energy L u ∧
      ‖v‖ ^ 2 + energy (lift L J D W) d ≤ ‖unbaffled L J u‖ ^ 2 ∧
      (‖v‖ ^ 2 + energy (lift L J D W) d < ‖unbaffled L J u‖ ^ 2 ↔
        ∃ w : G, L w = 0 ∧ J w ∈ D.range ∧ ⟪w, unbaffled L J u⟫_ℂ ≠ 0) ∧
      (D = 0 → ‖v‖ ^ 2 + energy (lift L J D W) d = ‖unbaffled L J u‖ ^ 2) := by sorry

theorem migration (hw : Function.Injective W) {u : G} (hu : J u = 0)
    (hρ : 0 ≤ ρ) (hg : 0 < g)
    (hm : ScalarMeasure (relaxation (J.domRestrict L.ker) 0 W) (W (J (harmonic L u))) μ)
    (sp : ∀ a : ℝ, 0 < a → ∃ b, Dissipation.Spectrum (N a)
      (axis (relaxation (J.domRestrict L.ker) 0 W) (jump L J W) (embedding L) a M ρ g (L u)) b) :
    let Q := Dissipation.profile (ρ * energy L u) (rates ρ μ)
    Q.real (Set.Ioi 0) = ρ * (‖unbaffled L J u‖ ^ 2 - energy L u) ∧
    ∀ f : ℝ → ℝ, Continuous f → ∀ c : ℝ, (∀ x, |f x| ≤ c) →
      Tendsto (fun a => ∫ x, f x ∂Dissipation.rescale (N a) a) atTop (𝓝 (∫ x, f x ∂Q)) := by sorry

end Drive

theorem branch_point (M : ℝ) (hρ : 0 < ρ) (hg : 0 < g) (ψ : E)
    (hx : X (adjoint B ψ) ≠ 0) (G : ℂ → ℂ) (hG : AnalyticAt ℂ G 0) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ),
      Dissipation.mass M ρ g (surface K X B) ψ (-Complex.I * w) ≠ G (w ^ 2) := by sorry

end Sloshing.Transmission
end

/-! ## Perforation -/

section
open MeasureTheory Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff InnerProductSpace ComplexOrder CStarAlgebra
namespace Sloshing.Perforation
open Gap (Space Face plane)

def bump (p : Space) : ℝ := Real.smoothTransition ((4 - ‖p‖ ^ 2) / 3)

def eta (ε : ℝ) (p : Space) : ℝ := 1 - bump (ε⁻¹ • p)

variable {ε : ℝ} {p : Space}

def density (w : Space → ℂ) (p : Space) : ℝ :=
  ∑ j : Fin 3, ‖fderiv ℝ w p (EuclideanSpace.basisFun (Fin 3) ℝ j)‖ ^ 2

def energy (Ω : Set Space) (w : Space → ℂ) : ℝ := ∫ p in Ω, density w p

variable {w : Space → ℂ}

theorem energy_cubic (hw : ContDiff ℝ ∞ w) (hz : w 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ Ω : Set Space, MeasurableSet Ω →
      energy Ω (eta ε • w - w) ≤ C * ε ^ 3 := by sorry

def sector (i : Fin 2) (F : Set Space) : Submodule ℂ (Space → ℂ) where
  carrier := {w | ContDiff ℝ ∞ w ∧ (∀ p ∈ F, w p = 0) ∧
    ∃ a : Space → ℂ, (∀ p q, ‖p‖ = ‖q‖ → p 2 = q 2 → a p = a q) ∧
      ∀ p, w p = p i.castSucc • a p}
  zero_mem' := by
    refine ⟨contDiff_const, fun _ _ => rfl, fun _ => 0, fun _ _ _ _ => rfl, ?_⟩
    intro p
    exact (smul_zero _).symm
  add_mem' := by
    rintro u v ⟨hu, huF, a, ha, hu'⟩ ⟨hv, hvF, b, hb, hv'⟩
    refine ⟨hu.add hv, ?_, fun p => a p + b p, ?_, ?_⟩
    · intro p hp
      rw [Pi.add_apply, huF _ hp, hvF _ hp, add_zero]
    · intro p q hr hz
      simp only [ha p q hr hz, hb p q hr hz]
    · intro p
      rw [Pi.add_apply, hu', hv', smul_add]
  smul_mem' := by
    rintro c u ⟨hu, huF, a, ha, hu'⟩
    refine ⟨hu.const_smul c, ?_, fun p => c • a p, ?_, ?_⟩
    · intro p hp
      rw [Pi.smul_apply, huF _ hp, smul_zero]
    · intro p q hr hz
      simp only [ha p q hr hz]
    · intro p
      rw [Pi.smul_apply, hu', smul_comm]

variable {i : Fin 2} {F : Set Space}

abbrev Tests (i : Fin 2) (F : Set Space) := sector i F × sector i ∅

def Matches (ε : ℝ) (u : Tests i F) : Prop :=
  ∀ q : Face, ‖q‖ ≤ ε → u.1.val (plane q) = u.2.val (plane q)

structure Core (i : Fin 2) (F upper lower : Set Space) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] where
  top_meas : MeasurableSet upper
  bottom_meas : MeasurableSet lower
  realize : Tests i F →ₗ[ℂ] X
  dense : DenseRange realize
  norm_sq : ∀ u, ‖realize u‖ ^ 2 = energy upper u.1.val + energy lower u.2.val

variable {upper lower : Set Space} {X : Type*} [NormedAddCommGroup X]
section Energy
variable [NormedSpace ℂ X] (P : Core i F upper lower X)

def Gluing (S : Submodule ℂ X) (ε : ℝ) : Prop :=
  ∀ u : Tests i F, Matches ε u → P.realize u ∈ S

theorem approximation {S : ℝ → Submodule ℂ X}
    (hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Gluing P (S ε) ε) :
    ∀ y : X, ∀ δ > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ z ∈ S ε, dist y z < δ := by sorry

end Energy
variable [InnerProductSpace ℂ X] [CompleteSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : Core i F upper lower X) (J : X →L[ℂ] H)
section Matching
variable {μ : Measure Face}

def restrictL2 (s : Set Face) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (μ.restrict s) := by
  let r := fun f : Lp ℂ 2 μ => (Lp.memLp f |>.restrict s).toLp f
  have hr (f : Lp ℂ 2 μ) : ⇑(r f) =ᵐ[μ.restrict s] f :=
    (Lp.memLp f |>.restrict s).coeFn_toLp
  let R : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 (μ.restrict s) :=
    { toFun := r
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hr (f + g), ae_restrict_of_ae (s := s) (Lp.coeFn_add f g),
          hr f, hr g, Lp.coeFn_add (r f) (r g)] with q h1 h2 hf hg h3
        simp only [h1, h2, h3, Pi.add_apply, hf, hg]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [hr (c • f), ae_restrict_of_ae (s := s) (Lp.coeFn_smul c f),
          hr f, Lp.coeFn_smul c (r f)] with q h1 h2 hf h3
        simp only [RingHom.id_apply, h1, h2, h3, Pi.smul_apply, hf] }
  refine R.mkContinuous 1 fun f => ?_
  change ‖(Lp.memLp f |>.restrict s).toLp f‖ ≤ 1 * ‖f‖
  rw [one_mul, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

abbrev onHole (ε : ℝ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (μ.restrict (ball 0 ε)) :=
  restrictL2 (ball 0 ε)

variable (I : H →ₗᵢ[ℂ] Lp ℂ 2 μ)

abbrev admissible (ε : ℝ) : Submodule ℂ X :=
  (onHole ε ∘L I.toContinuousLinearMap ∘L J).ker

def Trace : Prop :=
  ∀ u : Tests i F, ∀ᵐ q ∂μ,
    I (J (P.realize u)) q = u.1.val (plane q) - u.2.val (plane q)

abbrev screenSpace (ε : ℝ) : Submodule ℂ H :=
  (onHole ε ∘L I.toContinuousLinearMap).ker

def restriction (ε : ℝ) : H →L[ℂ] Lp ℂ 2 (μ.restrict (ball 0 ε)ᶜ) :=
  restrictL2 (ball 0 ε)ᶜ ∘L I.toContinuousLinearMap

def annularJump (ε : ℝ) :
    admissible J I ε →L[ℂ] Lp ℂ 2 (μ.restrict (ball 0 ε)ᶜ) :=
  restriction I ε ∘L J.domRestrict (admissible J I ε)

theorem annular_compliance (ε : ℝ) :
    Aperture.compliance J (admissible J I ε) =
      adjoint (restriction I ε) ∘L Master.compliance (annularJump J I ε) ∘L
        restriction I ε := by sorry

theorem slit_limit (hc : IsCompactOperator (Master.compliance J)) (h : Trace P J I) (γ : ℝ) (_hγ : 0 < γ) :
    Tendsto (fun ε => γ⁻¹ • (adjoint (restriction I ε) ∘L
      Master.compliance (annularJump J I ε) ∘L restriction I ε))
      (𝓝[>] 0) (𝓝 (γ⁻¹ • Master.compliance J)) := by sorry

end Matching
open Disk Connected
variable {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : ℝ → Submodule ℂ X} [∀ ε, (S ε).HasOrthogonalProjection]
    {c : Cylinder ι} {k : ι} (e : HilbertBasis ι ℂ E)
    {R : E →L[ℂ] E} {G : E →L[ℂ] H} {a b : ℝ}
    {A B : ℝ → Type*}
    [∀ r, NormedAddCommGroup (A r)] [∀ r, InnerProductSpace ℂ (A r)] [∀ r, CompleteSpace (A r)]
    [∀ r, NormedAddCommGroup (B r)] [∀ r, InnerProductSpace ℂ (B r)] [∀ r, CompleteSpace (B r)]
    {T : ∀ r, A r →L[ℂ] B r}
    {D V : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem trace_interval {full : Cylinder κ} {j : κ} {radius : ℝ}
    (I : H →ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (ball (0 : Face) radius))) (h : Trace P J I)
    (hk : ∀ q, q ≠ k → c.k k < c.k q)
    (h9 : 9 < (c.mode k).ratio)
    (ha : low (c.mode k).freqSq (c.mode k).ratio (c.mode k).C < a)
    (hab : a < b)
    (hb : b < high (c.mode k).freqSq (c.mode k).ratio (c.mode k).C)
    (hR : IsSelfAdjoint R) (hc : IsCompactOperator R)
    (h0 : IsCompactOperator (Master.compliance J)) (hn : ‖Master.compliance J‖ ≤ (c.mode k).C)
    (hdiag : ∀ q, R (e q) = (c.mode q).free⁻¹ • e q)
    (hw : ∀ q, Master.compliance J (G (e q)) = (c.mode q).C • G (e q))
    (hf : ∀ q, adjoint G (G (e q)) = Uniform.fluxSq (c.mode q) • e q)
    (hk' : ∀ q, full.k j ≤ full.k q) (hm : (full.mode j).C = (c.mode k).C)
    (hrad : 0 < radius) (ht : ∀ᶠ r in 𝓝[>] (0 : ℝ), Gap.Gluing (T r) lower radius r)
    (hj : ∀ᶠ r in 𝓝[>] (0 : ℝ), IsCompactOperator (T r) ∧
      Nonempty (Gap.Comparison (T r) full D V)) :
    (Ioo a b).Nonempty ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ γ ∈ Icc a b,
      Uniform.Ordered (fun s d => s ∉ Gap.fullSpectrum (T ε) γ ∧
        Uniform.Simple (Uniform.pencil R G c.g (fun r =>
          adjoint (restriction I r) ∘L Master.compliance (annularJump J I r) ∘L
            restriction I r) (γ,ε)) s d)
        (γ / (c.mode k).C) (γ * Gap.first (T ε)) := by sorry

end Sloshing.Perforation
end

/-! ## Threshold -/

section
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace
namespace Sloshing.Threshold
open Disk Connected
variable {Y W H : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : Class Y W} {j : Y} {γ : ℝ}

structure Energies (P : Class Y W) where
  free : Y → W → ℝ
  rigid : Y → W → ℝ
  pos : ∀ j v, v ≠ 0 → 0 < rigid j v
  ratio : ∀ j, IsLUB {r | ∃ v ≠ 0, r = free j v / rigid j v} (P.spread j)

structure Rigid (A : Energies P) (j : Y) (γ : ℝ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  U : W ≃L[ℂ] W
  R : W →L[ℂ] W
  C : W →L[ℂ] H
  K : H →L[ℂ] H
  g : ℝ
  gravity : 0 < g
  compliance : R.IsPositive
  positive : K.IsPositive
  base : ∀ v, A.rigid j v = ‖U v‖ ^ 2
  total : ∀ v, A.free j v = ‖U v‖ ^ 2 + ‖C (U v)‖ ^ 2
  regular : ∀ r ∈ P.regular j γ, IsUnit (1 + (r : ℂ) • K)
  model : ∀ r ∈ P.regular j γ, ∀ᶠ s : ℝ in 𝓝 r, ∀ x y,
    ⟪x, P.operator j γ s y⟫_ℂ = ⟪U x, Master.pencil K C R g s (U y)⟫_ℂ

variable {A : Energies P}

theorem lower (L : Rigid A j γ H) (h : Negative (P.operator j γ) (P.regular j γ)) :
    9 ≤ P.spread j := by sorry

def Restriction (A : Energies P) (j : Y) {κ : Type*} (full : Cylinder κ) : Prop :=
  ∀ v ≠ 0, ∃ (w : κ → ℝ) (L : ℝ), (∀ i, 0 ≤ w i) ∧
    HasSum (fun i => (full.mode i).free * w i) (A.free j v) ∧
    HasSum (fun i => (full.mode i).rigid * w i) L ∧ L ≤ A.rigid j v

omit [CompleteSpace W] in
theorem upper {κ : Type*} {full : Cylinder κ} {i : κ}
    (hk : ∀ q, full.k i ≤ full.k q) (h : Restriction A j full) :
    P.spread j ≤ (full.mode i).ratio := by sorry

structure Disks (A : Energies P) (m : Mode) (ι κ E H X D V : Type*) (Z B : ℝ → Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [∀ r, NormedAddCommGroup (Z r)] [∀ r, InnerProductSpace ℂ (Z r)] [∀ r, CompleteSpace (Z r)]
    [∀ r, NormedAddCommGroup (B r)] [∀ r, InnerProductSpace ℂ (B r)] [∀ r, CompleteSpace (B r)] where
  c : Cylinder ι
  i : ι
  full : Cylinder κ
  k : κ
  main : c.mode i = m
  global : full.mode k = m
  lowest : ∀ q, q ≠ i → c.k i < c.k q
  first : ∀ q, full.k k ≤ full.k q
  index : ℝ → Y
  energy : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Restriction A (index ε) full
  e : HilbertBasis ι ℂ E
  R : E →L[ℂ] E
  G : E →L[ℂ] H
  J : X →L[ℂ] H
  harmonic : Fin 2
  surface : Set Gap.Space
  upperChamber : Set Gap.Space
  chamber : Set Gap.Space
  radius : ℝ
  core : Perforation.Core harmonic surface upperChamber chamber X
  I : H →ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (Metric.ball (0 : Gap.Face) radius))
  trace : Perforation.Trace core J I
  adj : IsSelfAdjoint R
  compact : IsCompactOperator R
  compactJ : IsCompactOperator (Master.compliance J)
  norm : ‖Master.compliance J‖ ≤ m.C
  reference : ∀ q, R (e q) = (c.mode q).free⁻¹ • e q
  jump : ∀ q, Master.compliance J (G (e q)) = (c.mode q).C • G (e q)
  flux : ∀ q, adjoint G (G (e q)) = Uniform.fluxSq (c.mode q) • e q
  T : ∀ r, Z r →L[ℂ] B r
  pos : 0 < radius
  gluing : ∀ᶠ r in 𝓝[>] (0 : ℝ), Gap.Gluing (T r) chamber radius r
  compare : ∀ᶠ r in 𝓝[>] (0 : ℝ), IsCompactOperator (T r) ∧ Nonempty (Gap.Comparison (T r) full D V)
  inclusion : E →ₗᵢ[ℂ] W
  identify :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ γ > 0,
      P.regular (index ε) γ = (Gap.fullSpectrum (T ε) γ)ᶜ ∧
      ∀ t ∈ Ioo (-(γ / m.C)) (-(γ * Gap.first (T ε))), ∀ v,
        P.operator (index ε) γ t (inclusion v) =
          inclusion (Uniform.pencil R G c.g (fun r => adjoint (Perforation.restriction I r) ∘L
            Master.compliance (Perforation.annularJump J I r) ∘L Perforation.restriction I r) (γ,ε) t v)

variable {ι κ E X D V : Type*} {Z B : ℝ → Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [∀ r, NormedAddCommGroup (Z r)] [∀ r, InnerProductSpace ℂ (Z r)] [∀ r, CompleteSpace (Z r)]
    [∀ r, NormedAddCommGroup (B r)] [∀ r, InnerProductSpace ℂ (B r)] [∀ r, CompleteSpace (B r)]
    {m : Mode}

omit [CompleteSpace W] in
theorem window (L : Disks A m ι κ E H X D V Z B)
    (h9 : 9 < m.ratio) {a b : ℝ} (ha : low m.freqSq m.ratio m.C < a)
    (hab : a < b) (hb : b < high m.freqSq m.ratio m.C) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), P.spread (L.index ε) ≤ m.ratio ∧
      ∀ γ ∈ Icc a b, Negative (P.operator (L.index ε) γ) (P.regular (L.index ε) γ) := by sorry

theorem infimum {k h g : ℝ} (hk : 0 < k) (hh : 0 < h) (hg : 0 < g)
    (rigid : ∀ j γ, 0 < γ → Nonempty (Rigid A j γ H))
    (disks : ∀ m : Mode, m.k = k → m.H = h → m.g = g → 9 < m.ratio →
      Nonempty (Disks A m ι κ E H X D V Z B)) :
    (spreads P).Nonempty ∧ IsGLB (spreads P) 9 ∧ sInf (spreads P) = 9 := by sorry

end Sloshing.Threshold
end

/-! ## Atoms -/

section
namespace Sloshing.Atoms
open ContinuousLinearMap Filter MeasureTheory Set Real
open scoped Topology ENNReal InnerProductSpace
section Lines
variable {g : ℝ} {ν : Measure ℝ} {f : ℂ → ℂ}

def active (m : ℝ → ℝ) : Set ℝ := {lam | 0 < lam ∧ 0 < m lam}

def omega (g : ℝ) (m : ℝ → ℝ) (i : active m) : ℝ := √(g * i.val)

variable {m : ℝ → ℝ}

def smoothLoss (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  limUnder (𝓝[≠] r) (fun w : ℝ => (f w).im)

end Lines
section Surface
variable {V E H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : V →L[ℂ] E} {K S : H →L[ℂ] H} {C : V →L[ℂ] H}
  {M ρ g r lam : ℝ} {ψ : E} {ν : Measure ℝ}

def modalMass (T : V →L[ℂ] E) (J : V →L[ℂ] H) (ρ : ℝ) (ψ : E) (lam : ℝ) : ℝ :=
  Dissipation.darkMass ρ lam (Dark.space T J lam) ψ

theorem smoothLoss_analytic (hK : K.IsPositive) (hT : IsCompactOperator T)
    (hS : IsSelfAdjoint S) (hsq : S ∘L S = K) (hg : 0 < g) (M ρ : ℝ) (ψ : E) :
    AnalyticOnNhd ℝ (smoothLoss (Dark.frequency M ρ g (Response.surface K C T) ψ)) (Ioi 0) := by sorry

variable (hK : K.IsPositive) (hT : IsCompactOperator T)
  (hS : IsSelfAdjoint S) (hsq : S ∘L S = K) (hg : 0 < g)
  (b : Dark.Boundary ν (Dark.frequency M ρ g (Response.surface K C T) ψ))
section Normalized
include hK hT hS hsq hg b

theorem atom_at (hr : 0 < r) :
    ν {r} = ENNReal.ofReal (modalMass T (S ∘L C) ρ ψ (r ^ 2 / g) * r) := by sorry

theorem decomposition :
    let m := modalMass T (S ∘L C) ρ ψ
    let f := Dark.frequency M ρ g (Response.surface K C T) ψ
    ν = Dissipation.smooth (smoothLoss f) +
      Measure.sum (fun i : active m => ENNReal.ofReal (m i * omega g m i) •
        Measure.dirac (omega g m i)) := by sorry

theorem dark_deficit {B : ℝ}
    (sp : Dissipation.Spectrum ν (Response.axis K C T M ρ g ψ) B) :
    let m := modalMass T (S ∘L C) ρ ψ
    let f := Dark.frequency M ρ g (Response.surface K C T) ψ
    let U := Ioi 0 \ range (omega g m)
    Summable (fun i : active m => m i) ∧
    Summable (fun i : active m => m i / (g * i.val)) ∧
    IntegrableOn (fun w : ℝ => w⁻¹ * (f w).im) U ∧
    IntegrableOn (fun w : ℝ => (w ^ 3)⁻¹ * (f w).im) U ∧
    2 / π * (∫ w in U, w⁻¹ * (f w).im) = M - B - ∑' i : active m, m i ∧
    2 / π * (∫ w in U, (w ^ 3)⁻¹ * (f w).im) =
      ρ * ‖ψ‖ ^ 2 / g - ∑' i : active m, m i / (g * i.val) := by sorry

end Normalized
variable {U G : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  {P : U →L[ℂ] E} {J : U →L[ℂ] G}

def gluedEigenvalues (P : U →L[ℂ] E) (J : U →L[ℂ] G) : Set ℝ :=
  {lam | 0 < lam ∧ ∃ p : U, P p ≠ 0 ∧ J p = 0 ∧
    ∀ v, J v = 0 → ⟪v, p⟫_ℂ = (lam : ℂ) * ⟪P v, P p⟫_ℂ}

include hK hT hS hsq hg b

theorem atom_iff_unbaffled (hρ : 0 < ρ) (hr : 0 < r)
    (hc : Master.compliance T = Master.compliance P)
    (hj : ∀ u, S (C (adjoint T u)) = 0 ↔ J (adjoint P u) = 0)
    (hd : Dense ((J.ker ⊔ P.ker : Submodule ℂ U) : Set U)) :
    let lam := r ^ 2 / g
    0 < ν {r} ↔ ∃ u : E, ⟪ψ, u⟫_ℂ ≠ 0 ∧ ∃ p : U, P p = u ∧ J p = 0 ∧
      (∀ v, J v = 0 → ⟪v, p⟫_ℂ = (lam : ℂ) * ⟪P v, u⟫_ℂ) ∧
      (∀ v, P v = 0 → ⟪v, p⟫_ℂ = 0) := by sorry

theorem glued_deficit (hρ : 0 < ρ)
    (hc : Master.compliance T = Master.compliance P)
    (hj : ∀ u, S (C (adjoint T u)) = 0 ↔ J (adjoint P u) = 0)
    {B : ℝ} (sp : Dissipation.Spectrum ν (Response.axis K C T M ρ g ψ) B) :
    let m := modalMass P J ρ ψ
    let f := Dark.frequency M ρ g (Response.surface K C T) ψ
    let A := Ioi 0 \ range (omega g m)
    Summable (fun i : gluedEigenvalues P J => m i) ∧
    Summable (fun i : gluedEigenvalues P J => m i / (g * i.val)) ∧
    2 / π * (∫ w in A, w⁻¹ * (f w).im) = M - B - ∑' i : gluedEigenvalues P J, m i ∧
    2 / π * (∫ w in A, (w ^ 3)⁻¹ * (f w).im) =
      ρ * ‖ψ‖ ^ 2 / g - ∑' i : gluedEigenvalues P J, m i / (g * i.val) := by sorry

end Surface
end Sloshing.Atoms
end

/-! ## Admissible -/

section
namespace Sloshing.Admissible
open MeasureTheory Set Filter Sloshing.Lift Sloshing.Thomson
open scoped Topology RealInnerProductSpace InnerProductSpace InnerProduct
section Columns
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {v : Test H} {h k M N : ℝ} {s g : H}

structure Bounds (v : Test H) (h M N : ℝ) : Prop where
  vert : ∀ y ∈ Icc 0 h, ‖v.vert y‖ ≤ M
  mixed : ∀ y ∈ Icc 0 h, ‖v.mixed y‖ ≤ N

end Columns
section Surface
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  {μ ν : Measure X} {h : X → ℝ} {s g : X → H} {v : X → Test H}
  {B C S δ α k M N : ℝ}

def aux (k : ℝ) (h : X → ℝ) (v : X → Test H) (x : X) :=
  phi (Shore.shape k) (h x) (v x)

structure Depth (μ : Measure X) (h : X → ℝ) (s : X → H) (B : ℝ) : Prop where
  meas : AEStronglyMeasurable h μ
  range : ∀ᵐ x ∂μ, 0 < h x ∧ h x ≤ B
  slope : Integrable (fun x => h x * ‖s x‖^2) μ

variable [InnerProductSpace ℝ H]

def Formula (μ : Measure X) (k : ℝ) (h : X → ℝ) (s : X → H) (v : X → Test H)
    (g : X → H) (M N : ℝ) : Prop :=
  ∀ᵐ x ∂μ, Bounds (v x) (h x) M N ∧
    g x = leibniz (Shore.shape k) (h x) (s x) (v x)

variable [IsFiniteMeasure μ]
end Surface
section Area
variable {Y : Type*} [MeasurableSpace Y] {δ U : ℝ} {ρ : ℝ → ℝ}

def collarMeasure (δ : ℝ) (ρ : ℝ → ℝ) (ν : Measure Y) : Measure (ℝ × Y) :=
  ((volume.restrict (Ioc 0 δ)).withDensity (fun d => ENNReal.ofReal (ρ d))).prod ν

theorem collar_energy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ν : Measure Y) [IsFiniteMeasure ν] {α C S B k M N : ℝ}
    {h : ℝ × Y → ℝ} {s g : ℝ × Y → H} {v : ℝ × Y → Test H}
    (ha : 1/2 ≤ α) (hk : 0 ≤ k)
    (hr : ∀ᵐ d ∂volume.restrict (Ioc 0 δ), ρ d ≤ U)
    (hm : AEStronglyMeasurable h (collarMeasure δ ρ ν))
    (hs : AEStronglyMeasurable s (collarMeasure δ ρ ν))
    (hb : ∀ᵐ x ∂collarMeasure δ ρ ν, 0 < h x ∧ h x ≤ B ∧ 0 < x.1 ∧
      h x ≤ C * x.1^α ∧ ‖s x‖ ≤ S * x.1^(α-1))
    (_smooth : ∀ᵐ x ∂collarMeasure δ ρ ν, Smooth (v x) (h x))
    (f : Formula (collarMeasure δ ρ ν) k h s v g M N)
    (hu : AEStronglyMeasurable (aux k h v) (collarMeasure δ ρ ν))
    (hg : AEStronglyMeasurable g (collarMeasure δ ρ ν)) :
    MemLp (aux k h v) 2 (collarMeasure δ ρ ν) ∧
    Integrable (fun x => h x * ‖g x‖^2) (collarMeasure δ ρ ν) := by sorry

end Area
section Collar
variable {p : Shore.Law} (z : Shore.Collar p) {v : ℝ → Test ℝ} {C M N : ℝ}

def bankTest (z : Shore.Collar p) (v : ℝ → Test ℝ) := aux p.k z.h v

def BankFormula (z : Shore.Collar p) (v : ℝ → Test ℝ) (C M N : ℝ) : Prop :=
  ∀ᵐ d ∂volume.restrict (Ioc 0 p.δ), z.h d ≤ C * d^p.α ∧
    Bounds (v d) (z.h d) M N ∧
    deriv (bankTest z v) d = leibniz (Shore.shape p.k) (z.h d) (-z.s d) (v d)

end Collar
section LocalRegularity
variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {E : Set X} {k : ℝ} {h : X → ℝ} {v : X → Test H} {V : X × ℝ → ℝ}
end LocalRegularity
section SmoothBounds

theorem physical_bank {p : Shore.Law} (z : Shore.Collar p)
    {v : ℝ → Test ℝ} {C : ℝ} (h0 : z.h 0 = 0)
    (hp : ∀ d ∈ Ioc 0 p.δ, 0 < z.h d)
    (hl : ∀ a ∈ Ioc 0 p.δ, ∃ L, LipschitzOnWith L z.h (Icc a p.δ))
    (hh : ∀ᵐ d ∂volume.restrict (Ioc 0 p.δ), z.h d ≤ C * d^p.α)
    {V G : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 1 V) (hg : Continuous G)
    (hrep : ∀ d ∈ Ioc 0 p.δ, ∀ y ∈ Icc 0 (z.h d),
      (v d).vert y = V (d, y - z.h d) ∧ (v d).mixed y = G (d, y - z.h d))
    (hd : ∀ᵐ d ∂volume.restrict (Ioc 0 p.δ),
      deriv (bankTest z v) d = leibniz (Shore.shape p.k) (z.h d) (-z.s d) (v d))
    (c : ℝ) :
    Shore.Admissible p.δ z.ρ (fun d => z.ρ d * z.w d) z.V (fun d => bankTest z v d - c) := by sorry

end SmoothBounds
section Domain
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {μ : Measure X} {h u : X → ℝ} {s g : X → H}
  {v : X → Test H} {B M N k : ℝ}

structure Probe (μ : Measure X) (H : Type*) where
  field : X → H
  div : X → ℝ
  integrable : Integrable div μ
  zero : (∫ x, div x ∂μ) = 0

variable {P : Set (Probe μ H)}

structure WeakGradient (P : Set (Probe μ H)) (u : X → ℝ) (g : X → H) : Prop where
  val : AEStronglyMeasurable u μ
  grad : AEStronglyMeasurable g μ
  parts : ∀ q ∈ P, Integrable (fun x => u x * q.div x) μ ∧
    Integrable (fun x => ⟪g x, q.field x⟫_ℝ) μ ∧
    (∫ x, u x * q.div x ∂μ) = -(∫ x, ⟪g x, q.field x⟫_ℝ ∂μ)

structure InForm (P : Set (Probe μ H)) (h u : X → ℝ) (g : X → H) : Prop
    extends WeakGradient P u g where
  square : MemLp u 2 μ
  mean : (∫ x, u x ∂μ) = 0
  energy : Integrable (fun x => h x * ‖g x‖^2) μ

variable [IsFiniteMeasure μ]
end Domain
section Interval
variable {δ : ℝ} {u : ℝ → ℝ}

def intervalProbes (δ : ℝ) : Set (Probe (volume.restrict (Ioc 0 δ)) ℝ) :=
  {q | AbsolutelyContinuousOnInterval q.field 0 δ ∧
    q.field 0 = 0 ∧ q.field δ = 0 ∧ q.div = deriv q.field}

end Interval
section Realization
variable {X H F W : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {μ : Measure X} {J : W →L[ℝ] F} {w h : X → ℝ} {s g : X → H}
  {A : Surface μ J w H} {P : Set (Probe μ H)} {v : X → Test H}
  {B L k M N : ℝ}

def Realizes (A : Surface μ J w H) (P : Set (Probe μ H)) (h : X → ℝ) : Prop :=
  ∀ u g, InForm P h u g → ∃ t : W, A.val (J t) =ᵐ[μ] u ∧ A.grad t =ᵐ[μ] g

variable [IsFiniteMeasure μ]
variable [CompleteSpace H]
end Realization
section Lifting
variable {X H F W V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {μ : Measure X} {J : W →L[ℝ] F} {w h : X → ℝ} {s : X → H}
  {A : Surface μ J w H} {P : Set (Probe μ H)} {T : V →L[ℝ] F}
  {D : V →ₗᵢ[ℝ] Bulk μ (Lift.Vector H)} {smooth : Set V}
  {B k a b S : ℝ}

def LocalTests (A : Surface μ J w H) (P : Set (Probe μ H)) (k : ℝ)
    (h : X → ℝ) (s : X → H) (T : V →L[ℝ] F)
    (D : V →ₗᵢ[ℝ] Bulk μ (Lift.Vector H)) (smooth : Set V) : Prop :=
  ∀ y ∈ smooth, ∃ (v : X → Test H) (g : X → H) (L M N : ℝ),
    ⇑(D y) =ᵐ[μ.prod volume] extend h (fun z => (v z).gradient) ∧
    WeakGradient P (A.val (T y)) (fun z => (v z).grad (h z)) ∧
    WeakGradient P (aux k h v) g ∧
    ∀ᵐ z ∂μ, Smooth (v z) (h z) ∧ ‖(v z).grad (h z)‖ ≤ L ∧
      Bounds (v z) (h z) M N ∧ Directions (Shore.shape k) (h z) (s z) (v z) (g z)

variable [IsFiniteMeasure μ] [CompleteSpace H]

theorem tests_power {E : Set X} {d : X → ℝ} {K C α δ R : ℝ}
    (r : Realizes A P h) (hk : 0 ≤ k) (data : LocalTests A P k h s T D smooth)
    (hm : Measurable h) (hs : AEStronglyMeasurable s μ)
    (he : MeasurableSet E) (ha : 1/2 ≤ α) (hd : AEMeasurable d (μ.restrict E))
    (harea : (μ.restrict E).map d ≤ ENNReal.ofReal K • volume.restrict (Ioc 0 δ))
    (edge : ∀ᵐ x ∂μ.restrict E, 0 < h x ∧ h x ≤ B ∧ 0 < d x ∧
      h x ≤ C * d x ^ α ∧ ‖s x‖ ≤ S * d x ^ (α-1))
    (inside : ∀ᵐ x ∂μ.restrict Eᶜ, 0 < h x ∧ h x ≤ B ∧ ‖s x‖ ≤ R) :
    Lift.Tests A (Shore.shape k) h s T D smooth := by sorry

variable [CompleteSpace F] [CompleteSpace W] [CompleteSpace V]

theorem enclosure (r : Realizes A P h) (geo : Geometry A h s k a b S 1)
    (hk : 0 < k) (ha : 0 ≤ a) (hab : a ≤ b) {ε : ℝ} (he : 0 < ε)
    (dense : Dense smooth) (data : LocalTests A P k h s T D smooth)
    {n : ℕ} {l σ : ℝ} (hl : 0 < l) (hσ : 0 < σ) (ht : Level (energy T) n (1/l)) (hj : Level (energy J) n (1/σ)) :
    1/l ≤ peak k a b S ε / σ + offset k b ε := by sorry

end Lifting
end Sloshing.Admissible
end

/-! ## Coordinates -/

section
namespace Sloshing.Coordinates
open Sloshing.Modal Sloshing.Vehicle Sloshing.Infinite Filter Topology Matrix
open scoped RealInnerProductSpace Real
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : E →L[ℝ] H}
  {I : Type} {ρ g : ℝ}
section Spectrum
variable (S : Steklov T)

def freqSq (g : ℝ) (n : ℕ) : ℝ := g * S.rate n

def omega (g : ℝ) (n : ℕ) : ℝ := √(freqSq S g n)

end Spectrum

def kinetic (S : Steklov T) (ρ : ℝ) (J : I → E) (n : ℕ) (i : I) : ℝ :=
  √(ρ * S.rate n) * ⟪S.basis n, T (J i)⟫

def inertia (ρ : ℝ) (J : I → E) : Square I :=
  Matrix.of fun i j => ρ * ⟪J i, J j⟫

def surface (T : E →L[ℝ] H) (J : I → E) : Square I :=
  Matrix.of fun i j => ⟪T (J i), T (J j)⟫

variable [CompleteSpace E]

def impulsive (T : E →L[ℝ] H) (J : I → E) (i : I) : E := T.ker.starProjection (J i)

section Axes

def vertical (J : Six → E) : Six → E :=
  Sum.elim 0 ![0, J (.inl 1), -J (.inl 0)]

def displacement (S : Steklov T) (ρ : ℝ) (J : Six → E) : ℕ → Six → ℝ :=
  kinetic S ρ (vertical J)

def rotation (T : E →L[ℝ] H) (J : Six → E) : Square Three :=
  diagonal ![0, ‖T (J (.inl 1))‖^2, ‖T (J (.inl 0))‖^2]

def effective (T : E →L[ℝ] H) (ρ g : ℝ) (J : Six → E) (K : Square Three) : Square Three :=
  K - (ρ * g) • rotation T J

variable (S : Steklov T) (J : Six → E)
end Axes
section SurfaceRealization
open MeasureTheory

def verticalVelocity (p : ℝ × ℝ) : Six → ℝ :=
  Sum.elim 0 ![1, p.2, -p.1]

structure SurfaceModel (T : E →L[ℝ] H) (J : Six → E) (ν : Measure (ℝ × ℝ))
    [IsFiniteMeasure ν] where
  r : H → ℝ × ℝ → ℝ
  mem : ∀ u, MemLp (r u) 2 ν
  pair : ∀ u v, ⟪u, v⟫ = ∫ p, r u p * r v p ∂ν
  mean : ∀ u, (∫ p, r u p ∂ν) = 0
  surge : ∀ᵐ p ∂ν, r (T (J (.inl 0))) p = p.1
  sway : ∀ᵐ p ∂ν, r (T (J (.inl 1))) p = p.2
  heave : ∀ᵐ p ∂ν, r (T (J (.inr 0))) p = 0
  principal : (∫ p, p.1 * p.2 ∂ν) = 0

end SurfaceRealization
section ComplexRows

def act [Fintype I] (b : ℕ → I → ℝ) (q : I → ℂ) (n : ℕ) : ℂ :=
  ∑ j, (b n j : ℂ) * q j

variable (S : Steklov T) (J : Six → E)

def correction (T : E →L[ℝ] H) (ρ g : ℝ) (J : Six → E) (q : Six → ℂ) : ℝ :=
  ρ * g * (‖T (J (.inl 1))‖^2 * ‖q (.inr 1)‖^2 + ‖T (J (.inl 0))‖^2 * ‖q (.inr 2)‖^2)

end ComplexRows
section Synthesis

def assemble [Fintype I] (J : I → E) (q : I → ℝ) : E := ∑ i, q i • J i

def elevationCoeff (S : Steklov T) (ρ : ℝ) (β : ℕ → ℝ) (n : ℕ) : ℝ :=
  √(S.rate n / ρ) * β n

end Synthesis
section Gravity
variable (S : Steklov T) (J : Six → E)

def tilt (T : E →L[ℝ] H) (J : Six → E) (q : Six → ℝ) : H :=
  T (assemble (vertical J) q)

end Gravity
section Wall

def wall (T : E →L[ℝ] H) (J : Six → E) (j : Six) : E :=
  (InnerProductSpace.toDual ℝ E).symm
    (innerSL ℝ (J j) - (innerSL ℝ (T (vertical J j))).comp T)

variable (S : Steklov T) (J : Six → E)

def coupling (S : Steklov T) (ρ g : ℝ) (J : Six → E) (n : ℕ) (i : Six) : ℝ :=
  omega S g n * kinetic S ρ J n i - g / omega S g n * displacement S ρ J n i

end Wall
section Physical
open MeasureTheory
namespace SurfaceModel
variable {J : Six → E} {ν : Measure (ℝ × ℝ)} [IsFiniteMeasure ν] (F : SurfaceModel T J ν)
include F

def b (S : Steklov T) (ρ : ℝ) (n : ℕ) (j : Six) : ℝ :=
  √(ρ * S.rate n) * ∫ p, F.r (T (J j)) p * F.r (S.basis n) p ∂ν

def d (S : Steklov T) (ρ : ℝ) (n : ℕ) (j : Six) : ℝ :=
  √(ρ * S.rate n) * ∫ p, verticalVelocity p j * F.r (S.basis n) p ∂ν

def gramF : Square Three :=
  Matrix.of fun i j => ∫ p, F.r (T (J (.inl i))) p * F.r (T (J (.inl j))) p ∂ν

theorem three_inputs (S : Steklov T) (hρ : 0 < ρ) (hg : 0 < g)
    (U : Six → E) (hz : ∀ i, T (U i) = 0)
    (hw : ∀ i v, T v = 0 → ⟪v, U i⟫ = ⟪v, J i⟫) (dry : Square Three) :
    Moments (dry + cyclicBlock (inertia ρ U)) (dry + cyclicBlock (inertia ρ J))
      ((ρ / g) • F.gramF) (fun n i => F.b S ρ n (.inl i)) (freqSq S g) := by sorry

theorem six_inputs (S : Steklov T) (hρ : 0 < ρ) (hg : 0 < g)
    (U : Six → E) (hz : ∀ i, T (U i) = 0)
    (hw : ∀ i v, T v = 0 → ⟪v, U i⟫ = ⟪v, J i⟫) (K : Square Three) :
    RowsSq (F.b S ρ) ∧ RowsSq (F.d S ρ) ∧
    (∀ n (j : Three), F.d S ρ n (.inl j) = 0) ∧
    (∀ n, F.d S ρ n (.inr 0) = 0 ∧ F.b S ρ n (.inr 0) = 0) ∧
    (∀ i j, HasSum (fun n => F.b S ρ n i * F.b S ρ n j)
      (inertia ρ J i j - inertia ρ U i j)) ∧
    Static (restoring K) (restoring (K - (ρ * g) •
      diagonal ![0, (∫ p, p.2 ^ 2 ∂ν), (∫ p, p.1 ^ 2 ∂ν)]))
      (freqSq S g) g (F.d S ρ) := by sorry

theorem shear_inputs (S : Steklov T) (hρ : 0 < ρ) (hg : 0 < g) (q : Six → ℂ) :
    let w := omega S g
    let B := act (F.b S ρ) q
    let D := act (F.d S ρ) q
    (∀ n, 0 < w n) ∧ (∀ n, w 0 ≤ w n) ∧
    Summable (fun n => ‖B n‖^2) ∧ Summable (fun n => ‖D n‖^2) ∧
    HasSum (fun n => g^2 / (w n)^2 * ‖D n‖^2)
      (ρ * g * ((∫ p, p.2 ^ 2 ∂ν) * ‖q (.inr 1)‖^2 +
        (∫ p, p.1 ^ 2 ∂ν) * ‖q (.inr 2)‖^2)) := by sorry

open scoped ComplexConjugate

def wave (u v : H) (p : ℝ × ℝ) : ℂ := ⟨F.r u p, F.r v p⟩

omit [CompleteSpace E] in
theorem complex_increment (S : Steklov T) (hρ : 0 < ρ) (hg : 0 < g) (q : Six → ℂ)
    {β : ℕ → ℂ} (hb : Summable (fun n => omega S g n ^ 2 * ‖β n‖^2)) :
    ∃ u v : H,
      HasSum (fun n => (√(S.rate n / ρ) * (β n).re) • S.basis n) u ∧
      HasSum (fun n => (√(S.rate n / ρ) * (β n).im) • S.basis n) v ∧
      HasSum (fun n => omega S g n ^ 2 * ‖β n‖^2)
        (ρ * g * ∫ p, ‖F.wave u v p‖^2 ∂ν) ∧
      HasSum (fun n => 2 * g * (β n * conj (act (F.d S ρ) q n)).re)
        (2 * ρ * g * ∫ p, (F.wave u v p *
          conj ((p.2 : ℂ) * q (.inr 1) - (p.1 : ℂ) * q (.inr 2))).re ∂ν) := by sorry

theorem complex_kinetic (S : Steklov T) (hρ : 0 < ρ) (q : Six → ℂ)
    {β : ℕ → ℂ} (hb : Summable (fun n => ‖β n‖^2)) :
    let x := fun i => (q i).re
    let y := fun i => (q i).im
    let P := inertia ρ (impulsive T J)
    ∃ u v : T.kerᗮ,
      HasSum (fun n => ((β n).re / √(ρ * S.rate n)) • S.lift n) (u : E) ∧
      HasSum (fun n => ((β n).im / √(ρ * S.rate n)) • S.lift n) (v : E) ∧
      HasSum (fun n => ‖β n + act (F.b S ρ) q n‖^2)
        (ρ * (‖assemble J x + (u : E)‖^2 + ‖assemble J y + (v : E)‖^2) -
          (x ⬝ᵥ P *ᵥ x + y ⬝ᵥ P *ᵥ y)) := by sorry

end SurfaceModel
end Physical
end Sloshing.Coordinates
end

/-! ## Lifting -/

section
namespace Sloshing.Lifting
open ContinuousLinearMap Filter Topology MeasureTheory Master
open scoped InnerProductSpace NNReal
section Poincare
variable {𝕜 V P G : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  (value : V →ₗ[𝕜] P) (grad : V →ₗ[𝕜] G)

structure Rellich : Prop where
  closed : IsClosed (Set.range fun u => (value u, grad u))
  compact : ∀ u : ℕ → V, (∀ n, ‖value (u n)‖ ≤ 1) → (∀ n, ‖grad (u n)‖ ≤ 1) →
    ∃ p : P, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (fun n => value (u (k n))) atTop (𝓝 p)

theorem poincare (h : Rellich value grad)
    (unique : ∀ u, grad u = 0 → value u = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ u, ‖value u‖ ≤ C * ‖grad u‖ := by sorry

end Poincare
variable {E F H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
section Normalization
variable (T : E →L[ℂ] F)

structure Normalized (N : F →L[ℂ] E) : Prop where
  trace : ∀ v, T (N v) = (adjoint T).abs v
  harmonic : ∀ v, N v ∈ T.kerᗮ
  norm : ∀ v, ‖N v‖ = ‖v‖

end Normalization
section Product
variable {𝕜 X G : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace 𝕜 G]
end Product

def cost (C d : ℝ) : ℝ := 2 * (1 + C ^ 2 / d ^ 2) - 1

section Slit
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X]

structure Slit (T : E →L[ℂ] F) (J : E →L[ℂ] H) (B S : Set X) (μ : Measure X)
    (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] where
  value : E →ₗ[ℂ] Lp ℂ 2 μ
  grad : E →ₗᵢ[ℂ] Lp G 2 μ
  incl : (X →L[ℝ] ℝ) →ₗᵢ[ℝ] G
  multiply : ∀ (u : E) (f : X → ℝ) (K : ℝ≥0), LipschitzWith K f →
    (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) → (∀ x ∈ B, f x = 1) →
    ∃ w : E, (∀ᵐ x ∂μ, value w x = f x • value u x) ∧
      (∀ᵐ x ∂μ, grad w x = f x • grad u x + value u x • incl (fderiv ℝ f x))
  traces : ∀ (u w : E) (f : X → ℝ) (K : ℝ≥0), LipschitzWith K f →
    (∀ᵐ x ∂μ, value w x = f x • value u x) →
    ((∀ x ∈ B, f x = 1) → T w = T u) ∧ ((∀ x ∈ closure S, f x = 0) → J w = 0)

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
  {T : E →L[ℂ] F} {J : E →L[ℂ] H} {B S : Set X} {μ : Measure X}
  (M : Slit T J B S μ G) {C d : ℝ}

omit [CompleteSpace F] in
theorem Slit.spread (hr : Rellich M.value M.grad.toLinearMap)
    (hc : IsCompact (closure B)) (hb : B.Nonempty) (hs : S.Nonempty)
    (hdis : Disjoint (closure B) (closure S))
    {I : Type*} [Nonempty I] (u : I → E) (hu : ∀ i, 0 < energy T (u i)) :
    let U := T.domRestrict J.ker
    let A := J.domRestrict T.ker
    ∃ (C d : ℝ) (w : I → J.ker) (z : I → T.ker), 0 < C ∧ 0 < d ∧
      (∀ v, ‖M.value v‖ ≤ C * ‖M.grad v‖) ∧ (∀ x ∈ B, d ≤ Metric.infDist x S) ∧
      (∀ i, U (w i) = T (u i) ∧ A (z i) = J (harmonic T (u i))) ∧
      let κ := sSup (Set.range fun i => energy U (w i) / energy T (u i))
      κ ≤ 2 * (1 + C ^ 2 / d ^ 2) ∧ ∀ D : H →L[ℂ] H,
        sSup (Set.range fun i =>
          (energy T (u i) + excess A D (z i)) / energy T (u i)) ≤ κ := by sorry

end Slit
section Pencil
variable {T : E →L[ℂ] F} {J : E →L[ℂ] H} {D W : H →L[ℂ] H} {g : ℝ}

def PencilBound (T : E →L[ℂ] F) (J : E →L[ℂ] H) (D W : H →L[ℂ] H)
    (N : F →L[ℂ] E) (g b : ℝ) : Prop :=
  let K := relaxation (J.domRestrict T.ker) D W
  let R := compliance T
  ∃ C : F →L[ℂ] H, ‖C‖ ^ 2 ≤ b ∧ ∀ s ∈ Complex.slitPlane,
    (∀ u v, ⟪u, pencil K C R g s v⟫_ℂ =
      g * (⟪u, v⟫_ℂ + ⟪W (J (N u)), flux K s (W (J (N v)))⟫_ℂ) + s ^ 2 * ⟪u, R v⟫_ℂ) ∧
    AnalyticAt ℂ (pencil K C R g) s ∧ (pencil K C R g s).IsFredholm ∧
    (pencil K C R g s).index = 0 ∧ ∀ᶠ z in 𝓝[≠] s, IsUnit (pencil K C R g z)

theorem submerged_pencil
    {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
    {B S : Set X} {μ : Measure X} (M : Slit T J B S μ G)
    (hr : Rellich M.value M.grad.toLinearMap)
    (hc : IsCompact (closure B)) (hb : B.Nonempty) (hs : S.Nonempty)
    (hdis : Disjoint (closure B) (closure S))
    (ht : T.range.topologicalClosure = ⊤) (hct : IsCompactOperator T)
    (hj : (J.domRestrict T.ker).range.topologicalClosure = ⊤)
    (hw : Function.Injective W) (hw' : Function.Injective (adjoint W)) (hg : 0 < g) :
    ∃ (N : F →L[ℂ] E) (C d : ℝ), Normalized T N ∧ 0 < C ∧ 0 < d ∧
      (∀ u, ‖M.value u‖ ≤ C * ‖M.grad u‖) ∧ (∀ x ∈ B, d ≤ Metric.infDist x S) ∧
      ∀ D : H →L[ℂ] H, PencilBound T J D W N g (cost C d) := by sorry

theorem inertia_pencil (J : E →L[ℂ] H)
    (ht : T.range.topologicalClosure = ⊤) (hct : IsCompactOperator T)
    {l : ℝ} (hl : 0 < l) (hD : ∀ q, l * ‖q‖ ^ 2 ≤ ‖adjoint D q‖ ^ 2)
    (hw : Function.Injective W) (hw' : Function.Injective (adjoint W)) (hg : 0 < g) :
    ∃ N : F →L[ℂ] E, Normalized T N ∧ PencilBound T J D W N g (‖J‖ ^ 2 / l) := by sorry

end Pencil
end Sloshing.Lifting
end

/-! ## Shallow -/

section
namespace Sloshing.Shallow
open MeasureTheory Real Set Filter Sloshing.Thomson Sloshing.Lift
open scoped RealInnerProductSpace InnerProductSpace InnerProduct Topology
section Horizontal
variable {X F W H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure X} {J : W →L[ℝ] F} {w : X → ℝ}

structure Probe (X H : Type*) where
  field : X → H
  div : X → ℝ

structure WeakGradient (μ : Measure X) (P : Set (Probe X H)) (f : X → ℝ) (g : X → H) :
    Prop where
  meas : AEStronglyMeasurable g μ
  parts : ∀ p ∈ P, Integrable (fun x => f x * p.div x) μ ∧
    Integrable (fun x => ⟪g x, p.field x⟫_ℝ) μ ∧
    (∫ x, f x * p.div x ∂μ) = -(∫ x, ⟪g x, p.field x⟫_ℝ ∂μ)

def Represents (A : Surface μ J w H) (P : Set (Probe X H)) : Prop :=
  ∀ u, WeakGradient μ P (A.val (J u)) (A.grad u)

def Realizes (A : Surface μ J w H) (P : Set (Probe X H)) : Prop :=
  ∀ f g, WeakGradient μ P f g → MemLp f 2 μ → Integrable f μ → (∫ x, f x ∂μ) = 0 →
    Integrable (fun x => w x * ‖g x‖^2) μ →
    ∃ u, A.val (J u) =ᵐ[μ] f ∧ A.grad u =ᵐ[μ] g

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {I : U →L[ℝ] F} {h : X → ℝ} {P : Set (Probe X H)} {c : ℝ}
variable [CompleteSpace F] [CompleteSpace U] [CompleteSpace W]
end Horizontal
section Scaling
variable {X F U H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure X} {I : U →L[ℝ] F} {h : X → ℝ} {P : Set (Probe X H)} {δ : ℝ}
variable [CompleteSpace U] [CompleteSpace F]
end Scaling
section Columns
variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X} {h : X → ℝ}

def vertical (h : X → ℝ) (f : X → E) :=
  Lift.extend h (fun x _ => f x)

variable [SFinite μ]
end Columns
section Fields
variable {X F U H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure X} [SFinite μ] {I : U →L[ℝ] F} {h : X → ℝ}

def flat (g : H) : Lift.Vector H := WithLp.toLp 2 (g, (0:ℝ))

end Fields
section Weak
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {μ : Measure X} {h : X → ℝ}

structure BulkProbe (μ : Measure X) (H : Type*) [NormedAddCommGroup H] where
  field : Bulk μ (Lift.Vector H)
  div : Bulk μ ℝ
  top : Lp ℝ 2 μ

def collapse (h : X → ℝ) (p : BulkProbe μ H) : Probe X H where
  field x := ∫ y in (0:ℝ)..h x, (p.field (x,y)).ofLp.1
  div x := (∫ y in (0:ℝ)..h x, p.div (x,y)) - p.top x

def Compatible (h : X → ℝ) (P : Set (Probe X H)) (Q : Set (BulkProbe μ H)) : Prop :=
  ∀ p ∈ Q, collapse h p ∈ P

variable [SFinite μ] [CompleteSpace H] {P : Set (Probe X H)} {Q : Set (BulkProbe μ H)}
end Weak
section Primal
variable {X H F U V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {μ : Measure X} {I : U →L[ℝ] F} {h : X → ℝ} {b : ℝ}
  {P : Set (Probe X H)} {Q : Set (BulkProbe μ H)}
  {T : V →L[ℝ] F} {D : V →ₗᵢ[ℝ] Bulk μ (Lift.Vector H)} {value : V → Bulk μ ℝ}

def VolumeDomain (h : X → ℝ) (Q : Set (BulkProbe μ H)) (val : F → X → ℝ)
    (T : V →L[ℝ] F) (D : V →ₗᵢ[ℝ] Bulk μ (Lift.Vector H)) (value : V → Bulk μ ℝ) : Prop :=
  ∀ (Y : Bulk μ ℝ) (G : Bulk μ (Lift.Vector H)) (f : X → ℝ),
    (∃ y, ⇑Y =ᵐ[μ.prod volume] Lift.extend h y) →
    (∃ g, ⇑G =ᵐ[μ.prod volume] Lift.extend h g) →
    MemLp f 2 μ → Integrable f μ → (∫ x, f x ∂μ) = 0 →
    (∀ p ∈ Q, ⟪G, p.field⟫_ℝ + ⟪Y, p.div⟫_ℝ = ∫ x, f x * p.top x ∂μ) →
    ∃ v, value v = Y ∧ D v = G ∧ val (T v) =ᵐ[μ] f

variable [SFinite μ] [CompleteSpace H]

theorem vertical_isometry (B : Surface μ I h H) (rep : Represents B P) (mh : Measurable h)
    (depth : ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ b) (compat : Compatible h P Q)
    (domain : VolumeDomain h Q B.val T D value) :
    ∃ E : U →ₗᵢ[ℝ] V, T ∘L E.toContinuousLinearMap = I ∧
      ∀ u, ⇑(value (E u)) =ᵐ[μ.prod volume] vertical h (B.val (I u)) ∧
        ⇑(D (E u)) =ᵐ[μ.prod volume] vertical h (fun x => flat (B.grad u x)) := by sorry

variable [CompleteSpace U] [CompleteSpace F] [CompleteSpace V]

theorem primal (B : Surface μ I h H) (rep : Represents B P) (mh : Measurable h)
    (depth : ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ b) (compat : Compatible h P Q)
    (domain : VolumeDomain h Q B.val T D value)
    {r : ℕ} {l t : ℝ} (hl : 0 < l) (ht : 0 < t)
    (vol : Level (energy T) r (1/l)) (sw : Level (energy I) r (1/t)) :
    l ≤ t := by sorry

end Primal
section Enclosure
variable {X H F U V W : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {μ : Measure X} {I : U →L[ℝ] F} {J : W →L[ℝ] F} {h : X → ℝ} {slope : X → H}
  {P : Set (Probe X H)} {Q : Set (BulkProbe μ H)}
  {T : V →L[ℝ] F} {D : V →ₗᵢ[ℝ] Bulk μ (Lift.Vector H)} {value : V → Bulk μ ℝ}
  {smooth : Set V} {r : ℕ} {a b S k δ m l s : ℝ}
variable [SFinite μ] [CompleteSpace H] [CompleteSpace F] [CompleteSpace U]
  [CompleteSpace V] [CompleteSpace W]

def variational (r : ℕ) (T : V →L[ℝ] F) := 1 / sInf (Thomson.bounds (energy T) r)

end Enclosure
section Limit
open Asymptotics
variable {X H F U : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {μ : Measure X} [SFinite μ] {I : U →L[ℝ] F} {h : X → ℝ} {slope : X → H}
  {P : Set (Probe X H)} {r : ℕ} {b S m : ℝ}
  {V W : ℝ → Type*}
  [∀ δ, NormedAddCommGroup (V δ)] [∀ δ, InnerProductSpace ℝ (V δ)] [∀ δ, CompleteSpace (V δ)]
  [∀ δ, NormedAddCommGroup (W δ)] [∀ δ, InnerProductSpace ℝ (W δ)] [∀ δ, CompleteSpace (W δ)]
  {T : ∀ δ, V δ →L[ℝ] F} {J : ∀ δ, W δ →L[ℝ] F}

theorem shallow_limit (hb : 0 ≤ b) (hm : 0 < m)
    (B : Surface μ I h H) (rb : Represents B P) (fb : Realizes B P)
    (mh : Measurable h) (ms : AEStronglyMeasurable slope μ)
    (bounds : ∀ᵐ x ∂μ, 0 < h x ∧ h x ≤ b ∧ ‖slope x‖ ≤ S)
    (base : Level (energy I) r (1/m))
    (family : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∃ (A : Surface μ (J δ) (fun x => weight (√δ)⁻¹ (δ * h x)) H)
        (Q : Set (BulkProbe μ H)) (D : V δ →ₗᵢ[ℝ] Bulk μ (Lift.Vector H))
        (value : V δ → Bulk μ ℝ) (smooth : Set (V δ)),
      (∀ x, A.val x =ᵐ[μ] B.val x) ∧ Represents A P ∧ Realizes A P ∧
      Compatible (fun x => δ * h x) P Q ∧
      VolumeDomain (fun x => δ * h x) Q B.val (T δ) D value ∧ Dense smooth ∧
      Tests A (hyperbolic (√δ)⁻¹) (fun x => δ * h x) (fun x => δ • slope x) (T δ) D smooth) :
    (fun δ => 1 - variational r (T δ) / (δ*m)) =O[𝓝[>] (0 : ℝ)] (fun δ => δ) ∧
    Tendsto (fun δ => variational r (T δ) / (δ*m)) (𝓝[>] 0) (𝓝 1) ∧
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < variational r (T δ) ∧
      Level (energy (T δ)) r (1 / variational r (T δ)) ∧
      1 - shallowConstant b S m * δ ≤ variational r (T δ) / (δ*m) ∧
      variational r (T δ) / (δ*m) ≤ 1 := by sorry

end Limit
end Sloshing.Shallow
end

/-! ## Contact -/

section
namespace Sloshing.Contact
open Real Set Filter MeasureTheory ContinuousLinearMap Thomson
open scoped RealInnerProductSpace InnerProductSpace InnerProduct Topology
variable {F V W G X : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [MeasurableSpace X]

theorem cylinder_floor {ν : Measure X} {T : V →L[ℝ] F} {J : W →L[ℝ] F}
    (D : V →ₗᵢ[ℝ] G) (Q : F → G) (weak : ∀ x v, ⟪Q x, D v⟫_ℝ = ⟪x, T v⟫_ℝ)
    {k h l g ρ σ w : ℝ} (hk : 0 < k) (hh : 0 < h) (hl : 0 < l)
    (hg : 0 < g) (hr : 0 < ρ) (hs : 0 ≤ σ)
    (data : ∀ x, Columns ν k h h 0 1 (energy J x) (‖x‖^2) (‖Q x‖^2))
    (ht : Level (energy T) 0 (1/l)) (hj : Level (energy J) 0 (1/(weight k h * k^2)))
    (hd : ∀ y ≠ 0, 0 < energy T y)
    {s : Set F} {grad : F → ℝ} (hgrad : Minimum s grad mass (k^2))
    (cap : Minimum s (potential g ρ σ grad 0) (energy T) w)
    {x : F} (hx : x ∈ s) (hne : x ≠ 0) (hm : grad x = k^2 * mass x)
    {v : V} (hv : T v = x) (hn : ‖v‖^2 = separated k h (grad x) (mass x)) :
    l = k * tanh (k*h) ∧ w = g*l * (1 + σ / (ρ*g) * k^2) := by sorry

omit [CompleteSpace F] in
theorem centered_dense (D : Submodule ℝ F) (hd : Dense (D : Set F))
    (L : F →L[ℝ] ℝ) {u : F} (hu : u ∈ D) (hone : L u = 1) :
    Dense {x : L.ker | (x : F) ∈ D} := by sorry

end Sloshing.Contact
end

/-! ## Regularity -/

section
namespace Sloshing.Regularity
open ContinuousLinearMap Filter Topology
open Master (pencil)
variable {H F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {K : H →L[ℂ] H} (C : F →L[ℂ] H) {R : F →L[ℂ] F} {g : ℝ}

theorem pencil_finite_order (hK : K.IsPositive) (hk : IsCompactOperator K)
    (hg : 0 < g) (hc : IsCompactOperator R) (hR : R.IsPositive)
    {s : ℂ} (hs : IsUnit (1 + s • K)) (hn : ¬ IsUnit (pencil K C R g s)) :
    ∃ V : Submodule ℂ F, ∃ _ : FiniteDimensional ℂ V, ∃ Q : F →L[ℂ] V,
      let S := fun t => pencil K C R g t - V.subtypeL ∘L Q
      let δ := fun t => LinearMap.det (1 + Q ∘L Ring.inverse (S t) ∘L V.subtypeL).toLinearMap
      (∀ᶠ t in 𝓝 s, IsUnit (S t) ∧ (IsUnit (pencil K C R g t) ↔ δ t ≠ 0)) ∧
      AnalyticAt ℂ δ s ∧ analyticOrderAt δ s ≠ 0 ∧ analyticOrderAt δ s ≠ ⊤ := by sorry

theorem pencil_isolated (hK : K.IsPositive) (hk : IsCompactOperator K)
    (hg : 0 < g) (hc : IsCompactOperator R) (hR : R.IsPositive)
    {s : ℂ} (hs : IsUnit (1 + s • K)) :
    ∀ᶠ t in 𝓝[≠] s, IsUnit (pencil K C R g t) := by sorry

end Sloshing.Regularity
end

/-! ## Series -/

section
namespace Sloshing.Series
open ContinuousLinearMap Filter Topology Module Module.End
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : H →L[ℂ] H} {ι : Type*}

structure Modes (K : H →L[ℂ] H) (ι : Type*) where
  basis : HilbertBasis ι ℂ H
  t : ι → ℝ
  pos : ∀ i, 0 < t i
  eigen : ∀ i, K (basis i) = (t i : ℂ) • basis i

namespace Modes
variable (M : Modes K ι)

def rate (i : ι) : ℝ := (M.t i)⁻¹

def coeff (x : H) (i : ι) : ℝ := M.rate i * ‖⟪M.basis i, x⟫_ℂ‖ ^ 2

end Modes
variable [CompleteSpace H]

structure OrderedSeries (M : Modes K ℕ) : Prop where
  decreasing : Antitone M.t
  vanishing : Tendsto M.t atTop (𝓝 0)
  increasing : Monotone M.rate
  divergent : Tendsto M.rate atTop atTop
  positive : ∀ j, 0 < M.rate j
  lower : ∀ j, ‖K‖⁻¹ ≤ M.rate j
  nonneg : ∀ x j, 0 ≤ M.coeff x j
  sum : ∀ x : H, ∀ s ∈ Complex.slitPlane,
    HasSum (fun j => s / (s + M.rate j) * (M.coeff x j : ℂ))
      (s * ⟪x, Master.resolvent K s x⟫_ℂ)

theorem darcy_series {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (J : E →L[ℂ] H) (W : H →L[ℂ] H) (hc : IsCompactOperator J)
    (hj : J.range.topologicalClosure = ⊤) (hw : Function.Injective (adjoint W))
    (hd : ¬ FiniteDimensional ℂ H) :
    ∃ M : Modes (Master.relaxation J 0 W) ℕ, OrderedSeries M := by sorry

open scoped lp
open InnerProductSpace
end Sloshing.Series
end

/-! ## Elimination -/

section
namespace Sloshing.Elimination
open ContinuousLinearMap Master
open scoped InnerProductSpace
variable {V E H Z : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
variable (J : V →L[ℂ] H) (U : E →ₗᵢ[ℂ] Z) (D : V →ₗᵢ[ℂ] Z)
    (G : E →L[ℂ] H) (R : E →L[ℂ] E) {s γ : ℝ}

def Weak (s γ : ℝ) (x : E) (v : V) : Prop :=
  ∀ w, ⟪D w, U x + D v⟫_ℂ + ((s / γ : ℝ) : ℂ) * ⟪J w, J v⟫_ℂ = 0

variable (green : ∀ x w, ⟪D w, U x⟫_ℂ = -⟪J w, G x⟫_ℂ)
include green

theorem reduced (hγ : 0 < γ) (g : ℝ)
    (hu : IsUnit (1 + s • (γ⁻¹ • compliance J))) (x : E) :
    ∃! v : V, Weak J U D s γ x v ∧ ∀ y : E,
      ⟪y, Schur.operator R G g γ (γ⁻¹ • compliance J, s) x⟫_ℂ =
        (g : ℂ) * ⟪U y, U x + D v⟫_ℂ + (s : ℂ) ^ 2 * ⟪y, R x⟫_ℂ := by sorry

theorem identify {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (i : E →ₗᵢ[ℂ] W) (P : W →L[ℂ] W) (hγ : 0 < γ) (g : ℝ)
    (hu : IsUnit (1 + s • (γ⁻¹ • compliance J)))
    (physical : ∀ x, ∃ v, Weak J U D s γ x v ∧ ∀ y : W,
      let z := adjoint i.toContinuousLinearMap y
      ⟪y, P (i x)⟫_ℂ = (g : ℂ) * ⟪U z, U x + D v⟫_ℂ +
        (s : ℂ) ^ 2 * ⟪z, R x⟫_ℂ) (x : E) :
    P (i x) = i (Schur.operator R G g γ (γ⁻¹ • compliance J, s) x) := by sorry

end Sloshing.Elimination
end

/-! ## Density -/

section
namespace Sloshing.Density
open ContinuousLinearMap Filter Topology MeasureTheory Master Set
open scoped InnerProductSpace ENNReal
variable {E F H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {X G : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

omit [CompleteSpace E] in
theorem active (J : E →L[ℂ] Lp ℂ 2 μ) (D : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    {d : X → ℂ} (hm : AEStronglyMeasurable d μ)
    (hd : ∀ u, ∀ᵐ x ∂μ, D u x = d x * u x)
    {core : Set (Lp ℂ 2 μ)}
    (hc : ∀ u : Lp ℂ 2 μ, (∀ᵐ x ∂μ, d x = 0 → u x = 0) → u ∈ closure core)
    (hj : ∀ u ∈ core, ∃ w, J w = u)
    (hl : ∀ u ∈ core, ∃ b : ℝ, 0 < b ∧ ∀ᵐ x ∂μ, u x ≠ 0 → b ≤ ‖d x‖) :
    D.range ≤ (J.range ⊓ D.range).topologicalClosure := by sorry

theorem common (T : E →L[ℂ] F) (J : E →L[ℂ] H)
    (hd : Dense ((J.ker ⊔ T.ker : Submodule ℂ E) : Set E))
    {K : ℝ} (hk : 0 < K)
    (hs : ∀ w : J.ker, energy (T.domRestrict J.ker) w ≤ K ^ 2 * energy T w) :
    ∀ u : E, ∃ w : E, J w = 0 ∧ T w = T u := by sorry

omit [CompleteSpace E] [CompleteSpace G] in
theorem capacity (T : E →L[ℂ] F) (J : E →L[ℂ] H) (A : E →ₗᵢ[ℂ] Lp G 2 μ)
    (value : E → X → ℂ)
    (hd : Dense {u : E | ∃ C : ℝ, ∀ᵐ x ∂μ, ‖value u x‖ ≤ C})
    {χ : ℕ → X → ℝ} (hm : ∀ n, AEStronglyMeasurable (χ n) μ)
    (hχ : ∀ n, ∀ᵐ x ∂μ, χ n x ∈ Icc (0 : ℝ) 1)
    (hc : ∀ᵐ x ∂μ, Tendsto (fun n => χ n x) atTop (𝓝 1))
    {dχ : ℕ → Lp G 2 μ} (hz : Tendsto dχ atTop (𝓝 0))
    (localize : ∀ (u : E) (C : ℝ), (∀ᵐ x ∂μ, ‖value u x‖ ≤ C) → ∀ n, ∃ (v z : E),
      J z = 0 ∧ T v = T z ∧ ∀ᵐ x ∂μ, A v x = χ n x • A u x + value u x • dχ n x) :
    Dense ((J.ker ⊔ T.ker : Submodule ℂ E) : Set E) := by sorry

end Sloshing.Density
end

/-! ## Active -/

section
namespace Sloshing.Active
open Filter Sloshing.Modal
open scoped Real
variable {D : Modes} {ι : Type*} [LinearOrder ι] {r : ι → ℝ}

def levels (D : Modes) : Set ℝ := {a | 0 < D.block a}

structure Enumerates (D : Modes) (r : ι → ℝ) : Prop where
  strict : StrictMono r
  range_eq : Set.range r = levels D

def freqSq (g : ℝ) (r : ι → ℝ) (i : ι) := g * r i

def coupling (D : Modes) (r : ι → ℝ) (i : ι) (_ : Unit) := √(D.block (r i))

variable {dry total impulse ρ moment g : ℝ}
namespace Enumerates
section General
variable (e : Enumerates D r)
include e

theorem steklov_moments {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : E →L[ℝ] H}
    (S : Steklov T) {X : E} {V : ℝ} (hV : ‖X‖ ^ 2 = V)
    (hr : D.rate = S.rate) (hm : D.mass = S.modalMass X ρ) (hg : 0 < g) :
    HasSum (fun i => coupling D r i () * coupling D r i ())
      (ρ * V - ρ * ‖T.ker.starProjection X‖ ^ 2) ∧
    HasSum (fun i => (freqSq g r i)⁻¹ * (coupling D r i () * coupling D r i ()))
      (ρ * ‖T X‖ ^ 2 / g) := by sorry

end General

theorem finite_inputs {N : ℕ} {r : Fin N → ℝ} (e : Enumerates D r)
    (hg : 0 < g) (hd : 0 ≤ dry) (hp : 0 < impulse)
    (hm : HasSum D.mass (total - impulse))
    (hf : HasSum (fun n => D.mass n / D.rate n) (ρ * moment)) :
    let C := Matrix.of (coupling D r)
    let a := freqSq g r
    ∃ y : Fin N → ℝ, Vehicle.Modes (Vehicle.scalar (dry + impulse)) 0 C a 0 y ∧
      (∀ i, 0 < a i) ∧ StrictMono a ∧ (∀ i, C i () ≠ 0) ∧
      Monotone y ∧ (∀ i, 0 ≤ y i) ∧
      (∑ i, C i () * C i ()) = total - impulse ∧
      (∑ i, (a i)⁻¹ * (C i () * C i ())) = ρ * moment / g ∧
      0 < dry + impulse := by sorry

variable {r : ℕ → ℝ} (e : Enumerates D r)
include e

theorem law41exists (hg : 0 < g) (hd : 0 ≤ dry) (hp : 0 < impulse)
    (hu : Tendsto D.rate atTop atTop) (hm : HasSum D.mass (total - impulse))
    (hf : HasSum (fun n => D.mass n / D.rate n) (ρ * moment)) :
    let x := freqSq g r
    ∃ z : ℕ → ℝ, (∀ k, HasSum (fun i => x i / (x i - z k) * D.block (r i))
      (-(dry + impulse))) ∧
      (∀ i, x i < z i ∧ z i < x (i + 1)) ∧
      HasProd (fun i => z i / x i) ((dry + total) / (dry + impulse)) ∧
      HasSum (fun i => (x i)⁻¹ - (z i)⁻¹) (ρ * moment / (g * (dry + total))) := by sorry

end Enumerates
end Sloshing.Active
end

/-! ## Completeness -/

section
namespace Sloshing.Completeness
open Sloshing.Infinite Vehicle Mechanical Matrix Filter

theorem basis {I : Type} [Fintype I] [DecidableEq I] {A R : Square I}
    {b : ℕ → I → ℝ} {x : ℕ → ℝ} (ha : A.PosDef) (hr : R.PosSemidef) (hb : RowsSq b)
    (hx : ∀ i, 0 < x i) (ho : Monotone x) (hu : Tendsto x atTop atTop) :
    ∃ s : Mechanical.Basis A R b x, ∀ p : State I, Sq p.2 →
      HasSum (fun n => massPair A b p (s.modes n) ^ 2) (massPair A b p p) := by sorry

theorem restored {A : Square Six} {K : Square Three} {b d : ℕ → Six → ℝ}
    {x : ℕ → ℝ} {g : ℝ} (_hg : 0 < g)
    (ha : A.PosDef) (hk : K.PosDef) (hb : RowsSq b) (hd : RowsSq d)
    (hx : ∀ i, 0 < x i) (ho : Monotone x) (hu : Tendsto x atTop atTop) :
    Nonempty (Mechanical.Basis A (restoring K) (corrected x g b d) x) := by sorry

end Sloshing.Completeness
end

/-! ## Bottom -/

section
namespace Sloshing.Bottom
open MeasureTheory Set Filter Sloshing.Lift
open scoped Topology RealInnerProductSpace InnerProductSpace InnerProduct
section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k : ℝ} {h : E → ℝ} {x : E} {V : E × ℝ → ℝ}
  {H : Type*} {v : E → Test H}

abbrev auxiliary (k : ℝ) (h : E → ℝ) (v : E → Test H) (x : E) :=
  phi (Shore.shape k) (h x) (v x)

end Calculus
section Horizontal
variable {k : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {h : H → ℝ} {s x : H} {V : H × ℝ → ℝ} {v : H → Test H}

theorem directions (hk : 0 ≤ k) (hx : 0 < h x) (hd : HasGradientAt h s x)
    (hv : ∀ y ∈ Icc 0 (h x), ContDiffAt ℝ 1 V (x, y - h x))
    (he : ∀ᶠ t in 𝓝 x, ∀ y ∈ Icc 0 (h t), (v t).vert y = V (t, y - h t))
    (hg : ∀ y ∈ Icc 0 (h x),
      HasGradientAt (fun t => V (t, y - h x)) ((v x).mixed y) x) :
    Directions (Shore.shape k) (h x) s (v x) (gradient (auxiliary k h v) x) := by sorry

theorem phi_gradient (hk : 0 ≤ k) (hx : 0 < h x) (hd : HasGradientAt h s x)
    (hv : ∀ y ∈ Icc 0 (h x), ContDiffAt ℝ 1 V (x, y - h x))
    (he : ∀ᶠ t in 𝓝 x, ∀ y ∈ Icc 0 (h t), (v t).vert y = V (t, y - h t))
    (hg : ∀ y ∈ Icc 0 (h x),
      HasGradientAt (fun t => V (t, y - h x)) ((v x).mixed y) x)
    (hs : Smooth (v x) (h x)) :
    HasGradientAt (auxiliary k h v) (leibniz (Shore.shape k) (h x) s (v x)) x := by sorry

end Horizontal
section Bank
variable {k x s : ℝ} {h : ℝ → ℝ} {V : ℝ × ℝ → ℝ} {v : ℝ → Test ℝ}

theorem bank_deriv {p : Shore.Law} (z : Shore.Collar p)
    (hd : ∀ᵐ d ∂volume.restrict (Ioc 0 p.δ), HasDerivAt z.h (-z.s d) d)
    (hv : ContDiff ℝ 1 V)
    (he : ∀ d ∈ Ioc 0 p.δ, ∀ y ∈ Icc 0 (z.h d), (v d).vert y = V (d, y - z.h d))
    (hg : ∀ᵐ d ∂volume.restrict (Ioc 0 p.δ), ∀ y ∈ Icc 0 (z.h d),
      HasDerivAt (fun t => V (t, y - z.h d)) ((v d).mixed y) d) :
    ∀ᵐ d ∂volume.restrict (Ioc 0 p.δ),
      deriv (auxiliary p.k z.h v) d =
        leibniz (Shore.shape p.k) (z.h d) (-z.s d) (v d) := by sorry

end Bank
section Distribution
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
  {U : Set H} {u : H → ℝ} {s : H → H} {μ : Measure H}

structure Weak (μ : Measure H) (U : Set H) (u : H → ℝ) (s : H → H) : Prop where
  val : AEStronglyMeasurable u (μ.restrict U)
  grad : AEStronglyMeasurable s (μ.restrict U)
  component : ∀ e, LocallyIntegrableOn (fun x => ⟪s x, e⟫_ℝ) U μ
  parts : ∀ (e : H) (g : H → ℝ), ContDiff ℝ 1 g → HasCompactSupport g → tsupport g ⊆ U →
    IntegrableOn (fun x => u x * fderiv ℝ g x e) U μ ∧
    IntegrableOn (fun x => ⟪s x, g x • e⟫_ℝ) U μ ∧
    (∫ x in U, u x * fderiv ℝ g x e ∂μ) = -(∫ x in U, ⟪s x, g x • e⟫_ℝ ∂μ)

variable [μ.IsAddHaarMeasure]
variable {k : ℝ} {h : H → ℝ} {V : H × ℝ → ℝ} {G : H × ℝ → H} {v : H → Test H}

theorem physical_leibniz (ho : IsOpen U) (hk : 0 ≤ k) (hp : ∀ x ∈ U, 0 < h x)
    (hl : LocallyLipschitzOn U h) (hd : Weak μ U h s)
    (hv : ContDiff ℝ 1 V) (hc : Continuous G)
    (hw : ∀ᵐ z ∂(volume : Measure ℝ), z < 0 →
      Weak μ {x ∈ U | -h x < z} (fun t => V (t,z)) (fun t => G (t,z)))
    (he : ∀ x ∈ U, ∀ y ∈ Icc 0 (h x),
      (v x).vert y = V (x, y - h x) ∧ (v x).mixed y = G (x, y - h x))
    (hs : ∀ᵐ x ∂μ.restrict U, Smooth (v x) (h x)) :
    Weak μ U (auxiliary k h v) (fun x => leibniz (Shore.shape k) (h x) (s x) (v x)) ∧
    ∀ᵐ x ∂μ.restrict U, HasGradientAt (auxiliary k h v)
      (leibniz (Shore.shape k) (h x) (s x) (v x)) x := by sorry

end Distribution
end Sloshing.Bottom
end

/-! ## Banks -/

section
namespace Sloshing.Banks
open MeasureTheory Set Filter Sloshing.Thomson Sloshing.Shore
open scoped RealInnerProductSpace InnerProductSpace InnerProduct
variable {X : Type*} [MeasurableSpace X]

structure Density (μ : Measure X) (ν : Measure ℝ) (d a : X → ℝ) (ρ : ℝ → ℝ) : Prop where
  dist : Measurable d
  angle : Measurable a
  jac : Measurable ρ
  pos : ∀ᵐ r ∂ν, 0 ≤ ρ r
  push : (μ.withDensity (fun z => ENNReal.ofReal (a z ^ 2))).map d =
    ν.withDensity (fun r => ENNReal.ofReal (ρ r))

section Columns

def slice (k h n q ψ : ℝ) := ∫ y in Ioc 0 h,
  n^2 * ((shape k).Z h y)^2 + ((shape k).B h y * ψ - (shape k).D h y * q)^2

end Columns
variable {F W H : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ σ ι : Measure X} {J : W →L[ℝ] F} {w h : X → ℝ} {s : X → H}
  {A : Lift.Surface μ J w H} {p : Law} {k : ℝ}

structure Geometry (A : Lift.Surface μ J w H) (h : X → ℝ) (s : X → H) : Prop where
  depth : Measurable h
  slope : AEStronglyMeasurable s μ
  weight : AEStronglyMeasurable w μ
  grad : ∀ u, AEStronglyMeasurable (A.grad u) μ
  bounds : ∀ᵐ z ∂μ, 0 < w z ∧ w z ≤ h z

structure Interior (ι : Measure X) (h : X → ℝ) (s : X → H) where
  B : ℝ
  S : ℝ
  ceiling : 0 < B
  bounds : ∀ᵐ z ∂ι, h z ≤ B ∧ ‖s z‖ ≤ S

abbrev interval (p : Law) := volume.restrict (Ioc (0:ℝ) p.δ)

structure Chart (A : Lift.Surface μ J w H) (h : X → ℝ) (s : X → H)
    (σ : Measure X) (p : Law) where
  d : X → ℝ
  a : X → ℝ
  b : X → ℝ
  ρ : ℝ → ℝ
  depth : ℝ → ℝ
  slope : ℝ → ℝ
  wt : ℝ → ℝ
  val : F → ℝ → ℝ
  j : W → ℝ → ℝ
  t : W → ℝ → ℝ
  radial : Density σ (interval p) d a ρ
  angular : Density σ (interval p) d b ρ
  mh : Measurable depth
  ms : Measurable slope
  mw : Measurable wt
  mv : ∀ x, Measurable (val x)
  mj : ∀ u, Measurable (j u)
  mt : ∀ u, Measurable (t u)
  bounds : ∀ᵐ r ∂interval p,
    p.ℓ ≤ ρ r ∧ ρ r ≤ p.U ∧ p.c * r^p.α ≤ depth r ∧ depth r ≤ p.H ∧
    |slope r| ≤ p.S * r^(p.α-1) ∧ 0 < wt r ∧ wt r ≤ depth r
  geom : ∀ᵐ z ∂σ, h z = depth (d z) ∧ w z = wt (d z)
  scalar : ∀ x, ∀ᵐ z ∂σ, A.val x z = a z * val x (d z)
  vector : ∀ u, ∀ᵐ z ∂σ,
    ‖w z • A.grad u z‖^2 = a z^2 * j u (d z)^2 + b z^2 * t u (d z)^2 ∧
    ⟪w z • A.grad u z, s z⟫_ℝ = a z * (slope (d z) * j u (d z))
  D : ℝ
  width : p.δ ≤ D
  area : IntervalIntegrable ρ volume 0 D
  weighted : IntervalIntegrable (fun r => ρ r * wt r) volume 0 D
  reduce : ∀ v, Shore.Admissible D ρ (fun r => ρ r * wt r)
      (fun r => (p.m:ℝ)^2 * wt r / ρ r) v →
    ∃ y : W,
      (∀ x : F, IntervalIntegrable (fun r => ρ r * val x r * v r) volume 0 D ∧
        ⟪x, J y⟫_ℝ = ∫ r in (0:ℝ)..D, ρ r * val x r * v r) ∧
      (∀ u : W, IntervalIntegrable (fun r => (p.m:ℝ)^2 * wt r / ρ r * val (J u) r * v r)
          volume 0 D ∧
        ⟪u, y⟫_ℝ = (∫ r in (0:ℝ)..D, ρ r * j u r * (-deriv v r)) +
          ∫ r in (0:ℝ)..D, (p.m:ℝ)^2 * wt r / ρ r * val (J u) r * v r)

section Cost
variable [CompleteSpace F] [CompleteSpace W]

def cost (A : Lift.Surface μ J w H) (h : X → ℝ) (s : X → H) (k : ℝ) (x : F) (z : X) :=
  ∫ y in (0:ℝ)..h z, ‖Lift.field A (shape k) h s x z y‖^2

end Cost
variable [CompleteSpace F] [CompleteSpace W]
section Interior
namespace Interior
variable (i : Interior ι h s)

def factor (J : W →L[ℝ] F) (k : ℝ) := (1 + 2*i.S^2) * (1 + k*i.B) * ‖J‖^2 + i.B

end Interior
end Interior

def massFactor (J : W →L[ℝ] F) := 1 + ‖J‖^4

def regularFactor (J : W →L[ℝ] F) (p : Law) := (1 + p.k * p.H) * ‖J‖^2 + p.H

section Lift
variable [SFinite μ] [CompleteSpace H]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {T : V →L[ℝ] F} {D : V →ₗᵢ[ℝ] Lift.Bulk μ (Lift.Vector H)} {smooth : Set V}

structure Realizes (A : Lift.Surface μ J w H) (h : X → ℝ) (s : X → H) (k : ℝ)
    (T : V →L[ℝ] F) (D : V →ₗᵢ[ℝ] Lift.Bulk μ (Lift.Vector H))
    (Q : F →ₗ[ℝ] Lift.Bulk μ (Lift.Vector H)) : Prop where
  field : ∀ x, ⇑(Q x) =ᵐ[μ.prod volume] Lift.extend h (Lift.field A (shape k) h s x)
  weak : ∀ x v, ⟪Q x, D v⟫_ℝ = ⟪x, T v⟫_ℝ
  integrable : ∀ x, Integrable (cost A h s k x) μ
  norm : ∀ x, ‖Q x‖^2 = ∫ z, cost A h s k x z ∂μ

end Lift
section Parts
variable {τ : Measure X} {q : Law}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {T : V →L[ℝ] F} {D : V →ₗᵢ[ℝ] Lift.Bulk μ (Lift.Vector H)}
  {Q : F →ₗ[ℝ] Lift.Bulk μ (Lift.Vector H)}
end Parts

def bankFactor (J : W →L[ℝ] F) (p : Law) :=
  regularFactor J p + p.hardyFactor * massFactor J

section Operators
variable {G V : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

def Comparison (T : V →L[ℝ] F) (Q : F →L[ℝ] G) : Prop :=
  let P := (Q†).comp Q
  P.IsPositive ∧ IsSelfAdjoint P ∧
    (∀ x, ⟪P x, x⟫_ℝ = ‖Q x‖^2) ∧ (∀ x, energy T x ≤ ⟪P x, x⟫_ℝ) ∧
    ∀ r l, 0 < l → Level (energy T) r (1/l) →
      ∃ m, IsGLB (suprema (fun x => ⟪P x, x⟫_ℝ) r) m ∧ 0 < m ∧ 1 / m ≤ l

end Operators
section Assembly
variable [SFinite μ] [CompleteSpace H]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {T : V →L[ℝ] F} {D : V →ₗᵢ[ℝ] Lift.Bulk μ (Lift.Vector H)} {smooth : Set V}
  {τ : Measure X} {q : Law}

def BoundedLift (A : Lift.Surface μ J w H) (h : X → ℝ) (s : X → H) (k : ℝ)
    (T : V →L[ℝ] F) (D : V →ₗᵢ[ℝ] Lift.Bulk μ (Lift.Vector H)) (C : ℝ) : Prop :=
  ∃ Q : F →L[ℝ] Lift.Bulk μ (Lift.Vector H),
    Realizes A h s k T D Q.toLinearMap ∧ ‖Q‖ ≤ Real.sqrt C ∧
    (∀ x, ‖Q x‖^2 ≤ C * ‖x‖^2) ∧ Comparison T Q

theorem sector (g : Geometry A h s) (i : Interior ι h s) (c : Chart A h s σ p)
    (split : μ = ι + σ) (dense : Dense smooth)
    (tests : Lift.Tests A (shape p.k) h s T D smooth) :
    BoundedLift A h s p.k T D (i.factor J p.k + bankFactor J p) := by sorry

theorem canal (g : Geometry A h s) (i : Interior ι h s)
    (c : Chart A h s σ p) (e : Chart A h s τ q)
    (wave : q.k = p.k) (split : μ = ι + σ + τ) (dense : Dense smooth)
    (tests : Lift.Tests A (shape p.k) h s T D smooth) :
    BoundedLift A h s p.k T D (i.factor J p.k + bankFactor J p + bankFactor J q) := by sorry

end Assembly
section Harmonics
variable {E U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {K : U →L[ℝ] E} {A₁ A₂ : Lift.Surface μ K w H}
variable [SFinite μ] [CompleteSpace H]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {T : V →L[ℝ] F} {D : V →ₗᵢ[ℝ] Lift.Bulk μ (Lift.Vector H)} {smooth : Set V}
end Harmonics
end Sloshing.Banks
end

/-! ## DiskData -/

section
open ContinuousLinearMap Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace Sloshing.DiskData
open Disk
variable {ι D V : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {c : Cylinder ι} {b : ι → D}

structure Chambers (c : Cylinder ι) (b : ι → D) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  upper : V →ₗ[ℂ] D
  lower : V →ₗ[ℂ] D
  above : ∀ i u v, Flow (c.k i) c.d u v → u c.d = 0 →
    ∃ x, upper x = u 0 • b i ∧ lower x = 0 ∧
      ∀ w, ⟪x, w⟫_ℂ = ⟪(-(c.k i * v 0)) • b i, upper w⟫_ℂ
  below : ∀ i p q, Flow (c.k i) (c.H - c.d) p q → q 0 = 0 →
    ∃ y, upper y = 0 ∧ lower y = p (c.H - c.d) • b i ∧
      ∀ w, ⟪y, w⟫_ℂ = ⟪(c.k i * q (c.H - c.d)) • b i, lower w⟫_ℂ

namespace Chambers
variable (P : Chambers c b V)

def jump : V →ₗ[ℂ] D := P.upper - P.lower

end Chambers
section Full
variable {E B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    {d : HilbertBasis (Option ι) ℂ D} {T : E →L[ℂ] B}
    {P : Chambers c (fun i => d (some i)) V}

structure Slit (d : HilbertBasis (Option ι) ℂ D)
    (P : Chambers c (fun i => d (some i)) V) (T : E →L[ℂ] B) where
  extend : B →ₗᵢ[ℂ] D
  inclusion : E →ₗᵢ[ℂ] V
  trace : ∀ w, ∃ z : ℂ, extend (T w) = P.jump (inclusion w) + z • d none

variable {A B' : ℝ → Type*}
    [∀ r, NormedAddCommGroup (A r)] [∀ r, InnerProductSpace ℂ (A r)]
    [∀ r, NormedAddCommGroup (B' r)] [∀ r, InnerProductSpace ℂ (B' r)]

theorem Slit.compare {L : ∀ r, A r →L[ℂ] B' r}
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), IsCompactOperator (L r) ∧ Nonempty (Slit d P (L r))) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsCompactOperator (L r) ∧ Nonempty (Gap.Comparison (L r) c D V) := by sorry

end Full
section Nonconstant
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {J : X →L[ℂ] H} {i : ι}

structure Sector (c : Cylinder ι) (J : X →L[ℂ] H) where
  basis : HilbertBasis ι ℂ H
  chambers : Chambers c basis X
  trace : ∀ w, J w = chambers.jump w

variable [CompleteSpace H] [CompleteSpace X]
namespace Sector
variable (S : Sector c J)
include S

theorem norm_eq (hk : ∀ q, c.k i ≤ c.k q) : ‖Master.compliance J‖ = (c.mode i).C := by sorry

end Sector
end Nonconstant
section Surface
variable {E H X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {e : HilbertBasis ι ℂ E} {f : HilbertBasis ι ℂ H}
    {G : E →L[ℂ] H} {J : X →L[ℂ] H} {R : E →L[ℂ] E}

structure Free (c : Cylinder ι) (e : HilbertBasis ι ℂ E)
    (f : HilbertBasis ι ℂ H) (G : E →L[ℂ] H) where
  u : ι → ℝ → ℂ
  v : ι → ℝ → ℂ
  flow : ∀ i, Flow (c.k i) c.H (u i) (v i)
  bottom : ∀ i, v i 0 = 0
  energy : ∀ i, ⟪u i c.H, c.k i * v i c.H⟫_ℂ = 1
  normal : ∀ i, G (e i) = (c.k i * v i (c.H - c.d)) • f i

namespace Free
variable (F : Free c e f G)

def Mass (R : E →L[ℂ] E) : Prop :=
  ∀ j i, ⟪e j, R (e i)⟫_ℂ = ⟪F.u j c.H • e j, F.u i c.H • e i⟫_ℂ

include F in
theorem flux [CompleteSpace E] [CompleteSpace H] (i : ι) :
    adjoint G (G (e i)) = Uniform.fluxSq (c.mode i) • e i := by sorry

end Free
variable [CompleteSpace H] [CompleteSpace X]
end Surface
section Compactness
variable {E H X κ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]

theorem Slit.compare_of_growth {A B : ℝ → Type*}
    [∀ r, NormedAddCommGroup (A r)] [∀ r, InnerProductSpace ℂ (A r)]
    [∀ r, NormedAddCommGroup (B r)] [∀ r, InnerProductSpace ℂ (B r)] [∀ r, CompleteSpace (B r)]
    {d : HilbertBasis (Option ι) ℂ D} {P : Chambers c (fun i => d (some i)) V}
    {T : ∀ r, A r →L[ℂ] B r} (hk : Tendsto c.k cofinite atTop)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), Nonempty (Slit d P (T r))) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsCompactOperator (T r) ∧ Nonempty (Gap.Comparison (T r) c D V) := by sorry

end Compactness
section Application
open Connected
variable {E H X κ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {e : HilbertBasis ι ℂ E} {G : E →L[ℂ] H} {J : X →L[ℂ] H} {R : E →L[ℂ] E}
    {i : ι} {γ r : ℝ}

theorem Sector.threshold_data {m : Mode} (S : Sector c J) (F : Free c e S.basis G)
    (hR : F.Mass R) (main : c.mode i = m) (hk : ∀ q, q ≠ i → c.k i < c.k q)
    (growth : Tendsto c.k cofinite atTop) :
    IsSelfAdjoint R ∧ IsCompactOperator R ∧ IsCompactOperator (Master.compliance J) ∧
    ‖Master.compliance J‖ ≤ m.C ∧
    (∀ q, R (e q) = (c.mode q).free⁻¹ • e q) ∧
    (∀ q, Master.compliance J (G (e q)) = (c.mode q).C • G (e q)) ∧
    (∀ q, adjoint G (G (e q)) = Uniform.fluxSq (c.mode q) • e q) := by sorry

variable {A B : ℝ → Type*}
    [∀ r, NormedAddCommGroup (A r)] [∀ r, InnerProductSpace ℂ (A r)] [∀ r, CompleteSpace (A r)]
    [∀ r, NormedAddCommGroup (B r)] [∀ r, InnerProductSpace ℂ (B r)] [∀ r, CompleteSpace (B r)]
    {T : ∀ r, A r →L[ℂ] B r} {K : ℝ → H →L[ℂ] H}

theorem interval {full : Cylinder κ} {j : κ} {Ω : Set Gap.Space} {radius a b : ℝ}
    {d : HilbertBasis (Option κ) ℂ D} {P : Chambers full (fun q => d (some q)) V}
    (S : Sector c J) (F : Free c e S.basis G) (hR : F.Mass R)
    (hk : ∀ q, q ≠ i → c.k i < c.k q)
    (h9 : 9 < (c.mode i).ratio)
    (ha : low (c.mode i).freqSq (c.mode i).ratio (c.mode i).C < a)
    (hab : a < b)
    (hb : b < high (c.mode i).freqSq (c.mode i).ratio (c.mode i).C)
    (growth : Tendsto c.k cofinite atTop) (growth' : Tendsto full.k cofinite atTop)
    (hK : K 0 = Master.compliance J)
    (hl : Tendsto K (𝓝[>] 0) (𝓝 (K 0))) (hs : ∀ ε ≥ 0, IsSelfAdjoint (K ε))
    (hk' : ∀ q, full.k j ≤ full.k q) (hm : full.mode j = c.mode i)
    (hrad : 0 < radius) (ht : ∀ᶠ r in 𝓝[>] (0 : ℝ), Gap.Gluing (T r) Ω radius r)
    (hj : ∀ᶠ r in 𝓝[>] (0 : ℝ), Nonempty (Slit d P (T r))) :
    (Ioo a b).Nonempty ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ γ ∈ Icc a b,
      Uniform.Ordered (fun s t => s ∉ Gap.fullSpectrum (T ε) γ ∧
        Uniform.Simple (Uniform.pencil R G c.g K (γ,ε)) s t)
        (γ / (c.mode i).C) (γ * Gap.first (T ε)) := by sorry

end Application
end Sloshing.DiskData
end

/-! ## Herglotz -/

section
namespace Sloshing.Herglotz
open Filter MeasureTheory Set Real
open scoped Topology ENNReal

def subtraction (x : ℝ) := x / (1 + x ^ 2)

structure Subtracted (μ : Measure ℝ) (F : ℝ → ℝ) (a b : ℝ) : Prop where
  support : ∀ᵐ x ∂μ, 0 ≤ x
  nonneg : 0 ≤ b
  integrable : ∀ t : ℝ, 0 < t → Integrable (fun x => (x + t)⁻¹ - subtraction x) μ
  formula : ∀ t : ℝ, 0 < t →
    F t = a - b * t + ∫ x, (x + t)⁻¹ - subtraction x ∂μ

structure Stieltjes (μ : Measure ℝ) (F : ℝ → ℝ) (B : ℝ) : Prop where
  support : ∀ᵐ x ∂μ, 0 ≤ x
  integrable : ∀ t : ℝ, 0 < t → Integrable (fun x => (x + t)⁻¹) μ
  formula : ∀ t : ℝ, 0 < t → F t = B + ∫ x, (x + t)⁻¹ ∂μ

variable {μ ν : Measure ℝ} {F : ℝ → ℝ} {a b B M : ℝ}

def frequency (μ : Measure ℝ) : Measure ℝ :=
  (μ.map Real.sqrt).withDensity (fun w => ENNReal.ofReal w⁻¹)

def squared (ν : Measure ℝ) : Measure ℝ :=
  (ν.withDensity (fun w => ENNReal.ofReal w)).map (fun w => w ^ 2)

def kernel (z : ℂ) (x : ℝ) := ((x : ℂ) - z)⁻¹ - (subtraction x : ℂ)

structure Representation (μ : Measure ℝ) (G : ℂ → ℂ) (a b : ℝ) : Prop where
  nonneg : 0 ≤ b
  weighted : Integrable (fun x => (1 + x ^ 2)⁻¹) μ
  formula : ∀ z : ℂ, 0 < z.im →
    G z = (a : ℂ) + b * z + ∫ x, kernel z x ∂μ

variable {G : ℂ → ℂ}

def Trace (G : ℂ → ℂ) (F : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → Tendsto (fun y : ℝ => (G (-↑t + Complex.I * y)).re)
    (𝓝[>] 0) (𝓝 (F t))

variable {g : ℝ → ℝ}

def Matches (G f : ℂ → ℂ) : Prop :=
  ∀ w : ℂ, 0 < w.re → 0 < w.im → f w = G (w ^ 2)

variable {f : ℂ → ℂ}

def Continuation (G : ℂ → ℂ) (F : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ContinuousAt G (-↑t) ∧ G (-↑t) = ↑(F t)

theorem Representation.of_continuation (h : Representation μ G a b)
    (hc : Continuation G F) (hm : Matches G f)
    (hi : Tendsto F atTop (𝓝 B)) (lo : Tendsto F (𝓝[>] 0) (𝓝 M)) :
    Dissipation.Spectrum (frequency μ) F B ∧ Dark.Boundary (frequency μ) f ∧
      squared (frequency μ) = μ := by sorry

section Operators
open ContinuousLinearMap Master
open scoped InnerProductSpace
variable {E H V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

def physical (M ρ g : ℝ) (L : ℂ → E →L[ℂ] E) (ψ : E) (z : ℂ) :=
  Dissipation.mass M ρ g L ψ (Complex.sqrt (-z))

variable {ρ grav : ℝ} {L : ℂ → E →L[ℂ] E} {ψ : E}
variable (K : H →L[ℂ] H) (C : V →L[ℂ] H) (T : V →L[ℂ] E) (S : H →L[ℂ] H)
variable {v : V} {α : ℝ}
end Operators

theorem Representation.spectrum_of_boundary (h : Representation μ G a b)
    (hc : Continuation G F) (hm : Matches G f) (hi : Tendsto F atTop (𝓝 B))
    (lo : Tendsto F (𝓝[>] 0) (𝓝 M)) (bd : Dark.Boundary ν f) :
    ν = frequency μ ∧ Dissipation.Spectrum ν F B ∧ squared ν = μ := by sorry

theorem squared_atom (hp : ∀ᵐ w ∂ν, 0 < w) {r : ℝ} (hr : 0 < r) :
    squared ν {r ^ 2} = ENNReal.ofReal r * ν {r} := by sorry

end Sloshing.Herglotz
end

/-! ## BoundaryLaw -/

section
namespace Sloshing.BoundaryLaw
open MeasureTheory Filter Topology Master Transmission Herglotz
open scoped InnerProductSpace
variable {E F H Z : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
  {μ : Measure ℝ} {M ρ g a b α : ℝ}
  {K : H →L[ℂ] H} {X : F →L[ℂ] H} {B : F →L[ℂ] E}
  {T : Z →L[ℂ] H} {v : F} {d : Z}

theorem moments (hB : Function.Injective B) (hk : compliance T = K) (hx : X v = T d)
    (hg : 0 < g) (hα : 0 < α)
    (h : Representation μ (physical M ρ g (scaled K X B α) (B v)) a b) :
    let ν := frequency μ
    Dissipation.Spectrum ν (axis K X B α M ρ g (B v)) (M - ρ * (‖v‖ ^ 2 + energy T d)) ∧
    Dark.Boundary ν (Dark.frequency M ρ g (scaled K X B α) (B v)) ∧ squared ν = μ ∧
    (∫ w, w⁻¹ ∂ν) = ρ * (‖v‖ ^ 2 + energy T d) ∧
    (∫ w, (w ^ 3)⁻¹ ∂ν) = ρ * ‖B v‖ ^ 2 / g := by sorry

theorem migration (hB : Function.Injective B) (hk : compliance T = K) (hx : X v = T d)
    {σ : Measure ℝ} (hm : ScalarMeasure K (X v) σ) (hρ : 0 ≤ ρ) (hg : 0 < g)
    {P : ℝ → Measure ℝ}
    (h : ∀ α : ℝ, 0 < α → ∃ a b, Representation (P α)
      (physical M ρ g (scaled K X B α) (B v)) a b) :
    let Q := Dissipation.profile (ρ * ‖v‖ ^ 2) (Response.rates ρ σ)
    Q.real (Set.Ioi 0) = ρ * energy T d ∧
    ∀ f : ℝ → ℝ, Continuous f → ∀ c : ℝ, (∀ x, |f x| ≤ c) →
      Tendsto (fun α => ∫ x, f x ∂Dissipation.rescale (frequency (P α)) α)
        atTop (𝓝 (∫ x, f x ∂Q)) := by sorry

end Sloshing.BoundaryLaw
end
