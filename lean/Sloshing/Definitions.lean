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

def energy (x : E) : ℝ := ‖harmonic T x‖ ^ 2

end

def compliance : H →L[ℂ] H := T ∘L adjoint T

end Traces
section Resolvent
variable {K L : H →L[ℂ] H} {s : ℂ}

def resolvent (K : H →L[ℂ] H) (s : ℂ) : H →L[ℂ] H := Ring.inverse (1 + s • K)

def flux (K : H →L[ℂ] H) (s : ℂ) (x : H) : H := s • resolvent K s x

variable (J : E →L[ℂ] H)

def Weak (L : H →L[ℂ] H) (s : ℂ) (x : H) (w : E) (q : H) : Prop :=
  (∀ v, ⟪v, w⟫_ℂ + ⟪J v, q⟫_ℂ = 0) ∧ q + s • L q = s • (x + J w)

end Resolvent
section Inertia
variable (J : E →L[ℂ] H) (D : H →L[ℂ] H)

def augmented : WithLp 2 (E × H) →L[ℂ] H :=
  (J ∘L WithLp.fstL 2 ℂ E H) + (D ∘L WithLp.sndL 2 ℂ E H)

def excess (d : E) : ℝ := energy (augmented J D) (WithLp.toLp 2 (d, 0))

def UniformInertia (l : ℝ) : Prop :=
  0 < l ∧ ∀ x : H, ∃ y, D y = x ∧ l * ‖y‖ ^ 2 ≤ ‖x‖ ^ 2

end Inertia
section Pencil
variable (K : H →L[ℂ] H) (C : F →L[ℂ] H) (R : F →L[ℂ] F) (g : ℝ)

def material (s : ℂ) : F →L[ℂ] F :=
  1 + adjoint C ∘L (s • (K * resolvent K s)) ∘L C

def pencil (s : ℂ) : F →L[ℂ] F := (g : ℂ) • material K C s + s ^ 2 • R

end Pencil
open MeasureTheory
open scoped ENNReal

structure ScalarMeasure (K : H →L[ℂ] H) (x : H) (μ : Measure ℝ) : Prop where
  support : ∀ᵐ t ∂μ, 0 < t ∧ t ≤ ‖K‖
  calculus : ∀ f : ℂ → ℂ, ContinuousOn f (spectrum ℂ K) →
    Integrable (fun t : ℝ => f t) μ ∧ ⟪x, cfc f K x⟫_ℂ = ∫ t : ℝ, f t ∂μ

def stieltjes (μ : Measure ℝ) : Measure ℝ :=
  (μ.withDensity (fun t => ENNReal.ofReal t⁻¹)).map (fun t => t⁻¹)

section Assembly
variable (J : E →L[ℂ] H) (D W : H →L[ℂ] H)

def relaxation : H →L[ℂ] H := compliance (W ∘L augmented J D)

end Assembly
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

def phi (a u v x y z : ℝ) := (u * x + v * y) * (1 + a * z)

def dx (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) := deriv (fun s => f s y z) x

def dy (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) := deriv (fun s => f x s z) y

def dz (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) := deriv (fun s => f x y s) z

def laplace (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) :=
  dx (dx f) x y z + dy (dy f) x y z + dz (dz f) x y z

def flux (f g : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) :=
  dx f x y z * dx g x y z + dy f x y z * dy g x y z + dz f x y z * dz g x y z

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

def rect (w l : ℝ) := l * ∫ x in -(w / 2)..w / 2, x ^ 2

def halfArea (R : ℝ) := π * ∫ r in (0 : ℝ)..R, r

def rightFirst (R : ℝ) :=
  (∫ θ in -(π / 2)..π / 2, Real.cos θ) * ∫ r in (0 : ℝ)..R, r ^ 2

def leftFirst (R : ℝ) :=
  (∫ θ in π / 2..3 * π / 2, Real.cos θ) * ∫ r in (0 : ℝ)..R, r ^ 2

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

end Energy
section Coefficients

def A0 (x : ℝ) : ℝ := (sinh x * cosh x - x) / (2 * sinh x ^ 2)

def A1 (x : ℝ) : ℝ :=
  if x = 0 then 1 else (sinh x * cosh x + x) / (2 * sinh x * cosh x)

def A2 (x : ℝ) : ℝ :=
  if x = 0 then 1 / 3 else (sinh x * cosh x - x) / (2 * sinh x ^ 3 * cosh x)

def weight (k h : ℝ) := tanh (k * h) / k

variable {x y k h : ℝ}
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
end Equality
section Floor
variable {F : Type*} [NormedAddCommGroup F]

def Minimum (s : Set F) (N D : F → ℝ) (a : ℝ) : Prop :=
  IsGLB {b | ∃ x ∈ s, x ≠ 0 ∧ N x / D x = b} a

def mass (x : F) := ‖x‖^2

def potential (g ρ σ : ℝ) (G K : F → ℝ) (x : F) :=
  g * mass x + σ / ρ * (G x - K x)

variable {s t : Set F} {G K D N : F → ℝ} {g ρ σ μ w w₀ : ℝ}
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
section Shallow
variable {F V W : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

def shallowConstant (B S m : ℝ) := B^2 + (2*S^2/3) * (1+B^2) + B*m

end Shallow
section Sector
variable {F G : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
end Sector
section Examples
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [Nontrivial F]
end Examples
section Hardy
variable {α δ r x : ℝ} {f : ℝ → ℝ}

def primitive (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, f t

end Hardy
section Containers
variable {F V W Z : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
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
end Sloshing
end

/-! ## Signature -/

section
open MeasureTheory Set Filter Topology
namespace Sloshing

def realPencil (μ : Measure ℝ) (a s : ℝ) : ℝ :=
  s ^ 2 + a + ∫ t, s / (s + t) ∂μ

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {a u d : ℝ}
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
end OperatorBarrier
end Sloshing
end

/-! ## Geometry -/

section
open MeasureTheory Set Filter Topology
namespace Sloshing
open scoped InnerProductSpace
section Schur
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [AddCommGroup H] [Module ℂ H]

def InverseJump (V : Submodule ℂ E) (J : E →ₗ[ℂ] H) (g : H → ℂ) (j : H) : Prop :=
  ∃ δ ∈ V, J δ = j ∧ ∀ w ∈ V, ⟪w, δ⟫_ℂ = g (J w)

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

variable {b κ τ : ℝ}

def Three (f : ℝ → ℝ) : Prop :=
  ∃ x y z : ℝ, x < y ∧ y < z ∧ z < 0 ∧ f x = 0 ∧ f y = 0 ∧ f z = 0

def quotient (b κ τ r x : ℝ) := x ^ 2 + (τ + r) * x + (κ * b + r * (τ + r))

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

end Cylinder
namespace Cylinder
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (c : Cylinder ι) (e : HilbertBasis ι ℂ E)

def Overdamped (i : ι) (γ : ℝ) : Prop :=
  ∃ x y z : ℝ, x < y ∧ y < z ∧ z < 0 ∧
    c.Problem e γ x (e i) ∧ c.Problem e γ y (e i) ∧ c.Problem e γ z (e i)

end Cylinder
open scoped lp
end Sloshing.Disk
end

/-! ## Radial -/

section
open MeasureTheory Set Filter Topology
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
section Jump
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def compliance (J : E →L[ℂ] H) (V : Submodule ℂ E) [V.HasOrthogonalProjection] :
    H →L[ℂ] H := J ∘L V.starProjection ∘L adjoint J

end Jump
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

def restoring (K : Square Three) : Square Six := fromBlocks 0 0 0 K

def cyclicBlock (M : Square Six) : Square Three := M.submatrix Sum.inl Sum.inl

def head6 (v : Three → ℝ) : Six → ℝ := Sum.elim 0 v

section Scalar

def scalar (m : ℝ) : Square Unit := Matrix.of fun _ _ => m

variable {m : ℝ} {C : Matrix (Fin N) Unit ℝ}
end Scalar
section Bare
variable {M : Square Six} {K : Square Three} {τ v : Three → ℝ}
  {V : ℕ → Three → ℝ} {c : ℕ → Six → ℝ}
end Bare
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

def darkMass {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ lam : ℝ) (U : Submodule ℂ H) [U.HasOrthogonalProjection] (ψ : H) : ℝ :=
  ρ * lam * ‖U.starProjection ψ‖ ^ 2

def boundaryKernel (r ε w : ℝ) : ℝ :=
  w⁻¹ * (ε / ((w ^ 2 - r ^ 2) ^ 2 + ε ^ 2))

def smooth (loss : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun w => ENNReal.ofReal (2 / π * loss w))

variable {ι : Type*} [Countable ι] {r m : ι → ℝ} {loss : ℝ → ℝ}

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

structure ScaledForms (A : ℝ → ℝ → ℝ) (M R g : ℝ) (μ : Measure ℝ)
    (E : ℝ → Measure ℝ) : Prop where
  gravity : 0 < g
  finite : ∀ u, 0 < u → IsFiniteMeasure (E u)
  support : ∀ u, 0 < u → ∀ᵐ y ∂E u, 0 ≤ y
  scale : ∀ a u : ℝ, 0 < a → 0 < u →
    A a ((a * u) ^ 2) = M - regularized (E u) g (a * u)
  form : ∀ u : ℝ, 0 < u → (E u).real univ = R + ∫ τ, u / (u + τ) ∂μ

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {R g : ℝ} {E : ℝ → Measure ℝ}
section Operators
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [CompleteSpace H]

def shifted (L : ℂ → H →L[ℂ] H) (g : ℝ) (s : ℂ) : H →L[ℂ] H :=
  1 + (s ^ 2 / (g : ℂ)) • L s

def response (L : ℂ → H →L[ℂ] H) (g : ℝ) (ψ : H) (s : ℂ) : H :=
  Ring.inverse (shifted L g s) ψ

def mass (M ρ g : ℝ) (L : ℂ → H →L[ℂ] H) (ψ : H) (s : ℂ) : ℂ :=
  M - (ρ : ℂ) * (s ^ 2 / (g : ℂ)) * ⟪ψ, response L g ψ s⟫_ℂ

variable {L : ℂ → H →L[ℂ] H} {ρ : ℝ}

structure DarkSpace (U : Submodule ℂ H) (L : H →L[ℂ] H) (lam : ℝ) : Prop where
  right : ∀ u ∈ U, L u = (lam : ℂ)⁻¹ • u
  left : ∀ u ∈ U, ∀ v, (lam : ℂ) * ⟪u, L v⟫_ℂ = ⟪u, v⟫_ℂ

variable {U : Submodule ℂ H} [U.HasOrthogonalProjection] {T : H →L[ℂ] H} {lam : ℝ}

def pencil (L : ℂ → H →L[ℂ] H) (g : ℝ) (z : ℂ) : H →L[ℂ] H :=
  L z - ((g : ℂ) / z) • (1 : H →L[ℂ] H)

def interiorMass (M ρ g : ℝ) (L : ℂ → H →L[ℂ] H) (ψ : H) (z : ℂ) : ℂ :=
  M - (ρ : ℂ) * ⟪ψ, Ring.inverse (pencil L g z) ψ⟫_ℂ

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

variable {S : Set X} {d : ℝ}
variable [NormedSpace ℝ X]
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
end Sloshing.Chart
end

/-! ## Coincidence -/

section
namespace Sloshing.Coincidence
open Sloshing.Disk Set Filter Topology

def Root (m : Mode) (γ s : ℝ) : Prop :=
  poly m.freqSq m.ratio (γ / m.C) s = 0

variable {m n : Mode} {γ s : ℝ}
end Sloshing.Coincidence
end

/-! ## Galerkin -/

section
namespace Sloshing.Galerkin
open Sloshing.Vehicle Matrix Filter Topology Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {n r : ℕ} {A R : Square I} {b : ℕ → I → ℝ} {x : ℕ → ℝ}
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

def scaled (a : ℝ) : H →L[ℂ] H := (a : ℂ)⁻¹ • K

def axis (M ρ g : ℝ) (ψ : E) (t : ℝ) : ℝ :=
  (Dissipation.mass M ρ g (surface K C B) ψ (Real.sqrt t)).re

def rigid (B : F →L[ℂ] E) (M ρ g : ℝ) (ψ : E) (t : ℝ) : ℝ :=
  (Dissipation.mass M ρ g (fun _ => compliance B) ψ (Real.sqrt t)).re

variable {M ρ g m : ℝ} {N : ℝ → Measure ℝ} {ψ : E}
variable (S : H →L[ℂ] H) {v : F} {μ : Measure ℝ}

def rates (ρ : ℝ) (μ : Measure ℝ) : Measure ℝ := ENNReal.ofReal ρ • stieltjes μ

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

def Domain (ω : ℕ → ℝ) (y : ℕ → ℂ) : Prop :=
  Summable (fun n => (ω n ^ 2)^2 * ‖y n‖^2)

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

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : E →L[ℝ] H}
open Sloshing.Modal.Compartments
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
variable [CompleteSpace E]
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
variable {A B : ℝ → Type*}
  [∀ r, NormedAddCommGroup (A r)] [∀ r, InnerProductSpace ℂ (A r)] [∀ r, CompleteSpace (A r)]
  [∀ r, NormedAddCommGroup (B r)] [∀ r, InnerProductSpace ℂ (B r)] [∀ r, CompleteSpace (B r)]
  {T : ∀ r, A r →L[ℂ] B r}
  {D V : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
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

end Bank
section Sector
variable {F G V : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
end Sector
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
variable [CompleteSpace H] {K S : H →L[ℂ] H} {C : V →L[ℂ] H} {s : ℂ}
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

end Continuation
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

variable {M ρ g m : ℝ} {N : ℝ → Measure ℝ} {ψ : E}
variable {v : F} {T : G →L[ℂ] H} {d : G} {a : ℝ}
open Response (rates)
variable {μ : Measure ℝ}
section Drive
variable (L : G →L[ℂ] E) (J : G →L[ℂ] H) (D W : H →L[ℂ] H)

def unbaffled (u : G) : G := (L.ker ⊓ J.ker)ᗮ.starProjection u

def embedding : L.kerᗮ →L[ℂ] E := L.domRestrict L.kerᗮ

def jump : L.kerᗮ →L[ℂ] H := W ∘L J.domRestrict L.kerᗮ

def lift : WithLp 2 (L.ker × H) →L[ℂ] H := W ∘L augmented (J.domRestrict L.ker) D

end Drive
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

def Restriction (A : Energies P) (j : Y) {κ : Type*} (full : Cylinder κ) : Prop :=
  ∀ v ≠ 0, ∃ (w : κ → ℝ) (L : ℝ), (∀ i, 0 ≤ w i) ∧
    HasSum (fun i => (full.mode i).free * w i) (A.free j v) ∧
    HasSum (fun i => (full.mode i).rigid * w i) L ∧ L ≤ A.rigid j v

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

variable (hK : K.IsPositive) (hT : IsCompactOperator T)
  (hS : IsSelfAdjoint S) (hsq : S ∘L S = K) (hg : 0 < g)
  (b : Dark.Boundary ν (Dark.frequency M ρ g (Response.surface K C T) ψ))
variable {U G : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  {P : U →L[ℂ] E} {J : U →L[ℂ] G}

def gluedEigenvalues (P : U →L[ℂ] E) (J : U →L[ℂ] G) : Set ℝ :=
  {lam | 0 < lam ∧ ∃ p : U, P p ≠ 0 ∧ J p = 0 ∧
    ∀ v, J v = 0 → ⟪v, p⟫_ℂ = (lam : ℂ) * ⟪P v, P p⟫_ℂ}

include hK hT hS hsq hg b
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
variable [CompleteSpace F] [CompleteSpace W] [CompleteSpace V]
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

open scoped ComplexConjugate

def wave (u v : H) (p : ℝ × ℝ) : ℂ := ⟨F.r u p, F.r v p⟩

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
variable [CompleteSpace U] [CompleteSpace F] [CompleteSpace V]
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
end Sloshing.Active
end

/-! ## Completeness -/

section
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
end Horizontal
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

end Free
variable [CompleteSpace H] [CompleteSpace X]
end Surface
section Compactness
variable {E H X κ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
end Compactness
section Application
open Connected
variable {E H X κ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {e : HilbertBasis ι ℂ E} {G : E →L[ℂ] H} {J : X →L[ℂ] H} {R : E →L[ℂ] E}
    {i : ι} {γ r : ℝ}
variable {A B : ℝ → Type*}
    [∀ r, NormedAddCommGroup (A r)] [∀ r, InnerProductSpace ℂ (A r)] [∀ r, CompleteSpace (A r)]
    [∀ r, NormedAddCommGroup (B r)] [∀ r, InnerProductSpace ℂ (B r)] [∀ r, CompleteSpace (B r)]
    {T : ∀ r, A r →L[ℂ] B r} {K : ℝ → H →L[ℂ] H}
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
end Sloshing.BoundaryLaw
end
