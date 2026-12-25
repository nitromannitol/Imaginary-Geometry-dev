import IGBlueprintAudit.IV1_2.Defs.QuantumZipper.Common.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import Mathlib.Probability.Moments.Covariance
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Copies from `ig/quantum_zipper/QuantumZipper/GFF/Defs.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

namespace QuantumZipper

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Dirichlet energy of `f` on `D`, in the paper's `(f,f)_∇` normalization. -/
def dirichletEnergyOn (D : Set ℂ) (f : ℂ → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ z in D, ‖fderiv ℝ f z‖ ^ 2

/-- Squared dual Dirichlet norm of the functional `f ↦ ∫ f dμ` on the test space `V`: this is
`Var⟨h,μ⟩` for `h = Σ αᵢ fᵢ` an orthonormal (in `(·,·)_∇`) expansion over `V`, the paper's
`Σ αᵢ fᵢ` definition of the GFF (Sheffield §1.2, §3). -/
def dualNormSq (D : Set ℂ) (V : Set (ℂ → ℝ)) (μ : Measure ℂ) : ℝ≥0∞ :=
  ⨆ f ∈ {f ∈ V | 0 < dirichletEnergyOn D f},
    ENNReal.ofReal ((∫ x, f x ∂μ) ^ 2 / dirichletEnergyOn D f)

/-- Covariance associated to the dual Dirichlet norm, by polarization. -/
def dualCov (D : Set ℂ) (V : Set (ℂ → ℝ)) (μ ν : Measure ℂ) : ℝ :=
  ((dualNormSq D V (μ + ν)).toReal - (dualNormSq D V μ).toReal - (dualNormSq D V ν).toReal) / 2

/-- Smooth, compactly supported test functions with support in the open set `U`: the test
space for the zero-boundary GFF on `U`. -/
def zeroSpace (U : Set ℂ) : Set (ℂ → ℝ) :=
  {f : ℂ → ℝ | ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ U}

/-- Admissibility class indexing `IsZeroBoundaryGFFOn`/`IsMixedGFF`: finite measures with
compact support in `closure D` and finite dual `V`-norm. -/
def IsAdmissibleDual (D : Set ℂ) (V : Set (ℂ → ℝ)) (μ : Measure ℂ) : Prop :=
  IsFiniteMeasure μ ∧ (∃ K, IsCompact K ∧ K ⊆ closure D ∧ μ Kᶜ = 0) ∧ dualNormSq D V μ < ⊤

end QuantumZipper

end

end
