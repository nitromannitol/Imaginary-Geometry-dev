import Mathlib
import MoT.SrfChain

/-!
# Poisson point processes (text §4.3: "Use Π Poisson of intensity `ds n_w`"; DMS l. 416)

A Poisson point process of s-finite intensity `μ` is built explicitly: `μ` is a sum of finite
measures; from each one takes a Poisson number of independent points. So its law is a probability
measure by construction, and the thin wedge exists. The word "Poisson point process" is
`Lev.IsPoisson` (LevBasic); that `pointMeasure` has it under `poissonSeq μ` is an open obligation
(`SrfOpen.lean`, `GEN.isPoisson_poissonSeq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

variable {X : Type} [MeasurableSpace X]

/-- The probability proportional to a finite nonzero measure (a point mass if this has no meaning). -/
def prb [Inhabited X] (μ : Measure X) : Measure X :=
  if μ univ = 0 ∨ μ univ = ⊤ then Measure.dirac default else (μ univ)⁻¹ • μ

instance [Inhabited X] (μ : Measure X) : IsProbabilityMeasure (prb μ) := by
  unfold prb
  split_ifs with h
  · infer_instance
  · push Not at h
    exact ⟨by simp [ENNReal.inv_mul_cancel h.1 h.2]⟩

/-- For every piece of the intensity: a Poisson number, and independent points. -/
abbrev PoissonSample (X : Type) : Type := ℕ → ℕ × (ℕ → X)

def poissonSample [Inhabited X] (μ : Measure X) [SFinite μ] : Measure (PoissonSample X) :=
  Measure.infinitePi fun i =>
    (poissonMeasure (sfiniteSeq μ i univ).toNNReal).prod
      (Measure.infinitePi fun _ : ℕ => prb (sfiniteSeq μ i))

instance [Inhabited X] (μ : Measure X) [SFinite μ] : IsProbabilityMeasure (poissonSample μ) := by
  unfold poissonSample; infer_instance

/-- The points, enumerated by `ℕ`; entry `n = (i, j)` is the `j`-th point of the piece `i`. -/
def samplePoints (ω : PoissonSample X) (n : ℕ) : Option X :=
  if (Nat.unpair n).2 < (ω (Nat.unpair n).1).1 then some ((ω (Nat.unpair n).1).2 (Nat.unpair n).2)
  else none

theorem measurable_samplePoints : Measurable (samplePoints : PoissonSample X → ℕ → Option X) := by
  refine measurable_pi_iff.2 fun n => ?_
  have h1 : Measurable fun ω : PoissonSample X => ω (Nat.unpair n).1 := measurable_pi_apply _
  refine Measurable.ite ?_ (measurable_some.comp ((measurable_pi_apply _).comp h1.snd))
    measurable_const
  exact measurableSet_lt measurable_const h1.fst

/-- The law of the enumerated points of a Poisson point process of intensity `μ`. -/
def poissonSeq [Inhabited X] (μ : Measure X) [SFinite μ] : Measure (ℕ → Option X) :=
  (poissonSample μ).map samplePoints

instance [Inhabited X] (μ : Measure X) [SFinite μ] : IsProbabilityMeasure (poissonSeq μ) := by
  unfold poissonSeq; infer_instance

/-- The point measure of an enumerated collection of points. -/
def pointMeasure (r : ℕ → Option X) : Measure X :=
  Measure.sum fun n => (r n).elim 0 Measure.dirac

end MoT
