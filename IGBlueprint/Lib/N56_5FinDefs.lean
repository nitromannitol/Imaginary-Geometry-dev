import IGBlueprint.S56CircleData
import IGBlueprint.Lib.N55_1FinDefs

/-!
# Node 56.5: signed determination and counterflow spectra: the statement and its steps

`Shared56_5` is the statement; the text and all definitions below it are the same on the shared main. The open inputs are two clauses:
`High`, the first clause of 46.3 (`8 ≤ K`), and `Low`, the second clause of 53.4 (`4 < K < 8`). The other clause of 53.4 about the law of the
trace is derived from `Low`; 55.1, 56.1 and 56.4 are used through their proofs from these clauses.

`source K α β` is the flow line seed whose exterior seed is `Seed.counter K α β`. The steps; each of them stands alone:
* `SourceStep`: the numbers of the counterflow seed and of its source, equality `ρ = crit K` included.
* `GraphStep` (deterministic): the graph clauses for the exterior seed from an inward graph.
* `SpectrumStep`: 55.1 for one set of parameters from the law of the trace of its own source.
* `FirstStep`: 38.3 at both sided starts, for all `K > 4`.
* `SingleStep`: below eight with `2 lam K ≤ r` every circle point other than the start is visited at most once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N56_5Fin

open IGBlueprint IGBlueprint.Lib

/-- The clauses of determination for one seed. -/
def Graphs (p : Seed) : Prop :=
  PlaneGraph p ∧ (∃ F, PlaneVersion p F) ∧
    ∀ U m, properData U m → ProperGraph p U m ∧
      ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U

/-- The statement of node 56.5. -/
def Shared56_5 : Prop := ∀ K α β : ℝ, 4 < K → α ≤ -3*chi (dual K)/2 →
    let p := Seed.counter K α β
    p.good ∧ p.r = -fullTurn*(chi (dual K)+α) ∧
    crit K ≤ p.ρ ∧ p.μ = β/Real.sqrt K ∧
    PlaneGraph p ∧ (∃ F, PlaneVersion p F) ∧
    (∀ U m, properData U m → ProperGraph p U m ∧
      ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U) ∧
    (crit K < p.ρ → counterAllSpectra K p.ρ p.μ)

/-- **The first open input**: the first clause of 46.3. -/
def High : Prop := ∀ (K : ℝ) (p : Seed), 8 ≤ K → p.sector K → inwardGraph K p (highStrip K p)

/-- **The second open input**: the second clause of 53.4. -/
def Low : Prop := ∀ (K : ℝ) (p : Seed), narrow K → p.sector K → inwardGraph K p (lowStrip K p)

/-- The seed of the walls of the counterflow line. -/
def source (K α β : ℝ) : Seed := ⟨dual K, (Seed.counter K α β).r / lam (dual K) - 2, -β⟩

/-- The first visits at a sided start. -/
def First (K ρ : ℝ) (a : Radial) : Prop :=
  certainFirst K ρ a ∧ (K < 8 → dimH (a.firstCircle false) = ENNReal.ofReal (2-8/K)) ∧ (8 ≤ K → hasArc (a.firstCircle false))

/-! ### The steps -/

/-- **Step 1.** -/
def SourceStep : Prop := ∀ K α β : ℝ, 4 < K → α ≤ -3*chi (dual K)/2 →
  let p := Seed.counter K α β
  p.good ∧ p.r = -fullTurn*(chi (dual K)+α) ∧ crit K ≤ p.ρ ∧ p.μ = β/Real.sqrt K ∧
    (source K α β).sector K ∧ (source K α β).exteriorSeed K = p

/-- **Step 2.** -/
def GraphStep : Prop := ∀ (K : ℝ) (p : Seed) (G : PlaneField → Curve), inwardGraph K p G → Graphs (p.exteriorSeed K)

/-- **Step 3.** -/
def SpectrumStep : Prop := ∀ K ρ μ : ℝ, 4 < K → crit K < ρ →
  conicalTraceLaw K (counterSource K ρ μ) (conicalPath K (counterSource K ρ μ)) → counterSpectrum K ρ μ

/-- **Step 4.** -/
def FirstStep : Prop := ∀ K ρ μ w v : ℝ, 4 < K → crit K < ρ → sidedStart v → ∀ᵐ a ∂OneRadial K ρ μ w v, First K ρ a

/-- **Step 5.** -/
def SingleStep : Prop := ∀ K ρ μ : ℝ, 4 < K → K < 8 → 2*lam K ≤ (ρ+2)*lam K → counterSpectrum K ρ μ →
  ∀ w v, sidedStart v → ∀ᵐ a ∂OneRadial K ρ (-μ) w v, a.circleBound 1

end IGBlueprint.Lib.N56_5Fin
