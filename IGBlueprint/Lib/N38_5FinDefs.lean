import IGBlueprint.Lib.N38_1FinLev
import IGBlueprint.Lib.N38_4Fin

/-!
# Node 38.5: the steps

`Two ε c`: no point has three visits separated by moves to a distance `ε`. `Sep c`: a point visited twice by the past (up to a
visit of `-1`) is not visited by the future; `Sep' c`: the same with past and future exchanged.

* `FixedStep`: a fixed boundary point is visited once.
* `RimStep`: the repeated boundary points are countable (38.4).
* `LawStep`: the past given its arm, and an independent future (17.1).
* `SideStep`: the counts pass from the pieces in the gaps to a path with two walls.
* `SepStep`: the repeated points of the past on its arm are countable, and the independent future misses each of them.
* `BackStep`: `Sep'` from `Sep` by reversal (17.3).
* `CutStep`: the refinement at the cut point `-1`, from level `m` to level `m + 1`.
* `n38_5_of`: the assembly, by induction on the level.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_1Fin (PastOk Once pastLaw futLaw parts glue)
open IGBlueprint.Lib.N17_2Layout (mapK)
open IGBlueprint.Lib.N17_2Moves (Moves)
open IGBlueprint.Lib.N19_3Fin (Nice)
open IGBlueprint.Lib.N38_1Fin (Vis Many)

attribute [-instance] curveTopology

/-- No point has three visits at the scale `ε`. -/
def Two (ε : ℝ) (c : Curve) : Prop := ∀ z, ¬ Vis c ε 3 z

/-- The refinement has reached the level `m`. -/
def Level (K ε : ℝ) (m : ℕ) : Prop := ∀ g, Nice g → ∀ᵐ c ∂inChart g (critical K), Moves c (ε / 32) m ∨ Two ε c

/-- A point visited twice before a visit of `-1` is not visited after it. -/
def Sep (c : Curve) : Prop := ∀ s v t τ u : unitInterval, s ≤ v → v ≤ t → t ≤ τ → τ ≤ u → c.rep τ = realPt (-1) →
  c.rep s = c.rep t → c.rep v ≠ c.rep t → c.rep u ≠ c.rep t

/-- A point visited twice after a visit of `-1` is not visited before it. -/
def Sep' (c : Curve) : Prop := ∀ u τ t v s : unitInterval, u ≤ τ → τ ≤ t → t ≤ v → v ≤ s → c.rep τ = realPt (-1) →
  c.rep s = c.rep t → c.rep v ≠ c.rep t → c.rep u ≠ c.rep t

/-- **A fixed boundary point is visited once.** -/
def FixedStep : Prop := ∀ K, narrow K → ∀ z ∈ frontier half, ∀ᵐ c ∂critical K, ¬ Many c 2 z

/-- **The repeated boundary points are countable.** -/
def RimStep : Prop := ∀ K, narrow K → ∀ᵐ c ∂critical K, {z | z ∈ frontier half ∧ Many c 2 z}.Countable

/-- The gaps of a path with the left wall `L`. -/
def gaps (L : Curve) : Set Chamber := {C | C.gap L (alongRay .right)}

/-- **The past given its arm, and an independent future.** -/
def LawStep : Prop := ∀ K, narrow K → ∃ θ : Kernel Curve Curve, ∃ _ : IsMarkovKernel θ,
  (∀ᵐ A ∂chordal (dual K) (outgoing (dual K)),
    independentPieces (θ A) (gaps (escaping A)) fun C => inChart C.chart (critical K)) ∧
  (∀ᵐ x ∂chordal (dual K) (outgoing (dual K)) ⊗ₘ θ, PastOk x.1 x.2 ∧
    x.2.finish = pt 0 ∧ Once x.2 (pt 0) ∧ x.2.start = pole ∧ x.2.trace ⊆ closure half) ∧
  AEMeasurable parts (critical K) ∧
  (critical K).map parts =
    ((chordal (dual K) (outgoing (dual K)) ⊗ₘ θ).prod (futLaw K)).map fun x => (x.1.2, glue (x.1.1, x.2))

/-- **From the pieces in the gaps to the path.** -/
def SideStep : Prop := ∀ K, narrow K → ∀ ε > 0, ∀ m, Level K ε m → ∀ (L : Curve) (μ : Measure Curve),
  IsProbabilityMeasure μ → independentPieces μ (gaps L) (fun C => inChart C.chart (critical K)) →
  (∀ᵐ c ∂μ, frontierOrder L (alongRay .right) c ∧ c.trace ⊆ closure half) →
  ∀ G : SphereMap, ContinuousOn G (closure half) → InjOn G (closure half) → (∀ C ∈ gaps L, Nice (G ∘ C.chart)) →
    ∀ᵐ c ∂μ, Moves (mapK G c) (ε / 32) m ∨ Two ε (mapK G c)

/-- **The future misses the repeated points of the past.** -/
def SepStep : Prop := LawStep → FixedStep → RimStep → ∀ K, narrow K → ∀ᵐ c ∂critical K, Sep c

/-- **The past misses the repeated points of the future.** -/
def BackStep : Prop := (∀ K, narrow K → ∀ᵐ c ∂critical K, Sep c) → ∀ K, narrow K → ∀ᵐ c ∂critical K, Sep' c

/-- **The refinement at the cut point `-1`.** -/
def CutStep : Prop := LawStep → SideStep → ∀ K, narrow K → (∀ᵐ c ∂critical K, Sep c ∧ Sep' c) → ∀ ε > 0, ∀ m,
  Level K ε m → ∀ g, Nice g → ε / 32 ≤ sdist (g (realPt (-1))) (g (pt 0)) →
    ε / 32 ≤ sdist (g (realPt (-1))) (g pole) → ∀ᵐ c ∂inChart g (critical K), Moves c (ε / 32) (m + 1) ∨ Two ε c

end IGBlueprint.Lib.N38_5Fin
