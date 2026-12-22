import IGBlueprint.S35FusionData
import IGBlueprint.S31SamplesData

/-! Node 35.1: the definitions of the cut of the node into steps. Each step is proved in its own
module against these words. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_1

abbrev ext351 (a : ℂ) (R : ℝ) := win {v : ℂ | R < ‖v-a‖}

def push351 (a : ℂ) (R : ℝ) (v : ℂ) := (R : ℂ) / (v-a)

def shift351 (θ : ℝ) := (-π - (θ - π/2)) * chi 2

structure View351 (a : ℂ) (R : ℝ) (Ω : Type) where
  sample : TreeSample (ext351 a R) Ω
  growth : Ω → Ray
  disk : Ω → DiskField

variable {Ω : Type} [MeasurableSpace Ω] {a : ℂ} {R m θ : ℝ}
  {P : Measure Ω} {z w : ℕ → ℂ} {A B : View351 a R Ω}

def Law351 (P : Measure Ω) (m θ : ℝ) (z w : ℕ → ℂ) (A : View351 a R Ω) :=
  A.sample.valid P (fun _ => m) 2 θ z w ∧
  HasLawOn P (fun x => (A.growth x, A.disk x))
    (maximal (ordinaryInversion 2) dWin (fun _ => shift351 θ - m)) ∧
  ∀ᵐ x ∂P, PullAdd (fun v : ℂ => a + (R : ℂ) / v) (fun _ => shift351 θ)
    (-(A.sample.field x)) (restrictField punctured (A.disk x))

structure Pair351 (P : Measure Ω) (m θ : ℝ) (z w : ℕ → ℂ)
    (A B : View351 a R Ω) : Prop where
  radius : 0 < R
  labels : range w = dyadicSeeds (ext351 a R)
  distinct : Function.Injective w
  l : Law351 P m θ z w A
  r : Law351 P m θ z w B
  indep : IndependentOver P A.sample.field A.sample.extra
  mates : P.map A.sample.extra = P.map B.sample.extra
  same : A.sample.observedAt z =ᵐ[P] B.sample.observedAt z
  extra : A.sample.additional w =ᵐ[P] B.sample.additional w

def Outer351 (a : ℂ) (R : ℝ) (Y : ℕ → OpenPath) (i : ℕ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ n, ∀ v ∈ (Y i n).finiteTrace, R + δ ≤ ‖v-a‖

def At351 (a : ℂ) (R : ℝ) (w : ℕ → ℂ) (X : Ray) (i : ℕ) (t : ℝ) :=
  Ray.live dWin X t ∧ Ray.atPoint dWin 0 X t = push351 a R (w i)

def Read351 (a : ℂ) (R : ℝ) (w : ℕ → ℂ) (Y : ℕ → OpenPath)
    (lt : ℕ → ℕ → Prop) (X : Ray) :=
  (∀ i, (∃ t, At351 a R w X i t) ↔
    Outer351 a R Y i ∧ ∃ b : ℝ, b < 1 ∧ ∀ j, Outer351 a R Y j →
      j = i ∨ lt j i → ‖push351 a R (w j)‖ ≤ b) ∧
  (∀ i j s t, At351 a R w X i s → At351 a R w X j t → (s < t ↔ lt i j)) ∧
  (∀ s t, s < t → Ray.live dWin X t → ∃ i u, s < u ∧ u < t ∧ At351 a R w X i u) ∧
  Ray.consistent (exhauster dWin) X ∧
  ∀ n, (X n).admissibleTo ((X n).exitTime (exhauster dWin n))

def Swept351 (a : ℂ) (R : ℝ) (X : Ray) (o : ℂ) (s : ℝ) :=
  0 < s ∧ Metric.ball o s ⊆ points (ext351 a R) ∧
    ∃ n, MapsTo (push351 a R) (Metric.ball o s) (Ray.code dWin X n).finiteTrace

def Diagonal351 (a : ℂ) (R m θ : ℝ) (z : ℕ → ℂ) :=
  ∀ {Λ : Type} [MeasurableSpace Λ] (Q : Measure Λ) (w : ℕ → ℂ)
    (A B : View351 a R Λ), Pair351 Q m θ z w A B →
      A.sample.field =ᵐ[Q] B.sample.field

end IGBlueprint.Lib.N35_1
