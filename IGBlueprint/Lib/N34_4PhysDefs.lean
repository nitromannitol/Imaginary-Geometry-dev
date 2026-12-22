import IGBlueprint.S27OrderData
import IGBlueprint.CommonGate
import IGBlueprint.DiskWindow

set_option autoImplicit false
noncomputable section

/-! Definitions shared by the physical tests and the physical atlas of node 34.4. -/

namespace IGBlueprint.Lib.N34_4
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

abbrev Policy44 := ℕ → Set ℂ → ℂ → ℂ → ℂ

def Borel44 (F : Policy44) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (K : X → Set ℂ),
    (∀ x, IsCompact (K x)) →
    (∀ L : Set ℂ, IsCompact L → MeasurableSet {x | (K x ∩ L).Nonempty}) →
    ∀ i, Measurable (fun p : X × ℂ × ℂ => F i (K p.1) p.2.1 p.2.2)

def Box44 (M : Set ℂ) : Prop :=
  ∃ u v r : ℚ, 0 < r ∧ M = Metric.closedBall (⟨u,v⟩ : ℂ) (r : ℝ)

def slot44 (F : Policy44) (C : GateChart) (e : Side) (a b : Passage)
    (s t u v r : ℝ) (R : RecordCap) : Prop :=
  R.valid e a b ∧ R.covers a b s t ∧ R.finish < v ∧
  (∀ᶠ x in 𝓝[<] R.incoming, b.pos x ∉ a.pos '' Icc 0 u) ∧
  ∃ (M P : Set ℂ) (i : ℕ) (f : ℂ → ℂ),
    let K := C.map '' (M ∩ (a.pos '' Icc 0 u ∪ b.pos '' Icc 0 R.incoming))
    Box44 M ∧ M ⊆ points C.cap ∧ M ⊆ Metric.ball (a.pos s) r ∧
    Box44 P ∧ P ⊆ C.map '' interior M ∧
    MapsTo (C.map ∘ f) (closure (halfDisk 4)) (interior P) ∧
    EqOn f R.chart.f (closure (halfDisk 2)) ∧
    ContinuousOn f (closure (halfDisk 4)) ∧ InjOn f (closure (halfDisk 4)) ∧
    DifferentiableOn ℂ f (halfDisk 4) ∧ MapsTo f (closure (halfDisk 4)) (interior M) ∧
    f '' (Complex.ofReal '' (e.opp.ray ∩ Icc (-4) 4)) ⊆ a.pos '' Ioc R.old u ∧
    f '' (Complex.ofReal '' (e.ray ∩ Icc (-4) 4)) ⊆ b.pos '' Ico 0 R.incoming ∧
    Disjoint (f '' halfDisk 4) (a.pos '' Icc 0 u ∪ b.pos '' Icc 0 R.incoming) ∧
    EqOn (C.map ∘ f) (F i (K ∩ P) (C.map (b.pos R.incoming))) (halfDisk 4)

end IGBlueprint.Lib.N34_4
