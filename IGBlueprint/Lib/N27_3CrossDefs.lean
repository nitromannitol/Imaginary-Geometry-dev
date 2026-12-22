import IGBlueprint.Lib.N27_3Defs
import InteractingSLE.Frozen.Spec.IsFirstContact
import InteractingSLE.Frozen.Spec.CrossesFromRightAt

/-! Definitions of the negative gap of node 27.3, word for word from the root check. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

structure LiveParam (a : Passage) where
  η : ℝ≥0 → ℂ
  life : ℝ≥0∞
  q : ℝ → ℝ≥0
  zero : q 0 = 0
  mono : StrictMonoOn q (Ico 0 1)
  cont : ContinuousOn q (Ico 0 1)
  onto : BijOn q (Ico 0 1) {r | (r : ℝ≥0∞) < life}
  pos : ∀ u ∈ Ico 0 1, η (q u) = a.pos u
  simple : InjOn a.pos (Ico 0 1)
  path : ContinuousOn a.pos (Ico 0 1)


def CrossData (k : ℝ) (g : GatePair) (h : HField) (e : Side) (s t : ℝ) :=
  let a := g.first k h
  let b := g.second k h
  ∃ A : LiveParam a, ∃ B : LiveParam b,
    a.pos 0 = (g.x : ℂ) ∧ b.pos 0 = (g.y : ℂ) ∧
    InteractingSLE.IsFirstContact A.η A.life B.η B.life (A.q s) (B.q t) ∧
    (match e with
     | .right => InteractingSLE.CrossesFromRightAt B.η B.life (B.q t) A.η A.life (A.q s)
     | .left => InteractingSLE.CrossesFromRightAt A.η A.life (A.q s) B.η B.life (B.q t)) ∧
    ∀ v ∈ Ioo t 1, ¬ b.pos '' Ioo t v ⊆ a.pos '' Ico s 1

end IGBlueprint.Lib.N27_3
