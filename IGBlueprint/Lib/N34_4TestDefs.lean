import IGBlueprint.Lib.N34_4AtlasDefs

/-! The physical tests of node 34.4: the readers of the exit, the gate test and the two
relations of the comparison of two readings. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_3

abbrev Exit44 := Fld (hCap 2) → Curve
abbrev Readers44 := Side → ℝ → Exit44

def Right44 (k : ℝ) (G : Readers44) :=
  ∀ e : Side, ∀ m : ℝ, -2 < m → Measurable (G e m) ∧
    ∀ᵐ p ∂localReference k (Word.one e.opp 0 m), G e m p.2 = p.1

def gateRead44 (k : ℝ) (F : Policy44) (G : Readers44)
    (g : GatePair) (C : GateChart) : Set HField :=
  {h | ∀ O : Window, C.good O → ∀ e : Side, g.ordered k e →
    let a := g.first k h
    let b := g.second k h
    ∀ s t : ℝ, (s,t) ∈ a.gateContacts b → a.pos s ∈ points C.cap →
      (∃ u > s, a.gateArc u) → (∃ v > t, b.gateArc v) →
      ∃ u > s, ∃ v > t, ∃ r > 0,
        a.gateArc u ∧ b.gateArc v ∧
        ∀ R, slot44 F C e a b s t u v r R →
          G e (e.sign * g.height k / lam k - 2) (R.field k g.β h) = R.segment b}

def seen44 (k : ℝ) (F : Policy44) (G : Readers44) {O : Window} (h : Fld O)
    (a b : Passage) (s t : ℝ) (e : Side) (d : ℝ) : Prop :=
  ∃ (g : GatePair) (C : GateChart) (H' : HField) (f j : ℝ → ℝ)
    (l r m n : ℝ),
    g.ordered k e ∧ g.height k = d ∧ H' ∈ gateRead44 k F G g C ∧
    H' ∈ covers44 k F g C ∧ C.good O ∧
    coordField C.cap C.map C.arg (chi k) h = restrictField C.cap H' ∧
    s ∈ Ioo l r ∧ t ∈ Ioo m n ∧
    Follows C k a (g.first k H') l r f ∧ Follows C k b (g.second k H') m n j

def incident44 {O : Window} (h h' : Fld O) (a b c : Passage)
    (s t v : ℝ) (e : Side) :=
  ∃ (L : Flattening) (r : ℝ), 0 < r ∧ L.straight a s ∧
    L.fromSide e b t ∧ L.fromSide e c v ∧
    Metric.ball (a.pos s) r ⊆ points O ∧
    ∀ U : Window, points U ⊆ {z ∈ Metric.ball (a.pos s) r |
      0 < -e.sign * (L.F z).im} → restrictField U h = restrictField U h'

end IGBlueprint.Lib.N34_4
