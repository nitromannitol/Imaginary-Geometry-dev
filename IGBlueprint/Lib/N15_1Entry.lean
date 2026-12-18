import IGBlueprint.Lib.N15_1Once

/-!
# Node 15.1 (F): the frontier case from the entry input

* `EntryOnceCase K`: in the setting of `FrontierCase K`, almost surely the counterflow does not revisit
  the entry of a pocket of the two walks during its traversal (IG.tex 7152, "the traversal never
  repeats its ends by the opening argument", in the relative chart of the pocket given by IG I,
  Theorem 1.4).
* `frontier_of_entry`: `EntryOnceCase K` gives the frontier order of the walks and the counterflow, with
  the binders of `FrontierCase K`.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_1

open IGBlueprint InteractingSLE InteractingSLE.Theorem14

/-- **The entry input of node 15.1**: almost surely, for every parametrization of the two walks by
complete simple flows, the counterflow does not revisit the entry of a pocket during its traversal. -/
def EntryOnceCase (K : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (b : Steps) (h : Ω → HField)
    (X : Ω → Stage) (E : History Ω),
    b.valid → InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes →
    InteractingSLE.IsCenteredCounterflowDriver (dual K) P h
      (fun t ω => (X ω).W t) (fun ω => (X ω).life) →
    (∀ᵐ ω ∂P, (X ω).life = ⊤ ∧ (X ω).generated) →
    IGHistories (dual K) b P h E →
    ∀ᵐ ω ∂P, ∀ γR γL : ℝ≥0 → ℂ,
      range γR = boundaryWalkSet (dual K) b E .right ω →
      range γL = boundaryWalkSet (dual K) b E .left ω →
      GB11.IsCompleteSimpleFlow γR → GB11.IsCompleteSimpleFlow γL → EntryOnce γR γL (X ω).η

/-- **The frontier order from the entry input**, with the binders of `FrontierCase K`. -/
theorem frontier_of_entry {K : ℝ} (hK : 4 < K) (hent : EntryOnceCase K) :
    ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (b : Steps) (h : Ω → HField)
      (X : Ω → Stage) (E : History Ω),
      b.valid → InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes →
      InteractingSLE.IsCenteredCounterflowDriver (dual K) P h
        (fun t ω => (X ω).W t) (fun ω => (X ω).life) →
      (∀ᵐ ω ∂P, (X ω).life = ⊤ ∧ (X ω).generated) →
      IGHistories (dual K) b P h E →
      ∀ᵐ ω ∂P, ∃ L R : Curve,
        L.finiteTrace = boundaryWalkSet (dual K) b E .left ω ∧
        R.finiteTrace = boundaryWalkSet (dual K) b E .right ω ∧
        frontierOrder L R ((X ω).path.map exchange) := by
  intro Ω _ _ P _ b h X E hb hgff hcf hlife hE
  filter_upwards [walks_frontier hK P b h X E hb hgff hcf hlife hE
    (hent P b h X E hb hgff hcf hlife hE)] with ω ⟨L, R, hL, hR, hc⟩
  exact ⟨L, R, hL, hR, frontierOrder_of_core hc⟩

end IGBlueprint.Lib.N15_1
