import IGBlueprint.Lib.N78_1FinCut
import IGBlueprint.Lib.N78_1FinEvt
import IGBlueprint.Lib.N78_1FinRul

/-! Node 78.1: `cuts` put into the root. `observed_exists` rests on `decor_law` and the one fact `OnceStep` on the paths (weaker than `OpenPointStep`).
`experimentsEndWell_of_open` is the root with the pieces which are open. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- **Open.** The words of the piece `decor_law` of the other group. -/
def DecorLaw : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u),
    ∃ δ : Decor, (∀ e, Measurable (δ e)) ∧ Measurable δ.field ∧ GoodOn p P δ ∧
      ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        (∀ s, ∃ Q : Measure OuterTrial, OuterTrial.gaussianAfter Q p s ∧ OuterTrial.tested Q ∧
          Q.restrict {x | x.test = true} = onSuccess (S.R δ u D) ∧ FlowClause p Q s) ∧
        ∀ᵐ x ∂onSuccess (S.R δ u D), x.observation.matched p

/-- The fact on the paths which `cuts` uses, at the levels of the experiments: the second path visits the mark once. Weaker than `OpenPointStep`. -/
def OnceStep : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u →
  ∀ k : ℕ, IGBlueprint.Lib.N78_SexFin.OnceAt P (u - (k : ℝ))

theorem onceStep_of_open (hZ : IGBlueprint.Lib.N78_SexFin.OpenPointStep) : OnceStep :=
  fun p P hp hP _ _ _ => IGBlueprint.Lib.N78_SexFin.onceAt_of_open hZ p P hp hP _

/-- **`observed_exists`** from `decor_law` and `OnceStep`. -/
theorem observed_exists_of (hD : DecorLaw) (hO : OnceStep) : ObservedExists := by
  intro p P hp hP u hu
  obtain ⟨δ, hm, hf, hg, hl⟩ := hD p P hp hP u hu
  exact ⟨δ, hm, hf, hg, fun J hJ e S => cuts_of_once p P hp hP u hu (hO p P hp hP u hu) δ hm hg J hJ e S, hl⟩

/-- **The root** with everything put in that is proved: `cuts`, `geometry_ae`, `ends_ae`, `retained_measurable`, `trial_events`, the glue of `rules`. The open
pieces are the eight hypotheses. -/
theorem experimentsEndWell_of_open (source_exists : SourceExists) (trial_measurable : TrialMeas) (hD : DecorLaw) (hO : OnceStep)
    (held_rules : HeldRules) (held_determines : HeldDetermines) (inner_independent : InnerIndependent) (positive : Positive) : ExperimentsEndWell :=
  experimentsEndWell_of_pieces source_exists trial_measurable (trialEvents trial_measurable) (observed_exists_of hD hO)
    (rules_of held_rules held_determines inner_independent) positive

end IGBlueprint.E3
