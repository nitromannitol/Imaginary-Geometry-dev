import IGBlueprint.Lib.N30_2FinDefs

/-!
# Node 30.2: assembly from the separate steps

`n30_2_of_steps`: the frozen conclusion of node 30.2 from the steps of `N30_2FinDefs.lean`, the passage from
geometric to full records (`GeomAll`) and the read-off of the mean (`ReadOff`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_2Fin
open IGBlueprint IGBlueprint.Lib.N22_1Fin

/-- **A schedule adapted to the geometric records is adapted to the full records.** -/
def GeomAll {n : ℕ} (d : Survey n) (m : ℕ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld d.b.U) (γ : Ω → Fin n → Ray)
    (s : Ω → Schedule n m), d.samples P h γ → (∀ᵐ x ∂P, Schedule.noFull (s x)) →
    Schedule.adapted d.b.U d.z P γ s .geometric → Schedule.adapted d.b.U d.z P γ s .all

/-- **The mean is read from the record.** -/
def ReadOff {n : ℕ} (d : Survey n) (m : ℕ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (r : SurveyRun d m Ω), StdAe P → d.samples P r.h r.γ →
    Schedule.adapted d.b.U d.z P r.γ r.s .all → r.compact P → (∀ᵐ x ∂P, x ∈ r.positive) →
    ∃ M : Ω → Fld d.b.U,
      SplitMean d.b P (readSigma P fun x => (r.R x, d.b.gauge.pin (M x))) r.h r.complement M ∧
      Recovers P r.R fun x => shift (M x) (-(r.origin x : ℝ) * d.p.r)

/-- **Node 30.2 from its steps.** -/
theorem n30_2_of_steps {n m : ℕ} {d : Survey n} (hB : OneRequest d) (hA : Canonical d m) (hA' : PullBack d m)
    (hJ : MarkedOf d m) (hF : CommonSeedOf d m) (hG : GeomAll d m) (hR : ReadOff d m)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (r : SurveyRun d m Ω)
    (hr : r.legal P) (hc : r.compact P) : (∃ M, r.marked P M) ∧ r.commonSeed P := by
  obtain ⟨hs, ha⟩ := hr
  have hall : Schedule.adapted d.b.U d.z P r.γ r.s .all := ha.elim (hG P r.h r.γ r.s hs hc) fun h => h.1
  obtain ⟨Ω', _, P', r', Ψ, hstd, hΨ, hP', hs', ha', hc', he⟩ := hA P r hs hall hc
  exact hA' P P' r r' Ψ hΨ hP' he ⟨hJ P' r' hs' ha' hc' (hR P' r' hstd hs' ha' hc'), hF hB P' r' hs' ha' hc'⟩

end IGBlueprint.Lib.N30_2Fin
