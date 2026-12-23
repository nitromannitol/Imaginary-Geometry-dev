import IGBlueprint.Lib.N30_3FinKern

/-!
# Node 30.3: statements of separate steps, fourth part

Three steps for the kernel `Kern`: a Green pairing which is a distribution on the generating tests is
that distribution; events and energies read from the record; the integers of a prolongation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_3Fin

open IGBlueprint IGBlueprint.Lib.N25_1Fin LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB
  QuantumZipper.K3

/-- **A Green pairing is known from the generating tests.** -/
def GreenDist : Prop :=
  ∀ (U W : Window), ZBAdmissible W → ∀ (ψ : Test U) (T : Fld U),
    (∀ j : ℕ × ℕ, greenCov (points W) ψ (distGen U j) = T (distGen U j)) →
    ∀ χ : Test U, greenCov (points W) ψ χ = T χ

/-- **The event `Hit` and the energies are read from the record of the prolongation.** -/
def HitRead : Prop :=
  ∀ {n m m' : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} (P : Measure Ω) (r : SurveyRun d m Ω)
    (r' : SurveyRun d m' Ω), d.samples P r.h r.γ → (∀ᵐ x ∂P, x ∈ r.positive) → Ext P r r' →
    ∀ v : zsSub (d.b.U : Set ℂ), (∀ l, d.z l ∈ Flat v.1) →
      (∀ a : Charges m, ∃ H : Set (Reports n), MeasurableSet H ∧
        ∀ᵐ x ∂P, r'.Z x ∈ H ↔ x ∈ Hit r r' v.1 a) ∧
      ∃ q : Reports n → ℝ, Measurable q ∧ ∀ᵐ x ∂P, q (r'.Z x) = plateQ d.b.U (hole r' x) v.1

/-- **The integers of a prolongation** are known from its record and the integers of `r`. -/
def ExtBack : Prop :=
  ∀ {n m m' : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} (P : Measure Ω) (r : SurveyRun d m Ω)
    (r' : SurveyRun d m' Ω), d.samples P r.h r.γ → (∀ᵐ x ∂P, x ∈ r.positive) → Ext P r r' →
    (∀ᵐ x ∂P, x ∈ r'.positive ∧ r'.field x = r.field x) ∧
    (∃ ι : Fin m → Fin m', ∀ᵐ x ∂P, ∀ i, r'.s x (ι i) = r.s x i ∧ r'.J x (ι i) = r.J x i) ∧
    Recovers P (fun x => (r'.Z x, r.J x)) r'.J

end IGBlueprint.Lib.N30_3Fin
