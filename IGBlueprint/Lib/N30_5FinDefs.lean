import IGBlueprint.Lib.N30_4FinDefs

/-!
# Node 30.5: the separate steps

Statements of the steps of the proof which can be proved on their own. Each is a `def … : Prop`.
A run is `Obs` if its sample has the law of the survey, its schedule is adapted to the full records, and the
completed rays leave every compact set of a proper window. Complete requests are allowed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_5Fin
open IGBlueprint

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- A run with complete requests, adapted to the full records. -/
def Obs {d : Survey n} (P : Measure Ω) (r : SurveyRun d m Ω) : Prop :=
  d.samples P r.h r.γ ∧ Schedule.adapted d.b.U d.z P r.γ r.s .all ∧ r.escapes P

/-- The samples on which all completed rays leave every compact set. -/
def esc {d : Survey n} (r : SurveyRun d m Ω) : Set Ω :=
  {x | d.b.U = ⊤ ∨ ∀ j, (r.s x j).atCut = .full →
    Ray.escapes d.b.U (d.z (r.s x j).label) (r.γ x (r.s x j).label)}

/-- On the samples of `esc r` the relative integers inside the components are read from the geometric record. -/
def RelOn {d : Survey n} (P : Measure Ω) (r : SurveyRun d m Ω) : Prop :=
  open Classical in ∃ F : Reports n → Fin m → Fin m → Option ℤ, Measurable F ∧ ∀ᵐ x ∂P, x ∈ esc r →
    F (r.Z x) = fun i j => if r.sameComponent x i j then some (r.J x i - r.J x j) else none

/-- The run which completes every ray, in the order of the labels. -/
def famRun (d : Survey n) (h : Ω → Fld d.b.U) (γ : Ω → Fin n → Ray) : SurveyRun d n Ω :=
  ⟨h, γ, fun _ j => ⟨j, .full, false⟩⟩

/-- The survey of some of the labels. -/
def sub (d : Survey n) {k : ℕ} (e : Fin k → Fin n) : Survey k := ⟨d.b, d.p, d.z ∘ e, d.θ ∘ e⟩

/-! ### Topology of the complete ranges -/

/-- **A complete ray is a finite path on every compact set.** In the plane this is transience (node 20.1),
in a proper window it is the hypothesis. -/
def RangeLocal (d : Survey n) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld d.b.U) (γ : Ω → Fin n → Ray), d.samples P h γ →
    ∀ᵐ x ∂P, ∀ i, (d.b.U = ⊤ ∨ Ray.escapes d.b.U (d.z i) (γ x i)) → ∀ L ⊆ points d.b.U, IsCompact L →
      ∃ k, Ray.rangeAt d.b.U (d.z i) (γ x i) ∩ L ⊆ (Ray.geometry d.b.U (d.z i) (γ x i) k).finiteTrace

/-- **The observed set is relatively closed.** -/
def ClosedFull (d : Survey n) (m : ℕ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (r : SurveyRun d m Ω), Obs P r → ∀ᵐ x ∂P,
    (∀ j, (r.s x j).seen d.b.U d.z (r.γ x) ⊆ points d.b.U ∧
      points d.b.U ∩ closure ((r.s x j).seen d.b.U d.z (r.γ x)) ⊆ (r.s x j).seen d.b.U d.z (r.γ x)) ∧
    points (r.complement x) = points d.b.U \ ⋃ j, (r.s x j).seen d.b.U d.z (r.γ x)

/-- **In the plane no charge has finite cost**: all complete rays are unbounded and connected, so two different
values cost at least a multiple of `log R` on the annulus of radius `R`. -/
def PlaneLattice (d : Survey n) (m : ℕ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (r : SurveyRun d m Ω), Obs P r → d.ordinary → r.allLabels P →
    d.b.U = ⊤ → ∀ᵐ x ∂P, r.lattice x (r.stages x) = {0}

/-! ### The marked kernel -/

/-- **The marked kernel with complete rays.** Nothing is assumed on the completed rays; the covariance is stated on
the samples on which they all escape. -/
def MarkedOn (d : Survey n) (m : ℕ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (r : SurveyRun d m Ω), d.samples P r.h r.γ →
    Schedule.adapted d.b.U d.z P r.γ r.s .all → ∃ M : Ω → Fld d.b.U,
      let P₁ := P.restrict r.positive
      Recovers P₁ r.R M ∧
      (∀ᵐ x ∂P₁, x ∈ esc r → HarmonicDist (M x) (points (r.complement x))) ∧
      ∀ φ : Test d.b.U, ∀ᵐ x ∂P₁, x ∈ esc r →
        condExp (readSigma P₁ r.R) P₁ (fun y => cis (r.field y φ)) x =
          charGaussian (M x φ) (greenCov (points (r.complement x)) φ φ)

/-- **All clauses of `marked`** for a run whose completed rays escape. -/
def MarkedFull (d : Survey n) (m : ℕ) : Prop :=
  MarkedOn d m → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (r : SurveyRun d m Ω), Obs P r →
    ∃ M, r.marked P M

/-- **The mixture over the integers.** -/
def MixtureFull (d : Survey n) (m : ℕ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (r : SurveyRun d m Ω) (M : Ω → Fld d.b.U),
    d.samples P r.h r.γ → r.marked P M → r.mixture P M

/-! ### The integers -/

/-- The frozen node 30.4. -/
def Input30_4 : Prop :=
  ∀ {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} (P : Measure Ω) (r : SurveyRun d m Ω)
    (_hr : r.legal P) (_hc : r.compact P),
    (∃ M, r.marked P M ∧ r.prescriptions P M ∧ r.mixture P M ∧ (r.geometric P → r.compactLaw P M)) ∧
    (d.ordinary → r.resumes P)

/-- **Relative integers for geometric schedules** with complete rays, from compact runs. A contact of a cut ray at a
time before its cut, or of a complete ray, is seen by a compact geometric run of two requests. The other contacts, at
the tips of two cut rays, need the comparison with a compact run in which the complete rays are cut at rational times and
their tails are given in advance. -/
def RelMixed (d : Survey n) : Prop :=
  Input30_4 → (∀ m, MarkedOn d m) → d.ordinary → ∀ (m : ℕ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (r : SurveyRun d m Ω), d.samples P r.h r.γ → r.geometric P → RelOn P r

/-- **Relative integers for held schedules**, from geometric schedules. For two lists of answers the run which takes the
earlier of the two proposed cuts, and only seeds after the proposed labels differ, is geometric. -/
def RelHeld (d : Survey n) : Prop :=
  (∀ (m : ℕ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (r : SurveyRun d m Ω), d.samples P r.h r.γ →
    r.geometric P → RelOn P r) →
  ∀ (m : ℕ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (r : SurveyRun d m Ω), d.samples P r.h r.γ →
    r.held P → RelOn P r

/-- **The law of the integers of all complete rays**, from the limit clause of 30.3. No ray has to escape. -/
def FamilyLaw : Prop :=
  ∀ {n : ℕ} (d : Survey n) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld d.b.U)
    (γ : Ω → Fin n → Ray), d.samples P h γ → d.ordinary → (famRun d h γ).terminalLaw P

/-- **A geometric schedule which completes every ray** has the same record as the family of all complete rays, and its
integers differ from those of the family by geometric ones. -/
def FamilyMove (d : Survey n) (m : ℕ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (r : SurveyRun d m Ω), Obs P r → r.geometric P → d.ordinary →
    r.allLabels P → (famRun d r.h r.γ).terminalLaw P → r.terminalLaw P

/-- **Containment**, from the relative integers and the law of each family of complete rays. The interpolation
of the complete rays is changed near the compact pieces, with bounded energy. -/
def ContainedOf (d : Survey n) (m : ℕ) : Prop :=
  FamilyLaw → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (r : SurveyRun d m Ω), Obs P r → d.ordinary →
    r.relativeKnown P → r.contained P

/-! ### Continuation -/

/-- **The continuation at a current cut which depends on complete rays.** -/
def CurrentFull (d : Survey n) : Prop :=
  (∀ m, MarkedOn d m) → CapVersion d.p.q (capGraph d.p.q) → d.ordinary → ∀ (m : ℕ) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) (r : SurveyRun d m Ω), Obs P r → ∀ᵐ x ∂P, ∀ i s, r.precontact x i s →
      r.current x i s → N30_4Fin.Starts d.p d.b.U (d.z i) (d.θ i) (r.γ x i) (r.h x) s

/-- **The field is read from the record and the field off the observed set.** -/
def FieldFull (d : Survey n) (m : ℕ) : Prop :=
  d.ordinary → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (r : SurveyRun d m Ω), Obs P r →
    Recovers P (fun x => (r.R x, (⟨r.complement x, restrictField (r.complement x) (r.field x)⟩ : Patch))) r.field

/-- **The code of all continuations is read from the record and the field.** -/
def CodeFull (d : Survey n) (m : ℕ) : Prop :=
  d.ordinary → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (r : SurveyRun d m Ω), Obs P r →
    Recovers P (fun x => (r.R x, r.field x)) r.resumeCode

end IGBlueprint.Lib.N30_5Fin
