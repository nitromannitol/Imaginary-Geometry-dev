import IGBlueprint.SurveyKernels

/-!
# Node 30.4: the separate steps

Statements of the steps of the proof which can be proved on their own. Each is a `def … : Prop`.
A run is `Fit` if its sample has the law of the survey, its schedule is adapted to the full records, and
no request is complete. `Starts` says, for one ray at the time `s`, that its next piece is read by the cap
graph from the field near its tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4Fin
open IGBlueprint

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- A compact run whose schedule is adapted to the full records. -/
def Fit {d : Survey n} (P : Measure Ω) (r : SurveyRun d m Ω) : Prop :=
  d.samples P r.h r.γ ∧ Schedule.adapted d.b.U d.z P r.γ r.s .all ∧ r.compact P

/-- A compact run whose schedule is adapted to the geometric records. -/
def Geo {d : Survey n} (P : Measure Ω) (r : SurveyRun d m Ω) : Prop :=
  d.samples P r.h r.γ ∧ r.geometric P ∧ r.compact P

/-- The frozen node 30.3. -/
def Input30_3 : Prop :=
  ∀ {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} (P : Measure Ω) (r : SurveyRun d m Ω)
    (_hf : d.samples P r.h r.γ) (_ho : d.ordinary) (_ha : r.geometric P) (_hc : r.compact P)
    (_hp : ∀ᵐ x ∂P, x ∈ r.positive) (_hr : r.relativeKnown P),
    (∃ M, r.marked P M ∧ r.compactLaw P M) ∧ ∀ g : Advances r, g.beforeJoin P → g.limitLaw P

/-! ### The marked kernel -/

/-- **The mixture over the integers.** -/
def MixtureOf (d : Survey n) (m : ℕ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (r : SurveyRun d m Ω) (M : Ω → Fld d.b.U),
    Fit P r → r.marked P M → r.mixture P M

/-- **The boundary values away from the observed set**, in the energy sense. -/
def EnergyOf (d : Survey n) (m : ℕ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (r : SurveyRun d m Ω) (M : Ω → Fld d.b.U),
    Fit P r → r.marked P M → d.b.U ≠ ⊤ → ∀ᵐ x ∂P.restrict r.positive,
      ∀ g, plateau (Schedule.union d.b.U d.z (r.γ x) (r.s x)) d.b.U g 1 →
        dirichletMember (r.complement x) (fun z => (1 - g z) * (hvalue (M x) z - d.b.m z))

/-- **The boundary values at the banks of the rays.** -/
def BanksOf (d : Survey n) (m : ℕ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (r : SurveyRun d m Ω) (M : Ω → Fld d.b.U),
    Fit P r → r.marked P M → ∀ᵐ x ∂P.restrict r.positive,
      ∀ j : Fin m, ∀ t : ℚ, (r.s x j).atCut.containsTime t →
        let i := (r.s x j).label
        let z := d.z i
        let U := around d.b.U z
        let e := (Ray.atClock U (r.γ x i) t).addIndex (-r.origin x)
        Ray.live U (r.γ x i) t → e.freshTip t →
        ∀ f : ℂ → ℂ, ∀ R : ℝ, 0 < R →
          ContinuousOn f (closure (halfDisk R)) → InjOn f (closure (halfDisk R)) →
          DifferentiableOn ℂ f (halfDisk R) → MapsTo f (halfDisk R) (points (r.complement x)) →
          (∀ y ∈ Ioo (-R) R, f y - z ∈ e.trace t) →
          ∀ u ∈ Ioo 0 R, oddAcross u
            (fun w => hvalue (M x) (f w) - (e.mean d.p t (f w - z) - d.θ i * d.p.σ))

/-! ### The integers -/

/-- The run without its last request. -/
def initRun {d : Survey n} (r : SurveyRun d (m + 1) Ω) : SurveyRun d m Ω :=
  ⟨r.h, r.γ, fun x => Fin.init (r.s x)⟩

/-- **One more request.** For ordinary rays, if the relative integers inside the components of the first
requests are read from their geometry, then the same holds with one more request. The new ray may join
several components; it is stopped at the first contact with each of them, and 30.3 is used at each contact. -/
def OneMoreJoin (d : Survey n) : Prop :=
  Input30_3 → d.ordinary → ∀ (m : ℕ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (r : SurveyRun d (m + 1) Ω), Geo P r → (initRun r).relativeKnown P → r.relativeKnown P

/-- **The posterior of a geometric run of rays from one seed**, the first conclusion of 30.3 without the
hypothesis that the rays are ordinary. -/
def ConicalLaw (d : Survey n) (m : ℕ) : Prop :=
  d.conical → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (r : SurveyRun d m Ω), Geo P r →
    (∀ᵐ x ∂P, x ∈ r.positive) → r.relativeKnown P → ∃ M, r.marked P M ∧ r.compactLaw P M

/-! ### Continuation -/

/-- **One measurable cap graph for all words and radii.** -/
def CapExists : Prop := ∀ k : ℝ, flowing k → ∃ G, CapVersion k G

/-- The ray `γ` from `z` goes on from the time `s`, in every small cap at its tip, as the cap graph of the field. -/
def Starts (p : Seed) (U : Window) (z : ℂ) (θ : ℝ) (γ : Ray) (h : Fld U) (s : ℝ) : Prop :=
  let V := around U z
  let e := Ray.atClock V γ s
  ∀ ε > 0, ∀ᶠ j : ℕ in atTop,
    let R := (1/2 : ℝ)^j
    let o := e.tipChart p s R
    let a := e.capField p s R z θ h
    o.valid ∧ o.unforced ∧ o.calibration p.q p.b p.C = 0 ∧
    (∀ w ∈ halfDisk (2*R), e.capMap p s R w + z ∈ points U ∧ e.capMap p s R w ∉ e.trace s ∧
      ‖e.capMap p s R w - e.η s‖ < ε) ∧
    ∃ t > s, Ray.live V γ t ∧ (∀ v ∈ Icc s t, ‖(Ray.atClock V γ v).η v - e.η s‖ < ε) ∧
      let b := (Ray.atClock V γ t).inward s
      o.time b = (t-s).toNNReal ∧ o.cut b = capGraph p.q (o.word,R,⟨hCap (2*R),a⟩)

/-- **`Starts` does not depend on the lift.** One more turn of the ray adds one period to the field. -/
def StartsTurn (p : Seed) : Prop :=
  p.good → ∀ (U : Window) (z : ℂ) (θ : ℝ) (γ : Ray) (h : Fld U) (s : ℝ) (N : ℤ),
    Starts p U z θ γ h s → Starts p U z θ (γ.addIndex N) (shift h (N * p.r)) s

/-- **The continuation at a current cut.** At the last cut of a ray which has not met the other observed pieces,
the ray goes on as the cap graph of the field. -/
def CurrentStarts (d : Survey n) (m : ℕ) : Prop :=
  CapVersion d.p.q (capGraph d.p.q) → d.ordinary → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (r : SurveyRun d m Ω), Fit P r → ∀ᵐ x ∂P, ∀ i s, r.precontact x i s → r.current x i s →
      Starts d.p d.b.U (d.z i) (d.θ i) (r.γ x i) (r.h x) s

/-- **The first piece of an ordinary ray** is read by the graph of a small travel disc. -/
def InitialReads (d : Survey n) : Prop :=
  d.ordinary → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld d.b.U) (γ : Ω → Fin n → Ray),
    d.samples P h γ → ∀ᵐ x ∂P, ∀ i, ∀ᶠ j : ℕ in atTop,
      let z := d.z i
      let D : TravelDisk := ⟨z,(1/2 : ℝ)^j⟩
      let g := moveField (around D.collar z) z (d.θ i*d.p.σ) (h x)
      let c := D.graph d.p.q z (reduceField (Seed.flow d.p.q 0 0).r g)
      insideCompactly D.outer d.b.U ∧
      ∃ t, Ray.live (around d.b.U z) (γ x i) t ∧ (∀ v ≤ t, Ray.atPoint d.b.U z (γ x i) v ∈ points D.outer) ∧
        Ray.front d.b.U z (γ x i) t = c.map (translate z)

/-- **The field is read from the record and the field off the observed set.** -/
def FieldRead (d : Survey n) (m : ℕ) : Prop :=
  d.ordinary → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (r : SurveyRun d m Ω), Fit P r →
    Recovers P (fun x => (r.R x, (⟨r.complement x, restrictField (r.complement x) (r.field x)⟩ : Patch))) r.field

/-- **The code of all continuations is read from the record and the field.** -/
def CodeRead (d : Survey n) (m : ℕ) : Prop :=
  d.ordinary → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (r : SurveyRun d m Ω), Fit P r →
    Recovers P (fun x => (r.R x, r.field x)) r.resumeCode

end IGBlueprint.Lib.N30_4Fin
