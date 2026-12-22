import IGBlueprint.S30LatticeData
import IGBlueprint.TipGraphs
import IGBlueprint.S25Bank
import IGBlueprint.S29BanksData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- Dual test for membership in the zero-boundary Dirichlet
energy space of a Greenian open set. -/
def dirichletMember (A : Window) (g : ℂ → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : Test A,
    (∫ z, g z * φ z)^2 ≤ C * greenCov (points A) φ φ

def RayCut.containsTime (s : ℝ) : RayCut → Prop
  | .seed => False
  | .cut t => s ≤ t
  | .full => True

namespace SurveyRun

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}
    (r : SurveyRun d m Ω) (P : Measure Ω) (M : Ω → Fld d.b.U)

/-- On an open incident bank the difference from the individual
mean reflects oddly. Away from a compact union inherit the original
boundary values in the energy sense. -/
def prescriptions :=
  ∀ᵐ x ∂P.restrict r.positive,
    let V := r.complement x
    (d.b.U ≠ ⊤ → ∀ g, plateau (Schedule.union d.b.U d.z (r.γ x) (r.s x)) d.b.U g 1 →
      dirichletMember V (fun z => (1-g z)*(hvalue (M x) z - d.b.m z))) ∧
    ∀ j : Fin m, ∀ t : ℚ, (r.s x j).atCut.containsTime t →
      let i := (r.s x j).label
      let z := d.z i
      let U := around d.b.U z
      let e := (Ray.atClock U (r.γ x i) t).addIndex (-r.origin x)
      Ray.live U (r.γ x i) t → e.freshTip t →
      ∀ f : ℂ → ℂ, ∀ R : ℝ, 0 < R →
        ContinuousOn f (closure (halfDisk R)) → InjOn f (closure (halfDisk R)) →
        DifferentiableOn ℂ f (halfDisk R) → MapsTo f (halfDisk R) (points V) →
        (∀ y ∈ Ioo (-R) R, f y - z ∈ e.trace t) →
        ∀ u ∈ Ioo 0 R, oddAcross u
          (fun w => hvalue (M x) (f w) - (e.mean d.p t (f w-z) - d.θ i*d.p.σ))

/-- The ordered record is retained after hiding the integers.
The same posterior is used in every test and can have zero masses. -/
def mixture :=
  let P₁ := P.restrict r.positive
  ∃ (K : Reports n → Measure (Charges m)) (N : Reports n × Charges m → Fld d.b.U),
    Given P₁ r.Z r.J K ∧ Measurable N ∧ (∀ᵐ x ∂P₁, M x = N (r.Z x,r.J x)) ∧
    ∀ φ : Test d.b.U, condExp (readSigma P₁ r.Z) P₁ (fun x => cis (r.field x φ)) =ᵐ[P₁]
      fun x => ∑' a : Charges m,
        ((K (r.Z x) {a}).toReal : ℂ) *
        charGaussian ((N (r.Z x,a)) φ) (greenCov (points (r.complement x)) φ φ)

def allLabels :=
  ∀ᵐ x ∂P, ∀ i, ∃ j, (r.s x j).label = i ∧ (r.s x j).atCut = .full

def escapes :=
  d.b.U = ⊤ ∨ ∀ᵐ x ∂P, ∀ j, (r.s x j).atCut = .full →
    let i := (r.s x j).label
    Ray.escapes d.b.U (d.z i) (r.γ x i)

/-- Full conditional formula for complete geometric families.
The mixed and integer-dependent clauses only assert containment. -/
def terminal :=
  (∃ M, r.marked P M ∧ r.mixture P M) ∧
  (d.ordinary → r.resumes P ∧ r.contained P ∧
    (r.geometric P → r.allLabels P → r.terminalLaw P ∧
      (d.b.U = ⊤ → ∀ᵐ x ∂P, r.lattice x (r.stages x) = {0})))

end SurveyRun

end IGBlueprint
