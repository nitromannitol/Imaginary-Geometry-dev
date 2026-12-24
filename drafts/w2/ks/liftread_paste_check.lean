import IGBlueprint.Lib.N79_2LiftRead

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

/-! The words of res-w9's StubRoot.lean, copied by script. -/
def refC (p : PairParameters) : ℝ := π * chi p.q / 2 - p.ρ * lam p.q / 2

def planeSeed (p : PairParameters) : Seed := ⟨p.q, p.ρ, 0⟩

def LiftRead (p : PairParameters) (L : CircleWord → Measure DiskPair)
    (ℓ : CircleWord × ModField punctured (planeSeed p).r → DiskField) : Prop :=
  Measurable ℓ ∧ ∀ a : CircleWord, a.legal → ∀ᵐ y ∂L a,
    restrictField punctured (ℓ (a, reduceField (planeSeed p).r (restrictField punctured y.2))) =
      restrictField punctured y.2

theorem liftRead_root (p : PairParameters) (hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L) :
    ∃ ℓ, LiftRead p L ℓ :=
  IGBlueprint.Lib.N79_2LiftRead.lift_read p hp L hL

#print axioms liftRead_root
