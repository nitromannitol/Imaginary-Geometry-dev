import IGBlueprintAudit.III1_1.Defs.IGBlueprint.Curves

/-! Copies from `IGBlueprint/Geometry.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

abbrev Region := Set Sph
abbrev SphereMap := Sph → Sph

def H := QuantumZipper.H

def half : Region := pt '' H

def dilation (a : ℝ) : SphereMap := atInfinity (fun z => a * z)

def mirror : SphereMap := atInfinity (fun z => - (star z))
def invert : SphereMap := fun x =>
  x.elim (pt 0) (fun z => if z = 0 then pole else pt z⁻¹)
def exchange : SphereMap := dilation (-1) ∘ invert
def antiExchange : SphereMap := mirror ∘ exchange

inductive Side | left | right
deriving Inhabited, DecidableEq

namespace Side

def select {α : Type} (s : Side) (l r : α) := if s = left then l else r

end Side

def IsRegion {X : Type} [TopologicalSpace X] (U : Set X) : Prop :=
  IsOpen U ∧ IsConnected U

def localCoord (f : SphereMap) : ℂ → ℂ := value ∘ f ∘ pt

/-- A continuous bijection holomorphic away from the isolated poles. Removable
singularities of the reciprocal give the same definition in the infinity chart. -/
def IsUniformization (f : SphereMap) (U V : Region) : Prop :=
  IsRegion U ∧ IsRegion V ∧ BijOn f U V ∧ ContinuousOn f U ∧
  ∀ z, pt z ∈ U → f (pt z) ≠ pole → DifferentiableAt ℂ (localCoord f) z

def Extended (f : SphereMap) (U V : Region) : Prop :=
  IsUniformization f U V ∧ ContinuousOn f (closure U)

/-- A half-plane uniformization including the two distinguished accesses. -/
def ChordChart (f : SphereMap) (U : Region) (x y : Sph) : Prop :=
  Extended f half U ∧ f (pt 0) = x ∧ f pole = y

end IGBlueprint

end

end
