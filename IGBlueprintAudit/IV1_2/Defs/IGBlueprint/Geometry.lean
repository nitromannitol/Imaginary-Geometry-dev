import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Curves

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

def D := Metric.ball (0 : ℂ) 1

def disc : Region := pt '' D

def cis (u : ℝ) : ℂ := Complex.exp ((u : ℂ) * Complex.I)
def cpt (u : ℝ) := pt (cis u)

def invert : SphereMap := fun x =>
  x.elim (pt 0) (fun z => if z = 0 then pole else pt z⁻¹)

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

def InverseOn (f : SphereMap) (U : Region) : SphereMap :=
  fun y => Classical.epsilon (fun x => x ∈ U ∧ f x = y)

end IGBlueprint

end

end
