import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Curves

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
def circle := Metric.sphere (0 : ℂ) 1
def H := QuantumZipper.H
def disc : Region := pt '' D
def half : Region := pt '' H
def unitCircle : Region := pt '' circle
def cis (u : ℝ) : ℂ := Complex.exp ((u : ℂ) * Complex.I)
def cpt (u : ℝ) := pt (cis u)
def north (y : ℝ) := pt (y * Complex.I)
def dilation (a : ℝ) : SphereMap := atInfinity (fun z => a * z)
def translate (a : ℂ) : SphereMap := atInfinity (fun z => z + a)
def mirror : SphereMap := atInfinity (fun z => - (star z))
def invert : SphereMap := fun x =>
  x.elim (pt 0) (fun z => if z = 0 then pole else pt z⁻¹)
def exchange : SphereMap := dilation (-1) ∘ invert
def antiExchange : SphereMap := mirror ∘ exchange

inductive Side | left | right
deriving Inhabited, DecidableEq

instance : MeasurableSpace Side := ⊤

namespace Side
def opp : Side → Side
  | left => right
  | right => left

def sign : Side → ℝ
  | left => -1
  | right => 1

def select {α : Type} (s : Side) (l r : α) := if s = left then l else r

def ray (s : Side) := {x : ℝ | 0 < s.sign * x}

def physicalRay (s : Side) := realPt '' s.ray

def toRight (s : Side) : SphereMap := s.select mirror id
end Side

def IsRegion {X : Type} [TopologicalSpace X] (U : Set X) : Prop :=
  IsOpen U ∧ IsConnected U

def IsComp {X : Type} [TopologicalSpace X] (A U : Set X) : Prop :=
  ∃ z ∈ A, U = connectedComponentIn A z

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

def StripChart (f : SphereMap) (U : Region) (x y : Sph) : Prop :=
  ChordChart f U x y ∧ InjOn f (closure half)

def InverseOn (f : SphereMap) (U : Region) : SphereMap :=
  fun y => Classical.epsilon (fun x => x ∈ U ∧ f x = y)

def bank (f : SphereMap) (s : Side) := f '' s.physicalRay

def ArgOf (x : ℝ) (z : ℂ) : Prop := z ≠ 0 ∧ z = (‖z‖ : ℂ) * cis x

def Lift (U : Set ℂ) (f : ℂ → ℂ) (a : ℂ → ℝ) : Prop :=
  ContinuousOn a U ∧ ∀ z ∈ U, ArgOf (a z) (deriv f z)

def accesses (f : SphereMap) (p : Sph) : Region := {u ∈ unitCircle | f u = p}

end IGBlueprint

end

end
