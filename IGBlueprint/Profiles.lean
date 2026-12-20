import IGBlueprint.Ends

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! Finite wall profiles, §§7–14. The compact strip with distinguished
bottom and top is represented by the closed upper half-plane. Its chart
is i exp(-iπz/2). Heights y on *either* wall correspond to radius exp(πy/2).
A signed displacement has an initial value and a finite list of increments. -/

def stripToH (z : ℂ) := Complex.I * Complex.exp (-Complex.I * (π : ℂ) * z / 2)
def stripPos (y : ℝ) := Real.exp (π*y/2)
def stripLevel (z : ℂ) := 2 * Real.log ‖z‖ / π
def wallPoint (s : Side) (y : ℝ) := realPt (s.sign * stripPos y)

structure Wall where
  bottom : ℝ
  steps : Marks
deriving Inhabited

namespace Wall

instance : MeasurableSpace Wall := observed fun w : Wall => (w.bottom,w.steps)

def constant (x : ℝ) : Wall := ⟨x,[]⟩

abbrev Idx (u : Wall) := Fin u.steps.length

def pos (u : Wall) (i : u.Idx) := (u.steps.get i).1
def diff (u : Wall) (i : u.Idx) := (u.steps.get i).2
def valid (u : Wall) : Prop := StrictMono u.pos ∧ ∀ i, 0 < u.pos i

def top (u : Wall) := u.bottom + ∑ i, u.diff i
def val (u : Wall) (r : ℝ) := u.bottom + ∑ i, if u.pos i ≤ r then u.diff i else 0
def prior (u : Wall) (r : ℝ) := u.bottom + ∑ i, if u.pos i < r then u.diff i else 0
def «over» (u : Wall) (y : ℝ) := u.val (stripPos y)
def bounded (u : Wall) (n : ℕ) (B : ℝ) : Prop :=
  u.steps.length ≤ n ∧ ∀ r, 0 ≤ r → |u.val r| ≤ B

def change (u : Wall) (f : ℝ → ℝ) : Wall :=
  ⟨f u.bottom, u.steps.map fun x => (x.1, f (u.val x.1) - f (u.prior x.1))⟩

def reverse (u : Wall) : Wall :=
  ⟨u.top, u.steps.reverse.map fun x => ((x.1)⁻¹,-x.2)⟩

def flip (u : Wall) := u.reverse.change (fun x => -x)

def marks (u : Wall) (s : Side) : Marks :=
  (0,u.bottom) :: u.steps.map (fun x => (s.sign*x.1,x.2))

/-- The two endpoint switches. Rates are arbitrary, subject only to
eventual placement inside the two constant end intervals. -/
def endCuts (u : Wall) (a b : ℝ) : Prop :=
  0 < a ∧ a < b ∧ ∀ i, a < u.pos i ∧ u.pos i < b

def changeBottom (u : Wall) (a : ℝ) : Wall :=
  ⟨-u.bottom,(a,2*u.bottom) :: u.steps⟩

def changeTop (u : Wall) (b : ℝ) : Wall :=
  ⟨u.bottom,u.steps ++ [(b,-2*u.top)]⟩

def repair (u : Wall) (a b : ℝ) : Wall :=
  let v := if u.bottom < 0 then u.changeBottom a else u
  if u.top < 0 then v.changeTop b else v

def endsOK (u : Wall) : Prop := 0 ≤ u.bottom ∧ 0 ≤ u.top

def protectedDiff (u : Wall) (i : u.Idx) :=
  |u.val (u.pos i)| - |u.prior (u.pos i)|

end Wall

/-- none requires both walls. some s requires only s and leaves weight
r on the opposite physical side. -/
structure Profile where
  wall : Side → Wall
  one : Option Side
  r : ℝ
deriving Inhabited

def twoWalls (l r : Wall) : Profile := ⟨fun s => s.select l r, none, 0⟩

def oneWall (s : Side) (u : Wall) (r : ℝ) : Profile :=
  ⟨fun d => if s = d then u else Wall.constant 0, some s, r⟩

def proportional {X : Type} [MeasurableSpace X] (μ ν : Measure X) : Prop :=
  ∃ a : ℝ≥0, 0 < a ∧ μ = a • ν

def hExponent (k b : ℝ) := b * (b+4-k) / (4*k)

namespace Profile

instance : MeasurableSpace Profile := observed fun p : Profile => (p.wall,p.one,p.r)

def required (p : Profile) (s : Side) := p.one = none ∨ p.one = some s

def valid (p : Profile) : Prop :=
  (∀ s, (p.wall s).valid) ∧ (p.one ≠ none → -2 < p.r)

def bounded (p : Profile) (n : ℕ) (B : ℝ) : Prop := ∀ s, (p.wall s).bounded n B

def endsOK (p : Profile) : Prop := ∀ s, p.required s → (p.wall s).endsOK

def turned (p : Profile) : Profile :=
  ⟨fun s => (p.wall s.opp).flip,p.one.map Side.opp,p.r⟩

def wallHeight (p : Profile) (k : ℝ) (s : Side) (y : ℝ) :=
  s.sign * (lp k + lam k * (p.wall s).«over» y)

def wallWeights (p : Profile) (k : ℝ) (f : ℝ → ℝ) (s : Side) :=
  if p.required s then ((p.wall s).change fun x => avoid k + f x).marks s else [(0,p.r)]

def wordFor (p : Profile) (k : ℝ) (f : ℝ → ℝ) : Word :=
  ⟨p.wallWeights k f .left, p.wallWeights k f .right⟩

def actual (p : Profile) (k : ℝ) := p.wordFor k id
def protectedWord (p : Profile) (k : ℝ) := p.wordFor k abs
def reference (p : Profile) (k : ℝ) := chordal k (p.protectedWord k)

/-- Include survival. The terminal value at a finite threshold is finite. -/
def avoids (p : Profile) (c : Curve) : Prop :=
  c.finish = pole ∧ ∀ s, p.required s → Disjoint c.trace s.physicalRay

def restricted (p : Profile) (k : ℝ) :=
  (chordal k (p.actual k)).restrict {c | p.avoids c}
def mass (p : Profile) (k : ℝ) := p.restricted k univ
def ordinaryLaw (p : Profile) (k : ℝ) := normalize (p.restricted k)

/-- All ordered same-wall pairs are used, even for a passive subdivision. -/
def factor (p : Profile) (k : ℝ) (s : Side) (c : Curve) : ℝ :=
  let u := p.wall s
  let x := fun i => s.sign * u.pos i
  if p.required s then
    (∏ i, sideD c (x i) ^ (hExponent k (u.diff i) - hExponent k (u.protectedDiff i))) *
    ∏ i, ∏ j, if i < j then
      (1 - sideRatio c (x i) (x j)) ^
        ((u.diff i * u.diff j - u.protectedDiff i * u.protectedDiff j) / (2*k))
      else 1
  else 1

def density (p : Profile) (k : ℝ) (c : Curve) :=
  p.factor k .left c * p.factor k .right c

def weighted (p : Profile) (k : ℝ) := weight (p.reference k) (p.density k)

def Q (p : Profile) (k : ℝ) := normalize (p.weighted k)

def cutoff (p : Profile) (a b : Side → ℝ) : Profile :=
  ⟨fun s => (p.wall s).repair (a s) (b s), p.one,p.r⟩

def shrinking (p : Profile) (a b : ℕ → Side → ℝ) : Prop :=
  (∀ n s, (p.wall s).endCuts (a n s) (b n s)) ∧
  ∀ s, Tendsto (fun n => a n s) atTop (𝓝 0) ∧ Tendsto (fun n => b n s) atTop atTop

def limitOrdinary (p : Profile) (k : ℝ) : Prop :=
  ∀ a b, p.shrinking a b →
    (∀ n, 0 < (p.cutoff (a n) (b n)).mass k) ∧
    Setwise atTop (fun n => (p.cutoff (a n) (b n)).ordinaryLaw k) (p.Q k)

end Profile

end IGBlueprint
