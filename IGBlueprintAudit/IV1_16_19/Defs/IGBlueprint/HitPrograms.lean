import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Candidates
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S47Hits
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S42OccupiedData

/-! Copies from `IGBlueprint/HitPrograms.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def HitBook.forProfile (D : HitBook) (w : Word) (u : ℂ) :=
  D.valid ∧ (∀ i, D.boundary i ≠ 1) ∧
    ∀ x ∈ w.breaks, ∀ i, pt (D.boundary i) ≠ roundIn u (realPt x)

structure HitProgram where
  tests : List (ℝ × HitName)
  last : Option ℝ
deriving Inhabited

namespace HitProgram

def letters (p : HitProgram) := p.tests.map Prod.fst ++ p.last.toList

def strict (p : HitProgram) :=
  p.letters ≠ [] ∧ ∀ θ ∈ p.letters, θ ∈ strictAngles

def rational (p : HitProgram) :=
  p.letters ≠ [] ∧ ∀ θ ∈ p.letters, θ ∈ rationalAngles

def first (p : HitProgram) := p.letters.headD 0
def avoids (p : HitProgram) (D : HitBook) (z : Sph) :=
  ∀ i l, p.tests = i::l → z ∉ pt '' D.tests i.2

def extreme (s : Side) : HitProgram := ⟨[],some (s.θ + π)⟩

def dictionary (D : HitBook) :=
  {p : HitProgram | p.rational ∧ p.last.isSome ∧ p.avoids D (pt 0)}

def aim (p : HitProgram) (D : HitBook) (i : ℕ) :=
  match p.tests[i]? with
  | none => ∅
  | some x => pt '' D.tests x.2

def firstHit (A : Region) (X : ℝ≥0 → Sph) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | X t ∈ A})

/-- Read the clock in the current chart. During a genuine advance
its increasing real parameter has the same first hits as circular
length, including at a true jump. -/
def instruction (p : HitProgram) (D : HitBook) (F : SphereMap) (c : Outward) : BoundaryTurn :=
  let f := F ∘ c.state.chart
  let θ := p.letters[c.index]?.getD 0 - π
  let A := p.aim D c.index
  ⟨θ, if θ ≤ 0 then .right else .left,
    fun _ a => firstHit A (f ∘ pt ∘ a.η),
    fun _ s => firstHit A (fun t => f (realPt (s.sign*t)))⟩

def ended (p : HitProgram) (c : Outward) :=
  c.state.done = true ∨ p.letters.length ≤ c.index

def step (p : HitProgram) (D : HitBook) (F : SphereMap) (k : ℝ) (c : Outward) :=
  if p.ended c then c else
    let i := p.instruction D F c
    if c.state.runs k i.θ then c.flow k i else c.goAlong k i

def atStep (p : HitProgram) (D : HitBook) (F : SphereMap) (k : ℝ) (c : Outward) (n : ℕ) :=
  (p.step D F k)^[n] (Outward.initial k (c.stepMean k) c.state.h)

def result (p : HitProgram) (D : HitBook) (F : SphereMap) (k : ℝ) (c : Outward) :=
  let a := p.atStep D F k c
  a (sInf {n | p.ended (a n)})

def outcome (p : HitProgram) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (g : HField) (d : Candidate) :=
  p.result D (d.chart K w u g) (dual K) (d.slit K w g)

def path (p : HitProgram) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (g : HField) (d : Candidate) :=
  (p.outcome D K w u g d).state.past.map (d.chart K w u g)

end HitProgram

end IGBlueprint

end

end
