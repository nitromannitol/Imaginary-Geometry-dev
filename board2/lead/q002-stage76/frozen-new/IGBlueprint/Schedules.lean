import IGBlueprint.RayFamilies

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Finite adaptive exploration, including zero and complete requests.
Every observation includes its cursor and label. A positive record
shows all earlier compact exits of that ray, stopped at that cursor.
In the plane records of integer marks use a single reference bank. -/

inductive RayCut
  | seed
  | cut (s : ℝ)
  | full
deriving Inhabited, DecidableEq

namespace RayCut

def encode : RayCut → Option (Option ℝ)
  | seed => none
  | cut s => some (some s)
  | full => some none

instance : MeasurableSpace RayCut := observed encode

def valid (U : Window) (γ : Ray) : RayCut → Prop
  | cut s => Ray.live U γ s
  | _ => True

def byTime (U : Window) (γ : Ray) (t : ℝ) : RayCut → Prop
  | seed => True
  | cut s => s ≤ t
  | full => ¬ Ray.live U γ t

def sample (γ : Ray) : RayCut → Ray
  | seed => default
  | cut s => fun n => (γ n).absolute s
  | full => γ

def baseTime (U : Window) (γ : Ray) : RayCut → ℝ
  | cut s => min s (Ray.endTime U γ 0)
  | _ => Ray.endTime U γ 0

def index (U : Window) (γ : Ray) (c : RayCut) := (γ 0).index (c.baseTime U γ)

def pointsSeen (U : Window) (z : ℂ) (γ : Ray) : RayCut → Set ℂ
  | seed => {z}
  | cut s => (Ray.front U z γ s).finiteTrace
  | full => Ray.rangeAt U z γ

end RayCut

inductive Disclosure | all | geometric | selected
deriving Inhabited, DecidableEq

structure Request (n : ℕ) where
  label : Fin n
  atCut : RayCut
  showMark : Bool

abbrev Reports (n : ℕ) := List (Fin n × RayCut × Bool × Ray)
abbrev RequestList (n : ℕ) := List (Request n)
abbrev Schedule (n m : ℕ) := Fin m → Request n

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω]

instance : MeasurableSpace (Request n) :=
  observed fun r : Request n => (r.label,r.atCut,r.showMark)

namespace Request

def shows (r : Request n) : Disclosure → Bool
  | .all => true
  | .geometric => false
  | .selected => r.showMark

def seen (r : Request n) (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) :=
  r.atCut.pointsSeen U (z r.label) (γ r.label)

def index (r : Request n) (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) :=
  r.atCut.index (around U (z r.label)) (γ r.label)

def origin (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (l : RequestList n) : ℤ :=
  if U = ⊤ then
    match l.find? (fun r => r.atCut != .seed) with
    | none => 0
    | some r => r.index U z γ
  else 0

def report (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (l : RequestList n)
    (d : Disclosure) : Reports n :=
  let ref := origin U z γ l
  l.map fun r =>
    let j := if r.shows d then ref else r.index U z γ
    let v := if r.atCut = .seed then default else Ray.addIndex (r.atCut.sample (γ r.label)) (-j)
    (r.label,r.atCut,r.shows d,v)

end Request

namespace Schedule

def record (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (s : Schedule n m)
    (d : Disclosure) := Request.report U z γ (List.ofFn s) d

def union (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (s : Schedule n m) :=
  points U ∩ closure (⋃ i, (s i).seen U z γ)

def outside (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (s : Schedule n m) :=
  win (points U \ union U z γ s)

def noFull (s : Schedule n m) := ∀ i, (s i).atCut ≠ .full
def complete (s : Schedule n m) := ∀ i, (s i).atCut = .full

def positive (s : Schedule n m) := ∃ i, (s i).atCut ≠ .seed

/-- d = all allows decisions using integer marks. d = geometric
uses only geometry, including for any disclosure decision. The rule
for zero duration cannot inspect the future germ. -/
def adapted (U : Window) (z : Fin n → ℂ) (P : Measure Ω)
    (γ : Ω → Fin n → Ray) (s : Ω → Schedule n m) (d : Disclosure) :=
  AEMeasurable s P ∧ ∀ j : Fin m,
    let I := fun x => (s x j).label
    let c := fun x => (s x j).atCut
    let p := fun x => (List.ofFn (s x)).take j.val
    let V := fun x => around U (z (I x))
    let old := fun x => Request.report U z (γ x) (p x) d
    let now := fun x t => Request.report U z (γ x) (p x ++ [⟨I x,t,true⟩]) d
    (∀ᵐ x ∂P, (c x).valid (V x) (γ x (I x))) ∧
    Recovers P old (fun x => (I x,decide (c x = .seed))) ∧
    Recovers P (fun x => now x (c x)) (fun x => (s x j).showMark) ∧
    ∀ t : ℝ, Known P (observed (fun x => now x (.cut t)))
      {x | (c x).byTime (V x) (γ x (I x)) t}

end Schedule

end IGBlueprint
