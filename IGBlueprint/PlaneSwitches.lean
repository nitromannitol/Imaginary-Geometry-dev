import IGBlueprint.S29ConesData
import IGBlueprint.Targets

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! §40. Two-sided capacity. A plan consists of the initial angle
and finitely many changes. None means keep this angle to the target.
Already traversed angle and time pairs are the earlier instructions.
The held ray includes the gap, even at its endpoints. -/

def Seed.sector (p : Seed) (K : ℝ) :=
  4 < K ∧ p.q = dual K ∧ p.good ∧ period p.q / 2 ≤ p.r

def strictAngles := Ioo (π/2) (3*π/2)

def originRay (p : Seed) (θ : ℝ) (h : PlaneField) :=
  let g := shift h (θ*p.σ)
  let e := planeVersion p (reduceField p.r g)
  e.addIndex (Classical.epsilon fun j => (e.addIndex j).aligned p g)

/-- Extension through the point at infinity. The shrinking cutoff
gives the regular field, with no distribution supported at zero. -/
def fillPoint (g : Fld punctured) : DiskField :=
  let ψ := Classical.epsilon fun f : ℂ → ℝ => smooth f ∧
    EqOn f 0 (Metric.ball 0 1) ∧ EqOn f 1 (Metric.ball 0 2)ᶜ ∧ ∀ z, f z ∈ Icc 0 1
  Classical.epsilon fun h => ∀ φ : DiskTest,
    Tendsto (fun n : ℕ => g (asTest punctured fun z => φ z * ψ ((2:ℂ)^n*z)))
      atTop (𝓝 (h φ))

def PlaneRay.inDisk (e : PlaneRay) (p : Seed) (s : ℝ) (h : PlaneField) :=
  let f := localCoord (e.inv s)
  fillPoint (pullAdd punctured f (fun z => -e.chartTerm p s (f z)) h)

def CircleWord.turn (a : CircleWord) (δ : ℝ) : CircleWord :=
  ⟨a.w,(a.w,δ,0)::a.data ++ [(a.w+fullTurn,-δ,0)]⟩

abbrev Instructions := List (ℝ × ℝ)
abbrev PlaneStop := Instructions → PlaneRay → Option ℝ

def PlaneStop.byTime (T : PlaneStop) (r : Instructions) (e : PlaneRay) (t : ℝ) :=
  ∃ s ≤ t, T r e = some s

def PlaneStop.valid (T : PlaneStop) :=
  Measurable (Function.uncurry T) ∧
    (∀ r e s, T r e = some s → ∀ i ∈ r, i.2 < s) ∧
    ∀ r e f t, e.past t = f.past t → (T.byTime r e t ↔ T.byTime r f t)

structure StrictPlan where
  first : ℝ
  changes : List (PlaneStop × ℝ)

structure HeldRay where
  e : PlaneRay
  stages : Instructions
  marks : ℝ → CircleWord
  angle : ℝ
  done : Bool

namespace HeldRay

def start (p : Seed) (h : PlaneField) (θ : ℝ) : HeldRay :=
  let e := originRay p θ h
  ⟨e,[],e.lifted p.ρ,θ,false⟩

def change (c : HeldRay) (p : Seed) (h : PlaneField) (s θ : ℝ) : HeldRay :=
  let e := c.e
  let a := (c.marks s).turn ((θ-c.angle)*p.σ/lam p.q)
  let b := e.inDisk p s (shift h (θ*p.σ))
  let d := jointDisk p.q p.b ((p.C,a),b)
  let u := fun t : ℝ => (t-s).toNNReal
  let j := c.stages.length+1
  let W := fun t => if t < s then e.U t else -d.W (u t)
  let X := fun t => if t < s then e.X t else d.W (u t) - d.V j (u t)
  let y := fun t => if t < s then e.η t else value (e.inv s (pt (d.tip (u t))))
  ⟨⟨W,X,y⟩, c.stages ++ [(c.angle,s)],
    fun t => if t < s then c.marks t else d.atCut a (u t),θ,false⟩

def step (p : Seed) (h : PlaneField) (c : HeldRay) (j : PlaneStop × ℝ) :=
  if c.done then c else
    match j.1 c.stages c.e with
    | none => {c with done := true}
    | some s => c.change p h s j.2

def lifted (c : HeldRay) (p : Seed) (θ : ℝ) :=
  sheets p θ c.e.sequence 0

def observedTo (c : HeldRay) (s : ℝ) :=
  let j := c.e.index s
  let a := fun t => c.marks (min t s)
  (c.e.noLift s, c.stages.filter (fun i => decide (i.2 ≤ s)), fun t =>
    ((a t).w+j*fullTurn,(a t).data.map fun x => (x.1+j*fullTurn,x.2)))

def atExit (c : HeldRay) (V : Window) :=
  let t := c.e.exitTime V
  (t,c.observedTo t)

def proper (c : HeldRay) (p : Seed) (θ : ℝ) :=
  let l := c.lifted p θ
  c.e.generated ∧ l.line ∧
    ∀ t, c.e.η t ≠ 0 ∧ Complex.exp (l.pos t) = c.e.η t ∧
      (c.marks t).legal ∧ (c.marks t).total = p.ρ

end HeldRay

namespace StrictPlan

def valid (u : StrictPlan) :=
  u.first ∈ strictAngles ∧ ∀ j ∈ u.changes, PlaneStop.valid j.1 ∧ j.2 ∈ strictAngles

def run (u : StrictPlan) (p : Seed) (h : PlaneField) :=
  u.changes.foldl (HeldRay.step p h) (HeldRay.start p h u.first)

def line (u : StrictPlan) (p : Seed) (h : PlaneField) :=
  (u.run p h).lifted p u.first

end StrictPlan

end IGBlueprint
