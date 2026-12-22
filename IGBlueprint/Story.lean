import IGBlueprint.S10LastData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! The record of the two walks in one prescribed side disk. Its indices
retain the pass, whether the piece is active, and the chart at its launch. -/

inductive End | bottom | top
deriving Inhabited, DecidableEq

instance : MeasurableSpace End := ⊤

namespace End

def sign : End → ℝ
  | .bottom => -1
  | .top => 1

def turn (e : End) : SphereMap := if e = .bottom then id else exchange

def near (e : End) (d : ℝ) : Region := {z | low (-d) (e.turn z)}

def outward (e : End) (c : Curve) := if e = .bottom then c else c.rev

def displacement (e : End) (u : Wall) := if e = .bottom then u.bottom else -u.top

def markFree (e : End) (u : Wall) : Prop :=
  ∀ i, if e = .bottom then 1 ≤ u.pos i else u.pos i ≤ 1

end End

/-- Index by original orientation, keeping the original sampling order even
when studying the top end. The first leg is false and the return leg true. -/
abbrev Leg := Bool × ℕ

def Leg.away (i : Leg) (e : End) : Prop :=
  if e = .bottom then i.1 = false else i.1 = true

structure SideRun where
  k : ℝ
  s : Side
  u : Wall
  M : Curve

namespace SideRun

def disk (r : SideRun) := incident r.M r.s.sign

def law (r : SideRun) := (passWord r.k r.s (r.u.inSide r.disk)).field r.k

def up (r : SideRun) (h : HField) := upPass r.k r.s (r.u.inSide r.disk) h

def pass (r : SideRun) (h : HField) (i : Leg) : Pass :=
  if i.1 then (r.up h).down else r.up h

def all (r : SideRun) (h : HField) : WalkPair :=
  ((r.up h).arc.map r.disk.chart,(r.up h).downArc.map r.disk.chart)

def outside (r : SideRun) (i : Leg) := if i.1 then r.s.opp else r.s

def frame (r : SideRun) (h : HField) (i : Leg) : SphereMap :=
  if i.1 then r.disk.chart ∘ (r.up h).retained.chart ∘ exchange else r.disk.chart

def here (r : SideRun) (h : HField) (i : Leg) := (r.pass h i).cursor i.2

def used (r : SideRun) (h : HField) (i : Leg) := i.2 < (r.pass h i).length

def stochastic (r : SideRun) (h : HField) (i : Leg) :=
  r.used h i ∧ (r.here h i).w.ready

def piece (r : SideRun) (h : HField) (i : Leg) : Curve :=
  let c := r.here h i
  let next := (r.pass h i).cursor (i.2+1)
  (next.past.after c.past).map (r.frame h i)

def stage (r : SideRun) (h : HField) (i : Leg) :=
  let c := r.here h i
  sampleStage (r.k,c.w,c.h)

def launchMap (r : SideRun) (h : HField) (i : Leg) :=
  r.frame h i ∘ (r.here h i).chart

def activeOut (r : SideRun) (h : HField) (i : Leg) (e : End) :=
  if i.away e then r.piece h i else (r.piece h i).rev

def noTransitions (r : SideRun) (e : End) (d : ℝ) (h : HField) : Prop :=
  ∀ i, r.used h i → 0 < i.2 → (r.piece h i).start ∉ e.near d

def single (r : SideRun) (e : End) (d : ℝ) (h : HField) (i : Leg) : Prop :=
  r.stochastic h i ∧ (i.away e ↔ 0 < e.displacement r.u) ∧
  (∀ j, r.stochastic h j → j ≠ i → Disjoint (r.piece h j).trace (e.near d)) ∧
  ((shield (r.all h)).trace ∩ e.near d = (r.piece h i).trace ∩ e.near d) ∧
  (e.near d ∩ ((r.all h).1.trace ∪ (r.all h).2.trace) ⊆
    (r.piece h i).trace ∪ closure r.s.physicalRay)

def neutral (r : SideRun) (e : End) (d : ℝ) (h : HField) : Prop :=
  (∀ j, r.stochastic h j → Disjoint (r.piece h j).trace (e.near d)) ∧
  (r.all h).1.trace ∩ e.near d = closure r.s.physicalRay ∩ e.near d ∧
  (r.all h).2.trace ∩ e.near d = closure r.s.physicalRay ∩ e.near d

def simpleEnd (r : SideRun) (e : End) (d : ℝ) (h : HField) : Prop :=
  r.noTransitions e d h ∧
  if e.displacement r.u = 0 then r.neutral e d h else ∃ i, r.single e d h i

end SideRun

end IGBlueprint
