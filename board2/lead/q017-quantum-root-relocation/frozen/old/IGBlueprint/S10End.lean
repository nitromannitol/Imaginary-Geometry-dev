import IGBlueprint.Story

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! §10.7. A comparison uses a list of fresh conditional samples. The
successful index need not be known in advance. No sample is conditioned
on success. -/

def SameEndVisits (R : Region) (c d : Curve) : Prop :=
  ∃ a, Curve.Prefix a c ∧ Curve.Prefix a d ∧
    Disjoint (c.after a).trace R ∧ Disjoint (d.after a).trace R

def SideRun.pre (r : SideRun) (i : Leg) (h : HField) :=
  (if i.1 then some (r.up h).endHistory else none,
   (r.pass h i).history i.2)

structure TailPlan where
  cut : Leg → HField → PrefixStop
  scale : Leg → HField → ℝ

namespace TailPlan

def allowed (T : TailPlan) (r : SideRun) : Prop :=
  ∀ i, (∀ h, (T.cut i h).Valid) ∧
  (∀ h h', r.pre i h = r.pre i h' →
    T.cut i h = T.cut i h' ∧ T.scale i h = T.scale i h') ∧
  ∀ h, r.stochastic h i → 0 < T.scale i h ∧
    ∀ x ∈ (r.here h i).w.marks, |x| ≤ T.scale i h

def available (T : TailPlan) (r : SideRun) (e : End) (i : Leg) (h : HField) : Prop :=
  r.stochastic h i ∧ (i.away e ∨ (r.stage h i).path ∈ (T.cut i h).live)

def gaps (T : TailPlan) (r : SideRun) (e : End) (i : Leg) (h : HField) : ℝ × ℝ :=
  if i.away e then (0,0)
  else ((T.cut i h).extremes (T.scale i h) (r.stage h i)).2

def chart (T : TailPlan) (r : SideRun) (e : End) (i : Leg) (h : HField) : SphereMap :=
  let a := r.stage h i
  let f := r.launchMap h i
  let g := if i.away e then f else f ∘ a.zipChart ((T.cut i h).time a)
  fun z => if z ∈ closure half then g z else pole

def past (T : TailPlan) (r : SideRun) (e : End) (i : Leg) (h : HField) :=
  (r.pre i h, if i.away e then Curve.const (pt 0) else (T.cut i h).cut (r.stage h i).path,
   T.chart r e i h,T.gaps r e i h)

def reference (r : SideRun) (e : End) (i : Leg) (xy : ℝ × ℝ) : Measure Curve :=
  let s := r.outside i
  let b := -2 + |e.displacement r.u|
  let l := avoid r.k
  chordal r.k (.two (s.select b l) (s.select l b) xy.1 xy.2)

/-- All samples at actual eligible launches have their *whole* ordinary
conditional laws. The location of a successful comparison is unrestricted. -/
def samples (T : TailPlan) (r : SideRun) (e : End) (m : ℕ)
    (P : Measure (HField × (Leg → Curve))) : Prop :=
  IsProbabilityMeasure P ∧ P.map Prod.fst = r.law ∧ ∀ i : Leg, i.2 < m →
    Given (P.restrict {p | T.available r e i p.1}) (fun p => T.past r e i p.1)
      (fun p => p.2 i) (fun z => reference r e i z.2.2.2)

def scene (T : TailPlan) (r : SideRun) (e : End) (i : Leg) (h : HField) (d ε : ℝ) : Prop :=
  let f := T.chart r e i h
  let s := r.outside i
  let N := e.near (d/2)
  let xy := T.gaps r e i h
  (∃ U ⊆ half, ChordChart f U (f (pt 0)) (f pole)) ∧
  f '' closure s.physicalRay ∩ N = closure r.s.physicalRay ∩ N ∧
  f '' closure s.opp.physicalRay ∩ N = r.M.trace ∩ N ∧
  (if i.away e then f (pt 0) ∈ N ∧ f pole ∉ N
   else f pole ∈ N ∧ f (pt 0) ∉ N ∧ comparableGaps ε xy.1 xy.2)

def success (T : TailPlan) (r : SideRun) (e : End) (m : ℕ) (d ε : ℝ)
    (p : HField × (Leg → Curve)) : Prop :=
  r.noTransitions e d p.1 ∧
  if e.displacement r.u = 0 then r.neutral e d p.1
  else ∃ i : Leg, i.2 < m ∧ r.single e d p.1 i ∧ T.available r e i p.1 ∧
    T.scene r e i p.1 d ε ∧
    let c := (p.2 i).map (T.chart r e i p.1)
    SameEndVisits (e.near d) (r.activeOut p.1 i e) (if i.away e then c else c.rev)

end TailPlan

/-- 10.7. Uniformly in the middle and positions with all changes outside
the tested end. At most 2m comparisons, each charged at its full conditional
probability, plus one exponentially small error. -/
theorem n10_7 (k : ℝ) (hk : ordinary k) (s : Side) (e : End) (u : Wall) (hu : u.valid) :
    ∃ (m : ℕ) (C c ε : ℝ), 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ v : Wall, v.valid → v.bottom = u.bottom → v.steps.map Prod.snd = u.steps.map Prod.snd →
      e.markFree v → ∀ M, Middle M → ∀ d : ℝ, 0 < d →
        let r : SideRun := ⟨k,s,v,M⟩
        ∃ (T : TailPlan) (P : Measure (HField × (Leg → Curve))), T.allowed r ∧ T.samples r e m P ∧
          P.real {p | ¬ T.success r e m d ε p} ≤ C * Real.exp (-c*d) := by
  sorry

end IGBlueprint
