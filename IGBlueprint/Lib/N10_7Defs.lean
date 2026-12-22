import IGBlueprint.S10EndData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Shared predicates of node 10.7: the input class, the shape of the two
walks and the comparison pairs. -/

namespace IGBlueprint.Lib.N10_7

def Input107 (k : ℝ) (s : Side) (e : End) (u : Wall) (r : SideRun) (d : ℝ) :=
  r.k = k ∧ r.s = s ∧ r.u.valid ∧ r.u.bottom = u.bottom ∧
  r.u.steps.map Prod.snd = u.steps.map Prod.snd ∧ e.markFree r.u ∧ Middle r.M ∧ 0 < d

def Shape107 (r : SideRun) (e : End) (m : ℕ) (d : ℝ) (h : HField) :=
  r.noTransitions e d h ∧
  if e.displacement r.u = 0 then r.neutral e d h
  else ∃ i : Leg, i.2 < m ∧ r.single e d h i

def Match107 (T : TailPlan) (r : SideRun) (e : End) (i : Leg)
    (d ε : ℝ) (p : HField × Curve) :=
  T.available r e i p.1 ∧ T.scene r e i p.1 d ε ∧
  let c := p.2.map (T.chart r e i p.1)
  SameEndVisits (e.near d) (r.activeOut p.1 i e) (if i.away e then c else c.rev)

def Pair107 (T : TailPlan) (r : SideRun) (e : End) (i : Leg)
    (d ε B : ℝ) (J : Measure (HField × Curve)) :=
  NullMeasurableSet {h | T.available r e i h} r.law ∧
  IsProbabilityMeasure J ∧ J.map Prod.fst = r.law ∧
  Given (J.restrict {p | T.available r e i p.1}) (fun p => T.past r e i p.1)
    Prod.snd (fun z => TailPlan.reference r e i z.2.2.2) ∧
  J.real {p | e.displacement r.u ≠ 0 ∧ r.single e d p.1 i ∧
    ¬ Match107 T r e i d ε p} ≤ B

def cost107 (C c d : ℝ) := C * Real.exp (-c*d)

def project107 (i : Leg) (p : HField × (Leg → Curve)) := (p.1,p.2 i)

def Keep107 (T : TailPlan) (r : SideRun) (e : End) (i : Leg)
    (_d _ε : ℝ) (p : HField × Curve) : Prop :=
  ¬ i.away e → i.2 = 0 →
    let h := p.1
    let a := r.stage h i
    let stub := ((T.past r e i h).2.1).map (r.launchMap h i)
    0 < (T.cut i h).time a ∧ Curve.Nontrivial stub ∧
      Curve.Prefix stub (if i.1 then (r.all h).2 else (r.all h).1)

def ok107Keep (T : TailPlan) (r : SideRun) (e : End) (d ε : ℝ)
    (i : Leg) (p : HField × Curve) : Prop :=
  Match107 T r e i d ε p ∧ Keep107 T r e i d ε p

def Pair107Core (T : TailPlan) (r : SideRun) (e : End) (i : Leg)
    (d : ℝ) (ok : HField × Curve → Prop) (B : ℝ) (J : Measure (HField × Curve)) :=
  NullMeasurableSet {h | T.available r e i h} r.law ∧
  IsProbabilityMeasure J ∧ J.map Prod.fst = r.law ∧
  Given (J.restrict {p | T.available r e i p.1}) (fun p => T.past r e i p.1)
    Prod.snd (fun z => TailPlan.reference r e i z.2.2.2) ∧
  J.real {p | e.displacement r.u ≠ 0 ∧ r.single e d p.1 i ∧
    ¬ ok p} ≤ B

def Pair107Keep (T : TailPlan) (r : SideRun) (e : End) (i : Leg)
    (d ε B : ℝ) (J : Measure (HField × Curve)) : Prop :=
  Pair107Core T r e i d (ok107Keep T r e d ε i) B J

def Success107Core (r : SideRun) (e : End) (m : ℕ) (d : ℝ)
    (ok : Leg → HField × Curve → Prop) (p : HField × (Leg → Curve)) : Prop :=
  r.noTransitions e d p.1 ∧
  if e.displacement r.u = 0 then r.neutral e d p.1
  else ∃ i : Leg, i.2 < m ∧ r.single e d p.1 i ∧ ok i (project107 i p)

def Success107Keep (T : TailPlan) (r : SideRun) (e : End) (m : ℕ)
    (d ε : ℝ) (p : HField × (Leg → Curve)) : Prop :=
  Success107Core r e m d (ok107Keep T r e d ε) p

theorem Pair107Keep.forget {T : TailPlan} {r : SideRun} {e : End} {i : Leg}
    {d ε B : ℝ} {J : Measure (HField × Curve)}
    (h : Pair107Keep T r e i d ε B J) : Pair107 T r e i d ε B J := by
  obtain ⟨ha,hJ,hf,hg,hb⟩ := h
  letI : IsProbabilityMeasure J := hJ
  refine ⟨ha,hJ,hf,hg, le_trans ?_ hb⟩
  refine measureReal_mono ?_ (measure_ne_top J _)
  rintro p ⟨hn,hs,hm⟩
  exact ⟨hn,hs,fun hmk => hm hmk.1⟩

theorem Pair107.keepAway {T : TailPlan} {r : SideRun} {e : End} {i : Leg}
    {d ε B : ℝ} {J : Measure (HField × Curve)}
    (h : Pair107 T r e i d ε B J) (hi : i.away e) : Pair107Keep T r e i d ε B J := by
  obtain ⟨ha,hJ,hf,hg,hb⟩ := h
  letI : IsProbabilityMeasure J := hJ
  refine ⟨ha,hJ,hf,hg, le_trans ?_ hb⟩
  refine measureReal_mono ?_ (measure_ne_top J _)
  rintro p ⟨hn,hs,hmk⟩
  exact ⟨hn,hs,fun hm => hmk ⟨hm,fun hn' => (hn' hi).elim⟩⟩

end IGBlueprint.Lib.N10_7
