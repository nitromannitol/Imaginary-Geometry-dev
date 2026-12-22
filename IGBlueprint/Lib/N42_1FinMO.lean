import IGBlueprint.Lib.N42_1FinMPiece
import IGBlueprint.Lib.N42_1FinMRoot

/-!
# Node 42.1: measurability of the state of the walk

`MO c Q`: all parts of the random state `c` are almost everywhere measurable under `Q` (the chart at each
point, the field while the walk is alive). `MO.cases`: it is enough to check it on countably many events.
`MO.strand`, `MO.recd`: the strand of a turn and its record are then measurable.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin

/-- The field, zero after the end. -/
def gfld (c : Outward) : HField := if c.state.done = true then 0 else c.state.h

variable {Ω : Type} [MeasurableSpace Ω] {Q Q' : Measure Ω} {c c' : Ω → Outward} {k : ℝ} {b : Steps}
  {u : BoundaryPlan} {i : BoundaryTurn}

structure MO (c : Ω → Outward) (Q : Measure Ω) : Prop where
  log : AEMeasurable (fun ω => (c ω).log) Q
  idx : AEMeasurable (fun ω => (c ω).index) Q
  last : AEMeasurable (fun ω => (c ω).state.last) Q
  done : AEMeasurable (fun ω => (c ω).state.done) Q
  w : AEMeasurable (fun ω => (c ω).state.w) Q
  past : AEMeasurable (fun ω => (c ω).state.past) Q
  chart : ∀ p ∈ closure half, AEMeasurable (fun ω => (c ω).state.chart p) Q
  fld : AEMeasurable (fun ω => gfld (c ω)) Q

theorem MO.mono (h : MO c Q) (hQ : Q' ≪ Q) : MO c Q' :=
  ⟨h.log.mono_ac hQ, h.idx.mono_ac hQ, h.last.mono_ac hQ, h.done.mono_ac hQ, h.w.mono_ac hQ,
    h.past.mono_ac hQ, fun p hp => (h.chart p hp).mono_ac hQ, h.fld.mono_ac hQ⟩

theorem MO.congr (h : MO c Q) (he : c =ᵐ[Q] c') : MO c' Q :=
  ⟨h.log.congr (he.fun_comp fun x => x.log), h.idx.congr (he.fun_comp fun x => x.index),
    h.last.congr (he.fun_comp fun x => x.state.last), h.done.congr (he.fun_comp fun x => x.state.done),
    h.w.congr (he.fun_comp fun x => x.state.w), h.past.congr (he.fun_comp fun x => x.state.past),
    fun p hp => (h.chart p hp).congr (he.fun_comp fun x => x.state.chart p), h.fld.congr (he.fun_comp gfld)⟩

/-- Measurability on countably many events. -/
theorem aem_cases {ι β : Type*} [Countable ι] [MeasurableSpace β] (d : Ω → ι) {f : Ω → β}
    (h : ∀ j, AEMeasurable f (Q.restrict {ω | d ω = j})) : AEMeasurable f Q := by
  have h1 := aemeasurable_iUnion_iff.2 h
  have h2 : (⋃ j, {ω | d ω = j}) = univ := by
    ext ω
    simp
  rwa [h2, Measure.restrict_univ] at h1

theorem MO.cases {ι : Type*} [Countable ι] (d : Ω → ι) (h : ∀ j, MO c (Q.restrict {ω | d ω = j})) : MO c Q :=
  ⟨aem_cases d fun j => (h j).log, aem_cases d fun j => (h j).idx, aem_cases d fun j => (h j).last,
    aem_cases d fun j => (h j).done, aem_cases d fun j => (h j).w, aem_cases d fun j => (h j).past,
    fun p hp => aem_cases d fun j => (h j).chart p hp, aem_cases d fun j => (h j).fld⟩

theorem aem_turn (h : MO c Q) (i : BoundaryTurn) : AEMeasurable (fun ω => (c ω).state.turn k i.θ) Q := by
  have h1 : Measurable fun p : Word × ℝ => turnW k p.1 p.2 := measurable_turnW measurable_fst k measurable_snd
  exact h1.comp_aemeasurable (h.w.prodMk (h.last.const_sub i.θ))

theorem aem_field (h : MO c Q) (hd : ∀ᵐ ω ∂Q, (c ω).state.done = false) :
    AEMeasurable (fun ω => (c ω).state.h) Q := by
  refine h.fld.congr (hd.mono fun ω h1 => ?_)
  show gfld (c ω) = (c ω).state.h
  unfold gfld
  rw [h1]
  exact ite_eq_right Bool.false_ne_true

theorem aem_strand (h : MO c Q) (hd : ∀ᵐ ω ∂Q, (c ω).state.done = false) (i : BoundaryTurn) :
    AEMeasurable (fun ω => (c ω).state.strand k i.θ) Q := by
  exact sampler.1.comp_aemeasurable (aemeasurable_const.prodMk ((aem_turn h i).prodMk
    ((measurable_shift (i.θ * chi k)).comp_aemeasurable (aem_field h hd))))

theorem aem_test (hi : i.valid) {l : Ω → WordLog} (hl : AEMeasurable l Q) {a : Ω → Stage}
    (ha : AEMeasurable a Q) : AEMeasurable (fun ω => i.test (l ω) (a ω)) Q :=
  hi.1.comp_aemeasurable (hl.prodMk ha)

theorem aem_life {a : Ω → Stage} (ha : AEMeasurable a Q) : AEMeasurable (fun ω => (a ω).life) Q :=
  PathMeasurable.measurable_life.comp_aemeasurable ha

theorem aem_ftime (h : MO c Q) (hd : ∀ᵐ ω ∂Q, (c ω).state.done = false) (hi : i.valid) :
    AEMeasurable (fun ω => ftime (c ω) k i) Q :=
  (aem_test hi h.log (aem_strand h hd i)).min (aem_life (aem_strand h hd i))

theorem measurable_recU (hi : i.valid) : Measurable fun p : WordLog × Stage => recT (i.test p.1) p.2 := by
  have h2 : Measurable fun p : WordLog × Stage => core (normS p.2) (min (i.test p.1 p.2) p.2.life) :=
    measurable_core_norm measurable_snd (s := fun p : WordLog × Stage => i.test p.1 p.2) hi.1
  have h3 : (fun p : WordLog × Stage => recT (i.test p.1) p.2) =
      fun p => core (normS p.2) (min (i.test p.1 p.2) p.2.life) := funext fun p => rfl
  rw [h3]
  exact h2

/-- **The record of a random strand.** -/
theorem aem_rec (hi : i.valid) {l : Ω → WordLog} (hl : AEMeasurable l Q) {a : Ω → Stage}
    (ha : AEMeasurable a Q) : AEMeasurable (fun ω => recT (i.test (l ω)) (a ω)) Q := by
  have h := (measurable_recU hi).comp_aemeasurable (hl.prodMk ha)
  exact h

theorem aem_le {f g : Ω → ℝ≥0∞} (hf : AEMeasurable f Q) (hg : AEMeasurable g Q) :
    AEMeasurable (fun ω => decide (f ω ≤ g ω)) Q := by
  have h1 : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ => decide (p.1 ≤ p.2) :=
    measurable_decide (measurableSet_le measurable_fst measurable_snd)
  exact h1.comp_aemeasurable (hf.prodMk hg)

theorem aem_event {θ : ℝ} {act : Ω → Option Stage} {dir : Ω → Option Side} {dur : Ω → ℝ≥0∞} {ne us : Ω → Bool}
    (h1 : AEMeasurable act Q) (h2 : AEMeasurable dir Q) (h3 : AEMeasurable dur Q) (h4 : AEMeasurable ne Q)
    (h5 : AEMeasurable us Q) :
    AEMeasurable (fun ω => WordEvent.mk θ (act ω) (dir ω) (dur ω) (ne ω) (us ω)) Q := by
  have h : Measurable fun p : Option Stage × Option Side × ℝ≥0∞ × Bool × Bool =>
      WordEvent.mk θ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    refine measurable_comap_iff.2 ?_
    exact measurable_const.prodMk measurable_id
  exact h.comp_aemeasurable (h1.prodMk (h2.prodMk (h3.prodMk (h4.prodMk h5))))

theorem aem_snoc {l : Ω → WordLog} {e : Ω → WordEvent} (hl : AEMeasurable l Q) (he : AEMeasurable e Q) :
    AEMeasurable (fun ω => l ω ++ [e ω]) Q := by
  have h : Measurable fun p : WordLog × WordEvent => p.1 ++ [p.2] :=
    measurable_append measurable_fst (measurable_cons measurable_snd measurable_nil)
  exact h.comp_aemeasurable (hl.prodMk he)

theorem aem_bump {n : Ω → ℕ} (hn : AEMeasurable n Q) {f g : Ω → ℝ≥0∞} (hf : AEMeasurable f Q)
    (hg : AEMeasurable g Q) : AEMeasurable (fun ω => if f ω ≤ g ω then n ω + 1 else n ω) Q := by
  have h : Measurable fun p : ℕ × ℝ≥0∞ × ℝ≥0∞ => if p.2.1 ≤ p.2.2 then p.1 + 1 else p.1 :=
    Measurable.ite (measurableSet_le (measurable_fst.comp measurable_snd)
      (measurable_snd.comp measurable_snd)) (measurable_fst.add_const 1) measurable_fst
  exact h.comp_aemeasurable (hn.prodMk (hf.prodMk hg))

theorem aem_cut {a : Ω → Stage} (ha : AEMeasurable a Q) {v : Ω → Word}
    (hg : ∀ᵐ ω ∂Q, StrandOK k (v ω) (a ω)) (hi : i.valid) {l : Ω → WordLog} (hl : AEMeasurable l Q) :
    AEMeasurable (fun ω => cutStage (a ω) (min (i.test (l ω) (a ω)) (a ω).life)) Q := by
  have h1 : AEMeasurable (fun ω => (recT (i.test (l ω)) (a ω)).1) Q :=
    AEMeasurable.fst (aem_rec hi hl ha)
  refine h1.congr (hg.mono fun ω h => ?_)
  exact congrArg Prod.fst (recT_good h (i.test (l ω)))

theorem aem_join {p q : Ω → Curve} (hp : AEMeasurable p Q) (hq : AEMeasurable q Q) :
    AEMeasurable (fun ω => (p ω).join (q ω)) Q := by
  have h := CurveMeas.measurable_join.comp_aemeasurable (hp.prodMk hq)
  exact h

end IGBlueprint.Lib.N42_1Fin
