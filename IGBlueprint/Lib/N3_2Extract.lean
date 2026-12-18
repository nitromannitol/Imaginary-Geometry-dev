import IGBlueprint.Lib.N3_2Arc

/-! A measurable reader of subarcs, simultaneous in the wall chart and the
outer path. The test for membership in the image of a simple curve is closed. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace IGBlueprint.Lib.N3_2
open IGBlueprint
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

theorem closed_part_test :
    IsClosed {w : BankMap × RawCurve × RawCurve |
      ∀ t, ∃ x : BankDomain, x.val = w.2.2 t ∧ w.1 x ∈ range w.2.1} := by
  rw [show {w : (BankMap × RawCurve × RawCurve) | ∀ t, ∃ x : BankDomain, x.val = w.2.2 t ∧ w.1 x ∈ range w.2.1} =
    ⋂ t, {w : (BankMap × RawCurve × RawCurve) | ∃ x : BankDomain, x.val = w.2.2 t ∧ w.1 x ∈ range w.2.1} by ext; simp]
  refine isClosed_iInter fun t => ?_
  have h : IsClosed {p : (BankMap × RawCurve × RawCurve) × BankDomain | p.2.val = p.1.2.2 t ∧ p.1.1 p.2 ∈ range p.1.2.1} :=
    (isClosed_eq (by fun_prop) (by fun_prop)).inter
      (closed_hits (f := fun p : (BankMap × RawCurve × RawCurve) × BankDomain => p.1.2.1)
        (g := fun p => p.1.1 p.2) (by fun_prop) (by fun_prop))
  convert isClosedMap_fst_of_compactSpace _ h using 1
  ext w; simp [Set.mem_image]

def readingSet : Set ((BankMap × Curve) × Curve) :=
  {w | Function.Injective w.1.1 ∧ w.1.2.Simple ∧ Inside w.1.2 (fillChart w.1.1) w.2}

theorem measurable_readingSet : MeasurableSet readingSet := by
  have h : MeasurableSet {c : Curve | halfChord c} :=
    (N1_1.measurable_run 0 (measurableSet_singleton _)).inter
      ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter
        (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)
  have hm : Measurable (fun w : (BankMap × Curve) × Curve => (w.1.1,w.1.2.rep,w.2.rep)) :=
    measurable_fst.fst.prodMk ((CurveRepMeasurable.measurable_rep.comp measurable_fst.snd).prodMk
      (CurveRepMeasurable.measurable_rep.comp measurable_snd))
  convert (bankMap_injective.preimage measurable_fst.fst).inter
    ((N4_5I.measurableSet_simple.preimage measurable_fst.snd).inter
      (((N4_5I.measurableSet_simple.inter h).preimage measurable_snd).inter
        (closed_part_test.measurableSet.preimage hm))) using 1
  ext w
  obtain ⟨⟨f,l⟩,y⟩ := w
  constructor
  · rintro ⟨hf,hl,hy⟩
    refine ⟨hf,hl,⟨hy.simple,hy.chord⟩,fun t => ?_⟩
    have ht := N17_2Chart.rep_mem_trace y t
    have hi := hy.image (mem_image_of_mem _ ht)
    rw [fill_at _ (hy.chord.2.2 ht),N7_1C.trace_eq_range] at hi
    exact ⟨_,rfl,hi⟩
  · rintro ⟨hf,hl,⟨hs,hc⟩,hm⟩
    refine ⟨hf,hl,hs,hc,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [N7_1C.trace_eq_range] at hz ⊢
    obtain ⟨t,rfl⟩ := hz
    obtain ⟨x,hx,he⟩ := hm t
    change x.val = y.rep t at hx
    change fillChart f (y.rep t) ∈ range l.rep
    rw [← hx,fill_at _ x.2]
    exact he

theorem exists_reader : ∃ g : BankMap × Curve → Curve, Measurable g ∧
    ∀ w ∈ readingSet, w.2 = g w.1 := by
  let ψ := fun z : BankMap × Curve => Classical.epsilon (fun y => (z,y) ∈ readingSet)
  refine AeFactor.exists_factor (ψ := ψ) measurable_fst measurable_snd measurable_readingSet ?_
  intro w hw
  have h : (w.1,ψ w.1) ∈ readingSet := Classical.epsilon_spec (p := fun y => (w.1,y) ∈ readingSet) ⟨w.2,hw⟩
  exact hw.2.2.unique h.2.2 hw.2.1 (fill_cont _) (fill_inj hw.1)

def readLeft (w : Curve × Curve) :=
  exists_reader.choose (wallChart .left w.1,w.2)

theorem measurable_readLeft : Measurable readLeft :=
  exists_reader.choose_spec.1.comp (((measurable_wallChart _).comp measurable_fst).prodMk measurable_snd)

theorem readLeft_eq {r l y : Curve} {p : Pocket} (hp : N9_8.ispec r (-1) p)
    (hl : l.Simple) (h : Inside l p.chart y) : readLeft (r,l) = y := by
  have e := wall_eq (s := .left) hp
  refine (exists_reader.choose_spec.2 ((wallChart .left r,l),y) ⟨?_,hl,?_⟩).symm
  · intro z w he
    refine Subtype.ext (hp.1.2.2.2.2.1.2 z.2 w.2 ?_)
    rwa [← e,fill_at _ z.2,fill_at _ w.2]
  · change Inside l (fillChart (wallChart .left r)) y
    rwa [e]

end IGBlueprint.Lib.N3_2
