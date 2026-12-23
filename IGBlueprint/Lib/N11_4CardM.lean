import IGBlueprint.Lib.N11_4CardMRestore
import IGBlueprint.Lib.N11_4CardMUsable
import IGBlueprint.Lib.N11_4CardMVisit

/-!
# Node 11.4, `card_M`: the tests of a copy are Borel and its cuts can be undone
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory

namespace IGBlueprint.Lib.N11_4

open IGBlueprint

variable {p : Profile} {A : Scheme} {L D : ℝ}

lemma countable_end : Countable End :=
  Function.Injective.countable (f := fun e : End => decide (e = .bottom)) fun a b h => by
    cases a <;> cases b <;> simp_all

lemma countable_side : Countable Side :=
  Function.Injective.countable (f := fun s : Side => decide (s = .left)) fun a b h => by
    cases a <;> cases b <;> simp_all

theorem measurableSet_mTest (hA : ∀ e, (A e).valid p e L) (C : Copy A) (out extra : Bool) :
    MeasurableSet (C.mTest L D out extra) := by
  have e : C.mTest L D out extra = {x : Curve | Middle x} ∩
      ⋂ e, {x : Curve | (C.label out e).fits e (C.height L D out e) extra x} := by
    ext x
    simp only [Copy.mTest, mem_setOf_eq, mem_inter_iff, mem_iInter]
  rw [e]
  refine N9_4Fin.measurableSet_middle.inter ?_
  have := countable_end
  refine MeasurableSet.iInter fun e => ?_
  exact measurableSet_fits ((hA e).1 _) (fun _ => rfl)

theorem measurableSet_proper : MeasurableSet {w : Walks | w.proper} := by
  have e : {w : Walks | w.proper} = {w : Walks | usable (shields w)} ∩
      ⋂ s : Side, ⋂ i : Bool,
        ({w : Walks | (walkArc w s i).Simple} ∩ {w : Walks | halfChord (walkArc w s i)}) := by
    ext w
    simp only [Walks.proper, mem_setOf_eq, mem_inter_iff, mem_iInter]
  rw [e]
  have hs : Measurable fun w : Walks => shields w :=
    (measurable_rev_c.comp (measurable_snd.comp measurable_fst)).prodMk
      (measurable_rev_c.comp (measurable_snd.comp measurable_snd))
  refine (hs measurableSet_usable).inter ?_
  have := countable_side
  exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun i =>
    (measurable_walkArc s i N4_5I.measurableSet_simple).inter
      (measurable_walkArc s i measurableSet_halfChord_c)

theorem measurableSet_wTest (hA : ∀ e, (A e).valid p e L) (C : Copy A) :
    MeasurableSet (C.wTest p L D) := by
  have e : C.wTest p L D = {w : Walks | w.proper} ∩ ⋂ e : End,
      ((⋂ s : Side, {w : Walks | sideOK p e (C.shieldHeight L D e - 40 * L) s w}) ∩
        ⋂ s : Side, {w : Walks | e.wallValue (p.wall s) ≠ 0 →
          (C.edges e s).fits e (C.shieldHeight L D e) false (walkArc w s false)}) := by
    ext w
    simp only [Copy.wTest, mem_setOf_eq, mem_inter_iff, mem_iInter, Labels.shieldOK]
    refine and_congr_right fun hw => forall_congr' fun e => and_congr ?_ Iff.rfl
    exact uninterrupted_iff p e _ w fun s i => (hw.2 s i).1
  rw [e]
  refine measurableSet_proper.inter ?_
  have := countable_end
  have := countable_side
  refine MeasurableSet.iInter fun e => (MeasurableSet.iInter fun s =>
    measurableSet_sideOK _ _ _ _).inter (MeasurableSet.iInter fun s => ?_)
  by_cases h : e.wallValue (p.wall s) = 0
  · simp [h]
  · have hv := (hA e).2.1 (C.h e) s h
    simp only [ne_eq, h, not_false_eq_true, forall_const]
    exact measurable_walkArc s false (measurableSet_fits (d := C.shieldHeight L D e)
      (extra := false) hv (fun k => absurd k (by decide)))

/-- **`card_M`.** -/
theorem card_M (hL : 0 < L) (hA : ∀ e, (A e).valid p e L) (C : Copy A) (hD : 40 * L < D) :
    C.measurable p L D :=
  ⟨fun out extra => measurableSet_mTest hA C out extra, measurableSet_wTest hA C,
    fun out => restore_middle hL hA C hD out, restore_walks hL hA C hD⟩

end IGBlueprint.Lib.N11_4

#print axioms IGBlueprint.Lib.N11_4.card_M
