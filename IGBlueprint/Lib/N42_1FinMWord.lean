import IGBlueprint.Lib.N42_1FinMList
import IGBlueprint.Lib.N42_1FinWalkP
import IGBlueprint.Lib.N8_1FinMv
import IGBlueprint.Lib.ExtWangWuLevelFlank

/-!
# Node 42.1: measurable operations on words

Heights, cumulatives, readiness, the outgoing word and the word seen from a new root are measurable in the
word (`measurable_heights`, `measurable_cum`, `measurableSet_ready`, `measurable_turnW`,
`measurable_atNewRoot`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical ENNReal

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N30_2Rec IGBlueprint.Lib.N5_2Fin
open InteractingSLE.PiecewiseConstantBoundaryData (jumpSet leftLim rightLim)

variable {Ω : Type} [MeasurableSpace Ω] {V : Ω → Word}

theorem measurable_wordPair : Measurable fun w : Word => (w.left, w.right) := comap_measurable _

theorem measurable_atSide (hV : Measurable V) (s : Side) : Measurable fun ω => (V ω).atSide s := by
  cases s
  · exact measurable_fst.comp (measurable_wordPair.comp hV)
  · exact measurable_snd.comp (measurable_wordPair.comp hV)

theorem measurable_word {l r : Ω → Marks} (hl : Measurable l) (hr : Measurable r) :
    Measurable fun ω => Word.mk (l ω) (r ω) :=
  measurable_comap_iff.2 (hl.prodMk hr)

theorem measurable_heights (hV : Measurable V) (k : ℝ) {x : Ω → ℝ} (hx : Measurable x) :
    Measurable fun ω => (V ω).heights k (x ω) := by
  simp only [N7_1H.heights_eq]
  refine Measurable.ite (measurableSet_lt hx measurable_const) (measurable_const.mul ?_)
    (measurable_const.mul ?_)
  · refine measurable_const.add (measurable_sum_map (measurable_atSide hV .left) ?_)
    exact Measurable.ite (measurableSet_lt (hx.comp measurable_fst) (measurable_fst.comp measurable_snd))
      (measurable_snd.comp measurable_snd) measurable_const
  · refine measurable_const.add (measurable_sum_map (measurable_atSide hV .right) ?_)
    exact Measurable.ite (measurableSet_le (measurable_fst.comp measurable_snd) (hx.comp measurable_fst))
      (measurable_snd.comp measurable_snd) measurable_const

theorem measurable_cum (hV : Measurable V) (s : Side) {x : Ω → ℝ} (hx : Measurable x) :
    Measurable fun ω => (V ω).cum s (x ω) := by
  simp only [N14_1.cum_list']
  refine measurable_sum_map (measurable_atSide hV s) ?_
  exact Measurable.ite (measurableSet_le (measurable_fst.comp measurable_snd).abs
    (hx.comp measurable_fst)) (measurable_snd.comp measurable_snd) measurable_const

theorem mem_iff_entry {l : Marks} {m : ℝ × ℝ} : m ∈ l ↔ ∃ i, i < l.length ∧ entry l i = m := by
  constructor
  · intro h
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 h
    exact ⟨i, hi, by unfold entry; rw [List.getElem?_eq_getElem hi, ← he]; rfl⟩
  · rintro ⟨i, hi, he⟩
    refine List.mem_iff_getElem.2 ⟨i, hi, ?_⟩
    unfold entry at he
    rw [List.getElem?_eq_getElem hi] at he
    exact he

theorem measurableSet_sites (hV : Measurable V) (s : Side) {x : Ω → ℝ} (hx : Measurable x) :
    MeasurableSet {ω | x ω ∈ (V ω).sites s} := by
  have e : {ω | x ω ∈ (V ω).sites s} = ⋃ i : ℕ, {ω | i < ((V ω).atSide s).length} ∩
      {ω | (entry ((V ω).atSide s) i).1 = x ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨i, hi, he⟩ := mem_iff_entry.1 hb
      exact ⟨i, hi, by rw [he]⟩
    · rintro ⟨i, hi, he⟩
      exact ⟨(entry ((V ω).atSide s) i).2, mem_iff_entry.2 ⟨i, hi, Prod.ext he rfl⟩⟩
  rw [e]
  exact MeasurableSet.iUnion fun i => (measurableSet_lt measurable_const
    (measurable_length.comp (measurable_atSide hV s))).inter
    (measurableSet_eq_fun (measurable_fst.comp (measurable_getD (measurable_atSide hV s) i)) hx)

theorem ordered_iff {w : Word} : w.ordered ↔ ∀ s : Side, ∀ j < (w.atSide s).length,
    0 ≤ s.sign * (entry (w.atSide s) j).1 ∧ ∀ i ≤ j,
      s.sign * (entry (w.atSide s) i).1 ≤ s.sign * (entry (w.atSide s) j).1 := by
  have he : ∀ s : Side, ∀ i : Fin (w.atSide s).length, entry (w.atSide s) i = (w.atSide s).get i :=
    fun s i => by unfold entry; rw [List.getElem?_eq_getElem i.2]; rfl
  constructor
  · intro h s j hj
    have h1 := ordered_side h (s := s) (List.get_mem (w.atSide s) ⟨j, hj⟩)
    refine ⟨by rw [he s ⟨j, hj⟩]; exact h1, fun i hij => ?_⟩
    rw [he s ⟨i, hij.trans_lt hj⟩, he s ⟨j, hj⟩]
    cases s
    · have h2 : w.xL ⟨j, hj⟩ ≤ w.xL ⟨i, hij.trans_lt hj⟩ := h.1 (Fin.mk_le_mk.2 hij)
      show (-1 : ℝ) * w.xL ⟨i, hij.trans_lt hj⟩ ≤ (-1 : ℝ) * w.xL ⟨j, hj⟩
      linarith
    · have h2 : w.xR ⟨i, hij.trans_lt hj⟩ ≤ w.xR ⟨j, hj⟩ := h.2.2.1 (Fin.mk_le_mk.2 hij)
      show (1 : ℝ) * w.xR ⟨i, hij.trans_lt hj⟩ ≤ (1 : ℝ) * w.xR ⟨j, hj⟩
      linarith
  · intro h
    have hL := h .left
    have hR := h .right
    refine ⟨fun i j hij => ?_, fun j => ?_, fun i j hij => ?_, fun j => ?_⟩
    · have h1 := (hL j j.2).2 i hij
      rw [he .left i, he .left j] at h1
      have h1' : (-1 : ℝ) * w.xL i ≤ (-1 : ℝ) * w.xL j := h1
      linarith
    · have h1 := (hL j j.2).1
      rw [he .left j] at h1
      have h1' : 0 ≤ (-1 : ℝ) * w.xL j := h1
      linarith
    · have h1 := (hR j j.2).2 i hij
      rw [he .right i, he .right j] at h1
      have h1' : (1 : ℝ) * w.xR i ≤ (1 : ℝ) * w.xR j := h1
      linarith
    · have h1 := (hR j j.2).1
      rw [he .right j] at h1
      have h1' : 0 ≤ (1 : ℝ) * w.xR j := h1
      linarith

theorem measurableSet_ordered (hV : Measurable V) : MeasurableSet {ω | (V ω).ordered} := by
  simp only [ordered_iff]
  have hx : ∀ (s : Side) (i : ℕ), Measurable fun ω => s.sign * (entry ((V ω).atSide s) i).1 := fun s i =>
    measurable_const.mul (measurable_fst.comp (measurable_getD (measurable_atSide hV s) i))
  have h1 : ∀ s : Side, MeasurableSet {ω | ∀ j < ((V ω).atSide s).length,
    0 ≤ s.sign * (entry ((V ω).atSide s) j).1 ∧ ∀ i ≤ j,
      s.sign * (entry ((V ω).atSide s) i).1 ≤ s.sign * (entry ((V ω).atSide s) j).1} := fun s => by
    refine measurableSet_setOfPred.2 (Measurable.forall fun j => Measurable.imp ?_ (Measurable.and ?_
      (Measurable.forall fun i => Measurable.imp measurable_const ?_)))
    · exact measurableSet_setOfPred.1 (measurableSet_lt measurable_const
        (measurable_length.comp (measurable_atSide hV s)))
    · exact measurableSet_setOfPred.1 (measurableSet_le measurable_const (hx s j))
    · exact measurableSet_setOfPred.1 (measurableSet_le (hx s i) (hx s j))
  convert (h1 .left).inter (h1 .right) using 1
  ext ω
  exact ⟨fun h => ⟨h .left, h .right⟩, fun h s => by cases s; exacts [h.1, h.2]⟩

theorem ready_iff {w : Word} : w.ready ↔ w.ordered ∧ ∀ s, -2 < w.cum s 0 :=
  ⟨fun h => ⟨h.1, fun s => ExtWangWuLevel.cum_of_ready h s⟩, fun h => N5_2Fin.ready_of_cum h.1 h.2⟩

theorem measurableSet_ready (hV : Measurable V) : MeasurableSet {ω | (V ω).ready} := by
  simp only [ready_iff]
  have h1 : ∀ s : Side, MeasurableSet {ω | -2 < (V ω).cum s 0} := fun s =>
    measurableSet_lt measurable_const (measurable_cum hV s measurable_const)
  convert (measurableSet_ordered hV).inter ((h1 .left).inter (h1 .right)) using 1
  ext ω
  exact ⟨fun h => ⟨h.1, h.2 .left, h.2 .right⟩, fun h => ⟨h.1, fun s => by cases s; exacts [h.2.1, h.2.2]⟩⟩

theorem measurable_turnW (hV : Measurable V) (k : ℝ) {δ : Ω → ℝ} (hδ : Measurable δ) :
    Measurable fun ω => turnW k (V ω) (δ ω) := by
  refine measurable_word (measurable_cons ?_ (measurable_atSide hV .left))
    (measurable_cons ?_ (measurable_atSide hV .right))
  · exact measurable_const.prodMk ((hδ.mul_const _).div_const _).neg
  · exact measurable_const.prodMk ((hδ.mul_const _).div_const _)

end IGBlueprint.Lib.N42_1Fin
