import IGBlueprint.Lib.N35_2CoincidentField
import IGBlueprint.Lib.N21_2ReciprocalRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.RMk

/-- The fixed-time labelled record of an expanded word is a measurable
read of the corresponding one-force record. -/
def expandRecord (a : CircleWord) (t : ℝ≥0) (p : Rec) : Rec :=
  let W := p.2.1.1
  let V := fun i u => if h : i < a.data.length then p.2.1.2.1 0 u-a.offset ⟨i,h⟩ else 0
  (t,(W,V,p.2.1.2.2),⟨W t,List.ofFn fun i : a.Idx => (V i.val t,a.ρ i,a.turns i)⟩)

theorem measurable_expandRecord (a : CircleWord) (t : ℝ≥0) : Measurable (expandRecord a t) := by
  let V (p : Rec) (i : ℕ) (u : ℝ≥0) := if h : i < a.data.length then p.2.1.2.1 0 u-a.offset ⟨i,h⟩ else 0
  have hV (i : ℕ) (u : ℝ≥0) : Measurable (fun p : Rec => V p i u) := by
    by_cases hi : i < a.data.length
    · simpa [V,hi] using (((measurable_pi_apply u).comp ((measurable_pi_apply 0).comp measurable_snd.fst.snd.fst) : Measurable (fun p : Rec => p.2.1.2.1 0 u))).sub_const (a.offset ⟨i,hi⟩)
    · simp [V,hi]
  have hword : Measurable (fun p : Rec => CircleWord.mk (p.2.1.1 t) (List.ofFn fun i : a.Idx => (V p i.val t,a.ρ i,a.turns i))) := by
    apply measurable_comap_iff.2
    refine ((measurable_pi_apply t).comp measurable_snd.fst.fst).prodMk ?_
    apply measurable_comap_iff.2
    apply Measurable.of_eval
    intro n
    change Measurable (fun p : Rec => (List.ofFn fun i : a.Idx => (V p i.val t,a.ρ i,a.turns i))[n]?)
    by_cases hn : n < a.data.length
    · simp only [List.getElem?_ofFn,hn,dif_pos]
      exact measurable_some' ((hV n t).prodMk (measurable_const (a := (a.ρ ⟨n,hn⟩,a.turns ⟨n,hn⟩))))
    · simp only [List.getElem?_ofFn,hn,dif_neg]
      exact measurable_const
  exact measurable_const.prodMk ((measurable_snd.fst.fst.prodMk
    ((Measurable.of_eval fun i => Measurable.of_eval fun u => hV i u).prodMk measurable_snd.fst.snd.snd)).prodMk hword)

theorem expanded_record_eq (a : CircleWord) (r : Radial) (t : ℝ≥0) :
    (expandCoincident a r).record a t = expandRecord a t (r.record (fusedWord a) t) := by
  simp [expandRecord,Radial.record,Radial.past,Radial.atCut,expandCoincident] <;> rfl

theorem measurable_fixed_record (a : CircleWord) (t : ℝ≥0) :
    Measurable (fun r : Radial => r.record a t) := by
  have hword : Measurable (fun r : Radial => r.atCut a t) := by
    apply measurable_comap_iff.2
    refine (IGBlueprint.Lib.RadTransfer.measurable_W t).prodMk ?_
    apply measurable_comap_iff.2
    apply Measurable.of_eval
    intro n
    change Measurable (fun r : Radial => (List.ofFn fun i : a.Idx => (r.V i.val t,a.ρ i,a.turns i))[n]?)
    by_cases hn : n < a.data.length
    · simp only [Radial.atCut,List.getElem?_ofFn,hn,dif_pos]
      exact measurable_some' ((IGBlueprint.Lib.RadTransfer.measurable_V n t).prodMk (measurable_const (a := (a.ρ ⟨n,hn⟩,a.turns ⟨n,hn⟩))))
    · simp only [Radial.atCut,List.getElem?_ofFn,hn,dif_neg]
      exact measurable_const
  exact measurable_const.prodMk ((IGBlueprint.Lib.N21_2.measurable_radial_past t).prodMk hword)

end IGBlueprint.Lib.N35_2
