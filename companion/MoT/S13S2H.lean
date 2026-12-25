import MoT.S13S2F
import MoT.S13S2B
import MoT.S05M6

/-!
# 13.S2, part H: the list of the pieces is a Borel function of the chain
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Classical

namespace MoT.S13S2

open MoT.Sk13

variable {γ : ℝ} {s : Side}

theorem measurable_getD {X : Type} [MeasurableSpace X] (x : X) : Measurable fun o : Option X => o.getD x := by
  intro B hB
  have hn : MeasurableSet ({none} : Set (Option X)) := MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  have hs : MeasurableSet (some '' B) := MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨B, hB, rfl⟩)
  have h : (fun o : Option X => o.getD x) ⁻¹' B = some '' B ∪ ({none} ∩ {_o | x ∈ B}) := by ext o; cases o <;> simp
  rw [h]
  exact hs.union (hn.inter (MeasurableSet.const _))

theorem measurable_lab {X : Type} [MeasurableSpace X] (i : ℕ) : Measurable fun r : RawChain X => lab r i :=
  (measurable_getD 0).comp ((measurable_option_map measurable_fst).comp (measurable_pi_apply i))

theorem measurable_fieldAt (i : ℕ) : Measurable fun r : RawChain HField => fieldAt r i :=
  (measurable_getD 0).comp ((measurable_option_map measurable_snd).comp (measurable_pi_apply i))

theorem measurable_curveAt {n : ℕ} (i : ℕ) (j : Fin n) : Measurable fun r : RawChain (Dec hWin n) => curveAt r i j := by
  have h : Measurable fun p : ℝ × Dec hWin n => p.2.2 j := (measurable_pi_apply j).comp measurable_snd.snd
  exact (measurable_getD default).comp ((measurable_option_map h).comp (measurable_pi_apply i))

theorem measurableSet_isSome {X : Type} [MeasurableSpace X] (i : ℕ) : MeasurableSet {r : RawChain X | (r i).isSome} := by
  have hn : MeasurableSet ({none} : Set (Option (ℝ × X))) := MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  have h : {r : RawChain X | (r i).isSome} = ((fun r : RawChain X => r i) ⁻¹' {none})ᶜ := by ext r; simp [Option.isSome_iff_ne_none]
  rw [h]
  exact ((measurable_pi_apply i) hn).compl

section
variable {q : ℕ → Curve → Pocket} (hq : ∀ k, Measurable (q k))
include hq

theorem measurableSet_occ (m : ℕ) : MeasurableSet {r | occ s q r m} :=
  (measurableSet_isSome _).inter ((measurable_curveAt _ 0) (measurableSet_slot hq _))

theorem measurableSet_before (i m : ℕ) : MeasurableSet {r | before s q r i m} := by
  have hf : ∀ m : ℕ, Measurable fun r : RawChain (Dec hWin 1) => (q m.unpair.2 (curveAt r m.unpair.1 0)).first := fun m =>
    measurable_first.comp ((hq _).comp (measurable_curveAt _ 0))
  exact ((measurableSet_occ hq i).inter (measurableSet_occ hq m)).inter
    ((measurableSet_lt (measurable_lab _) (measurable_lab _)).union ((MeasurableSet.const _).inter (measurableSet_lt (hf i) (hf m))))

theorem measurable_place (m : ℕ) : Measurable fun r => place (before s q r) m := by
  refine ENNReal.measurable_toReal.comp (Measurable.tsum fun i => ?_)
  exact Measurable.ite (measurableSet_before hq i m) measurable_const measurable_const

/-- **The list is a Borel function.** -/
theorem measurable_listOut (γ : ℝ) : Measurable (listOut γ s q) := by
  refine measurable_pi_iff.2 fun m => Measurable.ite (measurableSet_occ hq m) (measurable_some.comp ((measurable_place hq m).prodMk ?_)) measurable_const
  have hconf : ∀ c, Conf (chartOf s q m.unpair.2 c) hWin hWin := fun c => by
    unfold chartOf
    split_ifs with h
    · exact conf_pocket h.1
    · exact ⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩
  have hz : ∀ z ∈ points hWin, Measurable fun c => chartOf s q m.unpair.2 c z := fun z _ => by
    have e : (fun c => chartOf s q m.unpair.2 c z) = fun c => if c ∈ slot s q m.unpair.2 then value ((q m.unpair.2 c).chart (pt z)) else z := by
      funext c
      unfold chartOf
      split_ifs <;> rfl
    rw [e]
    exact Measurable.ite (measurableSet_slot hq _) (N1_1.measurable_value.comp ((measurable_chart _).comp (hq _))) measurable_const
  exact (S05M6.measurable_chg_family γ hconf hz).comp
    (((measurable_fieldAt _).comp measurable_forget).prodMk (measurable_curveAt _ 0))

end

end MoT.S13S2
