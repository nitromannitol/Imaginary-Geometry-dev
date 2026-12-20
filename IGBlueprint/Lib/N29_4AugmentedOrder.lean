import IGBlueprint.Lib.N29_4ForceWordRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

theorem augX_signed_mono {w : Word} (hw : w.legal) (s : Side) :
    Monotone (fun i => s.sign*augX w s i) := by
  intro i j hij
  revert hij
  refine Fin.cases ?_ (fun i => ?_) i
  · intro h
    simpa [augX] using augX_side hw s j
  · refine Fin.cases ?_ (fun j => ?_) j
    · intro h
      have hh : i.val + 1 ≤ 0 := h
      omega
    · intro h
      have hh : i ≤ j := Fin.succ_le_succ_iff.mp h
      simp only [augX,Fin.cases_succ]
      cases s
      · have h' := hw.1.1 hh
        simpa [Word.atSide,Side.select,Side.sign,Word.xL] using h'
      · simpa [Word.atSide,Side.select,Side.sign,Word.xR] using hw.1.2.2.1 hh

theorem augX_ordered {w : Word} (hw : w.legal) : IsOrderedForceWord (augX w .left) (augX w .right) := by
  refine ⟨?_,fun i => by simpa [Side.sign] using augX_side hw .left i,?_,
    fun j => by simpa [Side.sign] using augX_side hw .right j⟩
  · intro i j hij
    simpa [Side.sign] using augX_signed_mono hw .left hij
  · intro i j hij
    simpa [Side.sign] using augX_signed_mono hw .right hij

end IGBlueprint.Lib.N29_4
