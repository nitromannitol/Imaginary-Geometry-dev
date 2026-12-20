import IGBlueprint.Lib.N42_1RootCode
import IGBlueprint.Lib.N5_3UniformGraph
import IGBlueprint.Lib.N4_6FieldRandom
import IGBlueprint.Lib.N5_2CenterField
import IGBlueprint.Lib.N4_6RandomMap

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Topology Complex

namespace IGBlueprint.Lib.N62_4
open N5_2L

/-- The physical real root is a varying parameter of the field translation. -/
def probeField (x : ℝ) (h : HField) := pullAdd hWin (fun z : ℂ => z+x) (fun _ => 0) h

theorem measurable_probeField : Measurable fun p : ℝ × HField => probeField p.1 p.2 := by
  classical
  unfold probeField
  apply N4_6FieldRandom.measurable_pullAdd_family (U := hWin) (V := hWin)
    (F := fun (x : ℝ) (z : ℂ) => z+x) (G := fun (x : ℝ) (z : ℂ) => z-x)
    (b := fun (_ : ℝ) (_ : ℂ) => 0)
  · intro x
    exact (differentiable_id.add_const _).differentiableOn
  · intro x a ha b hb he
    exact add_right_cancel he
  · intro x z hz
    exact add_real_mem hz x
  · intro x
    exact continuousOn_const
  · intro x z hz
    exact add_sub_cancel_right _ _
  · intro z
    by_cases hz : z ∈ QuantumZipper.H
    · have he : {x : ℝ | z ∈ (fun a : ℂ => a+(x:ℂ)) '' points hWin} = univ := by
        ext x
        simp only [mem_setOf_eq,mem_univ,iff_true]
        refine ⟨z-(x:ℂ),?_,sub_add_cancel _ _⟩
        change z-(x:ℂ)∈QuantumZipper.H
        simpa [sub_eq_add_neg] using add_real_mem hz (-x)
      rw [he]
      exact MeasurableSet.univ
    · have he : {x : ℝ | z ∈ (fun a : ℂ => a+(x:ℂ)) '' points hWin} = ∅ := by
        ext x
        simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
        rintro ⟨a,ha,rfl⟩
        exact hz (add_real_mem ha x)
      rw [he]
      exact MeasurableSet.empty
  · intro z
    exact measurable_const.sub (Complex.continuous_ofReal.measurable)
  · exact measurable_const

/-- A single Borel probe graph in its centered half-plane, for all initial
words and physical roots. -/
def probeGraph (k : ℝ) (w : Word) (x : ℝ) (h : HField) : Curve :=
  N5_3.uniformGraph ((k,N42_1RootCode.root k w x),probeField x h)

theorem measurable_probeGraph (k : ℝ) :
    Measurable fun p : (Word × ℝ) × HField => probeGraph k p.1.1 p.1.2 p.2 := by
  exact N5_3.measurable_uniformGraph.comp
    ((measurable_const.prodMk ((N42_1RootCode.measurable_root k).comp measurable_fst)).prodMk
      (measurable_probeField.comp (measurable_fst.snd.prodMk measurable_snd)))

end IGBlueprint.Lib.N62_4
