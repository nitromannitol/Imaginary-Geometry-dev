import IGBlueprint.Lib.N7_3Base
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N57_2FinWrd

/-!
# The law of a boundary line is Borel in its force word (for 79.1)

`SLE_κ(ρ)` here is `chordal κ w`, with the force points and weights in the word `w`. Both its law and the joint law of
(line, field) are measurable in `w` over the ordered words, so in the force positions: the line is the one Borel function
`jointGraph` of (κ, word, field), and the law of the field is measurable in the word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N79_1Kernel

open IGBlueprint IGBlueprint.Lib

variable {κ : ℝ} {X : Type*} [MeasurableSpace X] {w : X → Word}

/-- The joint law of the boundary line and its field is measurable in the force word. -/
theorem measurable_paired (hκ : 0 < κ) (hw : Measurable w) (ho : ∀ x, (w x).ordered) :
    Measurable fun x => paired κ (w x) := by
  let K : Kernel X HField := ⟨fun x => (w x).field κ, (N7_3Base.measurable_word_field κ hκ).comp hw⟩
  have : IsMarkovKernel K := ⟨fun x => N7_3Base.isProbabilityMeasure_word_field hκ (w x)⟩
  have hF : Measurable fun p : X × HField => (jointGraph ((κ, w p.1), p.2), p.2) :=
    (N47_2Fin.Wal.jointGraph_spec.1.comp
      ((measurable_const.prodMk (hw.comp measurable_fst)).prodMk measurable_snd)).prodMk measurable_snd
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have e : ∀ x, paired κ (w x) s = K x (Prod.mk x ⁻¹'
      ((fun p : X × HField => (jointGraph ((κ, w p.1), p.2), p.2)) ⁻¹' s)) := by
    intro x
    have hm : Measurable fun h : HField => (jointGraph ((κ, w x), h), h) := hF.comp (measurable_prodMk_left (x := x))
    rw [← N57_2Fin.paired_graph hκ (ho x), Measure.map_apply hm hs]
    rfl
  simp only [e]
  exact Kernel.measurable_kernel_prodMk_left (hF hs)

/-- **`SLE_κ(ρ)` is measurable in the force word**, hence in the force positions. -/
theorem measurable_chordal (hκ : 0 < κ) (hw : Measurable w) (ho : ∀ x, (w x).ordered) :
    Measurable fun x => chordal κ (w x) := by
  have e : (fun x => chordal κ (w x)) = fun x => (paired κ (w x)).map Prod.fst :=
    funext fun x => (N15_6.paired_fst hκ (ho x)).symm
  rw [e]
  exact (Measure.measurable_map Prod.fst measurable_fst).comp (measurable_paired hκ hw ho)

end IGBlueprint.Lib.N79_1Kernel
