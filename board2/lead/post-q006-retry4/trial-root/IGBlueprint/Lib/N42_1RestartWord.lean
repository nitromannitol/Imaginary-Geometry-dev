import IGBlueprint.Lib.N42_1RootCode
import IGBlueprint.Lib.N42_1WordReads

/-! Borel update of a word for a stopped flow or a finite real connector.
Every retained coordinate is read from the same observed stage record. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1RestartWord

abbrev NextWordData := ℝ≥0∞ × Bool × Word × Word × Stage × ℝ

def finiteWord (k : ℝ) (p : NextWordData) : Word :=
  if p.2.1 then N42_1WordReads.rewordC p.2.2.2.2.1 p.2.2.2.1 p.1.toNNReal
  else N42_1RootCode.root k p.2.2.2.1 p.2.2.2.2.2

private theorem flow_measurable : Measurable (fun p : NextWordData=>
    N42_1WordReads.rewordC p.2.2.2.2.1 p.2.2.2.1 p.1.toNNReal) := by
  let R : NextWordData → (Stage × ℝ≥0) × Word := fun p => ((p.2.2.2.2.1,p.1.toNNReal),p.2.2.2.1)
  have ht : Measurable (fun p : NextWordData => p.1) := measurable_fst
  have hturn : Measurable (fun p : NextWordData => p.2.2.2.1) := measurable_snd.snd.snd.fst
  have ha : Measurable (fun p : NextWordData => p.2.2.2.2.1) := measurable_snd.snd.snd.snd.fst
  have hR : Measurable R := (ha.prodMk (ENNReal.measurable_toNNReal.comp ht)).prodMk hturn
  exact N42_1WordReads.measurable_rewordC.comp hR

private theorem walk_measurable (k : ℝ) : Measurable (fun p : NextWordData=>
    N42_1RootCode.root k p.2.2.2.1 p.2.2.2.2.2) := by
  let R : NextWordData → Word × ℝ := fun p => (p.2.2.2.1,p.2.2.2.2.2)
  have hR : Measurable R := measurable_snd.snd.snd.fst.prodMk measurable_snd.snd.snd.snd.snd
  change Measurable ((fun q : Word × ℝ=>N42_1RootCode.root k q.1 q.2) ∘ R)
  exact (N42_1RootCode.measurable_root k).comp hR

set_option maxHeartbeats 1000000 in
theorem measurable_finiteWord (k : ℝ) : Measurable (finiteWord k) := by
  have hE : MeasurableSet {p : NextWordData | p.2.1=true} := measurable_snd.fst (measurableSet_singleton true)
  exact Measurable.ite hE flow_measurable (walk_measurable k)

end IGBlueprint.Lib.N42_1RestartWord

#print axioms IGBlueprint.Lib.N42_1RestartWord.measurable_finiteWord
