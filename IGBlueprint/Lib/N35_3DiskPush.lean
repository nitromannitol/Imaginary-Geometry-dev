import IGBlueprint.Targets
import IGBlueprint.Lib.N21_1DiskKernelsAll

/-!
# Node 35.3: the radial pair read from the disk field

* `diskK_snd`: the field marginal of the absolute radial coupling of an ordered word.
* `diskPush35`: a version of the disk graph, applied to a field with the disk law, gives the pair.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

theorem diskK_snd {q : ℝ} (hq : 0 < q) (b C : ℝ) {a : CircleWord} (ha : a.ordered) :
    (diskK q b C a).map Prod.snd = gffLaw dWin (a.harmonic q C) :=
  ((Classical.epsilon_spec (p := DiskKernels q b C)
    (N21_1Pair.exists_diskKernels_all q b C hq)).2 a ha).1.2

theorem diskPush35 (K : ℝ) (hK : 0 < K) (a : CircleWord) (ha : a.legal)
    (C : ℝ) (F : DiskField → Radial) (hv : DiskVersion K 0 C a F)
    (P : Measure HField) (g : HField → DiskField)
    (hg : HasLawOn P g (gffLaw dWin (a.harmonic K C))) :
    HasLawOn P (fun h => (F (g h),g h)) (diskK K 0 C a) := by
  have hm : Measurable (fun x : DiskField => (F x, x)) := hv.1.prodMk measurable_id
  refine ⟨hm.comp_aemeasurable hg.1, ?_⟩
  change P.map ((fun x : DiskField => (F x, x)) ∘ g) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hg.1, hg.2,
    ← diskK_snd hK 0 C ha.1, Measure.map_map hm measurable_snd]
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  filter_upwards [hv.2] with x hx
  exact Prod.ext hx rfl

end IGBlueprint.Lib.N35_3
