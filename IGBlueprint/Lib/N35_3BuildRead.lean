import IGBlueprint.Targets
import IGBlueprint.Lib.N21_2NormalizeRestart

/-!
# Node 35.3: the common reader for every constant

* `buildRead35`: a common reader of the radial path for the constant zero gives a common
  reader for all constants, by subtracting the constant from the field.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N35_3

theorem buildRead35 (K : ℝ) (G : CircleWord × DiskField → Radial) (hm : Measurable G)
    (hb : ∀ a : CircleWord, a.legal → DiskVersion K 0 0 a (fun h => G (a,h)))
    (hl : ∀ C (a : CircleWord), a.legal →
      (diskK K 0 C a).map (fun x : DiskPair => (x.1, shift x.2 (-C))) =
        diskK K 0 0 a) :
    ∃ F : (ℝ × CircleWord) × DiskField → Radial, Measurable F ∧
      ∀ C (a : CircleWord), a.legal → DiskVersion K 0 C a (fun h => F ((C,a),h)) := by
  have hs : Measurable fun p : (ℝ × CircleWord) × DiskField => shift p.2 (-p.1.1) :=
    N21_2.measurable_shift_eval.comp (measurable_fst.fst.neg.prodMk measurable_snd)
  have hF : Measurable fun p : (ℝ × CircleWord) × DiskField =>
      G (p.1.2, shift p.2 (-p.1.1)) := hm.comp (measurable_fst.snd.prodMk hs)
  refine ⟨_, hF, fun C a ha => ⟨hF.comp (measurable_const.prodMk measurable_id), ?_⟩⟩
  have h1 := (hb a ha).2
  rw [← hl C a ha] at h1
  have h2 : Measurable fun x : DiskPair => (x.1, shift x.2 (-C)) :=
    measurable_fst.prodMk (N21_2.measurable_shift_eval.comp
      (measurable_const.prodMk measurable_snd))
  exact ae_of_ae_map h2.aemeasurable h1

end IGBlueprint.Lib.N35_3
