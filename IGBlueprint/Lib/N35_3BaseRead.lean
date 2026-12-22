import IGBlueprint.Targets
import IGBlueprint.Lib.N2_3Graph
import IGBlueprint.Lib.N21_1PairCode
import IGBlueprint.Lib.N24_2_Identify
import IGBlueprint.Lib.N24_2_Restart
import IGBlueprint.Lib.N24_2_StopObs

/-!
# Node 35.3: a common reader for the constant zero

* `baseRead35`: one Borel map reads the radial path from the circle word and the field, for
  every legal circle word.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N35_3

theorem baseRead35 (K : ℝ) (hK : 0 < K) :
    ∃ G : CircleWord × DiskField → Radial, Measurable G ∧
      ∀ a : CircleWord, a.legal → DiskVersion K 0 0 a (fun h => G (a,h)) := by
  have hD : DiskKernels K 0 0 (diskK K 0 0) :=
    Classical.epsilon_spec (N21_1Pair.exists_diskKernels_all K 0 0 hK)
  have hP : ProbKernelOn {a : CircleWord | a.legal} (diskK K 0 0) := by
    obtain ⟨⟨L, hL, he⟩, hp⟩ := hD.1
    exact ⟨⟨L, hL, fun a ha => he ha.1⟩, fun a ha => hp a ha.1⟩
  have hs {a : CircleWord} (ha : a.legal) : DiskSurvival K 0 0 a (diskK K 0 0 a) :=
    N24_1.diskSurvival_of_diskKernels hK hD ha
  obtain ⟨G, hG, hGe⟩ := N2_3Graph.exists_uniform_graph_decode (Θ := CircleWord)
    (R := DiskPair) (Y := DiskField) (Z := Radial) (C := N21_1Pair.RadialCode)
    (F := fun _ x => x.2) (G := fun _ x => x.1) hP (measurable_snd.comp measurable_snd)
    (c := N21_1Pair.encodeRadial) N21_1Pair.measurable_encodeRadial
    (N21_1Pair.measurable_encodeRadial.comp (measurable_fst.comp measurable_snd))
    (d := fun p => N21_1Pair.decodeRadial p.2)
    (N21_1Pair.measurable_decodeRadial.comp measurable_snd) (fun a ha => by
      have h1 := N24_2.ae_radial_cont (μ := 0/Real.sqrt K) hK ha
      rw [← (hs ha).2.1.1] at h1
      exact (ae_of_ae_map measurable_fst.aemeasurable h1).mono fun x hx =>
        N21_1Pair.decodeRadial_encode hx)
  exact ⟨G, hG, fun a ha => ⟨hG.comp (measurable_const.prodMk measurable_id),
    hGe a ha (N24_2.identify hK ha (hs ha) (hs ha) (N24_2.restart hK ha (hs ha))
      (N24_2.restart hK ha (hs ha))).1⟩⟩

end IGBlueprint.Lib.N35_3
