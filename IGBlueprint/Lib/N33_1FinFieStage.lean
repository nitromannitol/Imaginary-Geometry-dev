import IGBlueprint.Lib.N4_5StageRead
import IGBlueprint.Lib.N14_3Recovery
import IGBlueprint.Lib.StrongMarkovGood
import IGBlueprint.Lib.N25_1FinCom

/-!
# Node 33.1, the field of a filling chord: the curve determines the complete stage

`rebuild w W`: the complete stage of the word `w` with driver `W`. `rebuild_eq`: a regular complete stage is rebuilt from its
driver. `read_back`: a field which is a function of a complete stage, which in turn is a function of the field, is a
measurable function of the directed curve (the curve map is injective on a Borel set of fields). `drive_le`: the driving
filtration is known from the stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N33_1FinFie

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N2_3 (Paths Regular stageOfPaths stageOfPaths_eq measurable_stageOfPaths)
open IGBlueprint.Lib.StrongMarkov (goodM goodM_sub measurableSet_goodM)
open IGBlueprint.Lib.PathMeasurable (raw)
open IGBlueprint.Lib.N25_1Fin (Com le_com)
open InteractingSLE.Certify2426 InteractingSLE.Theorem14.GW2Bh

/-- The complete stage of a word with a given driver. -/
def rebuild (w : Word) (W : ℝ≥0 → ℝ) : Stage :=
  stageOfPaths w (⊤, W, (fun i t => -rightImgRead t (-w.xL i) (fun u => -W u)), fun j t => rightImgRead t (w.xR j) W)

theorem measurable_rebuild (w : Word) : Measurable (rebuild w) := by
  have hneg : Measurable fun W : ℝ≥0 → ℝ => fun u => -W u :=
    measurable_pi_iff.2 fun u => (measurable_pi_apply u).neg
  have hm : Measurable fun W : ℝ≥0 → ℝ => ((⊤, W, (fun i t => -rightImgRead t (-w.xL i) (fun u => -W u)),
      fun j t => rightImgRead t (w.xR j) W) : Paths w) :=
    measurable_const.prodMk (measurable_id.prodMk
      ((measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun t =>
        ((measurable_rightImgRead t (-w.xL i)).comp hneg).neg).prodMk
        (measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun t => measurable_rightImgRead t (w.xR j))))
  exact measurable_stageOfPaths.comp hm

/-- **A regular complete stage is rebuilt from its driver.** -/
theorem rebuild_eq {w : Word} {a : Stage} (ha : Regular w a) (hl : a.life = ⊤) (htr : a.toDrive.transports w) :
    rebuild w a.W = a := by
  refine stageOfPaths_eq ha ⟨hl.symm, fun t ht => ⟨rfl, fun i => ?_, fun j => ?_⟩⟩
  · obtain ⟨v, hv, hve⟩ := (htr t ht).1 i
    rw [hve ⟨zero_le, le_rfl⟩, (isLeftForceImage_iff.1 hv).2.2.2 t]
    change -rightImgRead t (-w.xL i) (fun u => -a.W u) = _
    rw [rightImgRead_eq _ (show ContinuousOn (fun u => -a.W u) (Iic t) from ha.1.1.neg.continuousOn)]
    congr 2
    funext s
    simp only [InteractingSLE.frozenDrive, Drive.stopW,
      Monotone.map_min (fun _ _ h => Real.toNNReal_mono h), Real.toNNReal_coe, min_comm]
  · obtain ⟨v, hv, hve⟩ := (htr t ht).2 j
    rw [hve ⟨zero_le, le_rfl⟩, (isRightForceImage_iff.1 hv).2.2.2 t]
    change rightImgRead t (w.xR j) a.W = _
    rw [rightImgRead_eq _ ha.1.1.continuousOn]
    congr 1
    funext s
    simp only [InteractingSLE.frozenDrive, Drive.stopW,
      Monotone.map_min (fun _ _ h => Real.toNNReal_mono h), Real.toNNReal_coe, min_comm]

/-- **The field is read back from the curve.** -/
theorem read_back (w : Word) {G : HField → Stage} (hG : Measurable G) {g : Stage → HField} (hg : Measurable g) :
    ∃ f : Curve → HField, Measurable f ∧ ∀ k, G k ∈ goodM → g (rebuild w (G k).W) = k →
      f (Curve.ofRaw (raw (G k))) = k := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  let T : HField → Curve := fun k => Curve.ofRaw (raw (G k))
  have hT : Measurable T := PathMeasurable.measurable_path'.comp hG
  have hWm : Measurable fun a : Stage => a.W := measurable_pi_iff.2 N37_3Stage.measurable_W_at
  let S : Set HField := {k | G k ∈ goodM ∧ g (rebuild w (G k).W) = k}
  have hS : MeasurableSet S := (hG measurableSet_goodM).inter
    (measurableSet_eq_fun (hg.comp ((measurable_rebuild w).comp (hWm.comp hG))) measurable_id)
  have hi : InjOn T S := by
    rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ h
    obtain ⟨a1, a2, a3, a4⟩ := goodM_sub ha
    obtain ⟨b1, b2, b3, b4⟩ := goodM_sub hb
    have hp : (G a).path = (G b).path := by
      rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated a1),
        PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated b1)]
      exact h
    have hW := N14_3.driver_eq_of_path_eq a1 b1 a2 b2 a3.1 b3.1 a4 b4 hp
    rw [← ha', ← hb', hW]
  have hE : MeasurableEmbedding fun k : S => T k := by
    refine ⟨injOn_iff_injective.1 hi, hT.comp measurable_subtype_coe, fun s hs => ?_⟩
    have hsm : MeasurableSet (((↑) : S → HField) '' s) :=
      (MeasurableEmbedding.subtype_coe hS).measurableSet_image.2 hs
    have h2 := hsm.image_of_measurable_injOn hT (hi.mono (Subtype.coe_image_subset _ _))
    rwa [← image_comp] at h2
  obtain ⟨f, hf, he⟩ := hE.exists_measurable_extend (g := ((↑) : S → HField)) measurable_subtype_coe
    (fun _ => ⟨0⟩)
  exact ⟨f, hf, fun k h1 h2 => congrFun he ⟨k, h1, h2⟩⟩

/-- **The driving filtration is known from the stage.** -/
theorem drive_le {Ω : Type} [mΩ : MeasurableSpace Ω] {w : Word} {P : Measure Ω} {X : Ω → Stage}
    (r : RecordedDrive w X) (t : ℝ≥0) : driveInfo P w X r t ≤ Com (observed X) P := by
  have hn : InteractingSLE.Ito.nullSets P ≤ Com (observed X) P := by
    refine MeasurableSpace.generateFrom_le fun N hN => ?_
    exact N25_1Fin.measurableSet_of_null (measure_eq_zero_iff_ae_notMem.1 hN.2)
  have hbase (t : ℝ≥0) : InteractingSLE.killedDrivingFiltration r t ≤ Com (observed X) P := by
    refine le_trans ?_ le_com
    change InteractingSLE.killedDrivingSigma _ _ _ _ t ≤ observed X
    refine MeasurableSpace.generateFrom_le fun _ ⟨s, _, E, hE, he⟩ => ?_
    have hobs := @N2_3.isMeasurableKilledDriving_of w Ω (observed X) (Stage.toDrive ∘ X)
      (N2_3.measurable_toDrive.comp (comap_measurable X))
    exact he ▸ hobs s E hE
  unfold driveInfo InteractingSLE.drivingFiltration
  refine (InteractingSLE.Restart.DomainMarkov.usualAugmentation_le_nullAugmented
    (P := P) (InteractingSLE.killedDrivingFiltration r) (show t < t + 1 by simp)).trans ?_
  rw [InteractingSLE.Ito.nullAugmented_apply]
  exact sup_le (hbase _) hn

end IGBlueprint.Lib.N33_1FinFie
