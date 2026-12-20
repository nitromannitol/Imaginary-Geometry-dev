import IGBlueprint.Lib.N4_5DriverRead
import InteractingSLE.Spec.Supplement.GW2BjImg
import InteractingSLE.Spec.Sec2.T2426Cert

/-! The remaining paths of a regular simple stage are measurable functions of its directed curve.
The force readouts use the geometric real images before the lifetime, and the same frozen
completion already used in the stage law. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_5StageRead

open IGBlueprint IGBlueprint.Lib.N2_3
open InteractingSLE.Certify2426 InteractingSLE.Theorem14.GW2Bh

/-- A Borel stage observation for each word, recovering the entire completed stage whenever
the directed path comes from a regular simple stage with transported marks. -/
theorem exists_stage_read (w : Word) :
    ∃ G : Curve → Stage, Measurable G ∧ ∀ a : Stage, Regular w a →
      N2_8.SimpleStage a → a.toDrive.transports w → G a.path = a := by
  obtain ⟨R, hR, hrec⟩ := N4_5DriverRead.exists_driver_read
  let p : Curve → Paths w := fun c => ((R c).1, (R c).2,
    (fun i t => -rightImgRead t (-w.xL i) (fun u => -(R c).2 u)),
    fun j t => rightImgRead t (w.xR j) (R c).2)
  have hm : Measurable p := by
    have hW : Measurable fun c => (R c).2 := measurable_snd.comp hR
    have hneg : Measurable fun c => fun u => -(R c).2 u :=
      measurable_pi_iff.2 fun u => ((measurable_pi_apply u).comp hW).neg
    exact (measurable_fst.comp hR).prodMk (hW.prodMk
      ((measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun t =>
        ((measurable_rightImgRead t (-w.xL i)).comp hneg).neg).prodMk
        (measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun t =>
          (measurable_rightImgRead t (w.xR j)).comp hW)))
  refine ⟨stageOfPaths w ∘ p, measurable_stageOfPaths.comp hm, ?_⟩
  intro a ha hs htr
  have e := hrec w a ha hs
  apply stageOfPaths_eq ha
  refine ⟨?_, ?_⟩
  · change (R a.path).1 = a.life
    rw [e]
  · intro t ht
    change (R a.path).2 t = a.W t ∧
      (∀ i, -rightImgRead t (-w.xL i) (fun u => -(R a.path).2 u) = a.toDrive.left w i t) ∧
      ∀ j, rightImgRead t (w.xR j) (R a.path).2 = a.toDrive.right w j t
    rw [e]
    refine ⟨rfl, ?_, ?_⟩
    · intro i
      obtain ⟨v, hv, hve⟩ := (htr t ht).1 i
      rw [hve ⟨zero_le, le_rfl⟩, (isLeftForceImage_iff.1 hv).2.2.2 t]
      change -rightImgRead t (-w.xL i) (fun u => -a.W u) = _
      rw [rightImgRead_eq _ (show ContinuousOn (fun u => -a.W u) (Iic t) from
        ha.1.1.neg.continuousOn)]
      congr 2
      funext s
      simp only [InteractingSLE.frozenDrive, Drive.stopW,
        Monotone.map_min (fun _ _ h => Real.toNNReal_mono h), Real.toNNReal_coe, min_comm]
    · intro j
      obtain ⟨v, hv, hve⟩ := (htr t ht).2 j
      rw [hve ⟨zero_le, le_rfl⟩, (isRightForceImage_iff.1 hv).2.2.2 t]
      rw [rightImgRead_eq _ ha.1.1.continuousOn]
      congr 1
      funext s
      simp only [InteractingSLE.frozenDrive, Drive.stopW,
        Monotone.map_min (fun _ _ h => Real.toNNReal_mono h), Real.toNNReal_coe, min_comm]

end IGBlueprint.Lib.N4_5StageRead
