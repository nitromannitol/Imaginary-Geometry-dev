import IGBlueprint.Lib.N4_1AmbientMeanClock

/-! In the actual chart construction the original Brownian is tilted
before the image clock is sampled. The stopped old innovation has the
negative drift correction under that tilted probability. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito
variable {Ω : Type} [MeasurableSpace Ω] {P Q : Measure Ω}
  [IsFiniteMeasure P] [IsFiniteMeasure Q]
  {X Y D : ℝ≥0 → Ω → ℝ}

theorem ambient_mean_difference_tilt_old
    (hQP : Q ≪ P) {p q b : Ω → ℝ → ℝ}
    (hp : ∀ ω, MemLp (p ω) 2 (volume.restrict (Ioi 0)))
    (hq : ∀ ω, MemLp (q ω) 2 (volume.restrict (Ioi 0)))
    {m₁ m₂ : ℝ} {M N J V I : Ω → ℝ}
    (hOld : TendstoInMeasure P (predSum (fun t ω => X t ω+D t ω) p) atTop (fun ω => m₁-M ω))
    (hNew : TendstoInMeasure Q (predSum Y b) atTop (fun ω => m₂-N ω))
    (hClock : TendstoInMeasure Q (predSum X q) atTop J)
    (hImage : TendstoInMeasure Q (predSum Y b) atTop J)
    (hDrift : TendstoInMeasure Q (predSum D p) atTop V)
    (hCorrected : TendstoInMeasure Q (predSum X (fun ω u => p ω u-q ω u)) atTop I)
    (hOldm : ∀ n, AEStronglyMeasurable (predSum (fun t ω => X t ω+D t ω) p n) P)
    (hDriftm : ∀ n, AEStronglyMeasurable (predSum D p n) Q)
    (hClockm : ∀ n, AEStronglyMeasurable (predSum X q n) Q) :
    (fun ω => N ω-M ω) =ᵐ[Q] fun ω => m₂-m₁+I ω+V ω := by
  have hOld' := ambient_tendstoInMeasure_of_ac hQP hOldm hOld
  have hOldPure := N21_1Pair.restart_tendstoInMeasure_sub
    (fun n => (hOldm n).mono_ac hQP) hDriftm hOld' hDrift
  have hP : TendstoInMeasure Q (predSum X p) atTop (fun ω => m₁-M ω-V ω) := by
    refine hOldPure.congr_left fun n => ae_of_all _ fun ω => ?_
    change predSum (fun t ω => X t ω+D t ω) p n ω-predSum D p n ω = predSum X p n ω
    rw [ambient_predSum_driver_add,add_sub_cancel_right]
  have hPm (n : ℕ) : AEStronglyMeasurable (predSum X p n) Q := by
    convert ((hOldm n).mono_ac hQP).sub (hDriftm n) using 1
    funext ω
    rw [Pi.sub_apply,ambient_predSum_driver_add,add_sub_cancel_right]
  have hI := N21_1Pair.restart_tendstoInMeasure_sub hPm hClockm hP hClock
  have hI' : TendstoInMeasure Q (predSum X (fun ω u => p ω u-q ω u)) atTop
      (fun ω => m₁-M ω-V ω-J ω) := by
    refine hI.congr_left fun n => ae_of_all _ fun ω => ?_
    exact (ambient_predSum_coefficient_sub p q hp hq n ω).symm
  have hi := tendstoInMeasure_ae_unique hCorrected hI'
  have hj := tendstoInMeasure_ae_unique hImage hNew
  filter_upwards [hi,hj] with ω hi hj
  rw [hi,hj]
  ring

end IGBlueprint.Lib.N4_1
