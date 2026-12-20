import IGBlueprint.Lib.N4_1AmbientMean
import IGBlueprint.Lib.N4_1AmbientDriftRead

/-! The actual pair of stopped predictable field reads are subtracted
on the original capacity clock. The finite variation image correction
is retained with its correct sign. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Avg
variable {Ω : Type} [MeasurableSpace Ω] {P Q : Measure Ω}
  [IsFiniteMeasure P] [IsFiniteMeasure Q]
  {X Y D : ℝ≥0 → Ω → ℝ}

/-- The exact blueprint block-average sum is additive in the
innovation increments. -/
theorem ambient_predSum_driver_add (p : Ω → ℝ → ℝ) (n : ℕ) (ω : Ω) :
    predSum (fun t ω => Y t ω+D t ω) p n ω =
      predSum Y p n ω+predSum D p n ω := by
  unfold predSum elemSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- The exact block-average sums subtract the two tested Poisson
coefficients on the same old-clock partition. -/
theorem ambient_predSum_coefficient_sub (p q : Ω → ℝ → ℝ)
    (hp : ∀ ω, MemLp (p ω) 2 (volume.restrict (Ioi 0)))
    (hq : ∀ ω, MemLp (q ω) 2 (volume.restrict (Ioi 0)))
    (n : ℕ) (ω : Ω) :
    predSum X (fun ω u => p ω u-q ω u) n ω =
      predSum X p n ω-predSum X q n ω := by
  unfold predSum elemSum coef
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hle := grid_mono n (Nat.sub_le i 1)
  have hpi := intervalIntegrable_of_memLp (hp ω) (grid_nonneg n _) hle
  have hqi := intervalIntegrable_of_memLp (hq ω) (grid_nonneg n _) hle
  unfold avgB
  rw [intervalIntegral.integral_sub hpi hqi,sub_div]
  ring

/-- The actual mean difference on the common record equals the initial
difference plus the bounded corrected old-clock innovation integral
minus the image finite-variation read. All convergence is in the
original path measure; only the image law initially uses the tilted one. -/
theorem ambient_mean_difference_clock
    (hPQ : P ≪ Q) {p q b : Ω → ℝ → ℝ}
    (hp : ∀ ω, MemLp (p ω) 2 (volume.restrict (Ioi 0)))
    (hq : ∀ ω, MemLp (q ω) 2 (volume.restrict (Ioi 0)))
    {m₁ m₂ : ℝ} {M N J V I : Ω → ℝ}
    (hOld : TendstoInMeasure P (predSum X p) atTop (fun ω => m₁-M ω))
    (hNew : TendstoInMeasure Q (predSum (fun t ω => Y t ω+D t ω) b) atTop (fun ω => m₂-N ω))
    (hClock : TendstoInMeasure P (predSum X q) atTop J)
    (hImage : TendstoInMeasure P (predSum Y b) atTop J)
    (hDrift : TendstoInMeasure P (predSum D b) atTop V)
    (hCorrected : TendstoInMeasure P (predSum X (fun ω u => p ω u-q ω u)) atTop I)
    (hOldm : ∀ n, AEStronglyMeasurable (predSum X p n) P)
    (hNewm : ∀ n, AEStronglyMeasurable (predSum (fun t ω => Y t ω+D t ω) b n) Q)
    (hClockm : ∀ n, AEStronglyMeasurable (predSum X q n) P)
    (hImagem : ∀ n, AEStronglyMeasurable (predSum Y b n) P) :
    (fun ω => N ω-M ω) =ᵐ[P] fun ω => m₂-m₁+I ω-V ω := by
  have hNew' := ambient_tendstoInMeasure_of_ac hPQ hNewm hNew
  have hV := N21_1Pair.restart_tendstoInMeasure_sub
    (fun n => (hNewm n).mono_ac hPQ) hImagem hNew' hImage
  have hV' : TendstoInMeasure P (predSum D b) atTop (fun ω => m₂-N ω-J ω) := by
    refine hV.congr_left fun n => ae_of_all _ fun ω => ?_
    change predSum (fun t ω => Y t ω+D t ω) b n ω-predSum Y b n ω = predSum D b n ω
    rw [ambient_predSum_driver_add,add_sub_cancel_left]
  have hv := tendstoInMeasure_ae_unique hDrift hV'
  have hI := N21_1Pair.restart_tendstoInMeasure_sub hOldm hClockm hOld hClock
  have hI' : TendstoInMeasure P (predSum X (fun ω u => p ω u-q ω u)) atTop
      (fun ω => m₁-M ω-J ω) := by
    refine hI.congr_left fun n => ae_of_all _ fun ω => ?_
    exact (ambient_predSum_coefficient_sub p q hp hq n ω).symm
  have hi := tendstoInMeasure_ae_unique hCorrected hI'
  filter_upwards [hv,hi] with ω h1 h2
  rw [h1,h2]
  ring

end IGBlueprint.Lib.N4_1
