import IGBlueprint.Lib.N4_1KernelEnd
import IGBlueprint.Lib.N2_2Meas
import IGBlueprint.Lib.N4_1StopFacts

/-! # Node 4.1, the stop kernel: what is known at the stop

For an evolution `(P, F, X, B)` and a finite stop `σ` of the usual augmentation of `F`, the
following are measurable for the σ-algebra stopped at `σ`: the stopped noise and the limit of the
predictable sums (`aesm_ilimF_ev`, up to null sets), the remaining Green form (`measurable_vcov_ev`),
and the stage stopped at `σ` (`measurable_stopped_stage`). The predictable sums of the statement
converge to that limit (`tendsto_predictableSum_ev`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N4_1Kernel

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Adapt
open IGBlueprint.Lib.N4_1Cut IGBlueprint.Lib.N4_1Hit IGBlueprint.Lib.N4_1
open IGBlueprint.Lib.N2_2Integrand (vcov runE goodSet contSet integrand filt noiseC drvW drvζ
  drvL drvR aesm_of_tendstoInMeasure aesm_fun_sum measurable_ite_lt stronglyMeasurable_runE_gen
  against_chordPoisson_eq)
open IGBlueprint.Lib.N4_1Diff (Ev goodSet_spec contSet_spec isIntegrand_coupling adaptedBefore_drv
  measurableSet_goodSet contOn_goodSet brown_filt ilimF ilimF_spec)
open InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ}

theorem stronglyAdapted_noise (hC : Ev q w P F X B) : StronglyAdapted (filt F P) (noiseC P B) := by
  have : IsProbabilityMeasure P := hC.1
  obtain ⟨hBm, hB0, -⟩ := contSet_spec hC
  exact (WholeField.martingale_noiseOn (brown_filt hC)
    (fun t N hN h0 => Ito.measurableSet_usualAugmentation_of_null hN h0 t) hBm hB0).1.stronglyAdapted

theorem measurable_stopped {β : Type*} [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β]
    [MeasurableSpace β] [BorelSpace β] {G : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → β}
    (hY : StronglyAdapted G Y) (hc : ∀ ω, Continuous fun t => Y t ω) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime G τ) (t : ℝ≥0) :
    Measurable[hτ.measurableSpace] (stoppedProcess Y τ t) := by
  have hτt := (isStoppingTime_const G t).min hτ
  have hfin : ∀ ω, min ((t : ℝ≥0) : WithTop ℝ≥0) (τ ω) ≠ ⊤ := fun ω =>
    ne_top_of_le_ne_top (WithTop.coe_ne_top) (min_le_left _ _)
  have h := measurable_stoppedValue (hY.isStronglyProgressive_of_continuous hc) hτt
  exact h.mono (hτt.measurableSpace_mono hτ fun ω => min_le_right _ _) le_rfl

/-- **The limit of the predictable sums is known at the stop**, up to null sets. -/
theorem aesm_ilimF_ev (hC : Ev q w P F X B) {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (filt F P) τ)
    (φ : HTest) : AEStronglyMeasurable[hτ.measurableSpace] (ilimF hC hτ φ) P := by
  refine aesm_of_tendstoInMeasure (fun n => ?_) (ilimF_spec hC hτ φ).2.2
  have hφm : Measurable (φ : ℂ → ℝ) := φ.continuous.measurable
  have hY : ∀ t, AEStronglyMeasurable[hτ.measurableSpace] (stoppedProcess (noiseC P B) τ t) P :=
    fun t => (measurable_stopped (stronglyAdapted_noise hC)
      (WholeField.continuous_noiseOn (contSet_spec hC).2.2) hτ t).stronglyMeasurable.aestronglyMeasurable
  have hcoef : ∀ i, StronglyMeasurable[filt F P (gridT n i)]
      fun ω => N2_2Avg.avgB n (integrand P X φ ω) i := fun i => by
    have e : (fun ω => N2_2Avg.avgB n (integrand P X φ ω) i) =
        fun ω => -N2_2Avg.avgB n (testPk (drvW X) (drvζ X) (goodSet P X) φ ω) i := by
      funext ω
      simp only [N2_2Avg.avgB, integrand, intervalIntegral.integral_neg, neg_div]
    rw [e]
    exact (stronglyMeasurable_avgB_testPk (contOn_goodSet hC) (adaptedBefore_drv hC)
      (measurableSet_goodSet hC) hφm n i).neg
  have e : predSum (stoppedProcess (noiseC P B) τ) (integrand P X φ) n = fun ω =>
      ∑ i ∈ Finset.range ((n + 1) ^ 2),
        (if ((gridT n i : ℝ≥0) : WithTop ℝ≥0) < (τ ω : WithTop ℝ≥0) then
          N2_2Avg.avgB n (integrand P X φ ω) i else 0) *
        (stoppedProcess (noiseC P B) τ (gridT n (i + 1)) ω -
          stoppedProcess (noiseC P B) τ (gridT n i) ω) := by
    funext ω
    simp only [predSum, elemSum, coef]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hlt : ((gridT n i : ℝ≥0) : WithTop ℝ≥0) < (τ ω : WithTop ℝ≥0)
    · rw [ite_eq_left hlt]
    · rw [ite_eq_right hlt, zero_mul]
      have hle : (τ ω : WithTop ℝ≥0) ≤ ((gridT n i : ℝ≥0) : WithTop ℝ≥0) := not_lt.1 hlt
      have hle' : (τ ω : WithTop ℝ≥0) ≤ ((gridT n (i + 1) : ℝ≥0) : WithTop ℝ≥0) :=
        hle.trans (WithTop.coe_le_coe.2 (gridT_mono n (Nat.le_succ i)))
      rw [stoppedProcess_eq_of_ge hle, stoppedProcess_eq_of_ge hle', sub_self, mul_zero]
  rw [e]
  refine aesm_fun_sum _ fun i _ => ?_
  refine AEStronglyMeasurable.mul ?_ ((hY _).sub (hY _))
  have h1 := (measurable_ite_lt hτ (hcoef i).measurable).stronglyMeasurable.aestronglyMeasurable (μ := P)
  convert h1 using 3

/-- **The remaining Green form is known at the stop.** -/
theorem measurable_vcov_ev (hC : Ev q w P F X B) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime (filt F P) fun ω => ((σ ω : ℝ≥0) : ℝ≥0∞)) (φ ψ : HTest) :
    Measurable[hσ.measurableSpace] (vcov P X (fun ω => ((σ ω : ℝ≥0) : ℝ≥0∞)) φ ψ) := by
  have hadp : StronglyAdapted (filt F P) (runE P X φ ψ) := by
    intro t
    have hgen := stronglyMeasurable_runE_gen (contOn_goodSet hC) (adaptedBefore_drv hC)
      (measurableSet_goodSet hC) φ ψ t
    have e : runE P X φ ψ t = fun ω => ∫ u in Ioc 0 (t : ℝ),
        testPk (drvW X) (drvζ X) (goodSet P X) φ ω u *
          testPk (drvW X) (drvζ X) (goodSet P X) ψ ω u := by
      funext ω
      simp only [runE, integrand, neg_mul_neg]
    rw [e]
    exact hgen
  have hm := measurable_stoppedValue
    (hadp.isStronglyProgressive_of_continuous (continuous_runE_ev hC φ ψ)) hσ
  have e : vcov P X (fun ω => ((σ ω : ℝ≥0) : ℝ≥0∞)) φ ψ = fun ω =>
      greenCov (points hWin) φ ψ -
        stoppedValue (runE P X φ ψ) (fun ω => ((σ ω : ℝ≥0) : ℝ≥0∞)) ω := by
    funext ω
    rw [vcov_coe]
    rfl
  rw [e]
  exact hm.const_sub _

/-- **The predictable sums of the statement converge** at every stop. -/
theorem tendsto_predictableSum_ev (hC : Ev q w P F X B) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (filt F P) τ) (φ : HTest) :
    TendstoInMeasure P (predictableSum (fun ω t => against (chordPoisson (X ω).toDrive t) φ) B τ)
      atTop (ilimF hC hτ φ) := by
  refine (ilimF_spec hC hτ φ).2.2.congr_left fun n => ?_
  obtain ⟨-, hG0, -⟩ := goodSet_spec hC
  have hB0 := (contSet_spec hC).2.1
  have hgood : ∀ᵐ ω ∂P, ω ∈ goodSet P X ∩ contSet P B := by
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) (measure_union_null hG0 hB0)
    simp only [mem_ofPred_eq, mem_inter_iff, not_and_or] at hω
    exact hω
  filter_upwards [hgood] with ω hω
  rw [predictableSum_eq_predSum _ B (contSet P B) τ n hω.2]
  simp only [predSum, elemSum, coef]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  unfold N2_2Avg.avgB
  congr 1
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => ?_)
  have hle : N2_2Avg.grid n (i - 1) ≤ N2_2Avg.grid n i := by
    unfold N2_2Avg.grid
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le i 1)
      (inv_nonneg.2 (by positivity))
  rw [uIoc_of_le hle] at hu
  have hu0 : 0 ≤ u := (N2_2Avg.grid_nonneg n (i - 1)).trans hu.1.le
  simp only [integrand, against_chordPoisson_eq X (goodSet P X) hω.1 hu0]

/-- **The stage stopped at `σ` is known at the stop** (for the continuous version of the trace). -/
theorem measurable_stopped_stage (hC : Ev q w P F X B) (hXm : Measurable X)
    (hreg : ∀ᵐ ω ∂P, (X ω).generated) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime (filt F P) fun ω => ((σ ω : ℝ≥0) : ℝ≥0∞)) :
    Measurable[hσ.measurableSpace] fun ω =>
      stopSt (stopF (fun t => etaC X t ω) (σ ω)) (σ ω) := by
  have r : RecordedDrive w X := IsIntegratedSLEEvolution.isMeasurableKilledDriving hC.2.1.1
  have hR : Regular X P := by
    filter_upwards [hC.2.1.1.2.2.2.2, hreg] with ω hp hg
    exact ⟨hp.2.2.2.1, hp.1, hg⟩
  have hle := Ito.drivingFiltration_le_usualAugmentation hC.2.1.1 r
  have hadp : StronglyAdapted (filt F P) (etaC X) := fun t =>
    ((adapted_etaC r hXm hR t).mono (hle t) le_rfl).stronglyMeasurable
  have hσm : Measurable[hσ.measurableSpace] σ := by
    have h1 := hσ.measurable.untopA
    exact h1
  refine measurable_stopSt (mΩ := hσ.measurableSpace) hσm (fun s => ?_) (continuous_etaC X)
  have h1 := measurable_stopped hadp (continuous_etaC X) hσ s
  convert h1 using 1
  funext ω
  show etaC X (min (σ ω) s) ω = etaC X (min ((s : ℝ≥0) : WithTop ℝ≥0) ((σ ω : ℝ≥0) : WithTop ℝ≥0)).untopA ω
  rw [← WithTop.coe_min, min_comm]
  rfl

end IGBlueprint.Lib.N4_1Kernel
