import IGBlueprint.Lib.N21_1DiskRestartTestCode
import IGBlueprint.Lib.N21_1PairRecordCode
import IGBlueprint.Lib.N21_1DiskRestartTestBound

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair
open InteractingSLE.Sec2.Restart

/-- The actual old ambient push of a new test is pointwise measurable at
the live record stop, for every continuous radial path. -/
theorem exists_diskRestart_randomTest {Ω : Type} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Radial} {T : Ω → ℝ≥0}
    (hT : IsStoppingTime F (fun ω => (T ω:WithTop ℝ≥0)))
    (had : Adapted F (fun t ω => (X ω).past t))
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (a : CircleWord) (q b C : ℝ) (φ : DiskTest) :
    ∃ ψ : Ω → DiskTest,(∀ z,Measurable[hT.measurableSpace] (fun ω => ψ ω z)) ∧
      ∀ ω,tsupport (ψ ω)⊆(X ω).dom (T ω) ∧
      (∀ h : DiskField,(X ω).rechart (a.strength q) (chi q) b (T ω) h φ=h (ψ ω)+against (diskRechartShift (X ω) a q b (T ω)) φ) ∧
      (∀ t : ℝ≥0,against ((X ω).poisson (T ω+t)) (ψ ω)=against (((X ω).rest (T ω)).poisson t) φ) ∧
      against ((X ω).survivorMean a q b C (T ω)) (ψ ω)+against (diskRechartShift (X ω) a q b (T ω)) φ=against (((X ω).atCut a (T ω)).harmonic q C) φ ∧
      greenCov ((X ω).dom (T ω)) (ψ ω) (ψ ω)=greenCov D φ φ := by
  obtain ⟨R,hRm,hR⟩ := exists_diskRechartTestCode_both φ
  choose ψ hψ₁ hψ₂ hS hF hP hM hCov using fun ω => hR (hc ω).1 a q b C (T ω)
  have hH := measurable_record_atStop hT had hc a
  rw [restartFiltration_zero] at hH
  have hC := measurable_recordCode.comp hH
  have hRead : Measurable[hT.measurableSpace] fun ω => ((encodePast (X ω) (T ω)).1,T ω) := hC.snd.fst.prodMk hC.fst
  refine ⟨ψ,?_,fun ω => ⟨hS ω,hF ω,hP ω,hM ω,hCov ω⟩⟩
  intro z
  have he : (fun ω => ψ ω z)=fun ω => R ((encodePast (X ω) (T ω)).1,T ω) z := funext fun ω => (hψ₂ ω z).symm
  rw [he]
  exact (hRm z).comp hRead

/-- Pairing a Borel field against a pointwise Borel smooth test family is
Borel, through countable approximations in the actual test topology. -/
theorem measurable_diskRandomPairing {Ω : Type} [MeasurableSpace Ω] {H : Ω → DiskField} (hH : Measurable H)
    {ψ : Ω → DiskTest} (hψ : ∀ z,Measurable fun ω => ψ ω z) : Measurable fun ω => H ω (ψ ω) := by
  obtain ⟨A,hA,hlim⟩ := exists_diskTest_approx hψ
  apply measurable_of_tendsto_metrizable (f := fun n ω => H ω (LQGMetric.distGen dWin (A n ω)))
  · intro n
    have hm : Measurable fun p : (ℕ×ℕ)×Ω => H p.2 (LQGMetric.distGen dWin p.1) :=
      measurable_from_prod_countable_right fun i => (LQGMetric.measurable_distOn_apply (LQGMetric.distGen dWin i)).comp hH
    exact hm.comp ((hA n).prodMk measurable_id)
  · rw [tendsto_pi_nhds]
    exact fun ω => ((H ω).continuous.tendsto (ψ ω)).comp (hlim ω (ψ ω) fun _ => rfl)

end IGBlueprint.Lib.N21_1Pair
