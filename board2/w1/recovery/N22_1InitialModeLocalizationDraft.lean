import IGBlueprint.Lib.N22_1KernelCovariance
import IGBlueprint.Lib.N22_1InitialRecordRestriction
import IGBlueprint.Lib.N22_1TraceAdmissible
import IGBlueprint.Lib.N22_1CapacityLower

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory BigOperators
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3

/-- All initial means and covariances of a fixed finite family are
bounded on an exhausting sequence of Borel initial-record events. -/
theorem initial_mode_localization {Ω H ι : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [Finite ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω→H} (hA : Measurable A) {K : Kernel H PlaneField} [IsMarkovKernel K]
    {M : H→PlaneField} (hM : Measurable M) (φ : ι→PlaneTest) :
    ∃ E : ℕ→Set H,(∀ n,MeasurableSet (E n)) ∧ (⋃ n,E n)=univ ∧
      ∀ n,∀ᵐ x∂P.restrict (A ⁻¹' E n),∀ i j,
        |M (A x) (φ i)|≤(n:ℝ) ∧ |kernelEvalCov K M (φ i) (φ j) (A x)|≤(n:ℝ) := by
  letI := Fintype.ofFinite ι
  let E (n : ℕ) : Set H := {z | ∀ i j,|M z (φ i)|≤(n:ℝ) ∧ |kernelEvalCov K M (φ i) (φ j) z|≤(n:ℝ)}
  have hE (n : ℕ) : MeasurableSet (E n) := by
    simp only [E,setOf_forall,setOf_and]
    exact MeasurableSet.iInter fun i=>MeasurableSet.iInter fun j=>
      (measurableSet_le ((measurable_distOn_apply (φ i)).comp hM).abs measurable_const).inter
        (measurableSet_le (measurable_kernelEvalCov K hM (φ i) (φ j)).abs measurable_const)
  refine ⟨E,hE,?_,?_⟩
  · apply eq_univ_of_forall
    intro z
    let v (i j : ι) := max |M z (φ i)| |kernelEvalCov K M (φ i) (φ j) z|
    let N := ∑ i,∑ j,v i j
    obtain ⟨n,hn⟩ := exists_nat_gt N
    apply mem_iUnion.2 ⟨n,?_⟩
    intro i j
    have hv : v i j≤N := by
      have ha (k l : ι) : 0≤v k l := le_trans (abs_nonneg _) (le_max_left _ _)
      exact (Finset.single_le_sum (f:=v i) (fun k _=>ha i k) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f:=fun k=>∑ l,v k l) (fun k _=>Finset.sum_nonneg fun l _=>ha k l) (Finset.mem_univ i))
    exact ⟨(le_max_left _ _).trans (hv.trans hn.le),(le_max_right _ _).trans (hv.trans hn.le)⟩
  · intro n
    exact (ae_restrict_mem (hA (hE n))).mono fun x hx=>hx

end IGBlueprint.Lib.N22_1
