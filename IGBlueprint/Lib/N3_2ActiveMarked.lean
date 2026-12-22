import IGBlueprint.Lib.N3_2ActiveComponent
import IGBlueprint.Lib.N3_2PhysicalMarkedKernel
import InteractingSLE.Spec.Supplement.SB2DrvLineSet

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE QuantumZipper LocalSets WholeField LQGMetric Coupling
open InteractingSLE.Theorem14.SB.Lv
open InteractingSLE.Restart.DomainMarkov

/-- The physical active-domain complement is a larger marked local
set than the complete holder and stopped neighbor trace. This is the
locality input for the relative optional hull coupling. It uses exact
chart-image avoidance events, including the additional filled pockets. -/
theorem activeChart_marked_of_union {Ω : Type} {ℋ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω→HField} {A : Ω→Set ℂ}
    (hA : IsHistoryAvoidanceLocal ℋ A f P)
    {c : Ω→Chart} (hc : ∀ ω,(c ω).IsConformal)
    (hdom : ∀ z,MeasurableSet[ℋ] {ω|z∈(c ω).dom})
    (hfwd : ∀ z,Measurable[ℋ] ({ω|z∈(c ω).dom}.indicator fun ω=>(c ω).1 z))
    (hCm : ∀ (z : ℂ) (ε : ℝ),MeasurableSet[ℋ] {ω|closedBall z ε⊆(c ω).dom})
    {K : Ω→Set ℂ} {S : Set Ω} (hS : MeasurableSet[ℋ] S)
    (hKo : ∀ ω∈S,IsOpen (QuantumZipper.H\K ω))
    (hAvoid : ∀ Fb : Finset (ℚ×ℚ×ℚ),MeasurableSet[ℋ]
      (S∩{ω|Disjoint (ballsK Fb) (K ω)}))
    (hCover : ∀ᵐ ω∂P,ω∈S→(c ω).2.1 '' (QuantumZipper.H\K ω)⊆QuantumZipper.H\A ω) :
    ∃ B : Ω→Set ℂ,Measurable[ℋ,hittingSigma] B ∧
      (∀ ω,B ω⊆QuantumZipper.H ∧ IsOpen (QuantumZipper.H\B ω)) ∧
      IsHistoryAvoidanceLocal ℋ B f P ∧
      ∀ ω∈S,QuantumZipper.H\B ω=(c ω).2.1 '' (QuantumZipper.H\K ω) := by
  classical
  let B : Ω→Set ℂ := fun ω=>if ω∈S then
    QuantumZipper.H\((c ω).2.1 '' (QuantumZipper.H\K ω)) else QuantumZipper.H
  have hImage (ω : Ω) : (c ω).2.1 '' (QuantumZipper.H\K ω)⊆QuantumZipper.H :=
    (image_mono sdiff_subset).trans (hc ω).2.1.image_subset
  have hEq (ω : Ω) (hω : ω∈S) :
      QuantumZipper.H\B ω=(c ω).2.1 '' (QuantumZipper.H\K ω) := by
    simp only [B,if_pos hω,sdiff_sdiff_right_self,inter_eq_right.2 (hImage ω)]
  have hBc (ω : Ω) : B ω⊆QuantumZipper.H ∧ IsOpen (QuantumZipper.H\B ω) := by
    by_cases hω : ω∈S
    · refine ⟨by simp only [B,if_pos hω];exact sdiff_subset,?_⟩
      rw [hEq ω hω]
      exact (hc ω).isOpen_image_of_subset (hKo ω hω) sdiff_subset
    · simp only [B,if_neg hω,sdiff_self]
      exact ⟨subset_rfl,isOpen_empty⟩
  have hBm : Measurable[ℋ,hittingSigma] B := by
    apply Sec5.Aux61ULoc.measurable_hitting_of_avoid
    intro U hU hUH
    by_cases he : U=∅
    · simp [he]
    have hEvent : {ω|Disjoint (B ω) U}=S∩{ω|U⊆chartImage (c ω) (K ω)} := by
      ext ω
      by_cases hω : ω∈S
      · simp only [mem_setOf_eq,mem_inter_iff,hω,true_and]
        simp only [B,if_pos hω]
        constructor
        · intro hd z hz
          exact by_contra fun hn=>Set.disjoint_left.1 hd ⟨hUH hz,hn⟩ hz
        · intro hs
          exact Set.disjoint_left.2 fun z hz hzu=>hz.2 (hs hzu)
      · simp only [B,if_neg hω,mem_setOf_eq,mem_inter_iff,hω,false_and,iff_false]
        exact fun hd=>he (Set.eq_empty_iff_forall_notMem.2 fun z hz=>Set.disjoint_left.1 hd (hUH hz) hz)
    rw [hEvent]
    exact measurableSet_inter_subset_chartImage hc hdom hfwd hCm hKo hAvoid hU
  have hAB : ∀ᵐ ω∂P,A ω∩QuantumZipper.H⊆B ω := by
    filter_upwards [hCover] with ω hω z hz
    by_cases hs : ω∈S
    · simp only [B,if_pos hs]
      exact ⟨hz.2,fun h=>((hω hs) h).2 hz.1⟩
    · simp only [B,if_neg hs]
      exact hz.2
  exact ⟨B,hBm,hBc,isHistoryAvoidanceLocal_of_ae_enlargement hA hAB
    (fun U hu=>hBm (measurableSet_avoid U.isOpen hu)),hEq⟩

end IGBlueprint.Lib.N3_2
