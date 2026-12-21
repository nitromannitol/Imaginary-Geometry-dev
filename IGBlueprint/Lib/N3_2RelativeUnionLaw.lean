import IGBlueprint.Lib.N3_2RelativeActiveMeas
import IGBlueprint.Lib.N3_2ActiveMarked
import IGBlueprint.Lib.N3_2PhysicalMarkedKernel
import InteractingSLE.Spec.Sec5.Aux61MarksNull

set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE QuantumZipper LQGMetric LocalSets WholeField
open Sec7.PocketCoupling Sec7.PocketTraversal

/-- The actual marked local-set laws at the successive bank stops
supply the native pocket union law, once the actual relative
prefix record and component cover have been established. -/
theorem relative_union_law {Ω : Type*} {mΩ 𝓦 : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {h₀ : Ω→HField}
    (hh : IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    {A : Set Ω} (hA : MeasurableSet[𝓦] A) {γ : Ω→ℝ→ℂ}
    (hγ : ∀ ω∈A,IsDrivenCurve (γ ω))
    {c : Ω→Chart} (hc : ∀ ω,(c ω).IsConformal)
    (hCm : ∀ z r,MeasurableSet[𝓦] {ω|closedBall z r⊆(c ω).dom})
    (hF : ∀ z,Measurable[𝓦] ({ω|z∈(c ω).dom}.indicator fun ω=>(c ω).1 z))
    {K : ℝ≥0→Ω→Set ℂ} {ℋ : ℝ≥0→MeasurableSpace Ω}
    (hK : ∀ q,Measurable[mΩ,hittingSigma] (K q)) (hℋ : ∀ q,ℋ q≤mΩ)
    (hloc : ∀ q,IsLocalSet (K q) h₀ P) (hmark : ∀ q,IsHistoryAvoidanceLocal (ℋ q) (K q) h₀ P)
    (hpre : ∀ q,locPrefixSigma 𝓦 A γ q≤ℋ q)
    (hCover : ∀ q,∀ᵐ ω∂P,ω∈A→(q:ℝ≥0∞)<capLife (γ ω)→
      (c ω).2.1 '' (QuantumZipper.H\fwdHull (fun u : ℝ=>segDriver (γ ω) u.toNNReal) q)⊆QuantumZipper.H\K q ω ∧
      ∀ z∈(c ω).2.1 '' (QuantumZipper.H\fwdHull (fun u : ℝ=>segDriver (γ ω) u.toNNReal) q),
        connectedComponentIn (QuantumZipper.H\K q ω) z⊆
          (c ω).2.1 '' (QuantumZipper.H\fwdHull (fun u : ℝ=>segDriver (γ ω) u.toNNReal) q)) :
    ∃ g : ℝ≥0→Ω→HField,PocketUnionLaw 𝓦 P A γ c h₀ K ℋ g := by
  choose g hg using fun q=>IsLocalSet.exists_isLocalSetMean hh (hK q) (hloc q)
  have hpre' : ∀ q,locPrefixSigma 𝓦 A γ q≤mΩ := fun q=>(hpre q).trans (hℋ q)
  refine ⟨g,fun q=>⟨hK q,hℋ q,hloc q,hmark q,hg q,?_,?_,?_⟩⟩
  · exact (hpre q).trans (le_sup_right.trans le_sup_left)
  · exact (relative_active_compl_measurable hA hγ hpre' hc hCm hF q).mono
      ((hpre q).trans le_sup_right) le_rfl
  · filter_upwards [hCover q] with ω hω
    by_cases hl : ω∈A ∧ (q:ℝ≥0∞)<capLife (γ ω)
    · rw [activeDom_eq hl.1 hl.2]
      exact hω hl.1 hl.2
    · rw [Sec7.PocketUnionPt.activeDom_eq_empty hl]
      simp

/-- A null modification of the two full physical records preserves
the rule-generated marks and local-set kernel. This permits one
measurable good version for the entire bank construction. -/
theorem history_marks_of_ae_record {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] {P : Measure Ω} {h₀ : Ω→HField} {Z Z' : Ω→E}
    (hZ : Measurable Z) (hZ' : Measurable Z') (he : Z=ᵐ[P] Z')
    {K K' : Ω→Set ℂ} (hK : IsHistoryAvoidanceLocal (MeasurableSpace.comap Z inferInstance) K h₀ P)
    (hKK : K=ᵐ[P] K') :
    IsHistoryAvoidanceLocal (Sec5.Aux61Marks.nullMarks (MeasurableSpace.comap Z' inferInstance) P) K' h₀ P := by
  have hle : MeasurableSpace.comap Z' inferInstance≤
      Sec5.Aux61Marks.nullMarks (MeasurableSpace.comap Z inferInstance) P :=
    Sec5.Aux61Marks.comap_le_nullMarks_of_ae_eq hZ' (Measurable.of_comap_le le_rfl) he.symm
  have hloc := hK.nullMarks.congr_set hKK
  have hm : IsHistoryAvoidanceLocal (MeasurableSpace.comap Z' inferInstance) K' h₀ P := by
    intro U G hUH hG hd F hF
    exact hloc U G hUH hG hd F (hle _ hF)
  exact hm.nullMarks

end IGBlueprint.Lib.N3_2
