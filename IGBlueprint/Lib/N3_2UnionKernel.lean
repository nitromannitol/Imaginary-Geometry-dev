import IGBlueprint.Lib.N3_2UnionMarks
import InteractingSLE.Spec.Sec6.Prop61BMarked

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE InteractingSLE.Sec7 InteractingSLE.Restart
open InteractingSLE.LocalSets InteractingSLE.Supp9B LQGMetric QuantumZipper

/-- The actual union of the full holder and a deterministic neighbor
prefix admits its marked Gaussian component kernel, with the full holder
history in the conditioning σ-algebra. -/
theorem actual_full_holder_union_kernel {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℝ} (hk : flowing k) {D : Steps} (hD : D.valid)
    {f : Ω→HField} (hG : IsGFFWithBoundaryData P f D.value D.changes)
    {x₁ x₂ θ₁ θ₂ : ℝ} {L R : Ω→ℝ≥0→ℂ} {ζL ζR : Ω→ℝ≥0∞}
    (hL : IsFlowLine k D.value D.changes x₁ θ₁ P f L ζL)
    (hR : IsFlowLine k D.value D.changes x₂ θ₂ P f R ζR)
    (hTop : ∀ᵐ ω ∂P,ζL ω=⊤ ∧ ζR ω=⊤)
    (hProper : ∀ᵐ ω ∂P,IsProperCurve (L ω) ∧ IsProperCurve (R ω))
    {u₀ : ℂ→ℝ} (hu₀ : IsBoundedHarmonicExtension D.value D.changes u₀) (r : ℝ≥0) :
    let Y := WholeField.centredField f u₀
    ∃ (K : Ω→Set ℂ) (g : Ω→HField),Measurable[_,hittingSigma] K ∧
      (∀ᵐ ω ∂P,K ω=(range (L ω) ∪ R ω '' Icc 0 r) ∩ H) ∧
      IsLocalSet K Y P ∧ WholeField.IsHistoryAvoidanceLocal (⨆ n : ℕ,Lemma76F.retSigma76 P L R ζL ζR n r) K Y P ∧ IsLocalSetMean K Y P g ∧
      ∀ φ : TestOn upperHalfPlaneOpens,∀ᵐ ω ∂P,∀ z∈H\K ω,
        tsupport φ⊆connectedComponentIn (H\K ω) z →
        P[fun ω'=>Complex.exp (Complex.I*(Y ω' φ:ℂ))|germSigma K Y ⊔ (⨆ n : ℕ,Lemma76F.retSigma76 P L R ζL ζR n r)] ω =
          Complex.exp (Complex.I*(g ω φ:ℂ))*
            (Real.exp (-(1/2)*zeroGFFTestCov (connectedComponentIn (H\K ω) z) φ φ):ℂ) := by
  intro Y
  let A : Ω→Set ℂ := fun ω=>(range (L ω) ∪ R ω '' Icc 0 r) ∩ H
  have hloc : IsLocalSet A Y P := actual_full_holder_union_local hk hD hG hL hR hTop hProper hu₀ r
  have hmark : WholeField.IsHistoryAvoidanceLocal (⨆ n : ℕ,Lemma76F.retSigma76 P L R ζL ζR n r) A Y P :=
    actual_full_holder_union_marked hk hD hG hL hR hTop hProper hu₀ r
  letI : MeasurableSpace (Set ℂ) := hittingSigma
  have hAm : AEMeasurable A P := hloc.1.fst
  let K := hAm.mk A
  have hKm : Measurable[_,hittingSigma] K := hAm.measurable_mk
  have hKae : A=ᵐ[P] K := hAm.ae_eq_mk
  have hKloc := IsLocalSet.congr_ae hloc hKae.symm
  have hKmark := hmark.congr_set hKae
  have hY := isZeroBoundaryGFF_centredField_of_isGFFWithBoundaryData hG hu₀
  have hℋ : (⨆ n : ℕ,Lemma76F.retSigma76 P L R ζL ζR n r) ≤ (inferInstance : MeasurableSpace Ω) := iSup_le fun n=>Lemma76F.retSigma76_le P L R ζL ζR n r
  obtain ⟨g,hg⟩ := IsLocalSet.exists_isLocalSetMean hY hKm hKloc
  exact ⟨K,g,hKm,hKae.symm,hKloc,hKmark,hg,fun φ=>
    Sec6.ae_condExp_exp_eq_of_component_marked hY hKm hKloc hℋ hKmark hg φ⟩

end IGBlueprint.Lib.N3_2
