import IGBlueprint.Lib.N21_3RecordLocalize
import IGBlueprint.Lib.N21_3CenterReads
import IGBlueprint.Lib.N21_3Mixed

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib QuantumZipper.CA.Koebe

theorem pair_mode_localization_record {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
    {a : ℂ → ℝ} (hrad : ∀ (c : Circle) (y : ℂ),a (c*y)=a y)
    {bR bI : LQGMetric.TestOn puncPlane} (hR : ∀ z,bR z=a z*z.re) (hI : ∀ z,bI z=a z*z.im)
    {Y : Fin 2 → ℝ → PlanePair p → ℝ}
    (hYm : ∀ i,Measurable[recFilt J p.ρ 0] (Y i 0))
    (hYeR : Y 0 0=ᵐ[J] modeRe p a 0) (hYeI : Y 1 0=ᵐ[J] modeIm p a 0)
    {K : ℝ} {S : Set (PlanePair p)} (hS : MeasurableSet S)
    (hSe : ∀ᵐ x∂J,x∈S ↔ |modeRe p a 0 x| ≤ K ∧ |modeIm p a 0 x| ≤ K ∧
      modeVar p (planeTest bR) 0 x ≤ K ∧ modeVar p (planeTest bI) 0 x ≤ K ∧
      modeVar p (planeTest (halfSum bR bI)) 0 x ≤ K) :
    MeasurableSet[recFilt J p.ρ 0] S := by
  have hresR : resonant p.r (planeTest bR) := ⟨0,by rw [mass_planeTest_re hrad bR hR];simp⟩
  have hresI : resonant p.r (planeTest bI) := ⟨0,by rw [mass_planeTest_im hrad bI hI];simp⟩
  have hresS : resonant p.r (planeTest (halfSum bR bI)) := ⟨0,by rw [mass_planeTest_halfSum hrad hR hI];simp⟩
  obtain ⟨vR,hvR,hvRe⟩ := resonant_variance_read hJ 0 _ hresR
  obtain ⟨vI,hvI,hvIe⟩ := resonant_variance_read hJ 0 _ hresI
  obtain ⟨vS,hvS,hvSe⟩ := resonant_variance_read hJ 0 _ hresS
  let E : Set (PlanePair p) := {x| |Y 0 0 x|≤K ∧ |Y 1 0 x|≤K ∧ vR x≤K ∧ vI x≤K ∧ vS x≤K}
  have hE : MeasurableSet[recFilt J p.ρ 0] E := by
    letI := recFilt J p.ρ 0
    exact (measurableSet_le (hYm 0).abs measurable_const).inter
      ((measurableSet_le (hYm 1).abs measurable_const).inter
        ((measurableSet_le hvR.measurable measurable_const).inter
          ((measurableSet_le hvI.measurable measurable_const).inter
            (measurableSet_le hvS.measurable measurable_const))))
  apply recFilt_measurable_congr hS hE
  filter_upwards [hSe,hYeR,hYeI,hvRe,hvIe,hvSe] with x hx hR hI h1 h2 h3
  change x∈S ↔ |Y 0 0 x|≤K ∧ |Y 1 0 x|≤K ∧ vR x≤K ∧ vI x≤K ∧ vS x≤K
  rw [hR,hI,← h1,← h2,← h3]
  exact hx

theorem extend_mode_localization {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
    {δ T : ℝ} (hT : 0≤T) (hδ : δ < koebeCovConst*Real.exp (-T))
    (bR bI ψ : LQGMetric.TestOn puncPlane)
    (hRm : ∫ z,bR z=0) (hIm : ∫ z,bI z=0) (hψ : ∫ z,ψ z=1)
    (hRs : ∀ x,δ<‖x‖→bR x=0) (hIs : ∀ x,δ<‖x‖→bI x=0) (hψs : ∀ x,δ<‖x‖→ψ x=0)
    {w : ℝ} (hw : w≠0) (hwr : ∃ k : ℤ,p.r*w=2*π*(k:ℝ))
    {a : ℂ→ℝ} {K : ℝ} {S₀ : Set (PlanePair p)}
    (hS₀ : MeasurableSet[recFilt J p.ρ 0] S₀)
    (hSe : ∀ᵐ x∂J,x∈S₀ ↔ |modeRe p a 0 x| ≤ K ∧ |modeIm p a 0 x| ≤ K ∧
      modeVar p (planeTest bR) 0 x ≤ K ∧ modeVar p (planeTest bI) 0 x ≤ K ∧
      modeVar p (planeTest (halfSum bR bI)) 0 x ≤ K) :
    ∃ S : Set (PlanePair p),MeasurableSet[recFilt J p.ρ 0] S ∧ S⊆S₀ ∧
      (∀ x∈S,x.1.admissible ∧ |modeRe p a 0 x| ≤ K ∧ |modeIm p a 0 x| ≤ K ∧
        modeVar p (planeTest bR) 0 x ≤ K ∧ modeVar p (planeTest bI) 0 x ≤ K ∧
        |planeCross x.1 0 bR ψ|≤K ∧ |planeCross x.1 0 bI ψ|≤K ∧ |planeVar x.1 0 ψ|≤K) ∧
      (∀ᵐ x∂J,x∈S ↔ |modeRe p a 0 x| ≤ K ∧ |modeIm p a 0 x| ≤ K ∧
        modeVar p (planeTest bR) 0 x ≤ K ∧ modeVar p (planeTest bI) 0 x ≤ K ∧
        modeVar p (planeTest (halfSum bR bI)) 0 x ≤ K ∧
        |planeCross x.1 0 bR ψ|≤K ∧ |planeCross x.1 0 bI ψ|≤K ∧ |planeVar x.1 0 ψ|≤K) := by
  obtain ⟨⟨V,hVm,hVe⟩,⟨C₁,hC₁m,hC₁e⟩⟩ := plane_center_cross_reads hJ hδ bR ψ hRm hψ hRs hψs hw hwr hT
  obtain ⟨_,⟨C₂,hC₂m,hC₂e⟩⟩ := plane_center_cross_reads hJ hδ bI ψ hIm hψ hIs hψs hw hwr hT
  let E : Set (PlanePair p) := S₀∩{x| |C₁ x|≤K ∧ |C₂ x|≤K ∧ |V x|≤K}
  have hE : MeasurableSet[recFilt J p.ρ 0] E := by
    letI := recFilt J p.ρ 0
    exact hS₀.inter ((measurableSet_le hC₁m.measurable.abs measurable_const).inter
      ((measurableSet_le hC₂m.measurable.abs measurable_const).inter (measurableSet_le hVm.measurable.abs measurable_const)))
  let P (x : PlanePair p) := x.1.admissible ∧ |modeRe p a 0 x|≤K ∧ |modeIm p a 0 x|≤K ∧
    modeVar p (planeTest bR) 0 x≤K ∧ modeVar p (planeTest bI) 0 x≤K ∧
    modeVar p (planeTest (halfSum bR bI)) 0 x≤K ∧
    |planeCross x.1 0 bR ψ|≤K ∧ |planeCross x.1 0 bI ψ|≤K ∧ |planeVar x.1 0 ψ|≤K
  have he : ∀ᵐ x∂J,x∈E↔P x := by
    filter_upwards [hJ.2.2.1,hSe,hVe,hC₁e,hC₂e] with x hx hS hV h1 h2
    change (x∈S₀ ∧ |C₁ x|≤K ∧ |C₂ x|≤K ∧ |V x|≤K) ↔ _
    rw [← hV,← h1,← h2,hS]
    simp [P,hx,and_assoc,← hV,← h1,← h2]
  obtain ⟨S,hSm,hSE,hSP,hSAE⟩ := exists_record_inner_event hE he
  refine ⟨S,hSm,hSE.trans inter_subset_left,fun x hx=>?_,?_⟩
  have hh := hSP x hx
  exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.2.1,hh.2.2.2.2.2.2.2.1,hh.2.2.2.2.2.2.2.2⟩
  filter_upwards [hSAE,hJ.2.2.1] with x hx ha
  simpa [P,ha] using hx

end IGBlueprint.Lib.N21_3
