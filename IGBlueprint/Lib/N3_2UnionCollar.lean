import IGBlueprint.Lib.N3_2UnionKernel
import InteractingSLE.Spec.Supplement.RetZoneHist
import InteractingSLE.Spec.Supplement.RetZoneMean

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE InteractingSLE.Sec7 InteractingSLE.Restart
open InteractingSLE.Restart.RetAux79 InteractingSLE.Sec7.Lemma76F
open InteractingSLE.LocalSets InteractingSLE.Supp9B LQGMetric QuantumZipper
open InteractingSLE.RLC.RetZone

/-- The duplicated first-prefix history is a deterministic read of the
retained pair history, independently of the auxiliary cap. -/
theorem retSigma76_duplicate_left_le {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (L R : Ω → ℝ≥0 → ℂ) (ζL ζR : Ω → ℝ≥0∞) (s r : ℝ≥0) :
    retSigma76 P L L ζL ζL s s ≤ retSigma76 P L R ζL ζR s r := by
  have he : retHist76 L L ζL ζL s s=(fun p : KHist×KHist=>(p.1,p.1)) ∘ retHist76 L R ζL ζR s r := by
    funext ω
    have h := khist_capped_eq (lt_capR_left s s) (lt_capR_left s r) (L ω) (ζL ω)
    exact Prod.ext h h
  have hle : MeasurableSpace.comap (retHist76 L L ζL ζL s s) inferInstance ≤ MeasurableSpace.comap (retHist76 L R ζL ζR s r) inferInstance := by
    rw [he]
    exact ((measurable_fst.prodMk measurable_fst).comp (comap_measurable _)).comap_le
  exact inf_le_inf_left mΩ (StagedEntrance.aeSigma_le_aeSigma (hle.trans (le_aeSigma _ P)))

/-- A finite holder prefix has a harmonic conditional mean; the difference
from the full-holder union mean vanishes along every cleared collar in
its mapping-out chart. This applies even if the union has bounded pockets. -/
theorem actual_full_holder_collar {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℝ} (hk : flowing k) {D : Steps} (hD : D.valid)
    {f : Ω → HField} (hG : IsGFFWithBoundaryData P f D.value D.changes)
    {x θ : ℝ} {L R : Ω → ℝ≥0 → ℂ} {ζL ζR : Ω → ℝ≥0∞}
    (hL : IsFlowLine k D.value D.changes x θ P f L ζL)
    (hTop : ∀ᵐ ω ∂P,ζL ω=⊤)
    {u₀ : ℂ → ℝ} (hu₀ : IsBoundedHarmonicExtension D.value D.changes u₀)
    {r : ℝ≥0} {K : Ω → Set ℂ} {g : Ω → HField} (hKm : Measurable[_,hittingSigma] K)
    (hKae : ∀ᵐ ω ∂P,K ω=(range (L ω) ∪ R ω '' Icc 0 r)∩H)
    (hKloc : IsLocalSet K (WholeField.centredField f u₀) P)
    (hKmark : WholeField.IsHistoryAvoidanceLocal (⨆ n : ℕ,retSigma76 P L R ζL ζR n r) K (WholeField.centredField f u₀) P)
    (hg : IsLocalSetMean K (WholeField.centredField f u₀) P g) (s : ℕ) :
    ∃ (K₂ : Ω → Set ℂ) (g₂ : Ω → HField),
      Measurable[_,hittingSigma] K₂ ∧ (∀ᵐ ω ∂P,K₂ ω=L ω '' Icc 0 s∩H) ∧
      IsLocalSetMean K₂ (WholeField.centredField f u₀) P g₂ ∧
      ∀ᵐ ω ∂P,∃ u : ℂ → ℝ,InnerProductSpace.HarmonicOnNhd u (H\K ω) ∧
        (∀ φ : TestOn upperHalfPlaneOpens,tsupport φ ⊆ H\K ω → g ω φ-g₂ ω φ=∫ z,u z*φ z) ∧
        ∀ y ρ : ℝ,0<ρ → 
          (∀ z∈H\fillH (L ω '' Icc 0 s),ConformalImage.mapOut (fillH (L ω '' Icc 0 s)) z∈ball (y:ℂ) ρ → z∉K ω) → 
          ∀ F : Filter ℂ,F ≤ 𝓟 (H\fillH (L ω '' Icc 0 s)) → 
            Tendsto (ConformalImage.mapOut (fillH (L ω '' Icc 0 s))) F (𝓝 (y:ℂ)) → Tendsto u F (𝓝 0) := by
  classical
  obtain ⟨Lc,hc,hm,h0,_,ha,_,_⟩ := exists_capped_version AuditFix.ContactInputs.lemma75 hk.1 hk.2 hD hG hL u₀ (capR s s)
  obtain ⟨Lgood,Lgood',_,_,_,_,hag,hag',hloc⟩ :=
    exists_cstUnion_local_retSigma76 AuditFix.ContactInputs.lemma75 hk.1 hk.2 hD hG hL hL hu₀ s s
  let A₂ : Ω → Set ℂ := fun ω=>(Lc ω '' Icc 0 s)∩H
  have hA₂eq : A₂=cstUnion Lc Lc s s := by funext ω; rw [cstUnion_eq,union_self]; rfl
  have hA₂ae : ∀ᵐ ω ∂P,cstUnion Lgood Lgood' s s ω=A₂ ω := by
    filter_upwards [ha,hag,hag'] with ω h₁ h₂ h₃
    have hEq : Lgood ω=Lc ω := funext fun t=>(h₂ t).trans (h₁ t).symm
    have hEq' : Lgood' ω=Lc ω := funext fun t=>(h₃ t).trans (h₁ t).symm
    rw [cstUnion_eq,hEq,hEq',union_self]; rfl
  have hmark := hloc.congr_set hA₂ae
  have hA₂m : Measurable[retSigma76 P L L ζL ζL s s,hittingSigma] A₂ := by
    rw [hA₂eq]
    exact cstUnion_measurable_retSigma76 hc hc hm hm ha ha
  have hsmallLe : retSigma76 P L L ζL ζL s s ≤ (⨆ n : ℕ,retSigma76 P L R ζL ζR n r) :=
    (retSigma76_duplicate_left_le P L R ζL ζR s r).trans (le_iSup (fun n : ℕ=>retSigma76 P L R ζL ζR n r) s)
  have hlargeLe : (⨆ n : ℕ,retSigma76 P L R ζL ζR n r) ≤ mΩ := iSup_le fun n=>retSigma76_le P L R ζL ζR n r
  have hA₂mΩ := hA₂m.mono (hsmallLe.trans hlargeLe) le_rfl
  have hA₂loc : IsLocalSet A₂ (WholeField.centredField f u₀) P := by
    rw [hA₂eq]
    exact isLocalSet_cstUnion_of_isFlowLine AuditFix.ContactInputs.lemma75 hk.1 hk.2 hD hG hL hL hu₀
      (capR s s) s s ha ha
  have hzero := isZeroBoundaryGFF_centredField_of_isGFFWithBoundaryData hG hu₀
  obtain ⟨g₂,hg₂⟩ := IsLocalSet.exists_isLocalSetMean hzero hA₂mΩ hA₂loc
  have htrace : ∀ᵐ ω ∂P, Lc ω '' Icc 0 s=L ω '' Icc 0 s := by
    filter_upwards [ha,hTop] with ω hω htop
    apply image_congr; intro t ht
    rw [hω t,capTime_of_le]
    rw [htop,top_inf_eq]
    exact_mod_cast ht.2.trans (lt_capR_left s s).le
  have hclosed : ∀ᵐ ω ∂P,(K ω ⊆ H ∧ IsOpen (H\K ω)) ∧ (A₂ ω ⊆ H ∧ IsOpen (H\A₂ ω)) ∧ A₂ ω ⊆ K ω := by
    filter_upwards [hKloc.2.1,hA₂loc.2.1,htrace,hKae] with ω h₁ h₂ he hK
    refine ⟨h₁,h₂,?_⟩
    change (Lc ω '' Icc 0 s)∩H ⊆ K ω
    rw [he,hK]
    exact inter_subset_inter_left _ ((image_subset_range _ _).trans subset_union_left)
  have hA₂le := hA₂m.comap_le.trans (hsmallLe.trans (le_sup_right (a:=MeasurableSpace.comap K hittingSigma) (b:=(⨆ n : ℕ,retSigma76 P L R ζL ζR n r))))
  have hrec : ∀ t ≤ (s:ℝ≥0),Measurable[retSigma76 P L L ζL ζL s s] (fun ω=>Lc ω t) := fun t ht=>measurable_capped_left_retSigma76 hc hm ha ht
  have hKc (ω : Ω) : IsCompact (Lc ω '' Icc 0 s) := isCompact_Icc.image (hc ω)
  have hKp (ω : Ω) : IsPreconnected (Lc ω '' Icc 0 s ∪ lowerHalf) :=
    (isPreconnected_Icc.image _ (hc ω).continuousOn).union (Lc ω 0) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
      (by show (Lc ω 0).im ≤ 0; rw [h0 ω]; simp) InteractingSLE.isPreconnected_lowerHalf
  have hHull (ω : Ω) : IsHPHull (fillH (Lc ω '' Icc 0 s)) := isHPHull_fillH_of_isPreconnected (hKc ω).isBounded (hKp ω)
  have hKdy := @isDyadicHitMeasurable_prefix Ω (retSigma76 P L L ζL ζL s s) Lc s hc hrec
  have hchart : ∀ᵐ ω ∂P,IsChartSetting (H\fillH (Lc ω '' Icc 0 s)) (H\A₂ ω)
      (ConformalImage.mapOut (fillH (Lc ω '' Icc 0 s))) ∧
      ∃ M : ℝ,∀ z∈H\fillH (Lc ω '' Icc 0 s),‖ConformalImage.mapOut (fillH (Lc ω '' Icc 0 s)) z-z‖ ≤ M := by
    refine Eventually.of_forall fun ω=>?_
    have hO : H\A₂ ω=H\(Lc ω '' Icc 0 s) := by
      ext z; simp [A₂]
    have hMO := ConformalImage.isMapOut_mapOut (hHull ω)
    rw [hO]
    exact ⟨{isOpen_D:=isOpen_H_diff_fillH (hKc ω).isBounded
            isOpen_O:=QuantumZipper.isOpen_H.sdiff (hKc ω).isClosed
            subset_O:=HalfPlaneSep.H_diff_fillH_subset_H_diff (hKc ω).isClosed
            O_subset:=sdiff_subset
            comp:=fun z hz=>HalfPlaneSep.connectedComponentIn_subset_H_diff_fillH (hKc ω).isClosed hz
            conf:=hMO.1},IsMapOut.exists_norm_sub_le (hHull ω) hMO⟩
  have hdec := ae_tendsto_zero_of_history hzero hKm hA₂mΩ hlargeLe hsmallLe hKmark hmark
    (hA₂le.trans (le_aeSigma _ P)) hclosed hg hg₂ hchart
    (fun q=>@Restart.measurableSet_mem_H_diff_fillH Ω (retSigma76 P L L ζL ζL s s) _ hKdy hKc q)
    (fun q=>@Restart.measurable_indicator_mapOut Ω (retSigma76 P L L ζL ζL s s) _ hKdy hKc hKp q)
  refine ⟨A₂,g₂,hA₂mΩ,?_,hg₂,?_⟩
  · exact htrace.mono fun ω e=>by change (Lc ω '' Icc 0 s)∩H=_; rw [e]
  · filter_upwards [htrace,hdec] with ω he hω
    simpa only [he,IGBlueprint.H] using hω

end IGBlueprint.Lib.N3_2
