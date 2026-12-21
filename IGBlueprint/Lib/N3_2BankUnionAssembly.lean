import IGBlueprint.Lib.N3_2RelativeUnionLaw
import IGBlueprint.Lib.N3_2BankBranchRead
import IGBlueprint.Lib.N15_3Up
import InteractingSLE.Spec.Sec7.StripPocketConfigEvent
import InteractingSLE.Spec.Sec7.PocketSideInZeroRefPrefix

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE QuantumZipper LocalSets WholeField Sec6 N5_3 Supp9B
open Sec7.PocketCoupling Sec7.PocketTraversal
open Sec5.Aux61Marks
open InteractingSLE.Restart.DomainMarkov

/-- A fixed physical rational bank is selected by the completed
holder alone, up to a common conull good event. The native relative
union law is then obtained from the actual successive-stop kernel
of the two physical paths. -/
theorem bank_union_assembly {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h₀ : Ω→HField} (hh : IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    {L R : Ω→ℝ≥0→ℂ} (hLm : ∀ t,Measurable (fun ω=>L ω t)) (hRm : ∀ t,Measurable (fun ω=>R ω t))
    {s : Side} {x : ℝ} (hx : x∈s.ray)
    (hGood : ∀ᵐ ω∂P,IsProperCurve (L ω) ∧ IsProperCurve (R ω) ∧ L ω 0=0 ∧ R ω 0=0 ∧
      Sec7.Lemma71I.NoCommonArc (L ω) (R ω) ∧
      Pasted (completedTrace (L ω) ⊤) (completedTrace (R ω) ⊤) s ∧ SideThin s (completedTrace (R ω) ⊤))
    (hKernel : ∀ S : Fin 2→(Fin 2→Hist)→(ℚ≥0→ℂ)→ℝ≥0∞,
      (∀ i,Measurable (Function.uncurry (S i)))→(∀ i,IsGalmarino (S i))→
      let η := bankRelativePaths L R
      let K := explored η (ruleStop S η)
      let ℋ := stoppedHistSigma η (ruleStop S η)
      Measurable[mΩ,hittingSigma] K ∧ ℋ≤mΩ ∧ IsLocalSet K h₀ P ∧ IsHistoryAvoidanceLocal ℋ K h₀ P) :
    ∃ (G : Set Ω) (C Y : Ω→Curve) (A : Set Ω) (γ : Ω→ℝ→ℂ) (c : Ω→Chart)
      (K : ℝ≥0→Ω→Set ℂ) (ℋ : ℝ≥0→MeasurableSpace Ω) (g : ℝ≥0→Ω→HField),
      let 𝓦 := nullMarks (MeasurableSpace.comap (fun ω=>pathCoord (L ω)) inferInstance) P
      (∀ᵐ ω∂P,ω∈G) ∧ MeasurableSet[𝓦] A ∧ (∀ ω,ω∈A↔ω∈G ∧ realPt x∉(C ω).trace) ∧
      Measurable[𝓦] C ∧ Measurable Y ∧ (∀ ω∈G,C ω=completedTrace (L ω) ⊤ ∧ Y ω=completedTrace (R ω) ⊤) ∧
      (∀ t,Measurable (fun ω=>γ ω t)) ∧ (∀ ω∈A,IsDrivenCurve (γ ω)) ∧
      (∀ ω,(c ω).IsConformal) ∧ (∀ z,MeasurableSet[𝓦] {ω|z∈(c ω).dom}) ∧
      (∀ z r,MeasurableSet[𝓦] {ω|closedBall z r⊆(c ω).dom}) ∧
      (∀ z,Measurable[𝓦] (fun ω=>(c ω).1 z)) ∧ (∀ z,Measurable[𝓦] (fun ω=>(c ω).2.2 z)) ∧
      (∀ ω,ContinuousOn (c ω).2.2 (c ω).dom) ∧
      (∀ ω∈A,let p := incident (C ω) x
        N9_8.ispec (C ω) x p ∧ p.side=s ∧ γ ω=(fun u=>properParam (p.branch (Y ω)) u.toNNReal) ∧
        (c ω).dom=p.dom ∧ EqOn (c ω).2.1 (localCoord p.chart) IGBlueprint.H ∧
        (∀ z∈IGBlueprint.H,(c ω).2.2 ((c ω).2.1 z)=p.arg z)) ∧
      PocketUnionLaw 𝓦 P A γ c h₀ K ℋ g := by
  obtain ⟨F,hF,hFa⟩ := exists_full_history_curve_reader
  obtain ⟨G,hGm,hGae,hG⟩ := Sec7.StripPocketConfig.exists_measurableSet_nullSets_ae hGood
  let C := fun ω=>F (pathCoord (L ω))
  let Y := fun ω=>F (pathCoord (R ω))
  let 𝓦₀ := MeasurableSpace.comap (fun ω=>pathCoord (L ω)) inferInstance
  let 𝓦 := nullMarks 𝓦₀ P
  have h𝓦₀ : 𝓦₀≤mΩ := (measurable_pi_iff.2 fun r=>hLm r).comap_le
  have h𝓦 : 𝓦≤mΩ := nullMarks_le
  have hCm : Measurable[𝓦] C := (hF.comp (Measurable.of_comap_le le_rfl)).mono (le_nullMarks h𝓦₀) le_rfl
  have hYm : Measurable Y := hF.comp (measurable_pi_iff.2 (fun r=>hRm r))
  have hCY (ω : Ω) (hω : ω∈G) : C ω=completedTrace (L ω) ⊤ ∧ Y ω=completedTrace (R ω) ⊤ :=
    ⟨hFa _ (hG ω hω).1,hFa _ (hG ω hω).2.1⟩
  let A := G∩{ω|realPt x∉(C ω).trace}
  have hGm' : MeasurableSet[𝓦] G := measurableSet_nullMarks_of_ae
    (Ito.nullSets_le P _ hGm) hGae
  have hA : MeasurableSet[𝓦] A := hGm'.inter ((N15_3.measurableSet_mem_trace' (realPt x)).compl.preimage hCm)
  let b := fun ω=>wallChartAt s x (C ω)
  have hb : Measurable[𝓦] b := (measurable_wallChartAt s x).comp hCm
  obtain ⟨B,hBm,hBa⟩ := measurable_bank_branch_param
  let γ := fun ω=>B (b ω,Y ω)
  have hγm (t : ℝ) : Measurable (fun ω=>γ ω t) := (hBm t).comp ((hb.mono h𝓦 le_rfl).prodMk hYm)
  obtain ⟨read,hread,hdom,hcompact,hforward,hlift,hliftc,hactual⟩ := exists_bank_chart_compact_code s
  let c := fun ω=>read (b ω)
  let p := fun ω=>incident (C ω) x
  have hData (ω : Ω) (hω : ω∈A) :
      IsProperCurve (L ω) ∧ IsProperCurve (R ω) ∧ L ω 0=0 ∧ R ω 0=0 ∧
      Sec7.Lemma71I.NoCommonArc (L ω) (R ω) ∧ ((C ω).Simple ∧ halfChord (C ω)) ∧
      Pasted (C ω) (Y ω) s ∧ SideThin s (Y ω) ∧ N9_8.ispec (C ω) x (p ω) ∧ (p ω).side=s := by
    obtain ⟨hL,hR,hL0,hR0,hNo,hPaste,hthin⟩ := hG ω hω.1
    obtain ⟨hC,hY⟩ := hCY ω hω.1
    have hc : (C ω).Simple ∧ halfChord (C ω) := by rw [hC,completedTrace_eq_properChord hL];exact ⟨N15_1.chordOf_simple hL,N15_1.chordOf_halfChord hL hL0⟩
    have hp := N9_8.incident_spec (N6_6Pocket.exists_ispec hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hω.2)
    have hs := N6_6.side_eq_of_sign (N6_6.ispec_sign hp) hx
    exact ⟨hL,hR,hL0,hR0,hNo,hc,by rwa [hC,hY],by rwa [hY],hp,hs⟩
  have hActual (ω : Ω) (hω : ω∈A) :
      N9_8.ispec (C ω) x (p ω) ∧ (p ω).side=s ∧
      γ ω=(fun u=>properParam ((p ω).branch (Y ω)) u.toNNReal) ∧
      (c ω).dom=(p ω).dom ∧ EqOn (c ω).2.1 (localCoord (p ω).chart) IGBlueprint.H ∧
      EqOn (c ω).1 (fun z=>value (InverseOn (p ω).chart (closure half) (pt z))) (p ω).dom ∧
      ∀ z∈IGBlueprint.H,(c ω).2.2 ((c ω).2.1 z)=(p ω).arg z := by
    obtain ⟨-, -, -, -, -, -, hPaste,-,hp,hs⟩ := hData ω hω
    have hfollow := hPaste.2.2.2.1 (p ω) hp.1 hs
    have hbact := wallChartAt_spec hx hp
    exact ⟨hp,hs,hBa hp.1 hfollow hbact,hactual _ _ _ hp.1 hs hbact⟩
  have hγ (ω : Ω) (hω : ω∈A) : IsDrivenCurve (γ ω) := by
    obtain ⟨hL,hR,-,-,hNo,hc,hPaste,hthin,hp,hs⟩:=hData ω hω
    obtain ⟨hC,hY⟩:=hCY ω hω.1
    have hfollow := hPaste.2.2.2.1 (p ω) hp.1 hs
    rw [(hActual ω hω).2.2.1]
    exact actual_branch_isDrivenCurve hL hR hNo hc hPaste.2.1 hC hY hp.1 hfollow (by rwa [hs])
  let η := bankRelativePaths L R
  let τ := fun q=>bankRelativeStop F s x L R q
  let K := fun q=>explored η (τ q)
  let H := fun q=>stoppedHistSigma η (τ q)
  let ℋ := fun q=>nullMarks (H q) P
  have hK (q : ℝ≥0) := hKernel (bankRelativeRule F s x q)
    (bank_relative_rule_measurable hF s x q) (bank_relative_rule_galmarino F s x q)
  simp_rw [bank_relative_rule_stop] at hK
  have hWall (q : ℝ≥0) : 𝓦₀≤H q := by
    let Z := fun ω i=>histOf (pathCoord (η i ω)) (τ q i ω)
    have hZ : Measurable[H q] Z := Measurable.of_comap_le le_rfl
    have hread : (fun ω=>(Z ω 0).2)=fun ω=>pathCoord (L ω) := by
      funext ω;simp [Z,η,τ,bankRelativePaths,bankRelativeStop,histOf,stopCoord_top]
    exact (show Measurable[H q] (fun ω=>pathCoord (L ω)) from hread ▸ (measurable_snd.comp ((measurable_pi_apply 0).comp hZ))).comap_le
  have hpre (q : ℝ≥0) : locPrefixSigma 𝓦 A γ q≤ℋ q := by
    -- First retain the full holder/null events, then the exact Borel
    -- readings of the positive relative prefix at the actual rule.
    refine sup_le (nullMarks_mono (hWall q)) (MeasurableSpace.generateFrom_le ?_)
    rintro _ ⟨r,hr,n,k,rfl⟩
    by_cases hr0 : r=0
    · subst r
      have hz := Sec7.PocketStopSide.locPrefixSigma_zero_of_driven hA hγ
      have he : MeasurableSet[𝓦] (A∩prefixEvent γ 0 n k) := by
        rw [←hz];exact le_sup_right _ (MeasurableSpace.measurableSet_generateFrom ⟨0,le_rfl,n,k,rfl⟩)
      exact nullMarks_mono (hWall q) _ he
    · have hrp : 0<r := bot_lt_iff_ne_bot.2 hr0
      let Z := fun ω i=>histOf (pathCoord (η i ω)) (τ q i ω)
      have hZ : Measurable[H q] Z := Measurable.of_comap_le le_rfl
      let E := bankPrefixSet F s x r (Restart.dyadicSquare n k)
      have hE : MeasurableSet[H q] (Z ⁻¹' E) := (measurableSet_bankPrefixSet hF s x r _).preimage hZ
      have hEq : A∩prefixEvent γ r n k=A∩Z ⁻¹' E := by
        ext ω;by_cases hω : ω∈A
        · obtain ⟨hL,hR,-,-,hNo,hc,hPaste,hthin,hp,hs⟩:=hData ω hω
          obtain ⟨hC,hY⟩:=hCY ω hω.1
          rw [←hs] at hPaste hthin
          have h := actual_bank_prefix_event hFa hL hR hNo hc hC hY hx hp hPaste hthin hrp hr
            (Restart.isCompact_dyadicSquare n k) (Sec7.Lemma71E.nonempty_dyadicSquare n k)
          have hZeq : Z ω=(fun i : Fin 2=>if i=0 then (⊤,pathCoord (L ω)) else
            histOf (pathCoord (R ω)) (bankCutStop F s x q (fun i=>if i=0 then (⊤,pathCoord (L ω)) else (0,0)) (pathCoord (R ω)))) := by
            funext i;fin_cases i <;> simp [Z,η,τ,bankRelativePaths,bankRelativeStop,histOf,stopCoord_top,(hrp.trans_le hr).ne']
          simp only [mem_inter_iff,hω,true_and,mem_preimage,hZeq,E,prefixEvent,(hActual ω hω).2.2.1]
          exact h
        · simp [hω]
      rw [hEq]
      exact (nullMarks_mono (hWall q) _ hA).inter (le_nullMarks (hK q).2.1 _ hE)
  have hCover (q : ℝ≥0) (ω : Ω) (hω : ω∈A) (hl : (q:ℝ≥0∞)<capLife (γ ω)) :
      let V := (c ω).2.1 '' (QuantumZipper.H\fwdHull (fun u : ℝ=>segDriver (γ ω) u.toNNReal) q)
      V⊆QuantumZipper.H\K q ω ∧ ∀ z∈V,connectedComponentIn (QuantumZipper.H\K q ω) z⊆V := by
    obtain ⟨hL,hR,-,hR0,hNo,hc,hPaste,hthin,hp,hs⟩:=hData ω hω
    obtain ⟨hC,hY⟩:=hCY ω hω.1
    obtain ⟨-, -,hγ',hdom',-,hfwd',-⟩:=hActual ω hω
    rw [←hs] at hPaste hthin
    rw [hγ'] at hl
    have h := actual_bank_component_cover hFa hL hR (by rw [hR0];simp) hNo hc hC hY hx hp hPaste hthin
      (hread _) hdom' hfwd' hl
    -- literal explored union equals the definition in the geometric cover
    have hK' : K q ω=(range (L ω)∪R ω '' {t : ℝ≥0|(t:ℝ≥0∞)≤τ q 1 ω})∩QuantumZipper.H := by
      unfold K explored
      ext z; simp only [mem_inter_iff,mem_iUnion,mem_union]
      constructor
      · rintro ⟨⟨i,t,ht,rfl⟩,hz⟩
        fin_cases i
        · exact ⟨Or.inl ⟨t,rfl⟩,hz⟩
        · exact ⟨Or.inr ⟨t,ht,rfl⟩,hz⟩
      · rintro ⟨⟨t,rfl⟩|⟨t,ht,rfl⟩,hz⟩
        · exact ⟨⟨0,t,by simp [τ,bankRelativeStop],rfl⟩,hz⟩
        · exact ⟨⟨1,t,ht,rfl⟩,hz⟩
    simpa only [hγ',hK',τ,bankRelativeStop,Fin.one_ne_zero,if_false] using h
  have hfm (z : ℂ) : Measurable[𝓦] ({ω|z∈(c ω).dom}.indicator fun ω=>(c ω).1 z) :=
    ((hforward z).comp hb).indicator ((hdom z).preimage hb)
  obtain ⟨g,hg⟩ := relative_union_law hh hA hγ (fun ω=>hread _) (fun z r=>(hcompact z r).preimage hb) hfm
    (fun q=>(hK q).1) (fun _=>nullMarks_le) (fun q=>(hK q).2.2.1)
    (fun q=>(hK q).2.2.2.nullMarks) hpre (fun q=>ae_of_all _ (hCover q))
  refine ⟨G,C,Y,A,γ,c,K,ℋ,g,hGae,hA,fun _=>Iff.rfl,hCm,hYm,hCY,hγm,hγ,
    fun ω=>hread _,fun z=>(hdom z).preimage hb,fun z r=>(hcompact z r).preimage hb,
    fun z=>(hforward z).comp hb,fun z=>(hlift z).comp hb,fun ω=>hliftc _,?_,hg⟩
  intro ω hω
  obtain ⟨hp,hs,hγ',hd,hb',-,harg⟩:=hActual ω hω
  exact ⟨hp,hs,hγ',hd,hb',harg⟩

end IGBlueprint.Lib.N3_2
