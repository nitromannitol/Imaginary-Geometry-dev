import IGBlueprint.Lib.N80_5FinJnEru4

/-! # Node 80.5: `ExteriorRayUnique`: uniqueness of node 22.1 for the path, exterior form (5 of 5)

Taken over from the other group, `80.5/ExteriorRayUnique.lean`; names and statements unchanged. Declarations which other
modules of the tree have already are imported in place of repeated. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal Real Classical

namespace IGBlueprint.Lib.N22_1.Ext

open LQGMetric InteractingSLE.GFF

open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2 N21_1Pair Complex

open IGBlueprint.Root80_5

/-- The exit certificates for an exterior law: the conditional field law is only known on tests
off the compact set, and there it is that of a Gaussian law which has the certificate. -/
theorem certificates_ext {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {U V : Window} {K : Set ℂ} (hK : IsCompact K) (G : ExitSeamSetup U U K)
    (hV : exitWindow V U) (hKc : closure (points V)⊆K) (hKU : K⊆points U) (hc : IsPreconnected Kᶜ)
    (hU : ZBAdmissible U) (hUne : (points U).Nonempty)
    {m : ℂ→ℝ} (hm : Harmonic (points U) m)
    (Lw : Kernel (Fld G.Y) (Fld G.E)) [IsMarkovKernel Lw]
    (hLw : Given ((P.prod volume).map (model 1 h)) (restrictDist G.Y) (restrictDist G.E) Lw)
    (Lp : Kernel (Fld G.Y) (Fld G.EU)) [IsMarkovKernel Lp]
    (hLp : Given (gffLaw U m) (restrictDist G.Y) (restrictDist G.EU) Lp)
    {p : Seed} {J : Measure (ExitPair U)} (hJ : ExteriorPrescription p m V J)
    {τ : PlaneRay→ℝ} (hτ : exitStop V J τ) :
    let W₀ := (P.prod volume).map (model 1 h)
    let P₀ := gffLaw U m
    let W' := W₀.map (restrictDist G.A)
    let P' := P₀.map (restrictDist G.A)
    let d := ((P'.map (restrictDist G.Y)).rnDeriv (W'.map (restrictDist G.Y)))∘restrictDist G.Y
    let H := fun x : ExitPair U=>(τ x.1,x.1.absolute (τ x.1))
    ∃ R : ExitPair U→MarkedHistory,Measurable R ∧ R=ᵐ[J] H ∧
      ∃ KK : Kernel MarkedHistory (Fld U),∃ _ : IsMarkovKernel KK,Given J R Prod.snd KK ∧
        ∀ᵐ x∂J,Given W₀ (restrictDist G.A) id (G.planeGlue Lw) ∧
          (P'.rnDeriv W'=ᵐ[W'] d) ∧
          ∃ W : Measure PlaneField,IsProbabilityMeasure W ∧ Given W (restrictDist G.A) id (G.planeGlue Lw) ∧
            (∃ MW : PlaneField,x.1.hasBanks p (τ x.1) ∧
              Represents MW (x.1.outside (τ x.1)) (x.1.mean p (τ x.1)) ∧
              ∀ φ : PlaneTest,tsupport φ⊆Kᶜ→
                W.map (fun g=>g φ)=gaussianReal (MW φ) (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal) ∧
            ∃ c : ℝ≥0∞,c≠0 ∧ c≠∞ ∧ ((KK (R x)).map (restrictDist G.A)).withDensity (fun x=>(d x)⁻¹)=c • W.map (restrictDist G.A) := by
  intro W₀ P₀ W' P' d H
  letI := hJ.1.1
  have ht := hτ.1.1.comp_aemeasurable (measurable_fst : Measurable (Prod.fst : ExitPair U→PlaneRay)).aemeasurable
  have hH : AEMeasurable H J := ht.prodMk (aemeasurable_absolute measurable_fst (continuous_exterior hJ) ht)
  let R := hH.mk H
  have hR := hH.measurable_mk
  have hHR : H=ᵐ[J] R := hH.ae_eq_mk
  obtain ⟨M,hM,hGreen⟩ := hJ.2.2 τ hτ
  have hG : GreenGivenOn J (readSigma J R) Prod.snd M (fun x=>points U\x.1.trace (τ x.1))
      (fun x=>x.1.exterior (τ x.1)) := by
    rw [←disk_readSigma_congr hHR]
    exact hGreen
  let KK := condDistrib Prod.snd R J
  have hGiven : Given J R Prod.snd KK := given_condDistrib hR.aemeasurable measurable_snd.aemeasurable
  have hKne : K.Nonempty := ⟨0,hKc (subset_closure hV.1)⟩
  have hAU : G.A≤U := G.A_U
  let Z : Window := G.A⊓offK hK
  have hZA : Z≤G.A := inf_le_left
  have hZU : Z≤U := hZA.trans hAU
  have hYZ : G.Y≤Z := fun z hz=>⟨G.Y_A hz,fun hzK=>hz.2 (self_subset_cthickening K hzK)⟩
  have hC (c : CoordJ) : ∀ᵐ x∂J,tsupport (testIncl Z U (comb Z c))⊆x.1.exterior (τ x.1)→
      (∫ T,cis (T (testIncl Z U (comb Z c)))∂KK (R x))=
        charGaussian (M x (testIncl Z U (comb Z c)))
          (greenCov (points U\x.1.trace (τ x.1)) (testIncl Z U (comb Z c)) (testIncl Z U (comb Z c))) := by
    have h1 := condExp_readSigma_condDistrib (P:=J) hR (measurable_snd (α:=PlaneRay)).aemeasurable
      (f:=fun T : Fld U=>cis (T (testIncl Z U (comb Z c))))
      (N21_2.continuous_cis.measurable.comp (measurable_distOn_apply _)) (fun _=>(norm_cis _).le)
    filter_upwards [h1,hG.2.2 (testIncl Z U (comb Z c))] with x hx hy hs
    exact hx.symm.trans (hy hs)
  refine ⟨R,hR,hHR.symm,KK,inferInstance,hGiven,?_⟩
  filter_upwards [hJ.2.1,hτ.2,hM,ae_all_iff.2 hC] with x hx hb hMx hchar
  have he : x.1.admissibleTo (τ x.1) :=
    ⟨N30_1PastGeometry.geometricTo_mono hx.2.1.1 hb,fun s t hst h₂=>hx.2.1.2 s t hst (h₂.trans hb)⟩
  have hTK : x.1.trace (τ x.1)⊆K := (stopped_trace_subset_closure hV.1 hx.1 hx.2.1 hb).trans hKc
  have hclosed := isClosed_trace x.1 (τ x.1) he.1.1 he.1.2.2.1
  have hopen : IsOpen (points U\x.1.trace (τ x.1)) := U.isOpen.sdiff hclosed
  let D := win (points U\x.1.trace (τ x.1))
  have hD : points D=points U\x.1.trace (τ x.1) := hopen.interior_eq
  have hDU : D≤U := fun z hz=>(hD ▸ hz : z∈points U\x.1.trace (τ x.1)).1
  obtain ⟨ξ,hξ,hξG,hξC⟩ := exists_ambient_zb_law hU hDU
  letI := hξ
  let Q : Measure (Fld U) := ξ.map (fun T=>T+M x)
  haveI : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (measurable_add_fld (M x)).aemeasurable).2 inferInstance
  have hQChar (φ : Test U) : (∫ T,cis (T φ)∂Q)=charGaussian (M x φ) (greenCov (points D) φ φ) :=
    ambient_shift_char hξC (M x) φ
  obtain ⟨hW₀,_,hRN,_,W,hW,hWG,⟨MW,hMW,hEval⟩,c,hc0,hct,hSeam⟩ :=
    reverse_seam_law_with_proper hh G hK hKne hU hUne hm Lw hLw Lp hLp p (τ x.1) he hTK
      hMx hD hξG rfl hQChar
  letI := hW
  change (Q.map (restrictDist G.A)).withDensity (fun y=>(d y)⁻¹)=c • W.map (restrictDist G.A) at hSeam
  -- the conditional law and `Q` agree on `Z`
  have hKQ : (KK (R x)).map (restrictDist Z)=Q.map (restrictDist Z) := by
    haveI : IsProbabilityMeasure ((KK (R x)).map (restrictDist Z)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_restrictDist Z).aemeasurable).2 inferInstance
    haveI : IsProbabilityMeasure (Q.map (restrictDist Z)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_restrictDist Z).aemeasurable).2 inferInstance
    apply fld_measure_eq_of_comb_char
    intro c'
    have hm' : AEStronglyMeasurable (fun T : Fld Z=>cis (T (comb Z c'))) ((KK (R x)).map (restrictDist Z)) :=
      (N21_2.continuous_cis.measurable.comp (measurable_distOn_apply _)).aestronglyMeasurable
    have hm'' : AEStronglyMeasurable (fun T : Fld Z=>cis (T (comb Z c'))) (Q.map (restrictDist Z)) :=
      (N21_2.continuous_cis.measurable.comp (measurable_distOn_apply _)).aestronglyMeasurable
    rw [integral_map (measurable_restrictDist Z).aemeasurable hm',
      integral_map (measurable_restrictDist Z).aemeasurable hm'']
    simp only [restrictDist_apply]
    have hsupp : tsupport (testIncl Z U (comb Z c'))⊆x.1.exterior (τ x.1) := by
      have h1 : (testIncl Z U (comb Z c') : ℂ→ℝ)=(comb Z c' : ℂ→ℝ) := coe_testIncl hZU _
      rw [h1]
      exact ((comb Z c').tsupport_subset.trans inf_le_right).trans (compl_subset_exterior hK hc hTK)
    rw [hchar c' hsupp,hQChar,hD]
  -- the law on `A`
  have hdm : Measurable d := (Measure.measurable_rnDeriv _ _).comp (measurable_restrictDist G.Y)
  let ρ : Fld Z→ℝ≥0∞ := fun z=>
    ((P'.map (restrictDist G.Y)).rnDeriv (W'.map (restrictDist G.Y)) (restrictDist G.Y z))⁻¹
  have hρ : Measurable ρ := ((Measure.measurable_rnDeriv _ _).comp (measurable_restrictDist G.Y)).inv
  have hρd : (fun y : Fld G.A=>(d y)⁻¹)=ρ∘restrictDist Z := by
    funext y
    change _=((P'.map (restrictDist G.Y)).rnDeriv (W'.map (restrictDist G.Y))
      (restrictDist G.Y (restrictDist Z y)))⁻¹
    rw [InteractingSLE.GFF.restrictDist_restrictDist hYZ hZA]
    rfl
  have hmarg (μ : Measure (Fld U)) :
      ((μ.map (restrictDist G.A)).withDensity (fun y=>(d y)⁻¹)).map (restrictDist Z)=
        (μ.map (restrictDist Z)).withDensity ρ := by
    rw [hρd,map_withDensity_read (measurable_restrictDist Z) hρ,
      Measure.map_map (measurable_restrictDist Z) (measurable_restrictDist G.A)]
    congr 1
    exact congrArg (fun f=>μ.map f) (funext fun T=>InteractingSLE.GFF.restrictDist_restrictDist hZA hAU T)
  let KA := (KK (R x)).map (restrictDist G.A)
  let μ := c⁻¹ • KA.withDensity (fun y=>(d y)⁻¹)
  have hμZ : μ.map (restrictDist Z)=(W.map (restrictDist G.A)).map (restrictDist Z) := by
    rw [show μ=c⁻¹ • KA.withDensity (fun y=>(d y)⁻¹) from rfl,Measure.map_smul,hmarg,hKQ,←hmarg,
      hSeam,Measure.map_smul,smul_smul,ENNReal.inv_mul_cancel hc0 hct,one_smul]
    all_goals exact (measurable_restrictDist _).aemeasurable
  haveI : IsProbabilityMeasure (W.map (restrictDist G.A)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_restrictDist G.A).aemeasurable).2 inferInstance
  have hμ : IsProbabilityMeasure μ := ⟨by
    have h1 := congrArg (fun ν : Measure (Fld Z)=>ν univ) hμZ
    simp only [Measure.map_apply (measurable_restrictDist Z) MeasurableSet.univ,preimage_univ] at h1
    rw [h1,Measure.map_apply (measurable_restrictDist G.A) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  -- the glued law
  set L := G.planeGlue Lw with hLdef
  have hψA : points G.A∩tsupport (fun z=>1-G.J.ψ z)⊆points G.Y := fun z hz=>
    ⟨hz.1,G.J.ψcomplement hz.2⟩
  have hYE : G.Y≤G.E := fun z hz=>hz.2
  let θ (i : CoordJ) : Test G.Y :=
    cutoff_test_to_window (U:=G.A) (A:=G.Y) (contDiff_const.sub G.J.ψsmooth) hψA (comb G.A i)
  let glue : Fld G.A×Fld G.E→PlaneField := glue_field (U:=⊤) (A:=G.A) (E:=G.E) G.J.ψsmooth
    (inter_subset_right.trans (G.J.ψside.trans G.J.Binner)) (inter_subset_right.trans G.J.ψcomplement)
  have hglue : Measurable glue := measurable_glue_field _ _ _
  have hL (a : Fld G.A) : L a=(Lw (restrictDist G.Y a)).map (fun b=>glue (a,b)) := by
    change ((Kernel.id ×ₖ Lw.comap (restrictDist G.Y) (measurable_restrictDist G.Y)).map glue) a=_
    rw [Kernel.map_apply _ hglue,Kernel.prod_apply,Kernel.id_apply,Kernel.comap_apply,
      Measure.dirac_prod,Measure.map_map hglue measurable_prodMk_left]
    rfl
  let good (y : Fld G.Y) := ∀ᵐ b∂Lw y,∀ i : CoordJ,b (testIncl G.Y G.E (θ i))=y (θ i)
  have hgood : MeasurableSet {y | good y} := by
    have hS : MeasurableSet {q : Fld G.Y×Fld G.E | ∀ i : CoordJ,q.2 (testIncl G.Y G.E (θ i))=q.1 (θ i)} := by
      rw [show {q : Fld G.Y×Fld G.E | ∀ i : CoordJ,q.2 (testIncl G.Y G.E (θ i))=q.1 (θ i)}=
        ⋂ i : CoordJ,{q | q.2 (testIncl G.Y G.E (θ i))=q.1 (θ i)} by ext q;simp]
      exact MeasurableSet.iInter fun i=>measurableSet_eq_fun
        ((measurable_distOn_apply _).comp measurable_snd) ((measurable_distOn_apply _).comp measurable_fst)
    have hf := Kernel.measurable_kernel_prodMk_left (κ:=Lw) hS.compl
    have heq : {y | good y}=(fun y=>Lw y (Prod.mk y ⁻¹'
        {q : Fld G.Y×Fld G.E | ∀ i : CoordJ,q.2 (testIncl G.Y G.E (θ i))=q.1 (θ i)}ᶜ))⁻¹' {0} := by
      ext y
      exact ae_iff
    rw [heq]
    exact hf (measurableSet_singleton 0)
  -- what retention of the observation says, coordinate by coordinate
  have hsum (a : Fld G.A) (b : Fld G.E) (i : CoordJ) :
      (restrictDist G.A (glue (a,b)) (comb G.A i)=a (comb G.A i))↔
        b (testIncl G.Y G.E (θ i))=a (testIncl G.Y G.A (θ i)) := by
    let cψ := cutoff_test_to_window (U:=(⊤:Window)) (A:=G.A) G.J.ψsmooth
      (inter_subset_right.trans (G.J.ψside.trans G.J.Binner)) (testIncl G.A ⊤ (comb G.A i))
    let cθ := cutoff_test_to_window (U:=(⊤:Window)) (A:=G.E) (contDiff_const.sub G.J.ψsmooth)
      (inter_subset_right.trans G.J.ψcomplement) (testIncl G.A ⊤ (comb G.A i))
    have h1 : restrictDist G.A (glue (a,b)) (comb G.A i)=a cψ+b cθ := by
      rw [restrictDist_apply]
      rfl
    have hco : (testIncl G.A ⊤ (comb G.A i) : ℂ→ℝ)=(comb G.A i : ℂ→ℝ) := coe_testIncl le_top _
    have h2 : cθ=testIncl G.Y G.E (θ i) := by
      apply DFunLike.coe_injective
      rw [coe_testIncl hYE]
      funext z
      change testIncl G.A ⊤ (comb G.A i) z*(1-G.J.ψ z)=comb G.A i z*(1-G.J.ψ z)
      rw [hco]
    have h3 : comb G.A i=cψ+testIncl G.Y G.A (θ i) := by
      apply DFunLike.coe_injective
      funext z
      change comb G.A i z=cψ z+testIncl G.Y G.A (θ i) z
      rw [coe_testIncl G.Y_A]
      change comb G.A i z=testIncl G.A ⊤ (comb G.A i) z*G.J.ψ z+comb G.A i z*(1-G.J.ψ z)
      rw [hco]
      ring
    rw [h1,h2]
    have h4 : a (comb G.A i)=a cψ+a (testIncl G.Y G.A (θ i)) := by
      rw [←map_add,←h3]
    rw [h4]
    exact add_right_inj _
  have hext (a a' : Fld G.A) (h : ∀ i : CoordJ,a' (comb G.A i)=a (comb G.A i)) : a'=a := by
    apply fld_ext
    intro φ
    obtain ⟨cc,hcc⟩ := exists_comb_tendsto φ
    have h1 := (a'.continuous.tendsto φ).comp hcc
    have h2 := (a.continuous.tendsto φ).comp hcc
    exact tendsto_nhds_unique (h1.congr fun n=>h (cc n)) h2
  have hYa (a : Fld G.A) (i : CoordJ) : restrictDist G.Y a (θ i)=a (testIncl G.Y G.A (θ i)) :=
    restrictDist_apply _ _ _
  haveI := hμ
  have hWA : ∀ᵐ a∂W.map (restrictDist G.A),∀ᵐ ω∂L a,restrictDist G.A ω=a := by
    have h1 := resample_retains_observation (P:=W.map (restrictDist G.A)) (Q:=W) (H:=id)
      (G:=restrictDist G.A) measurable_id (measurable_restrictDist G.A)
      (by rw [Measure.map_id]) L hWG
    exact Measure.ae_ae_of_ae_compProd h1
  have hgW : ∀ᵐ a∂W.map (restrictDist G.A),good (restrictDist G.Y a) := by
    filter_upwards [hWA] with a ha
    rw [hL] at ha
    have hb := ae_of_ae_map (hglue.comp measurable_prodMk_left).aemeasurable ha
    filter_upwards [hb] with b hb i
    rw [hYa]
    exact (hsum a b i).1 (by
      have hb' : restrictDist G.A (glue (a,b))=a := hb
      rw [hb'])
  have hgμ : ∀ᵐ a∂μ,good (restrictDist G.Y a) := by
    have hfac : (restrictDist G.Y : Fld G.A→Fld G.Y)=restrictDist G.Y∘restrictDist Z :=
      funext fun a=>(InteractingSLE.GFF.restrictDist_restrictDist hYZ hZA a).symm
    have hmY : μ.map (restrictDist G.Y)=(W.map (restrictDist G.A)).map (restrictDist G.Y) := by
      rw [hfac,←Measure.map_map (measurable_restrictDist G.Y) (measurable_restrictDist Z),
        ←Measure.map_map (measurable_restrictDist G.Y) (measurable_restrictDist Z),hμZ]
    have h1 : ∀ᵐ y∂(W.map (restrictDist G.A)).map (restrictDist G.Y),good y :=
      (ae_map_iff (measurable_restrictDist G.Y).aemeasurable hgood).2 hgW
    rw [←hmY] at h1
    exact ae_of_ae_map (measurable_restrictDist G.Y).aemeasurable h1
  have hret : ∀ᵐ a∂μ,∀ᵐ ω∂L a,restrictDist G.A ω=a := by
    filter_upwards [hgμ] with a ha
    rw [hL]
    refine (ae_map_iff (hglue.comp measurable_prodMk_left).aemeasurable
      (measurableSet_eq_fun (measurable_restrictDist G.A) measurable_const)).2 ?_
    filter_upwards [ha] with b hb
    apply hext
    intro i
    exact (hsum a b i).2 ((hb i).trans (hYa a i))
  -- the new law
  let W₁ : Measure PlaneField := μ.bind L
  have hW₁a (S : Set PlaneField) (hS : MeasurableSet S) : W₁ S=∫⁻ a,L a S∂μ :=
    Measure.bind_apply hS L.measurable.aemeasurable
  haveI hW₁ : IsProbabilityMeasure W₁ := ⟨by
    rw [hW₁a _ MeasurableSet.univ]
    simp⟩
  have hpairm : Measurable (fun ω : PlaneField=>(restrictDist G.A ω,ω)) :=
    (measurable_restrictDist G.A).prodMk measurable_id
  have hpair : W₁.map (fun ω=>(restrictDist G.A ω,ω))=μ ⊗ₘ L := by
    ext S hS
    rw [Measure.map_apply hpairm hS,hW₁a _ (hpairm hS),Measure.compProd_apply hS]
    refine lintegral_congr_ae ?_
    filter_upwards [hret] with a ha
    refine measure_congr ?_
    filter_upwards [ha] with ω hω
    change ((restrictDist G.A ω,ω)∈S)=((a,ω)∈S)
    rw [hω]
  have hW₁A : W₁.map (restrictDist G.A)=μ := by
    have h1 := congrArg (Measure.map Prod.fst) hpair
    rw [Measure.map_map measurable_fst hpairm] at h1
    change _=(μ ⊗ₘ L).fst at h1
    rw [Measure.fst_compProd] at h1
    exact h1
  have hW₁G : Given W₁ (restrictDist G.A) id L :=
    given_of_compProd_ae (measurable_restrictDist G.A).aemeasurable measurable_id.aemeasurable L
      (by rw [hW₁A];exact hpair)
  have hWbind (S : Set PlaneField) (hS : MeasurableSet S) : W S=∫⁻ a,L a S∂W.map (restrictDist G.A) := by
    have h1 := hWG.2.2.2.2 univ S MeasurableSet.univ hS
    simp only [mem_univ,true_and,preimage_univ,Measure.restrict_univ,id_eq,setOf_mem_eq] at h1
    rw [h1,lintegral_map (L.measurable_coe hS) (measurable_restrictDist G.A)]
  have hE : ∀ φ : PlaneTest,tsupport φ⊆Kᶜ→W₁.map (fun g=>g φ)=W.map (fun g=>g φ) := by
    intro φ hφ
    have hfm : Measurable (fun g : PlaneField=>g φ) := measurable_distOn_apply _
    ext S hS
    rw [Measure.map_apply hfm hS,Measure.map_apply hfm hS,hW₁a _ (hfm hS),hWbind _ (hfm hS)]
    have hψZ : points (⊤:Window)∩tsupport G.J.ψ⊆points G.A :=
      inter_subset_right.trans (G.J.ψside.trans G.J.Binner)
    let χA := cutoff_test_to_window (U:=(⊤:Window)) (A:=G.A) G.J.ψsmooth hψZ φ
    have hχs : tsupport (χA : ℂ→ℝ)⊆points Z := fun z hz=>
      ⟨χA.tsupport_subset hz,hφ (tsupport_mul_subset_left (f:=(φ:ℂ→ℝ)) (g:=G.J.ψ) hz)⟩
    let χ : Test Z := ⟨χA,χA.contDiff,χA.hasCompactSupport,hχs⟩
    have hχ : testIncl Z G.A χ=χA := by
      apply DFunLike.coe_injective
      rw [coe_testIncl hZA]
      rfl
    let β := cutoff_test_to_window (U:=(⊤:Window)) (A:=G.E) (contDiff_const.sub G.J.ψsmooth)
      (inter_subset_right.trans G.J.ψcomplement) φ
    let g (z : Fld Z) : ℝ≥0∞ := Lw (restrictDist G.Y z) {b | z χ+b β∈S}
    have hg : Measurable g := by
      have hT : MeasurableSet {q : Fld Z×Fld G.E | q.1 χ+q.2 β∈S} :=
        (((measurable_distOn_apply χ).comp measurable_fst).add
          ((measurable_distOn_apply β).comp measurable_snd)) hS
      exact Kernel.measurable_kernel_prodMk_left
        (κ:=Lw.comap (restrictDist G.Y) (measurable_restrictDist G.Y)) hT
    have hLg (a : Fld G.A) : L a ((fun h : PlaneField=>h φ)⁻¹' S)=g (restrictDist Z a) := by
      rw [hL,Measure.map_apply (show Measurable (fun b=>glue (a,b)) from hglue.comp measurable_prodMk_left) (hfm hS)]
      change Lw (restrictDist G.Y a) _=Lw (restrictDist G.Y (restrictDist Z a)) _
      rw [InteractingSLE.GFF.restrictDist_restrictDist hYZ hZA]
      congr 1
      ext b
      change a χA+b β∈S↔restrictDist Z a χ+b β∈S
      rw [restrictDist_apply,hχ]
    simp only [hLg]
    rw [←lintegral_map hg (measurable_restrictDist Z),←lintegral_map hg (measurable_restrictDist Z),hμZ]
  refine ⟨hW₀,hRN,W₁,hW₁,hW₁G,⟨MW,hMx.1,hMW,fun φ hφ=>(hE φ hφ).trans (hEval φ)⟩,c,hc0,hct,?_⟩
  change KA.withDensity (fun y=>(d y)⁻¹)=c • W₁.map (restrictDist G.A)
  rw [hW₁A,show μ=c⁻¹ • KA.withDensity (fun y=>(d y)⁻¹) from rfl,smul_smul,
    ENNReal.mul_inv_cancel hc0 hct,one_smul]

/-- `reverse_exit_given_of_seam` when the fibers are Gaussian only on tests off a compact set. -/
theorem given_of_seam_ext {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Window} {p : Seed}
    {K : Set ℂ} (hK : IsCompact K) {χ : ℂ→ℝ} (hχ : smooth χ) (hχK : tsupport χ⊆Kᶜ)
    {Θ : Set ℂ} (hΘK : Θ⊆Kᶜ) (hχΘ : ∀ z∈Θ,χ z=1)
    {R : Ω→PlaneRay} (hR : Measurable R) (hCont : ∀ᵐ x∂P,R x∈planeCont)
    {F : Ω→Fld A} (hF : Measurable F) {H : Ω→MarkedHistory}
    (hH : Measurable H) {KK : Kernel MarkedHistory (Fld A)}
    [IsMarkovKernel KK] (hKK : Given P H F KK)
    (L : Kernel (Fld A) PlaneField) [IsMarkovKernel L]
    {d : Fld A→ℝ≥0∞} (hd : Measurable d) {τ : PlaneRay→ℝ}
    (hTK : ∀ᵐ x∂P,(R x).trace (τ (R x))⊆K)
    (hObs : H=ᵐ[P] fun x=>(τ (R x),(R x).absolute (τ (R x))))
    (hSeam : ∀ᵐ x∂P,∃ W : Measure PlaneField,IsProbabilityMeasure W ∧ Given W (restrictDist A) id L ∧
      (∃ M : PlaneField,(R x).hasBanks p (τ (R x)) ∧ Represents M ((R x).outside (τ (R x))) ((R x).mean p (τ (R x))) ∧
        ∀ φ : PlaneTest,tsupport φ⊆Kᶜ→
          W.map (fun g=>g φ)=gaussianReal (M φ) (greenCov ((R x).outside (τ (R x))) φ φ).toNNReal) ∧
      ∃ c : ℝ≥0∞,c≠0 ∧ c≠∞ ∧ (KK (H x)).withDensity d=c • W.map (restrictDist A)) :
    let T := P.withDensity (d∘F)
    ∀ _ : SigmaFinite T,
    let Jraw := T ⊗ₘ L.comap F hF
    let I := fun x : Ω×PlaneField=>(R x.1,x.2)
    let J := Jraw.map I
    ∀ _ : SigmaFinite J,
    AEMeasurable τ (J.map Prod.fst) →
    let H' := markedObservation τ
    SigmaFinite (J.map H') ∧
    ∃ N : Kernel MarkedHistory PlaneField,∃ _ : IsMarkovKernel N,∃ M : MarkedHistory→PlaneField,
      Measurable M ∧ Given J H' Prod.snd N ∧
      (∀ φ : PlaneTest,tsupport φ⊆Θ→∀ᵐ x∂J,(N (H' x)).map (fun g=>g φ)=gaussianReal (M (H' x) φ)
        (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal) ∧
      ∀ᵐ x∂J,x.1.hasBanks p (τ x.1) ∧ Represents (M (H' x)) Θ (x.1.mean p (τ x.1)) := by
  intro T hT Jraw I J hJ hτ H'
  letI := hT
  letI := hJ
  have hI : Measurable I := (hR.comp measurable_fst).prodMk measurable_snd
  let S (x : Ω) (W : Measure PlaneField) := ∃ M : PlaneField,(R x).hasBanks p (τ (R x)) ∧
    Represents M ((R x).outside (τ (R x))) ((R x).mean p (τ (R x))) ∧
    ∀ φ : PlaneTest,tsupport φ⊆Kᶜ→
      W.map (fun g=>g φ)=gaussianReal (M φ) (greenCov ((R x).outside (τ (R x))) φ φ).toNNReal
  obtain ⟨N,hN,hNG,hS,hFin⟩ := candidate_fiber_of_pathwise_seam hH hF hKK
    (measurable_restrictDist A) L hd S hSeam
  letI := hN
  have hTac : T≪P := withDensity_absolutelyContinuous _ _
  have hJfst : Jraw.map Prod.fst=T := Measure.fst_compProd _ _
  have hLift {q : Ω→Prop} (hq : ∀ᵐ x∂P,q x) : ∀ᵐ x∂Jraw,q x.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hJfst.symm ▸ hTac.ae_le hq)
  have hcI : ∀ᵐ x∂Jraw,(I x).1∈planeCont := hLift hCont
  have hJc : ∀ᵐ x∂J,x.1∈planeCont :=
    (ae_map_iff hI.aemeasurable (measurableSet_planeCont.preimage measurable_fst)).2 hcI
  have hH' : AEMeasurable H' J := by
    have ht := hτ.comp_aemeasurable measurable_fst.aemeasurable
    exact ht.prodMk (aemeasurable_absolute measurable_fst hJc ht)
  have he : H∘Prod.fst=ᵐ[Jraw] H'∘I := hLift hObs
  have hFin' : SigmaFinite (J.map H') := by
    change SigmaFinite ((Jraw.map I).map H')
    rw [AEMeasurable.map_map_of_aemeasurable hH' hI.aemeasurable,Measure.map_congr he.symm]
    exact hFin
  have hGiven' : Given J H' Prod.snd N := N20_0.given_map_of_comp hI hH'
    measurable_snd.aemeasurable N.measurable (RMk.given_congr hNG he EventuallyEq.rfl)
  have hPathwise : ∀ᵐ x∂J,x.1.trace (τ x.1)⊆K ∧ ∃ M : PlaneField,x.1.hasBanks p (τ x.1) ∧
      Represents M (x.1.outside (τ x.1)) (x.1.mean p (τ x.1)) ∧
      ∀ φ : PlaneTest,tsupport φ⊆Kᶜ→
        (N (H' x)).map (fun g=>g φ)=gaussianReal (M φ) (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal := by
    apply ae_map_continuous_pair_sigmaFinite hI.aemeasurable hcI
    filter_upwards [hLift hS,he,hLift hTK] with x hx hr htr
    obtain ⟨M,hBanks,hRep,hEval⟩ := hx
    exact ⟨htr,M,hBanks,hRep,fun φ hφ=>by
      change (N ((H'∘I) x)).map _=_
      rw [←hr]
      exact hEval φ hφ⟩
  let O := offK hK
  let NO := N.map (restrictDist O)
  letI : IsMarkovKernel NO := Kernel.IsMarkovKernel.map _ (measurable_restrictDist O)
  have hsub : points (⊤:Window)∩tsupport χ⊆points O := inter_subset_right.trans hχK
  let cut : PlaneTest→L[ℝ] Test O := cutoff_test_to_window (U:=(⊤:Window)) (A:=O) hχ hsub
  let M (z : MarkedHistory) : PlaneField := (kernelMean O NO z).comp cut
  have hM : Measurable M := by
    apply measurable_distOn_iff.2
    intro φ
    exact (measurable_distOn_apply (cut φ)).comp (measurable_kernelMean O NO)
  have hread : ∀ᵐ x∂J,∃ MW : PlaneField,x.1.hasBanks p (τ x.1) ∧
      (∀ φ : PlaneTest,tsupport φ⊆Θ→M (H' x) φ=MW φ ∧ (MW φ=∫ z,x.1.mean p (τ x.1) z*φ z) ∧
        (N (H' x)).map (fun g=>g φ)=gaussianReal (MW φ) (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal) := by
    filter_upwards [hPathwise] with x hx
    obtain ⟨htr,MW,hBanks,hRep,hEval⟩ := hx
    have hmean : kernelMean O NO (H' x)=restrictDist O MW := by
      refine kernelMean_eq_of_gaussian_eval NO (H' x) (restrictDist O MW) (x.1.outside (τ x.1)) (fun i=>?_)
      have hco : (testIncl O ⊤ (comb O i) : ℂ→ℝ)=(comb O i : ℂ→ℝ) := coe_testIncl le_top _
      rw [show NO (H' x)=(N (H' x)).map (restrictDist O) from Kernel.map_apply _ (measurable_restrictDist O) _,
        Measure.map_map (measurable_distOn_apply _) (measurable_restrictDist O)]
      have hf : (fun g : Fld O=>g (comb O i))∘restrictDist O=
          fun g : PlaneField=>g (testIncl O ⊤ (comb O i)) :=
        funext fun g=>restrictDist_apply _ _ _
      rw [hf,hEval _ (by rw [hco];exact (comb O i).tsupport_subset),restrictDist_apply,hco]
    refine ⟨MW,hBanks,fun φ hφ=>?_⟩
    have hcut : testIncl O ⊤ (cut φ)=φ := by
      apply DFunLike.coe_injective
      rw [coe_testIncl (le_top : O≤⊤)]
      funext z
      change φ z*χ z=φ z
      by_cases hz : z∈tsupport φ
      · rw [hχΘ z (hφ hz),mul_one]
      · rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]
    have hout : tsupport φ⊆x.1.outside (τ x.1) := fun z hz hzt=>hΘK (hφ hz) (htr hzt)
    refine ⟨?_,hRep φ hout,hEval φ (hφ.trans hΘK)⟩
    change kernelMean O NO (H' x) (cut φ)=MW φ
    rw [hmean,restrictDist_apply,hcut]
  refine ⟨hFin',N,hN,M,hM,hGiven',?_,?_⟩
  · intro φ hφ
    filter_upwards [hread] with x hx
    obtain ⟨MW,_,hMW⟩ := hx
    obtain ⟨h1,_,h3⟩ := hMW φ hφ
    rw [h1]
    exact h3
  · filter_upwards [hread] with x hx
    obtain ⟨MW,hBanks,hMW⟩ := hx
    refine ⟨hBanks,fun φ hφ=>?_⟩
    obtain ⟨h1,h2,_⟩ := hMW φ hφ
    exact h1.trans h2

theorem transferExt : TransferExt := by
  intro Ω _ P _ h hh p U V m hU hV K hK hKc hKU hc G
  have hUne : (points U).Nonempty := ⟨0,hU.2.2.1⟩
  have hKne : K.Nonempty := ⟨0,hKc (subset_closure hV.1)⟩
  obtain ⟨Lw,hLw,Lp,hLp,hLwG,hLpG⟩ := exists_fixed_seam_kernels hh.1 G hU.1.2 hU.2.2.2.2
  letI := hLw
  letI := hLp
  let W₀ := (P.prod volume).map (model 1 h)
  let P₀ := gffLaw U m
  have hm : LocallyIntegrableOn m (points U) := (continuousOn_of_harmonic hU.2.2.2.2).locallyIntegrableOn U.isOpen.measurableSet
  letI : IsProbabilityMeasure P₀ := isProbabilityMeasure_gffLaw hU.1.2 hm
  let W := W₀.map (restrictDist G.A)
  let Q := P₀.map (restrictDist G.A)
  haveI : SigmaFinite W := sigmaFinite_local_unpinned hh.1.measurable (G.A_nonempty hKne)
  have hWne : (points G.W).Nonempty := (G.A_nonempty hKne).mono G.A_W
  have hEq₁ := proper_equiv_ref hU.1.2 hU.2.2.2.2
    (fun z hz=>G.WU.2 (subset_closure hz)) G.AW.1 G.AW.2 hWne
  have hEq₂ := unpinned_local_equiv G.Wbounded hWne G.AW hh.1
  change Equivalent ((gffLaw U m).map (restrictField G.A)) ((gffLaw G.W (fun _=>0)).map (restrictField G.A)) at hEq₁
  rw [show (restrictField (U:=U) G.A)=restrictDist G.A from funext (restrictField_eq G.A_U),
    show (restrictField (U:=G.W) G.A)=restrictDist G.A from funext (restrictField_eq G.A_W)] at hEq₁
  have hEq : Equivalent Q W := ⟨hEq₁.1.trans hEq₂.2,hEq₂.1.trans hEq₁.2⟩
  let dY : Fld G.Y→ℝ≥0∞ := (Q.map (restrictDist G.Y)).rnDeriv (W.map (restrictDist G.Y))
  refine ⟨dY,Measure.measurable_rnDeriv _ _,fun J hJ=>?_⟩
  letI := hJ.1.1
  have hJc := continuous_exterior hJ
  have hField : J.map Prod.snd=P₀ := proper_field_marginal hm hU.1.2 hJ.1
  let d : Fld G.A→ℝ≥0∞ := dY∘restrictDist G.Y
  have hd : Measurable d := (Measure.measurable_rnDeriv _ _).comp (measurable_restrictDist _)
  let E (x : ExitPair U) : PlaneCode×Fld U := (encodePlane x.1,x.2)
  let D (x : PlaneCode×Fld U) : ExitPair U := (decodePlane x.1,x.2)
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  let B := J.map E
  have hBD : B.map D=J := by
    have hDE : D∘E=ᵐ[J] id := hJc.mono fun x hx=>by
      change (decodePlane (encodePlane x.1),x.2)=x
      exact Prod.ext (decodePlane_encode hx) rfl
    rw [Measure.map_map hD hE,Measure.map_congr hDE,Measure.map_id]
  haveI : IsProbabilityMeasure B := (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).2 inferInstance
  let R (z : PlaneCode×Fld U) := (D z).1
  let F (z : PlaneCode×Fld U) := restrictDist G.A (D z).2
  have hR : Measurable R := measurable_fst.comp hD
  have hF : Measurable F := (measurable_restrictDist G.A).comp (measurable_snd.comp hD)
  have hBc : ∀ᵐ z∂B,R z∈planeCont := ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hJc)
  have hObs : B.map F=Q := by
    change B.map ((restrictDist G.A∘Prod.snd)∘D)=Q
    rw [←Measure.map_map ((measurable_restrictDist G.A).comp measurable_snd) hD,hBD,
      ←Measure.map_map (measurable_restrictDist G.A) measurable_snd,hField]
  have hBRay : B.map R=J.map Prod.fst := by
    change B.map (Prod.fst∘D)=_
    rw [←Measure.map_map measurable_fst hD,hBD]
  have hRayGeom : ∀ᵐ e∂J.map Prod.fst,e∈planeCont ∧ e.stoppedAt V := by
    rw [←hBRay]
    exact ae_map_continuous_ray_sigmaFinite hR.aemeasurable hBc
      (ae_of_ae_map hD.aemeasurable (hBD.symm ▸ (hJc.and (hJ.2.1.mono fun x hx=>hx.1))))
  let τ₀ (e : PlaneRay) := min 0 (e.exitTime V)
  have hτ₀ : exitStop V J τ₀ := ⟨exit_clock_recordStop hRayGeom 0,ae_of_all _ fun _=>min_le_right _ _⟩
  obtain ⟨_,_,_,K₀,_,_,hCert₀⟩ := certificates_ext hh hK G hV hKc hKU hc hU.1.2 hUne hU.2.2.2.2 Lw hLwG Lp hLpG hJ hτ₀
  obtain ⟨x,hx⟩ := hCert₀.exists
  have hLwFull : Given W₀ (restrictDist G.A) id (G.planeGlue Lw) := hx.1
  have hRN : Q.rnDeriv W=ᵐ[W] d := hx.2.1
  have hRNQ : Q.rnDeriv W=ᵐ[Q] d := hEq.1.ae_le hRN
  have hRNB : Q.rnDeriv W=ᵐ[B.map F] d := hObs.symm ▸ hRNQ
  have hDensity : (fun x=>(d (F x))⁻¹)=ᵐ[B] (fun x=>(Q.rnDeriv W (F x))⁻¹) :=
    (ae_of_ae_map hF.aemeasurable hRNB).mono fun x hx=>congrArg Inv.inv hx.symm
  let T := B.withDensity ((fun y=>(d y)⁻¹)∘F)
  have hTeq : T=B.withDensity ((fun y=>(Q.rnDeriv W y)⁻¹)∘F) := withDensity_congr_ae hDensity
  obtain ⟨hT,hTEq,hTmap⟩ := reverse_observation_tilt hF (show Equivalent (B.map F) W from hObs.symm ▸ hEq)
  rw [hObs,←hTeq] at hT hTEq hTmap
  letI := hT
  let Jraw := T ⊗ₘ (G.planeGlue Lw).comap F hF
  let I (z : (PlaneCode×Fld U)×PlaneField) : PlaneRay×PlaneField := (R z.1,z.2)
  let S := Jraw.map I
  have hIm : Measurable I := (hR.comp measurable_fst).prodMk measurable_snd
  have hSfield : S.map Prod.snd=W₀ := by
    rw [Measure.map_map measurable_snd hIm]
    exact given_resample_marginal hF (measurable_restrictDist G.A) (G.planeGlue Lw) hLwFull hTmap
  haveI : SigmaFinite W₀ := sigmaFinite_unpinned_model hh.1.measurable mass_entrancePlaneAnchor
  haveI : SigmaFinite S := by apply SigmaFinite.of_map _ measurable_snd.aemeasurable;rw [hSfield];infer_instance
  have hSfst : Jraw.map Prod.fst=T := Measure.fst_compProd _ _
  haveI : SigmaFinite Jraw := by apply SigmaFinite.of_map _ measurable_fst.aemeasurable;rw [hSfst];infer_instance
  have hSRay : S.map Prod.fst=T.map R := by
    rw [Measure.map_map measurable_fst hIm]
    change Jraw.map (R∘Prod.fst)=_
    rw [←Measure.map_map hR measurable_fst,hSfst]
  have hRayEq : Equivalent (S.map Prod.fst) (J.map Prod.fst) := by
    rw [hSRay,←hBRay]
    exact ⟨hTEq.1.map hR,hTEq.2.map hR⟩
  have hLift {q : ExitPair U→Prop} (hq : ∀ᵐ x∂J,q x) :
      ∀ᵐ z∂Jraw,q (D z.1) := ae_of_ae_map measurable_fst.aemeasurable
        (hSfst.symm ▸ hTEq.1.ae_le (ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hq)))
  have hIc : ∀ᵐ z∂Jraw,(I z).1∈planeCont := hLift hJc
  have hSgeo : ∀ᵐ x∂S,x.1.stoppedAt V ∧ x.1.admissibleTo (x.1.exitTime V) ∧
      (p.ρ=0→x.1.passiveTo (x.1.exitTime V)) :=
    ae_map_continuous_pair_sigmaFinite hIm.aemeasurable hIc (hLift hJ.2.1)
  have hRet : ∀ᵐ z∂Jraw,restrictDist G.A z.2=F z.1 :=
    resample_retains_observation hF (measurable_restrictDist G.A) hTmap (G.planeGlue Lw) hLwFull
  let A₀ (z : ExitPair U) := (z.1,restrictDist G.A z.2)
  let A₁ (z : PlaneRay×PlaneField) := (z.1,restrictDist G.A z.2)
  have hA₀ : Measurable A₀ := measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
  have hA₁ : Measurable A₁ := measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
  let Jr := J.map A₀
  have hBr : B.map (fun z=>(R z,F z))=Jr := by
    change B.map (A₀∘D)=_
    rw [←Measure.map_map hA₀ hD,hBD]
  have hSr : S.map A₁=T.map (fun z=>(R z,F z)) := by
    rw [Measure.map_map hA₁ hIm]
    have he : A₁∘I=ᵐ[Jraw] (fun z=>(R z.1,F z.1)) := hRet.mono fun z hz=>by
      change (R z.1,restrictDist G.A z.2)=(R z.1,F z.1)
      exact Prod.ext rfl hz
    rw [Measure.map_congr he]
    change Jraw.map ((fun z=>(R z,F z))∘Prod.fst)=_
    rw [←Measure.map_map (hR.prodMk hF) measurable_fst,hSfst]
  have hSr' : S.map A₁=Jr.withDensity ((fun y=>(d y)⁻¹)∘Prod.snd) := by
    rw [hSr]
    change (B.withDensity (((fun y=>(d y)⁻¹)∘Prod.snd)∘fun z=>(R z,F z))).map (fun z=>(R z,F z))=_
    have hInv : Measurable ((fun y : Fld G.A=>(d y)⁻¹)∘(Prod.snd : PlaneRay×Fld G.A→Fld G.A)) := hd.inv.comp measurable_snd
    rw [map_withDensity_read (P:=B) (hR.prodMk hF) hInv,hBr]
  have hPos : ∀ᵐ y∂Q,d y≠0 := by
    apply hEq.1.ae_le
    filter_upwards [hRN,Measure.rnDeriv_pos' hEq.2] with y hy hz
    rw [←hy]
    exact hz.ne'
  have hTop : ∀ᵐ y∂Q,d y≠∞ := by
    apply hEq.1.ae_le
    filter_upwards [hRN,Measure.rnDeriv_lt_top Q W] with y hy hz
    rw [←hy]
    exact hz.ne
  have hJrQ : Jr.map Prod.snd=Q := by
    rw [show Jr=J.map A₀ from rfl,Measure.map_map measurable_snd hA₀]
    change J.map (restrictDist G.A∘Prod.snd)=_
    rw [←Measure.map_map (measurable_restrictDist G.A) measurable_snd,hField]
  have hJrPos : ∀ᵐ z∂Jr,(d z.2)⁻¹≠0 :=
    ae_of_ae_map measurable_snd.aemeasurable (hJrQ.symm ▸ hTop.mono fun _ hz=>ENNReal.inv_ne_zero.2 hz)
  have hJrTop : ∀ᵐ z∂Jr,(d z.2)⁻¹≠∞ :=
    ae_of_ae_map measurable_snd.aemeasurable (hJrQ.symm ▸ hPos.mono fun _ hz=>ENNReal.inv_ne_top.2 hz)
  have hRecover : (S.map A₁).withDensity (d∘Prod.snd)=Jr := by
    rw [hSr']
    have hInv : Measurable ((fun y : Fld G.A=>(d y)⁻¹)∘(Prod.snd : PlaneRay×Fld G.A→Fld G.A)) := hd.inv.comp measurable_snd
    have he := withDensity_inv_same hInv hJrPos hJrTop
    change (Jr.withDensity ((fun y=>(d y)⁻¹)∘Prod.snd)).withDensity (fun z=>(d z.2))=Jr
    simpa only [Function.comp_apply,inv_inv] using he
  have hr := G.pos
  have hΘ : (cthickening (4*G.r) K)ᶜ⊆Kᶜ := compl_subset_compl.2 (self_subset_cthickening K)
  refine ⟨S,⟨inferInstance,hSgeo,?_⟩,hSfield,?_⟩
  swap
  · let g : PlaneRay×Fld G.A→PlaneRay×Fld G.Y := fun z=>(z.1,restrictDist G.Y z.2)
    have hg : Measurable g := measurable_fst.prodMk ((measurable_restrictDist G.Y).comp measurable_snd)
    have hco (z : Fld U) : restrictDist G.Y (restrictDist G.A z)=restrictDist G.Y z :=
      InteractingSLE.GFF.restrictDist_restrictDist G.Y_A G.A_U z
    have hco' (z : PlaneField) : restrictDist G.Y (restrictDist G.A z)=restrictDist G.Y z :=
      InteractingSLE.GFF.restrictDist_restrictDist G.Y_A le_top z
    have h1 : (S.map A₁).map g=S.map (fun z=>(z.1,restrictDist G.Y z.2)) := by
      rw [Measure.map_map hg hA₁]
      exact congrArg (fun f=>S.map f) (funext fun z=>Prod.ext rfl (hco' z.2))
    have h2 : Jr.map g=J.map (fun z=>(z.1,restrictDist G.Y z.2)) := by
      rw [show Jr=J.map A₀ from rfl,Measure.map_map hg hA₀]
      exact congrArg (fun f=>J.map f) (funext fun z=>Prod.ext rfl (hco z.2))
    rw [←h1,←h2,←hRecover,←map_withDensity_read hg
      ((Measure.measurable_rnDeriv _ _).comp measurable_snd)]
    rfl
  intro τ hτ hbound
  have hRayBound : ∀ᵐ e∂S.map Prod.fst,τ e≤e.exitTime V := by
    rw [Measure.map_map measurable_fst hIm]
    exact ae_map_continuous_ray_sigmaFinite (hR.comp measurable_fst).aemeasurable hIc
      (ae_of_ae_map hIm.aemeasurable hbound)
  have hJbound : ∀ᵐ x∂J,τ x.1≤x.1.exitTime V :=
    ae_of_ae_map measurable_fst.aemeasurable (hRayEq.2.ae_le hRayBound)
  obtain ⟨H,hH,hHR,KK,hKK,hGiven,hCert⟩ := certificates_ext hh hK G hV hKc hKU hc hU.1.2 hUne hU.2.2.2.2 Lw hLwG Lp hLpG hJ
    (τ:=τ) ⟨recordStop_mono_ac hRayEq.2 hτ,hJbound⟩
  letI := hKK
  have hGivenB := given_sigmaFinite_pull hD hH measurable_snd KK (hBD.symm ▸ hGiven)
  let K' := KK.map (restrictDist G.A)
  letI : IsMarkovKernel K' := Kernel.IsMarkovKernel.map _ (measurable_restrictDist G.A)
  have hGivenB' := N20_0.given_kernel_congr
    (N29_2.given_comp_output hGivenB (measurable_restrictDist G.A))
    (ae_of_all _ fun z=>(Kernel.map_apply KK (measurable_restrictDist G.A) z).symm)
  have hHR' : H=ᵐ[B.map D] (fun x : ExitPair U=>(τ x.1,x.1.absolute (τ x.1))) := hBD.symm ▸ hHR
  have hObsH : H∘D=ᵐ[B] fun x=>(τ (R x),(R x).absolute (τ (R x))) :=
    ae_of_ae_map hD.aemeasurable hHR'
  have hPath : ∀ᵐ x∂B,∃ W₁ : Measure PlaneField,IsProbabilityMeasure W₁ ∧
      Given W₁ (restrictDist G.A) id (G.planeGlue Lw) ∧
      (∃ M : PlaneField,(R x).hasBanks p (τ (R x)) ∧ Represents M ((R x).outside (τ (R x))) ((R x).mean p (τ (R x))) ∧
        ∀ φ : PlaneTest,tsupport φ⊆Kᶜ→
          W₁.map (fun g=>g φ)=gaussianReal (M φ) (greenCov ((R x).outside (τ (R x))) φ φ).toNNReal) ∧
      ∃ c : ℝ≥0∞,c≠0 ∧ c≠∞ ∧ (K' ((H∘D) x)).withDensity (fun y=>(d y)⁻¹)=c • W₁.map (restrictDist G.A) := by
    filter_upwards [ae_of_ae_map hD.aemeasurable (hBD.symm ▸ hCert)] with x hx
    obtain ⟨_,_,W₁,hW₁,hL₁,hM,c,hc0,hct,hSeam⟩ := hx
    exact ⟨W₁,hW₁,hL₁,hM,c,hc0,hct,by
      rw [show K'=KK.map (restrictDist G.A) from rfl,Kernel.map_apply _ (measurable_restrictDist G.A)]
      exact hSeam⟩
  have hTr : ∀ᵐ x∂B,(R x).trace (τ (R x))⊆K := by
    refine ae_of_ae_map (p:=fun y : ExitPair U=>y.1.trace (τ y.1)⊆K) hD.aemeasurable (hBD.symm ▸ ?_)
    filter_upwards [hJ.2.1,hJbound] with y hy hb
    exact (stopped_trace_subset_closure hV.1 hy.1 hy.2.1 hb).trans hKc
  have hψI : tsupport (fun z=>1-G.I.ψ z)⊆Kᶜ :=
    G.I.ψcomplement.trans (compl_subset_compl.2 (self_subset_cthickening K))
  have hone : ∀ z∈(cthickening (4*G.r) K)ᶜ,1-G.I.ψ z=1 := by
    intro z hz
    have h0 : G.I.ψ z=0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hs
      have h3 := G.I.Binner (G.I.ψside hs)
      exact hz (thickening_subset_cthickening_of_le (by linarith) K h3)
    rw [h0,sub_zero]
  exact given_of_seam_ext (K:=K) hK (contDiff_const.sub G.I.ψsmooth) hψI hΘ hone hR hBc hF (hH.comp hD)
    hGivenB' (G.planeGlue Lw) hd.inv hTr hObsH hPath hT inferInstance hτ.1

end IGBlueprint.Lib.N22_1.Ext

namespace IGBlueprint.Lib.N22_1.Ext

open LQGMetric InteractingSLE.GFF

open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2

open IGBlueprint.Root80_5

theorem exteriorRayUnique_of_parts (hT : TransferExt) (hUq : UniqueExt) : ExteriorRayUnique := by
  intro p hp U V m hpd hV ⟨K, hK, hVK, hKU, hKc⟩ J J₀ hJ hJ₀
  obtain ⟨Ω, mΩ, P, hP, h, hh⟩ := GFFExist.exists_normalizedWPGFF
  letI := mΩ
  letI := hP
  have hKne : K.Nonempty := ⟨0, hVK (subset_closure hV.1)⟩
  obtain ⟨G⟩ := exists_exit_seam_setup hK hKne hKU (le_rfl : U ≤ U)
  obtain ⟨d, hd, hS⟩ := hT hh hpd hV hK hVK hKU hKc.isPreconnected G
  obtain ⟨S, hS1, hSf, hSr⟩ := hS J hJ
  obtain ⟨S₀, hS2, hS0f, hS0r⟩ := hS J₀ (exterior_of_exit p hJ₀)
  have hr := G.pos
  have hfar : ∃ R : ℝ, {z : ℂ | R<‖z‖} ⊆ (cthickening (4*G.r) K)ᶜ := by
    obtain ⟨R, hR⟩ := (hK.cthickening (r:=4*G.r)).isBounded.subset_closedBall (0:ℂ)
    refine ⟨R, fun z hz hzK => ?_⟩
    have := hR hzK
    rw [mem_closedBall, dist_zero_right] at this
    exact absurd hz (not_lt.2 this)
  have hY : points G.Y ⊆ (cthickening (4*G.r) K)ᶜ := by
    intro z hz hzK
    exact hz.2 (cthickening_mono (by linarith) K hzK)
  have h0 : (0:ℂ) ∉ points G.Y := fun hz =>
    hz.2 (self_subset_cthickening K (hVK (subset_closure hV.1)))
  have he := hUq hh.1 hp hV _ hfar S S₀ hS1 hS2 hSf hS0f G.Y hY h0
  have h3 : J.map (fun z=>(z.1,restrictDist G.Y z.2)) = J₀.map (fun z=>(z.1,restrictDist G.Y z.2)) := by
    rw [← hSr, ← hS0r, he]
  have hpair : Measurable (fun z : ExitPair U => (z.1,restrictDist G.Y z.2)) :=
    measurable_fst.prodMk ((measurable_restrictDist G.Y).comp measurable_snd)
  have h4 : J.map Prod.fst = J₀.map Prod.fst := by
    have h5 := congrArg (Measure.map Prod.fst) h3
    rw [Measure.map_map measurable_fst hpair, Measure.map_map measurable_fst hpair] at h5
    exact h5
  have hQ : Measurable rayQ := Measurable.of_eval fun r => (measurable_pi_apply _).comp N20_0.measurable_planeη
  change J.map (rayQ ∘ Prod.fst) = J₀.map (rayQ ∘ Prod.fst)
  rw [← Measure.map_map hQ measurable_fst, ← Measure.map_map hQ measurable_fst, h4]

end IGBlueprint.Lib.N22_1.Ext

namespace IGBlueprint.Root80_5

theorem exteriorRayUnique : ExteriorRayUnique :=
  IGBlueprint.Lib.N22_1.Ext.exteriorRayUnique_of_parts
    IGBlueprint.Lib.N22_1.Ext.transferExt IGBlueprint.Lib.N22_1.Ext.uniqueExt

end IGBlueprint.Root80_5

end
