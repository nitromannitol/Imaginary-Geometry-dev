import IGBlueprint.Lib.N80_5FinGrfHul
import IGBlueprint.Lib.N80_5FinGrfSd
import IGBlueprint.Lib.N21_1DiskJointStop

/-! # Node 80.5: the seam certificates in the exterior (5 of 7)

The theorems of `N80_5FinJnEru5` (other group, `80.5/ExteriorRayUnique.lean`), for `ExteriorPrescriptionE`: the seam is that
of the filled trace (`hullOf`), and no banks are used. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal Real Classical

namespace IGBlueprint.Lib.N22_1.Ext.E

open LQGMetric InteractingSLE.GFF

open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2

open IGBlueprint.Root80_5 IGBlueprint.Lib.N80_5FinGrf

theorem continuous_exteriorE {p : Seed} {U V : Window} {m : ℂ→ℝ} {J : Measure (ExitPair U)}
    (hJ : ExteriorPrescriptionE p m V J) : ∀ᵐ x∂J,x.1∈planeCont := by
  filter_upwards [hJ.2.1] with x hx
  exact continuous_stopped_plane hx.1 hx.2.1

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
    {p : Seed} {J : Measure (ExitPair U)} (hJ : ExteriorPrescriptionE p m V J)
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
            (∃ MW : PlaneField,True ∧
              Represents MW (x.1.exterior (τ x.1)) (x.1.extMean p (τ x.1)) ∧
              ∀ φ : PlaneTest,tsupport φ⊆Kᶜ→
                W.map (fun g=>g φ)=gaussianReal (MW φ) (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal) ∧
            ∃ c : ℝ≥0∞,c≠0 ∧ c≠∞ ∧ ((KK (R x)).map (restrictDist G.A)).withDensity (fun x=>(d x)⁻¹)=c • W.map (restrictDist G.A) := by
  intro W₀ P₀ W' P' d H
  letI := hJ.1.1
  have ht := hτ.1.1.comp_aemeasurable (measurable_fst : Measurable (Prod.fst : ExitPair U→PlaneRay)).aemeasurable
  have hH : AEMeasurable H J := ht.prodMk (aemeasurable_absolute measurable_fst (continuous_exteriorE hJ) ht)
  let R := hH.mk H
  have hR := hH.measurable_mk
  have hHR : H=ᵐ[J] R := hH.ae_eq_mk
  obtain ⟨M,hM,hGreen⟩ := hJ.2.2 τ hτ
  have hG : GreenGivenE J (readSigma J R) Prod.snd M (fun x=>points U\x.1.trace (τ x.1))
      (fun x=>x.1.exterior (τ x.1)) := by
    rw [←IGBlueprint.Lib.N21_1Pair.disk_readSigma_congr hHR]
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
    filter_upwards [h1,hG (testIncl Z U (comb Z c))] with x hx hy hs
    exact hx.symm.trans (hy hs)
  refine ⟨R,hR,hHR.symm,KK,inferInstance,hGiven,?_⟩
  filter_upwards [hJ.2.1,hτ.2,hM,ae_all_iff.2 hC] with x hx hb hMx hchar
  have he : x.1.admissibleTo (τ x.1) :=
    ⟨N30_1PastGeometry.geometricTo_mono hx.2.1.1 hb,fun s t hst h₂=>hx.2.1.2 s t hst (h₂.trans hb)⟩
  have hTK : x.1.trace (τ x.1)⊆K := (stopped_trace_subset_closure hV.1 hx.1 hx.2.1 hb).trans hKc
  let e' := hullOf x.1 p (τ x.1)
  have hTK' : e'.trace (τ x.1)⊆K := compl_subset_comm.1 (compl_subset_exterior hK hc hTK)
  have hout : e'.outside (τ x.1)=x.1.exterior (τ x.1) := hullOf_outside x.1 p (τ x.1)
  have hopen : IsOpen (points U\e'.trace (τ x.1)) := U.isOpen.sdiff (exterior_open he.1).isClosed_compl
  let D := win (points U\e'.trace (τ x.1))
  have hD : points D=points U\e'.trace (τ x.1) := hopen.interior_eq
  have hD' : points D=points U∩x.1.exterior (τ x.1) := hD.trans Set.sdiff_compl
  have hDU : D≤U := fun z hz=>(hD ▸ hz : z∈points U\e'.trace (τ x.1)).1
  obtain ⟨ξ,hξ,hξG,hξC⟩ := exists_ambient_zb_law hU hDU
  letI := hξ
  let Q : Measure (Fld U) := ξ.map (fun T=>T+M x)
  haveI : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (measurable_add_fld (M x)).aemeasurable).2 inferInstance
  have hQChar (φ : Test U) : (∫ T,cis (T φ)∂Q)=charGaussian (M x φ) (greenCov (points D) φ φ) :=
    ambient_shift_char hξC (M x) φ
  obtain ⟨hW₀,_,hRN,_,W,hW,hWG,⟨MW,hMW,hEval⟩,c,hc0,hct,hSeam⟩ :=
    HullForm.reverse_seam_law_with_proper hh G hK hKne hU hUne hm Lw hLw Lp hLp p (τ x.1) (hullOf_good he.1 p) hTK'
      (hullOf_grounded he.1 hMx) hD hξG rfl hQChar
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
    have hsU : tsupport (testIncl Z U (comb Z c'))⊆points U := (testIncl Z U (comb Z c')).tsupport_subset
    have h0 : ∀ z∉points U∩x.1.exterior (τ x.1),testIncl Z U (comb Z c') z=0 :=
      fun z hz=>image_eq_zero_of_notMem_tsupport fun h=>hz ⟨hsU h,hsupp h⟩
    rw [hchar c' hsupp,hQChar,hD',green_fill he.1 U h0 h0]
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
  refine ⟨hW₀,hRN,W₁,hW₁,hW₁G,⟨MW,trivial,hout ▸ hMW,fun φ hφ=>by
    have h0 : ∀ z∉x.1.exterior (τ x.1),φ z=0 := fun z hz=>image_eq_zero_of_notMem_tsupport
      fun h=>hz (compl_subset_exterior hK hc hTK (hφ h))
    rw [(hE φ hφ).trans (hEval φ),hout,green_fill_plane he.1 h0]⟩,c,hc0,hct,?_⟩
  change KA.withDensity (fun y=>(d y)⁻¹)=c • W₁.map (restrictDist G.A)
  rw [hW₁A,show μ=c⁻¹ • KA.withDensity (fun y=>(d y)⁻¹) from rfl,smul_smul,
    ENNReal.mul_inv_cancel hc0 hct,one_smul]

end IGBlueprint.Lib.N22_1.Ext.E

end
