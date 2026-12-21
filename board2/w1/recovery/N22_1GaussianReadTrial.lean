import IGBlueprint.Lib.N22_1GivenIntensity
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.N22_1GaussianEnergy
import IGBlueprint.Lib.N22_1GreenPush
import IGBlueprint.Lib.N21_2ConditionalGaussian
import IGBlueprint.Lib.N22_1ExitWitness
import IGBlueprint.Lib.N22_1PlaneExit
import IGBlueprint.Lib.N22_1EntranceJoinLaw
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N22_1AeMap
import IGBlueprint.Lib.N22_1PlaneCollarResidual
import IGBlueprint.Lib.N22_1CollarTransport

noncomputable section
section

set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Recode a conditioning observation and change the fresh variable by
a map depending measurably on the old observation, provided the image
kernel depends only on the new record. -/
theorem given_recode_sigmaFinite {Ω X Y H Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [Nonempty Y] [MeasurableSpace H] [MeasurableSpace Z]
    {P : Measure Ω} {F : Ω→X} {G : Ω→Y} (hF : Measurable F) (hG : Measurable G)
    [SigmaFinite (P.map F)] {K : Kernel X Y} [IsMarkovKernel K]
    (h : Given P F G K) {R : X→H} {S : X×Y→Z}
    (hR : Measurable R) (hS : Measurable S) (L : Kernel H Z) [IsMarkovKernel L]
    (hK : ∀ᵐ x∂P.map F,(K x).map (fun y=>S (x,y))=L (R x)) :
    Given P (R ∘ F) (fun x=>S (F x,G x)) L := by
  have hFG := given_sigmaFinite_pair hF hG h
  have hm := h.1.prodMk h.2.1
  have hOut : AEMeasurable (fun x=>S (F x,G x)) P := hS.comp_aemeasurable hm
  have hIn : AEMeasurable (R ∘ F) P := hR.comp_aemeasurable h.1
  refine ⟨hIn,hOut,L.measurable.aemeasurable,ae_of_all _ fun _=>inferInstance,?_⟩
  intro A B hA hB
  let U : Set (X×Y) := {x | R x.1∈A ∧ S x∈B}
  have hU : MeasurableSet U := ((hR.comp measurable_fst) hA).inter (hS hB)
  change P ((fun x=>(F x,G x)) ⁻¹' U)=_
  rw [← Measure.map_apply_of_aemeasurable hm hU,hFG,Measure.compProd_apply hU]
  have hsec (x : X) : Measurable (fun y=>S (x,y)) := hS.comp measurable_prodMk_left
  have hL : Measurable (fun x : X=>L (R x) B) := (L.measurable_coe hB).comp hR
  have hEq : (∫⁻ x,K x (Prod.mk x ⁻¹' U) ∂P.map F)=
      ∫⁻ x in R ⁻¹' A,L (R x) B ∂P.map F := by
    rw [← lintegral_indicator (hR hA)]
    apply lintegral_congr_ae
    filter_upwards [hK] with x hKx
    by_cases hx' : R x∈A
    · have he : Prod.mk x ⁻¹' U=(fun y=>S (x,y)) ⁻¹' B := by ext y;simp [U,hx']
      rw [he,indicator_of_mem (show x∈R ⁻¹' A from hx'),← hKx,Measure.map_apply (hsec x) hB]
    · have he : Prod.mk x ⁻¹' U=∅ := by ext y;simp [U,hx']
      rw [he,measure_empty,indicator_of_notMem (show x∉R ⁻¹' A from hx')]
  rw [hEq,← lintegral_indicator (hR hA)]
  rw [lintegral_map' (hL.indicator (hR hA)).aemeasurable h.1]
  have he : (fun x=>(R ⁻¹' A).indicator (fun x=>L (R x) B) (F x))=((R ∘ F) ⁻¹' A).indicator (fun x=>L ((R ∘ F) x) B) := by
    funext x;by_cases hx : R (F x)∈A <;> simp [hx]
  rw [he]
  exact lintegral_indicator₀ (hIn.nullMeasurableSet_preimage hA) _

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib

/-- An observed real predictor plus an independent centered Gaussian
residual has the precise conditional Gaussian kernel. This applies
directly to a Borel version of the collar projection. -/
theorem given_gaussian_of_reader {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω→H} (hA : Measurable A) {E Y : Ω→ℝ} (hE : Measurable E)
    (hInd : IndepFun A E P) {v : ℝ≥0} (hLaw : P.map E=gaussianReal 0 v)
    {r : H→ℝ} (hr : Measurable r) (hY : Y=ᵐ[P] fun x=>r (A x)+E x) :
    Given P A Y (fun z=>gaussianReal (r z) v) := by
  have hG : Given P A E (fun _=>gaussianReal 0 v) := by
    refine ⟨hA.aemeasurable,hE.aemeasurable,aemeasurable_const,ae_of_all _ fun _=>inferInstance,?_⟩
    intro B C hB hC
    rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    change P (A⁻¹' B∩E⁻¹' C)=_
    rw [hInd.measure_inter_preimage_eq_mul B C hB hC,
      ←Measure.map_apply hE hC,hLaw,mul_comm]
  let T (z : H×ℝ) := r z.1+z.2
  have hT : Measurable T := (hr.comp measurable_fst).add measurable_snd
  let K : Kernel H ℝ := Kernel.const H (gaussianReal 0 v)
  let L : Kernel H ℝ := (Kernel.id ×ₖ K).map T
  letI : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ hT
  have hL (z : H) : L z=(K z).map (fun y=>T (z,y)) := by
    rw [Kernel.map_apply _ hT,Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,Measure.map_map hT measurable_prodMk_left]
    rfl
  have hOut := given_recode_sigmaFinite hA hE (show Given P A E K from hG) measurable_id hT L (ae_of_all _ fun z=>(hL z).symm)
  have hG' : Given P A (fun x=>r (A x)+E x) (fun z=>gaussianReal (r z) v) := by
    apply N20_0.given_kernel_congr hOut
    apply ae_of_all
    intro z
    rw [hL]
    change (gaussianReal 0 v).map (fun y=>r z+y)=gaussianReal (r z) v
    rw [gaussianReal_map_const_add,zero_add]
  exact RMk.given_congr hG' EventuallyEq.rfl hY.symm

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
open LQGMetric LQGMetric.MarkovGauss
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib

/-- A common Borel reader of a Gaussian predictor, and orthogonal
Gaussian residual, give the actual scalar conditional law on the
entire observed family. This formulation applies to either completed
proper energy or the plane energy on a centered Gaussian space. -/
theorem given_regression_of_gaussSpace {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {I J : Type} {X : I→Ω→ℝ}
    (hX : IsGaussianProcess X P) (hc : ∀ i,P[X i]=0)
    (hX2 : ∀ i,MemLp (X i) 2 P) (j : J→I)
    (hObs : ∀ l,Measurable (X (j l)))
    {u : Lp ℝ 2 P} (hu : u∈gaussSpace X hX2)
    (ho : ∀ l,⟪u,(hX2 (j l)).toLp (X (j l))⟫=0)
    {r : (J→ℝ)→ℝ} (hr : Measurable r) {Y : Ω→ℝ}
    (hY : Y=ᵐ[P] fun ω=>r (fun l=>X (j l) ω)+u ω) :
    Given P (fun ω l=>X (j l) ω) Y (fun z=>gaussianReal (r z) (‖u‖^2).toNNReal) := by
  let A (ω : Ω) := fun l=>X (j l) ω
  have hA : Measurable A := measurable_pi_iff.2 hObs
  have hInd := indepFun_of_inner_eq_zero hX hc hX2 (fun _ : Unit=>u) (fun _=>hu) j (fun _ l=>ho l)
  have hI : IndepFun (fun ω=>u ω) A P := hInd.comp (measurable_pi_apply ()) measurable_id
  have hU := isCGauss_of_mem_gaussSpace hX hc hX2 hu
  have hLaw : P.map (fun ω=>u ω)=gaussianReal 0 (‖u‖^2).toNNReal := by
    have hCov := covariance_eq_inner u (Lp.memLp u) hU.2
    rw [Lp.toLp_coeFn,real_inner_self_eq_norm_sq] at hCov
    rw [hU.1.map_eq_gaussianReal,hU.2,←covariance_self hU.1.aemeasurable,hCov]
  have hm : AEMeasurable (fun ω=>u ω) P := (Lp.aestronglyMeasurable _).aemeasurable
  let E := hm.mk (fun ω=>u ω)
  have hE : Measurable E := hm.measurable_mk
  have hIE : IndepFun A E P := (hI.congr hm.ae_eq_mk EventuallyEq.rfl).symm
  have hE' : P.map E=gaussianReal 0 (‖u‖^2).toNNReal :=
    (Measure.map_congr hm.ae_eq_mk.symm).trans hLaw
  have hY' : Y=ᵐ[P] fun ω=>r (A ω)+E ω := by
    filter_upwards [hY,hm.ae_eq_mk] with ω hy he
    change Y ω=r (A ω)+u ω at hy
    change u ω=E ω at he
    rw [hy,he]
  exact given_gaussian_of_reader hA hE hIE hE' hr hY'

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 LQGMetric

/-- A real Gaussian output kernel with one Borel distributional mean
reader implies the frozen full tested conditional-character identity. -/
theorem greenGiven_of_gaussian_given {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    {U : Window} {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω→H}
    {F : Ω→Fld U} {K : Kernel H (Fld U)} [IsMarkovKernel K]
    (hK : Given P R F K) {M : H→Fld U} (hM : Measurable M)
    {A : Ω→Set ℂ}
    (hG : ∀ φ : Test U,∀ᵐ x∂P,(K (R x)).map (fun T=>T φ)=
      gaussianReal (M (R x) φ) (greenCov (A x) φ φ).toNNReal)
    (hV : ∀ φ : Test U,∀ᵐ x∂P,0≤greenCov (A x) φ φ) :
    GreenGiven P (readSigma P R) F (M∘R) A := by
  have hMm : AEMeasurable (M∘R) P := hM.comp_aemeasurable hK.1
  refine ⟨hMm,?_,?_⟩
  · intro B hB
    let N := hMm.mk (M∘R)
    have hNm : Measurable N := hMm.measurable_mk
    have hRead : Measurable[readSigma P R] N := by
      intro D hD
      exact MeasurableSpace.measurableSet_generateFrom ⟨hNm hD,R ⁻¹' (M ⁻¹' D),
        ⟨_,hM hD,rfl⟩,by filter_upwards [hMm.ae_eq_mk] with x hx;simpa [N,←hx]⟩
    exact ⟨N ⁻¹' B,hRead hB,by
      filter_upwards [hMm.ae_eq_mk] with x hx
      change M (R x)=N x at hx
      change M (R x)∈B↔N x∈B
      rw [hx]⟩
  · intro φ
    let f (T : Fld U) := cis (T φ)
    have hf : Measurable f := continuous_cis.measurable.comp (measurable_distOn_apply _)
    refine (condExp_readSigma_given_ae hK hf (fun _=>(norm_cis _).le)).trans ?_
    filter_upwards [hG φ,hV φ] with x hx hv
    change (∫ T,cis (T φ)∂K (R x))=charGaussian (M (R x) φ) (greenCov (A x) φ φ)
    rw [←integral_map (measurable_distOn_apply φ).aemeasurable continuous_cis.measurable.aestronglyMeasurable,hx]
    have h := charFun_gaussianReal (μ:=M (R x) φ) (v:=(greenCov (A x) φ φ).toNNReal) 1
    rw [charFun_apply_real] at h
    simp at h
    rw [max_eq_left hv] at h
    simpa [cis,charGaussian,mul_comm Complex.I] using h

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
set_option maxHeartbeats 2500000
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N25_2 N20_0 LQGMetric

/-- A continuous-ray image of a standard Borel probability sample
supports descent of arbitrary almost-sure path predicates. -/
theorem ae_exit_source_pred {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Window} {I : Ω→ExitPair U}
    (hI : AEMeasurable I P) (hc : ∀ᵐ x∂P,(I x).1∈planeCont)
    {A : ExitPair U→Prop} (hA : ∀ᵐ x∂P,A (I x)) :
    ∀ᵐ y∂P.map I,A y := by
  let E (x : ExitPair U) : PlaneCode×Fld U := (encodePlane x.1,x.2)
  let D (x : PlaneCode×Fld U) : ExitPair U := (decodePlane x.1,x.2)
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  let I' := hI.mk I
  have hI' := hI.measurable_mk
  have hAE : ∀ᵐ x∂P,A (D (E (I' x))) := by
    filter_upwards [hA,hc,hI.ae_eq_mk] with x hx hcx hi
    change I x=I' x at hi
    rw [←hi,show D (E (I x))=I x from Prod.ext (decodePlane_encode hcx) rfl]
    exact hx
  have hA' : ∀ᵐ c∂P.map (E∘I'),A (D c) :=
    ae_map_pred_standard (P:=P) (p:=A∘D) (hE.comp hI') hAE
  rw [←Measure.map_map hE hI',Measure.map_congr hI.ae_eq_mk.symm] at hA'
  have hC := (ae_map_iff hI (measurableSet_planeCont.preimage measurable_fst)).2 hc
  filter_upwards [ae_of_ae_map hE.aemeasurable hA',hC] with x hx hcx
  change A (D (E x)) at hx
  rwa [show D (E x)=x from Prod.ext (decodePlane_encode hcx) rfl] at hx

/-- For the genuine tilted entrance sample followed by any proper-field
resampling with the target field marginal, the candidate joint is a
GFF coupling with precisely the required stopped geometry. -/
theorem exit_candidate_geometry {p : Seed} (hp : p.good) {U V : Window} {m : ℂ→ℝ}
    (hU : properData U m) (hV : exitWindow V U)
    {Q : Measure N21_2.EntranceSample} [IsProbabilityMeasure Q]
    (hQ : Q.map (fun x=>(entranceJoin p x).1)=p.rayLaw)
    {P : Measure (N21_2.EntranceSample×ℤ)} [IsProbabilityMeasure P]
    (hP : P≪Q.prod (Measure.count : Measure ℤ))
    (κ : Kernel (N21_2.EntranceSample×ℤ) (Fld U)) [IsMarkovKernel κ]
    (hField : (P ⊗ₘ κ).map Prod.snd=gffLaw U m) :
    let R := P ⊗ₘ κ
    let J := R.map (fun x=>((liftRay (entranceJoin p x.1.1).1 x.1.2).exitRay V,x.2))
    GFF J Prod.snd m ∧
      ∀ᵐ x∂J,x.1.stoppedAt V ∧ x.1.admissibleTo (x.1.exitTime V) ∧
        (p.ρ=0→x.1.passiveTo (x.1.exitTime V)) := by
  intro R J
  let Ω := (N21_2.EntranceSample×ℤ)×Fld U
  let e (x : Ω) := liftRay (entranceJoin p x.1.1).1 x.1.2
  let I (x : Ω) : ExitPair U := ((e x).exitRay V,x.2)
  have hE : Measurable e := measurable_liftRay (measurable_fst.comp ((measurable_entranceJoin p).comp measurable_fst.fst))
    (fun x=>decodePlane_cont (x.1.1.1 0).1) measurable_fst.snd
  have hC (x : Ω) : e x∈planeCont := liftRay_cont (decodePlane_cont (x.1.1.1 0).1) _
  have hI : AEMeasurable I R := (aemeasurable_exitRay hE (ae_of_all R hC) V).prodMk measurable_snd.aemeasurable
  haveI : IsProbabilityMeasure R := inferInstance
  haveI : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff hI).2 inferInstance
  have hJf : J.map Prod.snd=gffLaw U m := by
    rw [show J=R.map I from rfl,Measure.map_map_of_aemeasurable measurable_snd.aemeasurable hI]
    exact hField
  have hm : LocallyIntegrableOn m (points U) := (continuousOn_of_harmonic hU.2.2.2.2).locallyIntegrableOn U.isOpen.measurableSet
  refine ⟨(gff_iff hm).2 ⟨inferInstance,measurable_snd,?_⟩,?_⟩
  · apply InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq (isZeroBoundaryGFF_gffLaw hU.1.2 hm)
      ((measurable_sub_fld _).comp measurable_snd)
    rw [←Measure.map_map (measurable_sub_fld _) measurable_snd,hJf]
  · have hQN : ∀ᵐ x∂Q,(entranceJoin p x).1.canonical :=
      ae_of_ae_map (measurable_fst.comp (measurable_entranceJoin p)).aemeasurable (hQ.symm ▸ rayLaw_canonical p hp)
    have hProd : ∀ᵐ z∂Q.prod (Measure.count : Measure ℤ),(entranceJoin p z.1).1.canonical := by
      apply ae_of_ae_map measurable_fst.aemeasurable
      rw [Measure.map_fst_prod]
      exact Measure.smul_absolutelyContinuous.ae_le hQN
    have hcan : ∀ᵐ x∂R,∀ t,(e x).canonicalTo t := by
      have h := ae_of_ae_map measurable_fst.aemeasurable ((Measure.fst_compProd P κ).symm ▸ hP.ae_le hProd)
      exact h.mono fun x hx t=>liftRay_canonical (hx.2 t) x.1.2
    have hIcont : ∀ᵐ x∂R,(I x).1∈planeCont := ae_of_all _ fun x=>
      ⟨⟨(hC x).1.1.comp (continuous_const.min continuous_id),(hC x).1.2.comp (continuous_const.min continuous_id)⟩,
        (hC x).2.comp (continuous_const.min continuous_id)⟩
    letI : StandardBorelSpace (PlaneCode×DiskField) := StandardBorelSpace.prod
    letI : ∀ n : ℕ,MeasurableSpace (PlaneCode×DiskField) := fun _=>inferInstance
    letI : ∀ n : ℕ,StandardBorelSpace (PlaneCode×DiskField) := fun _=>inferInstance
    letI : StandardBorelSpace EntranceSequence := @StandardBorelSpace.pi_countable ℕ inferInstance (fun _=>PlaneCode×DiskField) (fun _=>inferInstance) (fun _=>StandardBorelSpace.prod)
    letI : Nonempty EntranceSequence := ⟨fun _=>(default,0)⟩
    letI : StandardBorelSpace N21_2.EntranceSample := StandardBorelSpace.prod
    letI : StandardBorelSpace (N21_2.EntranceSample×ℤ) := StandardBorelSpace.prod
    letI : StandardBorelSpace Ω := StandardBorelSpace.prod
    apply ae_exit_source_pred hI hIcont
    filter_upwards [hcan] with x hx
    have hGe : (e x).generated := fun t=>(hx t).1
    have hHit := generated_has_exit hGe hV.1 (hV.2.2.1.isBounded.subset subset_closure)
    obtain ⟨hT,hStop⟩ := exitRay_stopped_of_hit hV.1 (hC x).1.2 (hGe 0).1 hHit
    refine ⟨hStop,?_,?_⟩
    · change ((e x).exitRay V).admissibleTo (((e x).exitRay V).exitTime V)
      rw [hT]
      exact admissibleTo_absolute ⟨(hx ((e x).exitTime V)).1,(hx ((e x).exitTime V)).2.1⟩ le_rfl
    · intro _
      change ((e x).exitRay V).passiveTo (((e x).exitRay V).exitTime V)
      rw [hT]
      exact passiveTo_absolute (hx ((e x).exitTime V)).2 le_rfl

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
set_option maxHeartbeats 2500000
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace Metric
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss LQGMetric.MarkovGermVer
open InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N30_2EnergyDistribution N30_2MultiplierRiesz N30_2CompletedMultiplier

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {h : Ω→PlaneField}

/-- The Gaussian pairing of a plane mean-zero test supported in a proper
common domain agrees with the actual local Dirichlet test pairing. -/
theorem cmIso_inner_localTest (hh : IsWholePlaneGFF h P) {A : Window}
    (hA : ZBAdmissible A) (hAne : (points A).Nonempty) (φ : TestC0)
    (hφ : tsupport φ.1⊆points A) (v : gradClosure A (zeroSpace A)) :
    ⟪(memLp_pair hh φ).toLp _,cmIso hh A v⟫=⟪testVector (⟨φ.1,φ.1.contDiff,φ.1.hasCompactSupport,hφ⟩ : Test A),v⟫ := by
  let ψ : Test A := ⟨φ.1,φ.1.contDiff,φ.1.hasCompactSupport,hφ⟩
  refine (denseRange_gradLin A).induction_on v ?_ (fun f=>?_)
  · exact isClosed_eq (continuous_const.inner (cmIso hh A).continuous) (continuous_const.inner continuous_id)
  · rw [real_inner_comm _ ((memLp_pair hh φ).toLp _),inner_cmIso_gradLin]
    change ∫ z,φ.1 z*f.1 z=⟪zbRiesz A ψ,gradFeat A f⟫
    rw [inner_zbRiesz_gradFeat hA (exists_pos_energy_zeroSpace_m7d A.isOpen hAne) ψ f.2]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by change φ.1 z*f.1 z=f.1 z*φ.1 z;ring

/-- For any Gaussian coordinate orthogonal to the outer side, its
plane collar residual is exactly the same projected supported energy
in a common proper interior. -/
theorem plane_local_residual_transport (hh : IsNormalizedWPGFF h P)
    {V B C A : Window} (hVne : (points V).Nonempty)
    (hV : Disjoint (points V) (sphere (0:ℂ) 1))
    (hBC : Disjoint (points B) (points C))
    (hA : ZBAdmissible A) (hAne : (points A).Nonempty) (hBA : B≤A)
    {X Y : Set ℂ} {ε : ℝ} (hε : 0<ε)
    (hXA : X⊆points A)
    (hX : (nbhdO ε (points V)ᶜ : Set ℂ)⊆X) (hY : Disjoint (points V) Y)
    (α : PlaneTest) (hα : mass α=1) (hαX : tsupport α⊆X)
    (hαV : Disjoint (tsupport α) (points V))
    {ψ θ : ℂ→ℝ} (hψ : smooth ψ) (hθ : smooth θ)
    (hψK : HasCompactSupport (fderiv ℝ ψ)) (hθK : HasCompactSupport (fderiv ℝ θ))
    (hψB : tsupport ψ⊆points B) (hθC : tsupport θ⊆points C)
    (hψb : ∀ z,|ψ z|≤1) (hθb : ∀ z,|θ z|≤1)
    (hcut : tsupport (fun z=>1-ψ z-θ z)⊆Y)
    (f : Lp ℝ 2 P) (hf : f∈gaussSpace (pairProc h) (memLp_pair hh.1))
    (q : gradClosure A (zeroSpace A))
    (hpair : ∀ x : gradClosure A (zeroSpace A),⟪f,cmIso hh.1 A x⟫=⟪q,x⟫)
    (hOuter : ∀ v : gradClosure (V⊓C : Window) (zeroSpace (V⊓C : Window)),⟪f,cmIso hh.1 (V⊓C) v⟫=0) :
    let S := collarNull A X ⊓ supportedEnergy A (points B)
    let T := gaussSpace (pairProc h) (memLp_pair hh.1) ⊓ (germSpan hh.1 X)ᗮ
    letI : CompleteSpace ↥S := (isClosed_collarNull A X |>.inter (Submodule.isClosed_topologicalClosure _)).completeSpace_coe
    letI : CompleteSpace ↥T := ((Submodule.isClosed_topologicalClosure _).inter (Submodule.isClosed_orthogonal _)).completeSpace_coe
    T.starProjection f=cmIso hh.1 A (S.starProjection q) := by
  intro S T
  letI : CompleteSpace ↥S := (isClosed_collarNull A X |>.inter (Submodule.isClosed_topologicalClosure _)).completeSpace_coe
  letI : CompleteSpace ↥T := ((Submodule.isClosed_topologicalClosure _).inter (Submodule.isClosed_orthogonal _)).completeSpace_coe
  have hIA : V⊓B≤A := inf_le_right.trans hBA
  have hIB : V⊓B≤B := inf_le_right
  have hαA : tsupport α⊆points A := hαX.trans hXA
  let αA : Test A := ⟨α,α.contDiff,α.hasCompactSupport,hαA⟩
  have hIncl (u : gradClosure (V⊓B : Window) (zeroSpace (V⊓B : Window))) :
      inclEnergy hIA u∈supportedEnergy A (points B) := by
    have hu : inclEnergy hIA u∈supportedEnergy A (points (V⊓B)) := by
      rw [supportedEnergy_eq_range hIA]
      exact ⟨u,rfl⟩
    exact Submodule.topologicalClosure_mono (by rintro _ ⟨g,hg,rfl⟩;exact ⟨g,⟨hg.1,hg.2.1,hg.2.2.trans (inter_subset_inter_right _ hIB)⟩,rfl⟩) hu
  have hPin (u : gradClosure (V⊓B : Window) (zeroSpace (V⊓B : Window))) :
      ⟪testVector αA,inclEnergy hIA u⟫=0 := by
    have hS : Disjoint (tsupport αA) (points (V⊓B : Window)) := hαV.mono_right inf_le_left
    apply testVector_inner_supported_zero hAne hA αA hS
    rw [supportedEnergy_eq_range hIA]
    exact ⟨u,rfl⟩
  have hLocal (u : gradClosure A (zeroSpace A)) (hu : u∈collarNull A X) :
      cmIso hh.1 A u∈(germSpan hh.1 X)ᗮ := by
    have hle : germSpan hh.1 X≤(ℝ ∙ cmIso hh.1 A u)ᗮ := by
      apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.2
        rintro _ ⟨φ,hφ,rfl⟩
        apply (Submodule.mem_orthogonal_singleton_iff_inner_left).2
        rw [cmIso_inner_localTest hh.1 hA hAne φ (hφ.trans hXA)]
        exact (mem_collarNull.1 hu) _ hφ
      · exact Submodule.isClosed_orthogonal _
    exact (Submodule.mem_orthogonal _ _).2 fun z hz=>(Submodule.mem_orthogonal_singleton_iff_inner_left).1 (hle hz)
  refine projection_transport (cmIso hh.1 A) S T hpair ?_ ?_
  · intro x hx
    exact ⟨cmIso_mem_gaussSpace hh.1 A x,hLocal x hx.1⟩
  · intro y hy
    obtain ⟨u,v,hyuv,hu,hv⟩ := plane_collar_split hh hVne hV hBC hε hX hY α hα hαX hαV
      hψ hθ hψK hθK hψB hθC hψb hθb hcut hy.1 hy.2
    let x := inclEnergy hIA u
    have hx : x∈S := by
      refine ⟨mem_collarNull.2 ?_,hIncl u⟩
      intro φ hφ
      let fφ : PlaneTest := LQGMetric.MarkovGerm.extC A φ
      let χ := pinZeroTest α hα fφ
      have hχ : tsupport χ.1⊆X := by
        have hφ' : tsupport fφ⊆X := by simpa only [LQGMetric.MarkovGerm.coe_extC] using hφ
        apply (tsupport_sub fφ (mass fφ • α)).trans
        exact union_subset hφ' ((tsupport_smul_subset_right).trans hαX)
      have hZ := (Submodule.mem_orthogonal _ _).1 hu _ (toLp_mem_germSpan hh.1 χ hχ)
      rw [←cmIso_inclEnergy hh.1 hIA u,cmIso_inner_localTest hh.1 hA hAne χ (hχ.trans hXA)] at hZ
      let χA : Test A := ⟨χ.1,χ.1.contDiff,χ.1.hasCompactSupport,hχ.trans hXA⟩
      have he : χA=φ-mass fφ • αA := by ext z;rfl
      change ⟪testVector χA,x⟫=0 at hZ
      -- Pairing against a test is linear by the actual energy distribution.
      change energyDist hAne hA x χA=0 at hZ
      rw [he,map_sub,map_smul,smul_eq_mul] at hZ
      have hp := hPin u
      change energyDist hAne hA x αA=0 at hp
      rw [hp,mul_zero,sub_zero] at hZ
      exact hZ
    refine ⟨x,hx,cmIso hh.1 (V⊓C) v,?_,hOuter v,?_⟩
    · rw [cmIso_inclEnergy hh.1 hIA];exact hyuv
    · intro w
      -- Every supported common inner energy is orthogonal to the outer
      -- component, using the full plane energy inclusion.
      let D := V⊓C
      let A' : Window := A⊓B
      have hAB : points B=points A' := by ext z;exact ⟨fun hz=>⟨hBA hz,hz⟩,fun hz=>hz.2⟩
      have hw := w.2.2
      rw [hAB,supportedEnergy_eq_range (inf_le_left : A'≤A)] at hw
      obtain ⟨w',hw'⟩ := hw
      change inclEnergy (inf_le_left : A'≤A) w'=w.1 at hw'
      rw [←hw',cmIso_inclEnergy hh.1]
      exact (real_inner_comm _ _).trans (cmIso_disjoint hh.1 (hBC.mono inter_subset_right inter_subset_right) w' v)

end IGBlueprint.Lib.N22_1
end
