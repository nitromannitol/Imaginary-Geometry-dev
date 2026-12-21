import IGBlueprint.Lib.N27_5FamilyCode
import IGBlueprint.Lib.N27_5ProperFieldMove
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.S22

/-! Existence of an ordinary countable sampling family on a proper
background, on the literal full marked maximal laws. The common
regular field is physical and the same for all centered seeds. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Function
open LQGMetric SupercriticalConformalCovariance
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5ProperFamily
open N27_5ProperFieldMove N27_5FamilyCode N27_5FamilyKernel N20_0 N25_2

/-- The full maximal proper law has the actual GFF field marginal and
continuous compact marked records, using exact 22.1. -/
theorem maximal_field_continuous {p : Seed} (hp : p.good) {U : Window} {m : ℂ→ℝ}
    (hU : properData U m) :
    Maximal p U m (exhauster U) (maximal p U m) ∧
      (maximal p U m).map Prod.snd=gffLaw U m ∧
      ∀ᵐ x∂maximal p U m,∀ n,x.1 n∈planeCont := by
  have h22 := n22_1 p U m hp hU
  have hx : Exhausts U (exhauster U) := Classical.epsilon_spec h22.2.1
  have hj : Maximal p U m (exhauster U) (maximal p U m) :=
    Classical.epsilon_spec (h22.2.2.1 _ hx).exists
  have he (n : ℕ) : ExitPrescription p m (exhauster U n) (exitJoint p m (exhauster U n) U) :=
    Classical.epsilon_spec ((h22.1 _ (hx.1 n).1).1.exists)
  have hml := (N22_1.continuousOn_of_harmonic hU.2.2.2.2).locallyIntegrableOn U.isOpen.measurableSet
  refine ⟨hj,?_,ae_all_iff.2 (fun n=>?_ )⟩
  · have hc := hj.2.2 0
    have hf := N22_1.proper_field_marginal hml hU.1.2 (he 0).1
    rw [←hc.2,AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hc.1] at hf
    exact hf
  · have hc := hj.2.2 n
    have h := N22_1.exit_continuous (he n)
    rw [←hc.2] at h
    exact ae_of_ae_map hc.1 h

/-- The physical ray-field law of one fixed proper seed. It is
independent of the other labels chosen for a helper experiment. -/
def physicalPair (b : Background) (p : Seed) (z : ℂ) (θ : ℝ) : Measure (Fld b.U×Ray) :=
  let V := around b.U z
  let c := θ*p.σ
  (maximal p V (fun w=>b.m (w+z)+c)).map
    (fun y=>(pullAdd b.U (invFunOn (fun w : ℂ=>w+z) (points V)) (fun _=>-c) y.2,y.1))

/-- Move a centered proper ray-field law back to its physical regular
field. The ray itself is retained in the original centered coordinates
and the exact joint law is recovered by the frozen moveField. -/
theorem physicalPair_spec {b : Background} {p : Seed}
    (hB : b.U≠⊤) (hZ : ZBAdmissible b.U) (hm : ContinuousOn b.m (points b.U))
    (hp : p.good) (z : ℂ) (θ : ℝ)
    (hP : properData (around b.U z) (fun w=>b.m (w+z)+θ*p.σ)) :
    let J := physicalPair b p z θ
    IsProbabilityMeasure J ∧ J.map Prod.fst=gffLaw b.U b.m ∧
      J.map (fun x=>(x.2,moveField (around b.U z) z (θ*p.σ) x.1))=
        maximal p (around b.U z) (fun w=>b.m (w+z)+θ*p.σ) ∧
      ∀ᵐ x∂J,∀ n,x.2 n∈planeCont := by
  let V := around b.U z
  let c := θ*p.σ
  let f (w : ℂ) := w+z
  let m (w : ℂ) := b.m (w+z)+c
  let J₀ := maximal p V m
  obtain ⟨hMax,hLaw,hC⟩ := maximal_field_continuous hp hP
  letI : IsProbabilityMeasure J₀ := hMax.1
  have hf := around_translate_bij hB z
  have hi := SupercriticalConformalCovariance.Reversal.inverse_conformal hf
  have hd0 : ∀ w∈points V,deriv f w≠0 := by
    intro w hw
    simp [f,deriv_add_const,deriv_id'']
  have hd1 : ∀ w∈points b.U,deriv (invFunOn f (points V)) w≠0 :=
    fun w hw=>QuantumZipper.CA.deriv_ne_zero_of_injOn b.U.isOpen hi.1 hi.2.injOn hw
  let back (H : Fld V) := pullAdd b.U (invFunOn f (points V)) (fun _=>-c) H
  let forward (H : Fld b.U) := moveField V z c H
  have hb : Measurable back := by
    unfold back
    simp_rw [pullAdd_eq_bij hi hd1 locallyIntegrableOn_const]
    exact (measurable_add_fld _).comp (measurable_distPullback hi)
  have hF : Measurable forward := by
    change Measurable (pullAdd V f (fun _=>c) : Fld b.U→Fld V)
    simp_rw [pullAdd_eq_bij hf hd0 locallyIntegrableOn_const]
    exact (measurable_add_fld _).comp (measurable_distPullback hf)
  have hBack : back∘forward=id := funext fun H=>pullAdd_constant_inverse hf hd0 hd1 c H
  have hForward : forward∘back=id := funext fun H=>pullAdd_constant_inverse_right hf hd0 hd1 c H
  have hField := map_moveField_law hB hZ z hP.1.2 hm c
  let Φ (y : Ray×Fld V) := (back y.2,y.1)
  have hΦ : Measurable Φ := (hb.comp measurable_snd).prodMk measurable_fst
  let J := J₀.map Φ
  letI : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance
  change IsProbabilityMeasure J ∧ _
  refine ⟨inferInstance,?_,?_,?_⟩
  · change (J₀.map Φ).map Prod.fst=gffLaw b.U b.m
    rw [Measure.map_map measurable_fst hΦ]
    change J₀.map (back∘Prod.snd)=gffLaw b.U b.m
    rw [←Measure.map_map hb measurable_snd,hLaw,←hField,Measure.map_map hb hF,hBack,Measure.map_id]
  · change (J₀.map Φ).map (fun x=>(x.2,forward x.1))=J₀
    rw [Measure.map_map (measurable_snd.prodMk (hF.comp measurable_fst)) hΦ]
    have he : (fun x : Fld b.U×Ray=>(x.2,forward x.1))∘Φ=id := by
      funext y
      exact Prod.ext rfl (congrFun hForward y.2)
    rw [he,Measure.map_id]
  · have hGood : ∀ᵐ y∂J₀,∀ n,(Φ y).2 n∈planeCont := hC
    -- Descend through the original measurable standard Borel code and
    -- the continuity event, which is directly measurable on the ray space.
    have hMeas : MeasurableSet {x : Fld b.U×Ray | ∀ n,x.2 n∈planeCont} := by
      rw [show {x : Fld b.U×Ray | ∀ n,x.2 n∈planeCont}=
        ⋂ n : ℕ,{x : Fld b.U×Ray | x.2 n∈planeCont} by
        ext x; simp]
      exact MeasurableSet.iInter fun n=>((measurable_pi_apply n).comp measurable_snd) measurableSet_planeCont
    exact (ae_map_iff hΦ.aemeasurable hMeas).2 hGood

/-- Any fixed full conditional kernels with the actual one-label
ray-field law give an ordinary family by the single product.
This also permits exactly identical kernels at repeated labels. -/
theorem ordinary_family_of_kernels {b : Background} {k : ℝ} (hk : flowing k)
    (hU : b.U≠⊤) (hFit : b.fits (.flow k 0 0))
    (hZ : ZBAdmissible b.U) (hm : ContinuousOn b.m (points b.U))
    (z : ℕ→ℂ) (θ : ℕ→ℝ) (hz : ∀ i,z i∈points b.U)
    (hPD : ∀ i,properData (around b.U (z i)) (fun w=>b.m (w+z i)+θ i*(Seed.flow k 0 0).σ))
    [IsProbabilityMeasure b.law]
    (K : ℕ→Kernel (Fld b.U) Ray) [∀ i,IsMarkovKernel (K i)]
    (hKJ : ∀ i,b.law ⊗ₘ K i=physicalPair b (.flow k 0 0) (z i) (θ i)) :
    OrdinaryFamily b k (b.law ⊗ₘ productKernel K) z θ Prod.fst Prod.snd := by
  let p := Seed.flow k 0 0
  have hp : p.good := by
    refine ⟨hk.1,?_⟩
    simp only [p,Seed.flow,mul_zero,zero_div,add_zero]
    linarith [hk.2]
  let P := b.law ⊗ₘ productKernel K
  refine ⟨hk,hFit,inferInstance,⟨measurable_fst.aemeasurable,Measure.fst_compProd _ _⟩,?_,
    independentOver_product b.law K⟩
  intro i
  let V := around b.U (z i)
  let c := θ i*p.σ
  refine ⟨hz i,((measurable_pi_apply i).comp measurable_snd).aemeasurable,?_⟩
  simp only [hU,if_false]
  change HasLawOn P (fun y=>(y.2 i,moveField V (z i) c y.1)) _
  have hf := around_translate_bij hU (z i)
  have hd0 : ∀ w∈points V,deriv (fun w : ℂ=>w+z i) w≠0 := by
    intro w hw
    simp [deriv_add_const,deriv_id'']
  have hF : Measurable (moveField V (z i) c : Fld b.U→Fld V) := by
    unfold moveField
    simp_rw [pullAdd_eq_bij hf hd0 locallyIntegrableOn_const]
    exact (measurable_add_fld _).comp (measurable_distPullback hf)
  have hObs : Measurable (fun x : Fld b.U×Ray=>(x.2,moveField V (z i) c x.1)) :=
    measurable_snd.prodMk (hF.comp measurable_fst)
  have hReadm : Measurable (fun y : Fld b.U×(ℕ→Ray)=>(y.1,y.2 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨(hObs.comp hReadm).aemeasurable,?_⟩
  rw [←Measure.map_map hObs hReadm,map_coordinate_product b.law K i,hKJ i]
  exact (physicalPair_spec hU hZ hm hp (z i) (θ i) (hPD i)).2.2.1

/-- Actual independent ordinary family for any countable list of
interior seeds and angles on a fixed proper regular background. -/
theorem exists_ordinary_family {b : Background} {k : ℝ} (hk : flowing k)
    (hU : b.U≠⊤) (hFit : b.fits (.flow k 0 0))
    (z : ℕ→ℂ) (θ : ℕ→ℝ) (hz : ∀ i,z i∈points b.U)
    (hPD : ∀ i,properData (around b.U (z i)) (fun w=>b.m (w+z i)+θ i*(Seed.flow k 0 0).σ)) :
    ∃ K : ℕ→Kernel (Fld b.U) Ray,∃ hK : ∀ i,IsMarkovKernel (K i),
      letI := hK
      OrdinaryFamily b k (b.law ⊗ₘ productKernel K) z θ Prod.fst Prod.snd ∧
      ∀ i,b.law ⊗ₘ K i=physicalPair b (.flow k 0 0) (z i) (θ i) := by
  let p := Seed.flow k 0 0
  have hp : p.good := by
    refine ⟨hk.1,?_⟩
    simp only [p,Seed.flow,mul_zero,zero_div,add_zero]
    linarith [hk.2]
  obtain hB|hB := hFit.1
  · have hZ := hB.1.2
    have hm := N22_1.continuousOn_of_harmonic hB.2.2.1
    have hμ : b.law=gffLaw b.U b.m := by simp [Background.law,hU]
    letI : IsProbabilityMeasure b.law := hμ.symm ▸
      isProbabilityMeasure_gffLaw hZ (hm.locallyIntegrableOn b.U.isOpen.measurableSet)
    let J (i : ℕ) := physicalPair b p (z i) (θ i)
    have hSpec (i : ℕ) := physicalPair_spec hU hZ hm hp (z i) (θ i) (hPD i)
    letI : ∀ i,IsProbabilityMeasure (J i) := fun i=>(hSpec i).1
    have hField (i : ℕ) := (hSpec i).2.1
    have hCont (i : ℕ) := (hSpec i).2.2.2
    obtain ⟨K,hK,hKJ,_,_⟩ := exists_joint_family (μ:=b.law) J
      (fun i=>(hField i).trans hμ.symm) hCont
    letI : ∀ i,IsMarkovKernel (K i) := hK
    exact ⟨K,hK,ordinary_family_of_kernels hk hU hFit hZ hm z θ hz hPD K hKJ,hKJ⟩
  · exact False.elim (hU hB.1)

/-- Draw as many independent copies of each fixed base label as
needed. They reuse the *same* conditional kernel of the original
one-label law on every copy index, even when conditioned on an
arbitrarily selected completed field. -/
theorem exists_ordinary_family_with_copies {b : Background} {k : ℝ} (hk : flowing k)
    (hU : b.U≠⊤) (hFit : b.fits (.flow k 0 0))
    (z : ℕ→ℂ) (θ : ℕ→ℝ) (hz : ∀ i,z i∈points b.U)
    (hPD : ∀ i,properData (around b.U (z i)) (fun w=>b.m (w+z i)+θ i*(Seed.flow k 0 0).σ))
    (label : ℕ→ℕ) :
    ∃ K : ℕ→Kernel (Fld b.U) Ray,∃ hK : ∀ i,IsMarkovKernel (K i),
      letI := hK
      let K' := fun i=>K (label i)
      OrdinaryFamily b k (b.law ⊗ₘ productKernel K') (z∘label) (θ∘label) Prod.fst Prod.snd ∧
      ∀ i,b.law ⊗ₘ K i=physicalPair b (.flow k 0 0) (z i) (θ i) := by
  obtain ⟨K,hK,_,hKJ⟩ := exists_ordinary_family hk hU hFit z θ hz hPD
  letI : ∀ i,IsMarkovKernel (K i) := hK
  let K' := fun i=>K (label i)
  letI : ∀ i,IsMarkovKernel (K' i) := fun i=>hK (label i)
  obtain hB|hB := hFit.1
  · have hZ := hB.1.2
    have hm := N22_1.continuousOn_of_harmonic hB.2.2.1
    have hμ : b.law=gffLaw b.U b.m := by simp [Background.law,hU]
    letI : IsProbabilityMeasure b.law := hμ.symm ▸
      isProbabilityMeasure_gffLaw hZ (hm.locallyIntegrableOn b.U.isOpen.measurableSet)
    refine ⟨K,hK,ordinary_family_of_kernels hk hU hFit hZ hm (z∘label) (θ∘label)
      (fun i=>hz (label i)) (fun i=>hPD (label i)) K' (fun i=>hKJ (label i)),hKJ⟩
  · exact (hU hB.1).elim


end IGBlueprint.Lib.N27_5ProperFamily

#print axioms IGBlueprint.Lib.N27_5ProperFamily.maximal_field_continuous
#print axioms IGBlueprint.Lib.N27_5ProperFamily.physicalPair
#print axioms IGBlueprint.Lib.N27_5ProperFamily.physicalPair_spec
#print axioms IGBlueprint.Lib.N27_5ProperFamily.exists_ordinary_family

#print axioms IGBlueprint.Lib.N27_5ProperFamily.ordinary_family_of_kernels

#print axioms IGBlueprint.Lib.N27_5ProperFamily.exists_ordinary_family_with_copies
