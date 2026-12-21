import IGBlueprint.Lib.N27_5CenteredRead
import IGBlueprint.Lib.N22_1GivenIntensity
import IGBlueprint.Lib.N22_1ExteriorGivenCollar
import IGBlueprint.Lib.N20_0Given

/-! The universal retained kernel of the actual marked compact exit
induces exactly the local geometric kernel used by the ordinary
area-integrated recruitment test. Both sides refer to the same
physical full field and the original marked maximal ray law. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Function
open LQGMetric SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5KernelAgreement
open N27_5CenteredRead N27_5OrdinaryRecruitment N27_5ProperFamily N27_5StopRead
open N27_5ExitList N27_5MarkedLogLaw N25_2 N22_1 N20_0

/-- The original centered marked kernel, given the whole proper
field, becomes the same kernel evaluated at centerRead of the
physical full field. -/
theorem actual_kernel_agreement {b : Background} {D : Window} (hU : b.U≠⊤)
    (hDU : D≤b.U) (hZ : ZBAdmissible b.U) (hm : ContinuousOn b.m (points b.U))
    {p : Seed} (hp : p.good) (θ : ℝ) {z : ℂ}
    (hPD : properData (around b.U z) (fun w=>b.m (w+z)+θ*p.σ))
    (i : PairIndex) (hz : z∈eligibleSeed D i)
    (K : Kernel (Fld (outer i)) N21_2.PlaneCode) [IsMarkovKernel K]
    (hK : Given (maximal p (around b.U z) (fun w=>b.m (w+z)+θ*p.σ)) Prod.snd
      (fun y=>N21_2.encodePlane (Ray.stop (around b.U z) (inner i) y.1))
      (K.comap (restrictDist (outer i)) (measurable_restrictDist _)))
    (hMarked : ∀ n,∀ᵐ y∂exitJoint p (fun w=>b.m (w+z)+θ*p.σ)
      (exhauster (around b.U z) n) (around b.U z),
      PrefixLogGood y.1 (y.1.exitTime (exhauster (around b.U z) n)))
    (R : Kernel (Fld b.U) Ray) [IsMarkovKernel R]
    (hR : b.law ⊗ₘ R=physicalPair b p z θ) :
    ∀ᵐ H∂b.law,(R H).map (stopRead (around b.U z) (inner i))=
      (K (centerRead (U:=b.U) (D:=D) i (θ*p.σ) (H,z))).map (curveFromCode (inner i)) := by
  let V := around b.U z
  let c := θ*p.σ
  let m (w : ℂ) := b.m (w+z)+c
  let J₀ := maximal p V m
  let μ := b.law
  let J := physicalPair b p z θ
  have hμ : μ=gffLaw b.U b.m := by simp [μ,Background.law,hU]
  letI : IsProbabilityMeasure μ := hμ.symm ▸ isProbabilityMeasure_gffLaw hZ
    (hm.locallyIntegrableOn b.U.isOpen.measurableSet)
  obtain ⟨hMax,hField,hC⟩ := maximal_field_continuous hp hPD
  letI : IsProbabilityMeasure J₀ := hMax.1
  have hSpec := physicalPair_spec hU hZ hm hp z θ hPD
  letI : IsProbabilityMeasure J := hSpec.1
  have hJfield : J.map Prod.fst=μ := hSpec.2.1.trans hμ.symm
  have hEx : Exhausts V (exhauster V) := Classical.epsilon_spec (n22_1 p V m hp hPD).2.1
  have hOuter := outer_le_around hU hDU hz
  have hV : exitWindow (inner i) V :=
    ⟨i.2.1.1,i.2.1.2.1,i.2.1.2.2.1,i.2.1.2.2.2.trans hOuter⟩
  let f (w : ℂ) := w+z
  let bk (G : Fld V) := pullAdd b.U (invFunOn f (points V)) (fun _=>-c) G
  let fw (H : Fld b.U) := moveField V z c H
  have hf := around_translate_bij hU z
  have hi := SupercriticalConformalCovariance.Reversal.inverse_conformal hf
  have hd0 : ∀ w∈points V,deriv f w≠0 := by intro w hw; simp [f,deriv_add_const,deriv_id'']
  have hd1 : ∀ w∈points b.U,deriv (invFunOn f (points V)) w≠0 :=
    fun w hw=>QuantumZipper.CA.deriv_ne_zero_of_injOn b.U.isOpen hi.1 hi.2.injOn hw
  have hBack : Measurable bk := by
    unfold bk
    simp_rw [pullAdd_eq_bij hi hd1 locallyIntegrableOn_const]
    exact (measurable_add_fld _).comp (measurable_distPullback hi)
  have hRestore (G : Fld V) : fw (bk G)=G := pullAdd_constant_inverse_right hf hd0 hd1 c G
  let Φ (y : Ray×Fld V) : Fld b.U×Ray := (bk y.2,y.1)
  have hΦ : Measurable Φ := (hBack.comp measurable_snd).prodMk measurable_fst
  have hMap : J₀.map Φ=J := rfl
  let read (H : Fld b.U) := centerRead (U:=b.U) (D:=D) i c (H,z)
  have hRead : Measurable read := (measurable_centerRead hDU i c).comp (measurable_id.prodMk measurable_const)
  let L := K.comap read hRead
  have hFactor : (L : Fld b.U→Measure N21_2.PlaneCode)∘bk =
      K.comap (restrictDist (outer i)) (measurable_restrictDist _) := by
    funext G
    change K (read (bk G))=K (restrictDist (outer i) G)
    rw [show read (bk G)=restrictDist (outer i) (fw (bk G)) from centerRead_eq hU hDU hz c _,hRestore]
  let S := stopCodeRead V (inner i)
  have hS : Measurable S := measurable_stopCodeRead V (inner i)
  have hK' := RMk.given_congr hK EventuallyEq.rfl
    (hC.mono fun y hy=>(stopCodeRead_eq (U:=V) (V:=inner i) hy).symm)
  have hKphys := given_factor_observation measurable_snd bk hBack L.measurable (fun _=>inferInstance)
    (hFactor.symm ▸ hK')
  have hKJ : Given J Prod.fst (S∘Prod.snd) L := by
    rw [←hMap]
    exact given_map_of_comp hΦ measurable_fst.aemeasurable
      (hS.comp measurable_snd).aemeasurable L.measurable hKphys
  have hJoint : J.map (fun y=>(y.1,S y.2))=μ ⊗ₘ L := by
    haveI : SigmaFinite (J.map Prod.fst) := by rw [hJfield];infer_instance
    rw [given_sigmaFinite_pair measurable_fst (hS.comp measurable_snd) hKJ,hJfield]
  have hComp : μ ⊗ₘ R.map S=μ ⊗ₘ L := by
    rw [Measure.compProd_map hS,hR]
    exact hJoint
  have hEq := Kernel.ae_eq_of_compProd_eq hComp
  have hEach (n : ℕ) : ∀ᵐ y∂J₀,PrefixLogGood (y.1 n) (Ray.endTime V y.1 n) := by
    have hLaw := hMax.2.2 n
    have h := hMarked n
    rw [←hLaw.2] at h
    exact ae_of_ae_map hLaw.1 h
  have hCurve : ∀ᵐ y∂J₀,curveFromCode (inner i) (S y.1)=stopRead V (inner i) y.1 := by
    filter_upwards [hMax.2.1,ae_all_iff.2 hEach,hC] with y hCons hG hCc
    exact curveFromCode_stopRead hEx hCons hG hCc hV
  have hMeas : MeasurableSet {y : Fld b.U×Ray | curveFromCode (inner i) (S y.2)=stopRead V (inner i) y.2} :=
    measurableSet_eq_fun ((measurable_curveFromCode _).comp (hS.comp measurable_snd))
      ((measurable_stopRead _ _).comp measurable_snd)
  have hPhys : ∀ᵐ y∂J,curveFromCode (inner i) (S y.2)=stopRead V (inner i) y.2 := by
    rw [←hMap]
    exact (ae_map_iff hΦ.aemeasurable hMeas).2 hCurve
  rw [←hR] at hPhys
  have hFiber := Measure.ae_ae_of_ae_compProd hPhys
  filter_upwards [hEq,hFiber] with H hCode hCur
  have hCode' : (R H).map S=K (read H) := by
    simpa only [Kernel.map_apply _ hS,Kernel.comap_apply] using hCode
  rw [←Measure.map_congr hCur,←Measure.map_map (measurable_curveFromCode _) hS,hCode'] <;> rfl

/-- The actual universal marked kernels on the fixed list supply the
exact geometric-kernel agreement needed in the recruitment proof. -/
theorem agreement_of_centered_marked_kernels {b : Background} {D : Window} (hU : b.U≠⊤)
    (hDU : D≤b.U) (hZ : ZBAdmissible b.U) (hm : ContinuousOn b.m (points b.U))
    {p : Seed} (hp : p.good) (θ : ℝ) (idx : ℕ→PairIndex)
    (K : ∀ i,Kernel (Fld (outer (idx i))) N21_2.PlaneCode) [∀ i,IsMarkovKernel (K i)]
    (hPD : ∀ z∈points b.U,properData (around b.U z) (fun w=>b.m (w+z)+θ*p.σ))
    (hK : ∀ i U m,properData U m → outer (idx i)≤U → exitWindow (inner (idx i)) U →
      Given (maximal p U m) Prod.snd (fun y=>N21_2.encodePlane (Ray.stop U (inner (idx i)) y.1))
        ((K i).comap (restrictDist (outer (idx i))) (measurable_restrictDist _)))
    (hMarked : ∀ z∈points b.U,∀ n,∀ᵐ y∂exitJoint p (fun w=>b.m (w+z)+θ*p.σ)
      (exhauster (around b.U z) n) (around b.U z),
      PrefixLogGood y.1 (y.1.exitTime (exhauster (around b.U z) n))) :
    CompactKernelAgreement (b:=b) D p θ idx
      (fun i=>(K i).map (curveFromCode (inner (idx i))))
      (fun i=>centerRead (U:=b.U) (D:=D) (idx i) (θ*p.σ)) := by
  intro z hz R hR hJ
  letI := hR
  apply ae_all_iff.2
  intro i
  by_cases he : z∈eligibleSeed D (idx i)
  · have hOuter := outer_le_around hU hDU he
    have hV : exitWindow (inner (idx i)) (around b.U z) :=
      ⟨(idx i).2.1.1,(idx i).2.1.2.1,(idx i).2.1.2.2.1,(idx i).2.1.2.2.2.trans hOuter⟩
    have hActual := actual_kernel_agreement hU hDU hZ hm hp θ (hPD z hz) (idx i) he (K i)
      (hK i _ _ (hPD z hz) hOuter hV) (hMarked z hz) R hJ
    filter_upwards [hActual] with H hh _
    rw [Kernel.map_apply _ (measurable_curveFromCode _)]
    exact hh
  · exact ae_of_all _ fun _ hh=>False.elim (he hh)

end IGBlueprint.Lib.N27_5KernelAgreement

#print axioms IGBlueprint.Lib.N27_5KernelAgreement.actual_kernel_agreement

#print axioms IGBlueprint.Lib.N27_5KernelAgreement.agreement_of_centered_marked_kernels
