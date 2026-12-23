import IGBlueprint.Lib.N80_5FinGrfUa

/-! # Node 80.5: the conditional law from the seam (6 of 7)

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
    (hc : IsPreconnected Kᶜ) (hTK : ∀ᵐ x∂P,(R x).trace (τ (R x))⊆K)
    (hObs : H=ᵐ[P] fun x=>(τ (R x),(R x).absolute (τ (R x))))
    (hSeam : ∀ᵐ x∂P,∃ W : Measure PlaneField,IsProbabilityMeasure W ∧ Given W (restrictDist A) id L ∧
      (∃ M : PlaneField,True ∧ Represents M ((R x).exterior (τ (R x))) ((R x).extMean p (τ (R x))) ∧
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
      ∀ᵐ x∂J,True ∧ Represents (M (H' x)) Θ (x.1.mean p (τ x.1)) := by
  intro T hT Jraw I J hJ hτ H'
  letI := hT
  letI := hJ
  have hI : Measurable I := (hR.comp measurable_fst).prodMk measurable_snd
  let S (x : Ω) (W : Measure PlaneField) := ∃ M : PlaneField,True ∧
    Represents M ((R x).exterior (τ (R x))) ((R x).extMean p (τ (R x))) ∧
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
  have hPathwise : ∀ᵐ x∂J,x.1.trace (τ x.1)⊆K ∧ ∃ M : PlaneField,True ∧
      Represents M (x.1.exterior (τ x.1)) (x.1.extMean p (τ x.1)) ∧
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
  have hread : ∀ᵐ x∂J,∃ MW : PlaneField,True ∧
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
    have hout : tsupport φ⊆x.1.exterior (τ x.1) := (hφ.trans hΘK).trans (compl_subset_exterior hK hc htr)
    have hmn : ∫ z,x.1.extMean p (τ x.1) z*φ z=∫ z,x.1.mean p (τ x.1) z*φ z := by
      refine integral_congr_ae (ae_of_all _ fun z=>?_)
      change x.1.extMean p (τ x.1) z*φ z=x.1.mean p (τ x.1) z*φ z
      by_cases hz : z∈tsupport φ
      · rw [show x.1.mean p (τ x.1) z=x.1.extMean p (τ x.1) z from if_pos (hout hz)]
      · rw [image_eq_zero_of_notMem_tsupport hz,mul_zero,mul_zero]
    refine ⟨?_,(hRep φ hout).trans hmn,hEval φ (hφ.trans hΘK)⟩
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

end IGBlueprint.Lib.N22_1.Ext.E

end
