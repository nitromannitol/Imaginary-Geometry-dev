import IGBlueprint.Lib.N22_1EntranceAbsolute
import IGBlueprint.Lib.N22_1AnchorSampler
import IGBlueprint.Lib.N22_1MarkedKernel
import IGBlueprint.Lib.N22_1MarkedSlices
import IGBlueprint.Lib.N22_1RepShift

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N21_3 LQGMetric

/-- Transport the real Gaussian evaluation law of a cut-normalized
kernel to an absolute marked history. -/
theorem markedKernel_gaussian (p : Seed) (K : Kernel CutRec PlaneField) [IsMarkovKernel K]
    (z : MarkedHistory) (φ : PlaneTest) (m : ℝ) (v : ℝ≥0)
    (h : (K (quotientHistory p z)).map (fun g=>g φ)=gaussianReal m v) :
    (markedKernel p K z).map (fun g=>g φ)=gaussianReal (m+(historyIndex z:ℝ)*p.r*mass φ) v := by
  have hm : Measurable (fun g : PlaneField=>markedKernelShift p (z,g)) := (measurable_markedKernelShift p).comp measurable_prodMk_left
  rw [markedKernel_apply,Measure.map_map (measurable_distOn_apply φ) hm]
  have he : (fun g : PlaneField=>g φ) ∘ (fun g=>markedKernelShift p (z,g))=
      (fun y : ℝ=>(historyIndex z:ℝ)*p.r*mass φ+y) ∘ (fun g : PlaneField=>g φ) := by
    funext g
    simp only [Function.comp_apply,markedKernelShift,shift_apply_window]
    ring
  have hm' : Measurable (fun y : ℝ=>(historyIndex z:ℝ)*p.r*mass φ+y) := measurable_const.add measurable_id
  rw [he,←Measure.map_map hm' (measurable_distOn_apply φ),h,gaussianReal_map_const_add]

/-- Arbitrary almost-sure properties descend through the continuous
absolute sampling map on its standard Borel entrance assembly. -/
theorem ae_anchorSampler_pred {Q : Measure EntranceSample} [IsProbabilityMeasure Q]
    (p : Seed) (a : ℝ) (i : ℤ) {F : EntranceSample→PlaneField} (hF : Measurable F)
    {A : PlaneRay×PlaneField→Prop} (hA : ∀ᵐ x∂Q,A (anchoredSampler p a i F x)) :
    ∀ᵐ z∂Q.map (anchoredSampler p a i F),A z := by
  let R := anchoredSampler p a i F
  have hR := measurable_anchoredSampler p a i hF
  let E (z : PlaneRay×PlaneField) : PlaneCode×PlaneField := (encodePlane z.1,z.2)
  let D (z : PlaneCode×PlaneField) : PlaneRay×PlaneField := (decodePlane z.1,z.2)
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hcont (x : EntranceSample) : (R x).1∈N20_0.planeCont := liftRay_cont (decodePlane_cont (x.1 0).1) _
  letI : StandardBorelSpace (PlaneCode×DiskField) := StandardBorelSpace.prod
  letI : ∀ n : ℕ,MeasurableSpace (PlaneCode×DiskField) := fun _=>inferInstance
  letI : ∀ n : ℕ,StandardBorelSpace (PlaneCode×DiskField) := fun _=>inferInstance
  letI : StandardBorelSpace EntranceSequence := @StandardBorelSpace.pi_countable ℕ inferInstance (fun _=>PlaneCode×DiskField) (fun _=>inferInstance) (fun _=>StandardBorelSpace.prod)
  letI : Nonempty EntranceSequence := ⟨fun _=>(default,0)⟩
  letI : StandardBorelSpace EntranceSample := StandardBorelSpace.prod
  have hA' : ∀ᵐ x∂Q,A (D (E (R x))) := by
    filter_upwards [hA] with x hx
    rw [show D (E (R x))=R x from Prod.ext (decodePlane_encode (hcont x)) rfl]
    exact hx
  have hB : ∀ᵐ z∂Q.map (E∘R),A (D z) := ae_map_pred_standard (P:=Q) (hE.comp hR) (p:=A∘D) hA'
  rw [←Measure.map_map hE hR] at hB
  have hC' : ∀ᵐ z∂Q.map R,z.1∈N20_0.planeCont := (ae_map_iff hR.aemeasurable (N20_0.measurableSet_planeCont.preimage measurable_fst)).2 (ae_of_all Q hcont)
  filter_upwards [ae_of_ae_map hE.aemeasurable hB,hC'] with z hz hc
  change A (D (E z)) at hz
  rwa [show D (E z)=z from Prod.ext (decodePlane_encode hc) rfl] at hz

/-- Given the actual absolute field sampler and the normalized conditional
kernel at the anchored stopping time, its finite absolute component has
exactly the prescribed Gaussian bank mean. -/
theorem anchored_fiber {Q : Measure EntranceSample} [IsProbabilityMeasure Q]
    (p : Seed) (hp : p.good) (a : ℝ) (i : ℤ) {F : EntranceSample→PlaneField} (hF : Measurable F)
    (τ : PlaneRay→ℝ)
    (hData : ∀ (θ : PlaneRay→ℝ),RecordStop p.rayLaw PlaneRay.past θ →
      let e := fun x : EntranceSample=>(entranceJoin p x).1
      let t := θ ∘ e
      let H := fun x=> (e x).record p.ρ (t x)
      let G := fun x=>shift (F x) (-((e x).index (t x):ℝ)*p.r)
      ∃ K : Kernel CutRec PlaneField,∃ _ : IsMarkovKernel K,
        Given Q H G K ∧
        (∀ φ : PlaneTest,∀ᵐ x∂Q,(K (H x)).map (fun g=>g φ)=gaussianReal (kernelMean ⊤ K (H x) φ)
          (greenCov ((e x).outside (t x)) φ φ).toNNReal) ∧
        (∀ᵐ x∂Q,Represents (kernelMean ⊤ K (H x)) ((e x).outside (t x))
          (fun z=>(e x).mean p (t x) z+(-((e x).index (t x)):ℤ)*p.r)))
    (hStop : RecordStop p.rayLaw PlaneRay.past (fun e=>max a (τ (anchoredRay a i e))))
    (hτJ : AEMeasurable τ ((Q.map (anchoredSampler p a i F)).map Prod.fst))
    (hBank : ∀ᵐ x∂Q,∀ t,(entranceJoin p x).1.hasBanks p t)
    (hGen : ∀ᵐ x∂Q,(entranceJoin p x).1.generated) :
    let J := Q.map (anchoredSampler p a i F)
    let J' := J.restrict {z|a < τ z.1}
    let H := markedObservation τ
    ∃ K : Kernel MarkedHistory PlaneField,∃ _ : IsMarkovKernel K,∃ M : MarkedHistory→PlaneField,
      Measurable M ∧ Given J' H Prod.snd K ∧
      (∀ φ : PlaneTest,∀ᵐ x∂J',(K (H x)).map (fun g=>g φ)=gaussianReal (M (H x) φ)
        (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal) ∧
      ∀ᵐ x∂J',x.1.hasBanks p (τ x.1) ∧ Represents (M (H x)) (x.1.outside (τ x.1)) (x.1.mean p (τ x.1)) := by
  intro J J' H
  let e (x : EntranceSample) := (entranceJoin p x).1
  let θ (f : PlaneRay) := max a (τ (anchoredRay a i f))
  let t := θ ∘ e
  let R := anchoredSampler p a i F
  have hR := measurable_anchoredSampler p a i hF
  have he (x : EntranceSample) : e x∈N20_0.planeCont := decodePlane_cont (x.1 0).1
  have ht : ∀ᵐ x∂Q,a ≤ t x := ae_of_all _ fun _=>le_max_left _ _
  obtain ⟨K,hK,hGiven,hGauss,hMean⟩ := hData θ hStop
  letI := hK
  let R₁ (z : PlaneRay×PlaneField) := (max a (τ z.1),z.1.absolute (max a (τ z.1)))
  have hGiven' : Given Q (R₁ ∘ R) (Prod.snd ∘ R) (markedKernel p K) :=
    marked_given_of_cut p a i (ae_of_all _ he) ht K hGiven
  have hGivenJ : Given J R₁ Prod.snd (markedKernel p K) := by
    have htJ : AEMeasurable (fun z : PlaneRay×PlaneField=>max a (τ z.1)) J :=
      aemeasurable_const.max (hτJ.comp_measurable measurable_fst)
    have hCJ : ∀ᵐ z∂J,z.1∈N20_0.planeCont :=
      (ae_map_iff hR.aemeasurable (N20_0.measurableSet_planeCont.preimage measurable_fst)).2
        (ae_of_all _ fun x=>liftRay_cont (he x) _)
    have hR₁ : AEMeasurable R₁ J := htJ.prodMk (aemeasurable_absolute measurable_fst hCJ htJ)
    exact given_pushforward hR.aemeasurable hR₁ measurable_snd.aemeasurable hGiven'
  let M (z : MarkedHistory) := markedKernelShift p (z,kernelMean ⊤ K (quotientHistory p z))
  have hMm : Measurable M := (measurable_markedKernelShift p).comp (measurable_id.prodMk ((measurable_kernelMean ⊤ K).comp (measurable_quotientHistory p)))
  have hTr (x : EntranceSample) : R₁ (R x)=(t x,(anchoredRay a i (e x)).absolute (t x)) := rfl
  have hRead (x : EntranceSample) := marked_read_inverse p (he x) a i (t x)
  have hGaussian (φ : PlaneTest) : ∀ᵐ z∂J,(markedKernel p K (R₁ z)).map (fun g=>g φ)=
      gaussianReal (M (R₁ z) φ) (greenCov (z.1.outside (R₁ z).1) φ φ).toNNReal := by
    apply ae_anchorSampler_pred p a i hF
    filter_upwards [hGauss φ] with x hx
    have hRead' := hRead x
    rw [←hTr] at hRead'
    have hh := markedKernel_gaussian p K (R₁ (R x)) φ (kernelMean ⊤ K ((e x).record p.ρ (t x)) φ)
      (greenCov ((e x).outside (t x)) φ φ).toNNReal (by rwa [hRead'.1])
    rw [hh]
    congr 1
    unfold M markedKernelShift
    rw [hRead'.1,shift_apply_window]
  have hRep : ∀ᵐ z∂J,z.1.hasBanks p (R₁ z).1 ∧ Represents (M (R₁ z)) (z.1.outside (R₁ z).1) (z.1.mean p (R₁ z).1) := by
    apply ae_anchorSampler_pred p a i hF
    filter_upwards [hMean,hBank,hGen] with x hx hb hg
    have hRead' := hRead x
    rw [←hTr] at hRead'
    have ho : IsOpen ((e x).outside (t x)) := (isClosed_trace (e x) (t x) (hg (t x)).1 (hg (t x)).2.2.1).isOpen_compl
    obtain ⟨hEq,hBank'⟩ := liftRay_banks p hp (e x) (i-(e x).index a) (t x) (hb (t x)) ho
    refine ⟨hBank',?_⟩
    have hMh : Harmonic ((e x).outside (t x)) (fun z=>(e x).mean p (t x) z+(-((e x).index (t x)):ℤ)*p.r) :=
      fun z hz=>((hb (t x)).1 z hz).add (InnerProductSpace.harmonicAt_const _)
    have hh := represents_shift_const ho hMh hx ((historyIndex (R₁ (R x)):ℝ)*p.r)
    unfold M markedKernelShift
    rw [hRead'.1]
    apply represents_congr hh
    intro z hz
    change (e x).mean p (t x) z+(-((e x).index (t x)):ℤ)*p.r+(historyIndex (R₁ (R x)):ℝ)*p.r = (liftRay (e x) (i-(e x).index a)).mean p (t x) z
    rw [hEq hz,hRead'.2]
    push_cast
    ring
  let B : Set MarkedHistory := {z|a < z.1}
  have hB : MeasurableSet B := measurableSet_lt measurable_const measurable_fst
  have hT : {z : PlaneRay×PlaneField|a < τ z.1}=R₁ ⁻¹' B := by ext z;change (a < τ z.1) ↔ a < max a (τ z.1);simp
  have hRes : Given J' R₁ Prod.snd (markedKernel p K) := by
    change Given (J.restrict {z|a < τ z.1}) R₁ Prod.snd (markedKernel p K)
    rw [hT]
    exact given_restrict_record hGivenJ hB
  have hR₁eq : R₁=ᵐ[J'] H := by
    have htJ : AEMeasurable (fun z : PlaneRay×PlaneField=>τ z.1) J := hτJ.comp_measurable measurable_fst
    filter_upwards [ae_restrict_mem₀ (htJ.nullMeasurableSet_preimage (measurableSet_lt measurable_const measurable_id))] with z hz
    change a < τ z.1 at hz
    change (max a (τ z.1),z.1.absolute (max a (τ z.1)))=(τ z.1,z.1.absolute (τ z.1))
    rw [max_eq_right hz.le]
  refine ⟨markedKernel p K,inferInstance,M,hMm,RMk.given_congr hRes hR₁eq (ae_of_all _ fun _=>rfl),?_,?_⟩
  · intro φ
    filter_upwards [ae_restrict_of_ae (hGaussian φ),hR₁eq] with z hz he
    rw [he] at hz
    exact hz
  · filter_upwards [ae_restrict_of_ae hRep,hR₁eq] with z hz he
    rw [he] at hz
    exact hz

end IGBlueprint.Lib.N22_1
