import IGBlueprint.Lib.N22_1EntranceSampler
import IGBlueprint.Lib.N25_6RawRestartGiven
import IGBlueprint.Lib.N22_1ExactBankMean
import IGBlueprint.Lib.N22_1MarkedRecord

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N21_3 N21_1Pair LQGMetric

/-- The whole entrance assembly carries one absolute lift at time zero.
For every quotient stopping rule, its cut-normalized shift has a genuine
conditional real Gaussian law with the exact bank integer. -/
theorem exists_absolute_entrance_raw_data (p : Seed) (hp : p.good) :
    ∃ Q : Measure EntranceSample,∃ _ : IsProbabilityMeasure Q,∃ F : EntranceSample→PlaneField,
      Measurable F ∧ (Q.map (fun x=>(entranceJoin p x).1)=p.rayLaw) ∧
      (∀ n,(Q.map (sequenceCut n ∘ Prod.fst)).map Prod.fst=p.rayLaw) ∧
      (∀ᵐ x∂Q,reduceField p.r (F x)=reduceField p.r x.2) ∧
      (Q.map Prod.snd=(wpField p.r).map (anchorLift (seed_r_pos hp) mass_entrancePlaneAnchor)) ∧
      (∀ᵐ x∂Q,∀ t,(entranceJoin p x).1.hasBanks p t) ∧
      (∀ (τ : PlaneRay→ℝ),RecordStop p.rayLaw PlaneRay.past τ →
        let e := fun x : EntranceSample=>(entranceJoin p x).1
        let t := τ ∘ e
        let H := fun x=> (e x).record p.ρ (t x)
        let G := fun x=>shift (F x) (-((e x).index (t x):ℝ)*p.r)
        ∃ K : Kernel CutRec PlaneField,∃ _ : IsMarkovKernel K,
          Given Q H G K ∧
          (∀ φ : PlaneTest,∀ᵐ x∂Q,(K (H x)).map (fun g=>g φ)=gaussianReal (kernelMean ⊤ K (H x) φ)
            (greenCov ((e x).outside (t x)) φ φ).toNNReal) ∧
          (∀ᵐ x∂Q,Represents (kernelMean ⊤ K (H x)) ((e x).outside (t x))
            (fun z=>(e x).mean p (t x) z+(-((e x).index (t x)):ℤ)*p.r))) ∧
      ∃ L : CircleWord→Measure DiskPair,DiskKernels p.q p.b p.C L ∧
        ∀ (τ : PlaneRay→ℝ),RecordStop p.rayLaw PlaneRay.past τ →
          let e := fun x : EntranceSample=>(entranceJoin p x).1
          let t := τ ∘ e
          Given Q (fun x=>(e x).record p.ρ (t x))
            (fun x=>((e x).inward (t x),
              pullAdd punctured (localCoord ((e x).inv (t x)))
                (fun z=>-(e x).chartTerm p (t x) (localCoord ((e x).inv (t x)) z))
                (shift (F x) (-((e x).index (t x):ℝ)*p.r))))
            (fun z=>(L z.2.2).map (fun x : DiskPair=>(x.1,restrictField punctured x.2))) := by
  obtain ⟨L,hL,hRat,A,hA,hStop,E,hE,hAE,hSound⟩ := exists_common_stopped_mean p hp
  obtain ⟨Q,hQ,hQs,hQf,hG,hT,hField⟩ := exists_entrance_assembly p hp hL
  letI := hQ
  let e (x : EntranceSample) := (entranceJoin p x).1
  have he : Measurable e := measurable_fst.comp (measurable_entranceJoin p)
  have hLaw : Q.map e=p.rayLaw := by
    change Q.map (Prod.fst ∘ sequenceCut 0 ∘ Prod.fst)=_
    rw [←Measure.map_map measurable_fst ((measurable_sequenceCut 0).comp measurable_fst)]
    exact hQf 0
  have hFm := aemeasurable_selectedStopLift p hp hQf (aemeasurable_const : AEMeasurable (fun _ : EntranceSample=>(0:ℝ)) Q)
  let F := hFm.mk (selectedStopLift p (fun _=>0))
  have hRed := selectedZero_reduces p hp hQf hT hField
  have hRed' : ∀ᵐ x∂Q,reduceField p.r (F x)=reduceField p.r x.2 := by
    filter_upwards [hFm.ae_eq_mk,hRed] with x hx hy
    change selectedStopLift p (fun _=>0) x=F x at hx
    rwa [←hx]
  have hB := assembly_hasBanks p hp hL hQf hG hT
  have hgen (n : ℕ) : ∀ᵐ x∂Q,(sequenceCut n x.1).1.generated := by
    let U := sequenceCut n ∘ (Prod.fst : EntranceSample→EntranceSequence)
    have hUm : Measurable U := (measurable_sequenceCut n).comp measurable_fst
    exact ae_of_ae_map hUm.aemeasurable (ae_of_ae_map measurable_fst.aemeasurable ((hQf n).symm ▸ (rayLaw_planeLaw p hp).2.1.mono fun _ h=>h.1))
  have hn : ∀ᵐ x∂Q,(e x).normalized := ae_of_ae_map he.aemeasurable (hLaw.symm ▸ (rayLaw_planeLaw p hp).2.1.mono fun _ h=>h.2.2)
  have hSourceLift (t : EntranceSample→ℝ) :
      selectedStopLift p t=ᵐ[Q] fun x=>shift (F x) (-((e x).index (t x):ℝ)*p.r) := by
    filter_upwards [ae_all_iff.2 hgen,hn,hT,hFm.ae_eq_mk] with x hg hnorm hTrans hEq
    change selectedStopLift p t x=shift (F x) (-((e x).index (t x):ℝ)*p.r)
    change selectedStopLift p (fun _=>0) x=F x at hEq
    rw [selectedStopLift_absolute_transport p hp t x hg hnorm hTrans,hEq]
    rfl
  refine ⟨Q,hQ,F,hFm.measurable_mk,hLaw,hQf,hRed',hQs,hB,?_,L,hL,?_⟩
  swap
  · intro τ hτ
    dsimp only
    have hRaw := N25_6.assembly_raw_restart_on p hp hL hRat hQf hG hT hField hτ
    apply RMk.given_congr hRaw (ae_of_all _ fun _=>rfl)
    filter_upwards [hSourceLift (τ ∘ e)] with x hx
    rw [hx]
    rfl

  intro τ hτ
  dsimp only
  let t := τ ∘ e
  let H := fun x : EntranceSample=>(e x).record p.ρ (t x)
  let G := selectedStopLift p t
  let K := condDistrib G H Q
  have ht : AEMeasurable t Q := (hLaw.symm ▸ hτ.1).comp_measurable he
  have hHm : AEMeasurable H Q := (assembly_restart_on p hp hL hRat hQf hG hT hField hτ).1
  have hGm : AEMeasurable G Q := aemeasurable_selectedStopLift p hp hQf ht
  have hGiven : Given Q H G K := given_condDistrib hHm hGm
  obtain ⟨hRedG,hWindow⟩ := assembly_window_gaussian p hp hL hA hStop hE hAE hSound hQf hG hT hField hτ hHm
  have hLift : G=ᵐ[Q] fun x=>shift (F x) (-((e x).index (t x):ℝ)*p.r) := hSourceLift t
  have hGen : ∀ᵐ x∂Q,(e x).generated := hgen 0
  have hAll (φ : PlaneTest) := plane_kernel_gaussian_test hp hGiven hRedG hQs hGen
    (hWindow.mono fun x hx n=>by obtain ⟨M,hM,_⟩ := hx n;exact ⟨M,hM⟩) φ
  refine ⟨K,inferInstance,RMk.given_congr hGiven (ae_of_all _ fun _=>rfl) hLift,plane_kernel_mean_test hAll,?_⟩
  exact kernel_mean_represents_exact_index hGen hAll hWindow


theorem exists_absolute_entrance_data (p : Seed) (hp : p.good) :
    ∃ Q : Measure EntranceSample,∃ _ : IsProbabilityMeasure Q,∃ F : EntranceSample→PlaneField,
      Measurable F ∧ (Q.map (fun x=>(entranceJoin p x).1)=p.rayLaw) ∧
      (∀ n,(Q.map (sequenceCut n ∘ Prod.fst)).map Prod.fst=p.rayLaw) ∧
      (∀ᵐ x∂Q,reduceField p.r (F x)=reduceField p.r x.2) ∧
      (Q.map Prod.snd=(wpField p.r).map (anchorLift (seed_r_pos hp) mass_entrancePlaneAnchor)) ∧
      (∀ᵐ x∂Q,∀ t,(entranceJoin p x).1.hasBanks p t) ∧
      ∀ (τ : PlaneRay→ℝ),RecordStop p.rayLaw PlaneRay.past τ →
        let e := fun x : EntranceSample=>(entranceJoin p x).1
        let t := τ ∘ e
        let H := fun x=> (e x).record p.ρ (t x)
        let G := fun x=>shift (F x) (-((e x).index (t x):ℝ)*p.r)
        ∃ K : Kernel CutRec PlaneField,∃ _ : IsMarkovKernel K,
          Given Q H G K ∧
          (∀ φ : PlaneTest,∀ᵐ x∂Q,(K (H x)).map (fun g=>g φ)=gaussianReal (kernelMean ⊤ K (H x) φ)
            (greenCov ((e x).outside (t x)) φ φ).toNNReal) ∧
          (∀ᵐ x∂Q,Represents (kernelMean ⊤ K (H x)) ((e x).outside (t x))
            (fun z=>(e x).mean p (t x) z+(-((e x).index (t x)):ℤ)*p.r)) := by
  obtain ⟨Q,hQ,F,hF,hRay,hCuts,hRed,hAnchor,hBanks,hData,-⟩ :=
    exists_absolute_entrance_raw_data p hp
  exact ⟨Q,hQ,F,hF,hRay,hCuts,hRed,hAnchor,hBanks,hData⟩

end IGBlueprint.Lib.N22_1
