import IGBlueprint.Lib.N21_2PlaneKernelMean
import IGBlueprint.Lib.N21_2GivenChar
import IGBlueprint.Lib.N21_2EntranceAe

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair LQGMetric

theorem stopped_plane_modGiven (p : Seed) (hp : p.good)
    {Q : Measure EntranceSample} [IsProbabilityMeasure Q]
    (hQ : (Q.map (sequenceCut 0 ∘ Prod.fst)).map Prod.fst=p.rayLaw)
    {τ : PlaneRay→ℝ} {F : EntranceSample→PlaneField}
    {K : Kernel CutRec PlaneField} [IsMarkovKernel K]
    (hGiven : Given Q (fun x=>(entranceJoin p x).1.record p.ρ (τ (entranceJoin p x).1)) F K)
    (hred : ∀ᵐ x∂Q,reduceField p.r (F x)=reduceField p.r x.2)
    (hH : AEMeasurable (fun x : PlanePair p=>x.1.record p.ρ (τ x.1)) (Q.map (entranceJoin p)))
    (hGen : ∀ᵐ x∂Q,(entranceJoin p x).1.generated)
    (hG : ∀ φ : PlaneTest,∀ᵐ x∂Q,(K ((entranceJoin p x).1.record p.ρ (τ (entranceJoin p x).1))).map (fun g=>g φ)=
      gaussianReal (kernelMean ⊤ K ((entranceJoin p x).1.record p.ρ (τ (entranceJoin p x).1)) φ)
        (greenCov ((entranceJoin p x).1.outside (τ (entranceJoin p x).1)) φ φ).toNNReal) :
    let J := Q.map (entranceJoin p)
    let H := fun x : PlanePair p=>x.1.record p.ρ (τ x.1)
    let M := kernelMean ⊤ K ∘ hH.mk H
    ModGreenGiven J (readSigma J H) Prod.snd M (fun x=>x.1.outside (τ x.1)) := by
  intro J H M
  let H₀ := hH.mk H
  have hH₀ : Measurable H₀ := hH.measurable_mk
  have hHE : H=ᵐ[J] H₀ := hH.ae_eq_mk
  have hIm := measurable_entranceJoin p
  let R := K.map (reduceField p.r)
  have hRm : Measurable (reduceField (U:=⊤) p.r) := fun _ h=>h
  letI : IsMarkovKernel R := Kernel.IsMarkovKernel.map _ hRm
  have hR := given_recode hGiven (R:=id) (S:=fun z : CutRec×PlaneField=>reduceField p.r z.2)
    measurable_id (hRm.comp measurable_snd) R (ae_of_all _ fun z=>(Kernel.map_apply K hRm z).symm)
  have hQGiven : Given Q (H ∘ entranceJoin p) (Prod.snd ∘ entranceJoin p) R := by
    apply RMk.given_congr hR (ae_of_all _ fun _=>rfl)
    exact hred
  have hJGiven : Given J H Prod.snd R := given_pushforward hIm.aemeasurable hH measurable_snd.aemeasurable hQGiven
  have hJGiven₀ : Given J H₀ Prod.snd R := RMk.given_congr hJGiven hHE (ae_of_all _ fun _=>rfl)
  have hGJ (φ : PlaneTest) : ∀ᵐ x∂J,(K (H x)).map (fun g=>g φ)=
      gaussianReal (kernelMean ⊤ K (H x) φ) (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal := by
    exact ae_entranceJoin p hp hQ (hG φ)
  have hGenJ : ∀ᵐ x∂J,x.1.generated := ae_entranceJoin p hp hQ hGen
  have hMm : Measurable M := (measurable_kernelMean ⊤ K).comp hH₀
  have hRead : Measurable[readSigma J H₀] H₀ := fun S hS=>
    MeasurableSpace.measurableSet_generateFrom ⟨hH₀ hS,H₀ ⁻¹' S,⟨S,hS,rfl⟩,ae_of_all _ fun _=>Iff.rfl⟩
  rw [disk_readSigma_congr hHE]
  refine ⟨hMm.aemeasurable,fun B hB=>⟨M ⁻¹' B,((measurable_kernelMean ⊤ K).comp hRead) hB,ae_of_all _ fun _=>Iff.rfl⟩,?_⟩
  intro φ hφ
  let f (g : WPField p.r) := g.character φ
  have hfm : Measurable f := measurable_character_window (seed_r_pos hp) mass_entrancePlaneAnchor
  have hb (g : WPField p.r) : ‖f g‖≤1 := (norm_cis _).le
  apply (condExp_readSigma_given hH₀ hJGiven₀ hfm hb).trans
  filter_upwards [hHE,hGJ φ,hGenJ] with x hx hLaw he
  change (∫ g,f g∂R (H₀ x))=charGaussian (kernelMean ⊤ K (H₀ x) φ) (greenCov (x.1.outside (τ x.1)) φ φ)
  rw [← hx,Kernel.map_apply K hRm,integral_map hRm.aemeasurable hfm.aestronglyMeasurable]
  simp_rw [show ∀ g : PlaneField,f (reduceField p.r g)=cis (g φ) from character_reduce_window (seed_r_pos hp) mass_entrancePlaneAnchor hφ]
  have hv : 0≤greenCov (x.1.outside (τ x.1)) φ φ := by rw [plane_greenCov_inner he];exact real_inner_self_nonneg
  simpa using gaussian_eval_char hv hLaw 1

end IGBlueprint.Lib.N21_2
