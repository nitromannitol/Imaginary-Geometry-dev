import IGBlueprint.Lib.N77_1FinMix

/-!
# Node 77.1: the ordered classification

* `probKernel` (A): the canonical laws are a probability kernel in the parameter.
* `mixtures` (B): every mixture of canonical laws satisfies `OrderedResampling'`; so the definition is not empty. No open input.
* `n77_1_of`: the corrected statement `Corrected` from the two open inputs `Fibre` (77.0) and `Ends` (81.1), read with the corrected
  definitions. 77.5 is not used.

`uniqueStep_of`: the mixture satisfies `OrderedResampling'` by (B), so 81.1 gives a Borel function of the first curve which has the
value `β` for almost every component. `hardStep_of`: condition on the pair of statistics; each fibre has fixed ends, so 77.0 applies.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N77_1Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N77_2Fin

variable {p : PairParameters}

/-- **(A)** -/
theorem probKernel (hp : p.good) : ProbKernelOn univ (canonicalPair p) := kernelStep p hp

/-- **(B)** -/
theorem mixtures (hp : p.good) (η : Measure ℝ) [IsProbabilityMeasure η] : OrderedResampling' p (Measure.bind η (canonicalPair p)) :=
  mixStep p hp _ (meas_canonical (kernelStep p hp)) (pairStep p hp) η inferInstance

/-- The mixing law is the law of the statistic. -/
theorem eta_of_ends (h : Ends) (hp : p.good) (η : Measure ℝ) [IsProbabilityMeasure η] {f : Curve → ℝ × ℝ} (hf : Measurable f)
    (he : ∀ᵐ x ∂Measure.bind η (canonicalPair p), f x.1 = windingStats p x.1) :
    (Measure.bind η (canonicalPair p)).map (fun x => (f x.1).1) = η := by
  have hK := kernelStep p hp
  have hm := meas_canonical hK
  have hW : Measurable fun x : DirectedPair => (f x.1).1 := measurable_fst.comp (hf.comp measurable_fst)
  ext E hE
  rw [Measure.map_apply hW hE,Measure.bind_apply (hW hE) hm.aemeasurable,←lintegral_indicator_one hE]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_bind hm.aemeasurable he] with β hβ
  have hs := (h p hp _ (pairStep p hp β)).2.2.2.2.1 β
  have hv : ∀ᵐ x ∂canonicalPair p β, (f x.1).1 = β := by
    filter_upwards [hβ,hs] with x h1 h2
    rw [h1]; exact h2
  have := hK.2 β (mem_univ β)
  by_cases hb : β ∈ E
  · rw [indicator_of_mem hb,Pi.one_apply]
    exact (prob_compl_eq_zero_iff (hW hE)).1 (measure_eq_zero_iff_ae_notMem.2 (hv.mono fun x hx hn => hn (by
      show (f x.1).1 ∈ E; rwa [hx])))
  · rw [indicator_of_notMem hb]
    exact measure_eq_zero_iff_ae_notMem.2 (hv.mono fun x hx hn => hb (hx ▸ hn))

/-- **(C)**, from 81.1. -/
theorem uniqueStep_of (h : Ends) : UniqueStep := by
  intro p hp η η' _ _ he
  obtain ⟨-,f,hf,hfe⟩ := (h p hp _ (mixtures hp η)).2.1
  have h1 := eta_of_ends h hp η hf hfe
  have h2 := eta_of_ends h hp η' hf (he ▸ hfe)
  rw [←h1,←h2,he]

/-- **(D)**, from 77.0 and 81.1. -/
theorem hardStep_of (h0 : Fibre) (h : Ends) : HardStep := by
  intro p hp P hP
  obtain ⟨h1,-,-,⟨J,hJ,hJe⟩,-,-⟩ := h p hp P hP
  have := hP.1
  have hK := kernelStep p hp
  have hm := meas_canonical hK
  -- the fibres have fixed ends
  have h2 := given_fibre (c := id) (d := id) measurable_id measurable_id (N24_2Fin.stdAe_std P) hJ (E := univ) MeasurableSet.univ
    (fun _ _ => rfl) (ae_of_all _ fun _ => mem_univ _)
    (q := fun j x => x.1.windingEnds p j.1 j.2 ∧ x.2.windingEnds p j.1 j.2) (h1.mono fun x hx => ⟨hx.1,hx.2.1⟩)
  have h3 : ∀ᵐ x ∂P, J ((windingStats p ∘ Prod.fst) x) = canonicalPair p ((windingStats p ∘ Prod.fst) x).1 := by
    filter_upwards [ae_of_ae_map hJ.1 hJe,h2] with x h4 h5
    exact ((h0 p hp).2.1 _ _ ⟨h4,h5.2.mono fun y hy => hy.2⟩).2.1
  have hF : AEMeasurable (fun x => ((windingStats p ∘ Prod.fst) x).1) P := measurable_fst.comp_aemeasurable hJ.1
  refine ⟨P.map fun x => ((windingStats p ∘ Prod.fst) x).1,(Measure.isProbabilityMeasure_map_iff hF).2 inferInstance,?_⟩
  ext s hs
  have hms : Measurable fun β => canonicalPair p β s := (Measure.measurable_coe hs).comp hm
  rw [Measure.bind_apply hs hm.aemeasurable,lintegral_map' hms.aemeasurable hF]
  have h4 := hJ.2.2.2.2 univ s MeasurableSet.univ hs
  rw [preimage_univ,Measure.restrict_univ] at h4
  have h5 : P {x | (windingStats p ∘ Prod.fst) x ∈ univ ∧ id x ∈ s} = P s := congrArg P (ext fun x => ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩)
  rw [←h5,h4]
  exact lintegral_congr_ae (h3.mono fun x hx => congrArg (fun N : Measure DirectedPair => N s) hx)

/-- **The corrected statement of 77.1** from 77.0 and 81.1. -/
theorem n77_1_of (h0 : Fibre) (h1 : Ends) : Corrected :=
  assembly kernelStep pairStep mixStep (uniqueStep_of h1) (hardStep_of h0 h1)

end IGBlueprint.Lib.N77_1Fin
