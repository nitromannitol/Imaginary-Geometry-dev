import IGBlueprint.Lib.N22_1FinLift

/-!
# Node 31.1, piece N6: conditional laws

* `law_of_coupling`: a reading `D` which is a function of a coupled variable has the conditional law of that variable, also
  given another code `a` of the conditioning variable `f`.
* `ae_ker`, `ker_map`, `ker_diag`: passing from the law of the pair `(a, ω)` to the conditional law `ν a` of `ω`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib

variable {Ω X Y Z T A : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace T] [MeasurableSpace A] {P : Measure Ω} [IsProbabilityMeasure P]

theorem law_of_coupling {f : Ω → X} {G : Ω → Y} (hfG : AEMeasurable (fun ω => (f ω, G ω)) P)
    {κA : Kernel (X × Y) Z} [IsMarkovKernel κA] {κ : Kernel X Z} [IsMarkovKernel κ]
    (h : ((P.map fun ω => (f ω, G ω)) ⊗ₘ κA).map (fun z => (z.1.1, z.2)) = P.map f ⊗ₘ κ)
    {R : Z → T} (hR : Measurable R) {D : Ω → T} (hD : AEMeasurable D P)
    (hDR : ∀ᵐ ω ∂P, ∀ᵐ g ∂κA (f ω, G ω), R g = D ω)
    {a : Ω → A} (ha : AEMeasurable a P) {φ : X → A} (hφ : Measurable φ) {ψ : A → X} (hψ : Measurable ψ)
    (h1 : ∀ᵐ ω ∂P, a ω = φ (f ω)) (h2 : ∀ᵐ ω ∂P, f ω = ψ (a ω)) :
    P.map (fun ω => (a ω, D ω)) = P.map a ⊗ₘ ((κ.map R).comap ψ hψ) := by
  have hf : AEMeasurable f P := measurable_fst.comp_aemeasurable hfG
  have : IsProbabilityMeasure (P.map a) := (Measure.isProbabilityMeasure_map_iff ha).2 inferInstance
  have : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf).2 inferInstance
  have : IsProbabilityMeasure (P.map fun ω => (f ω, G ω)) :=
    (Measure.isProbabilityMeasure_map_iff hfG).2 inferInstance
  have : IsProbabilityMeasure (P.map fun ω => (a ω, D ω)) :=
    (Measure.isProbabilityMeasure_map_iff (ha.prodMk hD)).2 inferInstance
  have : IsMarkovKernel (κ.map R) := Kernel.IsMarkovKernel.map κ hR
  refine Measure.ext_prod fun {S B} hS hB => ?_
  have hB' : MeasurableSet (R ⁻¹' B) := hR hB
  have hS' : MeasurableSet (φ ⁻¹' S) := hφ hS
  have hSX : MeasurableSet ((Prod.fst : X × Y → X) ⁻¹' (φ ⁻¹' S)) := measurable_fst hS'
  -- the common value
  have e1 : (P.map f ⊗ₘ κ) ((φ ⁻¹' S) ×ˢ (R ⁻¹' B)) =
      ∫⁻ ω, (φ ⁻¹' S).indicator (fun x => κ x (R ⁻¹' B)) (f ω) ∂P := by
    rw [Measure.compProd_apply_prod hS' hB', ← lintegral_indicator hS',
      lintegral_map' ((κ.measurable_coe hB').indicator hS').aemeasurable hf]
  have e2 : (P.map f ⊗ₘ κ) ((φ ⁻¹' S) ×ˢ (R ⁻¹' B)) =
      ∫⁻ ω, ((Prod.fst : X × Y → X) ⁻¹' (φ ⁻¹' S)).indicator (fun w => κA w (R ⁻¹' B)) (f ω, G ω) ∂P := by
    have hq : Measurable fun z : (X × Y) × Z => (z.1.1, z.2) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    rw [← h, Measure.map_apply hq (hS'.prod hB')]
    have e : (fun z : (X × Y) × Z => (z.1.1, z.2)) ⁻¹' ((φ ⁻¹' S) ×ˢ (R ⁻¹' B)) =
        ((Prod.fst : X × Y → X) ⁻¹' (φ ⁻¹' S)) ×ˢ (R ⁻¹' B) := rfl
    rw [e, Measure.compProd_apply_prod hSX hB', ← lintegral_indicator hSX,
      lintegral_map' ((κA.measurable_coe hB').indicator hSX).aemeasurable hfG]
  have hBK : Measurable fun x => ((κ.map R).comap ψ hψ) x B := ((κ.map R).comap ψ hψ).measurable_coe hB
  rw [Measure.compProd_apply_prod hS hB, ← lintegral_indicator hS, lintegral_map' (hBK.indicator hS).aemeasurable ha,
    Measure.map_apply_of_aemeasurable (ha.prodMk hD) (hS.prod hB)]
  have e3 : ∫⁻ ω, S.indicator (fun x => ((κ.map R).comap ψ hψ) x B) (a ω) ∂P =
      ∫⁻ ω, (φ ⁻¹' S).indicator (fun x => κ x (R ⁻¹' B)) (f ω) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [h1, h2] with ω h1 h2
    have hm : a ω ∈ S ↔ f ω ∈ φ ⁻¹' S := by rw [h1]; rfl
    by_cases hs : a ω ∈ S
    · rw [indicator_of_mem hs, indicator_of_mem (hm.1 hs), Kernel.comap_apply, ← h2,
        Kernel.map_apply _ hR, Measure.map_apply hR hB]
    · rw [indicator_of_notMem hs, indicator_of_notMem fun h => hs (hm.2 h)]
  rw [e3, ← e1, e2]
  have hN : NullMeasurableSet ((fun ω => (a ω, D ω)) ⁻¹' S ×ˢ B) P :=
    (ha.prodMk hD).nullMeasurableSet_preimage (hS.prod hB)
  rw [← lintegral_indicator_one₀ hN]
  refine lintegral_congr_ae ?_
  filter_upwards [h1, hDR] with ω h1 h3
  have hm : a ω ∈ S ↔ (f ω, G ω) ∈ (Prod.fst : X × Y → X) ⁻¹' (φ ⁻¹' S) := by rw [h1]; rfl
  by_cases hs : a ω ∈ S
  · rw [indicator_of_mem (hm.1 hs)]
    by_cases hd : D ω ∈ B
    · rw [indicator_of_mem (show ω ∈ (fun ω => (a ω, D ω)) ⁻¹' S ×ˢ B from ⟨hs, hd⟩)]
      have : κA (f ω, G ω) (R ⁻¹' B) = 1 := by
        rw [← prob_compl_eq_zero_iff hB', ← mem_ae_iff]
        filter_upwards [h3] with g hg
        show R g ∈ B
        rw [hg]; exact hd
      rw [this]; rfl
    · rw [indicator_of_notMem (fun h : ω ∈ (fun ω => (a ω, D ω)) ⁻¹' S ×ˢ B => hd h.2)]
      refine (measure_eq_zero_iff_ae_notMem.2 ?_).symm
      filter_upwards [h3] with g hg h
      exact hd (hg ▸ h)
  · rw [indicator_of_notMem fun h => hs (hm.2 h),
      indicator_of_notMem (fun h : ω ∈ (fun ω => (a ω, D ω)) ⁻¹' S ×ˢ B => hs h.1)]

variable {a : Ω → A} {ν : Kernel A Ω} [IsMarkovKernel ν]

theorem ae_ker (ha : AEMeasurable a P) (hν : P.map (fun ω => (a ω, ω)) = P.map a ⊗ₘ ν) {Q : Ω → Prop}
    (h : ∀ᵐ ω ∂P, Q ω) : ∀ᵐ x ∂P.map a, ∀ᵐ ω ∂ν x, Q ω := by
  have : IsProbabilityMeasure (P.map a) := (Measure.isProbabilityMeasure_map_iff ha).2 inferInstance
  have hm : AEMeasurable (fun ω => (a ω, ω)) P := ha.prodMk aemeasurable_id
  have e : (P.map fun ω => (a ω, ω)).map Prod.snd = P := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hm]
    exact Measure.map_id
  have h1 : ∀ᵐ x ∂P.map (fun ω => (a ω, ω)), Q x.2 := by
    refine ae_of_ae_map (p := Q) measurable_snd.aemeasurable ?_
    rw [e]; exact h
  rw [hν] at h1
  exact Measure.ae_ae_of_ae_compProd h1

/-- The conditional law of a reading. -/
theorem ker_map [MeasurableSpace.CountablyGenerated T] (ha : AEMeasurable a P)
    (hν : P.map (fun ω => (a ω, ω)) = P.map a ⊗ₘ ν) {D : Ω → T} (hD : AEMeasurable D P) {κ : Kernel A T}
    [IsMarkovKernel κ] (h : P.map (fun ω => (a ω, D ω)) = P.map a ⊗ₘ κ) :
    ∀ᵐ x ∂P.map a, AEMeasurable D (ν x) ∧ (ν x).map D = κ x := by
  have : IsProbabilityMeasure (P.map a) := (Measure.isProbabilityMeasure_map_iff ha).2 inferInstance
  have hm := hD.measurable_mk
  have : IsMarkovKernel (ν.map (hD.mk D)) := Kernel.IsMarkovKernel.map ν hm
  have h1 : P.map a ⊗ₘ (ν.map (hD.mk D)) = P.map a ⊗ₘ κ := by
    have hq : AEMeasurable (fun ω => (a ω, ω)) P := ha.prodMk aemeasurable_id
    rw [← h, Measure.compProd_map hm, ← hν,
      AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap hm).aemeasurable hq]
    exact Measure.map_congr (hD.ae_eq_mk.mono fun ω hω => Prod.ext rfl hω.symm)
  filter_upwards [Kernel.ae_eq_of_compProd_eq h1, ae_ker ha hν hD.ae_eq_mk] with x h2 h3
  refine ⟨⟨_, hm, h3⟩, ?_⟩
  rw [← h2, Kernel.map_apply _ hm]
  exact Measure.map_congr h3

/-- The conditional law given a ray charges the samples with this ray. -/
theorem ker_diag {a : Ω → PlaneRay} {ν : Kernel PlaneRay Ω} [IsMarkovKernel ν] (ha : AEMeasurable a P)
    (hν : P.map (fun ω => (a ω, ω)) = P.map a ⊗ₘ ν) (hg : ∀ᵐ ω ∂P, a ω ∈ N22_1Fin.Good) :
    ∀ᵐ x ∂P.map a, ∀ᵐ ω ∂ν x, a ω = x := by
  have : IsProbabilityMeasure (P.map a) := (Measure.isProbabilityMeasure_map_iff ha).2 inferInstance
  have hm := ha.measurable_mk
  have hc := N22_1Fin.measurable_rayCode
  have h1 : ∀ᵐ x ∂P.map (fun ω => (a ω, ω)), N22_1Fin.rayCode x.1 = N22_1Fin.rayCode (ha.mk a x.2) := by
    refine (ae_map_iff (ha.prodMk aemeasurable_id)
      (measurableSet_eq_fun (hc.comp measurable_fst) (hc.comp (hm.comp measurable_snd)))).2 ?_
    filter_upwards [ha.ae_eq_mk] with ω hω
    show N22_1Fin.rayCode (a ω) = N22_1Fin.rayCode (ha.mk a ω)
    rw [← hω]
  rw [hν] at h1
  have h2 : ∀ᵐ x ∂P.map a, x ∈ N22_1Fin.Good := (ae_map_iff ha N22_1Fin.measurableSet_good).2 hg
  filter_upwards [Measure.ae_ae_of_ae_compProd h1, h2, ae_ker ha hν (hg.and ha.ae_eq_mk)] with x h1 h2 h3
  filter_upwards [h1, h3] with ω h1 h3
  rw [← N22_1Fin.rayDecode_rayCode h2, h1, ← h3.2, N22_1Fin.rayDecode_rayCode h3.1]

end IGBlueprint.Lib.N31_1Fin
