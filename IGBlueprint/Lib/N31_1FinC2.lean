import IGBlueprint.Lib.N31_1FinCoreStm
import IGBlueprint.Lib.N31_1FinN6Ker
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Node 31.1: the conditional law of the plane field given the record

`recordInt : RecordInt`. The record `R h = (ray F θ 0 h).absolute 0` is almost surely a ray with continuous coordinates, and
such rays have a standard Borel code (`N22_1Fin.rayCode`). `exists_ray_ker`: hence there is a Markov kernel `ν` with
`P.map (a, ω) = P.map a ⊗ₘ ν` for each almost surely measurable ray `a`. The other clauses hold for every such kernel
(`ae_ker`, `ker_diag`, `le_of_ker`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **A conditional law given a ray**, although the space of rays is not standard Borel. -/
theorem exists_ray_ker [StandardBorelSpace Ω] [Nonempty Ω] {a : Ω → PlaneRay} (ha : AEMeasurable a P)
    (hg : ∀ᵐ ω ∂P, a ω ∈ N22_1Fin.Good) :
    ∃ ν : Kernel PlaneRay Ω, IsMarkovKernel ν ∧ P.map (fun ω => (a ω, ω)) = P.map a ⊗ₘ ν := by
  have hc := N22_1Fin.measurable_rayCode
  have hd := N22_1Fin.measurable_rayDecode
  let c : Ω → N22_1Fin.RayPath := fun ω => N22_1Fin.rayCode (ha.mk a ω)
  have hcm : Measurable c := hc.comp ha.measurable_mk
  let κ : Kernel N22_1Fin.RayPath Ω := condDistrib id c P
  have hκ : P.map c ⊗ₘ κ = P.map fun ω => (c ω, ω) :=
    compProd_map_condDistrib (μ := P) (X := c) (Y := id) hcm.aemeasurable aemeasurable_id
  have : IsProbabilityMeasure (P.map a) := (Measure.isProbabilityMeasure_map_iff ha).2 inferInstance
  have : IsProbabilityMeasure (P.map c) := (Measure.isProbabilityMeasure_map_iff hcm.aemeasurable).2 inferInstance
  have haq : AEMeasurable (fun ω => (a ω, ω)) P := ha.prodMk aemeasurable_id
  have : IsProbabilityMeasure (P.map fun ω => (a ω, ω)) :=
    (Measure.isProbabilityMeasure_map_iff haq).2 inferInstance
  refine ⟨κ.comap N22_1Fin.rayCode hc, inferInstance, Measure.ext_prod fun {S B} hS hB => ?_⟩
  have hS' : MeasurableSet (N22_1Fin.rayDecode ⁻¹' S) := hd hS
  have h1 : ∀ᵐ ω ∂P, c ω = N22_1Fin.rayCode (a ω) ∧ N22_1Fin.rayDecode (c ω) = a ω := by
    filter_upwards [ha.ae_eq_mk, hg] with ω h1 h2
    have h3 : c ω = N22_1Fin.rayCode (a ω) := congrArg N22_1Fin.rayCode h1.symm
    exact ⟨h3, by rw [h3, N22_1Fin.rayDecode_rayCode h2]⟩
  have e1 : (P.map fun ω => (a ω, ω)) (S ×ˢ B) = (P.map fun ω => (c ω, ω)) ((N22_1Fin.rayDecode ⁻¹' S) ×ˢ B) := by
    have hcq : Measurable fun ω => (c ω, ω) := hcm.prodMk measurable_id
    rw [Measure.map_apply_of_aemeasurable haq (hS.prod hB), Measure.map_apply hcq (hS'.prod hB)]
    refine measure_congr (h1.mono fun ω h => propext ?_)
    show (a ω ∈ S ∧ ω ∈ B) ↔ (N22_1Fin.rayDecode (c ω) ∈ S ∧ ω ∈ B)
    rw [h.2]
  have hm : Measurable fun x => (κ.comap N22_1Fin.rayCode hc) x B := (κ.comap _ hc).measurable_coe hB
  rw [e1, ← hκ, Measure.compProd_apply_prod hS' hB, Measure.compProd_apply_prod hS hB,
    ← lintegral_indicator hS', ← lintegral_indicator hS,
    lintegral_map ((κ.measurable_coe hB).indicator hS') hcm, lintegral_map' (hm.indicator hS).aemeasurable ha]
  refine lintegral_congr_ae (h1.mono fun ω h => ?_)
  have h2 : c ω ∈ N22_1Fin.rayDecode ⁻¹' S ↔ a ω ∈ S := by rw [mem_preimage, h.2]
  by_cases hs : a ω ∈ S
  · beta_reduce
    rw [indicator_of_mem hs, indicator_of_mem (h2.2 hs), Kernel.comap_apply, h.1]
  · beta_reduce
    rw [indicator_of_notMem hs, indicator_of_notMem fun h => hs (h2.1 h)]

/-- **An estimate for almost every record is an estimate for the law.** -/
theorem le_of_ker {A : Type} [MeasurableSpace A] {a : Ω → A} {ν : Kernel A Ω} [IsMarkovKernel ν]
    (ha : AEMeasurable a P) (hν : P.map (fun ω => (a ω, ω)) = P.map a ⊗ₘ ν) {B : Set Ω} {b : ℝ≥0∞}
    (hB : NullMeasurableSet B P) (h : ∀ᵐ ω ∂P, ν (a ω) B ≤ b) : P B ≤ b := by
  have : IsProbabilityMeasure (P.map a) := (Measure.isProbabilityMeasure_map_iff ha).2 inferInstance
  obtain ⟨T, -, hT, hTB⟩ := hB.exists_measurable_superset_ae_eq
  have h1 : ∀ᵐ ω ∂P, ν (a ω) T = ν (a ω) B := by
    filter_upwards [ae_of_ae_map ha (ae_ker ha hν (eventuallyEqSet_iff.1 hTB))] with ω h2
    exact measure_congr (eventuallyEqSet_iff.2 h2)
  have h2 : P T = ∫⁻ ω, ν (a ω) T ∂P := by
    have e : (P.map fun ω => (a ω, ω)) (univ ×ˢ T) = P T := by
      have hq : AEMeasurable (fun ω => (a ω, ω)) P := ha.prodMk aemeasurable_id
      rw [Measure.map_apply_of_aemeasurable hq (MeasurableSet.univ.prod hT)]
      congr 1
      ext ω
      exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    rw [← e, hν, Measure.compProd_apply_prod MeasurableSet.univ hT, Measure.restrict_univ,
      lintegral_map' (ν.measurable_coe hT).aemeasurable ha]
  rw [← measure_congr hTB, h2]
  calc ∫⁻ ω, ν (a ω) T ∂P ≤ ∫⁻ _, b ∂P := lintegral_mono_ae (by
        filter_upwards [h, h1] with ω h3 h4
        rw [h4]; exact h3)
    _ = b := by rw [lintegral_const, measure_univ, mul_one]

/-- **The conditional law given the record.** -/
theorem recordInt : RecordInt := by
  intro k hk F hF θ R
  have hprob := isProb_plaw (good hk)
  have hstd : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have he : Measurable (ray F θ 0) := hF.1.comp (measurable_nf _ _ _)
  have hgood : ∀ᵐ h ∂plaw (sd k), ray F θ 0 h ∈ N22_1Fin.Good :=
    (ae_ray hk hF θ 0).mono fun h h1 => h1.full.st.1
  have hR : AEMeasurable R (plaw (sd k)) :=
    (N22_1Fin.aemeasurable_absolute ((ae_map_iff he.aemeasurable N22_1Fin.measurableSet_good).2 hgood)
      (τ := fun _ => 0) aemeasurable_const).comp_aemeasurable he.aemeasurable
  have hRg : ∀ᵐ h ∂plaw (sd k), R h ∈ N22_1Fin.Good := hgood.mono fun h h1 => N22_1Fin.good_absolute h1 0
  obtain ⟨ν, hνm, hν⟩ := exists_ray_ker hR hRg
  exact ⟨ν, hνm, hν, fun Q hQ => ae_of_ae_map hR (ae_ker hR hν hQ), ae_of_ae_map hR (ker_diag hR hν hRg),
    fun B b hB h => le_of_ker hR hν hB h⟩

end IGBlueprint.Lib.N31_1Fin
