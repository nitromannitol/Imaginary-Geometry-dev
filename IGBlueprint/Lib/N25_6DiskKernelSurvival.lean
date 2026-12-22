import IGBlueprint.Lib.N25_6LegalSurvival
import IGBlueprint.Lib.N25_6DiskProjection
import InteractingSLE.Spec.Supplement.GW3LawJointIndep
import IGBlueprint.Lib.N21_3Char

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N21_1Pair

/-- The radial active disk is one open component of the entire
residual. A compact test in that component has the exact same
covariance under the full residual and the active component. -/
theorem active_disk_covariance {r : Radial} (hr : r.valid) {t : ℝ≥0}
    (ht : (t:ℝ≥0∞)<r.life) {φ : DiskTest} (hφ : tsupport φ⊆r.dom t) :
    greenCov (r.residual t) φ φ=greenCov (r.dom t) φ φ := by
  have hR:=radial_residual_open hr ht
  have he : r.dom t=connectedComponentIn (r.residual t) 0:=(hr.2 t ht).2.2.2.2.2
  have hDom : IsOpen (r.dom t):=he.symm ▸ hR.1.connectedComponentIn
  have hSub : r.dom t⊆r.residual t:=he.symm ▸ connectedComponentIn_subset _ _
  exact InteractingSLE.Theorem14.GW3Joint.zeroGFFTestCov_eq_of_split hDom hR.2.1 hSub hφ hφ

/-- The actual strict disk-kernel law satisfies the survivor test on
every legal word. The existing sealed mean supplies the local mean,
the residual Green character and the exact projection law. -/
theorem legal_disk_kernel_survival {q b C : ℝ} (hq : 0<q)
    {L : CircleWord→Measure DiskPair} (hL : DiskKernels q b C L)
    {a : CircleWord} (ha : a.legal) : DiskSurvival q b C a (L a) := by
  let P:=L a
  let μ:=b/Real.sqrt q
  letI : IsProbabilityMeasure P:=hL.1.2 a ha.1
  obtain ⟨hCouple,_,M,hSealed,hStop⟩:=hL.2 a ha.1
  have hf : P.map Prod.fst=radial q μ a:=hCouple.1
  have hLife : ∀ᵐ x∂P,x.1.life=⊤ := ae_of_ae_map measurable_fst.aemeasurable
    (hf.symm ▸ legal_radial_life_top (μ:=μ) hq ha)
  have hValid : ∀ᵐ x∂P,x.1.valid := ae_of_ae_map measurable_fst.aemeasurable
    (hf.symm ▸ (ae_radial_valid_all (μ:=μ) hq ha.1).mono fun _ h=>h.1)
  have hSealed' := ae_of_ae_map measurable_fst.aemeasurable (hf.symm ▸ hSealed)
  have hMean : HarmonicDist (regular dWin (a.harmonic q C)) D := by
    refine ⟨a.harmonic q C,(N21_1.boundary a q C).1,?_⟩
    intro φ hφ
    exact N25_2.regular_apply (locallyIntegrable_diskHarmonic a q C) φ
  refine ⟨inferInstance,hCouple,hLife,?_⟩
  intro τ hτ
  let H := fun x:DiskPair=>x.1.record a (τ x.1)
  let R := fun x:DiskPair=>x.1.residual (τ x.1)
  let A := fun x:DiskPair=>x.1.dom (τ x.1)
  let m := fun x:DiskPair=>M x.1 (τ x.1)
  have hLive : ∀ᵐ x∂P,(τ x.1:ℝ≥0∞)<x.1.life:=hLife.mono fun x hx=>hx ▸ ENNReal.coe_lt_top
  have hν : P.restrict {x:DiskPair | (τ x.1:ℝ≥0∞)<x.1.life}=P:=Measure.restrict_eq_self_of_ae_mem hLive
  have hG := hStop τ (hf ▸ hτ)
  dsimp only at hG
  rw [hν] at hG
  have hGreen : GreenGiven P (readSigma P H) Prod.snd m R:=hG.1
  have hGeom : ∀ᵐ x∂P,IsOpen (R x)∧R x⊆D∧HarmonicDist (m x) (R x)∧A x⊆R x := by
    filter_upwards [hValid,hSealed',hLive] with x hv hs hl
    have he : A x=connectedComponentIn (R x) 0:=(hv.2 _ hl).2.2.2.2.2
    exact ⟨(radial_residual_open hv hl).1,sdiff_subset,(hs _ hl).2.1,he.symm ▸ connectedComponentIn_subset _ _⟩
  have hPT : ProjectionTest P (readSigma P H) Prod.snd (a.harmonic q C) R :=
    DiskProjection.projectionTest_of (N21_3.readSigma_le P H) measurable_snd hMean
      (hGeom.mono fun _ h=>⟨h.1,h.2.1,h.2.2.1⟩)
      (fun φ=>by simpa only [cis,mul_comm] using hGreen.2.2 φ)
  refine ⟨?_,?_⟩
  · intro n v hv u
    filter_upwards [hGeom,hPT n v hv u] with x hx hT hsupp
    exact hT (fun i=>(hsupp i).trans hx.2.2.2)
  · intro φ
    filter_upwards [hGreen.2.2 φ,hSealed',hValid,hLive] with x hc hs hv hl hφ
    rw [hc,(hs _ hl).1 φ hφ,active_disk_covariance hv hl hφ]
    rfl

end IGBlueprint.Lib.N25_6
