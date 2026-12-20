import IGBlueprint.Lib.N21_1DiskRestartKernelRead
import IGBlueprint.Lib.N21_1DiskTerminalFiberChar

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)

/-- The Borel terminal reads reconstruct actual Gaussian tested values
under each ordered radial law. -/
theorem ae_diskParam_eval {q b : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.ordered)
    {J : DiskTest → Radial → ℝ} (hJm : ∀ φ,Measurable (J φ))
    (hJ : ∀ φ,TendstoInMeasure (radial q (b/Real.sqrt q) a)
      (fun n r => diskPredRead a q b Radial.life φ n (encodeRadial r)) atTop (J φ)) :
    ∀ᵐ p ∂((radial q (b/Real.sqrt q) a).prod gam),∀ n,
      diskGaussField a.data.length id Radial.life J p (diskGen n)=diskGaussValues a.data.length id Radial.life J p n := by
  obtain ⟨Q,I,hQ,hLaw,hI,hG,_,_⟩ := exists_diskExperimentJoint (C := 0) (b := b) hq ha
  let P : Measure RadialExperimentCode := Q
  let X := decodeRadial ∘ (Prod.snd : RadialExperimentCode → RadialCode)
  have hs := hQ.radialSDE
  have hc (ω : RadialExperimentCode) := decodeRadial_continuous ω.2
  have hBc (ω : RadialExperimentCode) := continuous_decodeAngle ω.1
  have hτ : IsStoppingTime (filt experimentFiltration P) (Radial.life ∘ X) :=
    fun t => Ito.le_usualAugmentation experimentFiltration P t _ (isStoppingTime_radial_life hs.2.2.2.1 t)
  have hJ' (φ : DiskTest) : TendstoInMeasure P (predSum (stoppedProcess experimentBrownian (Radial.life ∘ X)) (diskIntegrand a.data.length X φ)) atTop (J φ ∘ X) := by
    obtain ⟨j,hjm,hj,hEq⟩ := disk_terminal_read_limit hq ha hs hLaw hc φ (hI φ).2.2
    letI := (radial_probKernelOn q (b/Real.sqrt q) hq).2 _ ha
    have hE : j=ᵐ[radial q (b/Real.sqrt q) a] J φ := tendstoInMeasure_ae_unique hj (hJ φ)
    have he : (j ∘ X)=ᵐ[P] J φ ∘ X := by
      change ∀ᵐ ω ∂P,j (X ω)=J φ (X ω)
      exact ae_of_ae_map (p := fun r => j r=J φ r) hs.2.1.aemeasurable (hLaw.symm ▸ hE)
    exact ((hI φ).2.2).congr_right (hEq.symm.trans he)
  have hMix := map_diskGaussValues_eq hq ha hs hLaw hc hBc hτ (fun φ => (hJm φ).comp hs.2.1) hJ'
  have hprod : (P.map X).prod gam=(P.prod gam).map (Prod.map X id) := by
    rw [← Measure.map_prod_map P gam hs.2.1 measurable_id,Measure.map_id]
  apply ae_diskGaussField_eval measurable_id IGBlueprint.Lib.OneUnique.measurable_life a.data.length hJm
  rw [← hLaw,hprod,Measure.map_map (measurable_diskGaussValues measurable_id IGBlueprint.Lib.OneUnique.measurable_life _ hJm) (hs.2.1.prodMap measurable_id)]
  exact hMix

end IGBlueprint.Lib.N21_1Pair
