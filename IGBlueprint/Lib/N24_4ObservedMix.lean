import IGBlueprint.Lib.N24_4BoundedMix
import IGBlueprint.Lib.N24_4Factor
import IGBlueprint.Lib.N21_3Stop

/-! Pull back event mixing to the completed sigma field of an observable. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
namespace IGBlueprint.Lib.N24_4
open N21_3

theorem observed_mix {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {T : Ω → Ω} {S : X → X} {R : Ω → X}
    (hT : MeasurePreserving T P P) (hr : Measurable R) (hS : Measurable S)
    (he : (S ∘ R) =ᵐ[P] (R ∘ T))
    (ht : ∀ A B, MeasurableSet A → MeasurableSet B →
      Tendsto (corr (P.map R) S A B) atTop (𝓝 ((P.map R).real A * (P.map R).real B)))
    (A B : Set Ω) (hA : MeasurableSet[readSigma P R] A) (hB : MeasurableSet[readSigma P R] B) :
    Tendsto (corr P T A B) atTop (𝓝 (P.real A * P.real B)) := by
  obtain ⟨_,⟨C,hC,rfl⟩,ha⟩ := known_of_readSigma P R hA
  obtain ⟨_,⟨D,hD,rfl⟩,hb⟩ := known_of_readSigma P R hB
  have eq {U : Set X} (hU : MeasurableSet U) : (P.map R).real U = P.real (R ⁻¹' U) := by
    rw [measureReal_def,Measure.map_apply hr hU,measureReal_def]
  have hl := ht C D hC hD
  rw [eq hC,eq hD] at hl
  have hAC : A =ᵐ[P] R ⁻¹' C := ha.mono fun _ h => propext h
  have hBD : B =ᵐ[P] R ⁻¹' D := hb.mono fun _ h => propext h
  rw [measureReal_congr hAC,measureReal_congr hBD]
  refine hl.congr fun n => ?_
  rw [corr,corr,eq (hC.inter ((hS.iterate n) hD))]
  apply measureReal_congr
  filter_upwards [ha,(hT.iterate n).quasiMeasurePreserving.ae hb,
    ae_iterate hT.measurable hT.map_eq he n] with x hx hy hz
  simp only [Function.comp_apply] at hz
  simp only [mem_inter_iff,mem_preimage] at hx hy ⊢
  exact propext (by rw [hz,hx,hy])

end IGBlueprint.Lib.N24_4
