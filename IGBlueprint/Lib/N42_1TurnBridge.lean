import IGBlueprint.Lib.N42_1RefineObservation
import IGBlueprint.Lib.N42_1AmbientHarmonic
import IGBlueprint.Lib.N42_1SampledDomain
import IGBlueprint.Lib.N42_1ConstantFiber
import IGBlueprint.Lib.N42_1StateInvariant
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric InteractingSLE
open SupercriticalConformalCovariance SupercriticalConformalCovariance.Reversal
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1AmbientStepFiber
open N42_1RefineObservation N42_1ConstantFiber N42_1PriorFiber N42_1OutwardCode
open N42_1RecordAgreement N42_1RecordUpdate N42_1Iteration N42_1EventRead N42_1RecordReplay
open N42_1ReplayInvariant N42_1FlowAdvance N42_1AdvanceField N42_1AdvanceFlow
open N42_1ActiveDomain N42_1AmbientFiber N42_1AmbientHarmonic N42_1SampledDomain
open N42_1LaunchSpec N42_1StateInvariant N21_2

variable {P : Measure HField} [IsProbabilityMeasure P]

theorem turn_bridge {k : ℝ} (hk : ordinary k) {b : Steps} {r : RecordCode} {i : BoundaryTurn}
    (hi : i.valid) (hw : (turnWord k i r).ready)
    (hr : r=replayList k b (N42_1ListCode.decode r.1))
    {C D : Window} (hC : C ≤ hWin) (hD : D ≤ hWin) (hDis : Disjoint (points C) (points D))
    {M : HField} (hOld : ∀ φ : HTest, P.map (fun g => g φ) =
      gaussianReal (M φ) (greenCov (points C ∪ points D) φ φ).toNNReal)
    (hH : IsHarmonicDistOn M (points D))
    {f : ℂ → ℂ} {α : ℂ → ℝ} (hf : IsConformalBijection f hWin C) (ha : Harmonic H α)
    (hT : P.map (pullAdd hWin f α) = (turnWord k i r).field k) :
    let T := pullAdd hWin f α
    let Z := N42_1SampleClosed.event k (turnWord k i r) (i.test (decodeLog r.1))
    let F := fun g => update k (r,embed i (Z (T g)))
    let A := fun g => f '' (N4_5K.offTr (N42_1LaunchClosedLaw.curve (Z (T g))) : Set ℂ) ∪ points D
    let K := condDistrib id F P
    ∀ᵐ g ∂P, (∀ φ : HTest, ∃ m : ℝ, (K (F g)).map (fun y => y φ) =
      gaussianReal m (greenCov (A g) φ φ).toNNReal) ∧
      IsHarmonicDistOn (kernelMean hWin K (F g)) (A g) := by
  intro T Z F A K
  have ht : Measurable (i.test (decodeLog r.1)) := hi.1.comp measurable_prodMk_left
  have hRule := hi.2.2 (decodeLog r.1)
  have hZ : Measurable Z := N42_1SampleClosed.measurable_event k (turnWord k i r) ht
  obtain ⟨N,_,hGreen,hHarm⟩ := N42_1SampleClosed.sampled_closed_mean hk hw ht hRule
  rw [←hT] at hGreen hHarm
  obtain ⟨hTm,_⟩ := active_measurable hC hf ha.continuousOn hZ
  have hV : ∀ᵐ y∂P.map T,IsOpen (N4_5K.offTr (N42_1LaunchClosedLaw.curve (Z y)) : Set ℂ) ∧
      (N4_5K.offTr (N42_1LaunchClosedLaw.curve (Z y)) : Set ℂ)⊆H :=
    ae_of_all _ fun y=>⟨(N4_5K.offTr _).isOpen,N4_5K.offTr_sub _⟩
  have hScalar := ambient_scalar M hC hD hDis hOld hf ha.continuousOn hZ hV hGreen
  have hH' := ambient_harmonic M hC hD hDis hOld hf ha.continuousOn hZ ha hH hV hGreen hHarm
  let R := fun e=>update k (r,embed i e)
  let S := unembed ∘ Prod.snd ∘ priorAndEvent k b
  have hRm : Measurable R := (measurable_update k).comp (measurable_const.prodMk (measurable_embed i))
  have hSm : Measurable S := measurable_unembed.comp (measurable_snd.comp (measurable_priorAndEvent k b))
  have hSR : ∀ e,S (R e)=e := fun e=>by
    unfold S R
    rw [Function.comp_apply,Function.comp_apply,priorAndEvent_update hr,unembed_embed]
  have hCond := condDistrib_recode (P:=P) (hZ.comp hTm) hRm hSm hSR
  filter_upwards [hScalar,hH',hCond] with g hs hh hkern
  change condDistrib id (R∘(Z∘T)) P (R (Z (T g)))=condDistrib id (Z∘T) P (Z (T g)) at hkern
  change (∀ φ : HTest,∃ m : ℝ,(condDistrib id (R∘(Z∘T)) P (R (Z (T g)))).map (fun y=>y φ)=
      gaussianReal m (greenCov (A g) φ φ).toNNReal) ∧
    IsHarmonicDistOn (kernelMean hWin (condDistrib id (R∘(Z∘T)) P) (R (Z (T g)))) (A g)
  have hMean : kernelMean hWin (condDistrib id (R∘(Z∘T)) P) (R (Z (T g)))=
      kernelMean hWin (condDistrib id (Z∘T) P) (Z (T g)) := by
    unfold kernelMean
    rw [hkern]
  rw [hkern,hMean]
  exact ⟨fun φ=>⟨_,hs φ⟩,hh⟩

end IGBlueprint.Lib.N42_1AmbientStepFiber

#print axioms IGBlueprint.Lib.N42_1AmbientStepFiber.turn_bridge
