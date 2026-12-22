import IGBlueprint.Lib.N27_4TwoSlitFiber
import IGBlueprint.Lib.N27_4TwoSlitConstruct
import IGBlueprint.Lib.N25_2Pin

/-! Moving the added constant out of the mean of the right slit (Node 27.4, card 115). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem restore_right_mean {P : Measure HField} [IsProbabilityMeasure P]
    {c : ℝ} {m m' : ℂ → ℝ} {A : HField → Window} {M : HField → HField}
    (ha : Measurable A) (hm : Measurable M) (hu : ∀ h, A h ≤ hWin)
    (hl : LocalMean (Background.proper hWin m) (P.map (fun h => shift h (-c))) id A M) :
    LocalMean (Background.proper hWin m') P id
      (fun h => A (shift h (-c))) (fun h => shift (M (shift h (-c))) c) := by
  have hF : Measurable fun h : HField => shift h (-c) := N25_2.measurable_add_fld _
  have hJ : Measurable fun h : HField => shift h c := N25_2.measurable_add_fld _
  haveI : IsProbabilityMeasure (P.map fun h : HField => shift h (-c)) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have k1 : ∀ h : HField, shift (shift h c) (-c) = h := fun h => by
    rw [N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero]
  have k2 : ∀ h : HField, shift (shift h (-c)) c = h := fun h => by
    rw [N25_2Pin.shift_shift, neg_add_cancel, N25_2Pin.shift_zero]
  have hP : (P.map fun h : HField => shift h (-c)).map (fun h => shift h c) = P := by
    have e : (fun h : HField => shift h c) ∘ (fun h : HField => shift h (-c)) = id := funext k2
    rw [Measure.map_map hJ hF, e, Measure.map_id]
  have h2 : LocalMean (Background.proper hWin m') (P.map fun h : HField => shift h (-c))
      (fun h : HField => shift h c) A (fun h => shift (M h) c) := localMean_shift_const c hl
  have eA : (fun h : HField => A (shift h (-c))) ∘ (fun h : HField => shift h c) = A :=
    funext fun h => congrArg A (k1 h)
  have eM : (fun h : HField => shift (M (shift h (-c))) c) ∘ (fun h : HField => shift h c) =
      fun h => shift (M h) c := funext fun h => congrArg (fun q => shift (M q) c) (k1 h)
  have hH : ∀ᵐ g ∂(P.map fun h : HField => shift h (-c)).map (fun h => shift h c),
      HarmonicDist (shift (M (shift g (-c))) c) (points (A (shift g (-c)))) := by
    refine AeFactor.ae_map_of_ae hJ (h2.2.2.2.1.mono fun h hh => ?_)
    rw [k1 h]
    exact hh
  have h4 : LocalMean (Background.proper hWin m') (P.map fun h : HField => shift h (-c))
      (fun h : HField => shift h c)
      ((fun h : HField => A (shift h (-c))) ∘ (fun h : HField => shift h c))
      ((fun h : HField => shift (M (shift h (-c))) c) ∘ (fun h : HField => shift h c)) :=
    (congrArg₂ (fun q r => LocalMean (Background.proper hWin m')
      (P.map fun h : HField => shift h (-c)) (fun h : HField => shift h c) q r) eA eM).mpr h2
  have h3 := localMean_pushforward (m := m') (P := P.map fun h : HField => shift h (-c))
    (h := fun h : HField => shift h c) hJ (A₀ := fun h => A (shift h (-c)))
    (M₀ := fun h => shift (M (shift h (-c))) c) (ha.comp hF) (hJ.comp (hm.comp hF))
    (ae_of_all _ fun g => hu _) hH h4
  rw [hP] at h3
  exact h3

end IGBlueprint.Lib.N27_4
