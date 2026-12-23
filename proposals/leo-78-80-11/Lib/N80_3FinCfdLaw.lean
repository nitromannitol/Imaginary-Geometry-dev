import IGBlueprint.Lib.N79_2Collar
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N27_3FinRead

/-!
# Node 80.3, the field in the collar: a field read through the inverse of a disk chart

`read_law`: the field of `A` with mean `P`, read in `V` through the inverse `f` of the chart `d` of `A` into the disk with a shift `b`, is
the field of the image of `A`, restricted to `V`, with the mean `P (f z) + b z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Metric

namespace IGBlueprint.Lib.N80_3Fin.Cfd

open N79_2 (map_pullAdd_gffLaw gffLaw_congr)
open N4_1 (imgWin)

theorem read_law {A V : Window} {d f : ℂ → ℂ} {P b μ : ℂ → ℝ} (hd : DifferentiableOn ℂ d (points A)) (hdi : InjOn d (points A))
    (hdD : MapsTo d (points A) (ball 0 1)) (hf : DifferentiableOn ℂ f (points V)) (hfm : MapsTo f (points V) (points A))
    (hdf : ∀ z ∈ points V, d (f z) = z) (hP : ContinuousOn P (points A)) (hb : ContinuousOn b (points V))
    (hμ : ContinuousOn μ (d '' points A)) (hbμ : ∀ z ∈ points V, P (f z) + b z = μ z) :
    Measurable (pullAdd V f b : Fld A → Fld V) ∧
      (gffLaw A P).map (pullAdd V f b) = (gffLaw (imgWin A d hd hdi) μ).map (restrictField V) := by
  have hfi : InjOn f (points V) := fun z hz z' hz' e => by rw [← hdf z hz, e, hdf z' hz']
  have hm := N25_6.measurable_pullAdd_window (U := A) hf hfi hfm hb
  have hμd : ContinuousOn (fun z => μ (d z)) (points A) := hμ.comp hd.continuousOn (mapsTo_image d (points A))
  have hg : ContinuousOn (fun z => P z - μ (d z)) (points A) := hP.sub hμd
  have hdm : MapsTo d (points A) (points (imgWin A d hd hdi)) := mapsTo_image d (points A)
  have hVW : V ≤ imgWin A d hd hdi := fun z hz => ⟨f z, hfm hz, hdf z hz⟩
  refine ⟨hm, ?_⟩
  have h1 : gffLaw A P = (gffLaw (imgWin A d hd hdi) μ).map (pullAdd A d fun z => P z - μ (d z)) := by
    rw [map_pullAdd_gffLaw hd hdi hdD hμ hg]
    exact gffLaw_congr fun z _ => by ring
  rw [h1, Measure.map_map hm (N25_6.measurable_pullAdd_window hd hdi hdm hg)]
  congr 1
  funext T
  show pullAdd V f b (pullAdd A d (fun z => P z - μ (d z)) T) = _
  rw [N4_6FieldCompose.pullAdd_comp hd hdi hdm hg hf hfi hfm hb T]
  refine (N14_1.pullAdd_congrOn (fun z hz => hdf z hz) (fun z hz => ?_) T).trans (N27_3Fin.pullAdd_self hVW T)
  show P (f z) - μ (d (f z)) + b z = 0
  rw [hdf z hz, ← hbμ z hz]; ring

end IGBlueprint.Lib.N80_3Fin.Cfd
