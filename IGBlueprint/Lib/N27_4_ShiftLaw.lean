import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N27_4Corridor
import IGBlueprint.Lib.N37_3CM

/-! A free field with a constant added (Node 27.4, card 126). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem link_gff_law {V : Window} (hV : LQGMetric.ZBAdmissible V) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → Fld V} {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points V))
    (hG : GFF P h m) : P.map h = gffLaw V m := by
  obtain ⟨-, hh, hZ⟩ := (N25_2.gff_iff hm).1 hG
  obtain ⟨-, -, hZ'⟩ := (N25_2.gff_iff hm).1 (N25_2.gff_gffLaw hV hm)
  have e1 := N25_2.map_eq_gffLaw_zero hV hZ
  have e2 := N25_2.map_eq_gffLaw_zero hV hZ'
  have hs := N25_2.measurable_sub_fld (W := V) (regular V m)
  have ha := N25_2.measurable_add_fld (W := V) (regular V m)
  have e3 : P.map (fun ω => h ω - regular V m) =
      (gffLaw V m).map (fun T => T - regular V m) := e1.trans e2.symm
  have e4 : (P.map (fun ω => h ω - regular V m)).map (fun T => T + regular V m) = P.map h := by
    rw [Measure.map_map (f := fun ω => h ω - regular V m) ha (hs.comp hh)]
    exact congrArg (fun F => P.map F) (funext fun ω => sub_add_cancel _ _)
  have e5 : ((gffLaw V m).map (fun T => T - regular V m)).map (fun T => T + regular V m) =
      gffLaw V m := by
    rw [Measure.map_map ha hs]
    have e : (fun T : Fld V => T + regular V m) ∘ (fun T : Fld V => T - regular V m) = id :=
      funext fun T => sub_add_cancel _ _
    rw [e, Measure.map_id]
  rw [← e4, e3, e5]

theorem shifted_gff {V : Window} (hv : Greenian V) {m : ℂ → ℝ}
    (hm : Harmonic (points V) m) (c : ℝ) :
    (gffLaw V m).map (fun h => shift h c) = gffLaw V (fun z => m z + c) := by
  have hmo : ContinuousOn m (points V) := fun z hz =>
    (hm z hz).1.continuousAt.continuousWithinAt
  have hl : LocallyIntegrableOn m (points V) := hmo.locallyIntegrableOn V.isOpen.measurableSet
  have hl' : LocallyIntegrableOn (fun z => m z + c) (points V) :=
    (hmo.add continuousOn_const).locallyIntegrableOn V.isOpen.measurableSet
  have hlc : LocallyIntegrableOn (fun _ : ℂ => c) (points V) :=
    continuousOn_const.locallyIntegrableOn V.isOpen.measurableSet
  haveI : IsProbabilityMeasure (gffLaw V m) := N25_2.isProbabilityMeasure_gffLaw hv.2 hl
  have hreg : (fun h : Fld V => shift h c - regular V (fun z => m z + c)) =
      fun h => h - regular V m := funext fun h => ContinuousLinearMap.ext fun φ => by
    change shift h c φ - regular V (fun z => m z + c) φ = h φ - regular V m φ
    have e : ∫ z, (m z + c) * φ z = (∫ z, m z * φ z) + c * mass φ := by
      unfold mass
      rw [← integral_const_mul, ← integral_add (N37_3.integrable_mul_test_of_loc hl φ)
        (N37_3.integrable_mul_test_of_loc hlc φ)]
      exact integral_congr_ae (ae_of_all _ fun z => add_mul _ _ _)
    rw [N25_2Pin.shift_apply, N25_2.regular_apply hl', N25_2.regular_apply hl, e]
    ring
  have hG : GFF (gffLaw V m) (fun h => shift h c) (fun z => m z + c) := by
    refine (N25_2.gff_iff hl').2 ⟨inferInstance, N25_2.measurable_add_fld _, ?_⟩
    rw [hreg]
    exact N25_2.isZeroBoundaryGFF_gffLaw hv.2 hl
  exact link_gff_law hv.2 hl' hG

end IGBlueprint.Lib.N27_4
