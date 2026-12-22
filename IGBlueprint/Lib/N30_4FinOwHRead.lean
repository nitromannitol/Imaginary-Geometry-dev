import IGBlueprint.Lib.N30_4FinOwHTip

/-!
# Node 30.4: the chart at the tip is measurable in the record

`tipRead`: the step `TipRead` of `N30_4FinOwHDefs.lean`. The exterior chart is read from the past as a compact set, and the
opening from the two angles at the time of the record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4Fin
open IGBlueprint N22_1Fin N30_4FinSMe N27_3K2
open IGBlueprint.Lib.N24_3Fin (F mem_punc hull_trace)

open Classical in
/-- The gap at the time of the record. -/
def gapR (r : ℝ × PlaneRay) : ℝ := if r ∈ GoodR then r.2.X r.1 else 0

theorem meas_gapR : Measurable gapR :=
  meas_ite 0 (meas_at (u := fun e => e.X) (fun _ he => he.2.2) measurable_rayX
    (measurable_fst.comp measurable_subtype_coe))

/-- A ray with the two angles of the record. -/
def angR (r : ℝ × PlaneRay) : PlaneRay := ⟨fun _ => drv r, fun _ => gapR r, fun _ => 0⟩

theorem angR_tip {r : ℝ × PlaneRay} (h : r ∈ GoodR) (p : Seed) (R : ℝ) :
    (angR r).tipChart p 0 R = r.2.tipChart p r.1 R := by
  have hU : (angR r).U 0 = r.2.U r.1 := ite_eq_left h
  have hX : (angR r).X 0 = r.2.X r.1 := ite_eq_left h
  unfold PlaneRay.tipChart PlaneRay.lifted PlaneRay.V
  rw [hU, hX]

/-- **The chart at the tip is measurable in the record.** -/
theorem tipRead (p : Seed) : TipRead p := by
  intro R hR hR'
  let _ := N21_3.ncSigma
  have _ := N21_3.ncBorel
  obtain ⟨ψ, hψ, hψe⟩ := exists_chart_read
  refine ⟨fun r w => (ψ (hullR r, ((angR r).tipChart p 0 R).f w))⁻¹, fun w hw => ?_, fun r hr hg w hw => ?_⟩
  · refine (hψ.comp (meas_hullR.prodMk ?_)).inv
    exact measurable_f p R (e := angR) (s := fun _ => 0) meas_drv meas_gapR measurable_const
  · have hK := coe_hullR (r := r) hr hg
    have hH := hull_trace hg le_rfl
    have hm := (tip_chart (e := r.2) (p := p) (s := r.1) hR hR').2.2 hw
    have h1 := hψe (hullR r, ((angR r).tipChart p 0 R).f w)
      ⟨⟨by rw [hK]; exact hH.zero, _, by rw [hK]; exact hH.spec⟩, by rw [angR_tip hr]; exact hm.1⟩
    beta_reduce
    rw [h1, hK, angR_tip hr, N21_3.recipChart_eq hH.spec hm, inv_inv, capMap_eq hg]
    rfl

end IGBlueprint.Lib.N30_4Fin
