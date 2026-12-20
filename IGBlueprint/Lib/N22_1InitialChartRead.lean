import IGBlueprint.Lib.N22_1AbsoluteChartRead
import IGBlueprint.Lib.N22_1ExitClock

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory Complex
open scoped Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_3

/-- The coefficient at an early capacity is Borel in the actual
absolute history, before every compact exit. -/
theorem initial_chart_read {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {R : Ω→PlaneRay} (hR : Measurable R) (s : ℝ)
    (hGood : ∀ᵐ x∂P,R x∈planeCont ∧ (R x).admissibleTo s) :
    ∃ k : Ω→ℂ,Measurable[readSigma P (fun x=>(R x).absolute s)] k ∧
      k=ᵐ[P] fun x=>kCoef (R x) s := by
  obtain ⟨k,hk,hke⟩ := exists_absolute_kCoef_read s
  let H (x : Ω) := (R x).absolute s
  have hH := aemeasurable_absolute hR (hGood.mono fun _ hx=>hx.1) (aemeasurable_const (b:=s))
  let A := hH.mk H
  have hA : Measurable[readSigma P H] A := by
    rw [N21_1Pair.disk_readSigma_congr hH.ae_eq_mk]
    exact measurable_readSigma P measurable_id hH.measurable_mk (fun _=>rfl)
  refine ⟨k∘A,hk.comp hA,?_⟩
  filter_upwards [hGood,hH.ae_eq_mk] with x hx he
  change H x=A x at he
  change k (A x)=kCoef (R x) s
  rw [←he]
  have hC : (R x).absolute s∈planeCont :=
    ⟨⟨hx.1.1.1.comp (continuous_const.min continuous_id),hx.1.1.2.comp (continuous_const.min continuous_id)⟩,
      hx.1.2.comp (continuous_const.min continuous_id)⟩
  have hZero : Tendsto ((R x).absolute s).η atBot (𝓝 0) := by
    refine hx.2.1.1.congr' ?_
    filter_upwards [eventually_le_atBot s] with u hu
    simp [PlaneRay.absolute,Function.comp_apply,min_eq_right hu]
  have hg := (admissibleTo_absolute hx.2 le_rfl).1
  rw [hke _ (prefixRegular_of_cont hC hZero) hg]
  unfold kCoef denQ PlaneRay.inv
  rw [trace_absolute,min_self]

end IGBlueprint.Lib.N22_1
