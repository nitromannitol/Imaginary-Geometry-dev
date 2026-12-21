import IGBlueprint.S25Fields
import IGBlueprint.Lib.N25_2Plane

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Recover absolute local absolute continuity from the pinned law
when the reference is equivalent under every constant deck shift.
The countable saturation is performed before any sample is chosen. -/
theorem absolutelyContinuous_of_pin {V : Window} {r : ℝ}
    (hV : (points V).Nonempty) (hr : 0 < r)
    (μ ν : Measure (Fld V))
    (hshift : ∀ n : ℤ, (μ.map (fun f => shift f (n*r))) ≪ μ)
    (hpin : ν.map (Gauge.turns r).pin ≪ μ.map (Gauge.turns r).pin) : ν ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun S hS hzero => ?_
  have hp := N25_2Pin.measurable_pin_turns hV hr
  have hms (n : ℤ) : Measurable (fun f : Fld V => shift f (n*r)) :=
    N25_2.measurable_shiftMap.comp (measurable_id.prodMk measurable_const)
  have hsafe (n : ℤ) : ∀ᵐ f ∂μ, shift f (n*r) ∉ S := by
    have hnull := hshift n hzero
    rw [Measure.map_apply (hms n) hS] at hnull
    rw [ae_iff]
    simpa only [not_not] using hnull
  let Safe := {f : Fld V | ∀ n : ℤ, shift f (n*r) ∉ S}
  have hSafe : MeasurableSet Safe := by
    have he : Safe = ⋂ n : ℤ, (fun f : Fld V => shift f (n*r)) ⁻¹' Sᶜ := by
      ext f; simp [Safe]
    rw [he]
    exact MeasurableSet.iInter fun n => hms n hS.compl
  have hpinSafe : ∀ᵐ f ∂μ, (Gauge.turns r).pin f ∈ Safe := by
    filter_upwards [ae_all_iff.2 hsafe] with f hf
    intro n
    rw [N25_2Pin.pin_turns hV hr,N25_2Pin.canon,N25_2Pin.shift_shift]
    let j : ℤ := -⌊f (unitTest V) / r⌋
    have he : ((j : ℝ)*r + n*r) = ((j+n : ℤ) : ℝ)*r := by push_cast; ring
    change shift f ((j : ℝ)*r+n*r) ∉ S
    rw [he]
    exact hf (j+n)
  have hμSafe : ∀ᵐ f ∂μ.map (Gauge.turns r).pin, f ∈ Safe :=
    (ae_map_iff hp.aemeasurable hSafe).2 hpinSafe
  have hνSafe : ∀ᵐ f ∂ν, (Gauge.turns r).pin f ∈ Safe :=
    ae_of_ae_map hp.aemeasurable (hpin.ae_le hμSafe)
  have havoid : ∀ᵐ f ∂ν, f ∉ S := by
    filter_upwards [hνSafe] with f hf
    let j : ℤ := ⌊f (unitTest V) / r⌋
    have hh := hf j
    rw [N25_2Pin.pin_turns hV hr,N25_2Pin.canon,N25_2Pin.shift_shift] at hh
    have he : ((-j : ℤ) : ℝ)*r + j*r = 0 := by push_cast; ring
    change shift f (((-j : ℤ) : ℝ)*r + j*r) ∉ S at hh
    rw [he,N25_2Pin.shift_zero] at hh
    exact hh
  have hh := ae_iff.1 havoid
  simpa only [not_not] using hh

end IGBlueprint.Lib.N28_2
