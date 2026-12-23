import IGBlueprint.Lib.N53_4FinChn
import IGBlueprint.Lib.N46_3FinSpm

/-!
# Node 53.4: the chain is measurable in the field: step 5

`measStep`: the curve is measurable by node 48.6; the driver, the separator and the regions are measurable in the lifted path (node 46.3).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N53_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N46_3Fin (Mf meas_unpk r_pos std_wp)

open Classical in
/-- **Step 5.** -/
theorem measStep : MeasStep := by
  intro K p hK hp h
  have hr := r_pos hp
  have := (N22_1Fin.isWPField_wpField hr).1
  have hc := N48_6Fin.measStep K p hK hp
  -- a set of full measure where everything is good
  let N := toMeasurable (wpField p.r) {g | ¬ (Geo K p g ∧ lowStrip K p g.rep = hc.mk _ g)}
  have hN0 : wpField p.r N = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.1 (h.and hc.ae_eq_mk)
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hgood : ∀ g ∉ N, Geo K p g ∧ lowStrip K p g.rep = hc.mk _ g := fun g hg => by
    by_contra h1; exact hg (subset_toMeasurable _ _ h1)
  have hae : ∀ᵐ g ∂wpField p.r, g ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  obtain ⟨g₀, hg₀⟩ := hae.exists
  let φ : WPField p.r → WPField p.r := fun g => if g ∈ N then g₀ else g
  have hφ : Measurable φ := Measurable.ite hNm measurable_const measurable_id
  have hφN : ∀ g, φ g ∉ N := fun g => by
    show (if g ∈ N then g₀ else g) ∉ N
    split_ifs with h1
    · exact hg₀
    · exact h1
  have M : Mf (fun g => strp K p (φ g)) (fun g => drv (strp K p (φ g))) := by
    refine ⟨fun t => ?_, fun g => (hgood _ (hφN g)).1.valid, fun g => (hgood _ (hφN g)).1.marks.1⟩
    have e : (fun g => (strp K p (φ g)).L t) = fun g => unpack ((hc.mk _ (φ g)).run (Real.exp t / (1 + Real.exp t))) := funext fun g => by
      rw [← (hgood _ (hφN g)).2]; rfl
    rw [e]
    exact meas_unpk.comp ((N1_1.measurable_run _).comp (hc.measurable_mk.comp hφ))
  have hv := M.sep_aem (std_wp hr (wpField p.r)) (v := fun g => sep (strp K p (φ g))) fun g => (hgood _ (hφN g)).1.marks.2
  have he : ∀ᵐ g ∂wpField p.r, φ g = g := hae.mono fun g hg => ite_eq_right hg
  refine ⟨hc, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · refine (M.drv_meas (σ := fun _ => s) measurable_const).aemeasurable.congr (he.mono fun g hg => ?_)
    show drv (strp K p (φ g)) s = drv (strp K p g) s
    rw [hg]
  · refine (hv s).congr (he.mono fun g hg => ?_)
    show sep (strp K p (φ g)) s = sep (strp K p g) s
    rw [hg]
  · refine (M.reg_meas (σ := fun _ => s) measurable_const).aemeasurable.congr (he.mono fun g hg => ?_)
    show win ((strp K p (φ g)).regionAt s) = win ((strp K p g).regionAt s)
    rw [hg]

end IGBlueprint.Lib.N53_4Fin
