import IGBlueprint.Lib.N33_1FinDetChart
import IGBlueprint.Lib.N33_1FinDetClock

/-!
# Node 33.1: the growth in the chart, and the clock of the reversed curve

`transportStep`: a strip chart is conformal inside, so it carries null sets to null sets in both directions; it is injective
on the closed half-plane, so it neither makes nor removes multiple points.
`revStep`: an area clock read backwards is an area clock of the reversed curve.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N33_1FinDet

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N33_1Fin

local notation "I" => unitInterval

/-! ### The chart -/

theorem image_null {g : ℂ → ℂ} {V E : Set ℂ} (hg : DifferentiableOn ℂ g V) (hE : E ⊆ V) (h : volume E = 0) :
    volume (g '' E) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ((hg.restrictScalars ℝ).mono hE) h

/-- **Step 8: the growth in the chart.** -/
theorem _root_.IGBlueprint.Lib.N33_1Fin.transportStep : TransportStep := by
  intro U x y f hf c hc hg
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := chart_facts hf
  have hfc : ContinuousOn (f ∘ c.run) I := hf.1.1.2.comp (N1_2.continuousOn_run c) fun t ht => hc ⟨t, ht, rfl⟩
  obtain ⟨φ, hφ⟩ := N17_3Fin.clocked_fun hfc
  change N17_3Fin.Clocked (c.map f) _ _ at hφ
  have hhalf : ∀ z ∈ H, pt z ∈ closure half := fun z hz => subset_closure ⟨z, hz, rfl⟩
  constructor
  · refine measure_mono_null (t := localCoord f '' (points hWin ∩ pt ⁻¹' c.multiple)) ?_ (image_null h1 inter_subset_left hg.1)
    rintro w ⟨hw, hm⟩
    obtain ⟨a, ha, b, hb, hab, e1, e2⟩ := mem_multiple.1 hm
    obtain ⟨r, hr, rfl⟩ := hφ.surj ha
    obtain ⟨s, hs, rfl⟩ := hφ.surj hb
    obtain ⟨z, hz, rfl⟩ := h2.surjOn hw
    rw [hφ.run r hr, ← h6 z hz] at e1
    rw [hφ.run s hs, ← h6 z hz] at e2
    refine ⟨z, ⟨hz, mem_multiple.2 ⟨r, hr, s, hs, fun h => hab (h ▸ rfl), ?_, ?_⟩⟩, rfl⟩
    · exact hf.2 (hc ⟨r, hr, rfl⟩) (hhalf z hz) e1
    · exact hf.2 (hc ⟨s, hs, rfl⟩) (hhalf z hz) e2
  · intro a b ha hab hb
    obtain ⟨r, hr, rfl⟩ := hφ.surj ⟨ha, hab.le.trans hb⟩
    obtain ⟨s, hs, rfl⟩ := hφ.surj ⟨ha.trans hab.le, hb⟩
    have hrs : r < s := lt_of_not_ge fun h => absurd (hφ.mono hs hr h) (not_le.2 hab)
    have h7 := hg.2 r s hr.1 hrs hs.2
    set E := points hWin ∩ pt ⁻¹' (c.run '' Icc r s) with hE
    have hEH : E ⊆ H := inter_subset_left
    have h8 : localCoord f '' E ⊆ points U ∩ pt ⁻¹' ((c.map f).run '' Icc (φ r) (φ s)) := by
      rintro _ ⟨z, ⟨hz, t, ht, he⟩, rfl⟩
      refine ⟨h2.mapsTo hz, ?_⟩
      show pt (localCoord f z) ∈ (c.map f).run '' Icc (φ r) (φ s)
      rw [← h6 z hz, ← show c.run t = pt z from he]
      exact hφ.image' hr hs ⟨t, ht, rfl⟩
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 fun h0 => h7.ne' ?_) (measure_mono h8)
    have h9 := image_null h3 (image_subset_iff.2 fun z hz => h2.mapsTo (hEH hz)) h0
    rwa [image_image, image_congr (g := id) fun z hz => h5 z (hEH hz), image_id] at h9

/-! ### The reversed curve -/

theorem clock_back {U : Window} {c : Curve} {b : ℝ → Sph} (h : areaClock U c b) :
    areaClock U c.rev fun t => b (areaLength U - t) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1.comp (by fun_prop), fun t ht => ?_, fun t ht => ?_, ?_, fun s t hs hst ht => ?_⟩
  · rw [N31_6.start_rev]; exact h3 _ (by linarith)
  · rw [N31_6.finish_rev]; exact h2 _ (by linarith)
  · let p : RawCurve := ⟨fun u => b (areaLength U * u), h1.comp (by fun_prop)⟩
    have e : c = Curve.ofRaw p := h4.symm.trans (N1_2.ofFun_eq_ofRaw fun u => rfl)
    rw [e, N17_2Rev.rev_ofRaw]
    refine N1_2.ofFun_eq_ofRaw fun u => ?_
    show b (areaLength U * (1 - (u : ℝ))) = b (areaLength U - areaLength U * u)
    congr 1; ring
  · have e : (fun t => b (areaLength U - t)) '' Icc s t = b '' Icc (areaLength U - t) (areaLength U - s) := by
      show (b ∘ fun t => areaLength U - t) '' _ = _
      rw [image_comp, image_const_sub_Icc]
    rw [e, h5 _ _ (by linarith) (by linarith) (by linarith)]
    congr 1; ring

/-- **Step 11: the clock of the reversed curve.** -/
theorem _root_.IGBlueprint.Lib.N33_1Fin.revStep : RevStep := by
  intro U c hc t
  obtain ⟨a, ha, hu⟩ := hc
  have h1 : areaClock U c (areaPath U c) := Classical.epsilon_spec ⟨a, ha⟩
  have h2 : areaClock U c.rev (areaPath U c.rev) := Classical.epsilon_spec ⟨_, clock_back ha⟩
  have h3 := clock_back h2
  rw [N14_1.rev_rev_curve] at h3
  have h4 := congrFun ((hu _ h3).trans (hu _ h1).symm) (areaLength U - t)
  simpa using h4

end IGBlueprint.Lib.N33_1FinDet
