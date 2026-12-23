import IGBlueprint.Lib.N79_1FedPdsArc
import IGBlueprint.Lib.N5_3FinShore

/-!
# `StayEdge` of node 79.1: the order of the real points of a line

`line_order`: a simple curve in the closed half-plane from a real point to the pole visits the real points of one side in the order of their distance from the root.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedPds

open IGBlueprint IGBlueprint.Lib

theorem translate_real (a y : ℝ) : translate (a : ℂ) (pt (y : ℂ)) = realPt (y + a) := by
  show pt ((y : ℂ) + (a : ℂ)) = pt ((y + a : ℝ) : ℂ)
  push_cast; rfl

/-- **Real points of one side are visited in order.** -/
theorem line_order {L : Curve} {x : ℝ} (hs : L.Simple) (h0 : L.run 0 = pt (x : ℂ)) (h1 : L.run 1 = pole) (hh : L.trace ⊆ closure half) {σ : Side} {s t y z : ℝ}
    (hs0 : 0 ≤ s) (hst : s < t) (ht1 : t ≤ 1) (ey : L.run s = pt (y : ℂ)) (ez : L.run t = pt (z : ℂ)) (hy : 0 ≤ σ.sign * (y - x)) (hz : 0 ≤ σ.sign * (z - x)) :
    |y - x| < |z - x| := by
  have hc := N30_2Trace.continuous_translate ((-x : ℝ) : ℂ)
  have hi := HalfDiscLine.translate_injective ((-x : ℝ) : ℂ)
  set c := L.map (translate ((-x : ℝ) : ℂ)) with hcd
  have e0 : translate ((-x : ℝ) : ℂ) (L.run 0) = pt 0 := by
    rw [h0, translate_real, add_neg_cancel]; simp [realPt]
  have e1 : translate ((-x : ℝ) : ℂ) (L.run 1) = pole := by rw [h1]; rfl
  have cL := N17_2Window.continuous_run L
  have cc := N17_2Window.continuous_run c
  have hcs : c.Simple := (ExtWangWuLevel.map_simple hs hc hi).1
  obtain ⟨φ, hφ, h⟩ := N80_3Fin.Grw.clk_between (f := fun u => translate ((-x : ℝ) : ℂ) (L.run u)) (g := c.run) (hc.comp cL).continuousOn cc.continuousOn
    (by rw [N1_2.ofFun_run (N4_3Rep.hasRep c)]; rfl) fun a b ha hab hb => ⟨b, ⟨hab.le, le_rfl⟩, fun h => hab.ne (hcs ⟨ha.trans hab.le, hb⟩ ⟨ha, hab.le.trans hb⟩ h).symm⟩
  have hsub : translate ((-x : ℝ) : ℂ) '' closure half ⊆ closure half := (image_closure_subset_closure_image hc).trans (closure_mono (by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w + ((-x : ℝ) : ℂ), by simpa [H, QuantumZipper.H] using hw, rfl⟩))
  have good : N5_3Fin.Good c := by
    refine ⟨hcs, (N6_3Fin.map_start_of hc L).trans e0, (N6_3Fin.map_finish_of hc L).trans e1, ?_⟩
    rw [hcd, N30_2Trace.trace_map _ hc]
    exact (image_mono hh).trans hsub
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs0, hst.le.trans ht1⟩
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨hs0.trans hst.le, ht1⟩
  have es := h s hs'
  have et := h t ht'
  simp only [ey, ez, translate_real] at es et
  have mem : ∀ w : ℝ, 0 ≤ σ.sign * (w - x) → realPt (w + -x) ∈ N5_3Fin.shore σ := fun w hw => by
    rcases hw.eq_or_lt with h2 | h2
    · have h3 : w + -x = 0 := by
        have := (mul_eq_zero.1 h2.symm).resolve_left (N7_3Fin.sign_ne σ)
        linarith
      rw [h3]; exact N14_1.zero_mem_closure_ray σ
    · exact subset_closure ⟨w + -x, by simpa [Side.ray, sub_eq_add_neg] using h2, rfl⟩
  have hlt : φ s < φ t := (hφ.mono hs' ht' hst.le).lt_of_ne fun e => hst.ne (hs hs' ht' (hi (by rw [← h s hs', ← h t ht', e])))
  have hm := N5_3Fin.contact_order (σ := σ) good ⟨hφ.maps hs', show c.run _ ∈ _ by rw [es]; exact mem y hy⟩ ⟨hφ.maps ht', show c.run _ ∈ _ by rw [et]; exact mem z hz⟩ hlt
  change N3_2.heightOf (c.run (φ s)) < N3_2.heightOf (c.run (φ t)) at hm
  rw [es, et] at hm
  by_contra hcon
  rcases (not_lt.1 hcon).lt_or_eq with h2 | h2
  · exact absurd (N5_3Fin.height_abs (x := z + -x) (y := y + -x) (by simpa [sub_eq_add_neg] using h2)) (not_lt.2 hm.le)
  · have := N5_3Fin.abs_inj (σ := σ) hz hy h2
    rw [show z = y by linarith] at hm
    exact lt_irrefl _ hm

end IGBlueprint.Lib.N79_1FedPds
