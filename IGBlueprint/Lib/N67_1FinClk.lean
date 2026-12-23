import IGBlueprint.Lib.N56_9FinMap
import IGBlueprint.Lib.N59_1FinPar
import IGBlueprint.Lib.N59_2FinIncoming
import IGBlueprint.Lib.N67_1FinImg
import IGBlueprint.Lib.N60_4FinSuf

/-!
# Node 67.1: the clock of the image of a curve

`Pic F c φ`: `φ` is the clock of the image `c.map F` on the curve `c`. The pieces of the image between two such times are the images of the pieces (`Pic.part`).
`Pic.strict`: for a simple curve in the cover the clock of the image is strictly increasing. `Pic.time`: a time of the image is determined by the piece before it.
`map_congr'`, `map_map'`: images depend on the values on the curve only.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.StrongMarkov (phr phr_zero phr_one phr_mem monotone_phr continuous_phr run_phr)
open IGBlueprint.Lib.N56_9Fin (img img_run map_img)
open IGBlueprint.Lib.N59_1Fin (Meet Ahead)

variable {F G : SphereMap} {c A : Curve} {φ : ℝ → ℝ} {s t t' v : ℝ}

theorem map_congr' (hF : ContinuousOn F c.trace) (h : EqOn F G c.trace) : c.map F = c.map G := by
  have hG : ContinuousOn G c.trace := hF.congr fun x hx => (h hx).symm
  rw [map_img hF, map_img hG]
  congr 1
  exact ContinuousMap.ext fun u => h (N17_2Chart.rep_mem_trace c u)

theorem trace_map' (hF : ContinuousOn F c.trace) : (c.map F).trace = F '' c.trace := N4_1.trace_map_compact (N4_1.isCompact_trace c) subset_rfl hF

theorem map_map' (hF : ContinuousOn F c.trace) (hG : ContinuousOn G (F '' c.trace)) : (c.map F).map G = c.map (G ∘ F) :=
  N17_2Chart.map_map (N4_1.isCompact_trace c) ((N4_1.isCompact_trace c).image_of_continuousOn hF) subset_rfl hF (mapsTo_image _ _) hG

theorem run_trace (c : Curve) (ht : t ∈ Icc (0 : ℝ) 1) : c.run t ∈ c.trace := mem_image_of_mem _ ht

/-- The clock of the image. -/
structure Pic (F : SphereMap) (c : Curve) (φ : ℝ → ℝ) : Prop where
  cont : ContinuousOn F c.trace
  mono : MonotoneOn φ (Icc 0 1)
  cts : ContinuousOn φ (Icc 0 1)
  zero : φ 0 = 0
  one : φ 1 = 1
  len : 0 < N1_1.Lc (c.map F)
  run : ∀ t ∈ Icc (0 : ℝ) 1, (c.map F).run (φ t) = F (c.run t)
  part : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → (c.map F).part (φ s) (φ t) = (c.part s t).map F

theorem part_sub (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) : (c.part s t).trace ⊆ c.trace := by
  rw [N15_1.trace_part c hs hst ht]; exact image_mono (Icc_subset_Icc hs ht)

theorem exists_pic (h : ContinuousOn F c.trace) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : F (c.run s) ≠ F (c.run t)) : ∃ φ, Pic F c φ := by
  set p := img F c h with hp
  have hL : 0 < Curve.clock p 1 := by
    refine (N4_3Rep.clock_nonneg _ 1).lt_of_ne fun h0 => ?_
    have h1 := N4_3Rep.eq_of_clock_eq p (a := 0) (b := 1) zero_le_one (by rw [N4_3Rep.clock_zero, ← h0])
    have key : ∀ r ∈ Icc (0 : ℝ) 1, p (projIcc 0 1 zero_le_one r) = p 0 := fun r hr =>
      (N4_3Rep.eq_of_clock_eq p (a := 0) (b := projIcc 0 1 zero_le_one r) (projIcc 0 1 zero_le_one r).2.1
        (le_antisymm (N4_3Rep.clock_mono p (projIcc 0 1 zero_le_one r).2.1) (by
          rw [N4_3Rep.clock_zero]; exact (N4_3Rep.clock_mono p (projIcc 0 1 zero_le_one r).2.2).trans h0.ge))).symm
    exact hst ((img_run h hs).symm.trans ((key s hs).trans ((key t ht).symm.trans (img_run h ht))))
  have e : c.map F = Curve.ofRaw p := map_img h
  refine ⟨phr p, h, (monotone_phr p).monotoneOn _, (continuous_phr p).continuousOn, phr_zero hL, phr_one hL, by rw [e]; exact StrongMarkov.Lc_ofRaw_pos hL,
    fun t ht => by rw [e, run_phr hL, img_run h ht], fun s t hs hst ht => ?_⟩
  have h1 := StrongMarkov.part_ofRaw hL ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst
  rw [e, h1, N60_4Fin.part_map hs hst ht h]
  refine N1_2.ofFun_congr fun v hv => ?_
  exact img_run h ⟨by nlinarith [hv.1], by nlinarith [hv.2, hv.1]⟩

namespace Pic

variable (h : Pic F c φ)
include h

theorem mem (ht : t ∈ Icc (0 : ℝ) 1) : φ t ∈ Icc (0 : ℝ) 1 :=
  ⟨h.zero ▸ h.mono ⟨le_rfl, zero_le_one⟩ ht ht.1, h.one ▸ h.mono ht ⟨zero_le_one, le_rfl⟩ ht.2⟩

theorem surj {x : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hx : x ∈ Icc (φ s) (φ t)) : ∃ r ∈ Icc s t, φ r = x :=
  intermediate_value_Icc hst (h.cts.mono (Icc_subset_Icc hs ht)) hx

/-- **The time of the image is determined by the piece before it.** -/
theorem time (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) (e : (c.map F).part 0 t' = (c.part 0 t).map F) : t' = φ t := by
  have h1 := h.part 0 t le_rfl ht.1 ht.2
  rw [h.zero] at h1
  rcases le_total t' (φ t) with h2 | h2
  · exact (N56_9Fin.part_mid ht' (h.mem ht) h2 le_rfl h.len (e.trans h1.symm)).symm
  · exact N56_9Fin.part_mid (h.mem ht) ht' h2 le_rfl h.len (h1.trans e.symm)

/-- A common incoming piece, seen on the curve. -/
theorem meet (ht : t ∈ Icc (0 : ℝ) 1) (hm : Meet (c.map F) A (φ t) v) : ∃ α ∈ Ico (0 : ℝ) t, ∃ b ∈ Ico (0 : ℝ) v, (c.part α t).map F = A.part b v := by
  obtain ⟨a, ha, b, hb, e⟩ := hm
  obtain ⟨α, hα, rfl⟩ := h.surj le_rfl ht.1 ht.2 (x := a) ⟨h.zero.le.trans ha.1, ha.2.le⟩
  refine ⟨α, ⟨hα.1, lt_of_le_of_ne hα.2 fun e => ?_⟩, b, hb, (h.part α t hα.1 hα.2 ht.2).symm.trans e⟩
  rw [e] at ha; exact lt_irrefl _ ha.2

/-- A common outgoing piece, seen on the curve. -/
theorem ahead (ht : t ∈ Icc (0 : ℝ) 1) (hm : Ahead (c.map F) A (φ t) v) : ∃ β ∈ Ioc t 1, ∃ q ∈ Ioc v 1, (c.part t β).map F = A.part v q := by
  obtain ⟨p, hp, q, hq, e⟩ := hm
  obtain ⟨β, hβ, rfl⟩ := h.surj ht.1 ht.2 le_rfl (x := p) ⟨hp.1.le, hp.2.trans h.one.ge⟩
  refine ⟨β, ⟨lt_of_le_of_ne hβ.1 fun e => ?_, hβ.2⟩, q, hq, (h.part t β ht.1 hβ.1 hβ.2).symm.trans e⟩
  rw [← e] at hp; exact lt_irrefl _ hp.1

omit h in
/-- **The clock is strictly increasing** in the cover. -/
theorem strict {u : ℂ} (h : Pic (coverOut u) c φ) (hu : u ∈ H) (hc : c.Simple) (h0 : ∀ r ∈ Ioc (0 : ℝ) 1, c.run r ≠ pt 0) : StrictMonoOn φ (Icc 0 1) := by
  have h1 : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, 0 < x → x < y → φ x < φ y := fun x hx y hy hx0 hxy =>
    N59_2Fin.strict_clock hu (c := x) hx.1 (h.mono.mono (Icc_subset_Icc hx.1 le_rfl)) (fun r hr => h.run r ⟨hx.1.trans hr.1, hr.2⟩) hc
      (fun r hr => h0 r ⟨hx0.trans_le hr.1, hr.2⟩) ⟨le_rfl, hx.2⟩ ⟨hxy.le, hy.2⟩ hxy
  intro x hx y hy hxy
  have hm : (x + y) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  exact (h.mono hx hm (by linarith)).trans_lt (h1 _ hm _ hy (by linarith [hx.1]) (by linarith))

end Pic

end IGBlueprint.Lib.N67_1Fin
