import IGBlueprint.Lib.N65_1FinAsm
import IGBlueprint.Lib.N65_1FinGluP
import IGBlueprint.Lib.N64_5FinLap
import IGBlueprint.Lib.N65_3FinWal
import IGBlueprint.Lib.N63_1FinCvd
import IGBlueprint.Lib.N60_1FinRun
import IGBlueprint.Lib.N53_2FinTra

/-!
# Node 65.1, the glue: the bank and the lap

`arm_images`: the image of a piece of a bank off the root in the parent, read through the cell. `lap_hit`: the image of every real point of the cell lies on the open
image of the lap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (wp wp_ne wp_up)
open IGBlueprint.Lib.N65_2Fin (gg)

variable {d : Fusion}

theorem img_map {A : Curve} {F G : SphereMap} (hF : ContinuousOn F A.trace) (hG : ContinuousOn G (F '' A.trace)) : (A.map F).map G = A.map (G ∘ F) :=
  N17_2Chart.map_map (N4_1.isCompact_trace A) ((N4_1.isCompact_trace A).image_of_continuousOn hF) subset_rfl hF (mapsTo_image _ _) hG

theorem img_congr {A : Curve} {F G : SphereMap} (h : EqOn F G A.trace) : A.map F = A.map G :=
  N1_2.ofFun_congr fun u hu => h ⟨u, hu, rfl⟩

theorem right_ne (s : Side) {x : Sph} (h : x ≠ pt 0) : s.toRight x ≠ pt 0 := fun e => h (by
  have h1 := congrArg s.toRight e
  rw [N1_1.toRight_invol] at h1
  rw [h1]
  cases s with
  | left => exact N43_3Fin.mirror_zero
  | right => rfl)

theorem outChart_cont (h : Good d) : ContinuousOn (outChart d) (closure half) :=
  N17_2Rev.continuous_exchange.comp_continuousOn (N51_1Fin.Tre.fused_ck h.pos h.run (Fusion.time d)).K_cont

theorem outChart_inj (h : Good d) : InjOn (outChart d) (closure half) := fun _ hx _ hy e => h.inj hx hy (N47_2Fin.turn_exchange.inj e)

theorem seen_cont {S : Set Sph} (hS : pt 0 ∉ S) : ContinuousOn (seen d) S := fun _ hx =>
  ((N59_2Fin.continuousAt_coverOut N65_2Fin.I_mem (right_ne _ fun e => hS (e ▸ hx))).comp (N63_6Fin.cont_toRight _).continuousAt).continuousWithinAt

theorem seen_cl {x : Sph} (hx : x ∈ closure half) (h0 : x ≠ pt 0) : seen d x ∈ closure half :=
  N59_2Fin.coverOut_half N65_2Fin.I_mem (N63_6Fin.toRight_cl _ hx) (right_ne _ h0)

theorem upp_off (h : Good d) {x : Sph} (hx : x ∈ closure half) (h0 : x ≠ pt 0) : upp d x ≠ pt 0 := fun e =>
  h0 (N64_5Fin.upp_inj h hx N6_6.pt_zero_mem_closure_half (e.trans h.upp_zero.symm))

/-- **The image of a curve of the cover off the root.** -/
theorem arm_images (h : Good d) {A : Curve} (hA : A.trace ⊆ closure half) (h0 : pt 0 ∉ A.trace) :
    (A.map (upp d)).map (coverOut d.u) = (A.map (seen d)).map (outChart d) := by
  rw [img_map ((N64_5Fin.upp_cont h).mono hA), img_map (seen_cont h0)]
  · exact img_congr fun x hx => seen_out h (hA hx)
  · refine (outChart_cont h).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact seen_cl (hA hx) fun e => h0 (e ▸ hx)
  · rintro _ ⟨x, hx, rfl⟩
    exact (N59_2Fin.continuousAt_coverOut h.pos (upp_off h (hA hx) fun e => h0 (e ▸ hx))).continuousWithinAt

/-- **Every real point of the cell is seen on the open lap.** -/
theorem lap_hit (h : Good d) (ξ : ℝ) : outChart d (realPt ξ) ∈ ((lap d).map (coverOut d.u)).openTrace := by
  obtain ⟨h1, h2⟩ := N65_3Fin.lapCo_mem (Fusion.side d) ξ
  set w := N65_3Fin.lapCo (Fusion.side d) ξ
  have h3 : outChart d (realPt ξ) = coverOut d.u (upp d (lapAt w)) := by
    rw [seen_out h (N64_5Fin.lapAt_cl w)]; exact congrArg _ h2.symm
  obtain ⟨-, s1, s2, s3⟩ := N64_5Fin.seg_facts h (a := 0) (b := -1) (by norm_num)
  change (lap d).start = _ at s1
  change (lap d).finish = _ at s2
  change (lap d).trace = _ at s3
  have hc : ContinuousOn (coverOut d.u) (lap d).trace := by
    rw [s3]
    rintro _ ⟨r, -, rfl⟩
    refine (N59_2Fin.continuousAt_coverOut h.pos ?_).continuousWithinAt
    simp only
    rw [h.upp_lap]; exact wp_ne _
  have hne : ∀ w' : ℝ, |w - w'| < 1 → w ≠ w' → coverOut d.u (upp d (lapAt w)) ≠ coverOut d.u (upp d (lapAt w')) := fun w' a1 a2 e => by
    rw [h.upp_lap, h.upp_lap, N59_2Fin.coverOut_eq_iff h.pos (wp_ne _) (wp_ne _), wp_up, wp_up, N62_7Fin.ex_up, N62_7Fin.ex_up] at e
    exact a2 (h.gg_inj a1 e)
  have h4 : coverOut d.u (upp d (lapAt w)) ∈ ((lap d).map (coverOut d.u)).trace := by
    rw [img_trace hc]
    refine mem_image_of_mem _ ?_
    rw [h.upp_lap]
    obtain ⟨r, hr, e⟩ := h.lap_open h1
    exact ⟨r, Ioo_subset_Icc_self hr, e⟩
  rw [h3]
  obtain ⟨r, hr, e⟩ := h4
  refine ⟨r, ⟨hr.1.lt_of_ne fun e0 => ?_, hr.2.lt_of_ne fun e1 => ?_⟩, e⟩
  · refine hne 0 (by rw [abs_lt]; constructor <;> linarith [h1.1, h1.2]) h1.2.ne ?_
    rw [← e, ← e0, ← s1]
    exact N53_2Fin.start_map_on hc
  · refine hne (-1) (by rw [abs_lt]; constructor <;> linarith [h1.1, h1.2]) h1.1.ne' ?_
    rw [← e, e1, ← s2]
    exact N63_6Fin.finish_mapK hc

end IGBlueprint.Lib.N65_1Fin
