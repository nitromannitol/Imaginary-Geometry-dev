import IGBlueprint.Lib.N38_5FinDefs

/-!
# Node 38.5: visits and pieces

`part_vis`: if all visits of a point lie in a time interval, they are visits of this part of the path. `gap_vis`: the visits
of a point which is visited twice by a path with two walls are visits of one piece. `sideStep`: `SideStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_2Layout (mapK mapK_of measurable_mapK)
open IGBlueprint.Lib.N17_2Moves (Moves Moves_iff)
open IGBlueprint.Lib.N17_2Raw (pr)
open IGBlueprint.Lib.N19_1Rep (ccl inChart_comp ae_inChart)
open IGBlueprint.Lib.N19_3Fin (Nice nice_cont pr_val)
open IGBlueprint.Lib.N38_1Fin (Vis Many vis_ofRaw visits_of_many many_iff vis_trace)

attribute [-instance] curveTopology

variable {K ε δ : ℝ} {m k : ℕ} {G : SphereMap} {c L : Curve} {ζ z : Sph} {C : Chamber}

local notation "cl" => closure (half : Set Sph)

/-- **Visits in a time interval.** -/
theorem part_vis (hc : c.trace ⊆ cl) (hG : ContinuousOn G cl) (hGi : InjOn G cl) {a b : ℝ} (hab : a < b) (hζ : ζ ∈ cl)
    (ht : c.times ζ ⊆ Icc a b) (hk : 1 ≤ k) (hv : Vis (c.map G) δ k (G ζ)) : Vis ((c.part a b).map G) δ k (G ζ) := by
  rw [N17_2Chart.map_eq ccl hc hG, vis_ofRaw] at hv
  rw [N17_2Raw.part_map ccl hc hG, vis_ofRaw]
  obtain ⟨t, t1, t2, t3⟩ := hv
  have hin : ∀ i < k, (t (2 * i) : ℝ) ∈ Icc a b := fun i hi => ht ⟨(t (2 * i)).2, (N17_2Chart.run_coe c _).trans
    (hGi (hc (N17_2Chart.rep_mem_trace c _)) hζ (t2 i hi))⟩
  have hd : 0 < b - a := sub_pos.2 hab
  have hin' : ∀ n, (t (min n (2 * (k - 1))) : ℝ) ∈ Icc a b := fun n => by
    have h0 := hin 0 (by omega)
    have h1 := hin (k - 1) (by omega)
    exact ⟨h0.1.trans (Subtype.coe_le_coe.2 (t1 (by omega))),
      (Subtype.coe_le_coe.2 (t1 (min_le_right _ _))).trans h1.2⟩
  have hval : ∀ n, N17_2Raw.piece (N17_2Chart.comp G c.rep hG fun u => hc (N17_2Chart.rep_mem_trace c u)) a b
      (pr (((t (min n (2 * (k - 1))) : ℝ) - a) / (b - a))) =
      N17_2Chart.comp G c.rep hG (fun u => hc (N17_2Chart.rep_mem_trace c u)) (t (min n (2 * (k - 1)))) := fun n => by
    have h1 := hin' n
    rw [N17_2Raw.piece_apply, pr_val (div_nonneg (by linarith [h1.1]) hd.le) ((div_le_one hd).2 (by linarith [h1.2])),
      mul_div_cancel₀ _ hd.ne', add_sub_cancel]
    congr 1
    exact projIcc_of_mem zero_le_one (t _).2
  refine ⟨fun n => pr (((t (min n (2 * (k - 1))) : ℝ) - a) / (b - a)), fun i j hij => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · refine monotone_projIcc _ (div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) hd.le)
    exact Subtype.coe_le_coe.2 (t1 (min_le_min_right _ hij))
  · rw [hval, min_eq_left (by omega)]; exact t2 i hi
  · rw [hval, min_eq_left (by omega)]; exact t3 i hi

/-- A point with many visits lies in one gap, with all its times. -/
theorem gap_of (h : frontierOrder L (alongRay .right) c) (hz : ζ ∈ c.trace) (h2 : Many c 2 ζ) :
    ∃ C ∈ gaps L, ζ ∈ closure C.U ∧ c.times ζ ⊆ C.interval c ∧ C.covered c := by
  have h1 : ζ ∉ L.trace ∩ (alongRay .right).trace := fun hZ => by
    have h3 := visits_of_many h2
    rw [h.2.2.2.2.2.2.2.2.2.2.2.1 ζ hZ] at h3
    norm_num at h3
  obtain ⟨C, ⟨hC, k1, k2⟩, -⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2 ζ ⟨hz, h1⟩
  exact ⟨C, hC, k1, k2, (h.2.2.2.2.2.2.2.1.1 C hC).2⟩

/-- Visits at a positive scale. -/
theorem many_of_vis (hc : c.trace ⊆ cl) (hG : ContinuousOn G cl) (hGi : InjOn G cl) (hδ : 0 < δ) (hζ : ζ ∈ cl)
    (hv : Vis (c.map G) δ k (G ζ)) : Many c k ζ :=
  (N38_1Fin.chartStep G c hG hGi hc ζ hζ k).1 ⟨δ, hδ, hv⟩

/-- **The visits of a repeated point are visits of one piece.** -/
theorem gap_vis (h : frontierOrder L (alongRay .right) c) (hc : c.trace ⊆ cl) (hG : ContinuousOn G cl)
    (hGi : InjOn G cl) (hδ : 0 < δ) (hk : 2 ≤ k) (hv : Vis (c.map G) δ k z) :
    ∃ C ∈ gaps L, ∃ ζ ∈ closure C.U, ζ ∈ c.trace ∧ G ζ = z ∧ Vis ((C.piece c).map G) δ k z := by
  have h1 := vis_trace hv (by omega)
  rw [N6_4Fin.trace_map_on ccl hc hG] at h1
  obtain ⟨ζ, hζ, rfl⟩ := h1
  obtain ⟨C, hC, k1, k2, k3⟩ := gap_of h hζ (many_of_vis hc hG hGi hδ (hc hζ) (N38_1Fin.vis_le hk hv))
  exact ⟨C, hC, ζ, k1, hζ, rfl, part_vis hc hG hGi k3.2.2.1 (hc hζ) k2 (by omega) hv⟩

/-- The movements of a part. -/
theorem part_moves (hc : c.trace ⊆ cl) (hG : ContinuousOn G cl) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (h : Moves ((c.part a b).map G) δ m) : Moves (c.map G) δ m := by
  rw [N17_2Raw.part_map ccl hc hG, Moves_iff] at h
  rw [N17_2Chart.map_eq ccl hc hG, Moves_iff]
  exact N17_2Raw.moves_of_Wr (N17_2Raw.Wr_mono (N17_2Raw.Wr_of_moves_piece ha hab hb h) ha hb)

theorem covered_times (h : C.covered c) : 0 ≤ C.first c ∧ C.first c < C.last c ∧ C.last c ≤ 1 :=
  ⟨(N17_2Step.firstTime_spec h.1).1.1, h.2.2.1, (N17_2Step.firstTime_spec h.2.1).1.2⟩

theorem piece_sub (h : C.covered c) : (C.piece c).trace ⊆ c.trace := by
  obtain ⟨h1, h2, h3⟩ := covered_times h
  show (c.part (C.first c) (C.last c)).trace ⊆ _
  rw [N15_1.trace_part c h1 h2.le h3]
  rintro _ ⟨s, -, rfl⟩; exact N9_8.run_mem_trace c s

/-- **From the pieces in the gaps to the path.** -/
theorem sideStep : SideStep := by
  intro K hK ε hε m hL L μ hμ hI hF G hG hGi hN
  obtain ⟨c₀, h0, -⟩ := hF.exists
  have hcount : (gaps L).Countable := N17_3Fin.tiled_countable h0.2.2.2.2.2.2.2.1
  have hm := measurable_mapK hG
  have hP := (N17_3Fin.scaled_crit hK).trace
  have h1 : ∀ᵐ c ∂μ, ∀ C ∈ gaps L, Moves (mapK G (C.piece c)) (ε / 32) m ∨ Two ε (mapK G (C.piece c)) := by
    refine (ae_ball_iff hcount).2 fun C hC => ?_
    have hs := N17_3Fin.chart_spec hC.1
    have hU := N17_1Fin.gap_half hC
    have hmap := N19_1Rep.maps_chart hs hU
    have h2 := hL _ (hN C hC)
    rw [← inChart_comp hP hs.1.1.2 hmap hG, N17_2Layout.inChart_eq (ae_inChart hP hs.1.1.2 hmap)] at h2
    have h3 := ae_of_ae_map hm.aemeasurable h2
    obtain ⟨p1, p2⟩ := hI.1 C hC
    change μ.map C.piece = inChart C.chart (critical K) at p2
    rw [← p2] at h3
    exact ae_of_ae_map p1 h3
  filter_upwards [h1, hF] with c h2 ⟨h3, hc⟩
  rw [mapK_of hc]
  by_cases hmv : ∃ C ∈ gaps L, Moves (mapK G (C.piece c)) (ε / 32) m
  · obtain ⟨C, hC, hv⟩ := hmv
    have hcov := (h3.2.2.2.2.2.2.2.1.1 C hC).2
    obtain ⟨a1, a2, a3⟩ := covered_times hcov
    rw [mapK_of ((piece_sub hcov).trans hc)] at hv
    exact Or.inl (part_moves hc hG a1 a2.le a3 hv)
  · refine Or.inr fun z hz => ?_
    obtain ⟨C, hC, ζ, -, -, -, hv⟩ := gap_vis h3 hc hG hGi hε (by norm_num) hz
    have hcov := (h3.2.2.2.2.2.2.2.1.1 C hC).2
    have h4 := (h2 C hC).resolve_left fun h => hmv ⟨C, hC, h⟩
    rw [mapK_of ((piece_sub hcov).trans hc)] at h4
    exact h4 z hv

end IGBlueprint.Lib.N38_5Fin
