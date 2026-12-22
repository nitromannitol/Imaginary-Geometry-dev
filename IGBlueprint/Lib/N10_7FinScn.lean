import IGBlueprint.Lib.N10_7FinRay
import IGBlueprint.Lib.N10_7FinInl

/-!
# Node 10.7: the visible scene at the tested end

`same_rest`: the rest of a complete piece after a high cut makes the same visits. `scene_aw`: the scene of a
piece that starts at the tested end. `scene_in`: the scene of a cut piece that ends there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint IGBlueprint.Lib.N10_6Fin
open IGBlueprint.Lib.StrongMarkov (GoodSt rpathAt cutM rpathAt_congr cl)
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf Rim rim_cases rim_real rim_sub cht_exchange)

variable {a : Stage} {t : ℝ≥0}

theorem GoodSt.gst (ha : a ∈ GoodSt) : a ∈ GSt := ⟨ha.1, ha.2.2.1.1, ha.2.2.2⟩

/-- The rest of a complete stage is a part of its path. -/
theorem rest_part (ha : a ∈ GoodSt) (hs : a.path.Simple) (ht : 0 < t) :
    (rpathAt W0 (fun _ => t) a).trace ⊆ closure half ∧ ∃ θ ∈ Ioo (0 : ℝ) 1,
      a.segment t = a.path.part 0 θ ∧ (rpathAt W0 (fun _ => t) a).map (a.zipChart t) = a.path.part θ 1 := by
  have hg := GoodSt.gst ha
  have hl : 0 < a.life := by rw [ha.2.1]; exact ENNReal.zero_lt_top
  have htl : (t : ℝ≥0∞) < a.life := by rw [ha.2.1]; exact ENNReal.coe_lt_top
  have h1 := seg_part hg hl t
  have hI : cl a t ∈ unitInterval := StrongMarkov.phr_mem _ _
  refine ⟨?_, cl a t, ⟨lt_of_le_of_ne hI.1 fun h => ?_, lt_of_le_of_ne hI.2 fun h => ?_⟩, h1, ?_⟩
  · obtain ⟨h2, -, -⟩ := N6_3.rstage (w := W0) (t := t) ha.2.2.1.1 ha.2.2.1.2 ha.2.2.2 ha.1 ha.2.1
    rw [StrongMarkov.rpathAt_eq_rpath W0 t ha.2.2.1]
    have h3 := N4_1.trace_path_subset h2
    rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated h2)] at h3
    exact h3
  · have h2 := seg_part hg hl 0
    rw [cl_zero hg hl] at h2
    rw [← h] at h1
    exact ht.ne (seg_det hg hg (by simpa using hl) htl (h2.trans h1.symm)).1
  · rw [h, N1_1.part_zero_one] at h1
    exact seg_ne_path hg htl h1
  · rw [← StrongMarkov.future_eq_map W0 ha.2.2.1 ha.2.2.2 ha.1 ha.2.1 ht]
    show a.path.after (a.segment t) = _
    rw [h1, after_part hs hI]

/-- **The rest after a high cut makes the same visits.** -/
theorem same_rest (ha : a ∈ GoodSt) (hs : a.path.Simple) (ht : 0 < t) {g : SphereMap} (hg : Cht g)
    {N : Set Sph} (hcut : ∀ q ∈ (a.segment t).trace, g q ∉ N) :
    SameEndVisits N (a.path.map g).rev ((rpathAt W0 (fun _ => t) a).map (g ∘ a.zipChart t)).rev := by
  obtain ⟨h1, θ, hθ, h2, h3⟩ := rest_part ha hs ht
  have hp : a.path.trace ⊆ closure half := N4_1.trace_path_subset ha.1
  have hZ := (zp_stage (GoodSt.gst ha) ht (by rw [ha.2.1]; exact ENNReal.coe_lt_top)).1
  have hθI : θ ∈ unitInterval := ⟨hθ.1.le, hθ.2.le⟩
  have hsm := simple_map hs hp hg.cont hg.inj
  obtain ⟨θ', hI, h4, h5⟩ := map_parts hs hp hg.cont hg.inj hθI
  have hin : ∀ u ∈ unitInterval, a.path.run u ∈ closure half := fun u hu => hp ⟨u, hu, rfl⟩
  have h0' : 0 < θ' := by
    refine lt_of_le_of_ne hI.1 fun h => ?_
    have h6 := congrArg Curve.finish h4
    have h7 := congrArg Curve.start h4
    have hsub : (a.path.part 0 θ).trace ⊆ closure half := by
      rw [N15_1.trace_part _ le_rfl hθ.1.le hθ.2.le]
      rintro _ ⟨v, hv, rfl⟩; exact hin v ⟨hv.1, hv.2.trans hθ.2.le⟩
    rw [N31_6.finish_part, (map_facts hsub hg.cont).2.1, N31_6.finish_part, ← h] at h6
    rw [N31_6.start_part, (map_facts hsub hg.cont).1, N31_6.start_part, h6] at h7
    have h8 := hs hθI ⟨le_rfl, zero_le_one⟩ (hg.inj (hin _ hθI) (hin _ ⟨le_rfl, zero_le_one⟩) h7)
    exact hθ.1.ne' h8
  have h1' : θ' < 1 := by
    refine lt_of_le_of_ne hI.2 fun h => ?_
    have h6 := congrArg Curve.finish h5
    have h7 := congrArg Curve.start h5
    have hsub : (a.path.part θ 1).trace ⊆ closure half := by
      rw [N15_1.trace_part _ hθ.1.le hθ.2.le le_rfl]
      rintro _ ⟨v, hv, rfl⟩; exact hin v ⟨hθ.1.le.trans hv.1, hv.2⟩
    rw [N31_6.finish_part, (map_facts hsub hg.cont).2.1, N31_6.finish_part] at h6
    rw [N31_6.start_part, (map_facts hsub hg.cont).1, N31_6.start_part, h, h6] at h7
    have h8 := hs hθI ⟨zero_le_one, le_rfl⟩ (hg.inj (hin _ hθI) (hin _ ⟨zero_le_one, le_rfl⟩) h7.symm)
    exact hθ.2.ne h8
  have h6 := same_last (N := N) hsm h0' h1' (fun u hu hn => by
    have h7 : (a.path.map g).run u ∈ ((a.path.map g).part 0 θ').trace := by
      rw [N15_1.trace_part _ le_rfl hI.1 hI.2]; exact ⟨u, hu, rfl⟩
    rw [h4, ← h2, N19_2.trace_map_eq (by
      rw [h2, N15_1.trace_part _ le_rfl hθ.1.le hθ.2.le]
      rintro _ ⟨v, hv, rfl⟩; exact hin v ⟨hv.1, hv.2.trans hθ.2.le⟩) hg.cont] at h7
    obtain ⟨q, hq, h8⟩ := h7
    exact hcut q hq (h8 ▸ hn))
  rwa [h5, ← h3, N17_2Chart.map_map compact_half compact_half h1 hZ.cont hZ.maps hg.cont] at h6

/-! ### The scene of a piece that starts at the tested end -/

variable {r : SideRun} {e : End} {h : HField} {N₀ : ℕ} {lo : ℝ}

theorem frame_out (H : RunOK r e h) : outc r e h (aw e) (pt 0) = pt 0 ∧ outc r e h (aw e) pole = pole ∧
    outc r e h (!aw e) pole = pt 0 := by
  have h1 := H.mid.ends
  have h2 := H.up_end.ends
  cases e
  · refine ⟨h1.1, h1.2, ?_⟩
    show r.disk.chart ((r.up h).retained.chart (exchange pole)) = _
    rw [N17_2Ends.exchange_pole, h2.1, h1.1]
  · refine ⟨?_, ?_, ?_⟩
    · show exchange (r.disk.chart ((r.up h).retained.chart (exchange (pt 0)))) = _
      rw [N17_2Ends.exchange_pt_zero, h2.2, h1.2, N17_2Ends.exchange_pole]
    · show exchange (r.disk.chart ((r.up h).retained.chart (exchange pole))) = _
      rw [N17_2Ends.exchange_pole, h2.1, h1.1, N17_2Ends.exchange_pt_zero]
    · show exchange (r.disk.chart pole) = _
      rw [h1.2, N17_2Ends.exchange_pole]

theorem out_side (r : SideRun) (h : HField) (b : Bool) (n : ℕ) : r.outside (b, n) = (psg r h b).side := by
  cases b <;> rfl

theorem not_low_pole (d : ℝ) : ¬ low d pole := by
  rintro (h | h)
  · exact OnePoint.infty_ne_coe _ h
  · exact h.1 rfl

/-- The two sides of the scene near the tested end, for a chart `g` of the active piece. -/
theorem scene_sides (H : RunOK r e h) (E : EndSt r e h N₀ lo) {d : ℝ} (hlo : Real.exp (-(d / 2)) ≤ lo)
    {b : Bool} (hb : b = aw e → 0 < e.displacement r.u) (hb' : b = !aw e → e.displacement r.u < 0)
    {n : ℕ} {f g : SphereMap} (hf : EqOn f (r.frame h (b, 0) ∘ g) (closure half))
    (h1 : ∀ q, outc r e h b q ∈ lowC lo → (q ∈ g '' Rim (psg r h b).side ↔ q ∈ Rim (psg r h b).side))
    (h2 : ∀ q, outc r e h b q ∈ lowC lo →
      (q ∈ g '' Rim (psg r h b).side.opp ↔ q ∈ Rim (psg r h b).side.opp)) :
    f '' closure (r.outside (b, n)).physicalRay ∩ e.near (d / 2) =
        closure r.s.physicalRay ∩ e.near (d / 2) ∧
      f '' closure (r.outside (b, n)).opp.physicalRay ∩ e.near (d / 2) = r.M.trace ∩ e.near (d / 2) := by
  rw [closure_ray, closure_ray, closure_ray, out_side r h, (hf.mono (rim_sub _)).image_eq,
    (hf.mono (rim_sub _)).image_eq, image_comp, image_comp, image_near hlo h1, image_near hlo h2, H.frame_opp]
  refine ⟨?_, rfl⟩
  rw [H.frame_rim]
  cases b
  · rfl
  · have h3 : r.frame h (false, 0) '' (psg r h false).arc.trace ∩ e.near (d / 2) =
        r.frame h (false, 0) '' Rim (psg r h false).side ∩ e.near (d / 2) := by
      cases e
      · exact passive_aw H E hlo (hb' rfl).le.not_gt
      · exact passive_in H E hlo (hb rfl).le.not_gt
    rw [H.frame_arc, H.frame_rim] at h3
    exact h3

/-- **The scene of a piece that starts at the tested end.** -/
theorem scene_aw (H : RunOK r e h) (E : EndSt r e h N₀ lo) {d : ℝ} (hlo : Real.exp (-(d / 2)) ≤ lo)
    (hd : 0 < e.displacement r.u) (T : TailPlan) (ε : ℝ) : T.scene r e (aw e, 0) h d ε := by
  have haw : Leg.away (aw e, 0) e := (away_iff _ _).2 rfl
  have hf : EqOn (T.chart r e (aw e, 0) h) (r.frame h (aw e, 0) ∘ id) (closure half) := fun q hq => by
    show (if q ∈ closure half then (if Leg.away (aw e, 0) e then _ else _ : SphereMap) q else pole) = _
    rw [ite_eq_left hq, ite_eq_left haw]; rfl
  have h1 := scene_sides (n := 0) H E hlo (fun _ => hd) (fun h => absurd h (by cases e <;> simp [aw])) hf
    (fun q _ => by rw [image_id]) (fun q _ => by rw [image_id])
  have hZ := (H.frame_cht (aw e)).zp
  have h0 : T.chart r e (aw e, 0) h (pt 0) = r.frame h (aw e, 0) (pt 0) := hf (rim_sub .left (Or.inl rfl))
  have hp : T.chart r e (aw e, 0) h pole = r.frame h (aw e, 0) pole := hf N17_2Chart.pole_mem
  obtain ⟨h2, h3, -⟩ := frame_out H
  refine ⟨⟨_, image_subset_iff.2 hZ.up, ?_⟩, h1.1, h1.2, ?_⟩
  · have := chord_congr (zp_chord hZ) hf
    rw [h0, hp]
    exact this
  · rw [ite_eq_left haw]
    refine ⟨?_, ?_⟩
    · show low _ (e.turn _)
      rw [h0]
      exact Or.inl h2
    · show ¬ low _ (e.turn _)
      rw [hp, show e.turn (r.frame h (aw e, 0) pole) = pole from h3]
      exact not_low_pole _

end IGBlueprint.Lib.N10_7Fin
