import IGBlueprint.Lib.N72_5FinRes
import IGBlueprint.Lib.N47_3FinHat
import IGBlueprint.Lib.N63_6FinTpl

/-!
# Node 72.5, one program and its restart: a phase of walking

`walk_far`: from a state whose word is not ready, a run of a turn which is held for ever walks to the first point `M` of the ray where the partial sum
is above the threshold, or, if there is none, to the end of the ray.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N7_4Fin (Aeq line_join cum_flat nxt_mem)
open IGBlueprint.Lib.N8_1Fin (nxt sit)

variable {k θ : ℝ} {s₀ s : Side} {u : BoundaryPlan} {x : Outward}

/-- The state is live, its turn is held for ever, and its curve ends at its root. -/
structure Lv (k θ : ℝ) (s₀ : Side) (u : BoundaryPlan) (x : Outward) : Prop where
  dn : x.state.done = false
  tu : u[x.index]? = some (foreverTurn θ s₀)
  od : x.state.w.ordered
  ct : ContinuousOn x.state.chart (closure half)
  rt : x.state.past.finish = x.state.chart (pt 0)

/-- The result of a phase of walking on the side `s`. -/
def Far (k θ : ℝ) (s₀ s : Side) (u : BoundaryPlan) (x z : Outward) : Prop :=
  (z.state.done = true ∧ z.state.past = x.state.past.join ((alongRay s).map x.state.chart) ∧
      ∀ r, 0 ≤ r → (x.state.turn k θ).cum s r ≤ -2) ∨
    ∃ M : ℝ, 0 < s.sign * M ∧ Lv k θ s₀ u z ∧ z.state.chart = x.state.chart ∘ translate (M : ℂ) ∧
      z.state.h = pullAdd hWin (fun v => v + (M : ℂ)) (fun _ => 0) x.state.h ∧
      Aeq ((z.state.turn k θ).heights k) (fun y => (x.state.turn k θ).heights k (y + M)) ∧
      z.state.past = x.state.past.join ((linePiece 0 M).map x.state.chart) ∧
      (∀ r, 0 ≤ r → r < s.sign * M → (x.state.turn k θ).cum s r ≤ -2) ∧ -2 < (x.state.turn k θ).cum s (s.sign * M)

theorem not_ended (h : Lv k θ s₀ u x) : ¬ x.ended u := by
  rintro (h1 | h1)
  · rw [h.dn] at h1; exact Bool.false_ne_true h1
  · have := h.tu; rw [List.getElem?_eq_none h1] at this; exact absurd this (by simp)

theorem length_none (h : sit s (x.state.turn k θ) = ∅) : Outward.lengthToVertex (x.state.turn k θ) s = ⊤ := by
  unfold Outward.lengthToVertex
  rw [show (x.state.turn k θ).sites s ∩ s.ray = ∅ from h, image_empty, sInf_empty]

theorem length_some (h : sit s (x.state.turn k θ) ≠ ∅) : Outward.lengthToVertex (x.state.turn k θ) s =
    ENNReal.ofReal (s.sign * nxt s (x.state.turn k θ)) := by
  obtain ⟨h1, h2⟩ := nxt_mem h
  refine le_antisymm (sInf_le ⟨_, h1, ?_⟩) (le_sInf ?_)
  · show ENNReal.ofReal |_| = _
    rw [abs_ray h1.2]
  · rintro _ ⟨y, hy, rfl⟩
    show _ ≤ ENNReal.ofReal |y|
    rw [abs_ray hy.2]; exact ENNReal.ofReal_le_ofReal (h2 y hy)

theorem line_mem (y : ℝ) : (linePiece 0 y).trace ⊆ closure half := (N63_6Fin.line_sub 0 y).trans (by rintro _ ⟨v, -, rfl⟩; exact N7_3Fin.realPt_mem v)

theorem chart_move {f : SphereMap} (hf : ContinuousOn f (closure half)) (y : ℝ) : ContinuousOn (f ∘ translate (y : ℂ)) (closure half) :=
  hf.comp (N5_2.continuous_translate _).continuousOn ((N5_2L.translate_half (Complex.ofReal_im y)).closure (N5_2.continuous_translate _))

theorem along_finish (hf : x.state.past.finish = x.state.chart (pt 0)) (hc : ContinuousOn x.state.chart (closure half)) (y : ℝ) :
    x.state.past.finish = ((linePiece 0 y).map x.state.chart).start ∧
      (x.state.past.join ((linePiece 0 y).map x.state.chart)).finish = x.state.chart (realPt y) := by
  obtain ⟨m1, m2, -⟩ := N7_3Fin.map_facts (line_mem y) hc
  have h1 : x.state.past.finish = ((linePiece 0 y).map x.state.chart).start := by
    rw [m1, N47_3Fin.line_beg, hf]
  exact ⟨h1, by rw [N42_1Fin.finish_join h1, m2, N47_3Fin.line_fin]⟩

/-- Two moves of a curve, joined with a segment. -/
theorem glue_line {q c : Curve} {f : SphereMap} (hf : ContinuousOn f (closure half)) {y : ℝ} (hc : c.trace ⊆ closure half) (h0 : c.start = pt 0)
    (hq : q.finish = ((linePiece 0 y).map f).start) : (q.join ((linePiece 0 y).map f)).join (c.map (f ∘ translate (y : ℂ))) =
      q.join (((linePiece 0 y).join (c.map (translate (y : ℂ)))).map f) := by
  have hT : MapsTo (translate (y : ℂ)) (closure half) (closure half) :=
    (N5_2L.translate_half (Complex.ofReal_im y)).closure (N5_2.continuous_translate _)
  have hTc := (N5_2.continuous_translate (y : ℂ)).continuousOn (s := closure half)
  have hj : (linePiece 0 y).finish = (c.map (translate (y : ℂ))).start := by
    rw [(N7_3Fin.map_facts hc hTc).1, h0, N47_3Fin.line_fin]
    show _ = translate _ (realPt 0); rw [N7_3Fin.translate_realPt, zero_add]
  have ht : (c.map (translate (y : ℂ))).trace ⊆ closure half := by
    rw [(N7_3Fin.map_facts hc hTc).2.2]
    rintro _ ⟨p, hp, rfl⟩
    exact hT (hc hp)
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  rw [← N17_2Chart.map_map hK hK hc hTc hT hf, N8_2Fin.join_assoc' hq (by
    rw [(N7_3Fin.map_facts (line_mem y) hf).2.1, hj, (N7_3Fin.map_facts ht hf).1]), ← N8_2Fin.map_join' hj (line_mem y) ht hf]

/-- **A phase of walking.** -/
theorem walk_far (hk : 0 < k) : ∀ (N : ℕ) (x : Outward), Lv k θ s₀ u x → s = Outward.forward (x.state.turn k θ) s₀ →
    (x.state.turn k θ).cum s 0 ≤ -2 → frt s (x.state.turn k θ) ≤ N → ∃ m, Far k θ s₀ s u x ((Outward.step k u)^[m + 1] x) := by
  intro N
  induction N with
  | zero => exact fun x h hs hc hN => walk_aux hk 0 (fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)) x h hs hc hN
  | succ N ih => exact fun x h hs hc hN => walk_aux hk (N + 1) (fun x h hs hc hN => ih x h hs hc (Nat.lt_succ_iff.1 hN)) x h hs hc hN
where
  walk_aux (hk : 0 < k) (N : ℕ) (ih : ∀ x : Outward, Lv k θ s₀ u x → s = Outward.forward (x.state.turn k θ) s₀ →
      (x.state.turn k θ).cum s 0 ≤ -2 → frt s (x.state.turn k θ) < N → ∃ m, Far k θ s₀ s u x ((Outward.step k u)^[m + 1] x)) (x : Outward)
      (h : Lv k θ s₀ u x) (hs : s = Outward.forward (x.state.turn k θ) s₀) (hc : (x.state.turn k θ).cum s 0 ≤ -2)
      (hN : frt s (x.state.turn k θ) ≤ N) : ∃ m, Far k θ s₀ s u x ((Outward.step k u)^[m + 1] x) := by
    set W := x.state.turn k θ with hW
    have hWo : W.ordered := turnW_ordered h.od _
    have hnr : ¬ x.state.runs k θ := fun hr => absurd ((N42_1Fin.ready_iff.1 hr.2).2 s) (not_lt.2 hc)
    have hst : x.step k u = x.goAlong k (foreverTurn θ s₀) := step_walk (not_ended h) h.tu hnr
    have hws : wside x k (foreverTurn θ s₀) = s := hs.symm
    have hwt : wtime x k (foreverTurn θ s₀) = Outward.lengthToVertex W s := by
      unfold wtime; rw [hws]; exact min_eq_right le_top
    by_cases hE : sit s W = ∅
    · refine ⟨0, Or.inl ?_⟩
      have h1 : wtime x k (foreverTurn θ s₀) = ⊤ := hwt.trans (length_none hE)
      rw [zero_add, Function.iterate_one, hst, walk_top h1, hws]
      refine ⟨rfl, rfl, fun r hr => ?_⟩
      rw [cum_flat hWo hr (by rw [hE]; exact fun _ h => h.elim)]; exact hc
    · obtain ⟨n1, n2⟩ := nxt_mem hE
      set y := nxt s W with hy
      have hy0 : 0 < s.sign * y := n1.2
      have h1 : wtime x k (foreverTurn θ s₀) = ENNReal.ofReal (s.sign * y) := hwt.trans (length_some hE)
      have h2 : wend x k (foreverTurn θ s₀) = y := by
        unfold wend
        rw [h1, hws, ENNReal.toReal_ofReal hy0.le, ← mul_assoc, N7_3Fin.sign_sq, one_mul]
      have hlt : wtime x k (foreverTurn θ s₀) < ⊤ := by rw [h1]; exact ENNReal.ofReal_lt_top
      have hflat : ∀ r, 0 ≤ r → r < s.sign * y → W.cum s r ≤ -2 := fun r h0 hr => by
        rw [cum_flat hWo h0 fun v hv => hr.trans_le (n2 v hv)]; exact hc
      set z := x.step k u with hz
      have e1 := hst.trans (walk_fin hlt)
      rw [h2] at e1
      have z1 : z.state.done = false := by rw [e1]
      have z2 : z.index = x.index := by
        rw [e1]
        refine ite_eq_right (not_le.2 ?_)
        show Outward.lengthToVertex W _ < ⊤
        rw [hws, length_some hE]; exact ENNReal.ofReal_lt_top
      have z3 : z.state.w = W.atNewRoot k y := by rw [e1]; rfl
      have z4 : z.state.chart = x.state.chart ∘ translate (y : ℂ) := by rw [e1]
      have z5 : z.state.h = pullAdd hWin (fun v => v + (y : ℂ)) (fun _ => 0) x.state.h := by rw [e1]
      have z6 : z.state.past = x.state.past.join ((linePiece 0 y).map x.state.chart) := by rw [e1]
      have z7 : z.state.turn k θ = turnW k (W.atNewRoot k y) 0 := by
        have h7 : z.state.last = θ := by rw [e1]; rfl
        show turnW k z.state.w (θ - z.state.last) = _
        rw [z3, h7, sub_self]
      obtain ⟨f1, f2⟩ := along_finish h.rt h.ct y
      have hL : Lv k θ s₀ u z := ⟨z1, by rw [z2]; exact h.tu, by rw [z3]; exact root_ordered _ _, by rw [z4]; exact chart_move h.ct y, by
        rw [z6, f2, z4]; show _ = x.state.chart (translate _ (realPt 0)); rw [N7_3Fin.translate_realPt, zero_add]⟩
      have hA : Aeq ((z.state.turn k θ).heights k) fun v => W.heights k (v + y) := by
        rw [z7]
        refine (turn_aeq hk _ 0).trans ?_
        obtain ⟨S, hS, h8⟩ := root_aeq hk W y
        exact ⟨S, hS, fun v hv => (by rw [h8 v hv, zero_mul, add_zero] : (W.atNewRoot k y).heights k v + 0 * chi k = W.heights k (v + y))⟩
      have hzo : (z.state.turn k θ).ordered := turnW_ordered hL.od _
      obtain ⟨g1, g2⟩ := root_sums hk hWo hzo hy0 hA hy0 le_rfl hflat
      by_cases hM : W.cum s (s.sign * y) ≤ -2
      · have hc' : (z.state.turn k θ).cum s 0 ≤ -2 := by rw [g1 0 le_rfl, zero_add]; exact hM
        have hs' : s = Outward.forward (z.state.turn k θ) s₀ := by
          unfold Outward.forward
          rcases N8_1Fin.side_cases s s₀ with e | e
          · rw [e, ite_eq_left hc']
          · rw [e, ite_eq_right (not_le.2 (by linarith))]; cases s <;> rfl
        have hN' : frt s (z.state.turn k θ) < N := by
          rw [z7, frt_turn]
          exact (frt_lt hy0 (sites_breaks n1.1)).trans_le hN
        obtain ⟨m, hm⟩ := ih z hL hs' hc' hN'
        refine ⟨m + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        have hcov : ∀ r, s.sign * y ≤ r → W.cum s r = (z.state.turn k θ).cum s (r - s.sign * y) := fun r hr => by
          rw [g1 _ (sub_nonneg.2 hr), sub_add_cancel]
        rcases hm with ⟨a1, a2, a3⟩ | ⟨M, b1, b2, b3, b4, b5, b6, b7, b8⟩
        · refine Or.inl ⟨a1, ?_, fun r hr => ?_⟩
          · rw [a2, z6, z4, glue_line h.ct (N8_1Fin.along_sub s) (N7_4Fin.alongRay_start s) f1, ray_line hy0]
          · rcases lt_or_ge r (s.sign * y) with h9 | h9
            · exact hflat r hr h9
            · rw [hcov r h9]; exact a3 _ (sub_nonneg.2 h9)
        · have e2 : s.sign * (y + M) = s.sign * y + s.sign * M := mul_add _ _ _
          refine Or.inr ⟨y + M, by rw [e2]; exact add_pos hy0 b1, b2, ?_, ?_, ?_, ?_, fun r h0 hr => ?_, ?_⟩
          · rw [b3, z4, Function.comp_assoc, trans_trans]
          · rw [b4, z5, move_move]
          · obtain ⟨S, hS, h8⟩ := hA
            refine b5.trans ⟨(fun v => v + M) ⁻¹' S, hS.preimage (add_left_injective M).injOn, fun v hv => ?_⟩
            exact (h8 _ hv).trans (congrArg _ (by ring))
          · rw [b6, z6, z4, glue_line h.ct (line_mem M) (N47_3Fin.line_beg M) f1, line_join hy0 b1]
          · rcases lt_or_ge r (s.sign * y) with h9 | h9
            · exact hflat r h0 h9
            · rw [hcov r h9]; exact b7 _ (sub_nonneg.2 h9) (by rw [e2] at hr; linarith)
          · rw [hcov _ (by rw [e2]; linarith), e2, add_sub_cancel_left]; exact b8
      · refine ⟨0, Or.inr ⟨y, hy0, ?_⟩⟩
        rw [zero_add, Function.iterate_one]
        exact ⟨hL, z4, z5, hA, z6, hflat, not_le.1 hM⟩

end IGBlueprint.Lib.N72_5Fin
