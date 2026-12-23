import IGBlueprint.Lib.N59_1FinTrkStg

/-!
# Node 59.1, Step 1: flow stages and line stages

`Wlk.flow`, `Wlk.along`: the walk on the time interval of a stage. `Wlk.next_line`: after a flow stage comes a line stage. `Wlk.after_line`:
after a line stage the side ahead is free.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N62_8Fin (Sample)

variable {k : ℝ} {C : Set Sample} {b : Steps} {s : Side} {r : ℝ} {c : Outward} {g ω : HField} {S A : Curve} {N n : ℕ} {T' : ℝ}

theorem ftime_eq (a : Outward) : ftime a k (ev s) = (a.state.strand k s.θ).life := min_eq_right le_top

theorem flow_past {a : Outward} (hs : StrandOK k (a.state.turn k s.θ) (a.state.strand k s.θ)) :
    (a.flow k (ev s)).state.past = a.state.past.join ((a.state.strand k s.θ).path.map a.state.chart) := by
  rcases lt_or_eq_of_le (le_top : ftime a k (ev s) ≤ ⊤) with ht | ht
  · rw [flow_fin ht]
    show a.state.past.join (((a.state.strand k s.θ).segment (ftime a k (ev s)).toNNReal).map a.state.chart) = _
    rw [ftime_eq] at ht ⊢
    rw [← path_seg hs.reg hs.pos ht]
  · rw [flow_top ht]; rfl

/-- The piece of a line stage. -/
def linP (a : Outward) (k : ℝ) (s : Side) : Curve :=
  if wtime a k (ev s) < ⊤ then linePiece 0 (wend a k (ev s)) else alongRay (wside a k (ev s))

theorem along_past (a : Outward) : (a.goAlong k (ev s)).state.past = a.state.past.join ((linP a k s).map a.state.chart) := by
  unfold linP
  rcases lt_or_eq_of_le (le_top : wtime a k (ev s) ≤ ⊤) with ht | ht
  · rw [walk_fin ht, ite_eq_left ht]
  · rw [walk_top ht]
    have h1 : ¬ wtime a k (ev s) < ⊤ := by rw [ht]; exact lt_irrefl _
    simp only [h1, ite_false]

theorem wend_ray {a : Outward} (ht : wtime a k (ev s) < ⊤) : wend a k (ev s) ∈ (wside a k (ev s)).ray := by
  refine lt_of_le_of_ne (wend_nonneg (i := ev s)) fun e => ?_
  unfold wend at e
  rw [← mul_assoc, N7_3Fin.sign_sq, one_mul] at e
  exact (ENNReal.toReal_pos (wtime_pos (c := a) (k := k) (θ := s.θ) (s := s)).ne' ht.ne).ne e

/-- The facts on the piece of a line stage. -/
theorem linP_facts (a : Outward) : (linP a k s).trace ⊆ closure half ∧ (linP a k s).start = realPt 0 ∧ (linP a k s).Simple ∧
    ∀ p ∈ (linP a k s).trace, p = pole ∨ ∃ x, p = realPt x ∧ 0 ≤ (wside a k (ev s)).sign * x ∧
      ∀ z ∈ (a.state.turn k s.θ).sites (wside a k (ev s)), z ∈ (wside a k (ev s)).ray →
        (wside a k (ev s)).sign * x ≤ (wside a k (ev s)).sign * z := by
  unfold linP
  by_cases ht : wtime a k (ev s) < ⊤
  · rw [ite_eq_left ht]
    have h1 : 0 ≤ (wside a k (ev s)).sign * wend a k (ev s) := wend_nonneg
    obtain ⟨h2, h3⟩ := line_simple (N7_2Fin.ray_ne (wend_ray ht)).symm
    have h4 : ∀ p ∈ (linePiece 0 (wend a k (ev s))).trace, ∃ x, p = realPt x ∧ 0 ≤ (wside a k (ev s)).sign * x ∧
        (wside a k (ev s)).sign * x ≤ (wside a k (ev s)).sign * wend a k (ev s) := fun p hp => by
      rw [linePiece_trace h1] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      exact ⟨x, rfl, hx.1, hx.2⟩
    refine ⟨fun p hp => ?_, h3, h2, fun p hp => Or.inr ?_⟩
    · obtain ⟨x, rfl, -⟩ := h4 p hp; exact N7_3Fin.realPt_mem x
    · obtain ⟨x, h5, h6, h7⟩ := h4 p hp
      exact ⟨x, h5, h6, fun z hz hz' => h7.trans (wend_free (i := ev s) hz hz')⟩
  · rw [ite_eq_right ht]
    have h4 : ∀ p ∈ (alongRay (wside a k (ev s))).trace, p = pole ∨ ∃ x, p = realPt x ∧ 0 ≤ (wside a k (ev s)).sign * x := fun p hp => by
      rw [N7_3Fin.alongRay_trace] at hp
      rcases hp with hp | ⟨x, hx, rfl⟩
      · exact Or.inl hp
      · exact Or.inr ⟨x, rfl, hx⟩
    refine ⟨fun p hp => ?_, (N14_1.alongRay_start _).trans rfl, N7_3Fin.alongRay_simple _, fun p hp => ?_⟩
    · rcases h4 p hp with rfl | ⟨x, rfl, -⟩
      · exact N1_1.pole_mem_closure_half
      · exact N7_3Fin.realPt_mem x
    · refine (h4 p hp).imp id fun ⟨x, h5, h6⟩ => ⟨x, h5, h6, fun z hz hz' => ?_⟩
      exact absurd ((wtime_le (i := ev s) hz hz').trans_lt ENNReal.ofReal_lt_top) ht

namespace Wlk

variable (h : Wlk k C b s r c g ω S A N)
include h

/-- **A flow stage.** -/
theorem flow (hd : (runOf k [ev s] c n).state.done = false) (hr : (runOf k [ev s] c n).state.runs k s.θ) (h0 : 0 ≤ T') (h1 : T' ≤ 1)
    (hT : (runOf k [ev s] c (n + 1)).state.past.map (translate (r : ℂ) ∘ c.state.chart) = A.part 0 T') :
    ∃ T ∈ Ico 0 T', (runOf k [ev s] c n).state.past.map (translate (r : ℂ) ∘ c.state.chart) = A.part 0 T ∧ ∃ f θ q κ,
      q.trace = c.state.past.trace ∪ c.state.chart '' (runOf k [ev s] c n).state.past.trace ∧
      Flow k C b (ev s) r g S A T T' (c.state.chart ∘ (runOf k [ev s] c n).state.chart) q (runOf k [ev s] c n).state.w
        (runOf k [ev s] c n).state.last f θ ((runOf k [ev s] c n).state.strand k s.θ) κ ∧
      ((runOf k [ev s] c n).state.strand k s.θ).path.map (translate (r : ℂ) ∘ (c.state.chart ∘ (runOf k [ev s] c n).state.chart)) =
        A.part T T' := by
  obtain ⟨he, hi⟩ := step n hd
  have hs := (h.path.launch n (ev s) hi hr).ok
  change StrandOK k ((runOf k [ev s] c n).state.turn k s.θ) ((runOf k [ev s] c n).state.strand k s.θ) at hs
  have hP : (runOf k [ev s] c (n + 1)).state.past = (runOf k [ev s] c n).state.past.join
      (((runOf k [ev s] c n).state.strand k s.θ).path.map (runOf k [ev s] c n).state.chart) := by
    rw [show runOf k [ev s] c (n + 1) = (runOf k [ev s] c n).step k [ev s] from atStage_succ n, step_flow he hi hr]
    exact flow_past hs
  obtain ⟨T, hT0, hT1, hT2, hinj⟩ := h.cut hd h0 h1 hT hP (N4_1.trace_path_subset hs.reg.gen) (N4_3Start.path_start hs.reg.gen)
    (reg_simple hs.reg hs.pos) fun q hF σ x hx hm => by
      obtain ⟨u, hu, hx'⟩ := N62_8Fin.trace_time hs.reg.gen hm
      exact hF.exp_strand h.hk.1 (List.mem_singleton_self _) hs hu hx hx'
  obtain ⟨f, θ, q, hq, hpos, hfld⟩ := h.pos hd hT1
  have hGp : (translate (r : ℂ) ∘ (c.state.chart ∘ (runOf k [ev s] c n).state.chart)) pole = pole := by
    show translate (r : ℂ) ((c.state.chart ∘ (runOf k [ev s] c n).state.chart) pole) = _
    rw [hpos.fit.geo.inf]; rfl
  obtain ⟨κ, hκ⟩ := exists_clk h.simple h.finish hT0.1 hT0.2 h1 hs.reg hs.pos
    ((N5_2.continuous_translate _).comp_continuousOn hpos.fit.geo.cont) hinj hGp hT2
  refine ⟨T, hT0, hT1, f, θ, q, κ, hq, ⟨h.hk, hpos, hs, ?_, hκ, h.simple⟩, hT2⟩
  rw [hfld]
  exact h.test n hd hr

/-- **A line stage.** -/
theorem along (hd : (runOf k [ev s] c n).state.done = false) (hr : ¬ (runOf k [ev s] c n).state.runs k s.θ) (h0 : 0 ≤ T') (h1 : T' ≤ 1)
    (hT : (runOf k [ev s] c (n + 1)).state.past.map (translate (r : ℂ) ∘ c.state.chart) = A.part 0 T') :
    ∃ T ∈ Ico 0 T', (runOf k [ev s] c n).state.past.map (translate (r : ℂ) ∘ c.state.chart) = A.part 0 T ∧ ∃ f θ q ξ,
      q.trace = c.state.past.trace ∪ c.state.chart '' (runOf k [ev s] c n).state.past.trace ∧
      Along k b (ev s) r S A T T' (c.state.chart ∘ (runOf k [ev s] c n).state.chart) q (runOf k [ev s] c n).state.w
        (runOf k [ev s] c n).state.last f θ (wside (runOf k [ev s] c n) k (ev s)) ξ := by
  obtain ⟨he, hi⟩ := step n hd
  have hP : (runOf k [ev s] c (n + 1)).state.past = (runOf k [ev s] c n).state.past.join
      ((linP (runOf k [ev s] c n) k s).map (runOf k [ev s] c n).state.chart) := by
    rw [show runOf k [ev s] c (n + 1) = (runOf k [ev s] c n).step k [ev s] from atStage_succ n, step_walk he hi hr]
    exact along_past _
  have hfit := ((h.path.st n).live hd).1
  change Fit k _ _ (runOf k [ev s] c n).state.chart (runOf k [ev s] c n).state.past (runOf k [ev s] c n).state.w _ at hfit
  have hdead : ((runOf k [ev s] c n).state.turn k (ev s).θ).cum (wside (runOf k [ev s] c n) k (ev s)) 0 ≤ -2 :=
    wside_dead (turnW_ordered hfit.ord _) fun h' => hr ⟨hd, h'⟩
  obtain ⟨l1, l2, l3, l4⟩ := linP_facts (k := k) (s := s) (runOf k [ev s] c n)
  obtain ⟨T, hT0, hT1, hT2, hinj⟩ := h.cut hd h0 h1 hT hP l1 l2 l3 fun q hF σ x hx hm => by
    rcases l4 _ hm with h2 | ⟨x', h2, h3, h4⟩
    · exact absurd h2 (N42_1Fin.realPt_ne_pole x)
    · obtain rfl := N7_3Fin.realPt_inj h2
      have hx' : x ∈ (wside (runOf k [ev s] c n) k (ev s)).ray := lt_of_le_of_ne h3 fun e =>
        N7_2Fin.ray_ne hx ((mul_eq_zero.1 e.symm).resolve_left (N7_3Fin.sign_ne _))
      exact hF.exp_walk h.hk.1 (List.mem_singleton_self _) hdead hx' h4
  obtain ⟨f, θ, q, hq, hpos, -⟩ := h.pos hd hT1
  have hGp : (translate (r : ℂ) ∘ (c.state.chart ∘ (runOf k [ev s] c n).state.chart)) pole = pole := by
    show translate (r : ℂ) ((c.state.chart ∘ (runOf k [ev s] c n).state.chart) pole) = _
    rw [hpos.fit.geo.inf]; rfl
  obtain ⟨ξ, hξ⟩ := exists_lin h.simple h.finish hT0.1 hT0.2 h1 l3 l2 l4
    (((N5_2.continuous_translate _).comp_continuousOn hpos.fit.geo.cont).mono l1) hinj hGp hT2
  exact ⟨T, hT0, hT1, f, θ, q, ξ, hq, h.hk, hpos, hdead, hξ, h.simple⟩

/-- After a flow stage comes a line stage. -/
theorem next_line (hd : (runOf k [ev s] c n).state.done = false) (hr : (runOf k [ev s] c n).state.runs k s.θ)
    (hr' : (runOf k [ev s] c (n + 1)).state.runs k s.θ) : False := by
  obtain ⟨he, hi⟩ := step n hd
  have hs := (h.path.launch n (ev s) hi hr).thr
  change Thr ((runOf k [ev s] c n).state.turn k s.θ) ((runOf k [ev s] c n).state.strand k s.θ) at hs
  rw [show runOf k [ev s] c (n + 1) = (runOf k [ev s] c n).step k [ev s] from atStage_succ n, step_flow he hi hr] at hr'
  rcases lt_or_eq_of_le (le_top : ftime (runOf k [ev s] c n) k (ev s) ≤ ⊤) with ht | ht
  · have hd' : (runOf k [ev s] c (n + 1)).state.done = false := by
      rw [show runOf k [ev s] c (n + 1) = (runOf k [ev s] c n).step k [ev s] from atStage_succ n, step_flow he hi hr, flow_fin ht]
    have ho := ((h.path.st (n + 1)).live hd').1.ord
    change (runOf k [ev s] c (n + 1)).state.w.ordered at ho
    rw [show runOf k [ev s] c (n + 1) = (runOf k [ev s] c n).step k [ev s] from atStage_succ n, step_flow he hi hr] at ho
    rw [flow_fin ht] at hr' ho
    rw [ftime_eq] at hr' ho ht
    refine hs ht (ready_iff.2 ⟨ho, fun σ => ?_⟩)
    have h1 : (turnW k (((runOf k [ev s] c n).state.strand k s.θ).reword ((runOf k [ev s] c n).state.turn k s.θ)
        ((runOf k [ev s] c n).state.strand k s.θ).life.toNNReal) (s.θ - s.θ)).ready := hr'.2
    have h2 := (ready_iff.1 h1).2 σ
    rwa [sub_self, turn_zero] at h2
  · rw [flow_top ht] at hr'
    exact Bool.noConfusion hr'.1

/-- After a line stage the side ahead is free. -/
theorem after_line (hd : (runOf k [ev s] c n).state.done = false) (hr : ¬ (runOf k [ev s] c n).state.runs k s.θ)
    (hd' : (runOf k [ev s] c (n + 1)).state.done = false) {q' : Curve}
    (hq' : q'.trace = c.state.past.trace ∪ c.state.chart '' (runOf k [ev s] c (n + 1)).state.past.trace) :
    ∀ x ∈ (wside (runOf k [ev s] c n) k (ev s)).ray, (c.state.chart ∘ (runOf k [ev s] c (n + 1)).state.chart) (realPt x) ∉ q'.trace := by
  obtain ⟨he, hi⟩ := step n hd
  have e1 : runOf k [ev s] c (n + 1) = (runOf k [ev s] c n).goAlong k (ev s) := by
    rw [show runOf k [ev s] c (n + 1) = (runOf k [ev s] c n).step k [ev s] from atStage_succ n, step_walk he hi hr]
  rcases lt_or_eq_of_le (le_top : wtime (runOf k [ev s] c n) k (ev s) ≤ ⊤) with ht | ht
  swap
  · rw [e1, walk_top ht] at hd'; exact Bool.noConfusion hd'
  have hfit := ((h.path.st n).live hd).1
  change Fit k _ _ (runOf k [ev s] c n).state.chart (runOf k [ev s] c n).state.past (runOf k [ev s] c n).state.w _ at hfit
  have hdead : ((runOf k [ev s] c n).state.turn k (ev s).θ).cum (wside (runOf k [ev s] c n) k (ev s)) 0 ≤ -2 :=
    wside_dead (turnW_ordered hfit.ord _) fun h' => hr ⟨hd, h'⟩
  obtain ⟨q, hq, hF⟩ := (N47_3Fin.run_offV h.hk (self_turn (ev s)) h.fit h.path n).2 hd
  have hn : 0 ≤ (wside (runOf k [ev s] c n) k (ev s)).sign * wend (runOf k [ev s] c n) k (ev s) := wend_nonneg
  have hfree := fun x hx hx' => wend_free (c := runOf k [ev s] c n) (k := k) (i := ev s) (x := x) hx hx'
  have h2 := (walk_fit h.hk (self_turn (ev s)) hF (List.mem_singleton_self _) hdead hn hfree).2
  have h3 := (walk_fit h.hk (self_turn (ev s)) hfit (List.mem_singleton_self _) hdead hn hfree).2
  have h4 := free_comp (σ := wside (runOf k [ev s] c n) k (ev s)) hF.geo (geo_translate hn) (fun σ x hx hm => ?_) (wend_ray ht)
    (by show translate _ (realPt 0) = _; rw [translate_real, zero_add]) (fun x hx hm => ?_)
  · intro x hx hm
    refine h4 x hx ?_
    rw [h2, hq]
    rw [e1, walk_fin ht] at hq' hm
    rw [hq'] at hm
    rw [union_assoc, image_comp, ← image_union, ← h3]
    exact hm
  · rw [mem_linePiece hn] at hm
    have hx' : x ∈ (wside (runOf k [ev s] c n) k (ev s)).ray := lt_of_le_of_ne hm.1 fun e =>
      N7_2Fin.ray_ne hx ((mul_eq_zero.1 e.symm).resolve_left (N7_3Fin.sign_ne _))
    exact hF.exp_walk h.hk.1 (List.mem_singleton_self _) hdead hx' fun z hz hz' => hm.2.trans (hfree z hz hz')
  · rw [translate_real, mem_linePiece hn] at hm
    have hx' : 0 < (wside (runOf k [ev s] c n) k (ev s)).sign * x := hx
    have := hm.2
    rw [mul_add] at this
    linarith

end Wlk

end IGBlueprint.Lib.N59_1Fin
