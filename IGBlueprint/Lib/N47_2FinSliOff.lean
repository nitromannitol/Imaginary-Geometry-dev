import IGBlueprint.Lib.N47_2FinSliRun

/-!
# Node 47.2, the slit: the run at the tip only sees exposed boundary

`run_off`: a program of one turn, started at the tip of a slit whose flanks avoid this turn (`Fit`), meets the boundary of
the slit domain only at points which are no points of the slit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N7_3Fin

variable {k : ℝ} {b : Steps} {i : BoundaryTurn} {c : Outward} {f g : SphereMap} {q p : Curve}

/-- Real points of the image of a piece. -/
theorem new_real (hg : Geo f q) (hp : p.trace ⊆ closure half) {A : Set Sph}
    (hold : ∀ x : ℝ, x ≠ 0 → realPt x ∈ q.trace → g (realPt x) ∉ A)
    (hnew : ∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ p.trace → g (f (realPt y)) ∉ A) {x : ℝ} (hx : x ≠ 0)
    (h : realPt x ∈ q.trace ∪ f '' p.trace) : g (realPt x) ∉ A := by
  rcases h with h | ⟨z, hz, he⟩
  · exact hold x hx h
  · rcases closed_cases (hp hz) with h1 | rfl | ⟨y, rfl⟩
    · exact absurd (he ▸ (hg.up h1).1) (realPt_not_half x)
    · rw [hg.inf] at he; exact absurd he.symm (realPt_ne_pole x)
    · rcases eq_or_ne y 0 with rfl | hy
      · rw [realPt_zero, hg.tip] at he
        exact hold x hx (he ▸ finish_mem q)
      · obtain ⟨s, hs⟩ := exists_side hy
        rw [← he]
        exact hnew s y hs hz

/-- The data at the tip, in the chart of the slit. -/
theorem fit_tip (hk : flowing k) (h : Fit k b [i] c.state.chart c.state.past c.state.w c.state.last) :
    Fit k b [i] (c.state.chart ∘ translate ((0 : ℝ) : ℂ)) c.state.past ((c.stepMean k).word k 0 0) 0 := by
  have hb := tipSteps_valid (k := k) c.state.w c.state.last
  have hv : ∀ x : ℝ, x ≠ 0 → x ∉ c.state.w.marks →
      ((c.stepMean k).word k 0 0).heights k x = c.state.w.heights k x - c.state.last * chi k := fun x h0 hx => by
    rw [stepMean_eq, N5_2Fin.heights_value hk.1 hb 0 0 h0 (by
      rw [add_zero, ← Finset.mem_coe, tipSteps_changes]; exact hx), add_zero, tipSteps_value]
    ring
  have hM := N7_1H.finite_marks c.state.w
  rw [translate_zero, Function.comp_id]
  refine ⟨h.geo, N5_2.word_ordered _ _ _ _, ?_, ?_, ?_⟩
  · obtain ⟨S, hS, h1⟩ := h.vis
    refine ⟨S ∪ c.state.w.marks, hS.union hM, fun s x hx hn y he hq => ?_⟩
    rw [mem_union, not_or] at hn
    rw [hv x (ray_ne hx) hn.2, zero_mul, sub_zero]
    exact h1 s x hx hn.1 y he hq
  · obtain ⟨S, hS, h1⟩ := h.flank
    refine ⟨S ∪ c.state.w.marks, hS.union hM, fun s x hx hn hq j hj => ?_⟩
    rw [mem_union, not_or] at hn
    rw [hv x (ray_ne hx) hn.2]
    refine (h1 s x hx hn.1 hq j hj).trans_eq ?_
    ring_nf
  · intro s x hx hm y he hq
    refine h.mrk s x hx ?_ y he hq
    rw [stepMean_eq, N5_2Fin.word_marks hb] at hm
    by_contra hc
    have h1 := N5_2Fin.lim_eq_of_notMem hb (y := x + 0) (by
      rw [add_zero, ← Finset.mem_coe, tipSteps_changes]; exact hc)
    exact hm.resolve_left (ray_ne hx) (h1.1.trans h1.2.symm)

/-- **The run at the tip meets the boundary off the slit only.** -/
theorem run_off (hk : flowing k) (h : Fit k b [i] c.state.chart c.state.past c.state.w c.state.last)
    (hP : Path k (c.stepMean k) [i] c.state.h) (n : ℕ) :
    (∀ x : ℝ, x ≠ 0 → realPt x ∈ (runOf k [i] c n).state.past.trace → c.state.chart (realPt x) ∉ c.state.past.trace) ∧
      ((runOf k [i] c n).state.done = false → ∃ q : Curve, c.state.past.trace ⊆ q.trace ∧
        Fit k b [i] (c.state.chart ∘ (runOf k [i] c n).state.chart) q (runOf k [i] c n).state.w
          (runOf k [i] c n).state.last) := by
  have hu : ∀ i' ∈ [i], ∀ j ∈ [i], |i'.θ - j.θ| ≤ π := fun i' hi j hj => by
    rw [List.mem_singleton.1 hi, List.mem_singleton.1 hj, sub_self, abs_zero]; exact Real.pi_pos.le
  have hii : i ∈ [i] := List.mem_singleton_self i
  induction n with
  | zero =>
    refine ⟨fun x hx hm => ?_, fun _ => ⟨_, subset_rfl, fit_tip hk h⟩⟩
    have h1 : realPt x ∈ (Curve.const (realPt 0)).trace := hm
    rw [DefectA06.trace_const, mem_singleton_iff] at h1
    exact absurd (realPt_inj h1) hx
  | succ n ih =>
    have hst := hP.st n
    have hla := hP.launch n
    rw [show runOf k [i] c (n + 1) = (runOf k [i] c n).step k [i] from atStage_succ n]
    change St k (c.stepMean k) [i] (runOf k [i] c n) at hst
    change N42_1Fin.Launch k [i] (runOf k [i] c n) at hla
    set a := runOf k [i] c n with ha
    by_cases he : a.ended [i]
    · rw [step_ended he]; exact ih
    obtain ⟨hd, j, hj, hidx⟩ := exists_turn he
    obtain rfl := List.mem_singleton.1 hj
    obtain ⟨hfit, -⟩ := hst.live hd
    obtain ⟨q, hq, hF⟩ := ih.2 hd
    by_cases hr : a.state.runs k j.θ
    · rw [step_flow he hidx hr]
      have hs := (hla j hidx hr).ok
      have hle : ftime a k j ≤ (a.state.strand k j.θ).life := min_le_right _ _
      rcases lt_or_eq_of_le (le_top : ftime a k j ≤ ⊤) with ht | ht
      · rw [flow_fin ht]
        have ht' : ((ftime a k j).toNNReal : ℝ≥0∞) ≤ (a.state.strand k j.θ).life := by
          rwa [ENNReal.coe_toNNReal ht.ne]
        have h1 := (flow_fit hk hu hfit hii hs ht').2
        have h2 := flow_fit hk hu hF hii hs ht'
        refine ⟨fun x hx hm => ?_, fun _ => ⟨_, ?_, h2.1⟩⟩
        · refine new_real hfit.geo (hs.reg.pieceAll hk (turnW_ordered hfit.ord _) hs.pos ht').geo.sub ih.1
            (fun s y hy hm' => ?_) hx (h1 ▸ hm)
          obtain ⟨r, hr', he'⟩ := segment_pt hs.reg _ hm'
          exact fun hc => hF.exp_strand hk.1 hii hs ((ENNReal.coe_le_coe.2 hr').trans ht') hy
            (OnePoint.coe_injective he').symm (hq hc)
        · rw [h2.2]; exact hq.trans subset_union_left
      · rw [flow_top ht]
        have hl : (a.state.strand k j.θ).life = ⊤ := top_le_iff.1 (ht ▸ hle)
        have h1 := (flow_path hk hfit hii hs hl).2.2
        refine ⟨fun x hx hm => ?_, fun h => Bool.noConfusion h⟩
        refine new_real hfit.geo (N4_1.trace_path_subset hs.reg.gen) ih.1 (fun s y hy hm' => ?_) hx (h1 ▸ hm)
        rcases path_pt hs.reg.gen hl hm' with h6 | ⟨r, h6⟩
        · exact absurd h6 (realPt_ne_pole y)
        · exact fun hc => hF.exp_strand hk.1 hii hs (t := r) (by rw [hl]; exact le_top) hy
            (OnePoint.coe_injective h6).symm (hq hc)
    · rw [step_walk he hidx hr]
      have hn : ¬ (a.state.turn k j.θ).ready := fun h => hr ⟨hd, h⟩
      have hcum := wside_dead (turnW_ordered hfit.ord _) hn
      rcases lt_or_eq_of_le (le_top : wtime a k j ≤ ⊤) with ht | ht
      · rw [walk_fin ht]
        have hfree := fun x hx hx' => wend_free (c := a) (k := k) (i := j) (x := x) hx hx'
        have h1 := (walk_fit hk hu hfit hii hcum wend_nonneg hfree).2
        have h2 := walk_fit hk hu hF hii hcum wend_nonneg hfree
        refine ⟨fun x hx hm => ?_, fun _ => ⟨_, ?_, h2.1⟩⟩
        · refine new_real hfit.geo (piece_walk hk (turnW_ordered hfit.ord _) wend_nonneg hcum hfree).geo.sub ih.1
            (fun s y hy hm' => ?_) hx (h1 ▸ hm)
          rw [mem_linePiece wend_nonneg] at hm'
          have hs : y ∈ (wside a k j).ray := lt_of_le_of_ne hm'.1 fun h0 =>
            ray_ne hy ((mul_eq_zero.1 h0.symm).resolve_left (N7_3Fin.sign_ne _))
          exact fun hc => hF.exp_walk hk.1 hii hcum hs (fun z hz hz' => hm'.2.trans (hfree z hz hz')) (hq hc)
        · rw [h2.2]; exact hq.trans subset_union_left
      · rw [walk_top ht]
        have hfree : ∀ x ∈ (a.state.turn k j.θ).sites (wside a k j), x ∉ (wside a k j).ray := fun x hx hx' =>
          absurd (ht ▸ wtime_le hx hx') (not_le.2 ENNReal.ofReal_lt_top)
        have h1 := (walk_ray hk hfit hii hcum hfree).2.2
        refine ⟨fun x hx hm => ?_, fun h => Bool.noConfusion h⟩
        refine new_real hfit.geo ?_ ih.1 (fun s y hy hm' => ?_) hx (h1 ▸ hm)
        · rw [alongRay_trace]
          rintro _ (rfl | ⟨x, -, rfl⟩)
          · exact N1_1.pole_mem_closure_half
          · exact realPt_mem x
        · rw [alongRay_trace] at hm'
          rcases hm' with hm' | ⟨x', hm', he'⟩
          · exact absurd hm' (realPt_ne_pole y)
          · obtain rfl := realPt_inj he'
            have hs : x' ∈ (wside a k j).ray := lt_of_le_of_ne hm' fun h0 =>
              ray_ne hy ((mul_eq_zero.1 h0.symm).resolve_left (N7_3Fin.sign_ne _))
            exact fun hc => hF.exp_walk hk.1 hii hcum hs (fun z hz hz' => absurd hz' (hfree z hz)) (hq hc)

end IGBlueprint.Lib.N47_2Fin
