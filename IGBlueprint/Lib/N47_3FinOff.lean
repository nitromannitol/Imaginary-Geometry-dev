import IGBlueprint.Lib.N47_3FinSlt
import IGBlueprint.Lib.N47_2FinSliOff
import IGBlueprint.Lib.N47_2FinBan

/-!
# Node 47.3: the run of a plan at the tip only sees exposed boundary

`run_offV`: the version of `N47_2Fin.run_off` for plans with several turns, with the exact trace of the joint past. `shownV`: the heights at the
boundary points which are not hidden are the original heights, also for data which are known up to finitely many points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N7_3Fin

variable {k : ℝ} {b : Steps} {v : BoundaryPlan} {c : Outward}

/-- The data at the tip, in the chart of the slit. -/
theorem fit_tipV (hk : flowing k) (h : Fit k b v c.state.chart c.state.past c.state.w c.state.last) :
    Fit k b v (c.state.chart ∘ translate ((0 : ℝ) : ℂ)) c.state.past ((c.stepMean k).word k 0 0) 0 := by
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
theorem run_offV (hk : flowing k) (hu : ∀ i ∈ v, ∀ j ∈ v, |i.θ - j.θ| ≤ π)
    (h : Fit k b v c.state.chart c.state.past c.state.w c.state.last) (hP : Path k (c.stepMean k) v c.state.h) (n : ℕ) :
    (∀ x : ℝ, x ≠ 0 → realPt x ∈ (runOf k v c n).state.past.trace → c.state.chart (realPt x) ∉ c.state.past.trace) ∧
      ((runOf k v c n).state.done = false → ∃ q : Curve,
        q.trace = c.state.past.trace ∪ c.state.chart '' (runOf k v c n).state.past.trace ∧
        Fit k b v (c.state.chart ∘ (runOf k v c n).state.chart) q (runOf k v c n).state.w (runOf k v c n).state.last) := by
  induction n with
  | zero =>
    refine ⟨fun x hx hm => ?_, fun _ => ⟨_, ?_, fit_tipV hk h⟩⟩
    · have h1 : realPt x ∈ (Curve.const (realPt 0)).trace := hm
      rw [DefectA06.trace_const, mem_singleton_iff] at h1
      exact absurd (realPt_inj h1) hx
    · show _ = _ ∪ c.state.chart '' (Curve.const (realPt 0)).trace
      rw [DefectA06.trace_const, image_singleton, realPt_zero, h.geo.tip, union_eq_self_of_subset_right]
      exact singleton_subset_iff.2 (finish_mem _)
  | succ n ih =>
    have hst := hP.st n
    have hla := hP.launch n
    rw [show runOf k v c (n + 1) = (runOf k v c n).step k v from atStage_succ n]
    change St k (c.stepMean k) v (runOf k v c n) at hst
    change N42_1Fin.Launch k v (runOf k v c n) at hla
    set a := runOf k v c n with ha
    by_cases he : a.ended v
    · rw [step_ended he]; exact ih
    obtain ⟨hd, j, hii, hidx⟩ := exists_turn he
    obtain ⟨hfit, -⟩ := hst.live hd
    obtain ⟨q, hq, hF⟩ := ih.2 hd
    have hq' : c.state.past.trace ⊆ q.trace := hq ▸ subset_union_left
    have hcomp : ∀ {X Y : Set Sph}, X = q.trace ∪ (c.state.chart ∘ a.state.chart) '' Y →
        X = c.state.past.trace ∪ c.state.chart '' (a.state.past.trace ∪ a.state.chart '' Y) := fun {X Y} hX => by
      rw [hX, hq, image_union, image_comp, union_assoc]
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
            (OnePoint.coe_injective he').symm (hq' hc)
        · exact (hcomp h2.2).trans (by rw [← h1])
      · rw [flow_top ht]
        have hl : (a.state.strand k j.θ).life = ⊤ := top_le_iff.1 (ht ▸ hle)
        have h1 := (flow_path hk hfit hii hs hl).2.2
        refine ⟨fun x hx hm => ?_, fun h => Bool.noConfusion h⟩
        refine new_real hfit.geo (N4_1.trace_path_subset hs.reg.gen) ih.1 (fun s y hy hm' => ?_) hx (h1 ▸ hm)
        rcases path_pt hs.reg.gen hl hm' with h6 | ⟨r, h6⟩
        · exact absurd h6 (realPt_ne_pole y)
        · exact fun hc => hF.exp_strand hk.1 hii hs (t := r) (by rw [hl]; exact le_top) hy
            (OnePoint.coe_injective h6).symm (hq' hc)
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
          exact fun hc => hF.exp_walk hk.1 hii hcum hs (fun z hz hz' => hm'.2.trans (hfree z hz hz')) (hq' hc)
        · exact (hcomp h2.2).trans (by rw [← h1])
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
            exact fun hc => hF.exp_walk hk.1 hii hcum hs (fun z hz hz' => absurd hz' (hfree z hz)) (hq' hc)

/-! ### Heights which are known up to finitely many points -/

/-- **The reading at visible points** for data which agree with the data of the program off a finite set. -/
theorem shownV {b' : Steps} (hb' : b'.valid) {f : SphereMap} {q : Curve} {w : Word} {l : ℝ} (h : Fit k b v f q w l) {S₂ : Set ℝ} (hS₂ : S₂.Finite)
    (hv : ∀ y ∉ S₂, b.value y = b'.value y) {x y : ℝ} (hm : x ∉ w.marks) (hy : y ∉ b'.changes) (he : f (realPt x) = realPt y)
    (hq : realPt y ∉ q.trace) : w.heights k x - l * chi k = b'.value y := by
  obtain ⟨S, hS, h1⟩ := h.vis
  have hx0 : x ≠ 0 := fun h' => hm ((N7_1H.mem_marks w x).2 (Or.inl h'))
  obtain ⟨s, hx⟩ := exists_side hx0
  set g : ℝ → ℝ := fun z => (value (f (realPt z))).re with hg
  have hgx : g x = y := by simp only [hg, he]; rfl
  have hc : Tendsto g (𝓝 x) (𝓝 (g x)) := by
    have h2 : Tendsto realPt (𝓝 x) (𝓝[closure half] (realPt x)) :=
      tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto x,
        Eventually.of_forall fun z => realPt_mem z⟩
    have h3 := (h.geo.cont _ (realPt_mem x)).tendsto.comp h2
    have h4 : f (realPt x) ≠ pole := by rw [he]; exact realPt_ne_pole y
    exact (Complex.continuous_re.tendsto _).comp ((N4_5.continuousAt_value h4).tendsto.comp h3)
  rw [hgx] at hc
  obtain ⟨-, x', hx', hlt, hn, h2, h3⟩ := exists_near hx (hS.union (h.geo.finite_vis hS₂)) ((heights_near k w hm).and
    (hc.eventually (hb' y hy)))
  rw [mem_union, not_or] at hn
  obtain ⟨y', h4, h5, -⟩ := h.geo.mono s x hx x' hlt y he hq
  have h6 := h1 s x' hx' hn.1 y' h4 h5
  have h7 : g x' = y' := by simp only [hg, h4]; rfl
  have h8 : y' ∉ S₂ := fun h9 => hn.2 ⟨⟨s, hx'⟩, y', h9, h4, h5⟩
  rw [h7] at h3
  rw [← h2, h6, hv y' h8, h3]

open IGBlueprint.Lib.N47_2Fin.Pie IGBlueprint.Lib.N19_1Cor in
/-- The data of the program of a candidate are the outward data of the word, moved to the root. -/
theorem cb_out {K : ℝ} {w : Word} {d : Candidate} (hK : 0 < K) (hw : w.ordered) (hd : d.valid K w) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, (cb d K w).value y = ((w.outerSteps K).moved (root d)).value y := by
  by_cases he : d.e = pole
  · refine ⟨∅, finite_empty, fun y _ => ?_⟩
    show (d.profile K w).value (y + d.x) = (w.outerSteps K).value (y + root d)
    unfold Candidate.profile root
    rw [ite_eq_left he, ite_eq_left he]
  · obtain ⟨S, hS, h⟩ := retarget_out (K := K) hK hw (target_ne hd.1 hd.2.1 he)
    refine ⟨(fun y => y + d.x) ⁻¹' S, hS.preimage (add_left_injective _).injOn, fun y hy => ?_⟩
    show (d.profile K w).value (y + d.x) = (w.outerSteps K).value (y + root d)
    unfold Candidate.profile root
    rw [ite_eq_right he, ite_eq_right he, ← h _ hy, ← outS_eq]
    show (outS K w).value (y + d.x + (-(value d.e).re)⁻¹) = _
    rw [inv_neg]; congr 1; ring

end IGBlueprint.Lib.N47_3Fin
