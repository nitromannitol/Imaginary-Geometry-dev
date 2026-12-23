import IGBlueprint.Lib.N47_2FinWalFlo
import InteractingSLE.Spec.Supplement.GW1WalkExitData

/-!
# Node 47.2, the two walks: a state after a whole piece

`Front`: the chart of the first paper on the ray beyond a point. `front_of`: it follows from the record facts of the
first paper. `at_front`: a state with such a chart stands at the point. `At.flow_fin`, `At.flow_top`: a piece which runs
for its whole lifetime.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_2Fin.Wal

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open InteractingSLE (Chart ExplState HasBdryLimits)
open InteractingSLE.Exist.StagedLaw (stopDrv stopTime stChart stPt stRecR stRecL)
open InteractingSLE.PiecewiseConstantBoundaryData (jumpSet)
open InteractingSLE.Theorem14.GW1WalkExit InteractingSLE.Theorem14.GW1WalkFinish InteractingSLE.Theorem14.GW1Bookkeep
open IGBlueprint.Lib.N47_2FinTip (Cht)

variable {k : ℝ} {b : Steps} {s : Side} {f : HField} {c : Outward} {ch ch' : Chart} {A A' : Set ℂ} {p p' : ℝ} {θ : ℝ}
  {e : (ℝ≥0 → ℝ) × ℝ≥0∞}

/-- The chart `ch` on the ray beyond `p`, which does not meet `A`. -/
structure Front (s : Side) (ch : Chart) (A : Set ℂ) (p : ℝ) : Prop where
  zero : Tendsto ch.2.1 (𝓝[IGBlueprint.H] 0) (𝓝 (p : ℂ))
  out : ∀ x ∈ far s p, ∃ y ∈ s.ray, ch.1 x = y
  inv : ∀ x ∈ far s p, Tendsto ch.2.1 (𝓝[IGBlueprint.H] (ch.1 x)) (𝓝 (x : ℂ))
  inn : ∀ y ∈ s.ray, ∃ x ∈ far s p, ch.1 x = y
  bd : ∀ x : ℝ, (x : ℂ) ∈ A → s.sign * x ≤ s.sign * p

/-- **The record facts of the first paper.** -/
theorem front_of {S : ExplState} (hB : HasBdryLimits (stChart S).2.1) (hE : ExteriorRecord (decide (s = .right)) S)
    (hI : ExteriorInverse (decide (s = .right)) S) (hR : RawRecordBound (decide (s = .right)) 0 S) :
    Front s (stChart S) (statePhysicalSet 0 S) (stPt S) := by
  refine ⟨boundary_limit_of_exteriorRecord hB hE, ?_, ?_, ?_, ?_⟩
  · cases s
    · obtain ⟨h1, h2, -⟩ := (hE : _ ∧ _ ∧ _)
      intro x hx
      have hx' : x < stPt S := by rw [far_left] at hx; exact hx
      have h3 := h1.2.2.1 (-x) (by rw [← h2]; linarith)
      rw [InteractingSLE.Theorem14.GW1W.lProf_eq, neg_neg] at h3
      refine ⟨InteractingSLE.Exist.StagedLaw.rProf (stChart S) x, ?_, h1.1.eq_ofReal x⟩
      show 0 < (-1 : ℝ) * _
      linarith
    · obtain ⟨h1, h2, -⟩ := (hE : _ ∧ _ ∧ _)
      intro x hx
      have hx' : stPt S < x := by rw [far_right] at hx; exact hx
      refine ⟨InteractingSLE.Exist.StagedLaw.rProf (stChart S) x, ?_, h1.1.eq_ofReal x⟩
      show 0 < (1 : ℝ) * _
      rw [one_mul]
      exact h1.2.2.1 x (by rw [← h2]; exact hx')
  · intro x hx
    refine hI x ?_
    cases s
    · obtain ⟨h1, h2, -⟩ := (hE : _ ∧ _ ∧ _)
      have hx' : x < stPt S := by rw [far_left] at hx; exact hx
      show -stRecL S < -x
      rw [← h2]; linarith
    · obtain ⟨h1, h2, -⟩ := (hE : _ ∧ _ ∧ _)
      have hx' : stPt S < x := by rw [far_right] at hx; exact hx
      show stRecR S < x
      rw [← h2]; exact hx'
  · cases s
    · obtain ⟨h1, h2, -⟩ := (hE : _ ∧ _ ∧ _)
      intro y hy
      have hy' : 0 < (-1 : ℝ) * y := hy
      obtain ⟨x, h3, h4⟩ := h1.exists_eq (y := -y) (by linarith)
      rw [InteractingSLE.Theorem14.GW1W.lProf_eq, neg_inj] at h4
      refine ⟨-x, by rw [far_left]; show -x < stPt S; rw [h2]; linarith, ?_⟩
      rw [h1.1.eq_ofReal (-x)]
      exact congrArg _ h4
    · obtain ⟨h1, h2, -⟩ := (hE : _ ∧ _ ∧ _)
      intro y hy
      have hy' : 0 < (1 : ℝ) * y := hy
      obtain ⟨x, h3, h4⟩ := h1.exists_eq (y := y) (by linarith)
      refine ⟨x, by rw [far_right]; show stPt S < x; rw [h2]; exact h3, ?_⟩
      rw [h1.1.eq_ofReal x]
      exact congrArg _ h4
  · intro x hx
    have h3 := hR x hx
    cases s
    · obtain ⟨h1, h2, -⟩ := (hE : _ ∧ _ ∧ _)
      have h4 : -x ≤ -stRecL S := h3
      rw [← h2] at h4
      show (-1 : ℝ) * x ≤ (-1 : ℝ) * stPt S
      linarith
    · obtain ⟨h1, h2, -⟩ := (hE : _ ∧ _ ∧ _)
      have h4 : x ≤ stRecR S := h3
      rw [← h2] at h4
      show (1 : ℝ) * x ≤ (1 : ℝ) * stPt S
      linarith

/-- The chart of a state at a real point. -/
theorem chart_lim (hg : Geo c.state.chart c.state.past) (h : Cht k c.state ch f) {y x : ℝ}
    (hl : Tendsto ch.2.1 (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 (x : ℂ))) : c.state.chart (realPt y) = realPt x := by
  have hne : (𝓝[IGBlueprint.H] (y : ℂ)).NeBot :=
    InteractingSLE.Theorem14.GW1P.neBot_nhdsWithin_H (show 0 ≤ (y : ℂ).im by simp)
  have h1 : Tendsto (fun z : ℂ => pt z) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝[closure half] (realPt y)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact subset_closure ⟨z, hz, rfl⟩
  refine tendsto_nhds_unique (((hg.cont _ (N6_4Fin.realPt_mem y)).tendsto.comp h1).congr' ?_)
    ((OnePoint.continuous_coe.tendsto _).comp hl)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact h.map z hz

/-- **A state with a front stands at its point.** -/
theorem at_front (hg : Geo c.state.chart c.state.past) (h1 : c.state.done = false) (h2 : c.index = 0)
    (h : Cht k c.state ch f) (h3 : c.state.past.finiteTrace = A) (hF : Front s ch A p)
    (hm : ∀ y ∈ s.ray, ∀ x, c.state.chart (realPt y) = realPt x → realPt x ∉ c.state.past.trace →
      (y ∈ c.state.w.marks ↔ x ∈ jumpSet b.value b.changes)) : At k b s f c ch A p := by
  have hin : ∀ y ∈ s.ray, ∃ x ∈ far s p, c.state.chart (realPt y) = realPt x ∧ realPt x ∉ c.state.past.trace := by
    intro y hy
    obtain ⟨x, h4, h5⟩ := hF.inn y hy
    refine ⟨x, h4, chart_lim hg h (h5 ▸ hF.inv x h4), fun h6 => ?_⟩
    have h7 : (x : ℂ) ∈ A := by rw [← h3]; exact h6
    exact absurd (show s.sign * p < s.sign * x from h4) (not_lt.2 (hF.bd x h7))
  refine ⟨h1, h2, h, h3, ?_, fun x hx => ?_, hin, fun y hy x hx => ?_⟩
  · have := chart_lim (y := 0) (x := p) hg h (by simpa using hF.zero)
    rwa [N7_3Fin.realPt_zero] at this
  · obtain ⟨y, h4, h5⟩ := hF.out x hx
    exact ⟨y, h4, h5, chart_lim hg h (h5 ▸ hF.inv x hx)⟩
  · obtain ⟨x', -, h4, h5⟩ := hin y hy
    obtain rfl := N7_3Fin.realPt_inj (h4.symm.trans hx)
    exact hm y hy x' hx h5

theorem ftime_forever (c : Outward) (k θ : ℝ) (s : Side) : ftime c k (foreverTurn θ s) = (c.state.strand k θ).life :=
  min_eq_right le_top

/-- **A piece which ends.** -/
theorem At.flow_fin (hk : flowing k) (h : At k b s f c ch A p) (hst : St k b [foreverTurn θ s] c)
    (hst' : St k b [foreverTurn θ s] (c.step k [foreverTurn θ s]))
    (hv : (c.state.turn k θ).ready) (hg : Good k (c.state.turn k θ) (c.state.strand k θ))
    (hd : Whole e (c.state.strand k θ)) {T : ℝ≥0} (hT : (c.state.strand k θ).life = T)
    (hF : Front s (ch.loewner (stopDrv ⊤ e) (stopTime ⊤ e)) (A ∪ ptsW ch e) p') :
    At k b s f (c.step k [foreverTurn θ s]) (ch.loewner (stopDrv ⊤ e) (stopTime ⊤ e)) (A ∪ ptsW ch e) p' ∧
      acts (c.step k [foreverTurn θ s]).log = acts c.log ++ [(cutStage (c.state.strand k θ) T, (T : ℝ≥0∞))] := by
  set i := foreverTurn θ s with hi
  obtain ⟨hf, -⟩ := hst.live h.live
  have hr : c.state.runs k i.θ := ⟨h.live, hv⟩
  have he : ¬ c.ended [i] := by
    rintro (h1 | h1)
    · rw [h.live] at h1; exact Bool.noConfusion h1
    · rw [h.idx] at h1; exact absurd h1 (by simp)
  have hidx : [i][c.index]? = some i := by rw [h.idx]; rfl
  have hft : ftime c k i = T := (ftime_forever c k θ s).trans hT
  have hlt : ftime c k i < ⊤ := by rw [hft]; exact ENNReal.coe_lt_top
  have hTl : (T : ℝ≥0∞) ≤ (c.state.strand k θ).life := hT.ge
  have hT0 : 0 < T := by
    have := hg.ok.pos
    rw [hT] at this
    exact ENNReal.coe_pos.1 this
  have htr := (flow_fit hk (u := [i]) (fun a ha a' ha' => by
      rw [List.mem_singleton.1 ha, List.mem_singleton.1 ha', sub_self, abs_zero]; exact Real.pi_pos.le) hf
    (List.mem_singleton_self i) hg.ok hTl).2
  have e1 := N42_1Fin.flow_fin hlt
  rw [step_flow he hidx hr, e1] at hst'
  rw [step_flow he hidx hr, e1]
  rw [hft] at hst' ⊢
  simp only [ENNReal.toNNReal_coe] at hst' ⊢
  obtain ⟨hf', -⟩ := hst'.live rfl
  refine ⟨at_front hf'.geo rfl ?_ (cht_flow h.cht hg.ok.reg hd hT rfl rfl) ?_ hF fun y hy x hx hn => ?_, ?_⟩
  · show (if _ then _ else _) = 0
    rw [ite_eq_right]
    · exact h.idx
    · intro h1
      have h2 : (⊤ : ℝ≥0∞) ≤ (c.state.strand k θ).life := h1
      rw [hT] at h2
      exact absurd h2 (not_le.2 ENNReal.coe_lt_top)
  · show (c.state.past.join (((c.state.strand k θ).segment T).map c.state.chart)).finiteTrace = _
    unfold Curve.finiteTrace
    rw [htr, preimage_union]
    congr 1
    · exact h.set
    · ext z
      rw [tips_iff h.cht hf.geo.cont hg.ok.reg hd]
      constructor
      · rintro ⟨q, hq, hz⟩
        obtain ⟨t, ht, rfl⟩ := segment_pt hg.ok.reg T hq
        exact ⟨t, (ENNReal.coe_le_coe.2 ht).trans hTl, hz.symm⟩
      · rintro ⟨t, ht, hz⟩
        rw [hT] at ht
        exact ⟨_, mem_segment hg.ok.reg T (ENNReal.coe_le_coe.1 ht), hz.symm⟩
  · have hx' : c.state.chart ((c.state.strand k θ).zipChart T (realPt y)) = realPt x := hx
    have hn' : realPt x ∉ (c.state.past.join (((c.state.strand k θ).segment T).map c.state.chart)).trace := hn
    rw [htr, mem_union, not_or] at hn'
    obtain ⟨W, -, -, b1, b2, -⟩ := hg.ok.reg.alive hT0 hTl
    rcases b1 s y hy with h6 | ⟨y', hy', h6, h7, -⟩
    · exact absurd ⟨_, h6, hx'⟩ hn'.2
    · obtain ⟨-, h8⟩ := marks_zip hg.ok.reg (turnW_ordered hf.ord _) hT0 hTl hy h6 (b2 y' h7)
      rw [h6] at hx'
      show y ∈ ((c.state.strand k θ).reword (c.state.turn k θ) T).marks ↔ _
      rw [← h.mks y' hy' x hx']
      refine h8.trans ?_
      rw [turn_eq, turnW_marks]
  · exact acts_some _ rfl

/-- **A piece which does not end.** -/
theorem At.flow_top (hk : flowing k) (h : At k b s f c ch A p) (hst : St k b [foreverTurn θ s] c)
    (hv : (c.state.turn k θ).ready) (hg : Good k (c.state.turn k θ) (c.state.strand k θ))
    (hd : Whole e (c.state.strand k θ)) (hT : (c.state.strand k θ).life = ⊤) :
    (c.step k [foreverTurn θ s]).state.done = true ∧
      (c.step k [foreverTurn θ s]).state.past.finiteTrace = A ∪ ptsW ch e ∧
      acts (c.step k [foreverTurn θ s]).log = acts c.log ++ [(cutStage (c.state.strand k θ) ⊤, ⊤)] := by
  set i := foreverTurn θ s with hi
  obtain ⟨hf, -⟩ := hst.live h.live
  have hr : c.state.runs k i.θ := ⟨h.live, hv⟩
  have he : ¬ c.ended [i] := by
    rintro (h1 | h1)
    · rw [h.live] at h1; exact Bool.noConfusion h1
    · rw [h.idx] at h1; exact absurd h1 (by simp)
  have hidx : [i][c.index]? = some i := by rw [h.idx]; rfl
  have hft : ftime c k i = ⊤ := (ftime_forever c k θ s).trans hT
  have htr := (flow_path hk hf (List.mem_singleton_self i) hg.ok hT).2.2
  rw [step_flow he hidx hr, N42_1Fin.flow_top hft, hft]
  refine ⟨rfl, ?_, acts_some _ rfl⟩
  show (c.state.past.join ((c.state.strand k θ).path.map c.state.chart)).finiteTrace = _
  unfold Curve.finiteTrace
  have htr' : (c.state.past.join ((c.state.strand k θ).path.map c.state.chart)).trace =
    c.state.past.trace ∪ c.state.chart '' (c.state.strand k θ).path.trace := htr
  rw [htr', preimage_union]
  congr 1
  · exact h.set
  · ext z
    rw [tips_iff h.cht hf.geo.cont hg.ok.reg hd]
    constructor
    · rintro ⟨q, hq, hz⟩
      rcases path_pt hg.ok.reg.gen hT hq with rfl | ⟨t, rfl⟩
      · rw [hf.geo.inf] at hz
        exact absurd hz.symm (OnePoint.coe_ne_infty z)
      · exact ⟨t, by rw [hT]; exact le_top, hz.symm⟩
    · rintro ⟨t, -, hz⟩
      exact ⟨_, mem_path hg.ok.reg.gen t, hz.symm⟩

end IGBlueprint.Lib.N47_2Fin.Wal
