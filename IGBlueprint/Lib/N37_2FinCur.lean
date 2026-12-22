import IGBlueprint.Lib.N37_2FinOwn
import IGBlueprint.Lib.N37_2FinCut
import IGBlueprint.Lib.N30_4FinCur

/-!
# Node 37.2: the good tips at a stop which also uses the other rays

`gd_far`: at the last cut of a ray in an adapted schedule the tip is good if it is not in the closure of the other observed pieces.
The proof is that of `N30_4FinCur.starts_far`: near the tip the cut is an own optional time once the field far away is replaced by
a function of the ray up to an earlier stop.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_2Fin
open IGBlueprint IGBlueprint.Lib N22_1Fin N25_1Fin N30_2Rec N30_2Meas N30_3Fin N30_3FinAdv N30_3FinTd N30_4Fin N30_4FinJoi
  N30_2FinA1 N30_4FinCur
open IGBlueprint.Lib.N30_4FinSMe (rr_level Rr)

variable {n m : ℕ} [NeZero n] {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {h : Ω → Fld d.b.U}
  {γ : Ω → Fin n → Ray} {i : Fin n} {k : ℕ} {s₀ ρ s t : ℝ} {c : ℂ}

omit [MeasurableSpace Ω] in
/-- The good set, on the record of the two stops. -/
theorem good_gd (hU : d.b.U ≠ ⊤) {B : Window} (hBU : B ≤ d.b.U) (h1 : ρ < s) (hB : points d.b.U ∩ Metric.ball c s ⊆ points B)
    {S : Set (PlaneRay × Fld B × ℝ)} (hS : ∀ (e : PlaneRay) (h : Fld B) (s : ℝ), Rr e s → e.η s + d.z i ∈ points B →
      ((e, h, s) ∈ S ↔ Gd d.p (d.z i) (d.θ i) e h s))
    {x : Ω} (hx : Rg d.p (around d.b.U (d.z i)) (γ x i)) (hz : d.z i ∈ points d.b.U) {T : ℝ}
    (h2 : sg d γ i k s₀ x < T) (h3 : T < tT d γ i k s₀ ρ c x) :
    ((entry ((run2 h γ i k s₀ ρ c).R x) 1).2.2.2 k, restrictField B ((run2 h γ i k s₀ ρ c).field x), T) ∈ S ↔
      Gd d.p (d.z i) (d.θ i) (γ x i k) (h x) T := by
  have hN : oN d (γ x) i (sg d γ i k s₀ x) = 0 := by unfold oN Request.origin; exact ite_eq_right hU
  have hE : T ≤ En d γ i k x := h3.le.trans (tT_le x)
  have hf : (run2 h γ i k s₀ ρ c).field x = h x := by
    show shift (h x) (-(((run2 h γ i k s₀ ρ c).origin x : ℤ) : ℝ) * d.p.r) = _
    rw [origin2, hN, Int.cast_zero, neg_zero, zero_mul, N25_2Pin.shift_zero]
  have hr : (entry ((run2 h γ i k s₀ ρ c).R x) 1).2.2.2 k = (γ x i k).absolute (tT d γ i k s₀ ρ c x) := by
    rw [R2_eq]
    show ((γ x i k).absolute (tT d γ i k s₀ ρ c x)).addIndex (-oN d (γ x) i (sg d γ i k s₀ x)) = _
    rw [hN, neg_zero, addIndex_zero']
  have hrr : Rr ((γ x i k).absolute (tT d γ i k s₀ ρ c x)) T := rr_level hx h3.le (tT_le x)
  have hsp : SamePast (γ x i k) ((γ x i k).absolute (tT d γ i k s₀ ρ c x)) (tT d γ i k s₀ ρ c x) := SamePast.absolute _ _
  have hin : ((γ x i k).absolute (tT d γ i k s₀ ρ c x)).η T + d.z i ∈ points B := by
    rw [← hsp.η (mem_Iic.2 h3.le)]
    exact hB (in_ball h1 hx hz h2 h3)
  have hr0 : Rr (γ x i k) T := by
    have : Rr ((γ x i k).absolute (Ray.endTime (around d.b.U (d.z i)) (γ x i) k)) T := rr_level (s := T) hx hE (le_refl _)
    rwa [show (γ x i k).absolute (Ray.endTime (around d.b.U (d.z i)) (γ x i) k) = γ x i k from
      N30_4FinOwP.stage_self hx k] at this
  rw [hf, hr, hS _ _ _ hrr hin, gd_field hrr hBU hin]
  exact (gd_past hr0 hrr ((hx.adm k).geometricTo_le (tT_le x)) h3 hsp (h x)).symm

/-- **The continuation at the last own cut, inside a ball.** -/
theorem gd_piece (hU : d.b.U ≠ ⊤) (hC : CapVersion d.p.q (capGraph d.p.q))
    {r : SurveyRun d m Ω} (hs : d.samples P r.h r.γ) (ha : Schedule.adapted d.b.U d.z P r.γ r.s .all) (i : Fin n) (k : ℕ)
    (s₀ : ℝ) (c : ℂ) (h01 : ρ < s) (h12 : s < t) :
    ∀ᵐ x ∂P, ∀ T, sg d r.γ i k s₀ x < T → T < tT d r.γ i k s₀ ρ c x →
      (∀ j, (r.s x j).label ≠ i → (r.s x j).seen d.b.U d.z (r.γ x) ⊆ points d.b.U \ Metric.closedBall c t) → r.current x i T →
      Gd d.p (d.z i) (d.θ i) (r.γ x i k) (r.h x) T := by
  have hz : d.z i ∈ points d.b.U := (hs.2.2.2.2.2.2.1 i).1
  have hOs : points (win (points d.b.U \ Metric.closedBall c t)) = points d.b.U \ Metric.closedBall c t :=
    points_win (d.b.U.isOpen.sdiff Metric.isClosed_closedBall)
  have hBs : points (win (points d.b.U ∩ Metric.ball c s)) = points d.b.U ∩ Metric.ball c s :=
    points_win (d.b.U.isOpen.inter Metric.isOpen_ball)
  set O := win (points d.b.U \ Metric.closedBall c t)
  set B := win (points d.b.U ∩ Metric.ball c s)
  have hOU : O ≤ d.b.U := by show points _ ⊆ points _; rw [hOs]; exact sdiff_subset
  have hBU : B ≤ d.b.U := by show points _ ⊆ points _; rw [hBs]; exact inter_subset_left
  choose A hA hAe using fun q : ℚ => known_iff.1 (cutAny d m (version hs.1 hs.2.1) P r hs ha i s₀ k O hOU q)
  obtain ⟨S, hS, hSe⟩ := exists_gd d.p hC.1 B (d.z i) (d.θ i)
  have hτ : Measurable (tq d.b.U i A) := measurable_tq hA
  let bad : Set (Reports n × Fld B × Fld O) := {p | tc 0 p.1 < tq d.b.U i A (p.1, p.2.2) ∧ tq d.b.U i A (p.1, p.2.2) < tc 1 p.1 ∧
    ((entry p.1 1).2.2.2 k, p.2.1, tq d.b.U i A (p.1, p.2.2)) ∈ Sᶜ}
  have hτ' : Measurable fun p : Reports n × Fld B × Fld O => tq d.b.U i A (p.1, p.2.2) :=
    hτ.comp (measurable_fst.prodMk measurable_snd.snd)
  have hbad : MeasurableSet bad := by
    refine (measurableSet_lt ((measurable_tc 0).comp measurable_fst) hτ').inter
      ((measurableSet_lt hτ' ((measurable_tc 1).comp measurable_fst)).inter ?_)
    have h1 : Measurable fun p : Reports n × Fld B × Fld O => ((entry p.1 1).2.2.2 k, p.2.1, tq d.b.U i A (p.1, p.2.2)) :=
      ((measurable_pi_apply k).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        ((measurable_entry 1).comp measurable_fst))))).prodMk (measurable_snd.fst.prodMk hτ')
    exact h1 hS.compl
  have key := far_field (i := i) (k := k) (s₀ := s₀) (ρ := ρ) (c := c) h01 h12 hBU hOU
    (by rw [hBs]; exact inter_subset_right.trans Metric.ball_subset_closedBall) (by rw [hBs])
    (by rw [hOs]; exact disjoint_left.2 fun w hw hw' => hw.2 (Metric.ball_subset_closedBall hw')) hbad hs (fun g hg => by
      have hT := own_gd d hU hC hs i
        (T := fun x => tq d.b.U i A ((run2 r.h r.γ i k s₀ ρ c).R x, g ((run1 r.h r.γ i k s₀).R x)))
        (hτ.comp_aemeasurable ((aem_R2 hs).prodMk (hg.comp_aemeasurable (aem_R1 hs))))
        (fun t => known_iff.2 (rd_tq hs hA hg t))
      filter_upwards [hT, ae_rays' hs] with x h1 hx
      rintro ⟨h2, h3, h4⟩
      dsimp only at h2 h3 h4
      rw [tc0] at h2
      rw [tc1] at h3
      exact h4 ((good_gd hU hBU h01 (by rw [hBs]) hSe (hx i) hz h2 h3).2 (h1 k (h3.trans_le (tT_le x)))))
  filter_upwards [key, ae_rays' hs, ae_all_iff.2 hAe] with x h1 hx h2 T h3 h4 h5 h6
  have h7 : tq d.b.U i A ((run2 r.h r.γ i k s₀ ρ c).R x, restrictField O ((run2 r.h r.γ i k s₀ ρ c).field x)) = T := by
    refine tq_eq (by rw [tc0]; exact h3) (by rw [tc1]; exact h4) fun q h8 h9 => ?_
    rw [tc0] at h8
    rw [tc1] at h9
    have h10 : (Request.report d.b.U d.z (r.γ x) [⟨i, .cut (sg d r.γ i k s₀ x), true⟩, ⟨i, .cut (max (q : ℝ) (sg d r.γ i k s₀ x)), true⟩]
        .all, restrictField O (shift (r.h x) (-(oN d (r.γ x) i (sg d r.γ i k s₀ x) : ℝ) * d.p.r))) =
        (Ph d.b.U i q ((run2 r.h r.γ i k s₀ ρ c).R x), restrictField O ((run2 r.h r.γ i k s₀ ρ c).field x)) := by
      rw [report_two, max_eq_left h8.le, ph_eq (hx i) h9.le]
      refine congrArg (Prod.mk _) (congrArg _ ?_)
      show _ = shift (r.h x) (-(((run2 r.h r.γ i k s₀ ρ c).origin x : ℤ) : ℝ) * d.p.r)
      rw [origin2]
    have h11 : (sg d r.γ i k s₀ x < q ∧ (∀ j, (r.s x j).label ≠ i → (r.s x j).seen d.b.U d.z (r.γ x) ⊆ points O) ∧
        ∀ j, (r.s x j).label = i → (r.s x j).atCut = .seed ∨ ∃ t < (q : ℝ), (r.s x j).atCut = .cut t) ↔
        (Request.report d.b.U d.z (r.γ x) [⟨i, .cut (sg d r.γ i k s₀ x), true⟩, ⟨i, .cut (max (q : ℝ) (sg d r.γ i k s₀ x)), true⟩]
        .all, restrictField O (shift (r.h x) (-(oN d (r.γ x) i (sg d r.γ i k s₀ x) : ℝ) * d.p.r))) ∈ A q := h2 q
    rw [h10] at h11
    rw [← h11]
    constructor
    · rintro ⟨-, -, h12⟩
      obtain ⟨j, hj, hjT⟩ := h6.2
      rcases h12 j hj with h13 | ⟨u, hu, h13⟩
      · rw [hjT] at h13; simp at h13
      · rw [hjT] at h13
        cases h13; exact hu
    · intro h12
      refine ⟨h8, fun j hj => by rw [hOs]; exact h5 j hj, fun j hj => ?_⟩
      rcases h6.1 j hj with h13 | ⟨u, hu, h13⟩
      · exact Or.inl h13
      · exact Or.inr ⟨u, hu.trans_lt h12, h13⟩
  have h8 : ((entry ((run2 r.h r.γ i k s₀ ρ c).R x) 1).2.2.2 k, restrictField B ((run2 r.h r.γ i k s₀ ρ c).field x), T) ∈ S := by
    by_contra h9
    refine h1 ⟨?_, ?_, ?_⟩
    · dsimp only; rw [h7, tc0]; exact h3
    · dsimp only; rw [h7, tc1]; exact h4
    · dsimp only; rw [h7]; exact h9
  exact (good_gd hU hBU h01 (by rw [hBs]) hSe (hx i) hz h3 h4).1 h8

/-- **The continuation at a current cut** whose tip is not in the closure of the other observed pieces. No request is assumed to
be compact. -/
theorem gd_far (hU : d.b.U ≠ ⊤) (hC : CapVersion d.p.q (capGraph d.p.q))
    {r : SurveyRun d m Ω} (hs : d.samples P r.h r.γ) (ha : Schedule.adapted d.b.U d.z P r.γ r.s .all) :
    ∀ᵐ x ∂P, ∀ i k T, T < Ray.endTime (around d.b.U (d.z i)) (r.γ x i) k → r.current x i T →
      r.position x i T ∉ closure (r.others x i) → Gd d.p (d.z i) (d.θ i) (r.γ x i k) (r.h x) T := by
  have key : ∀ᵐ x ∂P, ∀ (i : Fin n) (k : ℕ) (s₀ : ℚ) (N : ℕ) (ρ s t : ℚ), (ρ : ℝ) < s → (s : ℝ) < t →
      ∀ T, sg d r.γ i k s₀ x < T → T < tT d r.γ i k s₀ ρ (denseSeq ℂ N) x →
      (∀ j, (r.s x j).label ≠ i → (r.s x j).seen d.b.U d.z (r.γ x) ⊆ points d.b.U \ Metric.closedBall (denseSeq ℂ N) t) →
      r.current x i T → Gd d.p (d.z i) (d.θ i) (r.γ x i k) (r.h x) T := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun k => ae_all_iff.2 fun s₀ => ae_all_iff.2 fun N => ae_all_iff.2 fun ρ =>
      ae_all_iff.2 fun s => ae_all_iff.2 fun t => ae_all_iff.2 fun h01 => ae_all_iff.2 fun h12 => ?_
    exact gd_piece hU hC hs ha i k s₀ (denseSeq ℂ N) h01 h12
  filter_upwards [key, ae_rays' hs, ae_valid ha] with x h1 hx hv i k T hE hcur hT
  have hz : ∀ i, d.z i ∈ points d.b.U := fun i => (hs.2.2.2.2.2.2.1 i).1
  change T < En d r.γ i k x at hE
  have hG : r.γ x i k ∈ Good := ((hx i).adm k).good
  have hpos : r.position x i T = (r.γ x i k).η T + d.z i := by
    show (Ray.atClock _ _ T).η T + d.z i = _
    rw [clock_eq (hx i) hE.le]
    show (r.γ x i k).η (min T T) + _ = _
    rw [min_self]
  -- a small ball
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ hT
  obtain ⟨N, hc'⟩ := (denseRange_denseSeq ℂ).exists_dist_lt (r.position x i T) (ε := ε / 8) (by positivity)
  set c := denseSeq ℂ N
  have hc : dist c (r.position x i T) < ε / 8 := by rw [dist_comm]; exact hc'
  obtain ⟨ρ, h2, h3⟩ := exists_rat_btwn (show ε / 8 < ε / 4 by linarith)
  obtain ⟨s, h4, h5⟩ := exists_rat_btwn (show ε / 4 < 3 * ε / 8 by linarith)
  obtain ⟨t, h6, h7⟩ := exists_rat_btwn (show 3 * ε / 8 < ε / 2 by linarith)
  -- the first stop
  have hcn : Continuous fun v => ‖(r.γ x i k).η v + (d.z i - c)‖ := (hG.2.1.add continuous_const).norm
  have h8 : ‖(r.γ x i k).η T + (d.z i - c)‖ < ρ := by
    rw [← add_sub_assoc, ← hpos, ← dist_eq_norm, dist_comm]
    exact hc.trans h2
  obtain ⟨δ, hδ, h9⟩ := Metric.eventually_nhds_iff.1 (hcn.continuousAt.eventually (gt_mem_nhds h8))
  obtain ⟨s₀, h10, h11⟩ := exists_rat_btwn (show T - δ < T by linarith)
  have hsg : sg d r.γ i k s₀ x = s₀ := min_eq_left (h11.trans hE).le
  refine h1 i k s₀ N ρ s t (h3.trans h4) (h5.trans h6) T (by rw [hsg]; exact h11) ?_ (fun j hj w hw => ⟨?_, ?_⟩) hcur
  · refine lt_tx hG.2.1 (sg_le x) hE fun u hu => h9 ?_
    rw [hsg] at hu
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hu.1, hu.2]
  · exact seen_sub (hx _) (hz _) (hv j) hw
  · intro hw'
    have h12 : w ∈ closure (r.others x i) := subset_closure (mem_iUnion₂.2 ⟨j, hj, hw⟩)
    refine hb (Metric.mem_ball.2 ?_) h12
    calc dist w (r.position x i T) ≤ dist w c + dist c (r.position x i T) := dist_triangle _ _ _
      _ < ε := by linarith [Metric.mem_closedBall.1 hw']

end IGBlueprint.Lib.N37_2Fin
