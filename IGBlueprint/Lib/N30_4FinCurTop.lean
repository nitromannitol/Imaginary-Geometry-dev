import IGBlueprint.Lib.N30_4FinCurTq
import IGBlueprint.Lib.N30_4FinCutAsm
import IGBlueprint.Lib.N30_4FinIniTurn

/-!
# Node 30.4: the continuation at the last own cut

`starts_piece`: the last cut of the ray `i` lies between its two stops, and the other observed pieces do not meet the closed ball.
Then the ray goes on as the cap graph of the field. The last cut is an own optional time once the field far from the ball is
replaced by a function of the ray up to the first stop.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_4FinCur
open IGBlueprint N22_1Fin N25_1Fin N30_2Rec N30_2Meas N30_3Fin N30_3FinAdv N30_3FinTd N30_4Fin N30_4FinJoi N30_2FinA1

theorem points_win {S : Set ℂ} (hS : IsOpen S) : points (win S) = S := hS.interior_eq

theorem clock_eq {p : Seed} {V : Window} {g : Ray} (hg : Rg p V g) {k : ℕ} {t : ℝ} (ht : t ≤ Ray.endTime V g k) :
    Ray.atClock V g t = (g k).absolute t :=
  hg.level_absolute (Nat.sInf_le ht) (Rg.clock_le ⟨k, ht⟩)

variable {n m : ℕ} [NeZero n] {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {h : Ω → Fld d.b.U}
  {γ : Ω → Fin n → Ray} {i : Fin n} {k : ℕ} {s₀ ρ s t : ℝ} {c : ℂ}

omit [NeZero n] [MeasurableSpace Ω] in
/-- Between the stops the ray is in the ball and in the window. -/
theorem in_ball (h1 : ρ < s) {x : Ω} (hx : Rg d.p (around d.b.U (d.z i)) (γ x i)) (hz : d.z i ∈ points d.b.U) {T : ℝ}
    (h2 : sg d γ i k s₀ x < T) (h3 : T < tT d γ i k s₀ ρ c x) :
    (γ x i k).η T + d.z i ∈ points d.b.U ∩ Metric.ball c s := by
  have hE : T ≤ En d γ i k x := h3.le.trans (tT_le x)
  constructor
  · refine sn_sub hx hz ⟨k, hE⟩ ?_
    rw [sn_level hx hE]
    exact ⟨_, mem_insert_of_mem _ ⟨T, self_mem_Iic, rfl⟩, rfl⟩
  · have := (tx_before h2.le h3).1
    rw [mem_ball_iff_norm, add_sub_assoc]
    exact this.trans h1

omit [MeasurableSpace Ω] in
/-- The good set of `StartsMeas`, on the record of the two stops. -/
theorem good_iff (hp : d.p.good) (h1 : ρ < s) {B : Window} (hB : points d.b.U ∩ Metric.ball c s ⊆ points B)
    {S : Set (PlaneRay × Fld B × ℝ)}
    (hS : ∀ γ h, N25_1Fin.Rg d.p (around d.b.U (d.z i)) γ → ∀ (k : ℕ) (t T : ℝ), t < T →
      T ≤ Ray.endTime (around d.b.U (d.z i)) γ k → (Ray.atClock (around d.b.U (d.z i)) γ t).η t + d.z i ∈ points B →
      (((γ k).absolute T, restrictField B h, t) ∈ S ↔ Starts d.p d.b.U (d.z i) (d.θ i) γ h t))
    {x : Ω} (hx : Rg d.p (around d.b.U (d.z i)) (γ x i)) (hz : d.z i ∈ points d.b.U) {T : ℝ}
    (h2 : sg d γ i k s₀ x < T) (h3 : T < tT d γ i k s₀ ρ c x) :
    ((entry ((run2 h γ i k s₀ ρ c).R x) 1).2.2.2 k, restrictField B ((run2 h γ i k s₀ ρ c).field x), T) ∈ S ↔
      Starts d.p d.b.U (d.z i) (d.θ i) (γ x i) (h x) T := by
  set N : ℤ := oN d (γ x) i (sg d γ i k s₀ x)
  have hE : T ≤ En d γ i k x := h3.le.trans (tT_le x)
  have hx' : Rg d.p (around d.b.U (d.z i)) (Ray.addIndex (γ x i) (-N)) := hx.addIndex _
  have hf : (run2 h γ i k s₀ ρ c).field x = shift (h x) (((-N : ℤ) : ℝ) * d.p.r) := by
    show shift (h x) (-(((run2 h γ i k s₀ ρ c).origin x : ℤ) : ℝ) * d.p.r) = _
    rw [origin2, Int.cast_neg]
  have hr : (entry ((run2 h γ i k s₀ ρ c).R x) 1).2.2.2 k = (Ray.addIndex (γ x i) (-N) k).absolute (tT d γ i k s₀ ρ c x) := by
    rw [R2_eq]; rfl
  rw [hf, hr, hS _ _ hx' k T _ h3 (tT_le x) ?_]
  · exact starts_turn hp (disk_of_rg hx ⟨k, hE⟩) _
  · rw [clock_eq hx' (k := k) hE]
    show (γ x i k).η (min T T) + d.z i ∈ points B
    rw [min_self]
    exact hB (in_ball h1 hx hz h2 h3)

/-- **The continuation at the last own cut, inside a ball.** -/
theorem starts_piece (hSM : StartsMeas d.p) (hO : OwnStops d) (hC : CapVersion d.p.q (capGraph d.p.q)) (ho : d.ordinary)
    {r : SurveyRun d m Ω} (hs : d.samples P r.h r.γ) (ha : Schedule.adapted d.b.U d.z P r.γ r.s .all) (i : Fin n) (k : ℕ)
    (s₀ : ℝ) (c : ℂ) (h01 : ρ < s) (h12 : s < t) :
    ∀ᵐ x ∂P, ∀ T, sg d r.γ i k s₀ x < T → T < tT d r.γ i k s₀ ρ c x →
      (∀ j, (r.s x j).label ≠ i → (r.s x j).seen d.b.U d.z (r.γ x) ⊆ points d.b.U \ Metric.closedBall c t) → r.current x i T →
      Starts d.p d.b.U (d.z i) (d.θ i) (r.γ x i) (r.h x) T := by
  have hz : d.z i ∈ points d.b.U := (hs.2.2.2.2.2.2.1 i).1
  have hOs : points (win (points d.b.U \ Metric.closedBall c t)) = points d.b.U \ Metric.closedBall c t :=
    points_win (d.b.U.isOpen.sdiff Metric.isClosed_closedBall)
  have hBs : points (win (points d.b.U ∩ Metric.ball c s)) = points d.b.U ∩ Metric.ball c s :=
    points_win (d.b.U.isOpen.inter Metric.isOpen_ball)
  set O := win (points d.b.U \ Metric.closedBall c t)
  set B := win (points d.b.U ∩ Metric.ball c s)
  have hOU : O ≤ d.b.U := by show points _ ⊆ points _; rw [hOs]; exact sdiff_subset
  have hBU : B ≤ d.b.U := by show points _ ⊆ points _; rw [hBs]; exact inter_subset_left
  choose A hA hAe using fun q : ℚ => known_iff.1 (cutRead d m ho P r hs ha i s₀ k O hOU q)
  obtain ⟨S, hS, hSe⟩ := hSM hC hs.1 d.b.U B (d.z i) (d.θ i) hBU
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
      have hT := hO hC ho P r.h r.γ hs i
        (fun x => tq d.b.U i A ((run2 r.h r.γ i k s₀ ρ c).R x, g ((run1 r.h r.γ i k s₀).R x)))
        (hτ.comp_aemeasurable ((aem_R2 hs).prodMk (hg.comp_aemeasurable (aem_R1 hs))))
        (fun t => known_iff.2 (rd_tq hs hA hg t))
      filter_upwards [hT, ae_rays' hs] with x h1 hx
      rintro ⟨h2, h3, h4⟩
      dsimp only at h2 h3 h4
      rw [tc0] at h2
      rw [tc1] at h3
      exact h4 ((good_iff hs.1 h01 (by rw [hBs]) hSe (hx i) hz h2 h3).2 (h1 ⟨k, h3.le.trans (tT_le x)⟩)))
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
  exact (good_iff hs.1 h01 (by rw [hBs]) hSe (hx i) hz h3 h4).1 h8

end IGBlueprint.Lib.N30_4FinCur
