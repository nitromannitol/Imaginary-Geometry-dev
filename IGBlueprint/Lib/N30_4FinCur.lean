import IGBlueprint.Lib.N30_4FinCurTop

/-!
# Node 30.4: the continuation at the current cuts from `OwnStops` and `StartsMeas`

`starts_far`: for every adapted schedule, also with complete rays, a ray goes on as the cap graph of the field at its last cut if
its tip is not in the closure of the other observed pieces. `currentStarts_of`: `CurrentStarts`; there the requests are compact, so
that the other observed pieces are closed. This is the only place at which compactness is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_4FinCur
open IGBlueprint N22_1Fin N25_1Fin N30_2Rec N30_2Meas N30_3Fin N30_3FinAdv N30_3FinTd N30_4Fin N30_4FinJoi N30_2FinA1

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω}

/-- **The continuation at a current cut** whose tip is not in the closure of the other observed pieces. No request is assumed to
be compact. -/
theorem starts_far (hSM : StartsMeas d.p) (hO : OwnStops d) (hC : CapVersion d.p.q (capGraph d.p.q)) (ho : d.ordinary)
    {r : SurveyRun d m Ω} (hs : d.samples P r.h r.γ) (ha : Schedule.adapted d.b.U d.z P r.γ r.s .all) :
    ∀ᵐ x ∂P, ∀ i T, Ray.live (around d.b.U (d.z i)) (r.γ x i) T → r.current x i T →
      r.position x i T ∉ closure (r.others x i) → Starts d.p d.b.U (d.z i) (d.θ i) (r.γ x i) (r.h x) T := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ae_of_all _ fun x i => i.elim0
  have : NeZero n := ⟨hn.ne'⟩
  have key : ∀ᵐ x ∂P, ∀ (i : Fin n) (k : ℕ) (s₀ : ℚ) (N : ℕ) (ρ s t : ℚ), (ρ : ℝ) < s → (s : ℝ) < t →
      ∀ T, sg d r.γ i k s₀ x < T → T < tT d r.γ i k s₀ ρ (denseSeq ℂ N) x →
      (∀ j, (r.s x j).label ≠ i → (r.s x j).seen d.b.U d.z (r.γ x) ⊆ points d.b.U \ Metric.closedBall (denseSeq ℂ N) t) →
      r.current x i T → Starts d.p d.b.U (d.z i) (d.θ i) (r.γ x i) (r.h x) T := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun k => ae_all_iff.2 fun s₀ => ae_all_iff.2 fun N => ae_all_iff.2 fun ρ =>
      ae_all_iff.2 fun s => ae_all_iff.2 fun t => ae_all_iff.2 fun h01 => ae_all_iff.2 fun h12 => ?_
    exact starts_piece hSM hO hC ho hs ha i k s₀ (denseSeq ℂ N) h01 h12
  filter_upwards [key, ae_rays' hs, ae_valid ha] with x h1 hx hv i T hl hcur hT
  have hz : ∀ i, d.z i ∈ points d.b.U := fun i => (hs.2.2.2.2.2.2.1 i).1
  -- a level after `T`
  obtain ⟨k', hk'⟩ := hl
  have hE : T < En d r.γ i (k' + 1) x := hk'.trans_lt (N30_4FinCut.endTime_lt (hx i) k')
  set k := k' + 1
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

/-- **`CurrentStarts` from `OwnStops` and `StartsMeas`.** -/
theorem currentStarts_of (hSM : StartsMeas d.p) (hO : OwnStops d) : CurrentStarts d m := by
  intro hC ho Ω _ P r hF
  filter_upwards [starts_far hSM hO hC ho hF.1 hF.2.1, ae_reg hF] with x h1 h2 i s h3 h4
  refine h1 i s h3.1 h4 ?_
  rw [(h2.closed_others i).closure_eq]
  exact h3.2.2 s le_rfl h3.2.1

end IGBlueprint.Lib.N30_4FinCur
