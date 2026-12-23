import IGBlueprint.Lib.N65_4FinK2
import IGBlueprint.Lib.N65_4FinIDefs
import IGBlueprint.Lib.N65_4FinMe4
import IGBlueprint.Lib.N67_1FinGlu
import IGBlueprint.Lib.N56_9FinCode

/-!
# Node 65.4, `RideStep`: `LeaveStep`

`miss_real`: at the root words a fixed point of the line is almost surely not on the radial path (`free_at`, `reach_at`). `leaveStep`: a bank which runs along the line on a
time interval contains an interval of the line, so it contains a point of a dense countable list.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Open35_3)
open IGBlueprint.Lib.N51_1Fin.Tre (Av split_ae)
open IGBlueprint.Lib.N35_3 (wt cum_wt wt_cons)

local notation "I" => unitInterval
local notation "tB" => IGBlueprint.Lib.N36_2Fin.targetBranch
local notation "rT" => IGBlueprint.Lib.N33_1Rep.radialTarget
local notation "iT" => IGBlueprint.Lib.N33_1Rep.interiorTarget

variable {K : ℝ} {w : Word} {u : ℂ} {v : Sph}

/-! ### The root words stay two-ended -/

theorem cum_pair (l r : ℝ) {m : List (ℝ × ℝ)} (hm : ∀ p ∈ m, p.2 = 0) (s : Side) {x : ℝ} (hx : 0 ≤ x) :
    (⟨(0, l) :: m, [(0, r)]⟩ : Word).cum s x = s.select l r := by
  have h0 : ∀ m : List (ℝ × ℝ), (∀ p ∈ m, p.2 = 0) → wt m (fun y => |y| ≤ x) = 0 := fun m hm => by
    induction m with
    | nil => rfl
    | cons p m ih => rw [wt_cons, ih fun q hq => hm q (List.mem_cons_of_mem _ hq), hm p List.mem_cons_self]; simp
  rw [cum_wt]
  cases s
  · show wt ((0, l) :: m) _ = l
    rw [wt_cons, h0 m hm]; simp [hx]
  · show wt ((0, r) :: []) _ = r
    rw [wt_cons, h0 [] (by simp)]; simp [hx]

theorem sel_lt (hK : narrow K) (s t : Side) : s.select (t.select (K-6) 0) (t.select 0 (K-6)) < avoid K := by
  obtain ⟨h1, h2⟩ := hK
  unfold avoid
  cases s <;> cases t
  · show K - 6 < _; linarith
  · show (0 : ℝ) < _; linarith
  · show (0 : ℝ) < _; linarith
  · show K - 6 < _; linarith

theorem root_two (hK : narrow K) (s : Side) : (s.rootWord K).twoEnded K := by
  refine ⟨(N49_2Fin.word_ok hK).1.1, fun e r hr => ?_⟩
  have h : s.rootWord K = ⟨(0, s.select (K-6) 0) :: [], [(0, s.select 0 (K-6))]⟩ := by cases s <;> rfl
  rw [h, cum_pair _ _ (by simp) e hr]
  exact sel_lt hK e s

theorem pos_target (l r : ℝ) (hb : (⟨[(0, l)], [(0, r)]⟩ : Word).balance K = 0) {e : ℝ} (he : 0 < e) :
    (⟨[(0, l)], [(0, r)]⟩ : Word).positiveTarget K e = ⟨(0, l) :: [(-e, 0)], [(0, r)]⟩ := by
  unfold Word.positiveTarget
  rw [hb]
  simp [he, not_lt.2 he.le]

theorem root_retarget (hK : narrow K) (s : Side) {e : ℝ} (he : e ≠ 0) : ((s.rootWord K).retarget K e).twoEnded K := by
  obtain ⟨hb, h0⟩ := N49_2Fin.word_ok (s := s) hK
  refine ⟨N35_3.sums35 K _ hK.1 hb e he, fun σ r hr => ?_⟩
  have h : s.rootWord K = ⟨[(0, s.select (K-6) 0)], [(0, s.select 0 (K-6))]⟩ := by cases s <;> rfl
  have hsw : (s.rootWord K).swap = ⟨[(0, s.opp.select (K-6) 0)], [(0, s.opp.select 0 (K-6))]⟩ := by
    rw [h]; cases s <;> simp [Word.swap, Side.select, Side.opp]
  have h0' : (s.opp.rootWord K).balance K = 0 := (N49_2Fin.word_ok hK).2
  have h' : s.opp.rootWord K = ⟨[(0, s.opp.select (K-6) 0)], [(0, s.opp.select 0 (K-6))]⟩ := by cases s <;> rfl
  unfold Word.retarget
  by_cases hp : 0 < e
  · rw [h] at h0
    rw [ite_eq_left hp, h, pos_target _ _ h0 hp, cum_pair _ _ (by simp) σ hr]
    exact sel_lt hK σ s
  · have hn : 0 < -e := neg_pos.2 (lt_of_le_of_ne (not_lt.1 hp) he)
    rw [h'] at h0'
    rw [ite_eq_right hp, N5_4.cum_swap, hsw, pos_target _ _ h0' hn, cum_pair _ _ (by simp) σ.opp hr]
    exact sel_lt hK σ.opp s.opp

/-! ### The fixed point -/

theorem targetMap_pole (x : ℝ) : targetMap x pole = realPt x := rfl

/-- **The branch to a real point separates each interior point from its target** before its end. -/
theorem real_cut (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) {x : ℝ} (hx : x ≠ 0) (hw' : (w.retarget K x).twoEnded K) :
    ∀ᵐ g ∂w.field K, N36_2Fin.Ends (tB K w (realPt x) g) (realPt x) ∧
      ∀ u ∈ H, ∃ ρ ∈ Ico (0:ℝ) 1, ¬ Av (realPt x) (pt u) ((tB K w (realPt x) g).part 0 ρ) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have h0 : pt (x : ℂ) ≠ pt 0 := fun h => hx (by exact_mod_cast OnePoint.coe_injective h)
  have hh : pt (x : ℂ) ∉ half := (N4_5B.realPt_mem_frontier x).2
  have hp : pt (x : ℂ) ≠ pole := OnePoint.coe_ne_infty _
  have hm := N33_1FinBd.mob_target hx
  have hT : (N60_1Fin.targetHomeo hx : Sph → Sph) '' half = half := hm.half.image_eq
  have h2 := pole_cut h35 hK hw'
  rw [← N49_3Fin.target_law hK0 hw.1.1 hx] at h2
  filter_upwards [ae_of_ae_map (N33_1FinBd.measurable_targetField hx).aemeasurable h2] with g ⟨g1, g2⟩
  have e : tB K w (realPt x) g = (graphPath K (w.retarget K x) (targetField K x g)).map (targetMap x) := by
    show tB K w (pt (x : ℂ)) g = _
    unfold N36_2Fin.targetBranch
    rw [ite_eq_right h0, ite_eq_right hp, ite_eq_right hh]
    rfl
  rw [e]
  refine ⟨targetMap_pole x ▸ g1.map hm.cont (N51_1Fin.Tre.targetMap_inj hx), fun u hu => ?_⟩
  obtain ⟨p, hp1, hp2⟩ := (hT.symm ▸ (⟨u, hu, rfl⟩ : pt u ∈ half) : pt u ∈ (N60_1Fin.targetHomeo hx : Sph → Sph) '' half)
  obtain ⟨y, hy, rfl⟩ := hp1
  obtain ⟨ρ, hρ, h3⟩ := g2 y hy
  have h4 := cut_map (N60_1Fin.targetHomeo hx) hT g1 hρ h3
  rw [hp2] at h4
  exact h4

/-- **A fixed point of the line is not on the radial path.** -/
theorem miss_real (h35 : Open35_3) (hK : narrow K) (s : Side) (hu : u ∈ H) (hv : v ∈ frontier half) (h0 : v ≠ pt 0) :
    ∀ᵐ g ∂(s.rootWord K).field K, v ∉ (iT K (s.rootWord K) u g).trace := by
  have hb := (N49_2Fin.word_ok (s := s) hK).1
  have hvu : v ≠ pt u := fun e => (N60_1Fin.half_open.frontier_eq ▸ hv : v ∈ closure half \ half).2 (e ▸ ⟨u, hu, rfl⟩)
  have h1 : ∀ᵐ g ∂(s.rootWord K).field K, N36_2Fin.Ends (tB K (s.rootWord K) v g) v ∧
      ∃ ρ ∈ Ico (0:ℝ) 1, ¬ Av v (pt u) ((tB K (s.rootWord K) v g).part 0 ρ) := by
    rcases N17_2Far.frontier_half_cases hv with rfl | ⟨x, rfl⟩
    · filter_upwards [pole_cut h35 hK (root_two hK s)] with g g1
      have ep : tB K (s.rootWord K) pole g = graphPath K (s.rootWord K) g := by
        unfold N36_2Fin.targetBranch; rw [ite_eq_right h0, ite_eq_left rfl]
      rw [ep]; exact ⟨g1.1, g1.2 u hu⟩
    · have hx : x ≠ 0 := fun h => h0 (by rw [h]; simp)
      filter_upwards [real_cut h35 hK hb hx (root_retarget hK s hx)] with g g1 using ⟨g1.1, g1.2 u hu⟩
  filter_upwards [h1, N60_2Fin.pathStep (N51_1Fin.diskLaw h35) K _ hK hb u hu,
    split_ae h35 hK hb (frontier_subset_closure hv) (subset_closure ⟨u, hu, rfl⟩) hvu] with g ⟨g1, g1'⟩ ⟨g2, g3⟩ g4 hp
  have h2 := free_at g1 hu g1'
  rw [g4, N49_5Fin.target_int hu g] at h2
  exact h2 (reach_at g2.whole hu hvu hp)

/-! ### The bank -/

/-- **`LeaveStep`.** -/
theorem leaveStep (hi : N66_3Fin.Inp) : LeaveStep := by
  intro K hK s'
  obtain ⟨e, he⟩ := N51_3Fin.exists_good
  have hI : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  have hb := (N49_2Fin.word_ok (s := s') hK).1
  have hmiss : ∀ᵐ g ∂(s'.rootWord K).field K, ∀ v ∈ range e, v ≠ pt 0 → v ∉ (iT K (s'.rootWord K) Complex.I g).trace :=
    (ae_ball_iff (countable_range e)).2 fun v hv => by
      by_cases h : v = pt 0
      · exact ae_of_all _ fun _ h' => absurd h h'
      · filter_upwards [miss_real hi.h35 hK s' hI (he.1 hv) h] with g hg _ using hg
  filter_upwards [hmiss, facts_ae hi hK hb hI] with g hg ⟨hF, _⟩ s a b ha hab hb1
  by_contra hn
  push Not at hn
  set d := fusedAt K (s'.rootWord K) g Complex.I with hd
  obtain ⟨j1, j2, j3, j4, j5⟩ := joined_bank hF.pos hF.glue hF.rooted s
  obtain ⟨p1, p2, p3⟩ := endStep d hF.pos hF.glue hF.rooted s
  have hlift : (N65_3Fin.liftX d).liftsFrom d.u (Fusion.r d).path := hF.glue.2.2.2.2.2.1
  set J := parentArm d s with hJ
  have hL : 0 < N1_1.Lc J := N1_1.Lc_pos_of_ne fun h =>
    OnePoint.coe_ne_infty _ (p1.symm.trans ((show J.start = J.finish from h).trans p2))
  -- the points of the bank are on the path
  have hon : ∀ t ∈ I, exchange (J.run t) ∈ (iT K (s'.rootWord K) Complex.I g).trace := fun t ht => by
    have h1 : J.run t ∈ coverOut d.u '' (joined d s).trace := by
      rw [← (N7_4Fin.map_facts' (out_joined hF.pos hF.glue hF.rooted s)).2.2]; exact ⟨t, ht, rfl⟩
    obtain ⟨y, hy, h2⟩ := h1
    have h3 : exchange (J.run t) = diskToHalf Complex.I (coverDisk Complex.I y) := by
      rw [← h2]; exact N3_2.exchange_exchange _
    have h4 : coverDisk d.u y ∈ (Fusion.r d).path.trace := by
      rw [← hlift.2.2.2.2.2, (N7_4Fin.map_facts' hlift.2.2.2.2.1).2.2]; exact ⟨y, j5 hy, rfl⟩
    rw [h3]
    show _ ∈ ((rT K (s'.rootWord K) Complex.I g).path.map (diskToHalf Complex.I)).trace
    rw [(N7_4Fin.map_facts' (N59_2Fin.continuous_diskToHalf Complex.I hI).continuousOn).2.2]
    exact ⟨_, h4, rfl⟩
  have hfr : ∀ t ∈ Ioo a b, J.run t ∈ frontier half := fun t ht => by
    rw [N60_1Fin.half_open.frontier_eq]
    exact ⟨p3 ⟨t, ⟨ha.trans ht.1.le, ht.2.le.trans hb1⟩, rfl⟩, hn t ht⟩
  set G : ℝ → Sph := fun t => exchange (J.run t) with hG
  have hGc : Continuous G := N17_2Rev.continuous_exchange.comp (N17_2Window.continuous_run J)
  have hGf : ∀ t ∈ Ioo a b, G t ∈ frontier half := fun t ht => N56_9Fin.exch_front.1 (hfr t ht)
  have hmove : ∀ a' b', a ≤ a' → a' < b' → b' ≤ b → ∃ t₁ ∈ Icc a' b', ∃ t₂ ∈ Icc a' b', G t₁ ≠ G t₂ := fun a' b' h1 h2 h3 => by
    have h4 := N67_1Fin.not_flat hL (ha.trans h1) h2 (h3.trans hb1)
    unfold Curve.Nontrivial at h4
    rw [N47_3Fin.trace_part J (ha.trans h1) h2.le (h3.trans hb1)] at h4
    obtain ⟨_, ⟨t₁, m1, rfl⟩, _, ⟨t₂, m2, rfl⟩, h5⟩ := h4
    exact ⟨t₁, m1, t₂, m2, fun h => h5 (by rw [← N3_2.exchange_exchange (J.run t₁), ← N3_2.exchange_exchange (J.run t₂)]; exact congrArg exchange h)⟩
  -- a time interval on which the path is not at infinity
  obtain ⟨t₀, ht₀, h0⟩ : ∃ t₀ ∈ Ioo a b, G t₀ ≠ pole := by
    obtain ⟨t₁, m1, t₂, m2, h1⟩ := hmove ((2*a+b)/3) ((a+2*b)/3) (by linarith) (by linarith) (by linarith)
    by_contra h
    push Not at h
    exact h1 ((h t₁ ⟨by linarith [m1.1], by linarith [m1.2]⟩).trans (h t₂ ⟨by linarith [m2.1], by linarith [m2.2]⟩).symm)
  have hO : IsOpen (Ioo a b ∩ G ⁻¹' {pole}ᶜ) := isOpen_Ioo.inter (isOpen_compl_singleton.preimage hGc)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO t₀ ⟨ht₀, h0⟩
  have hin : ∀ t ∈ Icc (t₀ - ε/2) (t₀ + ε/2), t ∈ Ioo a b ∧ G t ≠ pole := fun t ht => by
    have := hball (show t ∈ Metric.ball t₀ ε by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    exact ⟨this.1, this.2⟩
  have hl := hin (t₀ - ε/2) ⟨le_rfl, by linarith⟩
  have hr := hin (t₀ + ε/2) ⟨by linarith, le_rfl⟩
  obtain ⟨t₁, m1, t₂, m2, h1⟩ := hmove (t₀ - ε/2) (t₀ + ε/2) hl.1.1.le (by linarith) hr.1.2.le
  set V : ℝ → ℝ := fun t => (value (G t)).re with hV
  have hVG : ∀ t ∈ Icc (t₀ - ε/2) (t₀ + ε/2), G t = realPt (V t) := fun t ht => by
    rcases N17_2Far.frontier_half_cases (hGf t (hin t ht).1) with h | ⟨x, h⟩
    · exact absurd h (hin t ht).2
    · show G t = realPt (value (G t)).re
      rw [h]; rfl
  have hVc : ContinuousOn V (Icc (t₀ - ε/2) (t₀ + ε/2)) := fun t ht =>
    (Complex.continuous_re.continuousAt.comp ((WindSwap.continuousAt_value (hin t ht).2).comp hGc.continuousAt)).continuousWithinAt
  have hne : V t₁ ≠ V t₂ := fun h => h1 (by rw [hVG t₁ m1, hVG t₂ m2, h])
  have hint : uIcc (V t₁) (V t₂) ⊆ V '' uIcc t₁ t₂ := intermediate_value_uIcc (hVc.mono (uIcc_subset_Icc m1 m2))
  have hsub : uIcc t₁ t₂ ⊆ Icc (t₀ - ε/2) (t₀ + ε/2) := uIcc_subset_Icc m1 m2
  -- a point of the list
  have hU : IsOpen (pt '' {z : ℂ | z.re ∈ Ioo (min (V t₁) (V t₂)) (max (V t₁) (V t₂)) ∧ z ≠ 0}) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ ((isOpen_Ioo.preimage Complex.continuous_re).inter isOpen_ne)
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ Ioo (min (V t₁) (V t₂)) (max (V t₁) (V t₂)), x ≠ 0 := by
    obtain ⟨x, h1, h2⟩ := (Ioo_infinite (min_lt_max.2 hne)).exists_notMem_finite (finite_singleton (0:ℝ))
    exact ⟨x, h1, h2⟩
  obtain ⟨_, ⟨z, ⟨hz, hz0⟩, rfl⟩, h3⟩ := mem_closure_iff.1 (he.2.2 (N17_2Far.pt_real_mem x)) _ hU
    ⟨x, ⟨by show ((x : ℝ) : ℂ).re ∈ _; rwa [Complex.ofReal_re], fun h => hx0 (by exact_mod_cast h)⟩, rfl⟩
  rcases N17_2Far.frontier_half_cases (he.1 h3) with h4 | ⟨y, h4⟩
  · exact OnePoint.coe_ne_infty z h4
  have h5 : z = y := OnePoint.coe_injective h4
  rw [h5, Complex.ofReal_re] at hz
  obtain ⟨t, ht, h6⟩ := hint ⟨hz.1.le, hz.2.le⟩
  have ht' := hsub ht
  refine hg _ h3 (fun h => hz0 (OnePoint.coe_injective h)) ?_
  rw [h4, ← h6, show pt ((V t : ℝ) : ℂ) = G t from (hVG t ht').symm]
  exact hon t ⟨ha.trans (hin t ht').1.1.le, (hin t ht').1.2.le.trans hb1⟩

end IGBlueprint.Lib.N65_4Fin
