import IGBlueprint.Lib.N72_6FinWlkLeg

/-!
# Node 72.6, `WalkStep`: the stages cover the walk

`line_of`: a line stage runs on the real line. `cover`: a property which holds in the interior of each stage off countably many times holds at all but countably many times.
`old_end`: a stage which begins before the end of the first `n` turns ends before it; later stages use later turns.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N59_1Fin (LaunchE Tested)
open IGBlueprint.Lib.N62_8Fin (Sample StageGood)

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {h : HField} {C S₀ : Set Sample} {E : Set (Word × (Stage × HField))} {R : Curve} {n : ℕ} {T T' : ℝ} {i : BoundaryTurn}

/-- The facts on the piece of a line stage which has a length. -/
theorem line_facts (a : Outward) (h0 : 0 < wtime a k i) {Q : Curve}
    (hQ : (wtime a k i < ⊤ ∧ Q = linePiece 0 (wend a k i)) ∨ (wtime a k i = ⊤ ∧ Q = alongRay (wside a k i))) :
    Q.trace ⊆ closure half ∧ Q.start = realPt 0 ∧ Q.Simple ∧ ∀ p ∈ Q.trace, p = pole ∨ ∃ x, p = realPt x ∧ 0 ≤ (wside a k i).sign * x ∧
      ∀ z ∈ (a.state.turn k i.θ).sites (wside a k i), z ∈ (wside a k i).ray → (wside a k i).sign * x ≤ (wside a k i).sign * z := by
  rcases hQ with ⟨ht, rfl⟩ | ⟨ht, rfl⟩
  · have h1 : 0 ≤ (wside a k i).sign * wend a k i := wend_nonneg
    have h5 : wend a k i ∈ (wside a k i).ray := lt_of_le_of_ne h1 fun e => by
      unfold wend at e
      rw [← mul_assoc, N7_3Fin.sign_sq, one_mul] at e
      exact (ENNReal.toReal_pos h0.ne' ht.ne).ne e
    obtain ⟨h2, h3⟩ := N59_1Fin.line_simple (N7_2Fin.ray_ne h5).symm
    have h4 : ∀ p ∈ (linePiece 0 (wend a k i)).trace, ∃ x, p = realPt x ∧ 0 ≤ (wside a k i).sign * x ∧
        (wside a k i).sign * x ≤ (wside a k i).sign * wend a k i := fun p hp => by
      rw [linePiece_trace h1] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      exact ⟨x, rfl, hx.1, hx.2⟩
    refine ⟨fun p hp => ?_, h3, h2, fun p hp => Or.inr ?_⟩
    · obtain ⟨x, rfl, -⟩ := h4 p hp; exact N7_3Fin.realPt_mem x
    · obtain ⟨x, h5, h6, h7⟩ := h4 p hp
      exact ⟨x, h5, h6, fun z hz hz' => h7.trans (wend_free hz hz')⟩
  · have h4 : ∀ p ∈ (alongRay (wside a k i)).trace, p = pole ∨ ∃ x, p = realPt x ∧ 0 ≤ (wside a k i).sign * x := fun p hp => by
      rw [N7_3Fin.alongRay_trace] at hp
      rcases hp with hp | ⟨x, hx, rfl⟩
      · exact Or.inl hp
      · exact Or.inr ⟨x, rfl, hx⟩
    refine ⟨fun p hp => ?_, (N14_1.alongRay_start _).trans rfl, N7_3Fin.alongRay_simple _, fun p hp => ?_⟩
    · rcases h4 p hp with rfl | ⟨x, rfl, -⟩
      · exact N1_1.pole_mem_closure_half
      · exact N7_3Fin.realPt_mem x
    · refine (h4 p hp).imp id fun ⟨x, h5, h6⟩ => ⟨x, h5, h6, fun z hz hz' => ?_⟩
      exact absurd ((wtime_le hz hz').trans_lt ENNReal.ofReal_lt_top) (by rw [ht]; exact lt_irrefl _)

/-- **A line stage runs on the real line.** -/
theorem line_of (hk : flowing k) (P : Path k b u h) (hR : R.Simple) (hd : ¬ (stg k b u h n).ended u) (hi : u[(stg k b u h n).index]? = some i)
    (hr : ¬ (stg k b u h n).state.runs k i.θ) (h0 : 0 ≤ T') (h1 : T' ≤ 1) (hT : (stg k b u h (n + 1)).state.past = R.part 0 T') :
    (stg k b u h n).state.past = R.part 0 T' ∨ ∃ T ∈ Ico 0 T', (stg k b u h n).state.past = R.part 0 T ∧ ∀ t ∈ Ioo T T', R.run t ∈ range realPt := by
  set c := stg k b u h n with hc
  have hdone : c.state.done = false := (exists_turn hd).1
  have hiu : i ∈ u := List.mem_of_getElem? hi
  have hfit := ((P.st n).live hdone).1
  change Fit k b u c.state.chart c.state.past c.state.w c.state.last at hfit
  have hg := hfit.geo
  have hst : stg k b u h (n + 1) = c.goAlong k i := by rw [show stg k b u h (n + 1) = c.step k u from atStage_succ n, step_walk hd hi hr]
  have hdead : (c.state.turn k i.θ).cum (wside c k i) 0 ≤ -2 := wside_dead (turnW_ordered hfit.ord _) fun h' => hr ⟨hdone, h'⟩
  rcases (bot_le : (0 : ℝ≥0∞) ≤ wtime c k i).eq_or_lt with e | e
  · left
    have e' : wtime c k i = 0 := e.symm
    have hw : wend c k i = 0 := by unfold wend; rw [e', ENNReal.toReal_zero, mul_zero]
    have hP : (stg k b u h (n + 1)).state.past = c.state.past.join ((linePiece 0 (wend c k i)).map c.state.chart) := by
      rw [hst, walk_fin (by rw [e']; exact ENNReal.zero_lt_top)]
    have hl : linePiece 0 0 = Curve.const (pt 0) := N17_2Chart.ofFun_congr fun v => by simp only [sub_self, mul_zero, add_zero]; rfl
    rw [← hT, hP, hw, hl, const_map, hg.tip, join_const]
  right
  obtain ⟨Q, hQ, hP⟩ : ∃ Q : Curve, ((wtime c k i < ⊤ ∧ Q = linePiece 0 (wend c k i)) ∨ (wtime c k i = ⊤ ∧ Q = alongRay (wside c k i))) ∧
      (stg k b u h (n + 1)).state.past = c.state.past.join (Q.map c.state.chart) := by
    rcases lt_or_eq_of_le (le_top : wtime c k i ≤ ⊤) with ht | ht
    · exact ⟨_, Or.inl ⟨ht, rfl⟩, by rw [hst, walk_fin ht]⟩
    · exact ⟨_, Or.inr ⟨ht, rfl⟩, by rw [hst, walk_top ht]⟩
  obtain ⟨l1, l2, l3, l4⟩ := line_facts c e hQ
  have hexp : ∀ x, x ≠ 0 → realPt x ∈ Q.trace → x ∈ (wside c k i).ray ∧ c.state.chart (realPt x) ∉ c.state.past.trace := fun x hx hm => by
    rcases l4 _ hm with h2 | ⟨x', h2, h3, h4⟩
    · exact absurd h2 (N42_1Fin.realPt_ne_pole x)
    · obtain rfl := N7_3Fin.realPt_inj h2
      have hx' : x ∈ (wside c k i).ray := lt_of_le_of_ne h3 fun e => hx ((mul_eq_zero.1 e.symm).resolve_left (N7_3Fin.sign_ne _))
      exact ⟨hx', hfit.exp_walk hk.1 hiu hdead hx' h4⟩
  obtain ⟨T, hT0, hT1, hT2, hinj⟩ := cut_at P hR hdone h0 h1 hT hP l1 l2 l3 fun σ x hx hm => (hexp x (N7_2Fin.ray_ne hx) hm).2
  refine ⟨T, hT0, hT1, fun t ht => ?_⟩
  have h3 : R.run t ∈ (Q.map c.state.chart).trace := by
    rw [hT2, N47_3Fin.trace_part R hT0.1 hT0.2.le h1]; exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
  rw [(N7_3Fin.map_facts l1 hg.cont).2.2] at h3
  obtain ⟨p, hp, h4⟩ := h3
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hT0.1.trans ht.1.le, ht.2.le.trans h1⟩
  rcases l4 p hp with rfl | ⟨x, rfl, -, -⟩
  · exfalso
    -- the pole is the end
    have h5 : pole = Q.finish := by
      rcases hQ with ⟨h6, rfl⟩ | ⟨-, rfl⟩
      · rw [linePiece_trace wend_nonneg] at hp
        obtain ⟨x, -, hx⟩ := hp
        exact absurd hx (N42_1Fin.realPt_ne_pole x)
      · exact (N14_1.alongRay_finish _).symm
    have h6 : R.run T' = c.state.chart pole := by
      rw [h5, ← (N7_3Fin.map_facts l1 hg.cont).2.1, hT2]; exact (N47_3Fin.run_part_one ..).symm
    exact ht.2.ne (hR htI ⟨h0, h1⟩ (h4.symm.trans h6.symm))
  · by_cases hx : x = 0
    · exfalso
      have h5 : R.run T = c.state.chart (pt 0) := by rw [hg.tip, hT1]; exact (N47_3Fin.run_part_one ..).symm
      rw [hx] at h4
      exact ht.1.ne (hR ⟨hT0.1, hT0.2.le.trans h1⟩ htI (h5.trans h4))
    · obtain ⟨h5, h6⟩ := hexp x hx hp
      obtain ⟨y, -, h7⟩ := (hg.bd _ x h5).resolve_left h6
      exact ⟨y, h7.symm.trans h4⟩

/-- A time is determined by the past. -/
theorem at_unique (hR : R.Simple) (h0 : T ∈ Icc (0 : ℝ) 1) (h1 : T' ∈ Icc (0 : ℝ) 1) (h : R.part 0 T = R.part 0 T') : T = T' := by
  have h2 := congrArg Curve.finish h
  rw [N47_3Fin.run_part_one, N47_3Fin.run_part_one] at h2
  exact hR h0 h1 h2

/-- What is known of the program. -/
structure Prg (k : ℝ) (b : Steps) (u : BoundaryPlan) (h : HField) (C S₀ : Set Sample) (E : Set (Word × (Stage × HField))) : Prop where
  hk : flowing k
  path : Path k b u h
  sam : ∀ n, LaunchE k E u (stg k b u h n)
  good : ∀ p ∈ E, StageGood k S₀ p.1 p.2.1 p.2.2
  test : ∀ p ∈ E, Tested k C p.1 p.2.1 p.2.2

variable (P : Prg k b u h C S₀ E)
include P

/-- The stage before a time. -/
theorem stage_cut (hR : R.Simple) (hd : ¬ (stg k b u h n).ended u) (h0 : 0 ≤ T') (h1 : T' ≤ 1) (hT : (stg k b u h (n + 1)).state.past = R.part 0 T') :
    (stg k b u h n).state.past = R.part 0 T' ∨ ∃ T ∈ Ico 0 T', (stg k b u h n).state.past = R.part 0 T := by
  obtain ⟨-, i, -, hi⟩ := exists_turn hd
  by_cases hr : (stg k b u h n).state.runs k i.θ
  · exact (leg_of P.hk P.path (P.sam n) P.good P.test hR hd hi hr h0 h1 hT).imp id fun ⟨T, h2, h3, _⟩ => ⟨T, h2, h3⟩
  · exact (line_of P.hk P.path hR hd hi hr h0 h1 hT).imp id fun ⟨T, h2, h3, _⟩ => ⟨T, h2, h3⟩

/-- Earlier pasts are earlier times. -/
theorem down (hR : R.Simple) : ∀ n, ∀ c ∈ Icc (0 : ℝ) 1, (stg k b u h n).state.past = R.part 0 c → ∀ m ≤ n, ∃ T ∈ Icc 0 c, (stg k b u h m).state.past = R.part 0 T := by
  intro n
  induction n with
  | zero => intro c hc h1 m hm; obtain rfl := Nat.le_zero.1 hm; exact ⟨c, ⟨hc.1, le_rfl⟩, h1⟩
  | succ n ih =>
    intro c hc h1 m hm
    rcases hm.eq_or_lt with rfl | hm
    · exact ⟨c, ⟨hc.1, le_rfl⟩, h1⟩
    have hm' := Nat.lt_succ_iff.1 hm
    by_cases hd : (stg k b u h n).ended u
    · have e : stg k b u h (n + 1) = stg k b u h n := by rw [show stg k b u h (n + 1) = (stg k b u h n).step k u from atStage_succ n, step_ended hd]
      rw [e] at h1; exact ih c hc h1 m hm'
    rcases stage_cut P hR hd hc.1 hc.2 h1 with h2 | ⟨T, hT, h2⟩
    · exact ih c hc h2 m hm'
    · obtain ⟨T₁, h3, h4⟩ := ih T ⟨hT.1, hT.2.le.trans hc.2⟩ h2 m hm'
      exact ⟨T₁, ⟨h3.1, h3.2.trans hT.2.le⟩, h4⟩

/-- **The stages cover the walk.** -/
theorem cover (hR : R.Simple) {G : ℝ → Prop} (hG : ∀ m T T', 0 ≤ T → T < T' → T' ≤ 1 → ¬ (stg k b u h m).ended u → (stg k b u h m).state.past = R.part 0 T →
      (stg k b u h (m + 1)).state.past = R.part 0 T' → ∃ E : Set ℝ, E.Countable ∧ ∀ t ∈ Ioo T T', t ∉ E → G t) :
    ∀ n, ∀ T' ∈ Icc (0 : ℝ) 1, (stg k b u h n).state.past = R.part 0 T' → ∃ E : Set ℝ, E.Countable ∧ ∀ t ∈ Ioo 0 T', t ∉ E → G t := by
  intro n
  induction n with
  | zero =>
    intro T' hT h1
    have h2 : (Curve.const (realPt 0)) = R.part 0 T' := h1
    have h3 : T' = 0 := by
      have h4 := N15_8Fin.start_mem (R.part 0 T')
      have h5 := N15_8Fin.finish_mem (R.part 0 T')
      rw [← h2, DefectA06.trace_const, h2, N47_3Fin.run_part_zero] at h4
      rw [← h2, DefectA06.trace_const, h2, N47_3Fin.run_part_one] at h5
      exact hR hT ⟨le_rfl, zero_le_one⟩ ((mem_singleton_iff.1 h5).trans (mem_singleton_iff.1 h4).symm)
    exact ⟨∅, countable_empty, fun t ht => by rw [h3] at ht; exact absurd (ht.1.trans ht.2) (lt_irrefl _)⟩
  | succ n ih =>
    intro T' hT h1
    by_cases hd : (stg k b u h n).ended u
    · have e : stg k b u h (n + 1) = stg k b u h n := by rw [show stg k b u h (n + 1) = (stg k b u h n).step k u from atStage_succ n, step_ended hd]
      rw [e] at h1; exact ih T' hT h1
    rcases stage_cut P hR hd hT.1 hT.2 h1 with h2 | ⟨T, hT0, h2⟩
    · exact ih T' hT h2
    · obtain ⟨E₁, e1, e2⟩ := ih T ⟨hT0.1, hT0.2.le.trans hT.2⟩ h2
      obtain ⟨E₂, e3, e4⟩ := hG n T T' hT0.1 hT0.2 hT.2 hd h2 h1
      refine ⟨E₁ ∪ E₂ ∪ {T}, (e1.union e3).union (countable_singleton T), fun t ht hn => ?_⟩
      rcases lt_trichotomy t T with h3 | h3 | h3
      · exact e2 t ⟨ht.1, h3⟩ fun h4 => hn (Or.inl (Or.inl h4))
      · exact absurd (Or.inr h3) hn
      · exact e4 t ⟨h3, ht.2⟩ fun h4 => hn (Or.inl (Or.inr h4))

end IGBlueprint.Lib.N72_6Fin
