import IGBlueprint.Lib.N47_2FinTipInd
import InteractingSLE.Spec.Supplement.GW2Sched
import InteractingSLE.Spec.Supplement.GW2aContPass

/-!
# Node 47.2, schedules of the first paper: the physical set

`phys_mem`: a tip after cuts at the times of a schedule is a point of the physical set of the first paper.
`phys_sub`: the points of the physical set are limits of tips after earlier rational times.
`schedStep`: the statement `SchedStep` of node 42.3.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N47_2FinTip

open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric
open InteractingSLE.Theorem14.GW2Schedule InteractingSLE.Exist.Staged InteractingSLE.Exist.StagedLaw
open InteractingSLE.Theorem14.GW2aCont (pieceTips physSet_eq arcAt_of_arcs_eq)
open IGBlueprint.Lib.N42_1Fin (Conf Reg)
open IGBlueprint.Lib.N40_1Fin (cut tip Inc Fresh Al cs al_append al_single run_snoc step_cut)
open IGBlueprint.Lib.N42_3Fin (root dat HasData Tips ratT durs schedSet SchedStep)

/-! ### Programs of constant times -/

/-- The first `n` cuts. -/
def pr (θ : ℕ → ℝ) (δ : ℕ → ℝ≥0) (n : ℕ) : List (ℝ × ℝ≥0) := (List.range n).map fun j => (θ j, δ j)

theorem cs_pr (θ : ℕ → ℝ) (δ : ℕ → ℝ≥0) (n : ℕ) : cs (pr θ δ (n + 1)) = cs (pr θ δ n) ++ [sw (θ n) (δ n)] := by
  unfold pr cs
  rw [List.range_succ, List.map_append, List.map_append]
  rfl

theorem cs_snoc (l : List (ℝ × ℝ≥0)) (θ : ℝ) (q : ℝ≥0) : cs (l ++ [(θ, q)]) = cs l ++ [sw θ q] := by
  unfold cs
  rw [List.map_append]
  rfl

variable {k : ℝ} {w : Word} {ℓ : ℝ} {c : SwitchState} {θ : ℕ → ℝ} {δ : ℕ → ℝ≥0}

theorem al_pr : ∀ {n : ℕ}, (Al k c (cs (pr θ δ n)) ↔
      ∀ j < n, (cn k c θ δ j).available k (sw (θ j) (δ j))) ∧
    (Al k c (cs (pr θ δ n)) → c.run k (cs (pr θ δ n)) = cn k c θ δ n)
  | 0 => ⟨⟨fun _ j hj => absurd hj (Nat.not_lt_zero j), fun _ => trivial⟩, fun _ => rfl⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := al_pr (n := n)
    rw [cs_pr, al_append, al_single]
    refine ⟨⟨fun ⟨a1, a2⟩ j hj => ?_, fun a1 => ?_⟩, fun ⟨a1, a2⟩ => ?_⟩
    · rw [h2 a1] at a2
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact h1.1 a1 j hj
      · exact a2
    · have a2 := h1.2 fun j hj => a1 j (Nat.lt_succ_of_lt hj)
      refine ⟨a2, ?_⟩
      rw [h2 a2]
      exact a1 n (Nat.lt_succ_self n)
    · rw [h2 a1] at a2
      rw [run_snoc, h2 a1, step_cut a2]
      rfl

/-! ### The physical set -/

variable {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {b : ℝ → ℝ} {J : Finset ℝ} {f : Ω → HField} {spec : ExplSpec} {E : ℕ → Ω → (ℝ≥0 → ℝ) × ℝ≥0∞} {n : ℕ} {ω : Ω}
  {c₀ : Ω → SwitchState}

theorem Hist.tips (h : Hist P k b J f spec E θ δ) (hn : n < spec.2.2.length) :
    (ω ∈ Sn E δ n → pieceTips k b J spec (fun j => E j ω) n =
      pts (succChart spec.1 (Dl δ) (fun j => E j ω) n) (δ n) (E n ω)) ∧
    (ω ∉ Sn E δ n → pieceTips k b J spec (fun j => E j ω) n = ∅) := by
  have h1 := launches_run_gw2 (κ := k) (b := b) (jumps := J) h.gw h.prog (Dl_ne δ) (fun j => E j ω) hn
  refine ⟨fun hω => ?_, fun hω => ?_⟩
  · have h2 : (ExplState.run k b J spec (fun j => E j ω) (n + 1)).2.2.2.1 n ≠ none := by
      rw [h1.1 hω]; exact Option.some_ne_none _
    have h3 : (ExplState.run k b J spec (fun j => E j ω) n).2.2.2.2.1 = succChart spec.1 (Dl δ) (fun j => E j ω) n :=
      ((run_gw2 (κ := k) (b := b) (jumps := J) h.gw h.prog (Dl_ne δ) (fun j => E j ω) n hn.le).1 hω).2
    unfold pieceTips
    rw [ite_eq_right h2, h3]
    unfold Theorem14.GW2aMulti.stoppedDriver Theorem14.GW2aMulti.pieceStop
    rw [Theorem14.GW2Later.instrTime_eq_of_isFlowProg h.prog hn]
    rfl
  · unfold pieceTips
    rw [ite_eq_left (h1.2 hω)]

/-- **The tip after the cuts is a point of the physical set.** -/
theorem phys_mem (h : Hist P k b J f spec E θ δ) (hs : Strt P k f c₀ w ℓ spec.1)
    (hN : spec.2.2.length ≠ 0) :
    ∀ᵐ ω ∂P, Al k (c₀ ω) (cs (pr θ δ spec.2.2.length)) →
      tip ((c₀ ω).run k (cs (pr θ δ spec.2.2.length))) ∈
        pt '' ExplState.physSet k b J spec (fun j => E j ω) := by
  filter_upwards [pth_all h hs] with ω a1 a2
  rw [al_pr.2 a2]
  have a3 := al_pr.1.1 a2
  have a4 : ∀ m ≤ spec.2.2.length, ω ∈ Sn E δ m := by
    intro m
    induction m with
    | zero => exact fun _ => allSucc_zero _ _
    | succ m ih =>
      intro hm
      have h1 := ih (Nat.le_of_succ_le hm)
      exact Sn_succ.2 ⟨h1, (a1 m hm h1).1.av.2 (a3 m hm)⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hN
  have hm' : m < spec.2.2.length := by rw [hm]; exact Nat.lt_succ_self m
  have h1 := a4 m hm'.le
  obtain ⟨b1, b2, -, b4⟩ := a1 m hm' h1
  have hav := a3 m hm'
  obtain ⟨g1, g2⟩ := b1.yes hav.1
  have hH : ((cn k (c₀ ω) θ δ m).strand k (θ m)).η (δ m : ℝ≥0∞).toNNReal ∈ IGBlueprint.H := hav.2.2.2
  rw [ENNReal.toNNReal_coe] at hH
  have h2 := tip_mem b2 g1 (h.pos m hm') (b1.av.2 hav) hH g2 b4
  rw [hm]
  refine image_mono ?_ h2
  rw [← (h.tips hm').1 h1, physSet_eq]
  intro z hz
  exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨m, Finset.mem_range.2 hm', hz⟩))

/-- **The points of the physical set are limits of tips.** -/
theorem phys_sub (h : Hist P k b J f spec E θ δ) (hs : Strt P k f c₀ w ℓ spec.1)
    (hp : Theorem14.GW2aMulti.IsFlowProgram spec.2.2) (hr : ∀ j < spec.2.2.length, δ j ∈ ratT) {A : Set ℝ}
    (hA : ∀ j < spec.2.2.length, θ j ∈ A) :
    ∀ᵐ ω ∂P, pt '' ExplState.physSet k b J spec (fun j => E j ω) ⊆
      closure (insert (pt spec.1) (Tips k A ratT (c₀ ω))) := by
  filter_upwards [pth_all h hs] with ω a1
  rintro _ ⟨z, hz, rfl⟩
  rw [physSet_eq] at hz
  rcases hz with (hz | hz) | hz
  · exact subset_closure (Or.inl (congrArg pt hz))
  · obtain ⟨n, hn, hz⟩ := mem_iUnion₂.1 hz
    have hn' := Finset.mem_range.1 hn
    by_cases hω : ω ∈ Sn E δ n
    · rw [(h.tips hn').1 hω] at hz
      obtain ⟨b1, b2, b3, b4⟩ := a1 n hn' hω
      have hal : Al k (c₀ ω) (cs (pr θ δ n)) := al_pr.1.2 fun j hj =>
        (a1 j (hj.trans hn') (AllSucc.mono hω hj.le)).1.av.1 (hω j hj)
      have hrun := al_pr.2 hal
      have hmem : ∀ i ∈ pr θ δ n, i.1 ∈ A ∧ i.2 ∈ ratT := by
        intro i hi
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
        have hj' := (List.mem_range.1 hj).trans hn'
        exact ⟨hA j hj', hr j hj'⟩
      have htip : tip (cn k (c₀ ω) θ δ n) ∈ insert (pt spec.1) (Tips k A ratT (c₀ ω)) := by
        rcases Nat.eq_zero_or_pos n with rfl | h0
        · exact Or.inl (hs.tp ω)
        · refine Or.inr ⟨pr θ δ n, fun h1 => ?_, hmem, hal, by rw [hrun]⟩
          have h2 := congrArg List.length h1
          simp [pr] at h2
          omega
      by_cases hu : (cn k (c₀ ω) θ δ n).runs k (θ n)
      · obtain ⟨g1, g2⟩ := b1.yes hu
        obtain ⟨t, ht, e⟩ := of_pts b2 b3 g1 g2 b4 hz
        rw [e]
        have h1 := mem_tips b3 hu g1 (q := δ n) (ENNReal.coe_le_coe.1 (ht.trans (min_le_left _ _)))
          (ht.trans ((min_le_right _ _).trans g2.life.le))
        refine closure_mono ?_ h1
        rintro y (rfl | ⟨s, hs, -, hav, rfl⟩)
        · exact htip
        · have hav' : ((c₀ ω).run k (cs (pr θ δ n))).available k (sw (θ n) s) := by rw [hrun]; exact hav
          refine Or.inr ⟨pr θ δ n ++ [(θ n, s)], by simp, fun i hi => ?_, ?_, ?_⟩
          · rcases List.mem_append.1 hi with hi | hi
            · exact hmem i hi
            · rw [List.mem_singleton.1 hi]
              exact ⟨hA n hn', hs⟩
          · rw [cs_snoc]
            exact al_append.2 ⟨hal, al_single.2 hav'⟩
          · rw [cs_snoc, run_snoc, step_cut hav', hrun]
            rfl
      · refine subset_closure ?_
        rw [of_pts_zero b2 b3 (by rw [b1.no hu]; exact min_eq_right bot_le) b4 hz]
        exact htip
    · rw [(h.tips hn').2 hω] at hz
      exact absurd hz (notMem_empty z)
  · obtain ⟨n, -, hz⟩ := mem_iUnion₂.1 hz
    rw [arcAt_of_arcs_eq (by rw [(Theorem14.GW2aMulti.run_flowProgram k b J hp _ _).1,
      (Theorem14.GW2aMulti.run_flowProgram k b J hp _ _).1])] at hz
    simp at hz

/-! ### Schedules -/

/-- The own times of a schedule. -/
def dl (s : ℝ≥0) (l : List (ℝ × ℝ≥0)) (j : ℕ) : ℝ≥0 := (l.getD j (0, 0)).2 - schedTime s l j

theorem durs_eq : ∀ (l : List (ℝ × ℝ≥0)) (s : ℝ≥0), durs s l = pr (schedAngle l) (dl s l) l.length
  | [], _ => rfl
  | (θ, t) :: l, s => by
    show (θ, t - s) :: durs t l = _
    rw [durs_eq l t]
    unfold pr
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    rcases j with _ | j <;> rfl

theorem getD_mem {l : List (ℝ × ℝ≥0)} {j : ℕ} (hj : j < l.length) : l.getD j (0, 0) ∈ l := by
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

theorem schedTime_lt {l : List (ℝ × ℝ≥0)} (h0 : ∀ i ∈ l, 0 < i.2) (hi : l.Pairwise fun p q => p.2 < q.2) {j : ℕ}
    (hj : j < l.length) : schedTime 0 l j < (l.getD j (0, 0)).2 := by
  rcases j with _ | j
  · exact h0 _ (getD_mem hj)
  · show (l.getD j (0, 0)).2 < _
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ ((Nat.lt_succ_self j).trans hj)]
    exact List.pairwise_iff_getElem.1 hi _ _ _ _ (Nat.lt_succ_self j)

theorem dl_rat {l : List (ℝ × ℝ≥0)} (h0 : ∀ i ∈ l, i.2 ∈ ratT) (hi : l.Pairwise fun p q => p.2 < q.2) {j : ℕ}
    (hj : j < l.length) : dl 0 l j ∈ ratT := by
  have h1 := schedTime_lt (fun i hi => (h0 i hi).1) hi hj
  refine ⟨tsub_pos_of_lt h1, ?_⟩
  obtain ⟨-, r, hr⟩ := h0 _ (getD_mem hj)
  have h2 : ∃ r' : ℚ, (schedTime 0 l j : ℝ) = r' := by
    rcases j with _ | j
    · exact ⟨0, by simp [schedTime]⟩
    · exact (h0 _ (getD_mem ((Nat.lt_succ_self j).trans hj))).2
  obtain ⟨r', hr'⟩ := h2
  refine ⟨r - r', ?_⟩
  unfold dl
  rw [NNReal.coe_sub h1.le, hr, hr']
  push_cast
  ring

/-- The histories of the first paper for a schedule. -/
theorem hist_sched {l : List (ℝ × ℝ≥0)} (x : ℝ) (hk : flowing k) {b : Steps} {E : History Ω} (hE : IGHistories k b P f E)
    (ha : ∀ i ∈ l, i.1 ∈ ordinaryAngles ∧ 0 < i.2) (hi : l.Pairwise fun p q => p.2 < q.2) :
    Hist P k b.value b.changes f (x, true, scheduleProgram 0 l) (E (x, true, scheduleProgram 0 l)) (schedAngle l)
      (dl 0 l) := by
  obtain ⟨h1, h2⟩ := hE (x, true, scheduleProgram 0 l)
    (Theorem14.GW2Sched.isBoundaryContinuedProgram_scheduleProgram (fun p hp => Ioo_subset_Icc_self (ha p hp).1) 0)
  have e : (scheduleProgram 0 l).length = l.length := length_scheduleProgram 0 l
  refine ⟨hk, rfl, isFlowProg_scheduleProgram 0 l, h1, h2, fun j hj => ?_, fun j hj => ?_⟩
  · exact (ha _ (getD_mem (hj.trans_eq e))).1
  · exact tsub_pos_of_lt (schedTime_lt (fun i hi => (ha i hi).2) hi (hj.trans_eq e))

/-- **A program of constant times is a schedule of the first paper**, for initial states at `x`. -/
theorem sched_start {f : Ω → HField} {x : ℝ} (hk : flowing k) {b : Steps} {E : History Ω} (hs : Strt P k f c₀ w ℓ x)
    (hE : IGHistories k b P f E) {l : List (ℝ × ℝ≥0)} (hl : l ≠ [])
    (ha : ∀ i ∈ l, i.1 ∈ ordinaryAngles ∧ 0 < i.2) (hi : l.Pairwise fun p q => p.2 < q.2) :
    ∀ᵐ ω ∂P,
      (Al k (c₀ ω) (cs (durs 0 l)) → tip ((c₀ ω).run k (cs (durs 0 l))) ∈ pt '' ExplState.physSet k b.value b.changes
        (x, true, scheduleProgram 0 l) (fun n => E (x, true, scheduleProgram 0 l) n ω)) ∧
      ((∀ i ∈ l, i.2 ∈ ratT) → pt '' ExplState.physSet k b.value b.changes (x, true, scheduleProgram 0 l)
        (fun n => E (x, true, scheduleProgram 0 l) n ω) ⊆
          closure (insert (pt x) (Tips k {θ | ∃ i ∈ l, i.1 = θ} ratT (c₀ ω)))) := by
  have h := hist_sched x hk hE ha hi
  have hs' : Strt P k f c₀ w ℓ (x, true, scheduleProgram 0 l).1 := hs
  have e : (scheduleProgram 0 l).length = l.length := length_scheduleProgram 0 l
  have h1 := phys_mem h hs' (by rw [show (x, true, scheduleProgram 0 l).2.2.length = _ from e]; simpa using hl)
  have h2 : (∀ i ∈ l, i.2 ∈ ratT) → _ := fun hr => phys_sub h hs' (Theorem14.GW2aMulti.isFlowProgram_scheduleProgram 0 l)
    (fun j hj => dl_rat hr hi (hj.trans_eq e)) (A := {θ | ∃ i ∈ l, i.1 = θ}) fun j hj =>
      ⟨_, getD_mem (hj.trans_eq e), rfl⟩
  rw [show (x, true, scheduleProgram 0 l).2.2.length = _ from e, ← durs_eq] at h1
  by_cases hr : ∀ i ∈ l, i.2 ∈ ratT
  · filter_upwards [h1, h2 hr] with x a1 a2
    exact ⟨a1, fun _ => a2⟩
  · filter_upwards [h1] with x a1
    exact ⟨a1, fun h3 => absurd h3 hr⟩

/-- **The statement `SchedStep` of node 42.3.** -/
theorem schedStep : SchedStep := by
  intro k w ℓ hk hw Ω _ _ P _ f E hf hE l hl ha hi
  have h := sched_start hk (strt_root hk.1 hw hf) hE hl ha hi
  rw [Complex.ofReal_zero] at h
  exact h

end IGBlueprint.Lib.N47_2FinTip
