import IGBlueprint.Lib.MathlibAll
import IGBlueprint.Traversals

/-!
# Node 29.1, step 1: the clock of a sampled plane ray

For a plane ray `e` with continuous tip, tip tending to `0` at `-∞` and to `∞` at `+∞`, the
sequence `(e.addIndex i).sequence` of compact exits by the canonical exhaustion of the plane is
live at every time, and its log path is the deck translate by `i` of `e.tipLog`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-! ### The exhaustion of the plane -/

/-- Open disks of radius `i+1`. -/
def ballWin (i : ℕ) : Window := ⟨Metric.ball 0 ((i : ℝ) + 1), Metric.isOpen_ball⟩

theorem points_top : points (⊤ : Window) = univ := rfl

theorem exhausts_top : Exhausts ⊤ ballWin := by
  have hpos : ∀ i : ℕ, (0 : ℝ) < (i : ℝ) + 1 := fun i => by positivity
  have hcl : ∀ i : ℕ, closure (points (ballWin i)) = Metric.closedBall 0 ((i : ℝ) + 1) :=
    fun i => closure_ball _ (hpos i).ne'
  refine ⟨fun i => ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · show (0 : ℂ) ∈ Metric.ball 0 ((i : ℝ) + 1)
    exact Metric.mem_ball_self (hpos i)
  · exact (convex_ball (0 : ℂ) _).isConnected (Metric.nonempty_ball.2 (hpos i))
  · refine ⟨?_, ?_⟩
    · rw [hcl]
      exact isCompact_closedBall _ _
    · rw [points_top]
      exact subset_univ _
  · refine ⟨?_, ?_⟩
    · rw [hcl]
      exact isCompact_closedBall _ _
    · rw [hcl]
      show Metric.closedBall (0 : ℂ) ((i : ℝ) + 1) ⊆ Metric.ball 0 (((i + 1 : ℕ) : ℝ) + 1)
      apply Metric.closedBall_subset_ball
      push_cast
      linarith
  · rw [points_top]
    apply eq_univ_of_forall
    intro z
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    refine mem_iUnion.2 ⟨n, ?_⟩
    show z ∈ Metric.ball 0 ((n : ℝ) + 1)
    rw [mem_ball_zero_iff]
    linarith

theorem exhauster_top : Exhausts ⊤ (exhauster ⊤) :=
  Classical.epsilon_spec ⟨_, exhausts_top⟩

theorem zero_mem_exhauster (n : ℕ) : (0 : ℂ) ∈ points (exhauster ⊤ n) :=
  (exhauster_top.1 n).1.1

theorem isOpen_exhauster (n : ℕ) : IsOpen (points (exhauster ⊤ n)) :=
  (exhauster ⊤ n).isOpen

theorem isBounded_exhauster (n : ℕ) : Bornology.IsBounded (points (exhauster ⊤ n)) :=
  (exhauster_top.1 n).1.2.2.1.isBounded.subset subset_closure

theorem exhauster_mono : Monotone fun n => points (exhauster ⊤ n) := by
  apply monotone_nat_of_le_succ
  intro n
  exact subset_closure.trans (exhauster_top.1 n).2.2

theorem iUnion_exhauster : ⋃ n, points (exhauster ⊤ n) = univ :=
  exhauster_top.2

/-- A compact set lies in one window of the exhaustion. -/
theorem exists_exhauster_of_isCompact {K : Set ℂ} (hK : IsCompact K) :
    ∃ n, K ⊆ points (exhauster ⊤ n) := by
  have hcov : K ⊆ ⋃ n, points (exhauster ⊤ n) := by
    rw [iUnion_exhauster]
    exact subset_univ _
  exact hK.elim_directed_cover _ isOpen_exhauster hcov exhauster_mono.directed_le

/-! ### Exit times of a transient ray -/

/-- The regularity of the tip used for the clock. -/
structure TipProps (e : PlaneRay) : Prop where
  cont : Continuous e.η
  zero : Tendsto e.η atBot (𝓝 0)
  infty : Tendsto e.η atTop (Bornology.cobounded ℂ)

variable {e : PlaneRay}

theorem eventually_mem_atBot (he : TipProps e) {W : Set ℂ} (hW : W ∈ 𝓝 (0 : ℂ)) :
    ∃ S : ℝ, ∀ s ≤ S, e.η s ∈ W := by
  have := he.zero hW
  rw [Filter.mem_map, Filter.mem_atBot_sets] at this
  exact this

theorem exitTime_spec (he : TipProps e) {W : Window} (h0 : (0 : ℂ) ∈ points W)
    (hb : Bornology.IsBounded (points W)) :
    e.η (e.exitTime W) ∉ points W ∧ ∀ s < e.exitTime W, e.η s ∈ points W := by
  set S := {s | e.η s ∉ points W} with hS
  have hne : S.Nonempty := by
    have h1 : (points W)ᶜ ∈ Bornology.cobounded ℂ := Bornology.isBounded_def.1 hb
    obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 (he.infty h1)
    exact ⟨a, ha a le_rfl⟩
  have hbdd : BddBelow S := by
    obtain ⟨S0, hS0⟩ := eventually_mem_atBot he (W.isOpen.mem_nhds h0)
    refine ⟨S0, fun s hs => ?_⟩
    by_contra hlt
    exact hs (hS0 s (le_of_lt (not_le.1 hlt)))
  have hcl : IsClosed S := (W.isOpen.isClosed_compl).preimage he.cont
  refine ⟨hcl.csInf_mem hne hbdd, fun s hs => ?_⟩
  by_contra hn
  exact absurd (csInf_le hbdd hn) (not_le.2 hs)

theorem exitTime_absolute (he : TipProps e) {W : Window} (h0 : (0 : ℂ) ∈ points W)
    (hb : Bornology.IsBounded (points W)) :
    (e.absolute (e.exitTime W)).exitTime W = e.exitTime W := by
  obtain ⟨h1, h2⟩ := exitTime_spec he h0 hb
  set T := e.exitTime W
  have hset : {s | (e.absolute T).η s ∉ points W} = Ici T := by
    ext s
    simp only [PlaneRay.absolute, Function.comp, mem_setOf_eq, mem_Ici]
    constructor
    · intro hs
      by_contra hlt
      rw [not_le] at hlt
      rw [min_eq_right hlt.le] at hs
      exact hs (h2 s hlt)
    · intro hs
      rw [min_eq_left hs]
      exact h1
  show sInf {s | (e.absolute T).η s ∉ points W} = T
  rw [hset, csInf_Ici]

/-! ### The sampled sequence -/

theorem addIndex_η (i : ℤ) : (e.addIndex i).η = e.η := rfl

theorem tipProps_addIndex (he : TipProps e) (i : ℤ) : TipProps (e.addIndex i) :=
  ⟨he.cont, he.zero, he.infty⟩

theorem endTime_sequence (he : TipProps e) (i : ℤ) (n : ℕ) :
    Ray.endTime ⊤ (e.addIndex i).sequence n = e.exitTime (exhauster ⊤ n) := by
  show ((e.addIndex i).exitRay (exhauster ⊤ n)).exitTime (exhauster ⊤ n) = _
  rw [PlaneRay.exitRay, exitTime_absolute (tipProps_addIndex he i) (zero_mem_exhauster n)
    (isBounded_exhauster n)]
  rfl

/-- The tip before time `t` stays in a bounded set. -/
theorem isBounded_image_Iic (he : TipProps e) (t : ℝ) : Bornology.IsBounded (e.η '' Iic t) := by
  obtain ⟨S, hS⟩ := eventually_mem_atBot he (Metric.ball_mem_nhds (0 : ℂ) one_pos)
  have h1 : e.η '' Iic (min S t) ⊆ Metric.ball 0 1 := by
    rintro _ ⟨s, hs, rfl⟩
    exact hS s (hs.trans (min_le_left _ _))
  have h2 : Bornology.IsBounded (e.η '' Icc (min S t) t) :=
    (isCompact_Icc.image he.cont).isBounded
  apply (Metric.isBounded_ball.subset h1).union h2 |>.subset
  rintro _ ⟨s, hs, rfl⟩
  by_cases hst : s ≤ min S t
  · exact Or.inl ⟨s, hst, rfl⟩
  · exact Or.inr ⟨s, ⟨le_of_lt (not_le.1 hst), hs⟩, rfl⟩

theorem exists_lt_exitTime (he : TipProps e) (t : ℝ) : ∃ n, t < e.exitTime (exhauster ⊤ n) := by
  obtain ⟨n, hn⟩ := exists_exhauster_of_isCompact (isBounded_image_Iic he t).isCompact_closure
  refine ⟨n, ?_⟩
  by_contra hle
  rw [not_lt] at hle
  exact (exitTime_spec he (zero_mem_exhauster n) (isBounded_exhauster n)).1
    (hn (subset_closure ⟨_, hle, rfl⟩))

theorem live_sequence (he : TipProps e) (i : ℤ) (t : ℝ) : Ray.live ⊤ (e.addIndex i).sequence t := by
  obtain ⟨n, hn⟩ := exists_lt_exitTime he t
  exact ⟨n, by rw [endTime_sequence he]; exact hn.le⟩

theorem live_set_sequence (he : TipProps e) (i : ℤ) :
    {t | Ray.live ⊤ (e.addIndex i).sequence t} = univ :=
  eq_univ_of_forall (live_sequence he i)

/-! ### The log tip depends only on the driver and the trace -/

theorem tipLog_congr {e e' : PlaneRay} {t : ℝ} (hU : e.U t = e'.U t)
    (hK : e.trace t = e'.trace t) : e.tipLog t = e'.tipLog t := by
  simp only [PlaneRay.tipLog, PlaneRay.inv, hU, hK]

theorem cis_sub_int_mul (x : ℝ) (i : ℤ) : cis (x - i * fullTurn) = cis x := by
  unfold cis fullTurn
  push_cast
  rw [sub_mul, Complex.exp_sub]
  have : Complex.exp ((i : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨i, by ring⟩
  rw [this, div_one]

theorem tipLog_addIndex (i : ℤ) (t : ℝ) : (e.addIndex i).tipLog t = deck i (e.tipLog t) := by
  have hξ : cis (-(e.addIndex i).U t) = cis (-e.U t) := by
    show cis (-(e.U t + i * fullTurn)) = _
    rw [neg_add, ← sub_eq_add_neg, cis_sub_int_mul]
  simp only [PlaneRay.tipLog, deck, hξ]
  have hinv : (e.addIndex i).inv t = e.inv t := rfl
  rw [hinv]
  show _ + ((e.U t + i * fullTurn : ℝ) : ℂ) * Complex.I = _
  push_cast
  ring

theorem tipLog_absolute {T t : ℝ} (ht : t ≤ T) : (e.absolute T).tipLog t = e.tipLog t := by
  apply tipLog_congr
  · show e.U (min T t) = e.U t
    rw [min_eq_right ht]
  · show insert 0 ((e.η ∘ min T) '' Iic t) = insert 0 (e.η '' Iic t)
    congr 1
    apply image_congr
    intro s hs
    show e.η (min T s) = e.η s
    rw [min_eq_right (le_trans hs ht)]

theorem logPath_sequence (he : TipProps e) (i : ℤ) (t : ℝ) :
    Ray.logPath ⊤ (e.addIndex i).sequence t = deck i (e.tipLog t) := by
  set γ := (e.addIndex i).sequence
  set n := sInf {n | t ≤ Ray.endTime ⊤ γ n}
  have hn : t ≤ Ray.endTime ⊤ γ n := Nat.sInf_mem (live_sequence he i t)
  rw [endTime_sequence he] at hn
  show ((γ n).absolute t).tipLog t = _
  have h1 : ((γ n).absolute t).tipLog t = (γ n).tipLog t := tipLog_absolute le_rfl
  have h2 : (γ n).tipLog t = (e.addIndex i).tipLog t := by
    show ((e.addIndex i).absolute ((e.addIndex i).exitTime (exhauster ⊤ n))).tipLog t = _
    exact tipLog_absolute hn
  rw [h1, h2, tipLog_addIndex]

theorem deck_deck (i j : ℤ) (w : ℂ) : deck j (deck i w) = deck (i + j) w := by
  simp only [deck]
  push_cast
  ring

theorem logLine_pos (he : TipProps e) (i j : ℤ) (U : Window) (hU : U = ⊤) (p : Seed) (θ : ℝ) :
    (Passage.logLine U (e.addIndex i).sequence p θ j).pos = deck (i + j) ∘ e.tipLog := by
  subst hU
  funext t
  show deck j (Ray.logPath ⊤ (e.addIndex i).sequence t) = _
  rw [logPath_sequence he, deck_deck]
  rfl

theorem logLine_I (he : TipProps e) (i j : ℤ) (p : Seed) (θ : ℝ) :
    (Passage.logLine ⊤ (e.addIndex i).sequence p θ j).I = univ :=
  live_set_sequence he i

end IGBlueprint.Lib.N29_1
