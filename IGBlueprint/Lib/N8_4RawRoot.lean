import IGBlueprint.Lib.N8_4MergeLaw

/-! 8.4: the root word of an ordered word, with the force points passed by the walk listed
separately instead of added up at equal positions. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4
open IGBlueprint IGBlueprint.Lib N42_1RootCode

/-! ### The jumps of the boundary heights -/

theorem eventually_marks {F : Filter ℝ} (l : Marks) {P : ℝ → ℝ × ℝ → Prop}
    (h : ∀ m ∈ l, ∀ᶠ z in F, P z m) : ∀ᶠ z in F, ∀ m ∈ l, P z m := by
  have := (Filter.eventually_all_finset (l := F) l.toFinset (p := fun m z => P z m)).2
    fun m hm => h m (List.mem_toFinset.1 hm)
  exact this.mono fun z hz m hm => hz m (List.mem_toFinset.2 hm)

theorem sum_ite_congr (l : Marks) (p q : ℝ × ℝ → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ m ∈ l, (p m ↔ q m)) :
    (l.map fun m => if p m then m.2 else 0).sum = (l.map fun m => if q m then m.2 else 0).sum :=
  congrArg List.sum (List.map_congr_left fun m hm => if_congr (h m hm) rfl rfl)

theorem sum_le_eq_lt (l : Marks) (y : ℝ) :
    (l.map fun m => if m.1 ≤ y then m.2 else 0).sum =
      (l.map fun m => if m.1 < y then m.2 else 0).sum +
        (l.map fun m => if m.1 = y then m.2 else 0).sum := by
  rw [← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
  rcases lt_trichotomy m.1 y with h | h | h
  · rw [if_pos h.le, if_pos h, if_neg h.ne, add_zero]
  · rw [if_pos h.le, if_neg (not_lt.2 h.ge), if_pos h, zero_add]
  · rw [if_neg (not_le.2 h), if_neg (not_lt.2 h.le), if_neg h.ne', add_zero]

theorem leftLim_of_eventually {b : ℝ → ℝ} {y a : ℝ} (h : ∀ᶠ z in 𝓝[<] y, b z = a) :
    PiecewiseConstantBoundaryData.leftLim b y = a := by
  unfold PiecewiseConstantBoundaryData.leftLim
  exact (tendsto_const_nhds.congr' (h.mono fun z hz => hz.symm)).limUnder_eq

theorem rightLim_of_eventually {b : ℝ → ℝ} {y a : ℝ} (h : ∀ᶠ z in 𝓝[>] y, b z = a) :
    PiecewiseConstantBoundaryData.rightLim b y = a := by
  unfold PiecewiseConstantBoundaryData.rightLim
  exact (tendsto_const_nhds.congr' (h.mono fun z hz => hz.symm)).limUnder_eq

/-- The jump of the heights at a positive point. -/
theorem jump_pos (w : Word) (k : ℝ) {y : ℝ} (hy : 0 < y) :
    PiecewiseConstantBoundaryData.rightLim (w.heights k) y -
        PiecewiseConstantBoundaryData.leftLim (w.heights k) y =
      sleLambda k * (w.right.map fun m => if m.1 = y then m.2 else 0).sum := by
  have hl : PiecewiseConstantBoundaryData.leftLim (w.heights k) y =
      sleLambda k * (1 + (w.right.map fun m => if m.1 < y then m.2 else 0).sum) := by
    refine leftLim_of_eventually ?_
    have h0 : ∀ᶠ z in 𝓝[<] y, 0 < z := eventually_of_mem (Ioo_mem_nhdsLT hy) fun z hz => hz.1
    have hm : ∀ᶠ z in 𝓝[<] y, ∀ m ∈ w.right, (m.1 ≤ z ↔ m.1 < y) := by
      refine eventually_marks _ fun m _ => ?_
      by_cases h : m.1 < y
      · exact eventually_of_mem (Ioo_mem_nhdsLT h) fun z hz => iff_of_true hz.1.le h
      · exact eventually_of_mem (self_mem_nhdsWithin : Iio y ∈ 𝓝[<] y) fun z hz =>
          iff_of_false (not_le.2 (lt_of_lt_of_le hz (not_lt.1 h))) h
    filter_upwards [h0, hm] with z hz hzm
    rw [N7_1H.heights_eq, if_neg (not_lt.2 hz.le),
      sum_ite_congr w.right (fun m => m.1 ≤ z) (fun m => m.1 < y) hzm]
    rfl
  have hr : PiecewiseConstantBoundaryData.rightLim (w.heights k) y =
      sleLambda k * (1 + (w.right.map fun m => if m.1 ≤ y then m.2 else 0).sum) := by
    refine rightLim_of_eventually ?_
    have h0 : ∀ᶠ z in 𝓝[>] y, y < z := self_mem_nhdsWithin
    have hm : ∀ᶠ z in 𝓝[>] y, ∀ m ∈ w.right, (m.1 ≤ z ↔ m.1 ≤ y) := by
      refine eventually_marks _ fun m _ => ?_
      by_cases h : m.1 ≤ y
      · exact h0.mono fun z hz => iff_of_true (h.trans hz.le) h
      · exact eventually_of_mem (Ioo_mem_nhdsGT (not_le.1 h)) fun z hz =>
          iff_of_false (not_le.2 hz.2) h
    filter_upwards [h0, hm] with z hz hzm
    rw [N7_1H.heights_eq, if_neg (not_lt.2 (hy.trans hz).le),
      sum_ite_congr w.right (fun m => m.1 ≤ z) (fun m => m.1 ≤ y) hzm]
    rfl
  rw [hl, hr, sum_le_eq_lt]
  ring

/-- The jump of the heights at a negative point. -/
theorem jump_neg (w : Word) (k : ℝ) {y : ℝ} (hy : y < 0) :
    PiecewiseConstantBoundaryData.rightLim (w.heights k) y -
        PiecewiseConstantBoundaryData.leftLim (w.heights k) y =
      sleLambda k * (w.left.map fun m => if m.1 = y then m.2 else 0).sum := by
  have hl : PiecewiseConstantBoundaryData.leftLim (w.heights k) y =
      -sleLambda k * (1 + (w.left.map fun m => if y ≤ m.1 then m.2 else 0).sum) := by
    refine leftLim_of_eventually ?_
    have h0 : ∀ᶠ z in 𝓝[<] y, z < y := self_mem_nhdsWithin
    have hm : ∀ᶠ z in 𝓝[<] y, ∀ m ∈ w.left, (z < m.1 ↔ y ≤ m.1) := by
      refine eventually_marks _ fun m _ => ?_
      by_cases h : y ≤ m.1
      · exact h0.mono fun z hz => iff_of_true (hz.trans_le h) h
      · exact eventually_of_mem (Ioo_mem_nhdsLT (not_le.1 h)) fun z hz =>
          iff_of_false (not_lt.2 hz.1.le) h
    filter_upwards [h0, hm] with z hz hzm
    rw [N7_1H.heights_eq, if_pos (hz.trans hy),
      sum_ite_congr w.left (fun m => z < m.1) (fun m => y ≤ m.1) hzm]
    rfl
  have hr : PiecewiseConstantBoundaryData.rightLim (w.heights k) y =
      -sleLambda k * (1 + (w.left.map fun m => if y < m.1 then m.2 else 0).sum) := by
    refine rightLim_of_eventually ?_
    have h0 : ∀ᶠ z in 𝓝[>] y, z < 0 := eventually_of_mem (Ioo_mem_nhdsGT hy) fun z hz => hz.2
    have hm : ∀ᶠ z in 𝓝[>] y, ∀ m ∈ w.left, (z < m.1 ↔ y < m.1) := by
      refine eventually_marks _ fun m _ => ?_
      by_cases h : y < m.1
      · exact eventually_of_mem (Ioo_mem_nhdsGT h) fun z hz => iff_of_true hz.2 h
      · exact eventually_of_mem (self_mem_nhdsWithin : Ioi y ∈ 𝓝[>] y) fun z hz =>
          iff_of_false (not_lt.2 ((not_lt.1 h).trans (le_of_lt hz))) h
    filter_upwards [h0, hm] with z hz hzm
    rw [N7_1H.heights_eq, if_pos hz,
      sum_ite_congr w.left (fun m => z < m.1) (fun m => y < m.1) hzm]
    rfl
  have e : (w.left.map fun m => if y ≤ m.1 then m.2 else 0).sum =
      (w.left.map fun m => if y < m.1 then m.2 else 0).sum +
        (w.left.map fun m => if m.1 = y then m.2 else 0).sum := by
    rw [← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
    rcases lt_trichotomy m.1 y with h | h | h
    · rw [if_neg (not_le.2 h), if_neg (not_lt.2 h.le), if_neg h.ne, add_zero]
    · rw [if_pos h.ge, if_neg (not_lt.2 h.le), if_pos h, zero_add]
    · rw [if_pos h.le, if_pos h, if_neg h.ne', add_zero]
  rw [hl, hr, e]
  ring

/-- The jump of the heights at the origin. -/
theorem jump_zero (w : Word) (k : ℝ) (hw : w.ordered) :
    PiecewiseConstantBoundaryData.rightLim (w.heights k) 0 -
        PiecewiseConstantBoundaryData.leftLim (w.heights k) 0 =
      sleLambda k * (2 + (w.right.map fun m => if m.1 = 0 then m.2 else 0).sum +
        (w.left.map fun m => if m.1 = 0 then m.2 else 0).sum) := by
  have hL : ∀ m ∈ w.left, m.1 ≤ 0 := by
    intro m hm
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hm
    exact hw.2.1 i
  have hR : ∀ m ∈ w.right, 0 ≤ m.1 := by
    intro m hm
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hm
    exact hw.2.2.2 i
  have hl : PiecewiseConstantBoundaryData.leftLim (w.heights k) 0 =
      -sleLambda k * (1 + (w.left.map fun m => if 0 ≤ m.1 then m.2 else 0).sum) := by
    refine leftLim_of_eventually ?_
    have h0 : ∀ᶠ z in 𝓝[<] (0 : ℝ), z < 0 := self_mem_nhdsWithin
    have hm : ∀ᶠ z in 𝓝[<] (0 : ℝ), ∀ m ∈ w.left, (z < m.1 ↔ 0 ≤ m.1) := by
      refine eventually_marks _ fun m _ => ?_
      by_cases h : 0 ≤ m.1
      · exact h0.mono fun z hz => iff_of_true (hz.trans_le h) h
      · exact eventually_of_mem (Ioo_mem_nhdsLT (not_le.1 h)) fun z hz =>
          iff_of_false (not_lt.2 hz.1.le) h
    filter_upwards [h0, hm] with z hz hzm
    rw [N7_1H.heights_eq, if_pos hz,
      sum_ite_congr w.left (fun m => z < m.1) (fun m => 0 ≤ m.1) hzm]
    rfl
  have hr : PiecewiseConstantBoundaryData.rightLim (w.heights k) 0 =
      sleLambda k * (1 + (w.right.map fun m => if m.1 ≤ 0 then m.2 else 0).sum) := by
    refine rightLim_of_eventually ?_
    have h0 : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < z := self_mem_nhdsWithin
    have hm : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ m ∈ w.right, (m.1 ≤ z ↔ m.1 ≤ 0) := by
      refine eventually_marks _ fun m _ => ?_
      by_cases h : m.1 ≤ 0
      · exact h0.mono fun z hz => iff_of_true (h.trans hz.le) h
      · exact eventually_of_mem (Ioo_mem_nhdsGT (not_le.1 h)) fun z hz =>
          iff_of_false (not_le.2 hz.2) h
    filter_upwards [h0, hm] with z hz hzm
    rw [N7_1H.heights_eq, if_neg (not_lt.2 hz.le),
      sum_ite_congr w.right (fun m => m.1 ≤ z) (fun m => m.1 ≤ 0) hzm]
    rfl
  rw [hl, hr, sum_ite_congr w.left (fun m => 0 ≤ m.1) (fun m => m.1 = 0)
      (fun m hm => ⟨fun h => le_antisymm (hL m hm) h, fun h => h.ge⟩),
    sum_ite_congr w.right (fun m => m.1 ≤ 0) (fun m => m.1 = 0)
      (fun m hm => ⟨fun h => le_antisymm h (hR m hm), fun h => h.le⟩)]
  ring

theorem jump_side (w : Word) (k : ℝ) (d : Side) {y : ℝ} (hy : 0 < d.sign * y) :
    PiecewiseConstantBoundaryData.rightLim (w.heights k) y -
        PiecewiseConstantBoundaryData.leftLim (w.heights k) y =
      sleLambda k * ((w.atSide d).map fun m => if m.1 = y then m.2 else 0).sum := by
  cases d
  · exact jump_neg w k (by simpa [Side.sign] using hy)
  · exact jump_pos w k (by simpa [Side.sign] using hy)

/-! ### The list of passed force points -/

/-- The force points of `v` behind `x`, one entry for each, with the old origin of weight two
together with the points at the origin. -/
def entries (v : Word) (s : Side) (x : ℝ) : Marks :=
  (0, 2 + ((v.atSide s).map fun m => if m.1 = 0 then m.2 else 0).sum +
      ((v.atSide s.opp).map fun m => if m.1 = 0 then m.2 else 0).sum) ::
    ((v.atSide s).filter (fun p => decide (0 < s.sign * p.1 ∧ s.sign * p.1 < s.sign * x)) ++
      (v.atSide s.opp).filter (fun p => decide (p.1 ≠ 0)))

/-- The weight of the new origin on the side behind. -/
def tipWeight (v : Word) (s : Side) (x : ℝ) : ℝ :=
  -2 - ((v.atSide s).map fun m => if s.sign * m.1 < s.sign * x then m.2 else 0).sum

/-- The side behind of the root word, with every force point listed. -/
def behind (v : Word) (s : Side) (x : ℝ) : Marks :=
  (0, tipWeight v s x) ::
    (((v.atSide s).filter (fun p => decide (0 < s.sign * p.1 ∧ s.sign * p.1 < s.sign * x))).reverse.map
        (fun p => (p.1 - x, p.2)) ++
      (-x, 2 + ((v.atSide s).map fun m => if m.1 = 0 then m.2 else 0).sum +
          ((v.atSide s.opp).map fun m => if m.1 = 0 then m.2 else 0).sum) ::
        ((v.atSide s.opp).filter (fun p => decide (p.1 ≠ 0))).map (fun p => (p.1 - x, p.2)))

theorem behind_sum (v : Word) (s : Side) (x : ℝ) (F : ℝ → ℝ) :
    ((behind v s x).map fun p => p.2 * F p.1).sum =
      tipWeight v s x * F 0 + ((entries v s x).map fun p => p.2 * F (p.1 - x)).sum := by
  unfold behind entries
  simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_map,
    List.map_reverse, List.sum_reverse, zero_sub, Function.comp_def]
  ring

theorem sum_fibers (l : Marks) (T : Finset ℝ) (hl : ∀ p ∈ l, p.1 ∈ T) (F : ℝ → ℝ) :
    ∑ y ∈ T, (l.map fun m => if m.1 = y then m.2 else 0).sum * F y =
      (l.map fun p => p.2 * F p.1).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq]
    rw [if_pos (hl a (List.mem_cons_self ..)),
      ih fun p hp => hl p (List.mem_cons_of_mem _ hp)]

theorem sum_filter_ite (l : Marks) (q : ℝ × ℝ → Bool) (y : ℝ) :
    ((l.filter q).map fun m => if m.1 = y then m.2 else 0).sum =
      (l.map fun m => if q m = true ∧ m.1 = y then m.2 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : q a
    · rw [List.filter_cons_of_neg (by simp [h]), ih, List.map_cons, List.sum_cons,
        if_neg (by simp [h]), zero_add]
    · rw [List.filter_cons_of_pos h, List.map_cons, List.sum_cons, ih, List.map_cons,
        List.sum_cons]
      exact congrArg (· + _) (if_congr (by simp [h]) rfl rfl)

theorem sum_ite_zero (l : Marks) (p : ℝ × ℝ → Prop) [DecidablePred p]
    (h : ∀ m ∈ l, ¬p m) : (l.map fun m => if p m then m.2 else 0).sum = 0 := by
  refine List.sum_eq_zero fun a ha => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ha
  exact if_neg (h m hm)

section
variable {v : Word} {s : Side} {x : ℝ}

theorem sign_marks (hv : v.ordered) (s : Side) :
    (∀ m ∈ v.atSide s, 0 ≤ s.sign * m.1) ∧ ∀ m ∈ v.atSide s.opp, s.sign * m.1 ≤ 0 := by
  have hL : ∀ m ∈ v.left, m.1 ≤ 0 := by
    intro m hm
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hm
    exact hv.2.1 i
  have hR : ∀ m ∈ v.right, 0 ≤ m.1 := by
    intro m hm
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hm
    exact hv.2.2.2 i
  cases s
  · refine ⟨fun m hm => ?_, fun m hm => ?_⟩
    · have := hL m hm
      simp only [Side.sign]; linarith
    · have := hR m hm
      simp only [Side.sign]; linarith
  · refine ⟨fun m hm => ?_, fun m hm => ?_⟩
    · have := hR m hm
      simp only [Side.sign]; linarith
    · have := hL m hm
      simp only [Side.sign]; linarith

theorem opp_sign (s : Side) : s.opp.sign = -s.sign := by
  cases s <;> simp [Side.opp, Side.sign]

theorem sign_ne (s : Side) : s.sign ≠ 0 := by
  cases s <;> norm_num [Side.sign]

/-- The jump behind `x` is the total weight of the listed entries there. -/
theorem jump_entries (hv : v.ordered) (k : ℝ) (hx : 0 < s.sign * x) {y : ℝ}
    (hy : s.sign * y < s.sign * x) :
    PiecewiseConstantBoundaryData.rightLim (v.heights k) y -
        PiecewiseConstantBoundaryData.leftLim (v.heights k) y =
      sleLambda k * ((entries v s x).map fun m => if m.1 = y then m.2 else 0).sum := by
  obtain ⟨hW, hO⟩ := sign_marks hv s
  unfold entries
  rw [List.map_cons, List.sum_cons, List.map_append, List.sum_append, sum_filter_ite,
    sum_filter_ite]
  rcases lt_trichotomy (s.sign * y) 0 with h | h | h
  · have hy0 : y ≠ 0 := by rintro rfl; simp at h
    rw [if_neg (show ¬(0 : ℝ) = y from fun e => hy0 e.symm),
      sum_ite_zero (v.atSide s) _ (fun m hm hc => by
        have := hW m hm
        rw [hc.2] at this
        linarith), zero_add, zero_add,
      sum_ite_congr (v.atSide s.opp) _ (fun m => m.1 = y) (fun m _ => by
        constructor
        · exact fun hc => hc.2
        · intro e
          exact ⟨decide_eq_true (by rw [e]; exact hy0), e⟩)]
    exact jump_side v k s.opp (by rw [opp_sign]; linarith)
  · have hy0 : y = 0 := by
      rcases mul_eq_zero.1 h with h | h
      · exact absurd h (sign_ne s)
      · exact h
    subst hy0
    rw [if_pos rfl,
      sum_ite_zero (v.atSide s)
        (fun m => decide (0 < s.sign * m.1 ∧ s.sign * m.1 < s.sign * x) = true ∧ m.1 = 0)
        (fun m _ hc => by
          have h1 := (of_decide_eq_true hc.1).1
          rw [hc.2] at h1
          simp at h1),
      sum_ite_zero (v.atSide s.opp) (fun m => decide (m.1 ≠ 0) = true ∧ m.1 = 0)
        (fun m _ hc => (of_decide_eq_true hc.1) hc.2),
      add_zero, add_zero, jump_zero v k hv]
    cases s
    all_goals
      simp only [Side.opp, Word.atSide, Side.select, reduceCtorEq, if_true, if_false]
      try ring
  · have hy0 : y ≠ 0 := by rintro rfl; simp at h
    rw [if_neg (show ¬(0 : ℝ) = y from fun e => hy0 e.symm),
      sum_ite_zero (v.atSide s.opp) _ (fun m hm hc => by
        have := hO m hm
        rw [hc.2] at this
        linarith), zero_add, add_zero,
      sum_ite_congr (v.atSide s) _ (fun m => m.1 = y) (fun m _ => by
        constructor
        · exact fun hc => hc.2
        · intro e
          exact ⟨decide_eq_true (by rw [e]; exact ⟨h, hy⟩), e⟩)]
    exact jump_side v k s h

theorem mem_breaks {d : Side} {m : ℝ × ℝ} (hm : m ∈ v.atSide d) : m.1 ∈ v.breaks := by
  rw [Word.breaks, Finset.mem_insert, List.mem_toFinset, List.mem_map]
  refine Or.inr ⟨m, ?_, rfl⟩
  rw [List.mem_append]
  cases d
  · exact Or.inl hm
  · exact Or.inr hm

theorem entries_mem (hv : v.ordered) (hx : 0 < s.sign * x) :
    ∀ p ∈ entries v s x, p.1 ∈ v.breaks.filter (fun y => s.sign * y < s.sign * x) := by
  intro p hp
  rw [Finset.mem_filter]
  unfold entries at hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨Finset.mem_insert_self _ _, by simpa using hx⟩
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨hm, hq⟩ := List.mem_filter.1 hp
    exact ⟨mem_breaks hm, (of_decide_eq_true hq).2⟩
  · obtain ⟨hm, -⟩ := List.mem_filter.1 hp
    exact ⟨mem_breaks hm, lt_of_le_of_lt ((sign_marks hv s).2 p hm) hx⟩

/-- The jumps behind `x`, weighted, are the listed entries. -/
theorem sum_jumps (hv : v.ordered) {k : ℝ} (hk : 0 < k) (hx : 0 < s.sign * x) (F : ℝ → ℝ) :
    ∑ y ∈ (PiecewiseConstantBoundaryData.jumpSet (v.heights k) v.breaks).filter
        (fun y => s.sign * y < s.sign * x),
      (PiecewiseConstantBoundaryData.rightLim (v.heights k) y -
          PiecewiseConstantBoundaryData.leftLim (v.heights k) y) / sleLambda k * F y =
      ((entries v s x).map fun p => p.2 * F p.1).sum := by
  have hl : sleLambda k ≠ 0 := by
    unfold sleLambda
    exact (div_pos Real.pi_pos (Real.sqrt_pos.2 hk)).ne'
  rw [← sum_fibers _ _ (entries_mem hv hx) F]
  have e : (PiecewiseConstantBoundaryData.jumpSet (v.heights k) v.breaks).filter
      (fun y => s.sign * y < s.sign * x) =
      (v.breaks.filter (fun y => s.sign * y < s.sign * x)).filter
        (fun y => PiecewiseConstantBoundaryData.leftLim (v.heights k) y ≠
          PiecewiseConstantBoundaryData.rightLim (v.heights k) y) := by
    unfold PiecewiseConstantBoundaryData.jumpSet
    rw [Finset.filter_comm]
  rw [e, Finset.sum_filter_of_ne (fun y _ h => ?_)]
  · refine Finset.sum_congr rfl fun y hy => ?_
    rw [jump_entries hv k hx (Finset.mem_filter.1 hy).2]
    field_simp
  · intro hc
    exact h (by rw [hc, sub_self, zero_div, zero_mul])

end

theorem sum_emb (S : Finset ℝ) (g : ℝ → ℝ) :
    ∑ i : Fin S.card, g (S.orderEmbOfFin rfl i) = ∑ y ∈ S, g y := by
  rw [← Finset.sum_coe_sort S g]
  exact Equiv.sum_comp (S.orderIsoOfFin rfl).toEquiv (fun y : S => g y)

theorem sum_emb_rev (S : Finset ℝ) (g : ℝ → ℝ) :
    ∑ i : Fin S.card, g (S.orderEmbOfFin rfl (Fin.rev i)) = ∑ y ∈ S, g y := by
  rw [← sum_emb S g]
  exact Equiv.sum_comp Fin.revPerm (fun i => g (S.orderEmbOfFin rfl i))

/-- The moments of the side behind of the root word. -/
theorem root_behind {v : Word} (hv : v.ordered) {k : ℝ} (hk : 0 < k) (s : Side) {x : ℝ}
    (hx : 0 < s.sign * x) (F : ℝ → ℝ) :
    (((root k v x).atSide s.opp).map fun p => p.2 * F p.1).sum =
      ((behind v s x).map fun p => p.2 * F p.1).sum := by
  have hmk : N7_1H.marksF v = v.breaks := by
    simp [N7_1H.marksF, Word.breaks, List.map_append, List.toFinset_append]
  have hl : sleLambda k ≠ 0 := by
    unfold sleLambda
    exact (div_pos Real.pi_pos (Real.sqrt_pos.2 hk)).ne'
  have hroot : root k v x = wordAux k (v.heights k) x 0
      (PiecewiseConstantBoundaryData.jumpSet (v.heights k) v.breaks) := by
    rw [root_eq_steps hv]
    unfold N7_1H.stepsOf
    rw [word_eq_wordAux, hmk]
  have htail : ∑ y ∈ (PiecewiseConstantBoundaryData.jumpSet (v.heights k) v.breaks).filter
        (fun y => s.sign * y < s.sign * x),
      (PiecewiseConstantBoundaryData.rightLim (v.heights k) y -
          PiecewiseConstantBoundaryData.leftLim (v.heights k) y) / sleLambda k * F (y - x) =
      ((entries v s x).map fun p => p.2 * F (p.1 - x)).sum :=
    sum_jumps hv hk hx (fun y => F (y - x))
  rw [behind_sum, ← htail, hroot]
  cases s
  · have hx' : x < 0 := by simpa [Side.sign] using hx
    have hS : (fun y => Side.left.sign * y < Side.left.sign * x) = fun y => x < y := by
      funext y
      simp [Side.sign]
    have hlim : PiecewiseConstantBoundaryData.rightLim (v.heights k) x =
        -sleLambda k * (1 + (v.left.map fun m => if x < m.1 then m.2 else 0).sum) := by
      refine rightLim_of_eventually ?_
      have h0 : ∀ᶠ z in 𝓝[>] x, z < 0 := eventually_of_mem (Ioo_mem_nhdsGT hx') fun z hz => hz.2
      have hm : ∀ᶠ z in 𝓝[>] x, ∀ m ∈ v.left, (z < m.1 ↔ x < m.1) := by
        refine eventually_marks _ fun m _ => ?_
        by_cases h : x < m.1
        · exact eventually_of_mem (Ioo_mem_nhdsGT h) fun z hz => iff_of_true hz.2 h
        · exact eventually_of_mem (self_mem_nhdsWithin : Ioi x ∈ 𝓝[>] x) fun z hz =>
            iff_of_false (not_lt.2 ((not_lt.1 h).trans (le_of_lt hz))) h
      filter_upwards [h0, hm] with z hz hzm
      rw [N7_1H.heights_eq, if_pos hz,
        sum_ite_congr v.left (fun m => z < m.1) (fun m => x < m.1) hzm]
      rfl
    have htip : tipWeight v Side.left x =
        (PiecewiseConstantBoundaryData.rightLim (v.heights k) x + 0 * QuantumZipper.chiC k) /
          sleLambda k - 1 := by
      unfold tipWeight
      rw [hlim, sum_ite_congr (v.atSide Side.left) _ (fun m => x < m.1)
        (fun m _ => by simp [Side.sign])]
      simp only [Word.atSide, Side.select, zero_mul, add_zero, reduceCtorEq, ite_true, ite_false]
      field_simp
      ring
    rw [htip]
    change (((List.ofFn fun i => _) : Marks).map fun p => p.2 * F p.1).sum = _
    rw [List.map_ofFn, List.sum_ofFn, Fin.sum_univ_succ]
    simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ]
    congr 1
    simp only [hS]
    exact sum_emb _ (fun y => (PiecewiseConstantBoundaryData.rightLim (v.heights k) y -
      PiecewiseConstantBoundaryData.leftLim (v.heights k) y) / sleLambda k * F (y - x))
  · have hx' : 0 < x := by simpa [Side.sign] using hx
    have hS : (fun y => Side.right.sign * y < Side.right.sign * x) = fun y => y < x := by
      funext y
      simp [Side.sign]
    have hlim : PiecewiseConstantBoundaryData.leftLim (v.heights k) x =
        sleLambda k * (1 + (v.right.map fun m => if m.1 < x then m.2 else 0).sum) := by
      refine leftLim_of_eventually ?_
      have h0 : ∀ᶠ z in 𝓝[<] x, 0 < z := eventually_of_mem (Ioo_mem_nhdsLT hx') fun z hz => hz.1
      have hm : ∀ᶠ z in 𝓝[<] x, ∀ m ∈ v.right, (m.1 ≤ z ↔ m.1 < x) := by
        refine eventually_marks _ fun m _ => ?_
        by_cases h : m.1 < x
        · exact eventually_of_mem (Ioo_mem_nhdsLT h) fun z hz => iff_of_true hz.1.le h
        · exact eventually_of_mem (self_mem_nhdsWithin : Iio x ∈ 𝓝[<] x) fun z hz =>
            iff_of_false (not_le.2 (lt_of_lt_of_le hz (not_lt.1 h))) h
      filter_upwards [h0, hm] with z hz hzm
      rw [N7_1H.heights_eq, if_neg (not_lt.2 hz.le),
        sum_ite_congr v.right (fun m => m.1 ≤ z) (fun m => m.1 < x) hzm]
      rfl
    have htip : tipWeight v Side.right x =
        -(PiecewiseConstantBoundaryData.leftLim (v.heights k) x + 0 * QuantumZipper.chiC k) /
          sleLambda k - 1 := by
      unfold tipWeight
      rw [hlim, sum_ite_congr (v.atSide Side.right) _ (fun m => m.1 < x)
        (fun m _ => by simp [Side.sign])]
      simp only [Word.atSide, Side.select, zero_mul, add_zero, reduceCtorEq, ite_true, ite_false]
      field_simp
      ring
    rw [htip]
    change (((List.ofFn fun i => _) : Marks).map fun p => p.2 * F p.1).sum = _
    rw [List.map_ofFn, List.sum_ofFn, Fin.sum_univ_succ]
    simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ]
    congr 1
    simp only [hS]
    exact sum_emb_rev _ (fun y => (PiecewiseConstantBoundaryData.rightLim (v.heights k) y -
      PiecewiseConstantBoundaryData.leftLim (v.heights k) y) / sleLambda k * F (y - x))

/-! ### The word with the passed points listed -/

theorem entries_behind {v : Word} {s : Side} {x : ℝ} {p : ℝ × ℝ} (hp : p ∈ entries v s x) :
    (p.1 - x, p.2) ∈ behind v s x := by
  unfold entries at hp
  unfold behind
  refine List.mem_cons_of_mem _ (List.mem_append.2 ?_)
  rcases List.mem_cons.1 hp with rfl | hp
  · exact Or.inr (List.mem_cons.2 (Or.inl (by simp)))
  rcases List.mem_append.1 hp with hp | hp
  · exact Or.inl (List.mem_map.2 ⟨p, List.mem_reverse.2 hp, rfl⟩)
  · exact Or.inr (List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hp, rfl⟩))

theorem root_behind_mem {v : Word} (hv : v.ordered) (k : ℝ) (s : Side) {x : ℝ}
    (hx : 0 < s.sign * x) :
    ∀ m ∈ (root k v x).atSide s.opp, ∃ m' ∈ behind v s x, m'.1 = m.1 := by
  have hmk : N7_1H.marksF v = v.breaks := by
    simp [N7_1H.marksF, Word.breaks, List.map_append, List.toFinset_append]
  have hroot : root k v x = wordAux k (v.heights k) x 0
      (PiecewiseConstantBoundaryData.jumpSet (v.heights k) v.breaks) := by
    rw [root_eq_steps hv]
    unfold N7_1H.stepsOf
    rw [word_eq_wordAux, hmk]
  have h0 : ∃ m' ∈ behind v s x, m'.1 = 0 := ⟨_, List.mem_cons_self .., rfl⟩
  have hj : ∀ y ∈ PiecewiseConstantBoundaryData.jumpSet (v.heights k) v.breaks,
      s.sign * y < s.sign * x → ∃ m' ∈ behind v s x, m'.1 = y - x := by
    intro y hy hyx
    have hne := (Finset.mem_filter.1 hy).2
    by_cases hex : ∃ p ∈ entries v s x, p.1 = y
    · obtain ⟨p, hp, rfl⟩ := hex
      exact ⟨_, entries_behind hp, rfl⟩
    · exfalso
      have h := jump_entries hv k hx hyx
      rw [sum_ite_zero _ _ (fun m hm hc => hex ⟨m, hm, hc⟩), mul_zero, sub_eq_zero] at h
      exact hne h.symm
  intro m hm
  rw [hroot] at hm
  cases s
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (show m ∈ (wordAux k (v.heights k) x 0
      (PiecewiseConstantBoundaryData.jumpSet (v.heights k) v.breaks)).right from hm)
    induction i using Fin.cases with
    | zero => simpa using h0
    | succ i =>
      simp only [Fin.cons_succ]
      have hmem := Finset.orderEmbOfFin_mem
        ((PiecewiseConstantBoundaryData.jumpSet (v.heights k) v.breaks).filter (fun y => x < y))
        rfl i
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hmem
      exact hj _ h1 (by simp only [Side.sign]; linarith)
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (show m ∈ (wordAux k (v.heights k) x 0
      (PiecewiseConstantBoundaryData.jumpSet (v.heights k) v.breaks)).left from hm)
    induction i using Fin.cases with
    | zero => simpa using h0
    | succ i =>
      simp only [Fin.cons_succ]
      have hmem := Finset.orderEmbOfFin_mem
        ((PiecewiseConstantBoundaryData.jumpSet (v.heights k) v.breaks).filter (fun y => y < x))
        rfl (Fin.rev i)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hmem
      exact hj _ h1 (by simp only [Side.sign]; linarith)

/-- The root word of `v` at `x` on the side `s`, taken from `v'`, together with the listed side
behind. -/
def rawWord (k : ℝ) (v v' : Word) (s : Side) (x : ℝ) : Word :=
  match s with
  | .left => ⟨(root k v' x).left, behind v .left x⟩
  | .right => ⟨behind v .right x, (root k v' x).right⟩

theorem rawWord_side (k : ℝ) (v v' : Word) (s : Side) (x : ℝ) :
    (rawWord k v v' s x).atSide s = (root k v' x).atSide s := by
  cases s <;> rfl

theorem rawWord_opp (k : ℝ) (v v' : Word) (s : Side) (x : ℝ) :
    (rawWord k v v' s x).atSide s.opp = behind v s x := by
  cases s <;> rfl

theorem sum_marks (l : Marks) (F : ℝ → ℝ) :
    ∑ i : Fin l.length, (l.get i).2 * F (l.get i).1 = (l.map fun p => p.2 * F p.1).sum :=
  Fin.sum_univ_fun_getElem l (fun p => p.2 * F p.1)

theorem rep_of_mem {l l' : Marks} (h : ∀ m ∈ l, ∃ m' ∈ l', m'.1 = m.1) (j : Fin l.length) :
    ∃ i : Fin l'.length, (l'.get i).1 = (l.get j).1 := by
  obtain ⟨m', hm', e⟩ := h _ (List.get_mem l j)
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm'
  exact ⟨i, by rw [hi, e]⟩

theorem merged_rawWord {k : ℝ} (hk : 0 < k) {v v' : Word} (hv : v.ordered) {s : Side} {x : ℝ}
    (hx : 0 < s.sign * x) (hfine : (rawWord k v v' s x).ordered) (hc : (root k v x).ordered)
    (ha : (root k v' x).atSide s = (root k v x).atSide s) :
    Merged (rawWord k v v' s x) (root k v x) := by
  have hmem := root_behind_mem hv k s hx
  have hmom := fun F : ℝ → ℝ => (root_behind hv hk s hx F).symm
  cases s
  · have hl : (rawWord k v v' Side.left x).left = (root k v x).left := ha
    refine ⟨hfine, hc, fun j => ?_, fun j => ?_, fun F => ?_, fun F => ?_⟩
    · exact rep_of_mem (l := (root k v x).left) (l' := (rawWord k v v' Side.left x).left)
        (fun m hm => ⟨m, hl ▸ hm, rfl⟩) j
    · exact rep_of_mem (l := (root k v x).right) (l' := (rawWord k v v' Side.left x).right) hmem j
    · exact (sum_marks _ F).trans ((congrArg (fun l : Marks => (l.map fun p => p.2 * F p.1).sum) hl).trans
        (sum_marks _ F).symm)
    · exact (sum_marks _ F).trans ((hmom F).trans (sum_marks _ F).symm)
  · have hr : (rawWord k v v' Side.right x).right = (root k v x).right := ha
    refine ⟨hfine, hc, fun j => ?_, fun j => ?_, fun F => ?_, fun F => ?_⟩
    · exact rep_of_mem (l := (root k v x).left) (l' := (rawWord k v v' Side.right x).left) hmem j
    · exact rep_of_mem (l := (root k v x).right) (l' := (rawWord k v v' Side.right x).right)
        (fun m hm => ⟨m, hr ▸ hm, rfl⟩) j
    · exact (sum_marks _ F).trans ((hmom F).trans (sum_marks _ F).symm)
    · exact (sum_marks _ F).trans ((congrArg (fun l : Marks => (l.map fun p => p.2 * F p.1).sum) hr).trans
        (sum_marks _ F).symm)

/-! ### Order of the listed side -/

theorem pairwise_marks {v : Word} (hv : v.ordered) (s : Side) :
    (v.atSide s).Pairwise (fun a b => s.sign * a.1 ≤ s.sign * b.1) ∧
      (v.atSide s.opp).Pairwise (fun a b => s.sign * b.1 ≤ s.sign * a.1) := by
  have hL : v.left.Pairwise (fun a b => b.1 ≤ a.1) :=
    List.pairwise_iff_get.2 fun i j h => hv.1 h.le
  have hR : v.right.Pairwise (fun a b => a.1 ≤ b.1) :=
    List.pairwise_iff_get.2 fun i j h => hv.2.2.1 h.le
  cases s
  · exact ⟨hL.imp fun h => by simp only [Side.sign]; linarith,
      hR.imp fun h => by simp only [Side.sign]; linarith⟩
  · exact ⟨hR.imp fun h => by simp only [Side.sign]; linarith,
      hL.imp fun h => by simp only [Side.sign]; linarith⟩

theorem behind_sign {v : Word} (hv : v.ordered) {s : Side} {x : ℝ} (hx : 0 < s.sign * x) :
    ∀ m ∈ behind v s x, s.sign * m.1 ≤ 0 := by
  intro m hm
  unfold behind at hm
  rcases List.mem_cons.1 hm with rfl | hm
  · simp
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    obtain ⟨-, hq⟩ := List.mem_filter.1 (List.mem_reverse.1 hp)
    have h := (of_decide_eq_true hq).2
    change s.sign * (p.1 - x) ≤ 0
    rw [mul_sub]; linarith
  rcases List.mem_cons.1 hm with rfl | hm
  · change s.sign * (-x) ≤ 0
    rw [mul_neg]; linarith
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    have h := (sign_marks hv s).2 p (List.mem_filter.1 hp).1
    change s.sign * (p.1 - x) ≤ 0
    rw [mul_sub]; linarith

theorem behind_pairwise {v : Word} (hv : v.ordered) {s : Side} {x : ℝ} (hx : 0 < s.sign * x) :
    (behind v s x).Pairwise (fun a b => s.sign * b.1 ≤ s.sign * a.1) := by
  obtain ⟨hW, hO⟩ := pairwise_marks hv s
  have hsg := behind_sign hv hx
  unfold behind at hsg ⊢
  refine List.pairwise_cons.2 ⟨fun m hm => ?_, ?_⟩
  · have h := hsg m (List.mem_cons_of_mem _ hm)
    simpa using h
  refine List.pairwise_append.2 ⟨?_, List.pairwise_cons.2 ⟨fun m hm => ?_, ?_⟩, fun a ha b hb => ?_⟩
  · refine List.pairwise_map.2 (List.pairwise_reverse.2 ((hW.filter _).imp fun h => ?_))
    change s.sign * (_ - x) ≤ s.sign * (_ - x)
    rw [mul_sub, mul_sub]; linarith
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    have h := (sign_marks hv s).2 p (List.mem_filter.1 hp).1
    change s.sign * (p.1 - x) ≤ s.sign * (-x)
    rw [mul_sub, mul_neg]; linarith
  · refine List.pairwise_map.2 ((hO.filter _).imp fun h => ?_)
    change s.sign * (_ - x) ≤ s.sign * (_ - x)
    rw [mul_sub, mul_sub]; linarith
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    obtain ⟨-, hq⟩ := List.mem_filter.1 (List.mem_reverse.1 hp)
    have h1 := (of_decide_eq_true hq).1
    rcases List.mem_cons.1 hb with rfl | hb
    · change s.sign * (-x) ≤ s.sign * (p.1 - x)
      rw [mul_sub, mul_neg]; linarith
    · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hb
      have h2 := (sign_marks hv s).2 q (List.mem_filter.1 hq').1
      change s.sign * (q.1 - x) ≤ s.sign * (p.1 - x)
      rw [mul_sub, mul_sub]; linarith

theorem rawWord_ordered {k : ℝ} {v v' : Word} (hv : v.ordered) {s : Side} {x : ℝ}
    (hx : 0 < s.sign * x) (hc : (root k v' x).ordered) : (rawWord k v v' s x).ordered := by
  have hs := behind_sign hv hx
  have hp := List.pairwise_iff_get.1 (behind_pairwise hv hx)
  cases s
  · refine ⟨hc.1, hc.2.1, fun i j h => ?_, fun i => ?_⟩
    · rcases eq_or_lt_of_le h with rfl | h
      · exact le_rfl
      have := hp i j h
      simp only [Side.sign] at this
      change ((behind v .left x).get i).1 ≤ ((behind v .left x).get j).1
      linarith
    · have := hs _ (List.get_mem (behind v .left x) i)
      simp only [Side.sign] at this
      change 0 ≤ ((behind v .left x).get i).1
      linarith
  · refine ⟨fun i j h => ?_, fun i => ?_, hc.2.2.1, hc.2.2.2⟩
    · rcases eq_or_lt_of_le h with rfl | h
      · exact le_rfl
      have := hp i j h
      simp only [Side.sign] at this
      change ((behind v .right x).get j).1 ≤ ((behind v .right x).get i).1
      linarith
    · have := hs _ (List.get_mem (behind v .right x) i)
      simp only [Side.sign] at this
      change ((behind v .right x).get i).1 ≤ 0
      linarith

end IGBlueprint.Lib.N8_4
