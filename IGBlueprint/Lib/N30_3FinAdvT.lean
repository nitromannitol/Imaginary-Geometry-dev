import IGBlueprint.Lib.N30_3FinDefs
import IGBlueprint.Lib.N25_1FinReplay

/-!
# Node 30.3, `AdvStep`: the truncated cuts

`T g m q` is the greatest of the times `m k`, `k < q`, for which `g k` holds, as a cut (`.seed` if there
is none). `tr g e c q` cuts `c` at the greatest of the exits `e k`. `out_iff`, `exit_eq`: the exit of a
window is read from the ray stopped at a time after it. `seen_sub_iff`, `seen_sub_closure`: a front and
the exit time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_3FinAdv

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_2Cpl

/-! ### The greatest of some times -/

/-- The cut is not after `s`. -/
def Bef (c : RayCut) (s : ℝ) : Prop := c = .seed ∨ tcv c ≤ s

/-- The later of a cut and a time. -/
def jn (c : RayCut) (s : ℝ) : RayCut := .cut (if c = .seed then s else max (tcv c) s)

/-- The greatest of the times `m k`, `k < q`, with `g k`. -/
def T (g : ℕ → Prop) (m : ℕ → ℝ) : ℕ → RayCut
  | 0 => .seed
  | q + 1 => if g q then jn (T g m q) (m q) else T g m q

variable {g : ℕ → Prop} {m m' e : ℕ → ℝ} {q : ℕ} {c : RayCut} {s t : ℝ}

theorem T_succ (g : ℕ → Prop) (m : ℕ → ℝ) (q : ℕ) :
    T g m (q + 1) = if g q then jn (T g m q) (m q) else T g m q := rfl

theorem bef_jn : Bef (jn c t) s ↔ Bef c s ∧ t ≤ s := by
  unfold Bef jn
  by_cases h : c = .seed
  · simp [h, tcv]
  · simp [h, tcv]

theorem T_ne_full (g : ℕ → Prop) (m : ℕ → ℝ) (q : ℕ) : T g m q ≠ .full := by
  induction q with
  | zero => simp [T]
  | succ q ih =>
    unfold T
    split_ifs
    · simp [jn]
    · exact ih

theorem T_seed_iff : T g m q = .seed ↔ ∀ k < q, ¬ g k := by
  induction q with
  | zero => simp [T]
  | succ q ih =>
    unfold T
    split_ifs with h
    · exact ⟨fun h1 => by simp [jn] at h1, fun h1 => absurd h (h1 q q.lt_succ_self)⟩
    · rw [ih]
      exact ⟨fun h1 k hk => (Nat.lt_succ_iff_lt_or_eq.1 hk).elim (h1 k) fun e => e ▸ h,
        fun h1 k hk => h1 k (hk.trans q.lt_succ_self)⟩

theorem T_bef_iff : Bef (T g m q) s ↔ ∀ k < q, g k → m k ≤ s := by
  induction q with
  | zero => simp [T, Bef]
  | succ q ih =>
    have hs : (∀ k < q + 1, g k → m k ≤ s) ↔ (∀ k < q, g k → m k ≤ s) ∧ (g q → m q ≤ s) :=
      ⟨fun h => ⟨fun k hk => h k (hk.trans q.lt_succ_self), h q q.lt_succ_self⟩, fun h k hk =>
        (Nat.lt_succ_iff_lt_or_eq.1 hk).elim (h.1 k) fun e => e ▸ h.2⟩
    rw [hs, ← ih, T_succ]
    split_ifs with h
    · rw [bef_jn]; simp [h]
    · simp [h]

theorem T_congr (h : ∀ k < q, g k → m k = m' k) : T g m q = T g m' q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    unfold T
    rw [ih fun k hk => h k (hk.trans q.lt_succ_self)]
    split_ifs with h1
    · rw [h q q.lt_succ_self h1]
    · rfl

/-! ### Truncation -/

/-- The cut `c`, truncated at the greatest of the times `e k`, `k < q`, with `g k`. -/
def tr (g : ℕ → Prop) (e : ℕ → ℝ) (c : RayCut) (q : ℕ) : RayCut :=
  if c = .seed then .seed else T g (fun k => min (tcv c) (e k)) q

theorem tr_of_ne (hc : c ≠ .seed) : tr g e c q = T g (fun k => min (tcv c) (e k)) q := ite_eq_right hc

theorem tr_ne_full (g : ℕ → Prop) (e : ℕ → ℝ) (c : RayCut) (q : ℕ) : tr g e c q ≠ .full := by
  unfold tr
  split_ifs
  · simp
  · exact T_ne_full _ _ _

theorem tr_seed_iff : tr g e c q = .seed ↔ c = .seed ∨ ∀ k < q, ¬ g k := by
  unfold tr
  split_ifs with h
  · simp [h]
  · rw [T_seed_iff]; simp [h]

theorem tr_bef_iff : Bef (tr g e c q) s ↔ ∀ k < q, g k → Bef c s ∨ e k ≤ s := by
  unfold tr
  split_ifs with h
  · simp [h, Bef]
  · rw [T_bef_iff]; simp [Bef, h, min_le_iff]

/-- The truncated cut is not later. -/
theorem tr_le (h : tr g e c q ≠ .seed) : tcv (tr g e c q) ≤ tcv c :=
  (tr_bef_iff.2 fun _ _ _ => Or.inl (Or.inr le_rfl)).resolve_left h

/-- A truncation at more exits does not matter. -/
theorem tr_tr : tr g e (tr g e c (q + 1)) q = tr g e c q := by
  by_cases hc : c = .seed
  · simp [tr, hc]
  by_cases h1 : tr g e c (q + 1) = .seed
  · have h2 := (tr_seed_iff.1 h1).resolve_left hc
    rw [h1, tr_seed_iff.2 (Or.inl rfl), tr_seed_iff.2 (Or.inr fun k hk => h2 k (hk.trans q.lt_succ_self))]
  have h3 := tr_le h1
  have h4 : ∀ k < q + 1, g k → min (tcv c) (e k) ≤ tcv (tr g e c (q + 1)) := T_bef_iff.1 (by
    rw [← tr_of_ne hc]; exact Or.inr le_rfl)
  rw [tr_of_ne h1, tr_of_ne hc (q := q)]
  exact T_congr fun k hk hg => le_antisymm (min_le_min_right _ h3)
    (le_min (h4 k (hk.trans q.lt_succ_self) hg) (min_le_right _ _))

theorem tr_succ_neg (h : ¬ g q) : tr g e c (q + 1) = tr g e c q := by
  unfold tr
  split_ifs
  · rfl
  · show (if g q then _ else _) = _
    rw [ite_eq_right h]

/-- No change if the truncated cut has reached the exit. -/
theorem tr_succ_late (h : tr g e c q ≠ .seed) (hl : e q ≤ tcv (tr g e c q)) :
    tr g e c (q + 1) = tr g e c q := by
  by_cases hg : g q
  · have hc : c ≠ .seed := fun hc => h (tr_seed_iff.2 (Or.inl hc))
    rw [tr_of_ne hc (q := q + 1), T_succ, ite_eq_left hg, ← tr_of_ne hc]
    unfold jn
    rw [ite_eq_right h, max_eq_left ((min_le_right _ _).trans hl)]
    have h2 := tr_ne_full g e c q
    generalize tr g e c q = c' at h h2
    cases c' with
    | seed => exact absurd rfl h
    | full => exact absurd rfl h2
    | cut a => rfl
  · exact tr_succ_neg hg

/-- After a step the cut is a time before the exit. -/
theorem tr_succ_early (hc : c ≠ .seed) (hg : g q) (h : Bef (tr g e c q) (e q)) :
    tr g e c (q + 1) ≠ .seed ∧ tcv (tr g e c (q + 1)) ≤ e q := by
  have h1 : tr g e c (q + 1) ≠ .seed := fun h1 =>
    (tr_seed_iff.1 h1).elim hc fun h2 => h2 q q.lt_succ_self hg
  refine ⟨h1, (tr_bef_iff.2 fun k hk hk' => ?_).resolve_left h1⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h2 | rfl
  · exact tr_bef_iff.1 h k h2 hk'
  · exact Or.inr le_rfl

/-- A cut before one of the exits is reached. -/
theorem tr_full (hf : c ≠ .full) (hg : g q) (h : Bef c (e q)) {q' : ℕ} (hq : q < q') :
    tr g e c q' = c := by
  by_cases hc : c = .seed
  · rw [hc]; exact tr_seed_iff.2 (Or.inl rfl)
  have h1 : tr g e c q' ≠ .seed := fun h1 => (tr_seed_iff.1 h1).elim hc fun h2 => h2 q hq hg
  have h2 := tr_le h1
  have h3 : ∀ k < q', g k → min (tcv c) (e k) ≤ tcv (tr g e c q') := T_bef_iff.1 (by
    rw [← tr_of_ne hc]; exact Or.inr le_rfl)
  have h4 := h3 q hq hg
  rw [min_eq_left (h.resolve_left hc)] at h4
  have h5 := le_antisymm h2 h4
  have h6 := tr_ne_full g e c q'
  generalize tr g e c q' = c' at h1 h5 h6
  cases c' with
  | seed => exact absurd rfl h1
  | full => exact absurd rfl h6
  | cut a =>
    cases c with
    | seed => exact absurd rfl hc
    | full => exact absurd rfl hf
    | cut b => exact congrArg RayCut.cut h5

/-! ### Measurability -/

theorem measurable_T {α : Type} [MeasurableSpace α] {g : ℕ → α → Prop} {m : ℕ → α → ℝ}
    (hg : ∀ k, MeasurableSet {a | g k a}) (hm : ∀ k, Measurable (m k)) (q : ℕ) :
    Measurable fun a => T (fun k => g k a) (fun k => m k a) q := by
  induction q with
  | zero => exact measurable_const
  | succ q ih =>
    refine Measurable.ite (hg q) (measurable_cutOf.comp ?_) ih
    exact Measurable.ite (ih measurableSet_seed) (hm q) ((measurable_tcv.comp ih).max (hm q))

/-! ### The exit of a window -/

/-- A level of the ray which contains the window. -/
def lvl (V W : Window) : ℕ := Classical.epsilon fun n => points W ⊆ points (exhauster V n)

variable {p : Seed} {V W : Window} {r : Ray}

theorem lvl_spec (h : Rg p V r) (hW : exitWindow W V) : points W ⊆ points (exhauster V (lvl V W)) := by
  obtain ⟨n, hn⟩ := exists_level h.ex hW.2.2
  exact Classical.epsilon_spec (p := fun n => points W ⊆ points (exhauster V n))
    ⟨n, subset_closure.trans hn⟩

/-- The exit time of the window. -/
def xt (V W : Window) (r : Ray) : ℝ := (r (lvl V W)).exitTime W

theorem xt_eq (h : Rg p V r) (hW : exitWindow W V) : (Ray.stop V W r).exitTime W = xt V W r := by
  rw [h.stop_eq hW.1 hW.2.2 (lvl_spec h hW)]
  exact (h.adm _).exitTime_restrict hW.1 (lvl_spec h hW)

theorem good_addIndex {a : PlaneRay} (h : a ∈ Good) (j : ℤ) : a.addIndex j ∈ Good :=
  ⟨h.1.add continuous_const, h.2.1, h.2.2⟩

/-- The ray stopped at `t` leaves the window if and only if the exit is not after `t`. -/
theorem out_iff (h : Rg p V r) (hW : exitWindow W V) (t : ℝ) (j : ℤ) :
    ((r (lvl V W)).absolute t).addIndex j ∈ Out W ↔ xt V W r ≤ t := by
  have ha := h.adm (lvl V W)
  constructor
  · rintro ⟨-, s, hs⟩
    exact (exitTime_le hW.1 ha.tendsto hs).trans (min_le_left _ _)
  · intro ht
    refine ⟨good_addIndex (good_absolute ha.good t) j, xt V W r, ?_⟩
    show (r (lvl V W)).η (min t (xt V W r)) ∉ points W
    rw [min_eq_right ht]
    exact (ha.leaves_sub hW.1 (lvl_spec h hW)).1

theorem exit_eq (h : Rg p V r) (hW : exitWindow W V) {t : ℝ} (j : ℤ) (ht : xt V W r ≤ t) :
    (((r (lvl V W)).absolute t).addIndex j).exitTime W = xt V W r :=
  (exitTime_congr (SamePast.absolute (r (lvl V W)) t) ((h.adm _).leaves_sub hW.1 (lvl_spec h hW)) ht :)

theorem trace_stop (h : Rg p V r) (hW : exitWindow W V) {s : ℝ} {n : ℕ} (hs : s ≤ Ray.endTime V r n)
    (ht : s ≤ xt V W r) : (r n).trace s = (Ray.stop V W r).trace s := by
  obtain ⟨n', hn, hn', -, -⟩ := h.level hW.1 hW.2.2 n
  rw [(SamePast.absolute (Ray.stop V W r) s).trace le_rfl,
    h.stop_absolute hW.1 hW.2.2 (by rw [xt_eq h hW]; exact ht) hn', ← h.level_absolute hn hs,
    ← (SamePast.absolute (r n) s).trace le_rfl]

variable {U : Window} {z : ℂ}

theorem front_eq (h : Rg p (around U z) r) (s : ℝ) : (Ray.front U z r s).finiteTrace =
    (· + z) '' (r (clockLevel (around U z) r s)).trace s :=
  front_finiteTrace (h.adm _).continuous_η (h.adm _).tendsto

/-- A front lies in the window if and only if it ends before the exit. -/
theorem seen_sub_iff (h : Rg p (around U z) r) (hW : exitWindow W (around U z)) {s : ℝ}
    (hs : Ray.live (around U z) r s) :
    (Ray.front U z r s).finiteTrace ⊆ (· + z) '' points W ↔ s < xt (around U z) W r := by
  rw [front_eq h, image_subset_image_iff (add_left_injective z)]
  constructor
  · intro h1
    rw [← xt_eq h hW]
    exact h.lt_of_trace_sub hW.1 hW.2.2 (Rg.clock_le hs) h1
  · intro h1
    rw [trace_stop h hW (Rg.clock_le hs) h1.le]
    rintro w (rfl | ⟨u, hu, rfl⟩)
    · exact hW.1
    · exact (h.adm_stop hW.1 hW.2.2).leaves.2 u (by rw [xt_eq h hW]; exact lt_of_le_of_lt hu h1)

theorem seen_sub_closure (h : Rg p (around U z) r) (hW : exitWindow W (around U z)) {s : ℝ}
    (hs : Ray.live (around U z) r s) (h1 : s ≤ xt (around U z) W r) :
    (Ray.front U z r s).finiteTrace ⊆ (· + z) '' closure (points W) := by
  rw [front_eq h]
  exact image_mono (h.trace_sub hW.1 hW.2.2 (Rg.clock_le hs) (by rw [xt_eq h hW]; exact h1))

end IGBlueprint.Lib.N30_3FinAdv
