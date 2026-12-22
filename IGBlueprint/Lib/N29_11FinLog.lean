import IGBlueprint.Lib.N29_11FinSide
import IGBlueprint.Lib.N28_4FinRay
import IGBlueprint.Lib.N23_1SimpleLift

/-!
# Node 29.11: the plane, deterministic part

`line e i`: the lifts of a nice ray in the log plane about its seed. `exists_log`: a lift of a path
which misses the seed. `side_of_cr`: a path which obeys the contact rule of equal angles with a ray
lies on one closed side of each lift. `few_of_rules`: hence it crosses a ray of another angle from
the same seed at most once.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N29_11Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet LocallyOneSided)

/-! ### Lifts of a ray -/

theorem gen_of_nice {e : PlaneRay} (h : Nice e) : e.generated := fun T => (h.full.can.2 T).1

theorem logProps {e : PlaneRay} (h : Nice e) : N29_1.LogProps e where
  cont := h.cont
  zero := Starts.tendsto h.full.st
  infty := h.top
  tip := fun t => ((gen_of_nice h t).2.2.2 t le_rfl).2.1
  ne := fun t => ((h.ord t).2.2 t le_rfl).1
  lift := fun T => (h.ord T).2.1

/-- The lift of index `i`. -/
def line (e : PlaneRay) (i : ℤ) : ℝ → ℂ := fun t => deck i (e.tipLog t)

theorem line_deck (e : PlaneRay) (i : ℤ) (t : ℝ) : line e i t = deck i (line e 0 t) := by
  unfold line deck; push_cast; ring

theorem line_add (e : PlaneRay) (i n : ℤ) (t : ℝ) :
    line e (i + n) t = line e i t + fullTurn * n * Complex.I := by
  unfold line deck; push_cast; ring

theorem properLine {e : PlaneRay} (h : Nice e) (i : ℤ) : ProperLine (line e i) := by
  have hl := logProps h
  have hc := N29_1.continuous_tipLog (gen_of_nice h) hl.ne
  have hre : Complex.re ∘ line e i = Complex.re ∘ e.tipLog :=
    funext fun t => N29_1.re_deck i _
  refine ⟨?_, fun a b hab => N29_1.injective_tipLog hl hc (add_right_cancel hab), ?_, ?_⟩
  · exact hc.add continuous_const
  · rw [hre]; exact N29_1.tendsto_re_tipLog_atBot hl
  · rw [hre]; exact N29_1.tendsto_re_tipLog_atTop hl

theorem prj_line {e : PlaneRay} (h : Nice e) (i : ℤ) (z : ℂ) : prj z (line e i) = pos e z := by
  funext t
  show Complex.exp (deck i (e.tipLog t)) + z = e.η t + z
  rw [N29_1.exp_deck, N29_1.exp_tipLog ((logProps h).tip t) ((logProps h).ne t)]

/-! ### Lifts of a path -/

theorem exists_log {y : ℝ → ℂ} {z : ℂ} (hy : Continuous y) (hz : ∀ t, y t ≠ z) :
    ∃ b : ℝ → ℂ, Continuous b ∧ prj z b = y := by
  obtain ⟨b, hc, hb⟩ := N23_1.exists_logLift (hy.sub continuous_const) fun t => sub_ne_zero.2 (hz t)
  exact ⟨b, hc, funext fun t => by
    show Complex.exp (b t) + z = y t
    rw [hb]; exact sub_add_cancel _ _⟩

/-! ### The equal angle -/

/-- **One closed side.** A path which obeys the rule of equal angles with a line. -/
theorem side_of_cr {f b : ℝ → ℂ} (hf : ProperLine f) (hb : Continuous b) {z v w : ℂ}
    (hx : Ridge (prj z f) v) (hy : Ridge (prj z b) w)
    (hc : ∀ s t, prj z f s = prj z b t → CR (prj z f) (prj z b) s t) :
    range b ⊆ closure (upSet f) ∨ range b ⊆ closure (downSet f) := by
  have hrun : ∀ s t, f s = b t → Co (prj z f) (prj z b) s t → ∀ r, t ≤ r → b r ∈ range f :=
    fun s t hst h => mem_of_mat hf.cont hb hst (mat_of_rule hx hy hc h)
  refine one_side hf hb (fun s t hst => ?_) fun u v huv h => ?_
  · rcases (hc s t (prj_eq hst)).side with h | ⟨e, F, hF, h⟩
    · exact Or.inr (hrun s t hst h)
    · refine Or.inl ⟨fun q => F.F (Complex.exp q + z),
        N29_1.projectStraightChart (a := (⟨univ, f, fun _ _ => 0, 0⟩ : Passage)) hF, ?_⟩
      cases e
      · left
        filter_upwards [h] with u hu
        change 0 ≤ -(-1 : ℝ) * (F.F (Complex.exp (b u) + z)).im at hu
        simpa using hu
      · right
        filter_upwards [h] with u hu
        change 0 ≤ -(1 : ℝ) * (F.F (Complex.exp (b u) + z)).im at hu
        linarith
  · obtain ⟨t, ht, s, hs, h1⟩ := exists_run hf hb hy.arc huv h
    exact fun r hr => hrun s t hs (h1.resolve_right (hc s t (prj_eq hs)).norev) r (ht.2.trans hr)

/-! ### The order of the lifts of two rays from one seed -/

section Order

variable {e e' : PlaneRay}

theorem down_shift (he : Nice e) (i n : ℤ) (q : ℂ) :
    q + fullTurn * n * Complex.I ∈ downSet (line e (i + n)) ↔ q ∈ downSet (line e i) := by
  refine (N29_1.sides_translate (properLine he i) (properLine he (i + n))
    (w := fullTurn * n * Complex.I) ?_ q).2
  rw [← range_comp]
  exact congrArg range (funext fun t => line_add e i n t)

/-- The lifts of `e` and `e'` alternate. -/
def Alt (e e' : PlaneRay) (d : ℤ) : Prop :=
  ∀ m : ℤ, downSet (line e' m) ⊆ downSet (line e (m + d)) ∧
    downSet (line e (m + d)) ⊆ downSet (line e' (m + 1))

theorem alt_of_between (he : Nice e) (he' : Nice e') {i j : ℤ}
    (h : range (line e i) ⊆ closure (upSet (line e' j)) ∩ closure (downSet (line e' (j + 1)))) :
    Alt e e' (i - j) := by
  have h1 := down_sub_of_up (properLine he' j) (properLine he i) fun q hq => (h hq).1
  have h2 := down_sub_of_down (properLine he i) (properLine he' (j + 1)) fun q hq => (h hq).2
  intro m
  set n := m - j with hn
  have hkey : ∀ q : ℂ, q = (q - fullTurn * n * Complex.I) + fullTurn * n * Complex.I :=
    fun q => by ring
  have e1 : m = j + n := by omega
  have e2 : m + (i - j) = i + n := by omega
  have e3 : m + 1 = j + 1 + n := by omega
  constructor
  · intro q hq
    rw [e1, hkey q, down_shift he'] at hq
    rw [e2, hkey q, down_shift he]
    exact h1 hq
  · intro q hq
    rw [e2, hkey q, down_shift he] at hq
    rw [e3, hkey q, down_shift he']
    exact h2 hq

theorem Alt.mono {d : ℤ} (h : Alt e e' d) : Monotone fun m : ℤ => downSet (line e' m) :=
  monotone_int_of_le_succ fun m => (h m).1.trans (h m).2

/-- A path between two consecutive lifts of `e'` is on one closed side of all lifts of `e` but one. -/
theorem Alt.sides (he : Nice e) (he' : Nice e') {d c : ℤ} (h : Alt e e' d) {b : ℝ → ℂ}
    (hb : range b ⊆ closure (upSet (line e' c)) ∩ closure (downSet (line e' (c + 1)))) (i : ℤ)
    (hi : i ≠ c + d) : range b ⊆ closure (upSet (line e i)) ∨
      range b ⊆ closure (downSet (line e i)) := by
  have e1 : i - d + d = i := by ring
  rcases lt_or_gt_of_ne hi with h1 | h1
  · left
    have h2 : downSet (line e i) ⊆ downSet (line e' c) := by
      have h3 := (h (i - d)).2
      rw [e1] at h3
      exact h3.trans (h.mono (by omega))
    exact fun q hq => closure_mono (up_sub (properLine he i) (properLine he' c) h2) (hb hq).1
  · right
    have h2 : downSet (line e' (c + 1)) ⊆ downSet (line e i) := by
      have h3 := (h (i - d)).1
      rw [e1] at h3
      exact (h.mono (show c + 1 ≤ i - d by omega)).trans h3
    exact fun q hq => closure_mono h2 (hb hq).2

/-- The lifts of the two rays are on closed sides of each other. -/
theorem Alt.sides_self (he : Nice e) (he' : Nice e') {d : ℤ} (h : Alt e e' d) (i : ℤ) :
    range (line e' 0) ⊆ closure (upSet (line e i)) ∨
      range (line e' 0) ⊆ closure (downSet (line e i)) := by
  have e1 : i - d + d = i := by ring
  have h0 := (properLine he' 0).subset_closure_sides
  rcases lt_or_ge (i - d) 0 with h1 | h1
  · left
    have h2 : downSet (line e i) ⊆ downSet (line e' 0) := by
      have h3 := (h (i - d)).2
      rw [e1] at h3
      exact h3.trans (h.mono (by omega))
    exact fun q hq => closure_mono (up_sub (properLine he i) (properLine he' 0) h2) (h0 hq).1
  · right
    have h2 : downSet (line e' 0) ⊆ downSet (line e i) := by
      have h3 := (h (i - d)).1
      rw [e1] at h3
      exact (h.mono h1).trans h3
    exact fun q hq => closure_mono h2 (h0 hq).2

end Order

/-! ### The count -/

/-- Rays of different angles from one seed do not cross. -/
theorem none_of_alt {e e' : PlaneRay} (he : Nice e) (he' : Nice e') {d : ℤ} (h : Alt e e' d) (z : ℂ)
    (s t : ℝ) : ¬ XP (pos e z) (pos e' z) s t := by
  rw [← prj_line he 0, ← prj_line he' 0]
  exact empty_of_sides (fun i => properLine he i) (fun i t => line_deck e i t)
    (properLine he' 0).cont (h.sides_self he he') s t

/-- **At most one crossing.** The path `y` obeys the rule of equal angles with `e'` and the rule of
different angles with `e`, both from the seed `z`. -/
theorem few_of_rules {e e' : PlaneRay} (he : Nice e) (he' : Nice e') {d : ℤ} (h : Alt e e' d)
    {y : ℝ → ℂ} {z w : ℂ} (hy : Ridge y w) (hyz : ∀ t, y t ≠ z)
    (hc : ∀ s t, pos e' z s = y t → CR (pos e' z) y s t) {k D : ℝ}
    (hn : ∀ s t, pos e z s = y t → NR k D (pos e z) y s t) :
    {q : ℝ × ℝ | XP (pos e z) y q.1 q.2}.Subsingleton := by
  obtain ⟨b, hb, rfl⟩ := exists_log hy.cont hyz
  have hs : ∀ i, range b ⊆ closure (upSet (line e' i)) ∨ range b ⊆ closure (downSet (line e' i)) :=
    fun i => side_of_cr (z := z) (properLine he' i) hb (by rw [prj_line he']; exact he'.ridge z) hy
      (by rw [prj_line he']; exact hc)
  obtain ⟨c, hbc⟩ := N29_1.exists_between (F := line e') (fun i => properLine he' i)
    (c := fullTurn) (by unfold fullTurn; positivity)
    (fun i t => by unfold line deck; push_cast; ring) (B := range b) ⟨b 0, 0, rfl⟩ hs
  rw [← prj_line he 0] at hn ⊢
  exact subsingleton_of_sides (fun i => properLine he i) (fun i t => line_deck e i t) hb hy.arc hn
    (c + d) (fun i hi => h.sides he he' hbc i hi)

end IGBlueprint.Lib.N29_11Fin
