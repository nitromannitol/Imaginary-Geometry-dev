import IGBlueprint.Lib.N9_3FinCount
import IGBlueprint.Lib.N8_1FinWall

/-!
# Node 9.3: the size of the remaining wall

The remaining wall of a pass has at most `4 n + 9` steps when the wall of the pass has `n` steps
(`remaining_length`), and its values are bounded by the bound of the wall (`remaining_val`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N9_3Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin

/-- The number of force points of a word. -/
def size (w : Word) : ℕ := w.left.length + w.right.length

theorem breaks_card (w : Word) : w.breaks.card ≤ size w + 1 := by
  unfold Word.breaks size
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (List.toFinset_card_le _).trans (le_of_eq ?_)
  simp

theorem size_pushed (w : Word) (W : ℝ → ℝ) (t : ℝ) : size (pushed w W t) = size w := by
  simp [size, pushed]

theorem size_root (w : Word) (k x : ℝ) : size (w.atNewRoot k x) ≤ size w + 3 := by
  have h1 : size (w.atNewRoot k x) = InteractingSLE.flowLineNL (w.heights k) w.breaks x +
      InteractingSLE.flowLineNR (w.heights k) w.breaks x := by
    unfold size Word.atNewRoot Steps.word
    simp only [List.length_ofFn]
  rw [h1]
  unfold InteractingSLE.flowLineNL InteractingSLE.flowLineNR
  set J := InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (w.heights k) w.breaks
  have h2 : (J.filter (· < x)).card + (J.filter (x < ·)).card ≤ J.card := by
    rw [← Finset.card_union_of_disjoint]
    · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    · refine Finset.disjoint_filter.2 fun y _ h h' => lt_irrefl y (h.trans h')
  have h3 : J.card ≤ w.breaks.card := Finset.card_le_card (Finset.filter_subset _ _)
  have h4 := breaks_card w
  omega

theorem size_begin (k : ℝ) (s : Side) {u : Wall} (hu : u.valid) :
    size (passWord k s u) = u.steps.length + 2 := by
  unfold size passWord
  rw [change_steps hu]
  cases s <;> simp [Side.select, Wall.marks]
  omega

variable {p : Pass}

theorem size_step {k : ℝ} {s : Side} {c : Cursor} (hc : c.done = false)
    (hfit : c.w.ready → Fit s c.w (sampleStage (k, c.w, c.h))) (hl : ¬ isLast k s c) :
    size (c.step k s).w ≤ size c.w + 3 := by
  unfold isLast at hl
  unfold Cursor.step
  rw [hc]
  simp only [Bool.false_eq_true, ite_false]
  by_cases hr : c.w.ready
  · simp only [hr, ite_true] at hl ⊢
    unfold Cursor.activeStep
    simp only [hl, ite_false]
    obtain ⟨x, -, hw, -⟩ := (hfit hr).stop_at (lt_top_iff_ne_top.2 hl)
    rw [hw, size_pushed]
    omega
  · simp only [hr, ite_false] at hl ⊢
    unfold Cursor.connect
    simp only [hl, ite_false]
    exact size_root _ _ _

theorem size_cursor (hu : p.data.valid) (hR : Regular p) (n : ℕ)
    (h : (p.cursor n).done = false) :
    size (p.cursor n).w ≤ p.data.steps.length + 2 + 3 * n := by
  induction n with
  | zero => exact (size_begin p.k p.side hu).le
  | succ n ih =>
    have h0 := not_done_of_succ h
    have h1 := size_step h0 (hR n h0) (not_last h)
    rw [← cursor_succ] at h1
    have := ih h0
    omega

/-- The last heights are locally constant off few points. -/
theorem last_const {k : ℝ} {s : Side} {c : Cursor}
    (hfit : c.w.ready → Fit s c.w (sampleStage (k, c.w, c.h))) (hl : isLast k s c) :
    ∃ J : Finset ℝ, J.card ≤ size c.w + 2 ∧
      ∀ y ∉ J, ∀ᶠ z in 𝓝 y, lastHeights k s c z = lastHeights k s c y := by
  unfold isLast at hl
  unfold lastHeights
  by_cases hr : c.w.ready
  · simp only [hr, ite_true] at hl ⊢
    have hF := hfit hr
    have hfin : (sampleStage (k, c.w, c.h)).path.finish = pole :=
      StrongMarkov.path_finish' hF.gen hl
    obtain ⟨-, h1⟩ := side1_incident hF.walk hF.simple hfin
    set r := incident (sampleStage (k, c.w, c.h)).path s.opp.sign with hrd
    refine ⟨_, ?_, N4_5PointMean.piecewiseConstant_heights h1.chord k c.w⟩
    set T : Finset ℝ := (N4_5J.changes_finite h1.chord c.w).toFinset
    have h2 : T ⊆ insert 0 (T.erase 0) := fun x hx => by
      by_cases h : x = 0
      · exact Finset.mem_insert.2 (Or.inl h)
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h, hx⟩)
    have h3 : (T.erase 0).card ≤
        c.w.breaks.card := by
      have hsp : ∀ x ∈ T.erase 0,
          x ∈ r.side.ray ∧ r.atReal x ∈ c.w.marks := by
        intro x hx
        obtain ⟨hx0, hx⟩ := Finset.mem_erase.1 hx
        exact ((Set.Finite.mem_toFinset _).1 hx).resolve_left hx0
      refine Finset.card_le_card_of_injOn r.atReal (fun x hx => ?_) fun x hx y hy e => ?_
      · have h4 := (hsp x hx).2
        show r.atReal x ∈ c.w.breaks
        unfold Word.breaks
        rcases h4 with h4 | ⟨i, h4⟩ | ⟨i, h4⟩
        · exact Finset.mem_insert.2 (Or.inl h4)
        · refine Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2
            ⟨c.w.left.get i, List.mem_append.2 (Or.inl (List.get_mem _ _)), h4⟩))
        · refine Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2
            ⟨c.w.right.get i, List.mem_append.2 (Or.inr (List.get_mem _ _)), h4⟩))
      · have key : ∀ z ∈ r.side.ray, r.chart (realPt z) = realPt (r.atReal z) := by
          intro z hz
          rw [h1.side] at hz
          obtain ⟨t, -, ht⟩ := h1.to_opp hz
          rw [← ht]
          congr 1
          exact (Emb.re_eq ht.symm).symm
        refine realPt_inj (h1.emb.inj (realPt_mem x) (realPt_mem y) ?_)
        rw [key x (hsp x hx).1, key y (hsp y hy).1, e]
    have h4 := (Finset.card_le_card h2).trans (Finset.card_insert_le _ _)
    have h5 := breaks_card c.w
    omega
  · simp only [hr, ite_false]
    exact ⟨c.w.breaks, (breaks_card _).trans (Nat.le_succ _), fun y hy => breaks_valid c.w k y hy⟩

/-! ### Jumps of a wall -/

theorem val_left (u : Wall) (x : ℝ) : ∀ᶠ z in 𝓝[<] x, u.val z = u.prior x := by
  have h : ∀ l : Marks, ∀ᶠ z in 𝓝[<] x, (l.map fun m => if m.1 ≤ z then m.2 else 0).sum =
      (l.map fun m => if m.1 < x then m.2 else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons m l ih =>
      have h1 : ∀ᶠ z in 𝓝[<] x, (m.1 ≤ z ↔ m.1 < x) := by
        by_cases hm : m.1 < x
        · have := nhdsWithin_le_nhds (s := Iio x) (lt_mem_nhds hm)
          filter_upwards [this] with z hz
          exact ⟨fun _ => hm, fun _ => le_of_lt hz⟩
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact ⟨fun h => lt_of_le_of_lt h hz, fun h => absurd h hm⟩
      filter_upwards [ih, h1] with z hz hz'
      simp only [List.map_cons, List.sum_cons, hz]
      rw [if_congr hz' rfl rfl]
  filter_upwards [h u.steps] with z hz
  rw [val_eq, prior_eq, hz]

theorem val_jump {u : Wall} (hu : u.valid) (i : u.Idx) :
    u.val (u.pos i) = u.prior (u.pos i) + u.diff i := by
  unfold Wall.val Wall.prior
  rw [add_assoc]
  congr 1
  have h1 : u.diff i = ∑ j, if j = i then u.diff j else 0 := by simp
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : u.pos j ≤ u.pos i ↔ j ≤ i := hu.1.le_iff_le
  have h3 : u.pos j < u.pos i ↔ j < i := hu.1.lt_iff_lt
  simp only [h2, h3]
  rcases lt_trichotomy j i with h | h | h
  · simp [h, h.le, h.ne]
  · subst h; simp
  · simp [not_le.2 h, not_lt.2 h.le, h.ne']

/-- **Every step of a wall is a jump of its heights.** -/
theorem steps_le {k : ℝ} (hk : 0 < k) {s : Side} {u : Wall} (hu : u.valid) (hd : ∀ i, u.diff i ≠ 0)
    {g : ℝ → ℝ} {J : Finset ℝ} (hJ : ∀ y ∉ J, ∀ᶠ z in 𝓝 y, g z = g y) {a b : ℝ} (ha : 0 < a)
    (hS : ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, (passWord k s u).heights k y = g (a * y + b)) :
    u.steps.length ≤ J.card := by
  obtain ⟨S, hS, h⟩ := hS
  have hinj : Function.Injective fun i : u.Idx => a * (s.sign * u.pos i) + b := by
    intro i j e
    have h1 : a * (s.sign * u.pos i) = a * (s.sign * u.pos j) := by
      have e' : a * (s.sign * u.pos i) + b = a * (s.sign * u.pos j) + b := e
      linarith
    exact hu.1.injective (mul_left_cancel₀ (sign_ne s) (mul_left_cancel₀ ha.ne' h1))
  have hmem : ∀ i : u.Idx, a * (s.sign * u.pos i) + b ∈ J := by
    intro i
    by_contra hn
    have h1 := hJ _ hn
    set q := u.pos i with hq
    have hq0 : 0 < q := hu.2 i
    have hc : Tendsto (fun z : ℝ => a * (s.sign * z) + b) (𝓝 q) (𝓝 (a * (s.sign * q) + b)) := by
      have : Continuous fun z : ℝ => a * (s.sign * z) + b := by fun_prop
      exact this.tendsto q
    have hfin : ((fun z : ℝ => s.sign * z) ⁻¹' S ∪ {y : ℝ | ∃ m ∈ u.steps, m.1 = |y|}).Finite :=
      (hS.preimage fun x _ y _ e => mul_left_cancel₀ (sign_ne s) e).union (finite_steps u)
    set c := g (a * (s.sign * q) + b) with hcd
    have h2 : ∀ᶠ z in 𝓝[≠] q, s.sign * lam k * (u.val z - 1) = c := by
      have h3 : ((((fun z : ℝ => s.sign * z) ⁻¹' S ∪ {y : ℝ | ∃ m ∈ u.steps, m.1 = |y|}) \ {q})ᶜ :
          Set ℝ) ∈ 𝓝 q := (hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
      filter_upwards [nhdsWithin_le_nhds h3, nhdsWithin_le_nhds (hc.eventually h1),
        nhdsWithin_le_nhds (lt_mem_nhds hq0), self_mem_nhdsWithin] with z h4 h5 h6 h7
      have h8 : z ∉ (fun z : ℝ => s.sign * z) ⁻¹' S ∪ {y : ℝ | ∃ m ∈ u.steps, m.1 = |y|} :=
        fun h => h4 ⟨h, h7⟩
      rw [mem_union, not_or] at h8
      have h9 : |s.sign * z| = z := by
        rw [abs_mul, abs_of_pos h6]
        have : |s.sign| = 1 := by cases s <;> simp [Side.sign]
        rw [this, one_mul]
      have h10 := (passWord_heights (k := k) (s := s) hu (y := s.sign * z)
        (mul_ne_zero (sign_ne s) h6.ne') (fun m hm e => h8.2 ⟨m, hm, by
          rw [e, h9, abs_of_pos h6]⟩)).1 (by rw [← mul_assoc, sign_sq, one_mul]; exact h6)
      rw [h9] at h10
      rw [← h10, h _ h8.1, h5]
    have hl : 0 < lam k := lam_pos hk
    have hne : s.sign * lam k ≠ 0 := mul_ne_zero (sign_ne s) hl.ne'
    have hr1 : 𝓝[>] q ≤ 𝓝[≠] q := nhdsWithin_mono q fun z (hz : q < z) => hz.ne'
    have hr2 : 𝓝[<] q ≤ 𝓝[≠] q := nhdsWithin_mono q fun z (hz : z < q) => hz.ne
    obtain ⟨z, h5, h6⟩ := ((h2.filter_mono hr1).and (val_right u q)).exists
    obtain ⟨z', h7, h8⟩ := ((h2.filter_mono hr2).and (val_left u q)).exists
    rw [h6] at h5
    rw [h8] at h7
    have h9 := mul_left_cancel₀ hne (h5.trans h7.symm)
    have h10 := val_jump hu i
    rw [← hq] at h10
    exact hd i (by linarith)
  calc u.steps.length = Fintype.card u.Idx := (Fintype.card_fin _).symm
    _ ≤ J.card := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card_of_injOn _ (fun i _ => hmem i) hinj.injOn

/-- **The number of steps of the remaining wall.** -/
theorem remaining_length (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) :
    p.remaining.steps.length ≤ 4 * p.data.steps.length + 9 := by
  obtain ⟨n, h0, h1⟩ := exists_end hk hu hR
  obtain ⟨hg, -, a, b, ha, -, -, hS⟩ := end_at hk hu hR h0 h1
  obtain ⟨J, hJ, hJc⟩ := last_const (hR n h0) (last_of_done hk hu hR h0 h1)
  have h2 := steps_le hk.1 hg.2.2.2.2.2.2.1.1 hg.2.2.2.2.2.2.1.2.1 hJc ha hS
  have h3 := size_cursor hu hR n h0
  have h4 := (st_all hk hu hR n h0).2
  have h5 := count_le p.k p.side hu
  have h6 : (ahead (p.cursor 0).w p.side).card = (ahead (passWord p.k p.side p.data) p.side).card :=
    rfl
  omega

theorem remaining_val (hg : p.good) {B : ℝ} (hB : 0 ≤ B)
    (hub : ∀ r, 0 ≤ r → |p.data.val r| ≤ B) {r : ℝ} (hr : 0 ≤ r) : |p.remaining.val r| ≤ B := by
  refine val_of_ae (p := fun v => |v| ≤ B) ?_ hr
  filter_upwards [hg.2.2.2.2.2.2.1.2.2] with x hx
  rw [hx]
  unfold Pass.exposed
  split_ifs
  · exact hub _ (abs_nonneg _)
  · rwa [abs_zero]

/-! ### The turned wall -/

theorem flip_val {u : Wall} (hu : u.valid) {B : ℝ} (hub : ∀ r, 0 ≤ r → |u.val r| ≤ B) {r : ℝ}
    (hr : 0 ≤ r) : |u.flip.val r| ≤ B := by
  have hf := N8_1Fin.flip_eq hu
  have hv := (valid_iff u).1 hu
  have h1 : u.flip.val r = -u.val (if r = 0 then ((u.steps.map Prod.fst).sum) else r⁻¹) ∨
      ∃ t, 0 ≤ t ∧ u.flip.val r = -u.val t := Or.inr ?_
  · rcases h1 with h1 | ⟨t, ht, h1⟩
    · rw [h1, abs_neg]
      refine hub _ ?_
      split_ifs
      · exact List.sum_nonneg fun x hx => by
          obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
          exact (hv.2 m hm).le
      · exact inv_nonneg.2 hr
    · rw [h1, abs_neg]
      exact hub t ht
  · -- a point to the left of the marks at or beyond `1 / r`
    have h2 : ∀ t, (∀ m ∈ u.steps, m.1 ≤ t ↔ ¬ m.1⁻¹ ≤ r) → u.flip.val r = -u.val t := by
      intro t ht
      rw [hf, val_eq, val_eq, N8_1Fin.top_eq]
      simp only [List.map_map]
      have e1 : ((u.steps.reverse.map ((fun m : ℝ × ℝ => if m.1 ≤ r then m.2 else 0) ∘
          fun x : ℝ × ℝ => (x.1⁻¹, x.2))).sum) =
          (u.steps.map fun m => if m.1⁻¹ ≤ r then m.2 else 0).sum := by
        rw [List.map_reverse, List.sum_reverse]
        rfl
      rw [e1]
      have e2 : (u.steps.map fun m => if m.1 ≤ t then m.2 else 0).sum +
          (u.steps.map fun m => if m.1⁻¹ ≤ r then m.2 else 0).sum = (u.steps.map Prod.snd).sum := by
        rw [← List.sum_map_add]
        congr 1
        refine List.map_congr_left fun m hm => ?_
        by_cases h : m.1⁻¹ ≤ r
        · rw [ite_eq_left h, ite_eq_right fun h' => (ht m hm).1 h' h, zero_add]
        · rw [ite_eq_right h, ite_eq_left ((ht m hm).2 h), add_zero]
      linarith
    rcases hr.eq_or_lt with h0 | h0
    · refine ⟨(u.steps.map Prod.fst).sum, List.sum_nonneg fun x hx => ?_, h2 _ fun m hm => ?_⟩
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
        exact (hv.2 m hm).le
      · refine ⟨fun _ => by rw [← h0]; exact not_le.2 (inv_pos.2 (hv.2 m hm)), fun _ => ?_⟩
        exact List.single_le_sum (fun x hx => by
          obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
          exact (hv.2 m hm).le) _ (List.mem_map.2 ⟨m, hm, rfl⟩)
    · obtain ⟨t, ht, ht'⟩ : ∃ t, 0 ≤ t ∧ ∀ m ∈ u.steps, m.1 ≤ t ↔ m.1 < r⁻¹ := by
        have h3 : ∀ᶠ t in 𝓝[<] r⁻¹, ∀ m ∈ u.steps, m.1 ≤ t ↔ m.1 < r⁻¹ := by
          have h4 : ∀ l : Marks, ∀ᶠ t in 𝓝[<] r⁻¹, ∀ m ∈ l, m.1 ≤ t ↔ m.1 < r⁻¹ := by
            intro l
            induction l with
            | nil => simp
            | cons m l ih =>
              have h5 : ∀ᶠ t in 𝓝[<] r⁻¹, (m.1 ≤ t ↔ m.1 < r⁻¹) := by
                by_cases hm : m.1 < r⁻¹
                · filter_upwards [nhdsWithin_le_nhds (s := Iio r⁻¹) (lt_mem_nhds hm)] with z hz
                  exact ⟨fun _ => hm, fun _ => le_of_lt hz⟩
                · filter_upwards [self_mem_nhdsWithin] with z hz
                  exact ⟨fun h => lt_of_le_of_lt h hz, fun h => absurd h hm⟩
              filter_upwards [ih, h5] with t h6 h7 m' hm'
              rcases List.mem_cons.1 hm' with rfl | hm'
              · exact h7
              · exact h6 m' hm'
          exact h4 _
        obtain ⟨t, h4, h5⟩ := (h3.and (nhdsWithin_le_nhds (s := Iio r⁻¹)
          (lt_mem_nhds (inv_pos.2 h0)))).exists
        exact ⟨t, h5.le, h4⟩
      refine ⟨t, ht, h2 t fun m hm => ?_⟩
      rw [ht' m hm, not_le]
      exact lt_inv_comm₀ (hv.2 m hm) h0

end IGBlueprint.Lib.N9_3Fin
