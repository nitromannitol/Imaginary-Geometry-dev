import IGBlueprint.Lib.N11_4ScwDef
import IGBlueprint.Lib.N7_3FinLists
import IGBlueprint.Lib.N7_3FinNext

/-! # Node 11.4, the middle of a walk: a tight word is a Borel function of its readings

`word_ext`: a tight ordered word is determined by its cumulatives. `meas_word`: so a family of such words is measurable if the cumulatives are at all
rational places but finitely many (Lusin and Souslin). -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqd
open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4Scw

/-- The sum of the weights up to `r`. -/
def upTo (l : Marks) (r : ℝ) : ℝ := (l.map fun m => if |m.1| ≤ r then m.2 else 0).sum

theorem upTo_cons (a : ℝ × ℝ) (l : Marks) (r : ℝ) : upTo (a :: l) r = (if |a.1| ≤ r then a.2 else 0) + upTo l r := by
  simp [upTo]

theorem upTo_zero {l : Marks} {r : ℝ} (h : ∀ b ∈ l, r < |b.1|) : upTo l r = 0 := by
  unfold upTo
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
  exact ite_eq_right (not_le.2 (h b hb))

/-- A list with increasing places and weights other than zero is determined by its partial sums. -/
theorem list_ext : ∀ {l l' : Marks}, l.Pairwise (fun a b => |a.1| < |b.1|) → (∀ a ∈ l, a.2 ≠ 0) → l'.Pairwise (fun a b => |a.1| < |b.1|) →
    (∀ a ∈ l', a.2 ≠ 0) → (∀ r : ℝ, 0 ≤ r → upTo l r = upTo l' r) → l.map (fun a => (|a.1|, a.2)) = l'.map fun a => (|a.1|, a.2) := by
  intro l
  induction l with
  | nil =>
    intro l' _ _ h1 h2 h
    cases l' with
    | nil => rfl
    | cons b l' =>
      exfalso
      have k := h |b.1| (abs_nonneg _)
      rw [upTo_cons, ite_eq_left le_rfl, upTo_zero (List.pairwise_cons.1 h1).1] at k
      exact h2 b List.mem_cons_self (by simpa [upTo] using k.symm)
  | cons a l ih =>
    intro l' h1 h2 h1' h2' h
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 h1
    cases l' with
    | nil =>
      exfalso
      have k := h |a.1| (abs_nonneg _)
      rw [upTo_cons, ite_eq_left le_rfl, upTo_zero p1] at k
      exact h2 a List.mem_cons_self (by simpa [upTo] using k)
    | cons b l' =>
      obtain ⟨q1, q2⟩ := List.pairwise_cons.1 h1'
      have e1 : |a.1| = |b.1| := by
        rcases lt_trichotomy |a.1| |b.1| with k | k | k
        · exfalso
          have e := h |a.1| (abs_nonneg _)
          rw [upTo_cons, upTo_cons, ite_eq_left le_rfl, ite_eq_right (not_le.2 k), upTo_zero p1, upTo_zero fun c hc => k.trans (q1 c hc)] at e
          exact h2 a List.mem_cons_self (by simpa using e)
        · exact k
        · exfalso
          have e := h |b.1| (abs_nonneg _)
          rw [upTo_cons, upTo_cons, ite_eq_left le_rfl, ite_eq_right (not_le.2 k), upTo_zero q1, upTo_zero fun c hc => k.trans (p1 c hc)] at e
          exact h2' b List.mem_cons_self (by simpa using e.symm)
      have e2 : a.2 = b.2 := by
        have e := h |a.1| (abs_nonneg _)
        rw [upTo_cons, upTo_cons, ite_eq_left le_rfl, ite_eq_left e1.symm.le, upTo_zero p1, upTo_zero fun c hc => e1.trans_lt (q1 c hc)] at e
        simpa using e
      have e3 := ih p2 (fun c hc => h2 c (List.mem_cons_of_mem _ hc)) q2 (fun c hc => h2' c (List.mem_cons_of_mem _ hc)) fun r hr => by
        have e := h r hr
        rw [upTo_cons, upTo_cons, e1, e2] at e
        exact add_left_cancel e
      simp only [List.map_cons]
      rw [e3, e1, e2]

/-- What is used of the order of a word. -/
def Fine (w : Word) : Prop := Tight w ∧ ∀ s, ∀ m ∈ w.atSide s, 0 ≤ s.sign * m.1

theorem fine_of {w : Word} (h : Tight w) (ho : w.ordered) : Fine w := ⟨h, signs ho⟩

theorem word_ext {w w' : Word} (h : Fine w) (h' : Fine w') (e : ∀ s, ∀ r : ℝ, 0 ≤ r → w.cum s r = w'.cum s r) : w = w' := by
  have key : ∀ s, w.atSide s = w'.atSide s := by
    intro s
    have k := list_ext (h.1 s).1 (h.1 s).2 (h'.1 s).1 (h'.1 s).2 fun r hr => by
      have := e s r hr
      rwa [cum_list, cum_list] at this
    have back : ∀ l : Marks, (∀ m ∈ l, 0 ≤ s.sign * m.1) → (l.map fun a => (|a.1|, a.2)).map (fun a => (s.sign * a.1, a.2)) = l := by
      intro l hl
      rw [List.map_map]
      conv_rhs => rw [← List.map_id l]
      refine List.map_congr_left fun m hm => ?_
      have := hl m hm
      refine Prod.ext ?_ rfl
      show s.sign * |m.1| = m.1
      cases s
      · have k : m.1 ≤ 0 := by simp only [Side.sign] at this; linarith
        rw [abs_of_nonpos k]; simp [Side.sign]
      · have k : 0 ≤ m.1 := by simpa [Side.sign] using this
        rw [abs_of_nonneg k]; simp [Side.sign]
    rw [← back _ (h.2 s), ← back _ (h'.2 s), k]
  have hl : w.left = w'.left := key .left
  have hr : w.right = w'.right := key .right
  cases w; cases w'
  simp only at hl hr
  rw [hl, hr]

/-- A cumulative is constant to the right. -/
theorem cum_right (w : Word) (s : Side) (r : ℝ) : ∃ n : ℕ, ∀ r' : ℝ, r ≤ r' → r' < r + 1 / ((n : ℝ) + 1) → w.cum s r' = w.cum s r := by
  have key : ∀ l : Marks, ∃ n : ℕ, ∀ r' : ℝ, r ≤ r' → r' < r + 1 / ((n : ℝ) + 1) → upTo l r' = upTo l r := by
    intro l
    induction l with
    | nil => exact ⟨0, fun _ _ _ => rfl⟩
    | cons a l ih =>
      obtain ⟨n, hn⟩ := ih
      by_cases ha : |a.1| ≤ r
      · exact ⟨n, fun r' h1 h2 => by rw [upTo_cons, upTo_cons, ite_eq_left ha, ite_eq_left (ha.trans h1), hn r' h1 h2]⟩
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 ha))
        refine ⟨max n m, fun r' h1 h2 => ?_⟩
        have g : ∀ k : ℕ, k ≤ max n m → 1 / (((max n m : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := fun k hk =>
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
        rw [upTo_cons, upTo_cons, ite_eq_right ha, ite_eq_right (not_le.2 (by linarith [g m (le_max_right _ _)])),
          hn r' h1 (h2.trans_le (add_le_add_right (g n (le_max_left _ _)) _))]
  simp_rw [cum_list]
  exact key _

theorem measurable_fine : MeasurableSet {w : Word | Fine w} := by
  have e : {w : Word | Fine w} = ⋂ s : Side, ({w | (w.atSide s).Pairwise fun a b => |a.1| < |b.1|} ∩ {w | ∀ a ∈ w.atSide s, a.2 ≠ 0}) ∩
      {w | ∀ m ∈ w.atSide s, 0 ≤ s.sign * m.1} := by
    ext w
    simp only [mem_iInter, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h s => ⟨h.1 s, h.2 s⟩, fun h => ⟨fun s => (h s).1, fun s => (h s).2⟩⟩
  rw [e]
  have : Countable Side := by
    refine Function.Injective.countable (f := fun s : Side => decide (s = .left)) ?_
    intro a b h
    cases a <;> cases b <;> simp at h ⊢
  refine MeasurableSet.iInter fun s => ((?_ : MeasurableSet _).inter ?_).inter ?_
  · exact measurableSet_pairwise (measurable_atSide s) (r := {p | |p.1.1| < |p.2.1|}) (measurableSet_lt (by fun_prop) (by fun_prop))
  · exact measurableSet_forall_mem (measurable_atSide s) (P := {p | p.2.2 ≠ 0}) (measurableSet_eq_fun (by fun_prop) measurable_const).compl
  · exact measurableSet_forall_mem (measurable_atSide s) (P := {p | 0 ≤ s.sign * p.2.1}) (measurableSet_le measurable_const (by fun_prop))

/-- **A family of tight words is measurable if its readings are, at almost all rational places.** -/
theorem meas_word {X : Type} [MeasurableSpace X] {w : X → Word} (hw : ∀ x, Fine (w x)) {M : Side → ℚ → Set X} {C : Side → ℚ → X → ℝ}
    (mM : ∀ s r, MeasurableSet (M s r)) (mC : ∀ s r, Measurable (C s r)) (hf : ∀ x s, {r : ℚ | 0 < r ∧ x ∉ M s r}.Finite)
    (h : ∀ s r x, 0 < r → x ∈ M s r → (w x).cum s r = C s r x) : Measurable w := by
  have key : ∀ (s : Side) (r : ℝ), 0 ≤ r → Measurable fun x => (w x).cum s r := by
    intro s r hr B hB
    have e : (fun x => (w x).cum s r) ⁻¹' B =
        ⋃ n : ℕ, ⋂ r' : ℚ, {x | r < r' ∧ (r' : ℝ) < r + 1 / ((n : ℝ) + 1) ∧ x ∈ M s r' → C s r' x ∈ B} := by
      ext x
      simp only [mem_preimage, mem_iUnion, mem_iInter, mem_ofPred_eq]
      have pos : ∀ r' : ℚ, r < r' → 0 < r' := fun r' k => by exact_mod_cast hr.trans_lt k
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := cum_right (w x) s r
        exact ⟨n, fun r' k => by rw [← h s r' x (pos r' k.1) k.2.2, hn _ k.1.le k.2.1]; exact hx⟩
      · rintro ⟨n, hn⟩
        obtain ⟨m, hm⟩ := cum_right (w x) s r
        set b := min (r + 1 / ((n : ℝ) + 1)) (r + 1 / ((m : ℝ) + 1)) with hb
        have rb : r < b := lt_min (lt_add_of_pos_right _ (by positivity)) (lt_add_of_pos_right _ (by positivity))
        have inf : {r' : ℚ | r < r' ∧ (r' : ℝ) < b}.Infinite := by
          intro fin
          obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn rb
          have ne : (fin.toFinset).Nonempty := ⟨a, fin.mem_toFinset.2 ⟨ha1, ha2⟩⟩
          have h1 := fin.mem_toFinset.1 (Finset.max'_mem _ ne)
          obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn h1.2
          have h2 := Finset.le_max' _ c (fin.mem_toFinset.2 ⟨h1.1.trans hc1, hc2⟩)
          exact absurd hc1 (not_lt.2 (by exact_mod_cast h2))
        obtain ⟨r', h1, h2⟩ := (inf.sdiff (hf x s)).nonempty
        have h3 : x ∈ M s r' := by_contra fun k => h2 ⟨pos r' h1.1, k⟩
        have h4 := hn r' ⟨h1.1, h1.2.trans_le (min_le_left _ _), h3⟩
        rwa [← h s r' x (pos r' h1.1) h3, hm _ h1.1.le (h1.2.trans_le (min_le_right _ _))] at h4
    rw [e]
    refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun r' => ?_
    by_cases k : r < r' ∧ (r' : ℝ) < r + 1 / ((n : ℝ) + 1)
    · have e2 : {x | r < r' ∧ (r' : ℝ) < r + 1 / ((n : ℝ) + 1) ∧ x ∈ M s r' → C s r' x ∈ B} = (M s r')ᶜ ∪ C s r' ⁻¹' B := by
        ext x
        simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]
        tauto
      rw [e2]
      exact (mM s r').compl.union (mC s r' hB)
    · have e2 : {x | r < r' ∧ (r' : ℝ) < r + 1 / ((n : ℝ) + 1) ∧ x ∈ M s r' → C s r' x ∈ B} = univ :=
        eq_univ_of_forall fun x hx => absurd ⟨hx.1, hx.2.1⟩ k
      rw [e2]; exact MeasurableSet.univ
  have : StandardBorelSpace {w : Word | Fine w} := measurable_fine.standardBorel
  let R : {w : Word | Fine w} → Bool × ℚ → ℝ := fun v p => (v : Word).cum (if p.1 then .left else .right) |(p.2 : ℝ)|
  have mR : Measurable R := Measurable.of_eval fun p => (measurable_cum _).comp (measurable_subtype_coe.prodMk measurable_const)
  have iR : Function.Injective R := by
    intro v v' e
    refine Subtype.ext (word_ext v.2 v'.2 fun s r hr => ?_)
    obtain ⟨n, hn⟩ := cum_right v s r
    obtain ⟨m, hm⟩ := cum_right v' s r
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right r (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      (lt_add_of_pos_right r (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))))
    rw [← hn a ha1.le (ha2.trans_le (min_le_left _ _)), ← hm a ha1.le (ha2.trans_le (min_le_right _ _))]
    have ab : |(a : ℝ)| = a := abs_of_nonneg (hr.trans ha1.le)
    cases s
    · have := congrFun e (true, a)
      simpa only [R, ab, ite_true] using this
    · have := congrFun e (false, a)
      simpa only [R, ab, Bool.false_eq_true, ite_false] using this
  have hR := mR.measurableEmbedding iR
  have m1 : Measurable fun x => (⟨w x, hw x⟩ : {w : Word | Fine w}) := hR.measurable_comp_iff.1 (Measurable.of_eval fun p => key _ _ (abs_nonneg _))
  exact measurable_subtype_coe.comp m1

end IGBlueprint.Lib.N11_4Sqd
