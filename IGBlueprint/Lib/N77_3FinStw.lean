import IGBlueprint.Lib.N77_3FinTrl
import IGBlueprint.Lib.N77_3FinFirstSid
import IGBlueprint.Lib.N42_1FinMWord

/-!
# Node 77.3: words with prescribed partial sums

`exists_word`: every pair of step functions is the pair of partial sums of an ordered word, with any finite set of marks
which contains the jumps. `Fit`: the partial sums of two words agree through an inclusion, off its missing interval.
`fit_same`: such words can be replaced by words with the same laws whose marks correspond, as the coupling asks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib.N6_4Fin IGBlueprint.Lib.N13_2Fin

/-- The function `c` is constant between the points of `P` and continuous from the right. -/
def Stp (P : Set ℝ) (c : ℝ → ℝ) : Prop :=
  ∀ r r' : ℝ, 0 ≤ r → r ≤ r' → (∀ p ∈ P, p ∉ Ioc r r') → c r = c r'

theorem Stp.mono {P Q : Set ℝ} {c : ℝ → ℝ} (h : Stp P c) (hPQ : P ⊆ Q) : Stp Q c :=
  fun r r' h0 h1 h2 => h r r' h0 h1 fun p hp => h2 p (hPQ hp)

/-- One side of a word from its partial sums. -/
theorem exists_marks (e : Side) (P : Finset ℝ) : (∀ p ∈ P, 0 < p) → ∀ c : ℝ → ℝ, Stp P c →
    ∃ l : Marks, l.Pairwise (fun p q => e.sign * p.1 < e.sign * q.1) ∧ (∀ m ∈ l, 0 ≤ e.sign * m.1) ∧
      (∀ x : ℝ, (∃ m ∈ l, e.sign * m.1 = x) ↔ x = 0 ∨ x ∈ P) ∧ ∀ r, 0 ≤ r → cl l r = c r := by
  have hσ : e.sign * e.sign = 1 := N7_3Fin.sign_sq _
  induction P using Finset.induction_on_max with
  | empty =>
    intro _ c hc
    refine ⟨[(0, c 0)], by simp, by simp, fun x => ?_, fun r hr => ?_⟩
    · simp [eq_comm]
    · rw [cl_one, abs_zero, ite_eq_left hr]
      exact hc 0 r le_rfl hr (by simp)
  | insert M s hM ih =>
    intro hP c hc
    have hM0 : 0 < M := hP M (by simp)
    have hne : (insert 0 s).Nonempty := ⟨0, by simp⟩
    set m := (insert 0 s).max' hne with hm
    have hm0 : 0 ≤ m := Finset.le_max' _ 0 (by simp)
    have hms : ∀ p ∈ s, p ≤ m := fun p hp => Finset.le_max' _ p (by simp [hp])
    have hmM : m < M := (Finset.max'_lt_iff _ hne).2 fun y hy => by
      rcases Finset.mem_insert.1 hy with rfl | h
      · exact hM0
      · exact hM y h
    have hmm : ∀ r, 0 ≤ r → 0 ≤ min r m := fun r hr => le_min hr hm0
    obtain ⟨l, h1, h2, h3, h4⟩ := ih (fun p hp => hP p (by simp [hp])) (fun r => c (min r m)) (by
      intro r r' h0 h1 h2
      refine hc _ _ (hmm r h0) (min_le_min_right m h1) fun p hp hp' => ?_
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hp) with rfl | hp
      · exact absurd (hp'.2.trans (min_le_right _ _)) (not_le.2 hmM)
      · refine h2 p hp ⟨?_, hp'.2.trans (min_le_left _ _)⟩
        by_contra h5
        have h6 := not_lt.1 h5
        exact absurd (le_min h6 (hms p hp)) (not_le.2 hp'.1))
    have hl : ∀ x ∈ l, e.sign * x.1 ≤ m := fun x hx => by
      rcases (h3 _).1 ⟨x, hx, rfl⟩ with h | h
      · rw [h]; exact hm0
      · exact hms _ h
    refine ⟨l ++ [(e.sign * M, c M - c m)], ?_, ?_, fun x => ?_, fun r hr => ?_⟩
    · refine List.pairwise_append.2 ⟨h1, by simp, fun p hp q hq => ?_⟩
      rw [List.mem_singleton.1 hq, ← mul_assoc, hσ, one_mul]
      exact (hl p hp).trans_lt hmM
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact h2 x hx
      · rw [List.mem_singleton.1 hx, ← mul_assoc, hσ, one_mul]; exact hM0.le
    · have h5 := h3 x
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases List.mem_append.1 hy with hy | hy
        · rcases h5.1 ⟨y, hy, rfl⟩ with h | h
          · exact .inl h
          · exact .inr (by simp [h])
        · rw [List.mem_singleton.1 hy, ← mul_assoc, hσ, one_mul]; exact .inr (by simp)
      · rintro (h | h)
        · obtain ⟨y, hy, e1⟩ := h5.2 (.inl h)
          exact ⟨y, by simp [hy], e1⟩
        · rcases Finset.mem_insert.1 h with rfl | h
          · exact ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), by rw [← mul_assoc, hσ, one_mul]⟩
          · obtain ⟨y, hy, e1⟩ := h5.2 (.inr h)
            exact ⟨y, by simp [hy], e1⟩
    · rw [cl_append, cl_one, h4 r hr, abs_side (by rw [← mul_assoc, hσ, one_mul]; exact hM0.le), ← mul_assoc, hσ, one_mul]
      by_cases h5 : M ≤ r
      · rw [ite_eq_left h5, min_eq_right (hmM.le.trans h5)]
        have := hc M r hM0.le h5 fun p hp hp' => by
          rcases Finset.mem_insert.1 (Finset.mem_coe.1 hp) with rfl | hp
          · exact lt_irrefl _ hp'.1
          · exact absurd ((hms p hp).trans hmM.le) (not_le.2 hp'.1)
        linarith
      · rw [ite_eq_right h5, add_zero]
        refine hc _ _ (hmm r hr) (min_le_left _ _) fun p hp hp' => ?_
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hp) with rfl | hp
        · exact h5 hp'.2
        · exact absurd (le_min hp'.2 (hms p hp)) (not_le.2 hp'.1)

/-- The distances of the points of `M` on the side `e`. -/
def onSide (M : Set ℝ) (e : Side) : Set ℝ := {r | 0 < r ∧ e.sign * r ∈ M}

theorem onSide_finite {M : Set ℝ} (hM : M.Finite) (e : Side) : (onSide M e).Finite := by
  refine (hM.preimage (f := fun r => e.sign * r) fun x _ y _ h => ?_).subset fun r hr => hr.2
  have h1 : e.sign * (e.sign * x) = e.sign * (e.sign * y) := congrArg _ h
  rwa [← mul_assoc, ← mul_assoc, N7_3Fin.sign_sq, one_mul, one_mul] at h1

theorem cases_side (x : ℝ) : x = 0 ∨ ∃ e : Side, 0 < e.sign * x := by
  rcases lt_trichotomy x 0 with h | h | h
  · exact .inr ⟨.left, by simp only [Side.sign]; linarith⟩
  · exact .inl h
  · exact .inr ⟨.right, by simp only [Side.sign]; linarith⟩

/-- **A word with prescribed partial sums and marks.** -/
theorem exists_word {M : Set ℝ} (hM : M.Finite) (c : Side → ℝ → ℝ) (hc : ∀ e, Stp (onSide M e) (c e)) :
    ∃ w : Word, w.ordered ∧ (∀ e r, 0 ≤ r → w.cum e r = c e r) ∧ ∀ x, x ∈ w.marks ↔ x = 0 ∨ x ∈ M := by
  have h := fun e : Side => exists_marks e (onSide_finite hM e).toFinset
    (fun p hp => ((onSide_finite hM e).mem_toFinset.1 hp).1) (c e) (by
      rw [Set.Finite.coe_toFinset]; exact hc e)
  choose l h1 h2 h3 h4 using h
  have hside : ∀ e, (Word.mk (l .left) (l .right)).atSide e = l e := fun e => by cases e <;> rfl
  refine ⟨⟨l .left, l .right⟩, N5_3Fin.ordered_of_sorted (fun e => by rw [hside]; exact h1 e)
    (fun e => by rw [hside]; exact h2 e), fun e r hr => by rw [cum_cl, hside]; exact h4 e r hr, fun x => ?_⟩
  have h5 : x ∈ (Word.mk (l .left) (l .right)).marks ↔ x = 0 ∨ ∃ e, ∃ m ∈ l e, m.1 = x := by
    rw [mem_marks]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro (h | h)
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
    · rintro ⟨e, h⟩
      cases e
      · exact .inl h
      · exact .inr h
  rw [h5]
  constructor
  · rintro (h | ⟨e, m, hm, rfl⟩)
    · exact .inl h
    · rcases (h3 e _).1 ⟨m, hm, rfl⟩ with h | h
      · refine .inl ?_
        have := congrArg (e.sign * ·) h
        simpa [← mul_assoc, N7_3Fin.sign_sq] using this
      · have h6 := ((onSide_finite hM e).mem_toFinset.1 h).2
        rw [← mul_assoc, N7_3Fin.sign_sq, one_mul] at h6
        exact .inr h6
  · rintro (h | h)
    · exact .inl h
    · rcases cases_side x with h0 | ⟨e, he⟩
      · exact .inl h0
      · have h6 : e.sign * x ∈ (onSide_finite hM e).toFinset := by
          refine (onSide_finite hM e).mem_toFinset.2 ⟨he, ?_⟩
          rwa [← mul_assoc, N7_3Fin.sign_sq, one_mul]
        obtain ⟨m, hm, e1⟩ := (h3 e _).2 (.inr h6)
        have := congrArg (e.sign * ·) e1
        simp only [← mul_assoc, N7_3Fin.sign_sq, one_mul] at this
        exact .inr ⟨e, m, hm, this⟩

/-- The partial sums of a word are step functions which jump at the marks. -/
theorem stp_cum {w : Word} (hw : w.ordered) (e : Side) : Stp (onSide w.marks e) (w.cum e) := by
  intro r r' h0 h1 h2
  rw [cum_cl, cum_cl]
  unfold cl
  congr 1
  refine List.map_congr_left fun m hm => ?_
  refine ite_congr (propext ⟨fun h => h.trans h1, fun h => ?_⟩) (fun _ => rfl) fun _ => rfl
  by_contra h3
  have h4 := side_nonneg hw hm
  rw [abs_side h4] at h h3
  refine h2 _ ⟨h0.trans_lt (not_le.1 h3), ?_⟩ ⟨not_le.1 h3, h⟩
  rw [← mul_assoc, N7_3Fin.sign_sq, one_mul, mem_marks]
  cases e
  · exact .inr (.inl ⟨m, hm, rfl⟩)
  · exact .inr (.inr ⟨m, hm, rfl⟩)

theorem marks_finite (w : Word) : ({x | x ∈ w.marks} : Set ℝ).Finite := by
  refine (((w.left.map Prod.fst ++ w.right.map Prod.fst).toFinset.finite_toSet).insert (0 : ℝ)).subset ?_
  intro x hx
  rcases mem_marks.1 hx with h | ⟨m, hm, h⟩ | ⟨m, hm, h⟩
  · exact .inl h
  · refine .inr ?_
    simp only [List.coe_toFinset, mem_ofPred, List.mem_append, List.mem_map]
    exact .inl ⟨m, hm, h⟩
  · refine .inr ?_
    simp only [List.coe_toFinset, mem_ofPred, List.mem_append, List.mem_map]
    exact .inr ⟨m, hm, h⟩

/-- **The partial sums of `v` are those of `w` read through the inclusion**, off the missing interval. -/
def Fit (F : SphereMap) (a b : ℝ) (w v : Word) : Prop :=
  ∀ (e : Side) (r : ℝ), 0 ≤ r → e.sign * r ∉ Icc a b → v.cum e |rl F (e.sign * r)| = w.cum e r

variable {F : SphereMap} {a b k : ℝ}

theorem rl_inj (I : Incl F a b) {x y : ℝ} (hx : x ∉ Icc a b) (hy : y ∉ Icc a b) (h : rl F x = rl F y) : x = y :=
  realPt_inj (I.inj (realPt_mem x) (realPt_mem y) (by rw [rl_spec I hx, rl_spec I hy, h]))

theorem rl_side (I : Incl F a b) {e : Side} {x : ℝ} (hx : x ∉ Icc a b) (h : 0 < e.sign * x) : 0 < e.sign * rl F x := by
  obtain ⟨j', hj'⟩ := I.gap
  have hj0 := gap_pos I hj'
  have h1 : ∀ z < a, z < 0 → rl F z < 0 := fun z hz h => by
    have := rl_mono I hz I.apos h
    rwa [rl_zero I] at this
  cases e
  · simp only [Side.sign] at h ⊢
    have := h1 x (by linarith [I.apos]) (by linarith)
    linarith
  · simp only [Side.sign, one_mul] at h ⊢
    rcases lt_or_ge x a with h2 | h2
    · have := rl_mono I I.apos h2 h
      rwa [rl_zero I] at this
    · exact hj0.trans (rl_gt I hj' (not_le.1 fun h3 => hx ⟨h2, h3⟩))

/-- **Words with the same laws and with corresponding marks.** -/
theorem fit_same (hk : 0 < k) (I : Incl F a b) {w v : Word} (hw : w.ready) (hv : v.ready) (h : Fit F a b w v) :
    ∃ w' v' : Word, w'.ready ∧ v'.ready ∧ Same k F a b w' v' ∧ Fit F a b w' v' ∧ chordal k w' = chordal k w ∧
      chordal k v' = chordal k v := by
  have h0 : (0 : ℝ) ∉ Icc a b := fun h => absurd h.1 (not_le.2 I.apos)
  set M : Set ℝ := {x | x ∈ w.marks} ∪ (Icc a b)ᶜ ∩ rl F ⁻¹' {x | x ∈ v.marks} with hM
  set M' : Set ℝ := {x | x ∈ v.marks} ∪ rl F '' ({x | x ∈ w.marks} \ Icc a b) with hM'
  have hMf : M.Finite := by
    refine (marks_finite w).union ?_
    refine Set.Finite.of_finite_image (f := rl F) ((marks_finite v).subset ?_) fun x hx y hy e => rl_inj I hx.1 hy.1 e
    rintro _ ⟨x, hx, rfl⟩; exact hx.2
  have hMf' : M'.Finite := (marks_finite v).union (((marks_finite w).subset sdiff_subset).image _)
  have hs : ∀ {A B : Set ℝ}, A ⊆ B → ∀ e, onSide A e ⊆ onSide B e := fun hAB e r hr => ⟨hr.1, hAB hr.2⟩
  obtain ⟨w', o1, c1, m1⟩ := exists_word hMf w.cum fun e => (stp_cum hw.1 e).mono (hs subset_union_left e)
  obtain ⟨v', o2, c2, m2⟩ := exists_word hMf' v.cum fun e => (stp_cum hv.1 e).mono (hs subset_union_left e)
  have hr := @N42_1Fin.ready_iff
  refine ⟨w', v', hr.2 ⟨o1, fun s => by rw [c1 s 0 le_rfl]; exact (hr.1 hw).2 s⟩,
    hr.2 ⟨o2, fun s => by rw [c2 s 0 le_rfl]; exact (hr.1 hv).2 s⟩, fun x hx => ?_,
    fun e r hr he => by rw [c1 e r hr, c2 e _ (abs_nonneg _), h e r hr he],
    N14_1.chordal_eq_of_cum hk o1 hw.1 fun s r h => c1 s r h, N14_1.chordal_eq_of_cum hk o2 hv.1 fun s r h => c2 s r h⟩
  have hiff : x ∈ w'.marks ↔ rl F x ∈ v'.marks := by
    rw [m1, m2]
    constructor
    · rintro (rfl | h1 | h1)
      · exact .inl (rl_zero I)
      · exact .inr (.inr ⟨x, ⟨h1, hx⟩, rfl⟩)
      · exact .inr (.inl h1.2)
    · rintro (h1 | h1 | ⟨y, hy, e⟩)
      · exact .inl (rl_inj I hx h0 (h1.trans (rl_zero I).symm))
      · exact .inr (.inr ⟨hx, h1⟩)
      · rw [← rl_inj I hy.2 hx e]; exact .inr (.inl hy.1)
  refine ⟨hiff, fun hn => ?_⟩
  rcases cases_side x with rfl | ⟨e, he⟩
  · exact absurd ((m1 0).2 (.inl rfl)) hn
  · have he' := rl_side I hx he
    have hx1 : e.sign * |x| = x := by rw [abs_side he.le, ← mul_assoc, N7_3Fin.sign_sq, one_mul]
    rw [heights_cum o1 (e := e) he hn, heights_cum o2 (e := e) he' fun h1 => hn (hiff.2 h1), c1 e _ (abs_nonneg _),
      c2 e _ (abs_nonneg _), ← h e |x| (abs_nonneg _) (by rwa [hx1]), hx1]

end IGBlueprint.Lib.N77_3Fin.Sup
