import IGBlueprint.Lib.N51_2FinSet

/-!
# Node 51.2: levels of a curve

`Q` is a finite family of closed sets and `F` is a closed set.  The next level after a time `h` is the first visit of `F` after a visit of
a set of the family which the curve has not met until `h`.  `reach k c`: the curve reaches level `k`; `lev k c`: the time; `cut k c`: the
curve until then.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

/-- The times in `F` after a visit of `P`. -/
def after (P F : Set Sph) (c : Curve) : Set ℝ := {t | t ∈ I ∧ c.run t ∈ F ∧ ∃ s ∈ Icc 0 t, c.run s ∈ P}

variable {α : Type} (F : Set Sph) (Q : α → Set Sph)

/-- The set `Q a` is not met until the time `h`. -/
def Mis (c : Curve) (h : ℝ) (a : α) : Prop := ∀ s ∈ Icc 0 h, c.run s ∉ Q a

/-- The time of level `k`. -/
def lev : ℕ → Curve → ℝ
  | 0, _ => 0
  | k + 1, c => sInf (insert 1 {t | ∃ a, Mis Q c (lev k c) a ∧ t ∈ after (Q a) F c})

/-- The curve reaches level `k`. -/
def reach : ℕ → Curve → Prop
  | 0, _ => True
  | k + 1, c => reach k c ∧ ∃ a, Mis Q c (lev F Q k c) a ∧ (after (Q a) F c).Nonempty

/-- The curve until level `k`. -/
def cut (k : ℕ) (c : Curve) : Curve := c.part 0 (lev F Q k c)

variable {F Q}

theorem lev_bdd (k : ℕ) (c : Curve) : BddBelow (insert (1 : ℝ) {t | ∃ a, Mis Q c (lev F Q k c) a ∧ t ∈ after (Q a) F c}) :=
  ⟨0, by
    rintro x (rfl | ⟨a, _, hx⟩)
    · exact zero_le_one
    · exact hx.1.1⟩

theorem lev_mem (k : ℕ) (c : Curve) : lev F Q k c ∈ I := by
  cases k with
  | zero => exact ⟨le_rfl, zero_le_one⟩
  | succ k =>
    refine ⟨le_csInf (insert_nonempty _ _) ?_, csInf_le (lev_bdd k c) (mem_insert _ _)⟩
    rintro x (rfl | ⟨a, _, hx⟩)
    · exact zero_le_one
    · exact hx.1.1

theorem lev_le {k : ℕ} {c : Curve} {a : α} (h : Mis Q c (lev F Q k c) a) {t : ℝ} (ht : t ∈ after (Q a) F c) : lev F Q (k + 1) c ≤ t :=
  csInf_le (lev_bdd k c) (mem_insert_of_mem _ ⟨a, h, ht⟩)

theorem isClosed_after {P F : Set Sph} (hP : IsClosed P) (hF : IsClosed F) (c : Curve) : IsClosed (after P F c) := by
  have hc := N17_2Window.continuous_run c
  have h1 : IsCompact ({x : ℝ × ℝ | x.1 ∈ I ∧ x.2 ∈ I} ∩ {x : ℝ × ℝ | x.2 ≤ x.1 ∧ c.run x.1 ∈ F ∧ c.run x.2 ∈ P}) := by
    refine IsCompact.inter_right (isCompact_Icc.prod isCompact_Icc) ?_
    exact (isClosed_le continuous_snd continuous_fst).inter
      ((hF.preimage (hc.comp continuous_fst)).inter (hP.preimage (hc.comp continuous_snd)))
  have h2 := (h1.image continuous_fst).isClosed
  convert h2 using 1
  ext t
  constructor
  · rintro ⟨ht, h3, s, hs, h4⟩
    exact ⟨(t, s), ⟨⟨ht, hs.1, hs.2.trans ht.2⟩, hs.2, h3, h4⟩, rfl⟩
  · rintro ⟨⟨t', s⟩, ⟨⟨ht, hs⟩, h5, h3, h4⟩, rfl⟩
    exact ⟨ht, h3, s, ⟨hs.1, h5⟩, h4⟩

section Closed
variable [Finite α] (hF : IsClosed F) (hQ : ∀ a, IsClosed (Q a)) (hd : ∀ a, Disjoint (Q a) F)
include hF hQ

theorem isClosed_cand (k : ℕ) (c : Curve) : IsClosed {t | ∃ a, Mis Q c (lev F Q k c) a ∧ t ∈ after (Q a) F c} := by
  have e : {t | ∃ a, Mis Q c (lev F Q k c) a ∧ t ∈ after (Q a) F c} = ⋃ a, {t | Mis Q c (lev F Q k c) a} ∩ after (Q a) F c := by
    ext t; rw [mem_iUnion]; rfl
  rw [e]
  exact isClosed_iUnion_of_finite fun a => isClosed_const.inter (isClosed_after (hQ a) hF c)

theorem lev_spec {k : ℕ} {c : Curve} (h : reach F Q (k + 1) c) : ∃ a, Mis Q c (lev F Q k c) a ∧ lev F Q (k + 1) c ∈ after (Q a) F c := by
  obtain ⟨_, a, h1, t, h2⟩ := h
  have hne : {t | ∃ a, Mis Q c (lev F Q k c) a ∧ t ∈ after (Q a) F c}.Nonempty := ⟨t, a, h1, h2⟩
  have hb : BddBelow {t | ∃ a, Mis Q c (lev F Q k c) a ∧ t ∈ after (Q a) F c} := (lev_bdd k c).mono (subset_insert _ _)
  have h3 : lev F Q (k + 1) c = sInf {t | ∃ a, Mis Q c (lev F Q k c) a ∧ t ∈ after (Q a) F c} := by
    show sInf (insert _ _) = _
    rw [csInf_insert hb hne]
    exact inf_eq_right.2 ((csInf_le hb ⟨a, h1, h2⟩).trans h2.1.2)
  rw [h3]
  exact (isClosed_cand hF hQ k c).csInf_mem hne hb

theorem lev_lt {k : ℕ} {c : Curve} (h : reach F Q (k + 1) c) : lev F Q k c < lev F Q (k + 1) c := by
  obtain ⟨a, h1, h2, h3, s, hs, h4⟩ := lev_spec hF hQ h
  refine lt_of_lt_of_le (not_le.1 fun h5 => ?_) hs.2
  exact h1 s ⟨hs.1, h5⟩ h4

theorem lev_F {k : ℕ} {c : Curve} (h : reach F Q (k + 1) c) : c.run (lev F Q (k + 1) c) ∈ F := (lev_spec hF hQ h).choose_spec.2.2.1

omit hF hQ in
theorem after_part {P F : Set Sph} {c : Curve} {t : ℝ} (ht : t ∈ I) (h0 : 0 < t) {u : ℝ} (hu : u ∈ I) :
    u ∈ after P F (c.part 0 t) ↔ t * u ∈ after P F c := by
  constructor
  · rintro ⟨_, h1, s, hs, h2⟩
    rw [N1_1.part_run c ht hu] at h1
    rw [N1_1.part_run c ht ⟨hs.1, hs.2.trans hu.2⟩] at h2
    exact ⟨unitInterval.mul_mem ht hu, h1, t * s, ⟨mul_nonneg h0.le hs.1, mul_le_mul_of_nonneg_left hs.2 h0.le⟩, h2⟩
  · rintro ⟨_, h1, s, hs, h2⟩
    have h3 : s / t ≤ u := (div_le_iff₀ h0).2 (by linarith [hs.2, mul_comm t u])
    have h4 : s / t ∈ I := ⟨div_nonneg hs.1 h0.le, h3.trans hu.2⟩
    refine ⟨hu, by rw [N1_1.part_run c ht hu]; exact h1, s / t, ⟨h4.1, h3⟩, ?_⟩
    rw [N1_1.part_run c ht h4, mul_div_cancel₀ _ h0.ne']
    exact h2

omit hF hQ [Finite α] in
theorem mis_part {c : Curve} {t : ℝ} (ht : t ∈ I) (h0 : 0 < t) {u : ℝ} (hu : u ∈ I) (a : α) :
    Mis Q (c.part 0 t) u a ↔ Mis Q c (t * u) a := by
  constructor
  · intro h s hs h1
    have h3 : s / t ≤ u := (div_le_iff₀ h0).2 (by linarith [hs.2, mul_comm t u])
    refine h (s / t) ⟨div_nonneg hs.1 h0.le, h3⟩ ?_
    rw [N1_1.part_run c ht ⟨div_nonneg hs.1 h0.le, h3.trans hu.2⟩, mul_div_cancel₀ _ h0.ne']
    exact h1
  · intro h s hs h1
    rw [N1_1.part_run c ht ⟨hs.1, hs.2.trans hu.2⟩] at h1
    exact h (t * s) ⟨mul_nonneg h0.le hs.1, mul_le_mul_of_nonneg_left hs.2 h0.le⟩ h1

/-- **The levels of a part of a curve.** -/
theorem lev_part {c : Curve} {t : ℝ} (ht : t ∈ I) (h0 : 0 < t) (k : ℕ) :
    (reach F Q k (c.part 0 t) → reach F Q k c ∧ lev F Q k c = t * lev F Q k (c.part 0 t)) ∧
      (reach F Q k c → lev F Q k c ≤ t → reach F Q k (c.part 0 t)) := by
  induction k with
  | zero => exact ⟨fun _ => ⟨trivial, by show (0 : ℝ) = t * 0; rw [mul_zero]⟩, fun _ _ => trivial⟩
  | succ k ih =>
    set q := c.part 0 t with hq
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := ih.1 h.1
      obtain ⟨a, ha, h3⟩ := lev_spec hF hQ h
      have hu := lev_mem (F := F) (Q := Q) (k + 1) q
      rw [mis_part ht h0 (lev_mem k q), ← h2] at ha
      rw [after_part ht h0 hu] at h3
      have hr : reach F Q (k + 1) c := ⟨h1, a, ha, _, h3⟩
      refine ⟨hr, le_antisymm (lev_le ha h3) ?_⟩
      obtain ⟨b, hb, h4⟩ := lev_spec hF hQ hr
      have h5 : lev F Q (k + 1) c ≤ t := (lev_le ha h3).trans (mul_le_of_le_one_right h0.le hu.2)
      have h6 : lev F Q (k + 1) c / t ∈ I := ⟨div_nonneg h4.1.1 h0.le, (div_le_one h0).2 h5⟩
      have h7 : lev F Q (k + 1) q ≤ lev F Q (k + 1) c / t := by
        refine lev_le (a := b) ?_ ?_
        · rw [mis_part ht h0 (lev_mem k q), ← h2]; exact hb
        · rw [after_part ht h0 h6, mul_div_cancel₀ _ h0.ne']; exact h4
      rw [le_div_iff₀ h0] at h7
      linarith
    · intro h h5
      have h8 := (lev_lt hF hQ h).le.trans h5
      have h9 := ih.2 h.1 h8
      obtain ⟨b, hb, h4⟩ := lev_spec hF hQ h
      have h6 : lev F Q (k + 1) c / t ∈ I := ⟨div_nonneg h4.1.1 h0.le, (div_le_one h0).2 h5⟩
      refine ⟨h9, b, ?_, lev F Q (k + 1) c / t, ?_⟩
      · rw [mis_part ht h0 (lev_mem k q), ← (ih.1 h9).2]; exact hb
      · rw [after_part ht h0 h6, mul_div_cancel₀ _ h0.ne']; exact h4

include hd in
/-- **Prefix invariance.** -/
theorem lev_prefix {q c : Curve} (h : q.Prefix c) {k : ℕ} (hr : reach F Q k q) : reach F Q k c ∧ cut F Q k c = cut F Q k q := by
  obtain ⟨t, ht, rfl⟩ := h
  rcases ht.1.eq_or_lt with h0 | h0
  · subst h0
    cases k with
    | zero =>
      refine ⟨trivial, ?_⟩
      show c.part 0 0 = (c.part 0 0).part 0 0
      rw [N1_1.part_part c ht ht, mul_zero]
    | succ k =>
      obtain ⟨_, a, _, t, h1, h2, s, hs, h3⟩ := hr
      rw [N1_1.part_run c ht h1, zero_mul] at h2
      rw [N1_1.part_run c ht ⟨hs.1, hs.2.trans h1.2⟩, zero_mul] at h3
      exact absurd h2 (disjoint_left.1 (hd a) h3)
  · obtain ⟨h1, h2⟩ := (lev_part hF hQ ht h0 k).1 hr
    refine ⟨h1, ?_⟩
    unfold cut
    rw [N1_1.part_part c ht (lev_mem k _), ← h2]

theorem reach_part {c : Curve} {t : ℝ} (ht : t ∈ I) {k : ℕ} (hr : reach F Q k c) (h : lev F Q k c ≤ t) : reach F Q k (c.part 0 t) := by
  cases k with
  | zero => trivial
  | succ k => exact (lev_part hF hQ ht ((lev_mem k c).1.trans_lt ((lev_lt hF hQ hr).trans_le h)) _).2 hr h

omit hF hQ [Finite α] in
theorem reach_anti {c : Curve} {m k : ℕ} (hmk : m ≤ k) (hr : reach F Q k c) : reach F Q m c := by
  induction k with
  | zero => rw [Nat.le_zero.1 hmk]; trivial
  | succ k ih =>
    rcases hmk.eq_or_lt with rfl | h
    · exact hr
    · exact ih (Nat.lt_succ_iff.1 h) hr.1

theorem lev_mono {c : Curve} {m k : ℕ} (hmk : m ≤ k) (hr : reach F Q k c) : lev F Q m c ≤ lev F Q k c := by
  induction k with
  | zero => rw [Nat.le_zero.1 hmk]
  | succ k ih =>
    rcases hmk.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.1 h) hr.1).trans (lev_lt hF hQ hr).le

/-- A level of the cut at a later level. -/
theorem cut_cut {c : Curve} {m k : ℕ} (hmk : m ≤ k) (hr : reach F Q k c) :
    reach F Q m (cut F Q k c) ∧ reach F Q k (cut F Q k c) ∧ (cut F Q m c).trace ⊆ (cut F Q k c).trace := by
  refine ⟨reach_part hF hQ (lev_mem _ _) (reach_anti hmk hr) (lev_mono hF hQ hmk hr), reach_part hF hQ (lev_mem _ _) hr le_rfl, ?_⟩
  unfold cut
  rw [N49_3Fin.trace_part c (lev_mem _ _), N49_3Fin.trace_part c (lev_mem _ _)]
  exact image_mono (Icc_subset_Icc_right (lev_mono hF hQ hmk hr))

end Closed

theorem mis_iff {c : Curve} {k : ℕ} {a : α} : Mis Q c (lev F Q k c) a ↔ Disjoint (cut F Q k c).trace (Q a) := by
  unfold cut
  rw [N49_3Fin.trace_part c (lev_mem _ _), disjoint_left]
  constructor
  · rintro h _ ⟨s, hs, rfl⟩
    exact h s hs
  · exact fun h s hs => h ⟨s, hs, rfl⟩

end IGBlueprint.Lib.N51_2Fin
