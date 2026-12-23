import IGBlueprint.Lib.N51_3FinMec
import IGBlueprint.Lib.N51_3FinVis
import IGBlueprint.Lib.N51_3FinUnq
import IGBlueprint.Lib.N51_3FinPrg
import IGBlueprint.Lib.N51_1Fin
import IGBlueprint.Lib.N44_1FinCod

/-!
# Node 51.3: the order of the cells is measurable

`kp`: the common length of two branches as a measurable function. `Lw`: the order of two events, read from the branches. `lower_iff`: the order of two
positions, read at rational times.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.CurveRepMeasurable
open IGBlueprint.Lib.N1_1 (Lc Lc_part Lc_nonneg measurable_Lc)
open IGBlueprint.Lib.StrongMarkov (prefix_self_part)

local notation "I" => unitInterval

section Meas
variable {α : Type*} [MeasurableSpace α] {f h : α → Curve} {s : α → ℝ}

theorem meas_run (hf : Measurable f) (hs : Measurable s) : Measurable fun a => (f a).run (s a) := by
  have e : (fun a => (f a).run (s a)) = fun a => ((f a).part 0 (s a)).finish := funext fun a => (part_ends _ _ _).2.symm
  rw [e]; exact N1_1.measurable_finish.comp (meas_part hf hs)

theorem meas_bg (hf : Measurable f) (hs : Measurable s) : Measurable fun a => bg (f a) (s a) :=
  meas_part hf (hs.div (measurable_Lc.comp hf))

theorem meas_sg : Measurable sg := Complex.measurable_re.comp (by unfold N59_2Fin.wc; exact N1_1.measurable_value.comp N17_2Rev.continuous_exchange.measurable)

/-- `A` is a beginning of `c`, for a curve `c` of positive length. -/
def Pre (A c : Curve) : Prop := Lc A ≤ Lc c ∧ A = bg c (Lc A)

theorem meas_pre (hf : Measurable f) (hh : Measurable h) : MeasurableSet {a | Pre (f a) (h a)} :=
  (measurableSet_le (measurable_Lc.comp hf) (measurable_Lc.comp hh)).inter (measurableSet_eq_fun hf (meas_bg hh (measurable_Lc.comp hf)))

/-- **The common length.** -/
def kp (c d : Curve) : ℝ := ⨆ q : ℚ, if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ Lc c ∧ (q : ℝ) ≤ Lc d ∧ bg c q = bg d q then (q : ℝ) else 0

theorem meas_kp (hf : Measurable f) (hh : Measurable h) : Measurable fun a => kp (f a) (h a) := by
  refine Measurable.iSup fun q => Measurable.ite ?_ measurable_const measurable_const
  refine (MeasurableSet.const _).inter ((measurableSet_le measurable_const (measurable_Lc.comp hf)).inter
    ((measurableSet_le measurable_const (measurable_Lc.comp hh)).inter (measurableSet_eq_fun (meas_bg hf measurable_const) (meas_bg hh measurable_const))))

/-- The order of two events at the lengths `a`, `b` of the branches `c`, `d` with the labels `x`, `y`. -/
def Lw (x y : ℝ) (c d : Curve) (a b : ℝ) : Prop := (a ≤ kp c d ∨ b ≤ kp c d) ∧ a < b ∨ kp c d < a ∧ kp c d < b ∧
  (kp c d < Lc c ∧ kp c d < Lc d) ∧ (sg (c.run (kp c d / Lc c)) < 0 ∧ x < sg (c.run (kp c d / Lc c)) ∧ sg (c.run (kp c d / Lc c)) < y ∨
    0 < sg (c.run (kp c d / Lc c)) ∧ y < sg (c.run (kp c d / Lc c)) ∧ sg (c.run (kp c d / Lc c)) < x)

theorem meas_lw {x y : ℝ} {s' : α → ℝ} (hf : Measurable f) (hh : Measurable h) (hs : Measurable s) (hs' : Measurable s') :
    MeasurableSet {a | Lw x y (f a) (h a) (s a) (s' a)} := by
  have k := meas_kp hf hh
  have p := meas_sg.comp (meas_run hf (k.div (measurable_Lc.comp hf)))
  have c : ∀ r : ℝ, Measurable fun _ : α => r := fun r => measurable_const
  refine (((measurableSet_le hs k).union (measurableSet_le hs' k)).inter (measurableSet_lt hs hs')).union
    ((measurableSet_lt k hs).inter ((measurableSet_lt k hs').inter
      (((measurableSet_lt k (measurable_Lc.comp hf)).inter (measurableSet_lt k (measurable_Lc.comp hh))).inter ?_)))
  exact ((measurableSet_lt p (c 0)).inter ((measurableSet_lt (c x) p).inter (measurableSet_lt p (c y)))).union
    ((measurableSet_lt (c 0) p).inter ((measurableSet_lt (c y) p).inter (measurableSet_lt p (c x))))

end Meas

section Order
variable {S : Set Sph} {B : Sph → Curve} {e : BoundaryList} {Z : Curve} {v : Curve → ℝ}

theorem kp_eq (h : BTree S B) (i j : Lab S) : kp (B i) (B j) = com B i j := by
  have hle : ∀ q : ℚ, (if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ Lc (B i) ∧ (q : ℝ) ≤ Lc (B j) ∧ bg (B i) q = bg (B j) q then (q : ℝ) else 0) ≤ com B i j := fun q => by
    split_ifs with hq
    · exact h.le_com hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
    · exact (h.com_pos i j).le
  refine le_antisymm (ciSup_le hle) (le_of_forall_lt fun x hx => ?_)
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (max_lt hx (h.com_pos i j))
  have h0 : (0:ℝ) ≤ q := (le_max_right _ _).trans h1.le
  refine ((le_max_left _ _).trans_lt h1).trans_le ?_
  refine le_trans (le_of_eq ?_) (le_ciSup ⟨com B i j, by rintro _ ⟨q, rfl⟩; exact hle q⟩ q)
  rw [if_pos ⟨h0, h2.le.trans (h.com_le i j), h2.le.trans (by rw [h.com_symm]; exact h.com_le j i), h.com_eq h0 h2.le⟩]

theorem lw_iff (h : BTree S B) (hp : pole ∈ S) (i j : Lab S) (a b : ℝ) : Lw (sg i) (sg j) (B i) (B j) a b ↔ (h.twig hp).lt (i, a) (j, b) := by
  unfold Lw
  rw [kp_eq h i j]
  exact Iff.rfl

theorem pre_iff (h : BTree S B) (i : Lab S) {A : Curve} : Pre A (B i) ↔ A.Prefix (B i) := (prefix_iff (h.len' i)).symm

/-- The cut `P` is before the cut `Q`, read at rational times from the branches `T n`. -/
def Lower (e : BoundaryList) (T : ℕ → Curve) (P Q : Curve) : Prop := ∃ q : ℚ, ((q : ℝ) ∈ Ico (0:ℝ) 1 ∧ Q.run q ∈ half) ∧
  ∀ r : ℚ, (r : ℝ) ∈ Ico (0:ℝ) 1 → P.run r ∈ half → ∃ n m, (e n ≠ pt 0 ∧ e m ≠ pt 0) ∧ Pre (P.part 0 r) (T n) ∧ Pre (Q.part 0 q) (T m) ∧
    Lw (sg (e n)) (sg (e m)) (T n) (T m) (Lc (P.part 0 r)) (Lc (Q.part 0 q))

theorem meas_lower {α : Type*} [MeasurableSpace α] (e : BoundaryList) {T : α → ℕ → Curve} {P Q : α → Curve} (hT : Measurable T) (hP : Measurable P)
    (hQ : Measurable Q) : MeasurableSet {a | Lower e (T a) (P a) (Q a)} := by
  have hh : MeasurableSet half := N36_2Fin.isOpen_half.measurableSet
  have hT' : ∀ n, Measurable fun a => T a n := fun n => (measurable_pi_apply n).comp hT
  simp only [Lower, ofPred_exists, ofPred_and, ofPred_forall]
  refine MeasurableSet.iUnion fun q => ((MeasurableSet.const _).inter (meas_run hQ measurable_const hh)).inter ?_
  refine MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => ?_
  have hp := meas_part hP (measurable_const (a := (r : ℝ)))
  have hq := meas_part hQ (measurable_const (a := (q : ℝ)))
  rw [show {a | (P a).run r ∈ half → ∃ n m, (e n ≠ pt 0 ∧ e m ≠ pt 0) ∧ Pre ((P a).part 0 r) (T a n) ∧ Pre ((Q a).part 0 q) (T a m) ∧
      Lw (sg (e n)) (sg (e m)) (T a n) (T a m) (Lc ((P a).part 0 r)) (Lc ((Q a).part 0 q))} =
    {a | (P a).run r ∈ half}ᶜ ∪ ⋃ n, ⋃ m, {a | e n ≠ pt 0 ∧ e m ≠ pt 0} ∩ ({a | Pre ((P a).part 0 r) (T a n)} ∩ ({a | Pre ((Q a).part 0 q) (T a m)} ∩
      {a | Lw (sg (e n)) (sg (e m)) (T a n) (T a m) (Lc ((P a).part 0 r)) (Lc ((Q a).part 0 q))})) by
    ext a; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_iUnion, mem_inter_iff, imp_iff_not_or]]
  refine (meas_run hP measurable_const hh).compl.union (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m => ?_)
  exact (MeasurableSet.const _).inter ((meas_pre hp (hT' n)).inter ((meas_pre hq (hT' m)).inter
    (meas_lw (hT' n) (hT' m) (measurable_Lc.comp hp) (measurable_Lc.comp hq))))

/-- After each time there is a rational time at which the cut is in the open half-plane. -/
theorem Grown.rat {P : Curve} (hP : Grown S B P) (h : BTree S B) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : ∃ q : ℚ, (q : ℝ) ∈ Ioo t 1 ∧ P.run q ∈ half := by
  obtain ⟨u, hu, hu'⟩ := hP.inner h ht
  have hO : IsOpen (Ioo t 1 ∩ P.run ⁻¹' half) := isOpen_Ioo.inter (N36_2Fin.isOpen_half.preimage (N17_2Window.continuous_run P))
  obtain ⟨q, h1⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hO ⟨u, hu, hu'⟩
  exact ⟨q, h1⟩

/-- **The order of the positions**, read at rational times. -/
theorem lower_iff (h : Rd S B e Z v) {P Q : Curve} (hP : Grown S B P) (hQ : Grown S B Q) :
    Lower e (fun n => B (e n)) P Q ↔ ps S B v P < ps S B v Q := by
  have heS : ∀ n, e n ∈ S := fun n => h.he ▸ mem_range_self n
  have cmp : ∀ {A A' : Curve} {n m : ℕ} (n0 : e n ≠ pt 0) (m0 : e m ≠ pt 0), Evt S B A → Evt S B A' → A.Prefix (B (e n)) → A'.Prefix (B (e m)) →
      (Lw (sg (e n)) (sg (e m)) (B (e n)) (B (e m)) (Lc A) (Lc A') ↔ v A < v A') := fun {A A' n m} n0 m0 hA hA' h1 h2 =>
    (lw_iff h.tree h.hp ⟨e n, heS n, n0⟩ ⟨e m, heS m, m0⟩ _ _).trans (h.iff hA hA' (i := ⟨e n, heS n, n0⟩) (j := ⟨e m, heS m, m0⟩) h1 h2).symm
  have bfm : ∀ {P : Curve}, Grown S B P → ∀ {q : ℚ}, (q : ℝ) ∈ Ico (0:ℝ) 1 → P.run q ∈ half → P.part 0 q ∈ Bf S B P := fun {P} hP {q} hq hh =>
    ⟨hP.evt hq hh, N51_1Fin.Tre.strict_part hP.1 hq⟩
  constructor
  · rintro ⟨q, ⟨hq, hq'⟩, hr⟩
    have hB := bfm hQ hq hq'
    refine (h.ps_le hP (b := v (Q.part 0 q)) fun A hA => ?_).trans_lt (h.lt_ps hQ hB)
    obtain ⟨u, hu, rfl⟩ := strict_piece hA.2
    obtain ⟨r, hr1, hr2⟩ := hP.rat h.tree hu
    have hrI : (r : ℝ) ∈ Ico (0:ℝ) 1 := ⟨hu.1.trans hr1.1.le, hr1.2⟩
    obtain ⟨n, m, ⟨n0, m0⟩, p1, p2, p3⟩ := hr r hrI hr2
    have hA' := bfm hP hrI hr2
    have := (cmp n0 m0 hA'.1 hB.1 ((pre_iff h.tree ⟨e n, heS n, n0⟩).1 p1) ((pre_iff h.tree ⟨e m, heS m, m0⟩).1 p2)).1 p3
    exact ((h.mono hA.1 hA'.1 (part_lt hP.1 hu.1 hr1.1 hr1.2.le)).trans this).le
  · intro hlt
    obtain ⟨_, ⟨A, hA, rfl⟩, h1⟩ := exists_lt_of_lt_csSup (hQ.ne h.tree) hlt
    obtain ⟨u, hu, rfl⟩ := strict_piece hA.2
    obtain ⟨q, hq1, hq2⟩ := hQ.rat h.tree hu
    have hqI : (q : ℝ) ∈ Ico (0:ℝ) 1 := ⟨hu.1.trans hq1.1.le, hq1.2⟩
    have hB := bfm hQ hqI hq2
    refine ⟨q, ⟨hqI, hq2⟩, fun r hrI hr2 => ?_⟩
    have hA' := bfm hP hrI hr2
    have h2 : v (P.part 0 r) < v (Q.part 0 q) :=
      ((h.le_ps hA').trans_lt h1).trans (h.mono hA.1 hB.1 (part_lt hQ.1 hu.1 hq1.1 hq1.2.le))
    obtain ⟨i, hi⟩ := hA'.1.2
    obtain ⟨j, hj⟩ := hB.1.2
    obtain ⟨n, hn⟩ : (i : Sph) ∈ range e := by rw [h.he]; exact i.2.1
    obtain ⟨m, hm⟩ : (j : Sph) ∈ range e := by rw [h.he]; exact j.2.1
    have n0 : e n ≠ pt 0 := hn ▸ i.2.2
    have m0 : e m ≠ pt 0 := hm ▸ j.2.2
    rw [← hn] at hi; rw [← hm] at hj
    exact ⟨n, m, ⟨n0, m0⟩, (pre_iff h.tree ⟨e n, heS n, n0⟩).2 hi, (pre_iff h.tree ⟨e m, heS m, m0⟩).2 hj, (cmp n0 m0 hA'.1 hB.1 hi hj).2 h2⟩

end Order

end IGBlueprint.Lib.N51_3Fin
