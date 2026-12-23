import IGBlueprint.Lib.N5_1Full
import IGBlueprint.Lib.N14_1Pocket
import IGBlueprint.Lib.N24_1FinWord
import IGBlueprint.Lib.N8_1FinFit
import IGBlueprint.Lib.N24_1FinLaw

/-!
# Node 40.2, corrected form: words with a source, and contacts of the opened chord

`Strict q j a`: an ordered circle word whose sums of weights from either end are legal, and are at least
`avoid q` as long as the mark `j` (the source) is not included. The conditions are on the list of
weights, so they pass to every cut. `ae_contact`: the chord of the opened word meets the line only
strictly beyond the source.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N40_2Cor

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin

/-- Sum of the first `n` weights. -/
def pre (a : CircleWord) (n : ℕ) : ℝ := ∑ i : a.Idx, if i.val < n then a.ρ i else 0
/-- Sum of the weights from the place `n` on. -/
def suf (a : CircleWord) (n : ℕ) : ℝ := ∑ i : a.Idx, if n ≤ i.val then a.ρ i else 0

/-- Ordered words with legal end sums, which stay above `avoid q` before the source `j`. -/
structure Strict (q : ℝ) (j : ℕ) (a : CircleWord) : Prop where
  ord : a.ordered
  lt : j < a.data.length
  pre : ∀ n, -2 < pre a n
  suf : ∀ n, -2 < suf a n
  npre : ∀ n ≤ j, avoid q ≤ N40_2Cor.pre a n
  nsuf : ∀ n, j < n → avoid q ≤ N40_2Cor.suf a n

/-- A sum over a lower set of places is a sum of first weights. -/
theorem sum_lower (a : CircleWord) {S : a.Idx → Prop} (hS : ∀ i j, i ≤ j → S j → S i) :
    ∃ n ≤ a.data.length, (∀ i, S i ↔ i.val < n) ∧ (∑ i, if S i then a.ρ i else 0) = pre a n := by
  have key : ∃ n ≤ a.data.length, ∀ i, S i ↔ i.val < n := by
    by_cases h : ∃ i, ¬ S i
    · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => ¬ S i) id
        (h.imp fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
      refine ⟨i.val, i.2.le, fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
      · by_contra hc
        exact (Finset.mem_filter.1 hi).2 (hS i k (not_lt.1 hc) hk)
      · by_contra hc
        exact absurd (hmin k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)) (not_le.2 hk)
    · push Not at h
      exact ⟨a.data.length, le_rfl, fun i => ⟨fun _ => i.2, fun _ => h i⟩⟩
  obtain ⟨n, hn, h⟩ := key
  exact ⟨n, hn, h, Finset.sum_congr rfl fun i _ => if_congr (h i) rfl rfl⟩

/-- A sum over an upper set of places is a sum of last weights. -/
theorem sum_upper (a : CircleWord) {S : a.Idx → Prop} (hS : ∀ i j, i ≤ j → S i → S j) :
    ∃ n ≤ a.data.length, (∀ i, S i ↔ n ≤ i.val) ∧ (∑ i, if S i then a.ρ i else 0) = suf a n := by
  obtain ⟨n, hn, h, -⟩ := sum_lower a (S := fun i => ¬ S i) fun i j hij hj hi => hj (hS i j hij hi)
  have h' : ∀ i, S i ↔ n ≤ i.val := fun i => by rw [← not_lt, ← h i, not_not]
  exact ⟨n, hn, h', Finset.sum_congr rfl fun i _ => if_congr (h' i) rfl rfl⟩

theorem Strict.legal {q : ℝ} {j : ℕ} {a : CircleWord} (h : Strict q j a) : a.legal := by
  refine ⟨h.ord, fun x _ => ⟨?_, ?_⟩⟩
  · obtain ⟨n, -, -, hn⟩ := sum_lower a (S := fun i => a.gap i ≤ x)
      fun i k hik hk => (h.ord.1 hik).trans hk
    rw [hn]; exact h.pre n
  · obtain ⟨n, -, -, hn⟩ := sum_upper a (S := fun i => x ≤ a.gap i)
      fun i k hik hi => le_trans hi (h.ord.1 hik)
    rw [hn]; exact h.suf n

/-! ### The opened word -/

variable {o : Opening} {q : ℝ} {j : ℕ}

theorem cum_right_open (g : Geo o) (r : ℝ) :
    ∃ n, (∀ i : o.a.Idx, (Rt o i ∧ o.location i ≤ r) ↔ i.val < n) ∧ o.word.cum .right r = pre o.a n := by
  have hs := location_sign o g.z_pos g.marks g.ordered
  obtain ⟨n, -, hn, he⟩ := sum_lower o.a (S := fun i => Rt o i ∧ o.location i ≤ r)
    fun i k hik hk => by
      have h1 : Rt o i := lt_of_le_of_lt (g.ordered.1 hik) hk.1
      exact ⟨h1, (location_mono o g.z_pos g.marks g.ordered (g.ordered.1 hik)
        ⟨fun _ => hk.1, fun _ => h1⟩).trans hk.2⟩
  refine ⟨n, hn, ?_⟩
  rw [← he]
  have h1 := sum_right o fun p => if |p.1| ≤ r then p.2 else 0
  refine h1.trans (Finset.sum_congr rfl fun i _ => ?_)
  by_cases hi : Rt o i
  · simp only [hi, ite_true, true_and, abs_of_nonneg ((hs i).1 hi)]
  · simp only [hi, ite_false, false_and]

theorem cum_left_open (g : Geo o) (r : ℝ) :
    ∃ n, (∀ i : o.a.Idx, (¬ Rt o i ∧ -r ≤ o.location i) ↔ n ≤ i.val) ∧
      o.word.cum .left r = suf o.a n := by
  have hs := location_sign o g.z_pos g.marks g.ordered
  obtain ⟨n, -, hn, he⟩ := sum_upper o.a (S := fun i => ¬ Rt o i ∧ -r ≤ o.location i)
    fun i k hik hi => by
      have h1 : ¬ Rt o k := fun hc => hi.1 (lt_of_le_of_lt (g.ordered.1 hik) hc)
      exact ⟨h1, hi.2.trans (location_mono o g.z_pos g.marks g.ordered (g.ordered.1 hik)
        ⟨fun h => absurd h hi.1, fun h => absurd h h1⟩)⟩
  refine ⟨n, hn, ?_⟩
  rw [← he]
  have h1 := sum_left o g.gap_ne fun p => if |p.1| ≤ r then p.2 else 0
  refine h1.trans (Finset.sum_congr rfl fun i _ => ?_)
  by_cases hi : Rt o i
  · simp only [hi, ite_true, not_true, false_and, ite_false]
  · simp only [hi, ite_false, not_false_eq_true, true_and, abs_of_nonpos ((hs i).2 hi), neg_le]

theorem word_legal (g : Geo o) (h : Strict q j o.a) : o.word.legal := by
  refine ⟨word_ordered o g.z_pos g.marks g.ordered, fun s r _ => ?_⟩
  cases s
  · obtain ⟨n, -, hn⟩ := cum_left_open g r
    rw [hn]; exact h.suf n
  · obtain ⟨n, -, hn⟩ := cum_right_open g r
    rw [hn]; exact h.pre n

/-! ### Contacts of a chord -/

/-- A legal chord does not meet its marks, nor the places where the reading is at least `avoid k`. -/
theorem ae_chord {k : ℝ} (hk : ordinary k) {v : Word} (hv : v.legal) (s : Side) :
    ∀ᵐ c ∂chordal k v, ∀ x ∈ c.realTrace, x ∈ s.ray → x ∉ v.marks ∧ v.cum s |x| < avoid k := by
  have hr := N5_2.ready_of_legal hv
  have hcrit : crit k < -2 ∨ crit k = -2 := by
    rcases hk.2.lt_or_eq with h | h
    · left; unfold crit; linarith
    · right; unfold crit; rw [h]; norm_num
  have hc2 : crit k ≤ -2 := hcrit.elim le_of_lt le_of_eq
  have hq : ∀ pq : ℚ × ℚ, ∀ᵐ c ∂chordal k v,
      (∃ r, OpenReading v s (Ioo (pq.1 : ℝ) pq.2) r ∧ avoid k ≤ r) →
        Disjoint c.realTrace (Ioo (pq.1 : ℝ) pq.2) := by
    intro pq
    by_cases h : ∃ r, OpenReading v s (Ioo (pq.1 : ℝ) pq.2) r ∧ avoid k ≤ r
    · obtain ⟨r, hr1, hr2⟩ := h
      filter_upwards [IGBlueprint.Lib.N5_1Full.n5_1_full k v s _ r hk hr hr1 hr2] with c hc _ using hc
    · exact Eventually.of_forall fun c hc => absurd hc h
  have hfin := N6_3.ae_finish_legal hk.1 hv
  have hmark : ∀ᵐ c ∂chordal k v, ∀ x ∈ c.realTrace, x ∈ s.ray → x ∉ v.marks := by
    cases s
    · have hj : ∀ i : Fin v.left.length, ∀ᵐ c ∂chordal k v,
          v.xL i < 0 → c.finish = pole → v.xL i ∉ c.realTrace := by
        intro i
        by_cases hz : v.xL i < 0
        · filter_upwards [N15_2.novisit_left hk.1 hv.1 i hz (fun r hr _ => hv.2 .left r hr)
            (hc2.trans_lt (hv.2 .left _ (abs_nonneg _)))] with c hc _ using hc
        · exact Eventually.of_forall fun c h => absurd h hz
      filter_upwards [hfin, ae_all_iff.2 hj] with c hf hj x hxc hxs hxm
      have hx0 : x < 0 := by
        have : 0 < -1 * x := hxs
        linarith
      rcases hxm with h0 | ⟨i, hi⟩ | ⟨i, hi⟩
      · exact absurd h0 hx0.ne
      · subst hi; exact hj i hx0 hf hxc
      · have := hv.1.2.2.2 i
        rw [hi] at this; linarith
    · have hj : ∀ i : Fin v.right.length, ∀ᵐ c ∂chordal k v,
          0 < v.xR i → c.finish = pole → v.xR i ∉ c.realTrace := by
        intro i
        by_cases hz : 0 < v.xR i
        · filter_upwards [N15_3.novisit_right hk.1 hv.1 i hz (fun r hr _ => hv.2 .right r hr)
            (hc2.trans_lt (hv.2 .right _ hz.le))] with c hc _ using hc
        · exact Eventually.of_forall fun c h => absurd h hz
      filter_upwards [hfin, ae_all_iff.2 hj] with c hf hj x hxc hxs hxm
      have hx0 : 0 < x := by
        have : 0 < 1 * x := hxs
        linarith
      rcases hxm with h0 | ⟨i, hi⟩ | ⟨i, hi⟩
      · exact absurd h0 hx0.ne'
      · have := hv.1.2.1 i
        rw [hi] at this; linarith
      · subst hi; exact hj i hx0 hf hxc
  filter_upwards [ae_all_iff.2 hq, hmark] with c hc hm x hxc hxs
  refine ⟨hm x hxc hxs, ?_⟩
  by_contra hcon
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((N14_1.eventually_cum_abs hv.1 s hxs (hm x hxc hxs)).and ((N14_1.isOpen_ray s).mem_nhds hxs))
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - ε < x by linarith)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show x < x + ε by linarith)
  have hsub : ∀ y ∈ Ioo (p : ℝ) r, dist y x < ε := fun y hy => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  have hOR : OpenReading v s (Ioo ((p, r).1 : ℝ) (p, r).2) (v.cum s |x|) :=
    ⟨isOpen_Ioo, isConnected_Ioo (show (p : ℝ) < r by linarith),
      fun y hy => (hball (hsub y hy)).2, fun y hy => (hball (hsub y hy)).1⟩
  exact Set.disjoint_left.1 (hc (p, r) ⟨_, hOR, not_lt.1 hcon⟩) hxc ⟨hp2, hr1⟩

theorem mem_marks_location (g : Geo o) (i : o.a.Idx) : o.location i ∈ o.word.marks := by
  by_cases hi : Rt o i
  · refine Or.inr (Or.inr ?_)
    have : (o.location i, o.a.ρ i) ∈ o.word.right := by
      unfold Opening.word
      refine List.mem_map.2 ⟨i, List.mem_filter.2 ⟨by simp, ?_⟩, rfl⟩
      exact decide_eq_true hi
    obtain ⟨n, hn, he⟩ := List.mem_iff_getElem.1 this
    exact ⟨⟨n, hn⟩, congrArg Prod.fst he⟩
  · refine Or.inr (Or.inl ?_)
    have : (o.location i, o.a.ρ i) ∈ o.word.left := by
      unfold Opening.word
      refine List.mem_map.2 ⟨i, List.mem_filter.2 ⟨by simp, ?_⟩, rfl⟩
      exact decide_eq_true (lt_of_le_of_ne (not_lt.1 hi) (g.gap_ne i).symm)
    obtain ⟨n, hn, he⟩ := List.mem_iff_getElem.1 this
    exact ⟨⟨n, hn⟩, congrArg Prod.fst he⟩

/-- **The chord of the opened word meets the line strictly beyond the source.** -/
theorem ae_contact (hq : ordinary q) (g : Geo o) (h : Strict q j o.a) :
    ∀ᵐ c ∂chordal q o.word, c.Simple ∧ c.start = realPt 0 ∧
      (∀ x ∈ c.realTrace, 0 < x → Rt o ⟨j, h.lt⟩ ∧ o.location ⟨j, h.lt⟩ < x) ∧
      ∀ x ∈ c.realTrace, x < 0 → ¬ Rt o ⟨j, h.lt⟩ ∧ x < o.location ⟨j, h.lt⟩ := by
  have hl := word_legal g h
  have hr := N5_2.ready_of_legal hl
  filter_upwards [ae_chord hq hl .right, ae_chord hq hl .left,
    N8_1Fin.ae_simple (s := .left) hq hr fun r hr => hl.2 _ r hr,
    N4_3Start.ae_start hq.1 hl.1 (PathMeasurable.aemeasurable_path hq.1 hl.1)] with c h1 h2 h3 h4
  refine ⟨h3, h4, fun x hx hx0 => ?_, fun x hx hx0 => ?_⟩
  · obtain ⟨hm, hc⟩ := h1 x hx (show 0 < 1 * x by linarith)
    rw [abs_of_pos hx0] at hc
    obtain ⟨n, hn, he⟩ := cum_right_open g x
    have hjn : j < n := by
      by_contra hcon
      exact absurd (h.npre n (not_lt.1 hcon)) (not_le.2 (he ▸ hc))
    obtain ⟨h5, h6⟩ := (hn ⟨j, h.lt⟩).2 hjn
    exact ⟨h5, lt_of_le_of_ne h6 fun h0 => hm (h0 ▸ mem_marks_location g _)⟩
  · obtain ⟨hm, hc⟩ := h2 x hx (show 0 < -1 * x by linarith)
    rw [abs_of_neg hx0] at hc
    obtain ⟨n, hn, he⟩ := cum_left_open g (-x)
    have hjn : n ≤ j := by
      by_contra hcon
      exact absurd (h.nsuf n (not_le.1 hcon)) (not_le.2 (he ▸ hc))
    obtain ⟨h5, h6⟩ := (hn ⟨j, h.lt⟩).2 hjn
    rw [neg_neg] at h6
    exact ⟨h5, lt_of_le_of_ne h6 fun h0 => hm (h0 ▸ mem_marks_location g _)⟩

end IGBlueprint.Lib.N40_2Cor
