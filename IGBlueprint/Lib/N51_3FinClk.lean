import IGBlueprint.Lib.N17_3Fin

/-!
# Node 51.3: a clock which stops at a dense countable set of places

`exists_clock`: for a sequence `t` which is dense in `[0,1]` there is a continuous monotone map `T` of `[0,1]` onto itself whose flat intervals are
the intervals `[L x, R x]` at the places `x` of the sequence. `L x` and `R x` are the masses of `[0,x)` and `[0,x]` for the weights `2^(-i-1)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N51_3Fin

local notation "I" => unitInterval

/-- The clock `T` with the flat intervals `[L x, R x]`. -/
structure Clk (t : ℕ → ℝ) (T L R : ℝ → ℝ) : Prop where
  maps : ∀ s ∈ I, T s ∈ I
  mem : ∀ s ∈ I, L (T s) ≤ s ∧ s ≤ R (T s)
  uniq : ∀ s ∈ I, ∀ x ∈ I, L x ≤ s → s ≤ R x → T s = x
  rng : ∀ x ∈ I, 0 ≤ L x ∧ L x ≤ R x ∧ R x ≤ 1
  jump : ∀ x ∈ I, L x < R x ↔ ∃ j, t j = x
  lt : ∀ x ∈ I, ∀ y ∈ I, x < y → R x < L y

/-- The weights. -/
def wt (i : ℕ) : ℝ := (1/2) ^ (i + 1)

theorem wt_pos (i : ℕ) : 0 < wt i := by unfold wt; positivity

theorem wt_sum : HasSum wt 1 := by
  have h := (hasSum_geometric_two).mul_left (1/2 : ℝ)
  have e : (1/2 : ℝ) * 2 = 1 := by norm_num
  rw [e] at h
  have e' : wt = fun i => (1/2 : ℝ) * (1/2) ^ i := by funext i; unfold wt; ring
  rw [e']; exact h

/-- The mass of a set of indices. -/
def ms (p : ℕ → Prop) : ℝ := ∑' i, if p i then wt i else 0

theorem ms_sm (p : ℕ → Prop) : Summable fun i => if p i then wt i else 0 :=
  Summable.of_nonneg_of_le (fun i => by split_ifs; exacts [(wt_pos i).le, le_rfl]) (fun i => by split_ifs; exacts [le_rfl, (wt_pos i).le]) wt_sum.summable

theorem ms_mono {p q : ℕ → Prop} (h : ∀ i, p i → q i) : ms p ≤ ms q :=
  (ms_sm p).tsum_le_tsum (fun i => by
    by_cases h1 : p i
    · rw [if_pos h1, if_pos (h i h1)]
    · rw [if_neg h1]; split_ifs; exacts [(wt_pos i).le, le_rfl]) (ms_sm q)

theorem ms_nonneg (p : ℕ → Prop) : 0 ≤ ms p := tsum_nonneg fun i => by split_ifs; exacts [(wt_pos i).le, le_rfl]

theorem ms_true : ms (fun _ => True) = 1 := by unfold ms; simp only [if_true]; exact wt_sum.tsum_eq

theorem ms_false : ms (fun _ => False) = 0 := by unfold ms; simp

theorem ms_add {p q : ℕ → Prop} (h : ∀ i, p i → q i) {j : ℕ} (hj : ¬ p j) (hj' : q j) : ms p + wt j ≤ ms q := by
  have h1 : HasSum (fun i => if i = j then wt j else 0) (wt j) := hasSum_ite_eq j (wt j)
  have h2 := (ms_sm p).hasSum.add h1
  refine hasSum_le (fun i => ?_) h2 (ms_sm q).hasSum
  by_cases h3 : i = j
  · subst h3; rw [if_neg hj, if_pos rfl, if_pos hj', zero_add]
  · rw [if_neg h3, add_zero]
    by_cases h4 : p i
    · rw [if_pos h4, if_pos (h i h4)]
    · rw [if_neg h4]; split_ifs; exacts [(wt_pos i).le, le_rfl]

theorem ms_congr {p q : ℕ → Prop} (h : ∀ i, p i ↔ q i) : ms p = ms q := le_antisymm (ms_mono fun i => (h i).1) (ms_mono fun i => (h i).2)

theorem ms_le {p : ℕ → Prop} {b : ℝ} (h : ∀ s : Finset ℕ, (∀ i ∈ s, p i) → ∑ i ∈ s, wt i ≤ b) : ms p ≤ b := by
  refine (ms_sm p).tsum_le_of_sum_le fun s => ?_
  rw [← Finset.sum_filter]
  exact h _ fun i hi => (Finset.mem_filter.1 hi).2

theorem sum_le_ms {p : ℕ → Prop} {s : Finset ℕ} (h : ∀ i ∈ s, p i) : ∑ i ∈ s, wt i ≤ ms p := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) ((ms_sm p).sum_le_tsum s fun i _ => by split_ifs; exacts [(wt_pos i).le, le_rfl])
  rw [if_pos (h i hi)]

theorem ms_compl (p : ℕ → Prop) : ms p + ms (fun i => ¬ p i) = 1 := by
  rw [← ms_true]
  unfold ms
  rw [← (ms_sm p).tsum_add (ms_sm _)]
  refine tsum_congr fun i => ?_
  by_cases h : p i <;> simp [h]

theorem exists_clock {t : ℕ → ℝ} (ht : closure (range t) = I) :
    ∃ T : ℝ → ℝ, Clk t T (fun x => ms fun i => t i < x) (fun x => ms fun i => t i ≤ x) := by
  have htI : ∀ i, t i ∈ I := fun i => ht ▸ subset_closure (mem_range_self i)
  have hb : ∀ x ∈ I, ∀ y ∈ I, x < y → ∃ i, x < t i ∧ t i < y := fun x hx y hy hxy => by
    have h1 : (x + y) / 2 ∈ closure (range t) := by rw [ht]; exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
    obtain ⟨_, h2, i, rfl⟩ := mem_closure_iff_nhds.1 h1 _ (Ioo_mem_nhds (a := x) (b := y) (by linarith) (by linarith))
    exact ⟨i, h2.1, h2.2⟩
  have hlt : ∀ x ∈ I, ∀ y ∈ I, x < y → ms (fun i => t i ≤ x) < ms fun i => t i < y := fun x hx y hy hxy => by
    obtain ⟨j, h1, h2⟩ := hb x hx y hy hxy
    have := ms_add (p := fun i => t i ≤ x) (q := fun i => t i < y) (fun i h => lt_of_le_of_lt h hxy) (j := j) (not_le.2 h1) h2
    linarith [wt_pos j]
  have hLR : ∀ x, ms (fun i => t i < x) ≤ ms fun i => t i ≤ x := fun x => ms_mono fun i h => le_of_lt h
  have ex : ∀ s ∈ I, ∃ x ∈ I, ms (fun i => t i < x) ≤ s ∧ s ≤ ms fun i => t i ≤ x := by
    intro s hs
    set A := {x ∈ I | ms (fun i => t i < x) ≤ s} with hA
    have h0 : (0:ℝ) ∈ A := ⟨⟨le_rfl, zero_le_one⟩, by
      rw [ms_congr (q := fun _ => False) fun i => iff_false_intro (not_lt.2 (htI i).1), ms_false]; exact hs.1⟩
    have hbd : BddAbove A := ⟨1, fun x hx => hx.1.2⟩
    have hxI : sSup A ∈ I := ⟨le_csSup hbd h0, csSup_le ⟨0, h0⟩ fun x hx => hx.1.2⟩
    refine ⟨sSup A, hxI, ms_le fun S hS => ?_, ?_⟩
    · rcases S.eq_empty_or_nonempty with rfl | hne
      · simpa using hs.1
      · obtain ⟨y, hy, hy'⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ (show S.sup' hne t < sSup A from (Finset.sup'_lt_iff hne).2 fun i hi => hS i hi)
        exact (sum_le_ms fun i hi => (Finset.le_sup' t hi).trans_lt hy').trans hy.2
    · have h1 : ms (fun i => ¬ t i ≤ sSup A) ≤ 1 - s := ms_le fun S hS => by
        rcases S.eq_empty_or_nonempty with rfl | hne
        · simpa using hs.2
        · have h2 : sSup A < S.inf' hne t := (Finset.lt_inf'_iff hne).2 fun i hi => not_le.1 (hS i hi)
          obtain ⟨i0, hi0⟩ := hne
          have h2' : S.inf' ⟨i0, hi0⟩ t ≤ 1 := (Finset.inf'_le t hi0).trans (htI i0).2
          have hyI : (sSup A + S.inf' ⟨i0, hi0⟩ t) / 2 ∈ I := ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
          have h3 : (sSup A + S.inf' ⟨i0, hi0⟩ t) / 2 ∉ A := fun h => by linarith [le_csSup hbd h]
          have h4 : s < ms fun i => t i < (sSup A + S.inf' ⟨i0, hi0⟩ t) / 2 := by by_contra! h; exact h3 ⟨hyI, h⟩
          have h5 := ms_compl fun i => t i < (sSup A + S.inf' ⟨i0, hi0⟩ t) / 2
          have h6 : ∑ i ∈ S, wt i ≤ ms fun i => ¬ t i < (sSup A + S.inf' ⟨i0, hi0⟩ t) / 2 :=
            sum_le_ms fun i hi => not_lt.2 (by linarith [Finset.inf'_le t hi])
          linarith
      linarith [ms_compl fun i => t i ≤ sSup A]
  choose! T hT hT' using ex
  refine ⟨T, hT, hT', fun s hs x hx h1 h2 => ?_, fun x hx => ⟨ms_nonneg _, hLR x, ?_⟩, fun x hx => ⟨fun h => ?_, ?_⟩, hlt⟩
  · obtain ⟨h3, h4⟩ := hT' s hs
    rcases lt_trichotomy (T s) x with h | h | h
    · linarith [hlt _ (hT s hs) x hx h]
    · exact h
    · linarith [hlt x hx _ (hT s hs) h]
  · rw [← ms_true]; exact ms_mono fun _ _ => trivial
  · by_contra! hn
    exact absurd h (not_lt.2 (ms_mono fun i hi => lt_of_le_of_ne hi (hn i)))
  · rintro ⟨j, rfl⟩
    have := ms_add (p := fun i => t i < t j) (q := fun i => t i ≤ t j) (fun i h => le_of_lt h) (j := j) (lt_irrefl _) le_rfl
    linarith [wt_pos j]

namespace Clk
variable {t : ℕ → ℝ} {T L R : ℝ → ℝ} (h : Clk t T L R)
include h

theorem at_L {x : ℝ} (hx : x ∈ I) : T (L x) = x := by
  obtain ⟨h1, h2, h3⟩ := h.rng x hx
  exact h.uniq _ ⟨h1, h2.trans h3⟩ x hx le_rfl h2

theorem at_R {x : ℝ} (hx : x ∈ I) : T (R x) = x := by
  obtain ⟨h1, h2, h3⟩ := h.rng x hx
  exact h.uniq _ ⟨h1.trans h2, h3⟩ x hx h2 le_rfl

theorem mono : MonotoneOn T I := fun s hs s' hs' hss => by
  by_contra! h1
  have := h.lt _ (h.maps _ hs') _ (h.maps _ hs) h1
  linarith [(h.mem s hs).1, (h.mem s' hs').2]

theorem onto : T '' I = I := by
  refine Subset.antisymm (by rintro _ ⟨s, hs, rfl⟩; exact h.maps s hs) fun x hx => ?_
  obtain ⟨h1, h2, h3⟩ := h.rng x hx
  exact ⟨L x, ⟨h1, h2.trans h3⟩, h.at_L hx⟩

theorem zero : T 0 = 0 := by
  obtain ⟨s, hs, e⟩ : (0:ℝ) ∈ T '' I := by rw [h.onto]; exact ⟨le_rfl, zero_le_one⟩
  exact le_antisymm ((h.mono ⟨le_rfl, zero_le_one⟩ hs hs.1).trans e.le) (h.maps 0 ⟨le_rfl, zero_le_one⟩).1

theorem one : T 1 = 1 := by
  obtain ⟨s, hs, e⟩ : (1:ℝ) ∈ T '' I := by rw [h.onto]; exact ⟨zero_le_one, le_rfl⟩
  exact le_antisymm (h.maps 1 ⟨zero_le_one, le_rfl⟩).2 (e.symm.le.trans (h.mono hs ⟨zero_le_one, le_rfl⟩ hs.2))

theorem iff {s x : ℝ} (hs : s ∈ I) (hx : x ∈ I) : T s = x ↔ s ∈ Icc (L x) (R x) :=
  ⟨fun e => e ▸ h.mem s hs, fun hs' => h.uniq s hs x hx hs'.1 hs'.2⟩

theorem cont : ContinuousOn T I := by
  have h1 : Monotone fun s : I => (⟨T s, h.maps s s.2⟩ : I) := fun s s' hs => h.mono s.2 s'.2 hs
  have h2 : Function.Surjective fun s : I => (⟨T s, h.maps s s.2⟩ : I) := fun x => by
    obtain ⟨s, hs, e⟩ : (x:ℝ) ∈ T '' I := by rw [h.onto]; exact x.2
    exact ⟨⟨s, hs⟩, Subtype.ext e⟩
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp (h1.continuous_of_surjective h2)

/-- Between two times there is a flat interval. -/
theorem flat (ht : closure (range t) = I) {s s' : ℝ} (hs : s ∈ I) (hs' : s' ∈ I) (hss : s < s') :
    ∃ j, ∃ a b, s ≤ a ∧ a < b ∧ b ≤ s' ∧ Icc a b ⊆ Icc (L (t j)) (R (t j)) := by
  rcases (h.mono hs hs' hss.le).lt_or_eq with h1 | h1
  · have h2 : (T s + T s') / 2 ∈ closure (range t) := by
      rw [ht]; exact ⟨by linarith [(h.maps s hs).1, (h.maps s' hs').1], by linarith [(h.maps s hs).2, (h.maps s' hs').2]⟩
    obtain ⟨_, h3, j, rfl⟩ := mem_closure_iff_nhds.1 h2 _ (Ioo_mem_nhds (a := T s) (b := T s') (by linarith) (by linarith))
    have hj : t j ∈ I := ⟨(h.maps s hs).1.trans h3.1.le, h3.2.le.trans (h.maps s' hs').2⟩
    refine ⟨j, L (t j), R (t j), ?_, (h.jump _ hj).2 ⟨j, rfl⟩, ?_, Subset.rfl⟩
    · exact (h.mem s hs).2.trans (h.lt _ (h.maps s hs) _ hj h3.1).le
    · exact (h.lt _ hj _ (h.maps s' hs') h3.2).le.trans (h.mem s' hs').1
  · have h2 := h.mem s hs
    have h3 := h.mem s' hs'
    rw [← h1] at h3
    obtain ⟨j, hj⟩ := (h.jump _ (h.maps s hs)).1 (h2.1.trans_lt (hss.trans_le h3.2))
    exact ⟨j, s, s', le_rfl, hss, le_rfl, by rw [hj]; exact Icc_subset_Icc h2.1 h3.2⟩

end Clk

end IGBlueprint.Lib.N51_3Fin
