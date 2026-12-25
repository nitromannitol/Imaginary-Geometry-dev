import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.S76QuantumData
import MoT.Pf.S02_B6b

/-!
# 4.B3c, part A: one path between two inverse local times, read from its excursions

`x ≥ 0` is a continuous path, `l` a clock of its zero set, which is Lebesgue null and contains `0`. The labels are `v ∈ gapLabels l`, the gap of
`v` is `(T_{v-}, T_v) = (invL l v, invR l v)`. The lengths of the gaps with labels between `p` and `q` add up to `T_{q-} - T_p` (`tsum_len`), and the
value of `x` at a time is the sum over the gaps of the value of the one excursion which contains the time (`tsum_val`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology MoT.Lev MoT.Pf.S02_B6b
open scoped NNReal ENNReal Classical

namespace MoT.S04B3C

/-- The facts on one path which are used: `x` is continuous, nonnegative, zero on a null set only, `l` is a clock of the zeros, and `T_0 = 0`. -/
structure GoodPath (x : ℝ≥0 → ℝ) (l : ℝ≥0 → ℝ≥0) : Prop where
  cont : Continuous x
  nonneg : ∀ t, 0 ≤ x t
  null : volume {s : ℝ | 0 ≤ s ∧ x s.toNNReal = 0} = 0
  clock : IsClock {t | x t = 0} l
  start : invR l 0 = 0

variable {x : ℝ≥0 → ℝ} {l : ℝ≥0 → ℝ≥0}

theorem lt_l_of_invR_lt (h : IsClock {t | x t = 0} l) {v t : ℝ≥0} (ht : invR l v < t) : v < l t := by
  obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt (h.top.eventually_gt_atTop v).exists ht
  exact lt_of_lt_of_le hs (h.mono hst.le)

theorem zero_invR (h : IsClock {t | x t = 0} l) (v : ℝ≥0) : x (invR l v) = 0 := by
  refine (h.supp _).2 fun ε hε => ?_
  exact (h.mono tsub_le_self).trans_lt ((l_invR h v).trans_lt (lt_l_of_invR_lt h (lt_add_of_pos_right _ hε)))

theorem zero_invL (h : GoodPath x l) (v : ℝ≥0) : x (invL l v) = 0 := by
  rcases eq_zero_or_pos v with rfl | hv
  · have h0 : invL l 0 = 0 := le_antisymm ((invL_le_invR h.clock 0).trans h.start.le) zero_le
    rw [h0, ← h.start]
    exact zero_invR h.clock 0
  · refine (h.clock.supp _).2 fun ε hε => ?_
    have hL : 0 < invL l v := pos_iff_ne_zero.2 fun e => by
      have := l_invL h.clock v
      rw [e, h.clock.zero] at this
      exact hv.ne this
    have h1 : l (invL l v - ε) < v := not_le.1 fun hle => not_lt.2 ((invL_le_iff h.clock _ _).2 hle) (tsub_lt_self hL hε)
    exact h1.trans_le ((l_invL h.clock v).ge.trans (h.clock.mono le_self_add))

theorem l_eq_of_mem (h : IsClock {t | x t = 0} l) {v t : ℝ≥0} (ht : t ∈ Ioo (invL l v) (invR l v)) : l t = v :=
  le_antisymm ((h.mono ht.2.le).trans (l_invR h v).le) ((l_invL h v).ge.trans (h.mono ht.1.le))

theorem ne_zero_of_mem (h : IsClock {t | x t = 0} l) {v t : ℝ≥0} (ht : t ∈ Ioo (invL l v) (invR l v)) : x t ≠ 0 := fun h0 => by
  obtain ⟨a, ha1, ha2⟩ := exists_between ht.1
  obtain ⟨b, hb1, hb2⟩ := exists_between ht.2
  have h1 := (h.supp t).1 h0 (min (t - a) (b - t)) (lt_min (tsub_pos_of_lt ha2) (tsub_pos_of_lt hb1))
  have e1 : a ≤ t - min (t - a) (b - t) := le_tsub_of_add_le_left (by
    calc min (t - a) (b - t) + a ≤ (t - a) + a := by gcongr; exact min_le_left _ _
      _ = t := tsub_add_cancel_of_le ha2.le)
  have e2 : t + min (t - a) (b - t) ≤ b :=
    calc t + min (t - a) (b - t) ≤ t + (b - t) := by gcongr; exact min_le_right _ _
      _ = b := add_tsub_cancel_of_le hb1.le
  have h2 := (h.mono e1).trans_lt (h1.trans_le (h.mono e2))
  rw [l_eq_of_mem h ⟨ha1, ha2.trans ht.2⟩, l_eq_of_mem h ⟨ht.1.trans hb1, hb2⟩] at h2
  exact lt_irrefl _ h2

/-- A time which is not a zero lies in the gap with label `l t`. -/
theorem mem_gap (h : GoodPath x l) {t : ℝ≥0} (ht : x t ≠ 0) : t ∈ Ioo (invL l (l t)) (invR l (l t)) := by
  refine ⟨lt_of_le_of_ne ((invL_le_iff h.clock _ _).2 le_rfl) fun e => ht (by rw [← e]; exact zero_invL h _), ?_⟩
  refine lt_of_le_of_ne (not_lt.1 fun hlt => lt_irrefl _ (lt_l_of_invR_lt h.clock hlt)) fun e => ht ?_
  conv_lhs => rw [e]
  exact zero_invR h.clock _

theorem label_mem (h : GoodPath x l) {t : ℝ≥0} (ht : x t ≠ 0) : l t ∈ gapLabels l := (mem_gap h ht).1.trans (mem_gap h ht).2

theorem invR_le_invL (h : IsClock {t | x t = 0} l) {p q : ℝ≥0} (hpq : p < q) : invR l p ≤ invL l q :=
  not_lt.1 fun hlt => not_lt.2 (le_of_lt_invR' hlt) ((l_invL h q).symm ▸ hpq)

theorem countable_gapLabels (h : IsClock {t | x t = 0} l) : (gapLabels l).Countable := by
  have h1 : (invL l '' gapLabels l).Countable := by
    refine Set.PairwiseDisjoint.countable_of_Ioo (y := fun a => invR l (l a)) ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hne
      simp only [Function.onFun, l_invL h]
      refine disjoint_left.2 fun t ht ht' => hne ?_
      rw [← l_eq_of_mem h ht, ← l_eq_of_mem h ht']
    · rintro _ ⟨v, hv, rfl⟩
      rw [l_invL h]; exact hv
  exact countable_of_injective_of_countable_image (fun v _ w _ e => by rw [← l_invL h v, ← l_invL h w, e]) h1

/-- **The lengths add up**: no time is lost, since the zeros are null. -/
theorem tsum_len (h : GoodPath x l) (p q : ℝ≥0) :
    ∑' v : gapLabels l, (if p < (v : ℝ≥0) ∧ (v : ℝ≥0) < q then ((invR l v - invL l v : ℝ≥0) : ℝ≥0∞) else 0) =
      ((invL l q - invR l p : ℝ≥0) : ℝ≥0∞) := by
  have hc := h.clock
  have : Countable (gapLabels l) := (countable_gapLabels hc).to_subtype
  let I : gapLabels l → Set ℝ := fun v => if p < (v : ℝ≥0) ∧ (v : ℝ≥0) < q then Ioo (invL l v : ℝ) (invR l v) else ∅
  have hI : ∀ v : gapLabels l, volume (I v) = if p < (v : ℝ≥0) ∧ (v : ℝ≥0) < q then ((invR l v - invL l v : ℝ≥0) : ℝ≥0∞) else 0 := fun v => by
    simp only [I]
    split_ifs
    · rw [Real.volume_Ioo, ← NNReal.coe_sub (invL_le_invR hc _), ENNReal.ofReal_coe_nnreal]
    · simp
  have key : ∀ {v : gapLabels l} {s : ℝ}, s ∈ I v → 0 ≤ s ∧ (p < (v : ℝ≥0) ∧ (v : ℝ≥0) < q) ∧ s.toNNReal ∈ Ioo (invL l v) (invR l v) := by
    intro v s hs
    simp only [I] at hs
    split_ifs at hs with hv
    · have h0 : 0 ≤ s := (NNReal.coe_nonneg _).trans hs.1.le
      exact ⟨h0, hv, Real.lt_toNNReal_iff_coe_lt.2 hs.1, (Real.toNNReal_lt_iff_lt_coe h0).2 hs.2⟩
    · exact hs.elim
  have hd : Pairwise (Function.onFun Disjoint I) := fun v w hvw => disjoint_left.2 fun s hs hs' => hvw (Subtype.ext (by
    rw [← l_eq_of_mem hc (key hs).2.2, ← l_eq_of_mem hc (key hs').2.2]))
  have hm : ∀ v, MeasurableSet (I v) := fun v => by
    simp only [I]; split_ifs
    · exact measurableSet_Ioo
    · exact MeasurableSet.empty
  rw [← tsum_congr hI, ← measure_iUnion hd hm]
  have hsub : (⋃ v, I v) ⊆ Ioo (invR l p : ℝ) (invL l q) := iUnion_subset fun v s hs => by
    obtain ⟨h0, hv, h1⟩ := key hs
    rw [← Real.coe_toNNReal s h0]
    exact ⟨NNReal.coe_lt_coe.2 ((invR_le_invL hc hv.1).trans_lt h1.1), NNReal.coe_lt_coe.2 (h1.2.trans_le (invR_le_invL hc hv.2))⟩
  have hsup : Ioo (invR l p : ℝ) (invL l q) ⊆ (⋃ v, I v) ∪ {s : ℝ | 0 ≤ s ∧ x s.toNNReal = 0} := fun s hs => by
    have h0 : 0 ≤ s := (NNReal.coe_nonneg _).trans hs.1.le
    by_cases hx : x s.toNNReal = 0
    · exact Or.inr ⟨h0, hx⟩
    refine Or.inl (mem_iUnion.2 ⟨⟨l s.toNNReal, label_mem h hx⟩, ?_⟩)
    have h1 : p < l s.toNNReal := lt_l_of_invR_lt hc (Real.lt_toNNReal_iff_coe_lt.2 hs.1)
    have h2 : l s.toNNReal < q := not_le.1 fun hle => not_lt.2 ((invL_le_iff hc _ _).2 hle) ((Real.toNNReal_lt_iff_lt_coe h0).2 hs.2)
    simp only [I]
    rw [ite_eq_left ⟨h1, h2⟩]
    have h3 := mem_gap h hx
    exact ⟨Real.lt_toNNReal_iff_coe_lt.1 h3.1, (Real.toNNReal_lt_iff_lt_coe h0).1 h3.2⟩
  have e : volume (⋃ v, I v) = volume (Ioo (invR l p : ℝ) (invL l q)) := by
    refine le_antisymm (measure_mono hsub) ((measure_mono hsup).trans ((measure_union_le _ _).trans ?_))
    rw [h.null, add_zero]
  rw [e, Real.volume_Ioo, ENNReal.ofReal, NNReal.sub_def]

/-- **The value at a time** is the value of the one excursion which contains it. -/
theorem tsum_val (h : GoodPath x l) {u u' t : ℝ≥0} (h1 : invR l u ≤ t) (h2 : t ≤ invL l u') :
    ∑' v : gapLabels l, (if u < (v : ℝ≥0) ∧ (v : ℝ≥0) < u' then
      ENNReal.ofReal (if t ∈ Ioo (invL l v) (invR l v) then x t else 0) else 0) = ENNReal.ofReal (x t) := by
  have hc := h.clock
  by_cases hx : x t = 0
  · simp [hx]
  have h3 : u < l t := lt_l_of_invR_lt hc (lt_of_le_of_ne h1 fun e => hx (by rw [← e]; exact zero_invR hc u))
  have h4 : l t < u' := not_le.1 fun hle => hx (by
    rw [le_antisymm h2 ((invL_le_iff hc _ _).2 hle)]; exact zero_invL h u')
  rw [tsum_eq_single ⟨l t, label_mem h hx⟩]
  · rw [ite_eq_left ⟨h3, h4⟩, ite_eq_left (mem_gap h hx)]
  · intro v hv
    have : t ∉ Ioo (invL l v) (invR l v) := fun hm => hv (Subtype.ext (l_eq_of_mem hc hm).symm)
    simp [this]

/-! ## The excursion of a label, read forwards and backwards -/

theorem value_clip {a b t : ℝ≥0} (ha : x a = 0) (hb : x b = 0) (hab : a ≤ b) :
    x (max a (min t b)) = if t ∈ Ioo a b then x t else 0 := by
  split_ifs with ht
  · rw [min_eq_left ht.2.le, max_eq_right ht.1.le]
  · rcases le_or_gt t a with h | h
    · rw [max_eq_left ((min_le_left _ _).trans h), ha]
    · have : b ≤ t := not_lt.1 fun h' => ht ⟨h, h'⟩
      rw [min_eq_right this, max_eq_right hab, hb]

theorem arith_fwd {a b c d q : ℝ≥0} (h1 : c ≤ a) (h2 : a ≤ b) (h3 : b ≤ d) :
    a + min (q - (a - c)) (b - a) = max a (min (c + min q (d - c)) b) := by
  rw [← NNReal.coe_inj]
  have h1' := NNReal.coe_le_coe.2 h1
  have h2' := NNReal.coe_le_coe.2 h2
  have h3' := NNReal.coe_le_coe.2 h3
  have hq := q.coe_nonneg
  push_cast [NNReal.coe_sub_def]
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem arith_bwd {a b c d q : ℝ≥0} (h1 : c ≤ a) (h2 : a ≤ b) (h3 : b ≤ d) :
    a + min (b - a - (q - (d - b))) (b - a) = max a (min (d - min q (d - c)) b) := by
  obtain ⟨k, rfl⟩ := exists_add_of_le h1
  obtain ⟨m, rfl⟩ := exists_add_of_le h2
  obtain ⟨n, rfl⟩ := exists_add_of_le h3
  have e : c + k + m + n - c = k + m + n := by rw [add_assoc, add_assoc, add_tsub_cancel_left, add_assoc]
  rw [min_eq_left tsub_le_self, add_tsub_cancel_left, add_tsub_cancel_left, e]
  rcases le_total q n with hq | hq
  · obtain ⟨r, rfl⟩ := exists_add_of_le hq
    rw [tsub_eq_zero_of_le hq, tsub_zero, min_eq_left (hq.trans le_add_self), ← add_assoc, add_right_comm _ q r, add_tsub_cancel_right,
      min_eq_right le_self_add, max_eq_right le_self_add]
  obtain ⟨r, rfl⟩ := exists_add_of_le hq
  rw [add_tsub_cancel_left]
  rcases le_total r m with hr | hr
  · obtain ⟨w, rfl⟩ := exists_add_of_le hr
    have e1 : n + r ≤ k + (r + w) + n := by rw [add_comm n r]; gcongr; exact le_self_add.trans le_add_self
    have e2 : c + k + (r + w) + n - (n + r) = c + k + w := tsub_eq_of_eq_add (by ring)
    rw [add_tsub_cancel_left, min_eq_left e1, e2, min_eq_left (by gcongr; exact le_add_self), max_eq_right le_self_add]
  · have e1 : c + k + m + n - min (n + r) (k + m + n) ≤ c + k := by
      rw [tsub_le_iff_right, ← min_add_add_left]
      refine le_min ?_ ?_
      · calc c + k + m + n = c + k + (n + m) := by ring
          _ ≤ c + k + (n + r) := by gcongr
      · calc c + k + m + n = c + (k + m + n) := by ring
          _ ≤ c + k + (k + m + n) := by exact add_le_add le_self_add le_rfl
    rw [tsub_eq_zero_of_le hr, add_zero, max_eq_left ((min_le_left _ _).trans e1)]

theorem piece_fwd (h : GoodPath x l) {u u' v : ℝ≥0} (hv : u < v ∧ v < u') (q : ℝ≥0) :
    piece x (invL l v) (invR l v) (q - (invL l v - invR l u)) =
      if invR l u + min q (invL l u' - invR l u) ∈ Ioo (invL l v) (invR l v) then x (invR l u + min q (invL l u' - invR l u)) else 0 := by
  have hc := h.clock
  rw [piece, zero_invL h, sub_zero, arith_fwd (invR_le_invL hc hv.1) (invL_le_invR hc v) (invR_le_invL hc hv.2),
    value_clip (zero_invL h v) (zero_invR hc v) (invL_le_invR hc v)]

theorem piece_bwd (h : GoodPath x l) {u u' v : ℝ≥0} (hv : u < v ∧ v < u') (q : ℝ≥0) :
    piece x (invL l v) (invR l v) (invR l v - invL l v - (q - (invL l u' - invR l v))) =
      if invL l u' - min q (invL l u' - invR l u) ∈ Ioo (invL l v) (invR l v) then x (invL l u' - min q (invL l u' - invR l u)) else 0 := by
  have hc := h.clock
  rw [piece, zero_invL h, sub_zero, arith_bwd (invR_le_invL hc hv.1) (invL_le_invR hc v) (invR_le_invL hc hv.2),
    value_clip (zero_invL h v) (zero_invR hc v) (invL_le_invR hc v)]

theorem continuous_piece (h : Continuous x) (a b : ℝ≥0) : Continuous (piece x a b) := by unfold piece; fun_prop

/-- The mark of a gap is not the zero path. -/
theorem exists_piece_pos (h : GoodPath x l) {v : ℝ≥0} (hv : v ∈ gapLabels l) : ∃ s, 0 < piece x (invL l v) (invR l v) s := by
  obtain ⟨t, h1, h2⟩ := exists_between (show invL l v < invR l v from hv)
  refine ⟨t - invL l v, ?_⟩
  rw [piece, zero_invL h, sub_zero, min_eq_left (tsub_le_tsub_right h2.le _), add_tsub_cancel_of_le h1.le]
  exact lt_of_le_of_ne (h.nonneg t) (ne_zero_of_mem h.clock ⟨h1, h2⟩).symm

end MoT.S04B3C
