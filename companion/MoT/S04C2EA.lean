import Mathlib

/-!
# Intervals of given lengths put one after another in the order of their labels

`ι` is countable, `l : ι → ℝ` are different labels, `b : ι → [0,∞]` are lengths. `wt b D` is the total length of the members of `D`. The interval of `i` goes from
`wt b {l < l i}` to `wt b {l ≤ l i}`. `rest l b` is the set of points of `[0,∞)` in no open interval. It is null (`volume_rest`), it is the closure of the
end points (`rest_eq_closure`), and it is order isomorphic to the lower sets of labels which are not everything; so two families of lengths with the
same labels have isomorphic rests (`existsUnique_iso`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MoT.S04C2E

variable {ι : Type*} {l : ι → ℝ} {b : ι → ℝ≥0∞}

/-- The total length of the members of `D`. -/
def wt (b : ι → ℝ≥0∞) (D : Set ι) : ℝ≥0∞ := ∑' j : D, b j

theorem wt_mono (b : ι → ℝ≥0∞) {D E : Set ι} (h : D ⊆ E) : wt b D ≤ wt b E := ENNReal.tsum_mono_subtype b h

/-- The beginning and the end of the interval `i`. -/
def beg (l : ι → ℝ) (b : ι → ℝ≥0∞) (i : ι) : ℝ≥0∞ := wt b {j | l j < l i}
def fin (l : ι → ℝ) (b : ι → ℝ≥0∞) (i : ι) : ℝ≥0∞ := wt b {j | l j ≤ l i}

/-- Lengths are positive, every prefix is finite, the total is infinite. -/
structure Good (l : ι → ℝ) (b : ι → ℝ≥0∞) : Prop where
  inj : Function.Injective l
  pos : ∀ i, 0 < b i
  lt_top : ∀ i, fin l b i < ⊤
  top : wt b univ = ⊤

/-- The points of `[0,∞)` which lie in no open interval. -/
def rest (l : ι → ℝ) (b : ι → ℝ≥0∞) : Set ℝ := {x | 0 ≤ x ∧ ∀ i, ENNReal.ofReal x ∉ Ioo (beg l b i) (fin l b i)}

/-- The members whose interval ends before `x`. -/
def low (l : ι → ℝ) (b : ι → ℝ≥0∞) (x : ℝ) : Set ι := {i | fin l b i ≤ ENNReal.ofReal x}

/-- A set of members which contains everything with a smaller label. -/
def Low (l : ι → ℝ) (D : Set ι) : Prop := ∀ i ∈ D, ∀ j, l j ≤ l i → j ∈ D

theorem fin_eq (hl : Function.Injective l) (i : ι) : fin l b i = beg l b i + b i := by
  have e : {j | l j ≤ l i} = {j | l j < l i} ∪ {i} := by
    ext j; simp only [mem_ofPred_eq, mem_union, mem_singleton_iff, le_iff_lt_or_eq, hl.eq_iff]
  unfold fin beg wt
  rw [e, ENNReal.summable.tsum_union_disjoint (by simp) ENNReal.summable, tsum_singleton]

theorem fin_le_beg {i j : ι} (h : l i < l j) : fin l b i ≤ beg l b j := wt_mono b fun _ hk => lt_of_le_of_lt hk h

theorem low_lt (l : ι → ℝ) (i : ι) : Low l {j | l j < l i} := fun _ h _ hj => lt_of_le_of_lt hj h
theorem low_le (l : ι → ℝ) (i : ι) : Low l {j | l j ≤ l i} := fun _ h _ hj => le_trans hj h

variable (H : Good l b)
include H

theorem Good.beg_lt (i : ι) : beg l b i < fin l b i := by
  rw [fin_eq H.inj]
  exact ENNReal.lt_add_right (ne_top_of_le_ne_top (H.lt_top i).ne (wt_mono b fun j (h : l j < l i) => show l j ≤ l i from h.le)) (H.pos i).ne'

theorem Good.beg_top (i : ι) : beg l b i < ⊤ := (H.beg_lt i).trans (H.lt_top i)

/-- A lower set of finite total length is the set of the intervals before the point at distance its total length. -/
theorem Good.of_low {D : Set ι} (hD : Low l D) (hf : wt b D < ⊤) : (wt b D).toReal ∈ rest l b ∧ low l b (wt b D).toReal = D := by
  have h1 : ∀ i ∈ D, fin l b i ≤ wt b D := fun i hi => wt_mono b fun j hj => hD i hi j hj
  have h2 : ∀ i ∉ D, wt b D ≤ beg l b i := fun i hi => wt_mono b fun j hj => not_le.1 fun h => hi (hD j hj i h)
  refine ⟨⟨ENNReal.toReal_nonneg, fun i hi => ?_⟩, ?_⟩
  · rw [ENNReal.ofReal_toReal hf.ne] at hi
    by_cases h : i ∈ D
    · exact absurd hi.2 (not_lt.2 (h1 i h))
    · exact absurd hi.1 (not_lt.2 (h2 i h))
  · ext i
    simp only [low, mem_ofPred_eq, ENNReal.ofReal_toReal hf.ne]
    refine ⟨fun h => by_contra fun hi => ?_, h1 i⟩
    exact absurd (h.trans (h2 i hi)) (not_le.2 (H.beg_lt i))

theorem Good.ne_univ {D : Set ι} (hf : wt b D < ⊤) : D ≠ univ := fun h => by rw [h, H.top] at hf; exact lt_irrefl _ hf

/-- Whether the total length of a lower set is finite does not depend on the lengths. -/
theorem Good.lt_top_of_ne {D : Set ι} (hD : Low l D) (h : D ≠ univ) : wt b D < ⊤ := by
  obtain ⟨i, hi⟩ := (ne_univ_iff_exists_notMem D).1 h
  exact (wt_mono b fun j hj => show l j < l i from not_le.1 fun h => hi (hD j hj i h)).trans_lt (H.beg_top i)

/-! ## The rest is null -/

theorem Good.volume_int (i : ι) : volume (Ioo (beg l b i).toReal (fin l b i).toReal) = b i := by
  rw [Real.volume_Ioo, ← ENNReal.toReal_sub_of_le (H.beg_lt i).le (H.lt_top i).ne, ENNReal.ofReal_toReal (ENNReal.sub_ne_top (H.lt_top i).ne),
    fin_eq H.inj, ENNReal.add_sub_cancel_left (H.beg_top i).ne]

theorem Good.disjoint_int : Pairwise (Function.onFun Disjoint fun i => Ioo (beg l b i).toReal (fin l b i).toReal) := by
  have key : ∀ i j, l i < l j → Disjoint (Ioo (beg l b i).toReal (fin l b i).toReal) (Ioo (beg l b j).toReal (fin l b j).toReal) := by
    intro i j h
    refine disjoint_left.2 fun x h1 h2 => ?_
    exact absurd (h1.2.trans_le (ENNReal.toReal_mono (H.beg_top j).ne (fin_le_beg h))) (not_lt.2 h2.1.le)
  intro i j hij
  rcases lt_or_gt_of_ne (H.inj.ne hij) with h | h
  · exact key i j h
  · exact (key j i h).symm

theorem Good.volume_iUnion [Countable ι] (D : Set ι) : volume (⋃ i ∈ D, Ioo (beg l b i).toReal (fin l b i).toReal) = wt b D := by
  rw [measure_biUnion D.to_countable (fun i _ j _ hij => H.disjoint_int hij) fun _ _ => measurableSet_Ioo]
  exact tsum_congr fun i => H.volume_int i

theorem Good.notMem_int {x : ℝ} (hx : x ∈ rest l b) (i : ι) : x ∉ Ioo (beg l b i).toReal (fin l b i).toReal := fun h =>
  hx.2 i ⟨(ENNReal.lt_ofReal_iff_toReal_lt (H.beg_top i).ne).2 h.1, (ENNReal.ofReal_lt_iff_lt_toReal hx.1 (H.lt_top i).ne).2 h.2⟩

theorem Good.exists_fin (x : ℝ) : ∃ i, x ≤ (fin l b i).toReal := by
  have h1 : ENNReal.ofReal x < ∑' j, b j := by
    have := H.top
    rw [wt, tsum_univ] at this
    rw [this]; exact ENNReal.ofReal_lt_top
  obtain ⟨F, hF⟩ := (lt_iSup_iff.1 (ENNReal.tsum_eq_iSup_sum (f := b) ▸ h1))
  have hne : F.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => by simp [h] at hF
  obtain ⟨i, -, hi⟩ := F.exists_max_image l hne
  refine ⟨i, ?_⟩
  have h2 : ∑ j ∈ F, b j ≤ fin l b i := by
    rw [← Finset.tsum_subtype]
    exact wt_mono b fun j hj => hi j hj
  exact (ENNReal.ofReal_le_iff_le_toReal (H.lt_top i).ne).1 (hF.le.trans h2)

/-- **The rest is null.** -/
theorem Good.volume_rest [Countable ι] : volume (rest l b) = 0 := by
  have h1 : rest l b ⊆ ⋃ i, Icc 0 (fin l b i).toReal \ ⋃ j ∈ {j | l j ≤ l i}, Ioo (beg l b j).toReal (fin l b j).toReal := by
    intro x hx
    obtain ⟨i, hi⟩ := H.exists_fin x
    refine mem_iUnion.2 ⟨i, ⟨hx.1, hi⟩, fun h => ?_⟩
    obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 h
    exact H.notMem_int hx j hj
  refine measure_mono_null h1 (measure_iUnion_null fun i => ?_)
  have hm : MeasurableSet (⋃ j ∈ {j | l j ≤ l i}, Ioo (beg l b j).toReal (fin l b j).toReal) :=
    MeasurableSet.biUnion (to_countable _) fun _ _ => measurableSet_Ioo
  rw [measure_sdiff ?_ hm.nullMeasurableSet ?_, H.volume_iUnion, Real.volume_Icc, sub_zero, ENNReal.ofReal_toReal (H.lt_top i).ne]
  · exact tsub_self _
  · refine iUnion₂_subset fun j hj x hx => ⟨ENNReal.toReal_nonneg.trans hx.1.le, hx.2.le.trans ?_⟩
    exact ENNReal.toReal_mono (H.lt_top i).ne (wt_mono b fun k (hk : l k ≤ l j) => show l k ≤ l i from hk.trans hj)
  · rw [H.volume_iUnion]; exact (H.lt_top i).ne

/-! ## A point of the rest is the total length before it -/

theorem Good.wt_low [Countable ι] {x : ℝ} (hx : x ∈ rest l b) : wt b (low l b x) = ENNReal.ofReal x := by
  have hs : (⋃ i ∈ low l b x, Ioo (beg l b i).toReal (fin l b i).toReal) ⊆ Icc 0 x := by
    refine iUnion₂_subset fun j hj y hy => ⟨ENNReal.toReal_nonneg.trans hy.1.le, hy.2.le.trans ?_⟩
    exact ENNReal.toReal_le_of_le_ofReal hx.1 hj
  rw [← H.volume_iUnion, ← sub_zero x, ← Real.volume_Icc, sub_zero]
  refine le_antisymm (measure_mono hs) ?_
  have h2 : Icc 0 x ⊆ (⋃ i ∈ low l b x, Ioo (beg l b i).toReal (fin l b i).toReal) ∪ (rest l b) := by
    intro y hy
    by_cases h : y ∈ rest l b
    · exact Or.inr h
    left
    have : ∃ i, ENNReal.ofReal y ∈ Ioo (beg l b i) (fin l b i) := by
      by_contra hc
      exact h ⟨hy.1, not_exists.1 hc⟩
    obtain ⟨i, hi⟩ := this
    have h3 : i ∈ low l b x := by
      have h4 := hx.2 i
      by_contra h5
      exact h4 ⟨hi.1.trans_le (ENNReal.ofReal_le_ofReal hy.2), not_le.1 h5⟩
    exact mem_iUnion₂.2 ⟨i, h3, (ENNReal.lt_ofReal_iff_toReal_lt (H.beg_top i).ne).1 hi.1,
      (ENNReal.ofReal_lt_iff_lt_toReal hy.1 (H.lt_top i).ne).1 hi.2⟩
  calc _ ≤ _ := measure_mono h2
    _ ≤ _ := measure_union_le _ _
    _ = _ := by rw [H.volume_rest, add_zero]

theorem Good.beg_mem (i : ι) : (beg l b i).toReal ∈ rest l b ∧ low l b (beg l b i).toReal = {j | l j < l i} := H.of_low (low_lt l i) (H.beg_top i)
theorem Good.fin_mem (i : ι) : (fin l b i).toReal ∈ rest l b ∧ low l b (fin l b i).toReal = {j | l j ≤ l i} := H.of_low (low_le l i) (H.lt_top i)

/-- **The rest is the closure of the end points together with zero.** -/
theorem Good.rest_eq_closure [Countable ι] : rest l b = closure ({0} ∪ ⋃ i, {(beg l b i).toReal, (fin l b i).toReal}) := by
  refine subset_antisymm (fun x hx => ?_) (closure_minimal ?_ ?_)
  · rcases hx.1.eq_or_lt with h0 | h0
    · exact subset_closure (Or.inl h0.symm)
    by_contra hc
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl x hc
    set I := Ioo (max 0 (x - ε)) x
    have hI : I ⊆ rest l b := by
      intro y hy
      have hy0 : 0 ≤ y := (le_max_left _ _).trans hy.1.le
      have hyx : x - ε < y := (le_max_right _ _).trans_lt hy.1
      refine ⟨hy0, fun i hi => ?_⟩
      have h1 := (ENNReal.lt_ofReal_iff_toReal_lt (H.beg_top i).ne).1 hi.1
      have h2 := (ENNReal.ofReal_lt_iff_lt_toReal hy0 (H.lt_top i).ne).1 hi.2
      have h3 : (fin l b i).toReal ≤ x := not_lt.1 fun h => H.notMem_int hx i ⟨h1.trans hy.2, h⟩
      refine hb (show (fin l b i).toReal ∈ Metric.ball x ε from ?_) (subset_closure (Or.inr (mem_iUnion.2 ⟨i, Or.inr rfl⟩)))
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    have h1 := measure_mono_null hI H.volume_rest
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
    have : max 0 (x - ε) < x := max_lt h0 (by linarith)
    linarith
  · refine union_subset ?_ (iUnion_subset fun i => ?_)
    · rintro _ rfl
      exact ⟨le_rfl, fun i hi => by simp at hi⟩
    · rintro _ (rfl | rfl)
      exacts [(H.beg_mem i).1, (H.fin_mem i).1]
  · have : rest l b = Ici 0 ∩ ⋂ i, (ENNReal.ofReal ⁻¹' Ioo (beg l b i) (fin l b i))ᶜ := by
      ext x; simp [rest]
    rw [this]
    exact isClosed_Ici.inter (isClosed_iInter fun i => (isOpen_Ioo.preimage ENNReal.continuous_ofReal).isClosed_compl)

omit H in
theorem low_low (x : ℝ) : Low l (low l b x) := fun i hi _ hj => (wt_mono b fun _ hk => le_trans hk hj).trans (show fin l b i ≤ _ from hi)

theorem Good.toReal_wt_low [Countable ι] {x : ℝ} (hx : x ∈ rest l b) : (wt b (low l b x)).toReal = x := by
  rw [H.wt_low hx, ENNReal.toReal_ofReal hx.1]

theorem Good.low_subset [Countable ι] {x y : ℝ} (hx : x ∈ rest l b) (hy : y ∈ rest l b) : low l b x ⊆ low l b y ↔ x ≤ y := by
  refine ⟨fun h => ?_, fun h i hi => le_trans hi (ENNReal.ofReal_le_ofReal h)⟩
  rw [← H.toReal_wt_low hx, ← H.toReal_wt_low hy]
  exact ENNReal.toReal_mono (by rw [H.wt_low hy]; exact ENNReal.ofReal_ne_top) (wt_mono b h)

/-! ## Two families of lengths with the same labels -/

variable {b' : ι → ℝ≥0∞} (H' : Good l b')
include H'

theorem Good.cross [Countable ι] {x : ℝ} (hx : x ∈ rest l b) :
    (wt b' (low l b x)).toReal ∈ rest l b' ∧ low l b' (wt b' (low l b x)).toReal = low l b x := by
  refine H'.of_low (low_low x) (H'.lt_top_of_ne (low_low x) (H.ne_univ ?_))
  rw [H.wt_low hx]; exact ENNReal.ofReal_lt_top

/-- The isomorphism of the two rests: the points with the same intervals before them. -/
def iso [Countable ι] : rest l b ≃o rest l b' where
  toFun x := ⟨_, (H.cross H' x.2).1⟩
  invFun x := ⟨_, (H'.cross H x.2).1⟩
  left_inv x := Subtype.ext (by dsimp only; rw [(H.cross H' x.2).2, H.toReal_wt_low x.2])
  right_inv x := Subtype.ext (by dsimp only; rw [(H'.cross H x.2).2, H'.toReal_wt_low x.2])
  map_rel_iff' := by
    intro x y
    change (wt b' (low l b x)).toReal ≤ (wt b' (low l b y)).toReal ↔ (x : ℝ) ≤ y
    rw [← H'.low_subset (H.cross H' x.2).1 (H.cross H' y.2).1, (H.cross H' x.2).2, (H.cross H' y.2).2, H.low_subset x.2 y.2]

/-- **There is exactly one order isomorphism of the two rests which carries the ends of each interval to the ends of the same interval.** -/
theorem existsUnique_iso [Countable ι] : ∃! e : rest l b ≃o rest l b', ∀ (x : rest l b) (i : ι),
    ((x : ℝ) = (beg l b i).toReal → (e x : ℝ) = (beg l b' i).toReal) ∧ ((x : ℝ) = (fin l b i).toReal → (e x : ℝ) = (fin l b' i).toReal) := by
  refine ⟨iso H H', fun x i => ⟨fun h => ?_, fun h => ?_⟩, fun e he => ?_⟩
  · change (wt b' (low l b x)).toReal = _
    rw [h, (H.beg_mem i).2]; rfl
  · change (wt b' (low l b x)).toReal = _
    rw [h, (H.fin_mem i).2]; rfl
  · ext x
    change _ = (wt b' (low l b x)).toReal
    have : low l b' (e x) = low l b x := by
      ext i
      have h1 := (he ⟨_, (H.fin_mem i).1⟩ i).2 rfl
      have h2 : (fin l b' i).toReal ≤ e x ↔ (fin l b i).toReal ≤ x := by
        rw [← h1]; exact e.le_iff_le (x := ⟨_, (H.fin_mem i).1⟩) (y := x)
      change fin l b' i ≤ _ ↔ fin l b i ≤ _
      rw [ENNReal.le_ofReal_iff_toReal_le (H'.lt_top i).ne (e x).2.1, ENNReal.le_ofReal_iff_toReal_le (H.lt_top i).ne x.2.1, h2]
    rw [← this, H'.toReal_wt_low (e x).2]

end MoT.S04C2E
