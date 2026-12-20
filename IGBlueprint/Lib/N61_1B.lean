import IGBlueprint.Lib.N61_1P
import IGBlueprint.Lib.N6_1Final
import IGBlueprint.Lib.Koebe

/-!
# Node 61.1, steps (B) and (2): boxes around the marks and the stopped laws

(B) For a legal word `w` there are boxes `L` around its nonzero marks and `ε > 0` such that for
every `k` with `|k - 1| < ε` the data `L, w, wdil k w` form a comparison (`exists_boxes`): the
boxes have the common radius `d / 3`, where `d` separates the marks (and `0`), and a dilation
by `k` moves every mark by at most `d / 12`.

(2) Given such boxes, the stopped law of `w` gives no mass to skip landings in a null set
(`stopped_jumpNull`): for almost every `k` the stopped law of `wdil k w` has this property
(`ae_avoid_stopped`), some such `k` lies within `ε` of `1`, and 6.1 makes the two stopped laws
equivalent.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N61_1

open IGBlueprint IGBlueprint.Lib.N2_9

/-! ### Finite sets of reals -/

theorem exists_sep (T : Finset ℝ) : ∃ d > 0, ∀ a ∈ T, ∀ b ∈ T, a ≠ b → d ≤ |a - b| := by
  set D : Finset ℝ :=
    ((T ×ˢ T).filter (fun p : ℝ × ℝ => p.1 ≠ p.2)).image (fun p => |p.1 - p.2|) with hD
  have hne : (insert (1 : ℝ) D).Nonempty := Finset.insert_nonempty _ _
  refine ⟨(insert 1 D).min' hne, ?_, fun a ha b hb hab => ?_⟩
  · rcases Finset.mem_insert.1 (Finset.min'_mem _ hne) with h | h
    · rw [h]
      exact one_pos
    · obtain ⟨p, hp, hpe⟩ := Finset.mem_image.1 h
      rw [← hpe]
      exact abs_pos.2 (sub_ne_zero.2 (Finset.mem_filter.1 hp).2)
  · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.2
      ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hab⟩, rfl⟩))

theorem exists_bound (T : Finset ℝ) : ∃ M > 0, ∀ a ∈ T, |a| ≤ M := by
  refine ⟨1 + ∑ a ∈ T, |a|, by positivity, fun a ha => ?_⟩
  have := Finset.single_le_sum (f := fun a : ℝ => |a|) (fun b _ => abs_nonneg b) ha
  linarith

/-! ### Marks -/

/-- The marks of `w` as a finite set. -/
def markSet (w : Word) : Finset ℝ :=
  insert 0 (Finset.univ.image w.xL ∪ Finset.univ.image w.xR)

theorem mem_markSet {w : Word} {x : ℝ} : x ∈ markSet w ↔ x ∈ w.marks := by
  simp [markSet, Word.marks, InteractingSLE.forceJumpSet]

theorem mem_marks_wdil {k : ℝ} {w : Word} {x : ℝ} (hx : x ∈ (wdil k w).marks) :
    ∃ m ∈ w.marks, x = k * m := by
  simp only [Word.marks, InteractingSLE.forceJumpSet] at hx ⊢
  rw [xL_wdil, xR_wdil] at hx
  rcases hx with h | h | h
  · exact ⟨0, Set.mem_insert _ _, by rw [h, mul_zero]⟩
  · obtain ⟨i, rfl⟩ := h
    exact ⟨w.xL (Fin.cast (length_left k w).symm i),
      Set.mem_insert_of_mem _ (Set.mem_union_left _ ⟨_, rfl⟩), rfl⟩
  · obtain ⟨i, rfl⟩ := h
    exact ⟨w.xR (Fin.cast (length_right k w).symm i),
      Set.mem_insert_of_mem _ (Set.mem_union_right _ ⟨_, rfl⟩), rfl⟩

theorem atSide_left (w : Word) : w.atSide .left = w.left := by
  simp [Word.atSide, Side.select]

theorem atSide_right (w : Word) : w.atSide .right = w.right := by
  simp [Word.atSide, Side.select]

theorem atSide_wdil (k : ℝ) (w : Word) (s : Side) :
    (wdil k w).atSide s = (w.atSide s).map fun p => (k * p.1, p.2) := by
  cases s <;> simp [Word.atSide, Side.select, wdil]

/-- An entry of a side of an ordered word is a mark on that side. -/
theorem entry_props {w : Word} (hw : w.ordered) {s : Side} {p : ℝ × ℝ} (hp : p ∈ w.atSide s) :
    p.1 ∈ w.marks ∧ 0 ≤ s.sign * p.1 := by
  cases s
  · rw [atSide_left] at hp
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hp
    refine ⟨Set.mem_insert_of_mem _ (Set.mem_union_left _ ⟨i, rfl⟩), ?_⟩
    have := hw.2.1 i
    show 0 ≤ -1 * w.xL i
    linarith
  · rw [atSide_right] at hp
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hp
    refine ⟨Set.mem_insert_of_mem _ (Set.mem_union_right _ ⟨i, rfl⟩), ?_⟩
    have := hw.2.2.2 i
    show 0 ≤ 1 * w.xR i
    linarith

/-! ### Cumulative sums -/

theorem cum_eq (w : Word) (s : Side) (r : ℝ) :
    w.cum s r = ((w.atSide s).map fun p => if |p.1| ≤ r then p.2 else 0).sum := by
  unfold Word.cum
  simp only [List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem (w.atSide s) (fun p => if |p.1| ≤ r then p.2 else 0)

theorem cum_wdil (k : ℝ) (w : Word) (s : Side) (r : ℝ) :
    (wdil k w).cum s r = ((w.atSide s).map fun p => if |k * p.1| ≤ r then p.2 else 0).sum := by
  rw [cum_eq, atSide_wdil, List.map_map]
  rfl

theorem cum_wdil_zero {k : ℝ} (hk : 0 < k) (w : Word) (s : Side) :
    (wdil k w).cum s 0 = w.cum s 0 := by
  rw [cum_wdil, cum_eq]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [abs_nonpos_iff, mul_eq_zero, hk.ne', false_or]

theorem sum_filter_left (w : Word) :
    ∑ i ∈ Finset.univ.filter (fun i => w.xL i = 0), w.ρL i = w.cum .left 0 := by
  rw [cum_eq, atSide_left, Finset.sum_filter, ← Fin.sum_univ_fun_getElem]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [abs_nonpos_iff, Word.xL, Word.ρL]
  exact if_congr Iff.rfl rfl rfl

theorem sum_filter_right (w : Word) :
    ∑ i ∈ Finset.univ.filter (fun i => w.xR i = 0), w.ρR i = w.cum .right 0 := by
  rw [cum_eq, atSide_right, Finset.sum_filter, ← Fin.sum_univ_fun_getElem]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [abs_nonpos_iff, Word.xR, Word.ρR]
  exact if_congr Iff.rfl rfl rfl

theorem ready_of {w : Word} (hw : w.ordered) (h : ∀ s, -2 < w.cum s 0) : w.ready := by
  refine ⟨hw, ?_⟩
  rintro (h1 | h1)
  · rw [sum_filter_left] at h1
    linarith [h .left]
  · rw [sum_filter_right] at h1
    linarith [h .right]

/-! ### Elementary estimates -/

theorem abs_sub_le_of_not_iff {k m r : ℝ} (hk : 0 < k) (h : ¬ (|m| ≤ r ↔ |k * m| ≤ r)) :
    abs (r - |m|) ≤ |k - 1| * |m| := by
  rw [abs_mul, abs_of_pos hk] at h
  have hm := abs_nonneg m
  have e1 := mul_le_mul_of_nonneg_right (le_abs_self (k - 1)) hm
  have e2 := mul_le_mul_of_nonneg_right (neg_abs_le (k - 1)) hm
  have e3 := mul_nonneg (abs_nonneg (k - 1)) hm
  rw [sub_mul, one_mul] at e1 e2
  rw [neg_mul] at e2
  rw [abs_le]
  by_cases h1 : |m| ≤ r
  · have h2 : r < k * |m| := by
      by_contra h2
      exact h ⟨fun _ => le_of_not_gt h2, fun _ => h1⟩
    constructor <;> linarith
  · have h2 : k * |m| ≤ r := by
      by_contra h2
      exact h ⟨fun h3 => absurd h3 h1, fun h3 => absurd h3 h2⟩
    constructor <;> linarith

theorem abs_sub_of_sign {s : Side} {x y : ℝ} (hx : 0 ≤ s.sign * x) (hy : 0 ≤ s.sign * y) :
    |x - y| = abs (|x| - |y|) := by
  cases s <;> simp only [Side.sign] at hx hy
  · rw [abs_of_nonpos (by linarith : x ≤ 0), abs_of_nonpos (by linarith : y ≤ 0),
      show -x - -y = -(x - y) by ring, abs_neg]
  · rw [abs_of_nonneg (by linarith : 0 ≤ x), abs_of_nonneg (by linarith : 0 ≤ y)]

theorem abs_dil_sub (k m : ℝ) : |k * m - m| = |k - 1| * |m| := by
  rw [← abs_mul, sub_mul, one_mul]

theorem realPt_mem_union {L : Boxes} {x : ℝ} (i : Fin L.n) (h : |x - L.x i| ≤ L.r i) :
    realPt x ∈ L.union := by
  refine ⟨realPt_mem_closure_half x, fun e => OnePoint.coe_ne_infty _ e, i, ?_⟩
  change ‖(x : ℂ) - (L.x i : ℂ)‖ ≤ L.r i
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact h

/-! ### (B) The boxes -/

/-- **(B).** Boxes around the nonzero marks of a legal word, good for all dilations close to `1`. -/
theorem exists_boxes {w : Word} (hw : w.legal) :
    ∃ (L : Boxes) (ε : ℝ), 0 < ε ∧ ∀ k : ℝ, |k - 1| < ε → ∃ δ, L.comparison w (wdil k w) δ := by
  obtain ⟨d, hd, hsep⟩ := exists_sep (markSet w)
  obtain ⟨M, hM, hbd⟩ := exists_bound (markSet w)
  set l : List ℝ := ((markSet w).erase 0).toList with hl
  have hc : ∀ i : Fin l.length, l.get i ∈ markSet w ∧ l.get i ≠ 0 := fun i => by
    have := Finset.mem_toList.1 (List.mem_iff_get.2 ⟨i, rfl⟩)
    exact ⟨Finset.mem_of_mem_erase this, Finset.ne_of_mem_erase this⟩
  have hinj : ∀ i j : Fin l.length, i ≠ j → l.get i ≠ l.get j := fun i j h e =>
    h ((Finset.nodup_toList _).get_inj_iff.1 e)
  have h0 : (0 : ℝ) ∈ markSet w := Finset.mem_insert_self _ _
  have hcd : ∀ i : Fin l.length, d ≤ |l.get i| := fun i => by
    have := hsep _ (hc i).1 0 h0 (hc i).2
    rwa [sub_zero] at this
  refine ⟨⟨l.length, fun i => l.get i, fun _ => d / 3⟩, min (1 / 2) (d / (12 * M)),
    lt_min (by norm_num) (by positivity), fun k hk => ⟨1 / 4, ?_⟩⟩
  have hk1 : |k - 1| ≤ d / (12 * M) := hk.le.trans (min_le_right _ _)
  have hk0 : 0 < k := by
    have := hk.trans_le (min_le_left _ _)
    rw [abs_lt] at this
    linarith [this.1]
  have hsmall : ∀ m ∈ w.marks, |k - 1| * |m| ≤ d / 12 := fun m hm => by
    calc |k - 1| * |m| ≤ d / (12 * M) * M :=
          mul_le_mul hk1 (hbd m (mem_markSet.2 hm)) (abs_nonneg _) (by positivity)
      _ = d / 12 := by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hM.ne']
  have hready : w.ready := ready_of hw.1 fun s => hw.2 s 0 le_rfl
  have hready' : (wdil k w).ready := ready_of (ordered_wdil hk0 hw.1) fun s => by
    rw [cum_wdil_zero hk0]
    exact hw.2 s 0 le_rfl
  refine ⟨⟨fun i => ⟨show 0 < d / 3 by positivity, show d / 3 < |l.get i| by linarith [hcd i]⟩,
    fun i j hij => ?_⟩, by norm_num,
    by norm_num, hready, hready', ?_, ?_, fun s => (cum_wdil_zero hk0 w s).symm, ?_⟩
  · show d / 3 + d / 3 < |l.get i - l.get j|
    have := hsep _ (hc i).1 _ (hc j).1 (hinj i j hij)
    linarith
  · intro x hx i hxi
    change |x - l.get i| ≤ d / 3 at hxi
    change |x - l.get i| ≤ 1 / 4 * (d / 3)
    by_cases hxe : x = l.get i
    · rw [hxe, sub_self, abs_zero]
      positivity
    · have := hsep _ (mem_markSet.2 hx) _ (hc i).1 hxe
      linarith
  · intro x hx i hxi
    change |x - l.get i| ≤ d / 3 at hxi
    change |x - l.get i| ≤ 1 / 4 * (d / 3)
    obtain ⟨m, hm, rfl⟩ := mem_marks_wdil hx
    have hkm := abs_dil_sub k m
    have hs := hsmall m hm
    by_cases hme : m = l.get i
    · rw [← hme]
      linarith
    · have h1 := hsep _ (mem_markSet.2 hm) _ (hc i).1 hme
      have h2 := abs_sub_le m (k * m) (l.get i)
      rw [abs_sub_comm m (k * m)] at h2
      linarith
  · intro s x hx hxU
    rw [cum_eq, cum_wdil]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨hpm, hps⟩ := entry_props hw.1 hp
    by_cases hiff : (|p.1| ≤ |x| ↔ |k * p.1| ≤ |x|)
    · exact if_congr hiff rfl rfl
    · exfalso
      have hp0 : p.1 ≠ 0 := by
        intro h0
        apply hiff
        rw [h0, mul_zero]
      have hb := abs_sub_le_of_not_iff hk0 hiff
      have hs := hsmall _ hpm
      have hxp := abs_sub_of_sign (show 0 < s.sign * x from hx).le hps
      have hmem : p.1 ∈ l := Finset.mem_toList.2
        (Finset.mem_erase.2 ⟨hp0, mem_markSet.2 hpm⟩)
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 hmem
      refine hxU (realPt_mem_union (L := ⟨l.length, fun i => l.get i, fun _ => d / 3⟩) i ?_)
      change |x - l.get i| ≤ d / 3
      rw [hi, hxp]
      linarith

/-! ### (2) The stopped laws -/

/-- **(2).** Under the stopped law of `w`, skip landings miss a given null set. -/
theorem stopped_jumpNull {q : ℝ} {w : Word} (hq : 0 < q) (hw : w.ordered) (L : Boxes)
    {ε : ℝ} (hε : 0 < ε) (hL : ∀ k : ℝ, |k - 1| < ε → ∃ δ, L.comparison w (wdil k w) δ)
    {N : Set ℝ} (hN : volume N = 0) :
    ∀ᵐ A ∂(L.stopped q w), ∀ s t x, skips A s t x → x ∉ N := by
  have hae := ae_avoid_stopped hq hw L hN
  set S : Set ℝ := Ioo (max (1 - ε) 0) (1 + ε) with hS
  have hpos : volume S ≠ 0 := by
    rw [hS, Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero, not_le, sub_pos]
    exact max_lt (by linarith) (by linarith)
  obtain ⟨k, hkS, hk⟩ : ∃ k ∈ S, 0 < k → ∃ B : Set Curve, MeasurableSet B ∧
      L.stopped q (wdil k w) B = 0 ∧ ∀ A ∉ B, ∀ s t x, skips A s t x → x ∉ N := by
    by_contra hno
    refine hpos (measure_mono_null (fun k hkS => ?_) (ae_iff.1 hae))
    show ¬ _
    exact fun hk => hno ⟨k, hkS, hk⟩
  have hk0 : 0 < k := (le_max_right _ _).trans_lt hkS.1
  obtain ⟨B, -, hB0, hBav⟩ := hk hk0
  have hk1 : |k - 1| < ε := abs_sub_lt_iff.2
    ⟨by linarith [hkS.2], by linarith [(le_max_left (1 - ε) 0).trans_lt hkS.1]⟩
  obtain ⟨δ, hc⟩ := hL k hk1
  obtain ⟨K, -, hK⟩ := IGBlueprint.Lib.Koebe.norm_ratio_sub_one_le
  have heq := (N6_1.n6_1_of_distortion q hq hK).1 L w (wdil k w) δ hc
  rw [ae_iff]
  refine measure_mono_null (fun A hA => ?_) (heq.1 hB0)
  by_contra hAB
  exact hA (hBav A hAB)

/-- (B) and (2) together: for a legal word there are boxes whose stopped law gives no mass to
skip landings in a given null set. -/
theorem exists_stopped_jumpNull {q : ℝ} {w : Word} (hq : 0 < q) (hw : w.legal) :
    ∃ L : Boxes, ∀ N : Set ℝ, volume N = 0 →
      ∀ᵐ A ∂(L.stopped q w), ∀ s t x, skips A s t x → x ∉ N := by
  obtain ⟨L, ε, hε, hL⟩ := exists_boxes hw
  exact ⟨L, fun N hN => stopped_jumpNull hq hw.1 L hε hL hN⟩

end IGBlueprint.Lib.N61_1
