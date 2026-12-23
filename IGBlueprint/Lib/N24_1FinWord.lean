import IGBlueprint.Lib.N24_1FinMarks
import InteractingSLE.Spec.Sec4.HistBorel

/-!
# Node 24.1: the chordal word of the opening

Sums over the two lists of the chordal word are sums over the marks of the circle word
(`sum_right`, `sum_left`), the word is ordered (`word_ordered`), and the chordal mean of the chart
is the mean of the word (`lHarm_word`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N24_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW

theorem sum_get {α : Type*} (l : List α) (φ : α → ℝ) : ∑ j : Fin l.length, φ (l.get j) = (l.map φ).sum := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

theorem sum_filter {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p] (g : α → ℝ) :
    ((l.filter fun a => decide (p a)).map g).sum = (l.map fun a => if p a then g a else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a
    · simp [h, ih]
    · simp [h, ih]

variable (o : Opening)

theorem sum_right (φ : ℝ × ℝ → ℝ) :
    ∑ j : Fin o.word.right.length, φ (o.word.right.get j) =
      ∑ i : o.a.Idx, if Rt o i then φ (o.location i, o.a.ρ i) else 0 := by
  rw [sum_get]
  unfold Opening.word
  simp only [List.map_map]
  rw [← List.sum_ofFn]
  have := sum_filter (List.ofFn fun i : o.a.Idx => i) (fun i => o.a.gap i < o.pivot)
    (φ ∘ fun i => (o.location i, o.a.ρ i))
  rw [List.map_ofFn] at this
  refine Eq.trans ?_ (this.trans (congrArg List.sum (congrArg List.ofFn ?_)))
  · congr 2
  · funext i
    show (if o.a.gap i < o.pivot then φ (o.location i, o.a.ρ i) else 0) = _
    by_cases hi : o.a.gap i < o.pivot
    · rw [if_pos hi, if_pos (show Rt o i from hi)]
    · rw [if_neg hi, if_neg (show ¬ Rt o i from hi)]

theorem sum_left (hne : ∀ i, o.a.gap i ≠ o.pivot) (φ : ℝ × ℝ → ℝ) :
    ∑ j : Fin o.word.left.length, φ (o.word.left.get j) =
      ∑ i : o.a.Idx, if Rt o i then 0 else φ (o.location i, o.a.ρ i) := by
  rw [sum_get]
  unfold Opening.word
  simp only [List.map_map]
  have := sum_filter (List.ofFn fun i : o.a.Idx => i).reverse (fun i => o.pivot < o.a.gap i)
    (φ ∘ fun i => (o.location i, o.a.ρ i))
  rw [List.map_reverse, List.sum_reverse, List.map_ofFn, List.sum_ofFn] at this
  have e : ∑ i : o.a.Idx, (if Rt o i then 0 else φ (o.location i, o.a.ρ i)) =
      ∑ i : o.a.Idx, ((fun a : o.a.Idx => if o.pivot < o.a.gap a then
        (φ ∘ fun i => (o.location i, o.a.ρ i)) a else 0) ∘ fun i : o.a.Idx => i) i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp]
    by_cases hi : Rt o i
    · rw [if_pos hi, if_neg (not_lt.2 (le_of_lt hi))]
    · rw [if_neg hi, if_pos (lt_of_le_of_ne (not_lt.1 hi) (hne i).symm)]
  rw [e, ← this]

/-- The chart position of a mark. -/
theorem location_eq (hz : 0 < o.z.im) (hm : ∀ i, cis (o.a.v i) ≠ o.poleImage) (i : o.a.Idx) :
    o.location i = o.z.im * Real.cot ((o.pivot - o.a.gap i) / 2) + o.z.re := by
  have hs : Real.sin ((th0 o - o.a.v i) / 2) ≠ 0 := by
    intro h0
    apply hm i
    rw [← (pivot_spec o hz).2]
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h0
    have : th0 o = o.a.v i + k * (2 * Real.pi) := by linarith
    rw [this]
    unfold cis
    push_cast
    rw [add_mul, Complex.exp_add, show (k : ℂ) * (2 * Real.pi) * Complex.I =
      (k : ℂ) * (2 * Real.pi * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [Opening.location, inv_eq o (hm i), mob_eq, ← (pivot_spec o hz).2, cay_cis hs]
  have e : (th0 o - o.a.v i) / 2 = (o.pivot - o.a.gap i) / 2 + (o.a.turns i : ℤ) * Real.pi := by
    rw [th0, CircleWord.gap, CircleWord.offset]; push_cast; ring
  rw [e, WinDet.cot_add_int_mul_pi, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]

/-- The initial chart position of a mark in the clamped chart. -/
theorem Vh_zero_eq {r : Radial} (h : Reg o r) (hz : 8 * o.R < o.z.im) (hR : 0 < o.R)
    (hm : ∀ i, cis (o.a.v i) ≠ o.poleImage) {q μ : ℝ} {B : Angle} (hs : r.solves q μ o.a B)
    (i : o.a.Idx) :
    ChartPath.Vh o.z.im (eps o) o.pivot (wp r.W) (gp o r i) 0 = o.location i := by
  rw [location_eq o (by linarith) hm, ChartPath.Vh, bb_zero h hz hR hs]
  have h1 := Ao_zero hz hR h.cont h.zero
  have h2 := Co_zero hz hR h.cont h.zero
  rw [Ao] at h1
  rw [Co] at h2
  rw [h1, h2]

theorem cot_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < Real.pi) :
    Real.cot y < Real.cot x := by
  have h1 := Real.sin_pos_of_pos_of_lt_pi hx (hxy.trans hy)
  have h2 := Real.sin_pos_of_pos_of_lt_pi (hx.trans hxy) hy
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_lt_div_iff₀ h2 h1]
  have := Real.sin_pos_of_pos_of_lt_pi (x := y - x) (by linarith) (by linarith)
  rw [Real.sin_sub] at this
  linarith

/-- Positions increase with the gap, on each side of the pole. -/
theorem location_mono (hz : 0 < o.z.im) (hm : ∀ i, cis (o.a.v i) ≠ o.poleImage)
    (hord : o.a.ordered) {i j : o.a.Idx} (hij : o.a.gap i ≤ o.a.gap j) (h : Rt o i ↔ Rt o j) :
    o.location i ≤ o.location j := by
  rw [location_eq o hz hm, location_eq o hz hm]
  have hp := (pivot_spec o hz).1
  have hi := hord.2 i
  have hj := hord.2 j
  have hni := gap_ne_pivot hz hm i
  have hnj := gap_ne_pivot hz hm j
  suffices Real.cot ((o.pivot - o.a.gap i) / 2) ≤ Real.cot ((o.pivot - o.a.gap j) / 2) by
    have := mul_le_mul_of_nonneg_left this hz.le
    linarith
  rcases eq_or_lt_of_le hij with he | hlt
  · rw [he]
  · by_cases h1 : Rt o i
    · have h2 : o.a.gap j < o.pivot := h.1 h1
      exact (cot_lt (by linarith) (by linarith) (by linarith [hp.2, hi.1])).le
    · have h2 : ¬ Rt o j := fun hc => h1 (h.2 hc)
      have h1' : o.pivot < o.a.gap i := lt_of_le_of_ne (not_lt.1 h1) hni.symm
      have h2' : o.pivot < o.a.gap j := lt_of_le_of_ne (not_lt.1 h2) hnj.symm
      have := cot_lt (x := (o.pivot - o.a.gap j) / 2 + (1 : ℤ) * Real.pi)
        (y := (o.pivot - o.a.gap i) / 2 + (1 : ℤ) * Real.pi)
        (by push_cast; linarith [hp.1, hj.2]) (by linarith) (by push_cast; linarith)
      rw [WinDet.cot_add_int_mul_pi, WinDet.cot_add_int_mul_pi] at this
      exact this.le

theorem location_sign (hz : 0 < o.z.im) (hm : ∀ i, cis (o.a.v i) ≠ o.poleImage)
    (hord : o.a.ordered) (i : o.a.Idx) :
    (Rt o i → 0 ≤ o.location i) ∧ (¬ Rt o i → o.location i ≤ 0) := by
  rw [location_eq o hz hm, re_eq o hz]
  have hp := (pivot_spec o hz).1
  have hi := hord.2 i
  constructor
  · intro h1
    have h1' : o.a.gap i < o.pivot := h1
    have : Real.cot (o.pivot / 2) ≤ Real.cot ((o.pivot - o.a.gap i) / 2) := by
      rcases eq_or_lt_of_le hi.1 with he | hlt
      · rw [← he, sub_zero]
      · exact (cot_lt (by linarith) (by linarith) (by linarith [hp.2])).le
    have := mul_le_mul_of_nonneg_left this hz.le
    linarith
  · intro h1
    have h1' : o.pivot < o.a.gap i := lt_of_le_of_ne (not_lt.1 h1) (gap_ne_pivot hz hm i).symm
    have : Real.cot ((o.pivot - o.a.gap i) / 2) ≤ Real.cot (o.pivot / 2) := by
      rcases eq_or_lt_of_le hi.2 with he | hlt
      · rw [he, show (o.pivot - 2 * Real.pi) / 2 = o.pivot / 2 + (-1 : ℤ) * Real.pi by
          push_cast; ring, WinDet.cot_add_int_mul_pi]
      · have := cot_lt (x := o.pivot / 2) (y := (o.pivot - o.a.gap i) / 2 + (1 : ℤ) * Real.pi)
          (by linarith [hp.1]) (by push_cast; linarith) (by push_cast; linarith)
        rw [WinDet.cot_add_int_mul_pi] at this
        exact this.le
    have := mul_le_mul_of_nonneg_left this hz.le
    linarith

theorem word_ordered (hz : 0 < o.z.im) (hm : ∀ i, cis (o.a.v i) ≠ o.poleImage)
    (hord : o.a.ordered) : o.word.ordered := by
  have hpw : (List.ofFn fun i : o.a.Idx => i).Pairwise fun i j => o.a.gap i ≤ o.a.gap j := by
    rw [List.pairwise_ofFn]
    exact fun i j hij => hord.1 hij.le
  have hL : o.word.left.Pairwise fun x y : ℝ × ℝ => y.1 ≤ x.1 := by
    unfold Opening.word
    rw [List.pairwise_map]
    have h1 : (List.ofFn fun i : o.a.Idx => i).reverse.Pairwise
        fun i j => o.a.gap j ≤ o.a.gap i := by
      rw [List.pairwise_reverse]; exact hpw
    refine (h1.filter _).imp_of_mem fun {i j} hi hj hij => ?_
    have hi' := of_decide_eq_true (List.mem_filter.1 hi).2
    have hj' := of_decide_eq_true (List.mem_filter.1 hj).2
    exact location_mono o hz hm hord hij
      ⟨fun hc => absurd hc (not_lt.2 hj'.le), fun hc => absurd hc (not_lt.2 hi'.le)⟩ |> fun h => h
  have hR : o.word.right.Pairwise fun x y : ℝ × ℝ => x.1 ≤ y.1 := by
    unfold Opening.word
    rw [List.pairwise_map]
    refine (hpw.filter _).imp_of_mem fun {i j} hi hj hij => ?_
    have hi' := of_decide_eq_true (List.mem_filter.1 hi).2
    have hj' := of_decide_eq_true (List.mem_filter.1 hj).2
    exact location_mono o hz hm hord hij ⟨fun _ => hj', fun _ => hi'⟩
  refine ⟨?_, fun i => ?_, ?_, fun i => ?_⟩
  · intro i j hij
    rcases eq_or_lt_of_le hij with he | hlt
    · rw [he]
    · exact List.pairwise_iff_get.1 hL i j hlt
  · have := List.get_mem o.word.left i
    unfold Word.xL
    generalize o.word.left.get i = x at this
    unfold Opening.word at this
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 this
    have hk' := of_decide_eq_true (List.mem_filter.1 hk).2
    exact (location_sign o hz hm hord k).2 (not_lt.2 hk'.le)
  · intro i j hij
    rcases eq_or_lt_of_le hij with he | hlt
    · rw [he]
    · exact List.pairwise_iff_get.1 hR i j hlt
  · have := List.get_mem o.word.right i
    unfold Word.xR
    generalize o.word.right.get i = x at this
    unfold Opening.word at this
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 this
    have hk' := of_decide_eq_true (List.mem_filter.1 hk).2
    exact (location_sign o hz hm hord k).1 hk'

/-- **The chordal mean of the chart is the mean of the word.** -/
theorem lHarm_word (hne : ∀ i, o.a.gap i ≠ o.pivot) (q : ℝ) {x : o.a.Idx → ℝ} {gL gR : ℝ → ℝ}
    (hr : ∀ i, Rt o i → x i = gR (o.location i)) (hl : ∀ i, ¬ Rt o i → x i = gL (o.location i))
    (Φ : ℂ) :
    lHarm q o.a.ρ (Rt o) x Φ = Ito.meanHarmonic q o.word.ρL o.word.ρR
      (fun j => gL (o.word.xL j)) (fun j => gR (o.word.xR j)) Φ := by
  have e1 := sum_right o fun p => p.2
  have e2 := sum_right o fun p => p.2 * (Φ - gR p.1).arg
  have e3 := sum_left o hne fun p => p.2 * (Φ - gL p.1).arg
  have e4 : ∑ i, o.a.ρ i * (Φ - x i).arg =
      (∑ i : o.a.Idx, if Rt o i then 0 else o.a.ρ i * (Φ - gL (o.location i)).arg) +
        ∑ i : o.a.Idx, if Rt o i then o.a.ρ i * (Φ - gR (o.location i)).arg else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : Rt o i
    · rw [if_pos hi, if_pos hi, zero_add, hr i hi]
    · rw [if_neg hi, if_neg hi, add_zero, hl i hi]
  unfold lHarm Ito.meanHarmonic
  rw [e4]
  simp only at e1 e2 e3
  rw [← e1, ← e2, ← e3]
  simp only [Word.xL, Word.xR, Word.ρL, Word.ρR]
  ring

end IGBlueprint.Lib.N24_1Fin
