import IGBlueprint.Lib.N33_1FinDefs
import IGBlueprint.Lib.N8_4FinMir
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N11_1FinNor

/-!
# Node 33.1, the real targets: the heights of the retargeted word

The declarations `sum_near` … `turnAt` are copied word for word from the other group (nitromannitol/Imaginary-Geometry-dev, commit
23733c1e, IGBlueprint/Lib/N35_3PoleField.lean). That file itself needs modules which are not in this repository.

* `heights_retarget`: off a finite set, the heights of the retargeted word at `y` are those of the word at `e y/(e+y)` plus the
  boundary value of the coordinate change term.
* `paired_eq_of_heights`: words with the same heights off a finite set have the same coupled law of path and field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N33_1FinBd

open IGBlueprint IGBlueprint.Lib

theorem sum_near {e y : ℝ} (he : 0 < e) (hy : 0 < e + y) (l : Marks) :
    (((l.filter (fun x => x.1 < e)).map (fun x : ℝ × ℝ => (e*x.1/(e-x.1),x.2))).map
      (fun m => if m.1 ≤ y then m.2 else 0)).sum =
    (l.map fun m => if m.1 ≤ e*y/(e+y) then m.2 else 0).sum := by
  have hx : e*y/(e+y) < e := by rw [div_lt_iff₀ hy]; nlinarith [mul_pos he he]
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a.1 < e
    · rw [List.filter_cons_of_pos (by simpa using ha)]
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      congr 1
      have h : e*a.1/(e-a.1) ≤ y ↔ a.1 ≤ e*y/(e+y) := by
        rw [div_le_iff₀ (by linarith), le_div_iff₀ hy]
        constructor <;> intro h <;> nlinarith
      simp only [h]
    · rw [List.filter_cons_of_neg (by simpa using ha)]
      simp only [List.map_cons, List.sum_cons]
      rw [ih, if_neg (fun h => ha (lt_of_le_of_lt h hx)), zero_add]

theorem sum_opposite {e y : ℝ} (hy : 0 < e + y) (l : Marks)
    (hl : ∀ m ∈ l, m.1 < e) :
    ((l.map (fun x : ℝ × ℝ => (e*x.1/(e-x.1),x.2))).map
      (fun m => if y < m.1 then m.2 else 0)).sum =
    (l.map fun m => if e*y/(e+y) < m.1 then m.2 else 0).sum := by
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  have h : y < e*a.1/(e-a.1) ↔ e*y/(e+y) < a.1 := by
    rw [lt_div_iff₀ (by linarith [hl a ha]), div_lt_iff₀ hy]
    constructor <;> intro h <;> nlinarith
  simp only [Function.comp_apply, h]

theorem sum_opposite_all {e y : ℝ} (he : 0 < e) (hy : y < -e) (l : Marks)
    (hl : ∀ m ∈ l, m.1 < e) :
    ((l.map (fun x : ℝ × ℝ => (e*x.1/(e-x.1),x.2))).map
      (fun m => if y < m.1 then m.2 else 0)).sum = (l.map Prod.snd).sum := by
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  have h : y < e*a.1/(e-a.1) := by
    refine hy.trans ?_
    rw [lt_div_iff₀ (by linarith [hl a ha])]
    nlinarith [mul_pos he he]
  simp only [Function.comp_apply, h, ↓reduceIte]

theorem sum_tail_zero {e y : ℝ} (he : 0 < e) (hy : -e < y) (l : Marks) :
    (((l.filter (fun x => e < x.1)).reverse.map (fun x : ℝ × ℝ => (e*x.1/(e-x.1),x.2))).map
      (fun m => if y < m.1 then m.2 else 0)).sum = 0 := by
  refine List.sum_eq_zero fun t ht => ?_
  rw [List.map_map, List.mem_map] at ht
  obtain ⟨a, ha, rfl⟩ := ht
  have ha' : e < a.1 := by simpa using (List.mem_filter.1 (List.mem_reverse.1 ha)).2
  have h : e*a.1/(e-a.1) < -e := by
    rw [div_lt_iff_of_neg (by linarith)]
    nlinarith [mul_pos he he]
  simp only [Function.comp_apply, not_lt.2 (h.trans hy).le, ↓reduceIte]

theorem sum_tail_add {e y : ℝ} (he : 0 < e) (hy : y < -e) (l : Marks) :
    (((l.filter (fun x => e < x.1)).reverse.map (fun x : ℝ × ℝ => (e*x.1/(e-x.1),x.2))).map
      (fun m => if y < m.1 then m.2 else 0)).sum +
    (l.map fun m => if m.1 ≤ e*y/(e+y) then m.2 else 0).sum = (l.map Prod.snd).sum := by
  have hy' : e + y < 0 := by linarith
  have hx : e < e*y/(e+y) := by
    rw [lt_div_iff_of_neg hy']
    nlinarith [mul_pos he he]
  rw [List.map_map, List.map_reverse, List.sum_reverse]
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : e < a.1
    · rw [List.filter_cons_of_pos (by simpa using ha)]
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      have h : y < e*a.1/(e-a.1) ↔ ¬ a.1 ≤ e*y/(e+y) := by
        rw [not_le, lt_div_iff_of_neg (by linarith), div_lt_iff_of_neg hy']
        constructor <;> intro h <;> nlinarith
      by_cases h' : a.1 ≤ e*y/(e+y)
      · rw [if_neg (fun h0 => h.1 h0 h'), if_pos h']
        linarith
      · rw [if_pos (h.2 h'), if_neg h']
        linarith
    · rw [List.filter_cons_of_neg (by simpa using ha)]
      simp only [List.map_cons, List.sum_cons]
      rw [if_pos ((not_lt.1 ha).trans hx.le)]
      linarith

/-! ### Heights -/

theorem two_pi_chi {K : ℝ} (hK : 0 < K) :
    2*π*chi K = π/Real.sqrt K*(4-K) := by
  have hs : Real.sqrt K ≠ 0 := (Real.sqrt_pos.2 hK).ne'
  have h2 : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt hK.le
  unfold chi QuantumZipper.chiC
  field_simp
  nlinarith

theorem heights_positive {w : Word} (hw : w.ordered) {K : ℝ} (hK : 0 < K) {e y : ℝ}
    (he : 0 < e) (hy : y ≠ -e) :
    (w.positiveTarget K e).heights K y =
      w.heights K (e*y/(e+y)) + if y < -e then 2*π*chi K else 0 := by
  have hl : ∀ m ∈ w.left, m.1 < e := fun m hm =>
    lt_of_le_of_lt (N14_1.left_nonpos hw hm) he
  rw [N7_1H.heights_eq, N7_1H.heights_eq]
  have eL : (w.positiveTarget K e).left =
      w.left.map (fun x : ℝ × ℝ => (e*x.1/(e-x.1),x.2)) ++ [(-e,w.balance K)] ++
        (w.right.filter (fun x => e < x.1)).reverse.map
          (fun x : ℝ × ℝ => (e*x.1/(e-x.1),x.2)) := rfl
  have eR : (w.positiveTarget K e).right =
      (w.right.filter (fun x => x.1 < e)).map (fun x : ℝ × ℝ => (e*x.1/(e-x.1),x.2)) := rfl
  rw [eL, eR]
  rcases lt_or_gt_of_ne hy with h | h
  · have hy' : e + y < 0 := by linarith
    have hx : e < e*y/(e+y) := by
      rw [lt_div_iff_of_neg hy']
      nlinarith [mul_pos he he]
    rw [if_pos (by linarith : y < 0), if_neg (not_lt.2 (he.trans hx).le), if_pos h,
      List.map_append, List.sum_append, List.map_append, List.sum_append,
      sum_opposite_all he h _ hl, two_pi_chi hK]
    have h3 := sum_tail_add he h w.right
    have hTL : w.total .left = (w.left.map Prod.snd).sum := N7_1H.total_eq w .left
    have hTR : w.total .right = (w.right.map Prod.snd).sum := N7_1H.total_eq w .right
    have hb : (([(-e,w.balance K)] : Marks).map (fun m => if y < m.1 then m.2 else 0)).sum =
        K-6-w.total .left-w.total .right := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h, ↓reduceIte, add_zero]
      rfl
    rw [hb, hTL, hTR, ← h3]
    ring
  · have hy' : 0 < e + y := by linarith
    rw [if_neg (not_lt.2 h.le), add_zero]
    have hs : y < 0 ↔ e*y/(e+y) < 0 := by
      rw [div_lt_iff₀ hy', zero_mul]
      constructor <;> intro h <;> nlinarith
    by_cases h0 : y < 0
    · rw [if_pos h0, if_pos (hs.1 h0), List.map_append, List.sum_append, List.map_append,
        List.sum_append, sum_opposite hy' _ hl, sum_tail_zero he h]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, not_lt.2 h.le,
        ↓reduceIte, add_zero]
    · rw [if_neg h0, if_neg (fun h => h0 (hs.2 h)), sum_near he hy']

/-- The boundary value of the coordinate change term, without the factor `χ`. -/
def turnAt (e y : ℝ) : ℝ := 2*((if y + e < 0 then π else 0) - if e < 0 then π else 0)

/-! ### The heights off a finite set -/

/-- **The heights of the retargeted word.** -/
theorem heights_retarget {w : Word} (hw : w.ordered) {K : ℝ} (hK : 0 < K) {e : ℝ} (he : e ≠ 0)
    (ho : e < 0 → (w.swap.positiveTarget K (-e)).ordered) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S,
      (w.retarget K e).heights K y = w.heights K (e*y/(e+y)) + chi K*turnAt e y := by
  rcases lt_or_gt_of_ne he with h | h
  · obtain ⟨S₁, h1, k1⟩ := N8_4Fin.heights_swap (k := K) (ho h)
    obtain ⟨S₂, h2, k2⟩ := N8_4Fin.heights_swap (k := K) hw
    have hinj : InjOn (fun y : ℝ => -(e*y/(e+y))) {y | y ≠ -e} := by
      intro a ha b hb hab
      have ha' : e + a ≠ 0 := fun h0 => ha (by linarith)
      have hb' : e + b ≠ 0 := fun h0 => hb (by linarith)
      have h3 := neg_injective hab
      rw [div_eq_div_iff ha' hb'] at h3
      have h4 : e^2*(a-b) = 0 := by linear_combination h3
      linarith [(mul_eq_zero.1 h4).resolve_left (pow_ne_zero 2 he)]
    refine ⟨insert (-e) (S₁ ∪ {y | y ≠ -e} ∩ (fun y : ℝ => -(e*y/(e+y))) ⁻¹' S₂), (h1.union ?_).insert _, fun y hy => ?_⟩
    · refine Finite.of_finite_image (h2.subset ?_) (hinj.mono inter_subset_left)
      rintro _ ⟨y, ⟨-, hy⟩, rfl⟩
      exact hy
    · simp only [mem_insert_iff, mem_union, mem_inter_iff, mem_preimage, not_or, not_and] at hy
      obtain ⟨hye, hy1, hy2⟩ := hy
      unfold Word.retarget turnAt
      rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h, k1 y hy1]
      have hq := heights_positive (N15_3.ordered_swap hw) hK (neg_pos.2 h)
        (y := -y) (fun h0 => hye (by linarith))
      have hx : -e * -y/(-e + -y) = -(e*y/(e+y)) := by
        rw [show -e + -y = -(e+y) by ring, div_neg]
        congr 2
        ring
      rw [hx, k2 _ (hy2 hye), neg_neg] at hq
      rw [hq]
      by_cases h0 : y + e < 0
      · rw [ite_eq_left h0, ite_eq_right (by linarith)]
        ring
      · have h3 : 0 < y + e := lt_of_le_of_ne (not_lt.1 h0) (fun h4 => hye (by linarith))
        rw [ite_eq_right h0, ite_eq_left (by linarith)]
        ring
  · refine ⟨{-e}, finite_singleton _, fun y hy => ?_⟩
    unfold Word.retarget turnAt
    rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le), heights_positive hw hK h hy]
    by_cases h0 : y < -e
    · rw [ite_eq_left h0, ite_eq_left (by linarith)]
      ring
    · rw [ite_eq_right h0, ite_eq_right (by linarith)]
      ring

/-- **The coupled law of path and field depends only on the heights.** -/
theorem paired_eq_of_heights {k : ℝ} (hk : 0 < k) {w v : Word} (hw : w.ordered) (hv : v.ordered) {S : Set ℝ} (hS : S.Finite)
    (h : ∀ y ∉ S, w.heights k y = v.heights k y) : paired k w = paired k v := by
  have hc := N8_4Fin.cum_of_heights hk hw hv hS h
  have he := N14_1.heights_eq_of_cum (k := k) hw hv hc
  have hf : N7_1N.fw k w = N7_1N.fw k v := by
    show Steps.word ⟨w.heights k, N7_1H.marksF w⟩ k 0 0 = Steps.word ⟨v.heights k, N7_1H.marksF v⟩ k 0 0
    rw [N14_1.word_congr_jumps (N14_1.jumpSet_eq hk he), he]
  rw [← N11_1FinWord.paired_norm hk hw, ← N11_1FinWord.paired_norm hk hv, hf]

end IGBlueprint.Lib.N33_1FinBd
