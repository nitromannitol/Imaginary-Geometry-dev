import IGBlueprint.Lib.N6_4FieldMob
import IGBlueprint.Lib.N7_1Heights
import IGBlueprint.Lib.N7_1Check

/-! Node 6.4, field comparison near the chord end. The reference word in
Möbius coordinates: the left marks beyond the pole and all right marks are
carried by the real Möbius chart, and one end mark at the image of infinity
absorbs the full turn of the inverse chart. Its heights read the original
heights through the inverse chart on each side, shifted by the full turn
past the end mark. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N6_4

open IGBlueprint

/-- The real Möbius chart. -/
def mobSr (j x : ℝ) : ℝ := j * x / (j - x)

/-- The real inverse Möbius chart. -/
def mobRr (j t : ℝ) : ℝ := j * t / (j + t)

theorem mobS_ofReal (j x : ℝ) : mobS j (x : ℂ) = ((mobSr j x : ℝ) : ℂ) := by
  unfold mobS mobSr
  push_cast
  ring

theorem mobR_ofReal (j t : ℝ) : mobR j (t : ℂ) = ((mobRr j t : ℝ) : ℂ) := by
  unfold mobR mobRr
  push_cast
  ring

theorem mobSr_mobRr {j t : ℝ} (hj : j ≠ 0) (h : j + t ≠ 0) : mobSr j (mobRr j t) = t := by
  unfold mobSr mobRr
  have e : j - j * t / (j + t) = j ^ 2 / (j + t) := by field_simp; ring
  rw [e]
  field_simp

theorem mobSr_sub {j x y : ℝ} (hx : j - x ≠ 0) (hy : j - y ≠ 0) :
    mobSr j x - mobSr j y = j ^ 2 * (x - y) / ((j - x) * (j - y)) := by
  unfold mobSr
  field_simp
  ring

theorem mobSr_lt_iff {j x y : ℝ} (hj : j ≠ 0) (hxy : 0 < (j - x) * (j - y)) :
    mobSr j x < mobSr j y ↔ x < y := by
  have hx : j - x ≠ 0 := fun h => by rw [h,zero_mul] at hxy; exact lt_irrefl _ hxy
  have hy : j - y ≠ 0 := fun h => by rw [h,mul_zero] at hxy; exact lt_irrefl _ hxy
  have hj2 : 0 < j ^ 2 := by positivity
  rw [← sub_neg,mobSr_sub hx hy,div_lt_iff₀ hxy,zero_mul]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    nlinarith
  · intro h
    nlinarith

theorem mobSr_le_iff {j x y : ℝ} (hj : j ≠ 0) (hxy : 0 < (j - x) * (j - y)) :
    mobSr j x ≤ mobSr j y ↔ x ≤ y := by
  rw [← not_lt,← not_lt,mobSr_lt_iff hj (by linarith [mul_comm (j - x) (j - y)])]

theorem mobSr_zero (j : ℝ) : mobSr j 0 = 0 := by simp [mobSr]

theorem mobRr_mem_left {j t : ℝ} (hj : j < 0) (ht : t < 0) : j < mobRr j t ∧ mobRr j t < 0 := by
  unfold mobRr
  have h1 : j + t < 0 := by linarith
  constructor
  · rw [lt_div_iff_of_neg h1]
    nlinarith
  · exact div_neg_of_pos_of_neg (by nlinarith) h1

theorem mobRr_mem_mid {j t : ℝ} (hj : j < 0) (ht0 : 0 ≤ t) (ht : t < -j) : 0 ≤ mobRr j t := by
  unfold mobRr
  exact div_nonneg_of_nonpos (by nlinarith) (by linarith)

theorem mobRr_lt_far {j t : ℝ} (hj : j < 0) (ht : -j < t) : mobRr j t < j := by
  unfold mobRr
  have h1 : 0 < j + t := by linarith
  rw [div_lt_iff₀ h1]
  nlinarith

theorem mobSr_lt_end {j x : ℝ} (hj : j < 0) (hx : 0 ≤ x) : mobSr j x < -j := by
  unfold mobSr
  have h1 : j - x < 0 := by linarith
  rw [div_lt_iff_of_neg h1]
  nlinarith

/-- The weight of the end mark: it absorbs the full turn of the inverse chart. -/
def endWeight (k : ℝ) (v : Word) : ℝ :=
  -2 - (v.left.map Prod.snd).sum - (v.right.map Prod.snd).sum - 2 * π * chi k / (π / Real.sqrt k)

/-- **The reference word in Möbius coordinates.** -/
def refWord (k j : ℝ) (v : Word) : Word :=
  ⟨(v.left.filter fun m => decide (j < m.1)).map fun m => (mobSr j m.1,m.2),
    v.right.map (fun m => (mobSr j m.1,m.2)) ++ [(-j,endWeight k v)]⟩

theorem refWord_ordered {k j : ℝ} (hj : j < 0) {v : Word} (hv : v.ordered) :
    (refWord k j v).ordered := by
  obtain ⟨⟨hL,hL0⟩,hR,hR0⟩ := (IGBlueprint.Lib.N7_1K.ordered_iff v).1 hv
  have hj0 : j ≠ 0 := hj.ne
  refine (IGBlueprint.Lib.N7_1K.ordered_iff _).2 ⟨⟨?_,?_⟩,?_,?_⟩
  · change (((v.left.filter fun m => decide (j < m.1)).map fun m => (mobSr j m.1,m.2))).Pairwise _
    rw [List.pairwise_map]
    refine (List.Pairwise.filter _ hL).imp_of_mem ?_
    intro a b ha hb hab
    have ha' := of_decide_eq_true (List.mem_filter.1 ha).2
    have hb' := of_decide_eq_true (List.mem_filter.1 hb).2
    exact (mobSr_le_iff hj0 (mul_pos_of_neg_of_neg (by linarith) (by linarith))).2 hab
  · intro m hm
    obtain ⟨m',hm',rfl⟩ := List.mem_map.1 hm
    have h1 := of_decide_eq_true (List.mem_filter.1 hm').2
    have h2 := hL0 m' (List.mem_filter.1 hm').1
    change mobSr j m'.1 ≤ 0
    rw [← mobSr_zero j]
    exact (mobSr_le_iff hj0 (mul_pos_of_neg_of_neg (by linarith) (by linarith))).2 h2
  · change (v.right.map (fun m => (mobSr j m.1,m.2)) ++ [(-j,endWeight k v)]).Pairwise _
    rw [List.pairwise_append]
    refine ⟨?_,List.pairwise_singleton _ _,?_⟩
    · rw [List.pairwise_map]
      refine hR.imp_of_mem ?_
      intro a b ha hb hab
      have ha0 := hR0 a ha
      have hb0 := hR0 b hb
      exact (mobSr_le_iff hj0 (mul_pos_of_neg_of_neg (by linarith) (by linarith))).2 hab
    · intro a ha b hb
      obtain ⟨a',ha',rfl⟩ := List.mem_map.1 ha
      rw [List.mem_singleton] at hb
      subst hb
      exact (mobSr_lt_end hj (hR0 a' ha')).le
  · intro m hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨m',hm',rfl⟩ := List.mem_map.1 hm
      change 0 ≤ mobSr j m'.1
      rw [← mobSr_zero j]
      have h0 := hR0 m' hm'
      exact (mobSr_le_iff hj0 (mul_pos_of_neg_of_neg (by linarith) (by linarith))).2 h0
    · rw [List.mem_singleton] at hm
      subst hm
      change 0 ≤ -j
      linarith

theorem sum_map_filter_ite (l : List (ℝ × ℝ)) (p : ℝ × ℝ → Bool) (g : ℝ × ℝ → ℝ) :
    ((l.filter p).map g).sum = (l.map fun m => if p m then g m else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a
    · simp [List.filter_cons,h,ih]
    · simp [List.filter_cons,h,ih]

/-- The reference heights on the left of zero. -/
theorem refWord_heights_left {k j : ℝ} (hj : j < 0) {v : Word} (hv : v.ordered) {t : ℝ} (ht : t < 0) :
    (refWord k j v).heights k t = v.heights k (mobRr j t) := by
  obtain ⟨⟨-,hL0⟩,-,-⟩ := (IGBlueprint.Lib.N7_1K.ordered_iff v).1 hv
  obtain ⟨hr1,hr2⟩ := mobRr_mem_left hj ht
  have hj0 : j ≠ 0 := hj.ne
  rw [IGBlueprint.Lib.N7_1H.heights_eq,IGBlueprint.Lib.N7_1H.heights_eq,if_pos ht,if_pos hr2]
  congr 2
  change (((v.left.filter fun m => decide (j < m.1)).map fun m => (mobSr j m.1,m.2)).map
    fun m => if t < m.1 then m.2 else 0).sum = _
  rw [List.map_map,sum_map_filter_ite]
  congr 1
  refine List.map_congr_left fun m hm => ?_
  by_cases hjm : j < m.1
  · have hm0 := hL0 m hm
    simp only [Function.comp_apply,decide_eq_true hjm,if_true]
    have hiff : t < mobSr j m.1 ↔ mobRr j t < m.1 := by
      conv_lhs => rw [← mobSr_mobRr hj0 (show j + t ≠ 0 by linarith)]
      exact mobSr_lt_iff hj0 (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    exact if_congr hiff rfl rfl
  · have hf : decide (j < m.1) = false := decide_eq_false hjm
    simp only [hf]
    rw [if_neg (show ¬ mobRr j t < m.1 from fun h => by linarith [not_lt.1 hjm])]
    simp

/-- The reference heights between zero and the end mark. -/
theorem refWord_heights_mid {k j : ℝ} (hj : j < 0) {v : Word} (hv : v.ordered) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t < -j) :
    (refWord k j v).heights k t = v.heights k (mobRr j t) := by
  obtain ⟨-,-,hR0⟩ := (IGBlueprint.Lib.N7_1K.ordered_iff v).1 hv
  have hr := mobRr_mem_mid hj ht0 ht
  have hj0 : j ≠ 0 := hj.ne
  rw [IGBlueprint.Lib.N7_1H.heights_eq,IGBlueprint.Lib.N7_1H.heights_eq,if_neg (not_lt.2 ht0),
    if_neg (not_lt.2 hr)]
  congr 2
  change ((v.right.map (fun m => (mobSr j m.1,m.2)) ++ [(-j,endWeight k v)]).map
    fun m => if m.1 ≤ t then m.2 else 0).sum = _
  rw [List.map_append,List.sum_append,List.map_map]
  have hend : ([(-j,endWeight k v)].map fun m : ℝ × ℝ => if m.1 ≤ t then m.2 else 0).sum = 0 := by
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [if_neg (not_le.2 ht)]
  rw [hend,add_zero]
  congr 1
  refine List.map_congr_left fun m hm => ?_
  have hm0 := hR0 m hm
  simp only [Function.comp_apply]
  have hiff : mobSr j m.1 ≤ t ↔ m.1 ≤ mobRr j t := by
    conv_lhs => rw [← mobSr_mobRr hj0 (show j + t ≠ 0 by linarith)]
    exact mobSr_le_iff hj0 (mul_pos_of_neg_of_neg (by linarith) (by linarith))
  exact if_congr hiff rfl rfl

/-- The reference heights past the end mark, shifted by the full turn. -/
theorem refWord_heights_far {k j : ℝ} (hk : 0 < k) (hj : j < 0) {v : Word} {t : ℝ} (ht : -j < t)
    (hv : v.ordered) (hc : ∀ m ∈ v.left, mobRr j t < m.1) :
    (refWord k j v).heights k t = v.heights k (mobRr j t) - 2 * π * chi k := by
  obtain ⟨-,-,hR0⟩ := (IGBlueprint.Lib.N7_1K.ordered_iff v).1 hv
  have hr := mobRr_lt_far hj ht
  have ht0 : 0 ≤ t := by linarith
  rw [IGBlueprint.Lib.N7_1H.heights_eq,IGBlueprint.Lib.N7_1H.heights_eq,if_neg (not_lt.2 ht0),
    if_pos (show mobRr j t < 0 by linarith)]
  have hR : ((v.right.map (fun m => (mobSr j m.1,m.2)) ++ [(-j,endWeight k v)]).map
      fun m => if m.1 ≤ t then m.2 else 0).sum = (v.right.map Prod.snd).sum + endWeight k v := by
    rw [List.map_append,List.sum_append,List.map_map]
    congr 1
    · congr 1
      refine List.map_congr_left fun m hm => ?_
      simp only [Function.comp_apply]
      rw [if_pos]
      linarith [mobSr_lt_end hj (hR0 m hm)]
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      rw [if_pos ht.le]
  have hL : (v.left.map fun m => if mobRr j t < m.1 then m.2 else 0).sum = (v.left.map Prod.snd).sum := by
    congr 1
    exact List.map_congr_left fun m hm => if_pos (hc m hm)
  change (π / Real.sqrt k) * (1 + ((v.right.map (fun m => (mobSr j m.1,m.2)) ++
    [(-j,endWeight k v)]).map fun m => if m.1 ≤ t then m.2 else 0).sum) = _
  rw [hR,hL]
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  unfold endWeight
  field_simp
  ring

end IGBlueprint.Lib.N6_4
