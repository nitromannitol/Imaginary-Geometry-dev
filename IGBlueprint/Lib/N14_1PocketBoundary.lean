import IGBlueprint.Lib.N14_1PocketWord

set_option autoImplicit false
noncomputable section
open scoped Classical
open Set

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

section Right
variable {f : SphereMap} {U : Region} (hf : StripChart f U (pt 0) pole)
    (hbr : bank f .right = Side.right.physicalRay)

include hf hbr in
theorem right_recharted_heights {w : Word} (hw : w.ordered) (k : ℝ) {x : ℝ} (hx : x ≠ 0) :
    (⟨[],w.rechart f .right⟩ : Word).heights k x =
      if x ∈ Side.right.ray then w.heights k (phiL f x) else -lam k := by
  have hr : x ∈ Side.right.ray ↔ 0 < x := by
    change 0 < 1*x ↔ 0 < x
    rw [one_mul]
  rcases lt_or_gt_of_ne hx with h | h
  · rw [if_neg (fun hx => (not_lt_of_gt h) (hr.1 hx)),N7_1H.heights_eq,if_pos h]
    simp [lam,InteractingSLE.sleLambda]
  · rw [if_pos (hr.2 h),N7_1H.heights_eq,N7_1H.heights_eq,if_neg h.not_gt,
      if_neg (phiL_pos hf hbr h).not_gt,rechart_eq_right,List.map_map]
    congr 2
    apply congrArg List.sum
    refine List.map_congr_left fun m hm => ?_
    have h0 := right_nonneg hw hm
    have hpm : 0 ≤ pmR f m.1 := by
      rw [← pmR_zero f]
      exact pmR_mono hf hbr le_rfl h0
    have hr' := abs_pmR_le hf hbr h0 h
    rw [abs_of_nonneg hpm,abs_of_nonneg h0,abs_of_pos (phiL_pos hf hbr h)] at hr'
    exact if_congr hr' rfl rfl

include hf hbr in
theorem right_recharted_marks {w : Word} (hw : w.ordered) :
    (⟨[],w.rechart f .right⟩ : Word).marks ⊆
      insert 0 {x ∈ Side.right.ray | phiL f x ∈ w.marks} := by
  intro x hx
  unfold Word.marks InteractingSLE.forceJumpSet at hx
  rcases hx with rfl | (⟨i,hi⟩ | ⟨i,hi⟩)
  · exact mem_insert _ _
  · exact i.elim0
  · have hx' : x ∈ (w.rechart f .right).map Prod.fst := List.mem_map.2
      ⟨(w.rechart f .right).get i,List.get_mem _ _,hi⟩
    rw [rechart_eq_right,List.map_map] at hx'
    obtain ⟨m,hm,hx⟩ := List.mem_map.1 hx'
    change pmR f m.1 = x at hx
    by_cases h0 : m.1 = 0
    · rw [← hx,h0,pmR_zero]
      exact mem_insert _ _
    · have hpos : 0 < m.1 := lt_of_le_of_ne (right_nonneg hw hm) (Ne.symm h0)
      have hs := preMarkR_spec hf hbr hpos
      have he : x = preMark f .right (realPt m.1) := by rw [← hx,pmR,if_neg h0]
      rw [he]
      refine mem_insert_of_mem _ ⟨?_,?_⟩
      · change 0 < 1*preMark f .right (realPt m.1)
        linarith [hs.1]
      · rw [hs.2]
        obtain ⟨j,hj⟩ := List.mem_iff_get.1 hm
        exact hj ▸ mem_marks_right w j

end Right

section Left
variable {f : SphereMap} {U : Region} (hf : StripChart f U (pt 0) pole)
    (hbl : bank f .left = Side.left.physicalRay)

include hf hbl in
theorem left_recharted_heights {w : Word} (hw : w.ordered) (k : ℝ) (x : ℝ) :
    (⟨w.rechart f .left,[]⟩ : Word).heights k x =
      if x ∈ Side.left.ray then w.heights k (phiL f x) else lam k := by
  have hr : x ∈ Side.left.ray ↔ x < 0 := by
    change 0 < -1*x ↔ x < 0
    constructor <;> intro h <;> linarith
  by_cases hx : x < 0
  · rw [if_pos (hr.2 hx),N7_1H.heights_eq,N7_1H.heights_eq,if_pos hx,
      if_pos (phiL_neg hf hbl hx),rechart_eq,List.map_map]
    congr 2
    apply congrArg List.sum
    refine List.map_congr_left fun m hm => ?_
    have h0 := left_nonpos hw hm
    by_cases he : m.1 = 0
    · simp [he,pm_zero,hx,phiL_neg hf hbl hx]
    · have hm' := lt_of_le_of_ne h0 he
      obtain ⟨hp,hphi⟩ := preMark_spec hf hbl hm'
      have hpm : pm f m.1 = preMark f .left (realPt m.1) := if_neg he
      have hlt : x < pm f m.1 ↔ phiL f x < m.1 := by
        rw [hpm]
        have h : x < preMark f .left (realPt m.1) ↔
            phiL f x < phiL f (preMark f .left (realPt m.1)) :=
          ((left_strictMono_Iio hf hbl).lt_iff_lt hx hp).symm
        rwa [hphi] at h
      exact if_congr hlt rfl rfl
  · rw [if_neg (fun h => hx (hr.1 h)),N7_1H.heights_eq,if_neg hx]
    simp [lam,InteractingSLE.sleLambda]

include hf hbl in
theorem left_recharted_marks {w : Word} (hw : w.ordered) :
    (⟨w.rechart f .left,[]⟩ : Word).marks ⊆
      insert 0 {x ∈ Side.left.ray | phiL f x ∈ w.marks} := by
  intro x hx
  unfold Word.marks InteractingSLE.forceJumpSet at hx
  rcases hx with rfl | (⟨i,hi⟩ | ⟨i,hi⟩)
  · exact mem_insert _ _
  · have hx' : x ∈ (w.rechart f .left).map Prod.fst := List.mem_map.2
      ⟨(w.rechart f .left).get i,List.get_mem _ _,hi⟩
    rw [rechart_eq,List.map_map] at hx'
    obtain ⟨m,hm,hx⟩ := List.mem_map.1 hx'
    change pm f m.1 = x at hx
    by_cases h0 : m.1 = 0
    · rw [← hx,h0,pm_zero]
      exact mem_insert _ _
    · have hneg : m.1 < 0 := lt_of_le_of_ne (left_nonpos hw hm) h0
      have hs := preMark_spec hf hbl hneg
      have he : x = preMark f .left (realPt m.1) := by rw [← hx,pm,if_neg h0]
      rw [he]
      refine mem_insert_of_mem _ ⟨?_,?_⟩
      · change 0 < -1*preMark f .left (realPt m.1)
        linarith [hs.1]
      · rw [hs.2]
        obtain ⟨j,hj⟩ := List.mem_iff_get.1 hm
        exact hj ▸ mem_marks_left w j
  · exact i.elim0

end Left

end IGBlueprint.Lib.N14_1
