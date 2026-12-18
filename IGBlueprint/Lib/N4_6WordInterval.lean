import IGBlueprint.Restart

/-! Boundary-word identities for a genuine real interval containing the
opening. They are independent of the shape of the cap above it. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6

open IGBlueprint

theorem mem_sites_left {w : Word} (i : Fin w.left.length) : w.xL i ∈ w.sites .left :=
  ⟨w.ρL i, List.get_mem _ _⟩

theorem mem_sites_right {w : Word} (i : Fin w.right.length) : w.xR i ∈ w.sites .right :=
  ⟨w.ρR i, List.get_mem _ _⟩

theorem mem_marks_iff_interval {w : Word} (hw : w.ordered) {l r : ℝ}
    (hu : ∀ s, ∀ x ∈ w.sites s, x ∈ Icc l r → x = 0) {x : ℝ}
    (hx : x ∈ Icc l r) : x ∈ w.marks ↔ x = 0 := by
  have _ := hw
  constructor
  · rintro (h | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact h
    · exact hu .left _ (mem_sites_left i) hx
    · exact hu .right _ (mem_sites_right i) hx
  · rintro rfl
    exact Or.inl rfl

theorem sum_left_eq_cum_interval {w : Word} (hw : w.ordered) {l r : ℝ} (hr : 0 ≤ r)
    (hu : ∀ s, ∀ x ∈ w.sites s, x ∈ Icc l r → x = 0) {x : ℝ} (hx : x ∈ Ioo l r) (hx0 : x < 0) :
    ∑ i ∈ Finset.univ.filter (fun i => x < w.xL i), w.ρL i = w.cum .left 0 := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hle : w.xL i ≤ 0 := hw.2.1 i
  by_cases h : x < w.xL i
  · have hin : w.xL i ∈ Icc l r := ⟨(hx.1.trans h).le, hle.trans hr⟩
    have h0 : w.xL i = 0 := hu .left _ (mem_sites_left i) hin
    have h0' : |((w.atSide .left).get i).1| ≤ 0 := by
      show |w.xL i| ≤ 0
      rw [h0, abs_zero]
    rw [if_pos h]
    exact (if_pos h0').symm
  · have hne : ¬ |((w.atSide .left).get i).1| ≤ 0 := by
      show ¬ |w.xL i| ≤ 0
      intro ha
      have : w.xL i = 0 := abs_nonpos_iff.1 ha
      exact h (this ▸ hx0)
    rw [if_neg h]
    exact (if_neg hne).symm

theorem sum_right_eq_cum_interval {w : Word} (hw : w.ordered) {l r : ℝ} (hl : l ≤ 0)
    (hu : ∀ s, ∀ x ∈ w.sites s, x ∈ Icc l r → x = 0) {x : ℝ} (hx : x ∈ Ioo l r) (hx0 : 0 ≤ x) :
    ∑ i ∈ Finset.univ.filter (fun i => w.xR i ≤ x), w.ρR i = w.cum .right 0 := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hge : 0 ≤ w.xR i := hw.2.2.2 i
  by_cases h : w.xR i ≤ x
  · have hin : w.xR i ∈ Icc l r := ⟨hl.trans hge, h.trans hx.2.le⟩
    have h0 : w.xR i = 0 := hu .right _ (mem_sites_right i) hin
    have h0' : |((w.atSide .right).get i).1| ≤ 0 := by
      show |w.xR i| ≤ 0
      rw [h0, abs_zero]
    rw [if_pos h]
    exact (if_pos h0').symm
  · have hne : ¬ |((w.atSide .right).get i).1| ≤ 0 := by
      show ¬ |w.xR i| ≤ 0
      intro ha
      have : w.xR i = 0 := abs_nonpos_iff.1 ha
      exact h (this ▸ hx0)
    rw [if_neg h]
    exact (if_neg hne).symm

theorem heights_eq_interval {w : Word} (hw : w.ordered) {l r : ℝ} (hl : l ≤ 0) (hr : 0 ≤ r)
    (hu : ∀ s, ∀ x ∈ w.sites s, x ∈ Icc l r → x = 0) (q : ℝ) {x : ℝ} (hx : x ∈ Ioo l r) :
    w.heights q x = if x < 0 then -(Real.pi / Real.sqrt q) * (1 + w.cum .left 0)
      else (Real.pi / Real.sqrt q) * (1 + w.cum .right 0) := by
  show InteractingSLE.forceBoundaryData q w.ρL w.ρR w.xL w.xR x = _
  unfold InteractingSLE.forceBoundaryData
  split_ifs with h
  · rw [sum_left_eq_cum_interval hw hr hu hx h]
  · rw [sum_right_eq_cum_interval hw hl hu hx (not_lt.1 h)]

end IGBlueprint.Lib.N4_6
