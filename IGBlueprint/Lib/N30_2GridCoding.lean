import IGBlueprint.Lib.N30_2GridClearance
import IGBlueprint.Lib.N30_2ContainmentEvent

/-! Exact finite-mesh geometry of the frozen germ grid. A square is
selected by a measurable wall-hit event and every open observation is
contained in the grid precisely when all squares it meets are selected.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open IGBlueprint LQGMetric

namespace IGBlueprint.Lib.N30_2GridCoding

/-- The square expanded by two mesh lengths in each coordinate. -/
def expandedSquare (n : ℕ) (i j : ℤ) : Set ℂ :=
  {u | (i:ℝ)-2 ≤ u.re*2^n ∧ u.re*2^n ≤ (i:ℝ)+3 ∧
    (j:ℝ)-2 ≤ u.im*2^n ∧ u.im*2^n ≤ (j:ℝ)+3}

/-- The exact frozen distance selection test is intersection with the
closed expanded square. -/
theorem expandedSquare_iff {n : ℕ} {i j : ℤ} {u : ℂ} :
    u ∈ expandedSquare n i j ↔ ∃ w ∈ gridSquare n i j, max |w.re-u.re| |w.im-u.im| ≤ 2/(2:ℝ)^n := by
  have hd : 0 < (2:ℝ)^n := by positivity
  constructor
  · intro hu
    let x := max (i:ℝ) (min ((i:ℝ)+1) (u.re*2^n))
    let y := max (j:ℝ) (min ((j:ℝ)+1) (u.im*2^n))
    let w : ℂ := ⟨x/2^n,y/2^n⟩
    have hx₁ : (i:ℝ) ≤ x := le_max_left _ _
    have hx₂ : x ≤ (i:ℝ)+1 := max_le (by linarith) (min_le_left _ _)
    have hy₁ : (j:ℝ) ≤ y := le_max_left _ _
    have hy₂ : y ≤ (j:ℝ)+1 := max_le (by linarith) (min_le_left _ _)
    have hxw : w.re*2^n = x := div_mul_cancel₀ _ (ne_of_gt hd)
    have hyw : w.im*2^n = y := div_mul_cancel₀ _ (ne_of_gt hd)
    have hw : w ∈ gridSquare n i j := by
      simp only [gridSquare,mem_setOf_eq,mem_Icc,hxw,hyw]
      exact ⟨⟨hx₁,hx₂⟩,⟨hy₁,hy₂⟩⟩
    refine ⟨w,hw,max_le ?_ ?_⟩
    · rw [abs_le]
      change (i:ℝ)-2 ≤ u.re*2^n ∧ u.re*2^n ≤ (i:ℝ)+3 ∧ _ at hu
      constructor
      · rw [show -(2/(2:ℝ)^n) = (-2)/(2:ℝ)^n by ring,div_le_iff₀ hd,sub_mul,hxw]
        dsimp [x]; apply le_sub_iff_add_le.2; apply le_max_of_le_right
        exact le_min (by linarith [hu.2.1]) (by linarith)
      · rw [le_div_iff₀ hd,sub_mul,hxw]
        dsimp [x]; apply sub_le_iff_le_add.2; apply max_le (by linarith [hu.1])
        exact (min_le_right _ _).trans (by linarith)
    · rw [abs_le]
      change _ ∧ _ ∧ (j:ℝ)-2 ≤ u.im*2^n ∧ u.im*2^n ≤ (j:ℝ)+3 at hu
      constructor
      · rw [show -(2/(2:ℝ)^n) = (-2)/(2:ℝ)^n by ring,div_le_iff₀ hd,sub_mul,hyw]
        dsimp [y]; apply le_sub_iff_add_le.2; apply le_max_of_le_right
        exact le_min (by linarith [hu.2.2.2]) (by linarith)
      · rw [le_div_iff₀ hd,sub_mul,hyw]
        dsimp [y]; apply sub_le_iff_le_add.2; apply max_le (by linarith [hu.2.2.1])
        exact (min_le_right _ _).trans (by linarith)
  · rintro ⟨w,hw,h⟩
    simp only [gridSquare,mem_setOf_eq,mem_Icc] at hw
    obtain ⟨⟨hw₁,hw₂⟩,⟨hw₃,hw₄⟩⟩ := hw
    obtain ⟨hr,hi⟩ := max_le_iff.1 h
    obtain ⟨hr₁,hr₂⟩ := abs_le.1 hr
    obtain ⟨hi₁,hi₂⟩ := abs_le.1 hi
    rw [show -(2/(2:ℝ)^n) = (-2)/(2:ℝ)^n by ring,div_le_iff₀ hd,sub_mul] at hr₁ hi₁
    rw [le_div_iff₀ hd,sub_mul] at hr₂ hi₂
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- Hitting a fixed closed set by the relative wall is measurable by
compact exhaustion of the original window. -/
theorem measurableSet_wall_hits_closed (U : Window) {C : Set ℂ} (hC : IsClosed C) :
    MeasurableSet {A : Window | ((points U \ points A) ∩ C).Nonempty} := by
  have he : {A : Window | ((points U \ points A) ∩ C).Nonempty} =
      ⋃ n : ℕ, {A : Window | ¬ ((exhaustK U n : Set ℂ) ∩ C) ⊆ points A} := by
    ext A
    simp only [mem_setOf_eq,mem_iUnion]
    constructor
    · rintro ⟨z,⟨hzU,hzA⟩,hzC⟩
      obtain ⟨n,hn⟩ := exists_exhaustK_superset U isCompact_singleton (singleton_subset_iff.2 hzU)
      exact ⟨n,fun hs => hzA (hs ⟨hn (mem_singleton z),hzC⟩)⟩
    · rintro ⟨n,hn⟩
      obtain ⟨z,hz,hA⟩ := not_subset.1 hn
      exact ⟨z,⟨exhaustK_subset U n hz.1,hA⟩,hz.2⟩
  rw [he]
  exact MeasurableSet.iUnion fun n => (N2_3.measurableSet_subset_window ((exhaustK U n).isCompact.inter_right hC)).compl

/-- The expanded square is closed in the ordinary plane. -/
theorem isClosed_expandedSquare (n : ℕ) (i j : ℤ) : IsClosed (expandedSquare n i j) := by
  show IsClosed ({u : ℂ | (i:ℝ)-2 ≤ u.re*2^n} ∩ ({u : ℂ | u.re*2^n ≤ (i:ℝ)+3} ∩
    ({u : ℂ | (j:ℝ)-2 ≤ u.im*2^n} ∩ {u : ℂ | u.im*2^n ≤ (j:ℝ)+3})))
  exact (isClosed_le continuous_const (Complex.continuous_re.mul continuous_const)).inter
    ((isClosed_le (Complex.continuous_re.mul continuous_const) continuous_const).inter
    ((isClosed_le continuous_const (Complex.continuous_im.mul continuous_const)).inter
      (isClosed_le (Complex.continuous_im.mul continuous_const) continuous_const)))

/-- The boundedness alternative in the exact frozen grid is a
measurable wall observation, including relative walls in unbounded
domains. -/
theorem measurableSet_bounded_wall (U : Window) :
    MeasurableSet {A : Window | Bornology.IsBounded (points U \ points A)} := by
  have he : {A : Window | Bornology.IsBounded (points U \ points A)} =
      ⋃ n : ℕ, {A : Window | points U \ points A ⊆ ball (0:ℂ) n} := by
    ext A
    simp only [mem_setOf_eq,mem_iUnion]
    constructor
    · intro h
      obtain ⟨r,hr⟩ := h.subset_ball (0:ℂ)
      obtain ⟨n,hn⟩ := exists_nat_gt r
      exact ⟨n,hr.trans (ball_subset_ball hn.le)⟩
    · rintro ⟨n,hn⟩
      exact isBounded_ball.subset hn
  rw [he]
  exact MeasurableSet.iUnion fun _ => N30_2ContainmentEvent.measurableSet_wall_subset_open U isOpen_ball

/-- The actual selection event for any fixed grid square is measurable. -/
theorem measurableSet_grid_selected (U : Window) (n : ℕ) (i j : ℤ) :
    MeasurableSet {A : Window |
      (∃ w ∈ gridSquare n i j, ∃ u ∈ points U \ points A, max |w.re-u.re| |w.im-u.im| ≤ 2/(2:ℝ)^n) ∨
      (¬ Bornology.IsBounded (points U \ points A) ∧ ∀ w ∈ gridSquare n i j, (2:ℝ)^n ≤ max |w.re| |w.im|)} := by
  have he : {A : Window | ∃ w ∈ gridSquare n i j, ∃ u ∈ points U \ points A,
      max |w.re-u.re| |w.im-u.im| ≤ 2/(2:ℝ)^n} = {A : Window | ((points U \ points A) ∩ expandedSquare n i j).Nonempty} := by
    ext A
    constructor
    · rintro ⟨w,hw,u,hu,hle⟩
      exact ⟨u,hu,expandedSquare_iff.2 ⟨w,hw,hle⟩⟩
    · rintro ⟨u,hu,hC⟩
      obtain ⟨w,hw,hle⟩ := expandedSquare_iff.1 hC
      exact ⟨w,hw,u,hu,hle⟩
  change MeasurableSet ({A : Window | ∃ w ∈ gridSquare n i j, ∃ u ∈ points U \ points A,
      max |w.re-u.re| |w.im-u.im| ≤ 2/(2:ℝ)^n} ∪
    ({A : Window | Bornology.IsBounded (points U \ points A)}ᶜ ∩
      {A : Window | ∀ w ∈ gridSquare n i j, (2:ℝ)^n ≤ max |w.re| |w.im|}))
  rw [he]
  exact (measurableSet_wall_hits_closed U (isClosed_expandedSquare n i j)).union
    ((measurableSet_bounded_wall U).compl.inter (by by_cases h : ∀ w ∈ gridSquare n i j, (2:ℝ)^n ≤ max |w.re| |w.im| <;> simp [h]))

end IGBlueprint.Lib.N30_2GridCoding
