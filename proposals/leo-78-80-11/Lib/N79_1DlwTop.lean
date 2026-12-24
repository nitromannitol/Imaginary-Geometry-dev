import IGBlueprint.Lib.N79_1DlwTrn
import IGBlueprint.Lib.N79_1ConEdgeHeights

/-!
# 79.1: `EdgeHeights` and `EdgeSides`

Both follow from `turn`, for every grown cut and every field.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dlw

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Tail IGBlueprint.Root79Line2 Set Filter Topology
open scoped Real Classical

/-- The left height between the driver and the force mark, on the turn `n`. -/
theorem height_low (p : PairParameters) (I : AnnularCut) {y : ℝ} {n : ℤ} (h1 : I.driver ≤ y - n * fullTurn) (h2 : y - n * fullTurn < I.force)
    (h3 : y - n * fullTurn < I.driver + fullTurn) : leftHeight p I y = (-π * chi p.q / 2) + -lam p.q - n * p.r := by
  have hft : 0 < fullTurn := by unfold fullTurn; positivity
  have e : ⌊(y - I.driver) / fullTurn⌋ = n := Int.floor_eq_iff.2
    ⟨(le_div_iff₀ hft).2 (by linarith), (div_lt_iff₀ hft).2 (by linarith)⟩
  have h : y - fullTurn * (n : ℝ) < I.force := by linarith
  unfold leftHeight
  simp only [e, h, if_true]

/-- The left height from the force mark on, on the turn `n`. -/
theorem height_high (p : PairParameters) (I : AnnularCut) {y : ℝ} {n : ℤ} (h1 : I.driver ≤ y - n * fullTurn) (h2 : I.force ≤ y - n * fullTurn)
    (h3 : y - n * fullTurn < I.driver + fullTurn) : leftHeight p I y = (-π * chi p.q / 2) + (lam p.q - p.r) - n * p.r := by
  have hft : 0 < fullTurn := by unfold fullTurn; positivity
  have e : ⌊(y - I.driver) / fullTurn⌋ = n := Int.floor_eq_iff.2
    ⟨(le_div_iff₀ hft).2 (by linarith), (div_lt_iff₀ hft).2 (by linarith)⟩
  have h : ¬ y - fullTurn * (n : ℝ) < I.force := by linarith
  unfold leftHeight
  simp only [e, h, if_false]

/-- **The left heights agree on the old edge.** -/
theorem edgeHeights (p : PairParameters) : EdgeHeights p := by
  intro I hI s _ K _
  refine Eventually.of_forall fun J hJ _ _ hsJ => Eventually.of_forall fun h A T hA hG Φ hR _ _ Φc hc y0 ho => ?_
  have hsI := hI.2.1
  have d1 : J.driver < J.force := by linarith [hsJ.1]
  have d2 : J.force < J.driver + fullTurn := by linarith [hsJ.2]
  have d3 : I.driver < I.force := by linarith [hsI.1]
  have d4 : I.force < I.driver + fullTurn := by linarith [hsI.2]
  refine (eventually_eventually_nhds.2 ho).mono fun y hy => ?_
  obtain ⟨n, ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩⟩ := turn hI.1 hJ hsJ ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩ hG.1 hG.2.1 hR hc hy <;>
    show leftHeight p J y = leftHeight p I (ht Φc y)
  · rw [height_low p J a.1.le a.2 (a.2.trans d2), height_low p I b.1.le b.2 (b.2.trans d4)]
  · rw [height_high p J (a ▸ d1.le) a.ge (a ▸ d2), height_high p I (b ▸ d3.le) b.ge (b ▸ d4)]
  · rw [height_high p J (d1.le.trans a.1.le) a.1.le a.2, height_high p I (d3.le.trans b.1.le) b.1.le b.2]

/-- Two heights on one turn from the driver on. -/
theorem same_turn {a x : ℝ} {n m : ℤ} (h1 : x - n * fullTurn ∈ Ico a (a + fullTurn)) (h2 : x - m * fullTurn ∈ Ico a (a + fullTurn)) : n = m := by
  have hft : 0 < fullTurn := by unfold fullTurn; positivity
  have a1 : ((n : ℝ) - m) * fullTurn < 1 * fullTurn := by linarith [h1.1, h2.2]
  have a2 : ((m : ℝ) - n) * fullTurn < 1 * fullTurn := by linarith [h1.2, h2.1]
  have b1 : (n : ℝ) < m + 1 := by linarith [lt_of_mul_lt_mul_right a1 hft.le]
  have b2 : (m : ℝ) < n + 1 := by linarith [lt_of_mul_lt_mul_right a2 hft.le]
  have c1 : n < m + 1 := by exact_mod_cast b1
  have c2 : m < n + 1 := by exact_mod_cast b2
  omega

/-- **The sides of the marks on the old edge.** -/
theorem edgeSides (p : PairParameters) : EdgeSides p := by
  intro I hI s _ K _
  refine Eventually.of_forall fun J hJ _ _ hsJ => Eventually.of_forall fun h A T hA hG Φ hR _ _ Φc hc y0 ho => ?_
  have hft : 0 < fullTurn := by unfold fullTurn; positivity
  have hsI := hI.2.1
  have d1 : J.driver < J.force := by linarith [hsJ.1]
  have d2 : J.force < J.driver + fullTurn := by linarith [hsJ.2]
  have d3 : I.driver < I.force := by linarith [hsI.1]
  have d4 : I.force < I.driver + fullTurn := by linarith [hsI.2]
  obtain ⟨n, H⟩ := turn hI.1 hJ hsJ ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩ hG.1 hG.2.1 hR hc ho
  have mJ : y0 - n * fullTurn ∈ Ioo J.driver (J.driver + fullTurn) := by
    rcases H with ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩
    · exact ⟨a.1, a.2.trans d2⟩
    · rw [a]; exact ⟨d1, d2⟩
    · exact ⟨d1.trans a.1, a.2⟩
  have mI : ht Φc y0 - n * fullTurn ∈ Ioo I.driver (I.driver + fullTurn) := by
    rcases H with ⟨-, a⟩ | ⟨-, a⟩ | ⟨-, a⟩
    · exact ⟨a.1, a.2.trans d4⟩
    · rw [a]; exact ⟨d3, d4⟩
    · exact ⟨d3.trans a.1, a.2⟩
  show _ ∧ (∀ m : ℤ, ht Φc y0 ≠ _) ∧ (∀ m : ℤ, ht Φc y0 = _ → _) ∧ (_ → 0 < _ * (ht Φc y0 - _))
  refine ⟨fun m e => ?_, fun m e => ?_, fun m e => ?_, fun hne => ?_⟩
  · have h1 : y0 - m * fullTurn = J.driver := by rw [e]; ring
    have := same_turn (Ioo_subset_Ico_self mJ) (m := m) (by rw [h1]; exact ⟨le_rfl, by linarith⟩)
    rw [this, h1] at mJ
    exact lt_irrefl _ mJ.1
  · have h1 : ht Φc y0 - m * fullTurn = I.driver := by rw [e]; ring
    have := same_turn (Ioo_subset_Ico_self mI) (m := m) (by rw [h1]; exact ⟨le_rfl, by linarith⟩)
    rw [this, h1] at mI
    exact lt_irrefl _ mI.1
  · have h1 : ht Φc y0 - m * fullTurn = I.force := by rw [e]; ring
    have := same_turn (Ioo_subset_Ico_self mI) (m := m) (by rw [h1]; exact ⟨d3.le, d4⟩)
    rw [this, h1] at H
    rcases H with ⟨-, a⟩ | ⟨a, -⟩ | ⟨-, a⟩
    · exact absurd a.2 (lt_irrefl _)
    · linarith
    · exact absurd a.1 (lt_irrefl _)
  · rcases lt_trichotomy n 0 with hn | rfl | hn
    · have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      have h2 : (n : ℝ) * fullTurn ≤ -1 * fullTurn := mul_le_mul_of_nonneg_right h1 hft.le
      exact mul_pos_of_neg_of_neg (by linarith [mJ.2]) (by linarith [mI.2])
    · simp only [Int.cast_zero, zero_mul, sub_zero] at H
      rcases H with ⟨a, b⟩ | ⟨a, -⟩ | ⟨a, b⟩
      · exact mul_pos_of_neg_of_neg (by linarith [a.2]) (by linarith [b.2])
      · exact absurd a hne
      · exact mul_pos (by linarith [a.1]) (by linarith [b.1])
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h2 : 1 * fullTurn ≤ (n : ℝ) * fullTurn := mul_le_mul_of_nonneg_right h1 hft.le
      exact mul_pos (by linarith [mJ.1]) (by linarith [mI.1])

theorem edgeHeightsGoal : EdgeHeightsGoal := fun p _ => ⟨edgeHeights p, edgeSides p⟩

end IGBlueprint.Lib.N79_1Dlw
