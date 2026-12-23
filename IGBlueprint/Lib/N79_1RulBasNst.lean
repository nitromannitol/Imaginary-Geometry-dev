import IGBlueprint.Lib.N79_1RulBasTwo

/-!
# Step 1b of 79.1, `BaseStep`: two lines of the edge in nested half discs

`pair_order`: two lines of the edge, each in its own half disc, are ordered if one of the half discs contains the other after a shift by `m` turns. By
`changeStep` the line in the smaller half disc is a piece of the line in the larger one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N79_1RulBas

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut InteractingSLE
open IGBlueprint.Lib.N79_1PosSta (edgeWord)
open IGBlueprint.Lib.N79_1Pos (turn capOut)
open IGBlueprint.Lib.N79_1Clo (changeStep ready_change)

variable {p : PairParameters} {I : AnnularCut}

theorem EFits.through {R : Curve} {y d a : ℝ} {γ : ℝ≥0 → ℂ} {S : Set Sph} (h : EFits R y d a γ) (hs : (R.through S).Simple) (ha : a ∈ Ico (0:ℝ) 1) :
    EFits (R.through S) y d a γ := by
  obtain ⟨h1, h2, τ, h3, h4⟩ := h
  have hTI : R.firstTime S ∈ unitInterval := N37_3.firstTime_mem R S
  have hrun : ∀ s ∈ unitInterval, (R.through S).run s = R.run (R.firstTime S * s) := fun s hs => N1_1.part_run R hTI hs
  have hT0 : 0 < R.firstTime S := by
    refine lt_of_le_of_ne hTI.1 fun h => ?_
    have h1 : (R.through S).run 0 = (R.through S).run 1 := by
      rw [hrun 0 ⟨le_rfl, zero_le_one⟩, hrun 1 ⟨zero_le_one, le_rfl⟩, ← h, zero_mul, zero_mul]
    exact zero_ne_one (hs ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h1)
  have hle : ∀ t : ℝ, 0 ≤ t → R.firstTime S * t ≤ t := fun t ht => mul_le_of_le_one_left ht hTI.2
  refine ⟨h1, h2, fun t => τ (R.firstTime S * t), fun t ht u hu htu => ?_, fun t ht => ?_⟩
  · exact h3 ⟨mul_nonneg hTI.1 ht.1, (hle t ht.1).trans_lt ht.2⟩ ⟨mul_nonneg hTI.1 hu.1, (hle u hu.1).trans_lt hu.2⟩ (mul_lt_mul_of_pos_left htu hT0)
  · rw [hrun t ⟨ht.1, ht.2.trans ha.2.le⟩]
    exact h4 _ ⟨mul_nonneg hTI.1 ht.1, (hle t ht.1).trans ht.2⟩

/-- **Two lines of the edge in nested half discs.** -/
theorem pair_order (hp : p.good) (hI : I.marked) {s s' : Bool} {c₁ ε₁ y₁ c₂ ε₂ y₂ : ℝ} {m : ℤ} (h1 : 0 < ε₁) (h2 : 0 < ε₂)
    (e1 : 2 * ε₁ < min π I.modulus) (e2 : 2 * ε₂ < min π I.modulus) (hy₁ : |y₁ - c₁| < ε₁) (hy₂ : |y₂ - c₂| < ε₂)
    (hW₁ : (edgeWord p I s c₁ ε₁ y₁).ready) (hW₂ : (edgeWord p I s' c₂ ε₂ y₂).ready) (hyy : y₁ ≤ y₂ - fullTurn * m)
    (hθ : turn p s < turn p s' - m * p.r) (hn : |c₂ - (c₁ + fullTurn * m)| + ε₂ ≤ ε₁ ∨ |c₁ - (c₂ - fullTurn * m)| + ε₁ ≤ ε₂) :
    ∀ᵐ h ∂I.gaussian p, ∀ a ∈ Ico (0:ℝ) 1, ∃ γ₁ γ₂, EFits (I.edgeLine p s c₁ ε₁ y₁ h) y₁ 0 a γ₁ ∧
      EFits (I.edgeLine p s' c₂ ε₂ y₂ h) (y₂ - fullTurn * m) (fullTurn * m) a γ₂ ∧ range γ₂ ⊆ closedLeftSide γ₁ := by
  rcases hn with hn | hn
  · -- the second half disc is the smaller one
    have hb : |y₂ - (c₁ + fullTurn * m)| < ε₁ := by
      have := abs_sub_le y₂ c₂ (c₁ + fullTurn * m); linarith
    have hW : (edgeWord p I s' (c₁ + fullTurn * m) ε₁ y₂).ready := (ready_change hp h2 hn hy₂).2 hW₂
    have ho := edge_order (c := c₁) (ε := ε₁) (s := s) (s' := s') (y := y₁) (y' := y₂ - fullTurn * m) (m := m) hp hI h1 e1 hy₁
      (by rwa [show y₂ - fullTurn * m - c₁ = y₂ - (c₁ + fullTurn * m) by ring]) hyy hθ hW₁ (by rwa [sub_add_cancel])
    rw [sub_add_cancel] at ho
    filter_upwards [ho, (changeStep p I hp hI s' (c₁ + fullTurn * m) ε₁ c₂ ε₂ y₂ h1 e1 h2 hn hy₂ hW).2, edge_single hp hI h2 e2 hy₂ hW₂] with h g1 g2 g3 a ha
    obtain ⟨γ₁, γ₂, f1, f2, f3⟩ := g1 a ha
    have g4 := g3.1
    rw [g2.2.2] at g4 ⊢
    exact ⟨γ₁, γ₂, f1, f2.through g4 ha, f3⟩
  · -- the first half disc is the smaller one
    have hb : |y₁ - (c₂ - fullTurn * m)| < ε₂ := by
      have := abs_sub_le y₁ c₁ (c₂ - fullTurn * m); linarith
    have hW : (edgeWord p I s (c₂ - fullTurn * m) ε₂ y₁).ready := (ready_change hp h1 hn hy₁).2 hW₁
    have ho := edge_order (c := c₂ - fullTurn * m) (ε := ε₂) (s := s) (s' := s') (y := y₁) (y' := y₂ - fullTurn * m) (m := m) hp hI h2 e2 hb
      (by rwa [sub_sub_sub_cancel_right]) hyy hθ hW (by rwa [sub_add_cancel, sub_add_cancel])
    rw [sub_add_cancel, sub_add_cancel] at ho
    filter_upwards [ho, (changeStep p I hp hI s (c₂ - fullTurn * m) ε₂ c₁ ε₁ y₁ h2 e2 h1 hn hy₁ hW).2, edge_single hp hI h1 e1 hy₁ hW₁] with h g1 g2 g3 a ha
    obtain ⟨γ₁, γ₂, f1, f2, f3⟩ := g1 a ha
    have g4 := g3.1
    rw [g2.2.2] at g4 ⊢
    exact ⟨γ₁, γ₂, f1.through g4 ha, f2, f3⟩

end IGBlueprint.Lib.N79_1RulBas
