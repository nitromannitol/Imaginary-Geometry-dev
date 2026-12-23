import IGBlueprint.Lib.ExtYuShiftLaw
import IGBlueprint.S03Data
import IGBlueprint.Lib.ExtYuPair
import IGBlueprint.S03

/-!
# Lowering the weights by two in the one-sided reversal, one mark

`shift_two`: the one-sided reversal for the right marks `(0, m + 2), (1, ρ)` gives the one-sided
reversal for `(0, m), (1, ρ)`, as soon as `m > -2` and `m + ρ > -2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.ExtYuShift

open IGBlueprint IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N6_5Fin

variable {k m ρ : ℝ}

/-- The step for nonpositive `ρ`. -/
theorem rev_step (hk : flowing k) (hm : -2 < m) (hρ : -2 < m + ρ) (h0 : ρ ≤ 0)
    (h : Rev k (pin .right 0 (m + 2) ρ)) : Rev k (pin .right 0 m ρ) := by
  obtain ⟨κ₁, κ₂, κ₃, κ₄, H⟩ := exists_orders IGBlueprint.n3_2 ExtYu.pairStatement hk hm hρ
  exact branch_rev hk hm hρ H (inner_rev hk hm hρ h0 H h)

/-- The exchange of the ends followed by the mirror. -/
theorem rev_flip (hk : flowing k) (hm : -2 < m) (hρ : -2 < m + ρ)
    (h : Rev k (pin .right 0 (m + ρ) (-ρ))) : Rev k (pin .right 0 m ρ) := by
  have hl : (pin .right 0 m ρ).legal := pin_legal (by norm_num) hm hρ
  refine rev_check hk hl (rev_swap hk (N7_1K.legal_check hl) ?_)
  have e : (pin .right 0 m ρ).check.swap = pin .right 0 (m + ρ) (-ρ) := by
    simp [pin, Word.swap, Word.check, Word.checkSide, Word.total, Word.atSide, Side.select]
    exact Fin.sum_univ_two _
  rw [e]
  exact h

/-- The step for all `ρ`. -/
theorem rev_shift (hk : flowing k) (hm : -2 < m) (hρ : -2 < m + ρ)
    (h : Rev k (pin .right 0 (m + 2) ρ)) : Rev k (pin .right 0 m ρ) := by
  rcases le_total ρ 0 with h0 | h0
  · exact rev_step hk hm hρ h0 h
  · refine rev_flip hk hm hρ (rev_step hk hρ (by linarith) (by linarith) ?_)
    refine rev_flip hk (by linarith) (by linarith) ?_
    have e : m + ρ + 2 + -ρ = m + 2 := by ring
    rw [e, neg_neg]
    exact h

/-! ### The form of the cited theorem -/

theorem chordal_one (hk : 0 < k) (m ρ : ℝ) :
    chordal k ⟨[], [(0, m), (1, ρ)]⟩ = chordal k (pin .right 0 m ρ) := by
  refine N14_1.chordal_eq_of_cum hk ?_ (pin_ordered _ _ _ _) fun s r hr => ?_
  · refine ordered_of_sorted (fun s => ?_) fun s => ?_ <;> cases s <;>
      simp [Word.atSide, Side.sign, Side.select]
  · rw [N5_3Fin.cum_list, N5_3Fin.cum_list]
    cases s <;> simp [pin, Word.atSide, Side.select]

theorem chordal_one_check (hk : 0 < k) (hm : -2 < m) (hρ : -2 < m + ρ) :
    chordal k ⟨(⟨[], [(0, m), (1, ρ)]⟩ : Word).checkSide .right, []⟩ =
      chordal k (pin .right 0 m ρ).check := by
  have hl : (pin .right 0 m ρ).legal := pin_legal (by norm_num) hm hρ
  have hcl := N7_1K.legal_check hl
  refine N14_1.chordal_eq_of_cum hk ⟨hcl.1.1, hcl.1.2.1, fun i => i.elim0, fun i => i.elim0⟩
    hcl.1 fun s r hr => ?_
  cases s
  · rfl
  · rw [check_right 0 m ρ hr, N5_3Fin.cum_list]
    rfl

theorem factor_one (hk : flowing k) (hm : -2 < m) (hρ : -2 < m + ρ) :
    ∀ᵐ x ∂chordal k (pin .right 0 m ρ).check,
      Gv k (pin .right 0 m ρ) x = sideTilt k [(0, m), (1, ρ)] x := by
  have hl : (pin .right 0 m ρ).legal := pin_legal (by norm_num) hm hρ
  filter_upwards [ae_clear (flow_ordinary hk) (N7_1K.legal_check hl) (pin .right 0 m ρ)] with x hx
  have h1 : Tv k (pin .right 0 m ρ).right x = sideTilt k [(0, m), (1, ρ)] x :=
    hx.tilt (k := k) .right
  have h2 : Tv k (pin .right 0 m ρ).left x = 1 := by
    show Tv k [(0, 0)] x = _
    unfold Tv
    simp
  rw [Gv, h1, h2, mul_one]

/-- The one-sided reversal for one mark, in the two forms. -/
theorem tilt_iff (hk : flowing k) (hm : -2 < m) (hρ : -2 < m + ρ) :
    IsTilt (reverseLaw (chordal k ⟨[], [(0, m), (1, ρ)]⟩))
      (chordal k ⟨(⟨[], [(0, m), (1, ρ)]⟩ : Word).checkSide .right, []⟩)
      (sideTilt k [(0, m), (1, ρ)]) ↔ Rev k (pin .right 0 m ρ) := by
  rw [chordal_one hk.1, chordal_one_check hk.1 hm hρ]
  constructor
  · intro h
    exact smul_of_tilt (factor_one hk hm hρ) h
  · rintro ⟨C, C0, -, h⟩
    have := prob_reverse hk.1 (pin_legal (σ := .right) (b := 0) (by norm_num) hm hρ)
    exact tilt_of_smul (measurable_Gv _ _) (Gv_pos _ _) (factor_one hk hm hρ) C0 h

/-- **Lowering the weights by two in the one-sided reversal.** -/
theorem shift_two (k : ℝ) (hk : flowing k) (m ρ : ℝ) (hm : -2 < m) (hρ : -2 < m + ρ)
    (h : IsTilt (reverseLaw (chordal k ⟨[], [(0, m + 2), (1, ρ)]⟩))
      (chordal k ⟨(⟨[], [(0, m + 2), (1, ρ)]⟩ : Word).checkSide .right, []⟩)
      (sideTilt k [(0, m + 2), (1, ρ)])) :
    IsTilt (reverseLaw (chordal k ⟨[], [(0, m), (1, ρ)]⟩))
      (chordal k ⟨(⟨[], [(0, m), (1, ρ)]⟩ : Word).checkSide .right, []⟩)
      (sideTilt k [(0, m), (1, ρ)]) :=
  (tilt_iff hk hm hρ).2 (rev_shift hk hm hρ
    ((tilt_iff hk (by linarith) (by linarith)).1 h))

end IGBlueprint.Lib.ExtYuShift
