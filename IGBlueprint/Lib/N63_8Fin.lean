import IGBlueprint.Lib.N63_8FinAsm
import IGBlueprint.Lib.N63_9FinAsm
import IGBlueprint.Lib.N62_3Fin

/-!
# Node 63.8: exact probability of the corner error

`n63_8_of`: 63.8, from 63.7 in that wording. Only the first clause of 63.7 is used, at `K = 16/3`, for the positive
root word and the target `I`. The landing is read from it too, so the repaired 25.6 is not a hypothesis.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N63_7Fin (Twin)
open IGBlueprint.Lib.N62_3Fin (nums k_eq flow3 flowd dual_c RunsFrom)

/-- **62.3** as soon as the ray lands. -/
theorem halfStep : HalfStep := fun hL =>
  N62_3Fin.statement_iff.2 (N62_3Fin.text_of hL N62_3Fin.mirrorStep N62_3Fin.knownStep N62_3Fin.pointStep N62_3Fin.walkStep N62_3Fin.core)

/-- **The native arrival** has the same ray, one period lower. -/
theorem lowStep : LowStep := by
  have hray := (N63_7Fin.rayStep (dual (16/3)) N62_3Fin.θ₀ N62_3Fin.θ₀ (StepConstant N62_3Fin.c₀)
    (StepConstant (N62_3Fin.c₀ - period (dual (16/3)))) Complex.I 1 flowd (N64_3Fin.const_valid _) (N64_3Fin.const_valid _) N64_3Fin.I_H
    (fun x _ _ => by
      show N62_3Fin.c₀ + _ = N62_3Fin.c₀ - period (dual (16/3)) + _ + _
      push_cast; ring)).2
  unfold LowStep
  rw [N62_3Fin.law_c]
  filter_upwards [hray] with g h hreg
  have hs : shift g (N62_3Fin.θ₀ * chi (dual (16/3)) - N62_3Fin.θ₀ * chi (dual (16/3)) - (1:ℤ) * period (dual (16/3))) =
      shift g (-period (dual (16/3))) := by congr 1; push_cast; ring
  rw [hs] at h
  obtain ⟨h1, h2⟩ := h
  have hstem : (cornerTest g).stem = (nat g).stem := h1
  refine ⟨rfl, rfl, N64_3Fin.I_H, hstem, ?_, fun x _ _ => ?_, N64_3Fin.const_valid _, N64_3Fin.const_valid _, hreg,
    N63_7Fin.hit_of hstem h2 rfl hreg⟩
  · show shift g (N62_3Fin.θ₀ * chi (dual (16/3))) =
      shift (shift (shift g (-period (dual (16/3)))) (N62_3Fin.θ₀ * chi (dual (16/3)))) ((1:ℤ) * period (dual (16/3)))
    simp only [N21_2.shift_shift_window]
    congr 1; push_cast; ring
  · show N62_3Fin.c₀ + N62_3Fin.θ₀ * chi (dual (16/3)) =
      N62_3Fin.c₀ - period (dual (16/3)) + N62_3Fin.θ₀ * chi (dual (16/3)) + (1:ℤ) * period (dual (16/3))
    push_cast; ring

/-- **The attempt at the chosen corner** is the completed curve of the native arrival. -/
theorem rightStep : RightStep := fun h e T hi he S S' => by
  refine (N63_9Fin.matchStep 1 (cornerTest h) (nat h) e T rfl rfl hi he S).2 ?_
  refine N62_5Fin.legal_word (a := nat h) S' (fun y _ => ?_) flowd (N64_3Fin.const_valid _) (Nat.zero_le _)
  obtain ⟨n1, n2, n3, n4⟩ := nums
  show lam (16/3) - period (dual (16/3)) + (-(1:ℝ) * π/2 + π) * chi (dual (16/3)) ∈ Ioo (-lam (dual (16/3))) (lam (dual (16/3)))
  rw [dual_c, n2, n3, show 3/4 * lam 3 - lam 3 + (-(1:ℝ) * π/2 + π) * chi 3 = 0 by linarith]
  exact ⟨by linarith, n1⟩

/-- **The attempt at a corner with jump `0`** is not the bank: it contains a real interval, which the branch does not; and it determines the
landing point, so it is not the one fixed curve either. -/
theorem wrongStep : WrongStep := fun hL => by
  obtain ⟨Y₀, hY⟩ := N62_3Fin.core.bank
  have hpt : ∀ᵐ h ∂cornerLaw, ∀ e : Side, ¬ ∀ y : ℝ, realPt y ∈ Y₀.trace ↔ 0 ≤ e.sign*(y-(cornerTest h).x) := by
    rw [ae_all_iff]; intro e
    by_cases hx : ∃ x : ℝ, ∀ y : ℝ, realPt y ∈ Y₀.trace ↔ 0 ≤ e.sign*(y-x)
    · obtain ⟨x, hx⟩ := hx
      filter_upwards [hL, N62_3Fin.pointStep x] with h a1 a2 a3
      have h1 := (a3 x).1 ((hx x).2 (by rw [sub_self, mul_zero]))
      have h2 := (hx _).1 ((a3 _).2 (by rw [sub_self, mul_zero]))
      refine a2 a1 ?_
      cases e
      · have h1 : 0 ≤ (-1:ℝ) * _ := h1
        have h2 : 0 ≤ (-1:ℝ) * _ := h2
        linarith
      · have h1 : 0 ≤ (1:ℝ) * _ := h1
        have h2 : 0 ≤ (1:ℝ) * _ := h2
        linarith
    · exact ae_of_all _ fun h a => hx ⟨_, a⟩
  filter_upwards [hL, N62_3Fin.knownStep.1, hpt, (halfStep hL).2] with h a1 a2 a4 a5 e h0 hs
  obtain ⟨hj, S⟩ := a2 a1
  have hl := nums.1
  have hs : (cornerTest h).stem.join (N62_3Fin.singleArc (cornerTest h) e) = rootPhysical (16/3) .right Complex.I h .right := hs
  rcases hY h with h1 | h1
  · have h2 := (a5.2.2.2.2 e).2 (by
      show ((cornerTest h).stem.join (N62_3Fin.singleArc (cornerTest h) e)).trace ⊆ _
      rw [hs]; exact h1)
    rw [h0] at h2; exact hl.ne h2
  · have hw : (cornerTest h).forwardWeight e = -2 := by rw [hj.2.2.2.2 e, h0]; ring
    have h2 := fun f => N62_3Fin.walkStep (cornerTest h) e _ f rfl (by rw [k_eq]; exact flow3) S hw
    obtain ⟨f, hf⟩ := N62_3Fin.core.walk h e (h2 0).1
    have hr : RunsFrom (N62_3Fin.singleArc (cornerTest h) e) (cornerTest h).x e := by
      have h3 := (h2 f).2; rw [← hf] at h3; exact h3
    refine a4 e fun y => ?_
    have h1 : rootPhysical (16/3) .right Complex.I h .right = Y₀ := h1
    rw [← h1, ← hs, N7_3Fin.trace_join (S.finish.trans hr.1.symm)]
    refine ⟨?_, fun h2 => .inr ((hr.2 y).2 h2)⟩
    rintro (h2 | h2)
    · have h3 : (y : ℂ) = (cornerTest h).x := S.trace_real (w := (y : ℂ)) (show pt (y:ℂ) ∈ _ from h2) (Complex.ofReal_im y)
      rw [Complex.ofReal_injective h3, sub_self, mul_zero]
    · exact (hr.2 y).1 h2

/-- **Node 63.8** from the part of 63.7 which is used. -/
theorem goal_used (h : Used63_7) : Goal := goal_of halfStep lowStep rightStep wrongStep h

/-- **Node 63.8**, from 63.7 in that wording. -/
theorem n63_8_of (h63_7 : N63_7Fin.Goal) : Goal :=
  goal_used ((h63_7 (16/3) N62_3Fin.narrow_c).1 .right Complex.I N64_3Fin.I_H)

end IGBlueprint.Lib.N63_8Fin
