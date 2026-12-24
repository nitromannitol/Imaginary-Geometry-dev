import IGBlueprint.Lib.N79_1HitStepRoot

/-! # 79.1: the text of `TailSame` for separated cuts

`TailSame` (`N79_1HitStepRoot`) with two more premises, `J₁.separated` and `J.separated`. At its only place of use both cuts are
in the class `X`, hence good, hence separated. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport MeasureTheory Set

/-- **Stated.** `TailSame` for separated cuts. -/
def TailSameSep (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ x x₁ : ℝ, 0 < x → x < x₁ → x₁ < I.modulus →
    ∀ᵐ h ∂I.gaussian p, Lands p I h false → ∀ J₁ Φ₁ J Φc Ψ, CutOf p univ I h x₁ J₁ Φ₁ → CutOf p univ I h x J Φc →
      Between J₁ Φ₁ J Φc Ψ → Easy J₁ J Ψ → J₁.separated → J.separated →
      ∀ B' C C₂ B'' C'', I.lineBefore p h true B' → IsStoppedTail I J Φc B' C → IsStoppedTail I J₁ Φ₁ B' C₂ →
        J₁.lineBefore p (restrictField J₁.window h) true B'' → IsStoppedTail J₁ J Ψ B'' C'' →
        (C₂.Prefix B'' ∨ B''.Prefix C₂) →
        ∀ b : ℝ, 0 < b → b ≤ 1 → ∃ b' : ℝ, 0 < b' ∧ b' ≤ 1 ∧ (C.part 0 b').subarc (C''.part 0 b)

theorem tailSameSep_of (p : PairParameters) (h : TailSame p) : TailSameSep p := by
  intro I good x x₁ h0 h1 h2
  filter_upwards [h I good x x₁ h0 h1 h2] with ω k l J₁ Φ₁ J Φc Ψ c₁ c bt ez _ _
  exact k l J₁ Φ₁ J Φc Ψ c₁ c bt ez

end IGBlueprint.Root79Line2
