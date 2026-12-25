import IGBlueprint.Lib.PrintedP18Line

/-!
# IG IV, Theorem 1.8 with angle gaps up to and including `π`

"Fix points `z₁,…,zₙ ∈ closure D` and angles `θ₁,…,θₙ ∈ ℝ`." The print puts no condition on the angles.
The proved law asks, for two starts on the real line, that the angle of the line from the right start is
less than the angle of the line from the left start plus `π` (`BoundaryNarrow`). Here is the case of
equality added (`BoundaryUpToPi`). Gaps above `π` are not touched.

Statements, and the proof that the form with a wider range of angles gives the one with a smaller range.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.P18

/-- For every pair of starts on the real line, the angle of the line from the right start minus the angle
of the line from the left start is at most `π`. -/
def BoundaryUpToPi {p : ℕ} (x φ : Fin p → ℝ) : Prop :=
  ∀ i i' : Fin p, (x i' < x i → φ i ≤ φ i' + π) ∧ (x i < x i' → φ i' ≤ φ i + π)

theorem BoundaryUpToPi.of_narrow {p : ℕ} {x φ : Fin p → ℝ} (h : BoundaryNarrow x φ) :
    BoundaryUpToPi x φ :=
  fun i i' => ⟨fun hx => ((h i i').1 hx).le, fun hx => ((h i i').2 hx).le⟩

/-- **The law with gaps up to `π`.** -/
def CommutationHalfPlaneUpToPi : Prop :=
  CommutationHalfPlaneAnyOrderFor fun _ x φ => BoundaryUpToPi x φ

/-- **The last sentence for lines from the real line with gaps up to `π`.** -/
def LastSentenceLineUpToPi : Prop := LastSentenceLineFor fun _ x φ => BoundaryUpToPi x φ

section Mono

variable {Gap Gap' : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop}

theorem Lines.legal.mono (hg : ∀ p x φ, Gap p x φ → Gap' p x φ) {p q N : ℕ} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {S : Lines p q N Ω} (h : S.legal Gap P) : S.legal Gap' P := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, hg _ _ _ h8, h9⟩

theorem InHalfPlane.mono (hg : ∀ p x φ, Gap p x φ → Gap' p x φ)
    {T : ∀ {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω], Measure Ω → Lines p q N Ω → Prop}
    (h : InHalfPlane Gap' T) : InHalfPlane Gap T :=
  fun p q N Ω _ P _ S hS => h p q N Ω P S (hS.mono hg)

theorem anyOrder_mono (hg : ∀ p x φ, Gap p x φ → Gap' p x φ)
    (h : CommutationHalfPlaneAnyOrderFor Gap') : CommutationHalfPlaneAnyOrderFor Gap := by
  intro Ω _ P _ k b h' h1 h2 h3 h4 p q x φ z θ η ζ γ h5 h6 h7 h8
  exact h Ω P k b h' h1 h2 h3 h4 p q x φ z θ η ζ γ h5 h6 h7 (hg _ _ _ h8)

end Mono

/-- Gaps up to `π` give the proved range. -/
theorem lastSentenceLineNarrow_of_upToPi (h : LastSentenceLineUpToPi) : LastSentenceLineNarrow :=
  InHalfPlane.mono (fun _ _ _ => BoundaryUpToPi.of_narrow) h

theorem anyOrderNarrow_of_upToPi (h : CommutationHalfPlaneUpToPi) : CommutationHalfPlaneAnyOrderNarrow :=
  anyOrder_mono (fun _ _ _ => BoundaryUpToPi.of_narrow) h

end IGBlueprint.PrintedIV.P18
