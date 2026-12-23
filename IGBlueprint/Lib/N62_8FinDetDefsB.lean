import IGBlueprint.Lib.N62_8FinDetDefs

/-!
# Node 62.8: `MergeStep` with the marks of the held stage

`StageGood` does not say that the recorded marks `X.V` move with the path. The restarted word `X.reword w t` has a site at
`X.V s i t - X.W t` for every mark of `w`, and a mark of weight zero is not seen by the field (`Reads`), so without this fact a
site can lie in every window of the comparison, and `Rigid` cannot be used. `Moves` adds it, and it adds the generated
restart at the landings, which is what makes `X.liftedFuture t` a lift of the future. Both hold almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_8Fin

/-- The marks move with the path, and the stage has a generated restart at each landing. -/
structure Moves (w : Word) (X : Stage) : Prop where
  marks : X.toDrive.transports w
  restart : ∀ s v t, X.landingEnd w s v t → ∃ b : Stage, b.generated ∧ Continuous b.W ∧ b.W 0 = 0 ∧
    b.life = X.life - t ∧ ∀ u : ℝ≥0, (u : ℝ≥0∞) < b.life → b.W u = X.W (t + u) - X.W t

/-- **Step 6, with the marks of the stage.** -/
def MergeStepD (k : ℝ) : Prop :=
  ∀ {U O : Window} (S : Set Sample) (θ q t x₀ s' t' : ℝ) (h : Fld U) (w : Word) (X : Stage) (g : HField)
    (d : Receiver) (A C : Passage), Rigid k S → (∀ p ∈ S, Reads k p.1 p.2.2) → StageGood k S w X g → Moves w X →
    Picture k θ h w X g d q A C t x₀ s' t' → x₀ ∉ w.marks → -2 < q → O ≤ U → A.pos s' ∈ points O →
    (∃ D, A.signed C k s' t' d.s.opp D) →
    (∀ V ≤ O, A.clearSide s' d.s.opp V → ∃ R : RecordCap, R.incident V A C s' t' d.s.opp ∧ Lands R A C ∧
      (R.segment C, R.incidentField k C (restrictField V (restrictField O h))) ∈ testOf S (Word.one d.s 0 q)) →
    ∃ r ∈ Ioo t 1, ∃ σ, σ t = t' ∧ Carried d X.path C t r σ

theorem mergeStepD_of {k : ℝ} (h : MergeStepC k) : MergeStepD k :=
  fun S θ q t x₀ s' t' h' w X g d A C a b c _ => h S θ q t x₀ s' t' h' w X g d A C a b c

end IGBlueprint.Lib.N62_8Fin
