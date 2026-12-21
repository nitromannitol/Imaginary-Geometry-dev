import IGBlueprint.Lib.N6_3MergeTrace
import IGBlueprint.Lib.N6_3MergeLine

/-!
# Node 6.3: after a contact the second boundary line runs inside the first

IG.tex 2401-2403. Two boundary lines `A` (root `u`) and `B` (root `v`) of one field at one angle.
Almost surely: if `A` ends at the target and both completed curves are simple, then whenever `B`
reaches a finite point `A.run rA` of `A` at run time `sB`, away from its start, every point of
`B` lies on `B` up to `sB`, on `A` from `rA` on, or is `pole`. The line `B` may be killed.

This is the actual merger theorem of IG I (`N5_2.ae_agree`, agreement after every contact)
read through `N6_3MergeTrace.trace_after_merge`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_3MergeAfter
open IGBlueprint IGBlueprint.Lib

variable {Ω : Type} [MeasurableSpace Ω]

/-- **After a contact the second boundary line runs inside the first.** -/
theorem ae_trace_after_merge {P : Measure Ω} [IsProbabilityMeasure P] {k u v θ : ℝ}
    (hk : flowing k) {b : Steps} (hb : b.valid) {h : Ω → HField}
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    {A B : Ω → Curve} (hA : BoundaryLine k b u θ P h A) (hB : BoundaryLine k b v θ P h B) :
    ∀ᵐ ω ∂P, (A ω).finish = pole → (A ω).Simple → (B ω).Simple →
      ∀ sB rA : ℝ, sB ∈ unitInterval → rA ∈ unitInterval → (B ω).run sB = (A ω).run rA →
        (B ω).run sB ≠ pole → (B ω).run sB ≠ (B ω).run 0 →
        (B ω).trace ⊆ (B ω).run '' Icc 0 sB ∪ (A ω).run '' Icc rA 1 ∪ {pole} := by
  obtain ⟨-, η₁, ζ₁, h₁, eA⟩ := hA
  obtain ⟨-, η₂, ζ₂, h₂, eB⟩ := hB
  filter_upwards [eA, eB, N5_2.ae_agree hk hb hh h₁ h₂, N5_2.ae_continuousOn h₁,
    N5_2.ae_continuousOn h₂, N5_2.ae_transient hk.1 (N5_2.word_ordered b k u θ) h₁,
    N5_2.ae_transient hk.1 (N5_2.word_ordered b k v θ) h₂] with
    ω hAω hBω hag c1 c2 t1 t2 hfA hAs hBs sB rA hsB hrA hz hzf hz0
  have hr₁ : N5_2.Regular (η₁ ω) (ζ₁ ω) := ⟨c1, t1⟩
  have hr₂ : N5_2.Regular (η₂ ω) (ζ₂ ω) := ⟨c2, t2⟩
  rw [hAω] at hfA hAs hz ⊢
  rw [hBω] at hBs hz hzf hz0 ⊢
  have hz₁ := N6_3MergeLine.top_of_finish hr₁ hfA
  rw [hz₁] at hr₁ hAs hz hag ⊢
  exact N6_3MergeTrace.trace_after_merge hr₁ hr₂ hAs hBs
    (fun s t ht hst => hag s t le_top ht hst) hsB hrA hz hzf hz0

end IGBlueprint.Lib.N6_3MergeAfter
