import IGBlueprint.Lib.N3_2ActualFree
import IGBlueprint.Lib.N3_2ActualField
import IGBlueprint.Lib.N3_2Join

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE InteractingSLE.Supp9B

/-- The actual adjacent pair satisfies the right-paste geometry almost surely.
The free side is guaranteed by both exact chordal marginals. -/
theorem ae_actual_right_pasted {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k a b : ℝ}
    (hk : flowing k) (ha : -2<a) (hb : -2<b)
    {ηL ηR : Ω→ℝ≥0→ℂ} {ζL ζR : Ω→ℝ≥0∞}
    (hTop : ∀ᵐ ω ∂P,ζL ω=⊤ ∧ ζR ω=⊤)
    (hProper : ∀ᵐ ω ∂P,IsProperCurve (ηL ω) ∧ ηL ω 0=0 ∧ IsProperCurve (ηR ω) ∧ ηR ω 0=0)
    (hOrd : ∀ᵐ ω ∂P,∀ u t : ℝ≥0,HasOrderedProperCompletions (ηR ω) u (ηL ω) t)
    (hL : HasLawOn P (fun ω=>completedTrace (ηL ω) (ζL ω)) (adjLaw k a (b+2)))
    (hR : HasLawOn P (fun ω=>completedTrace (ηR ω) (ζR ω)) (adjLaw k (a+b+2) 0)) :
    ∀ᵐ ω ∂P,Pasted (completedTrace (ηL ω) (ζL ω)) (completedTrace (ηR ω) (ζR ω)) .right := by
  have ho : ordinary k := ⟨hk.1,hk.2.le⟩
  have hLf := free_adj ho ha (show 0≤b+2 by linarith)
  have hRf := free_adj ho (show -2<a+b+2 by linarith) (show 0≤(0:ℝ) by norm_num)
  rw [←hL.2] at hLf
  rw [←hR.2] at hRf
  filter_upwards [hTop,hProper,hOrd,ae_of_ae_map hL.1 hLf,ae_of_ae_map hR.1 hRf] with ω hTop hP hO hLf hRf
  obtain ⟨hPL,hL0,hPR,hR0⟩ := hP
  rw [hTop.1] at hLf ⊢
  rw [hTop.2] at hRf ⊢
  exact actual_free_right_pasted hPL hPR hL0 hR0 (complete_order_of_prefixes hPL hPR hL0 hR0 hO).2
    hLf.2.2 hRf.2.2 hLf.spec.1 (positive_side hLf.spec)

end IGBlueprint.Lib.N3_2
