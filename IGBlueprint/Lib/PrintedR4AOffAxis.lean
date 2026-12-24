import IGBlueprint.Lib.PrintedR4ACross

/-!
# Totals for a continued singular line which stays off the real line

IG IV, Theorem 1.9, for the data of `PrintedR4A`: on the event that the continued line never returns to
the real line, its crossings with the line from the singularity and with itself are bounded in total,
with the constants of the bounds stretch by stretch (`singular_line_crossings`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

/-- **Totals for a continued line which stays off the real line**, with the constants of the stretch
bounds. -/
theorem singular_total_off_axis {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k α β x θ θ' : ℝ) (z : ℂ) (hk : flowing k) (hα : -chi k < α)
    (hz : 0 < z.im) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hlaw : HasLawOn P h (gffLaw hWin (mirrorMean b α β z)))
    (γ : Ω → Ray)
    (hγ : RaySample (.proper hWin (mirrorMean b α β z)) (.flow k α β) P z θ' h γ)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (hη : SingularLine k α β b x θ z P h η ζ)
    (ξ : Ω → ℝ≥0 → ℂ) (T : Ω → ℝ≥0∞) (hξ : GoesOn k α β b θ z P h η ζ ξ T) :
    let p := Seed.flow k α β
    ∀ᵐ ω ∂P,
      let a := Passage.fromRay (around hWin z) 0 (γ ω) p θ'
      (∀ q : ℝ, 0 < q → ENNReal.ofReal q < T ω → 0 < (ξ ω q.toNNReal).im) →
      ∀ B : Passage, B.I = {q | 0 < q ∧ ENNReal.ofReal q < T ω} →
        (∀ q ∈ B.I, B.pos q = ξ ω q.toNNReal - z) →
        (a.crossPairs B).encard ≤ ((2 + ⌈period k / p.r⌉₊ : ℕ) : ℕ∞) ∧
          B.selfCrossings.encard ≤ (crossingBound k α : ℕ∞) := by
  intro p
  have h1 := singular_line_crossings P k α β x θ θ' z hk hα hz b hb h hlaw γ hγ η ζ hη ξ T hξ
  filter_upwards [h1] with ω h2
  intro a hoff B hI hpos
  have hopen : IsOpen B.I := by
    rw [hI]
    exact isOpen_Ioi.inter ((isOpen_Iio (a := T ω)).preimage ENNReal.continuous_ofReal)
  have hord : B.I.OrdConnected := by
    rw [hI]
    refine ⟨fun s hs t ht q hq => ⟨hs.1.trans_le hq.1, ?_⟩⟩
    exact (ENNReal.ofReal_le_ofReal hq.2).trans_lt ht.2
  have key := h2 B B.I hord Subset.rfl fun q hq => by
    have hq' : 0 < q ∧ ENNReal.ofReal q < T ω := by rw [hI] at hq; exact hq
    exact ⟨hq'.1, hq'.2, hoff q hq'.1 hq'.2, hpos q hq⟩
  have hin : ∀ {c : Passage} {t : ℝ}, c.localArc t → c.I = B.I → t ∈ interior B.I := by
    intro c t ⟨d, hd, hsub, _⟩ hc
    rw [hopen.interior_eq, ← hc]
    exact hsub ⟨by linarith, by linarith⟩
  refine ⟨(encard_le_encard ?_).trans key.1, (encard_le_encard ?_).trans key.2⟩
  · intro q hq
    obtain ⟨e, he, hf⟩ := hq
    exact ⟨⟨e, he, hf⟩, hin he.2.1 rfl⟩
  · intro q hq
    obtain ⟨⟨e, he, hf⟩, hlt⟩ := hq
    exact ⟨⟨⟨e, he, hf⟩, hlt⟩, hin he.1 rfl, hin he.2.1 rfl⟩

end IGBlueprint.PrintedIV
