import IGBlueprint.Lib.N20_0GapShifts
import IGBlueprint.Lib.N21_1PairRawPrefix

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint QuantumZipper.RS

/-- The local gap equations up to an exit and the canonical continuation
after that exit join to a full integrated gap solution on the same
Brownian clock. Endpoint occupation and reciprocal integrability also
join across the exit. -/
theorem gapEq_append_prefix {q ρ μ : ℝ} {B X : Angle} (hX : Continuous X) (hB0 : B 0=0)
    (h₀ : X 0∈Icc 0 (2*π)) {s : ℝ≥0}
    (hpre : ∀ t ≤ s,X t∈Icc 0 (2*π) ∧ noCollisionTime X t ∧
      X t=X 0+Real.sqrt q*(B t-B 0)-q*μ*t+(ρ+2)/2*cotInt X t)
    (hpost : GapEq q ρ μ (fun u=>B (s+u)-B s) (fun u=>X (s+u))) :
    GapEq q ρ μ B X := by
  have hn (t : ℝ≥0) : noCollisionTime X t := by
    by_cases ht : t ≤ s
    · exact (hpre t ht).2.1
    · have he : s+(t-s)=t := add_tsub_cancel_of_le (le_of_not_ge ht)
      have h := N21_1Pair.noCollisionTime_append (hpre s le_rfl).2.1
        (hpost.2.2 (t-s)).2.1
      rwa [he] at h
  have hi (t : ℝ≥0) := GapContraction.intervalIntegrable_cot hX (hn t)
  refine ⟨hX,h₀,fun t=>⟨?_,hn t,?_⟩⟩
  · by_cases ht : t ≤ s
    · exact (hpre t ht).1
    · have he := add_tsub_cancel_of_le (le_of_not_ge ht)
      simpa only [he] using (hpost.2.2 (t-s)).1
  · by_cases ht : t ≤ s
    · simpa only [hB0,sub_zero] using (hpre t ht).2.2
    · have hst := le_of_not_ge ht
      have he := add_tsub_cancel_of_le hst
      have hsplit : cotInt X t=cotInt X s+cotInt (fun u=>X (s+u)) (t-s) := by
        have h := ChartRad.cotInt_split (r:=((t-s:ℝ≥0):ℝ)) hi s (t-s).2
        simpa only [Real.toNNReal_coe,he,cotInt] using h
      have h := (hpost.2.2 (t-s)).2.2
      simp only [he,add_zero,sub_zero] at h
      rw [NNReal.coe_sub hst] at h
      rw [hsplit]
      have hp := (hpre s le_rfl).2.2
      rw [h,hp,hB0]
      ring

end IGBlueprint.Lib.N22_1
