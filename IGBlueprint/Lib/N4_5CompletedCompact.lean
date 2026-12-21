import IGBlueprint.Lib.N4_5KernelUnion
import IGBlueprint.Lib.N4_5CompletedMean

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal BigOperators

namespace IGBlueprint.Lib.N4_5CompletedCompact

open IGBlueprint IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5ZR IGBlueprint.Lib.N4_5ZQ
open IGBlueprint.Lib.N4_5ZS IGBlueprint.Lib.N4_5KernelMean

local notation "BallCode" => ℚ × ℚ × ℚ

/-- A countable family of connected compact sets suffices for the mean identity of a fixed
test in every good pocket. -/
theorem mean_of_compacts_good {k : ℝ} {w : Word} [IsFiniteMeasure (paired k w)]
    (G : Curve → Stage) (Φ : HTest)
    (h : ∀ s : Finset BallCode, tsupport Φ ⊆ Kc s → Kc s ⊆ H → IsPreconnected (Kc s) →
      (Kc s).Nonempty → ∀ᵐ c ∂(paired k w).map Prod.fst, ∀ p : Pocket, p.ofChord c → N4_5ZF.Good (G c) p →
        Kc s ⊆ points p.dom → ∀ m : ℂ → ℝ, PointMean k w p m → kernelMean k w Φ c = ∫ z, m z * Φ z) :
    ∀ᵐ c ∂(paired k w).map Prod.fst, ∀ p : Pocket, p.ofChord c → N4_5ZF.Good (G c) p → tsupport Φ ⊆ points p.dom →
      ∀ m : ℂ → ℝ, PointMean k w p m → kernelMean k w Φ c = ∫ z, m z * Φ z := by
  have hall : ∀ s : Finset BallCode, ∀ᵐ c ∂(paired k w).map Prod.fst, tsupport Φ ⊆ Kc s →
      Kc s ⊆ H → IsPreconnected (Kc s) → (Kc s).Nonempty →
      ∀ p : Pocket, p.ofChord c → N4_5ZF.Good (G c) p → Kc s ⊆ points p.dom →
        ∀ m : ℂ → ℝ, PointMean k w p m → kernelMean k w Φ c = ∫ z, m z * Φ z := fun s => by
    by_cases hs : tsupport Φ ⊆ Kc s ∧ Kc s ⊆ H ∧ IsPreconnected (Kc s) ∧ (Kc s).Nonempty
    · filter_upwards [h s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2] with c hc _ _ _ _ using hc
    · exact ae_of_all _ fun c h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hs
  filter_upwards [ae_all_iff.2 hall] with c hc p hp hgood hΦ m hm
  obtain ⟨z, hz, e⟩ := hp.2.2.2.1
  have hpo : IsOpen (points p.dom) := p.dom.isOpen
  have hpc : IsPreconnected (points p.dom) := e ▸ isPreconnected_connectedComponentIn
  have hzp : z ∈ points p.dom := e ▸ mem_connectedComponentIn hz
  have hpH : points p.dom ⊆ H := e ▸ (connectedComponentIn_subset _ _).trans sdiff_subset
  obtain ⟨s, hKs, hsp, hsc, hzs⟩ := exists_Kc hpo hpc hzp Φ.hasCompactSupport hΦ
  exact hc s hKs (hsp.trans hpH) hsc ⟨z, hzs⟩ p hp hgood hsp m hm

end IGBlueprint.Lib.N4_5CompletedCompact

#print axioms IGBlueprint.Lib.N4_5CompletedCompact.mean_of_compacts_good
