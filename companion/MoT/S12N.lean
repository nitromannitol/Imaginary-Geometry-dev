import IGBlueprint.Lib.N14_2Slit
import IGBlueprint.Lib.N60_3FinWor
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.S76WeldingData
import MoT.S12NB
import MoT.S12ND

/-!
# 12.N: null sets (text `16-inverse.tex` 135 to 146)

Clause 3 (`area_null`,
`edge_null`, part B) uses the mean formula and the absence of atoms (3.A5), and 3.A1b through 3.A2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S12N

open MoT.Anc

/-- **12.N.** 1. A given interior point, and a given real point other than `0`, is almost surely not on the chord. 2. The chord in each bead
of a chain with any law has no area, and its contacts no length. 3. A fixed null set has no area, and no length on a free edge, for almost
every field which is locally a GFF plus a continuous function. -/
theorem null_sets : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2),
    (∀ l r : ℝ, -2 < l → -2 < r →
      (∀ z ∈ H, ∀ᵐ c ∂adjLaw (γ ^ 2) l r, z ∉ c.finiteTrace) ∧ ∀ x : ℝ, x ≠ 0 → ∀ᵐ c ∂adjLaw (γ ^ 2) l r, x ∉ c.realTrace) ∧
    (∀ l r : ℝ, -2 < l → -2 < r → ∀ (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ],
      ∀ᵐ q ∂decorate ρ (oneCurve (adjLaw (γ ^ 2) l r)), ∀ i l' h c, q i = Option.some (l', h, c) →
        qArea γ h (c 0).finiteTrace = 0 ∧ qLen γ h (c 0).realTrace = 0) ∧
    (∀ (U : Window) (μ : Measure (Fld U)), LocGFF U μ → ∀ N : Set ℂ, volume N = 0 → ∀ᵐ h ∂μ, qArea γ h N = 0) ∧
    ∀ (J : Set ℝ) (μ : Measure HField), FlatEdge hWin J → LocGFFEdge hWin J μ → ∀ N : Set ℝ, volume N = 0 →
      ∀ᵐ h ∂μ, qLenOn γ J h N = 0 := by
  intro γ hγ
  have hk : flowing (γ ^ 2) := ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩
  refine ⟨fun l r hl hr => miss hk hl hr, fun l r hl hr ρ _ => chain_null γ hk hl hr ρ, fun U μ hμ N hN => area_null hγ hμ hN,
    fun J μ hJ hμ N hN => ?_⟩
  filter_upwards [edge_null hγ hJ hμ hN] with h hh
  rwa [edgeLen_half] at hh

end MoT.S12N
