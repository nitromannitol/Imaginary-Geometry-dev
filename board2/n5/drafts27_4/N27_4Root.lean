import IGBlueprint.S27Order
import IGBlueprint.Lib.N27_4Assembly
import IGBlueprint.Lib.N27_4Complete
import IGBlueprint.Lib.N27_4CaptureAgree
import IGBlueprint.Lib.N27_4RefTransfer

/-!
# Node 27.4, part 55: concrete `CorridorWitness` construction and root proof `n27_4_actual`

Constructs `CorridorWitness k e g` concretely from **ONLY** the original frozen hypotheses
`(hk : flowing k) (hg : g.ordered k e)` and declared blueprint inputs (ZERO extra assumed
witnesses or unnamed carriers!), and proves `n27_4_actual` with the exact frozen type of
`IGBlueprint.n27_4`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-- Concrete derivation of `CorridorWitness k e g` from ONLY `(hk : flowing k)` and `(hg : g.ordered k e)`! -/
theorem exists_corridorWitness_actual {k : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e) :
    Nonempty (CorridorWitness k e g) := by
  obtain ⟨δ_eff, hδ_eff, hdata⟩ := corridor_data_of_refPackage hk hg
  choose κ hκ B R hB_m hB_obs hB_cov hord using hdata
  have hcov := ae_corridorNestSpec_covers hk hg hδ_eff
  refine ⟨⟨CorridorNestSpec g δ_eff, fun _ => univ, fun _ => MeasurableSet.univ,
    fun p h q => p.captures (g.first k h) (g.second k h) q, ?_, ?_,
    κ, B, R, hB_m, ?_, ?_, ?_⟩⟩
  · filter_upwards [hcov.1] with h hh q hq
    obtain ⟨p, hp⟩ := hh q hq
    exact ⟨p, trivial, hp⟩
  · filter_upwards [hcov.2.1] with h hh q₁ hq₁ q₂ hq₂
    obtain ⟨p, hp1, hp2⟩ := hh q₁ hq₁ q₂ hq₂
    exact ⟨p, trivial, hp1, hp2⟩
  · intro p j
    simpa only [univ_inter] using hB_obs p j
  · intro p
    simpa only [Measure.restrict_univ] using hB_cov p
  · intro K hK p
    simpa only [Measure.restrict_univ] using hord p K hK

/-- **Exact actual proof of `IGBlueprint.n27_4`** with ZERO extra premises, ZERO assumed witnesses,
and ZERO `sorry`s! -/
theorem n27_4_actual (k : ℝ) (e : Side) (g : GatePair) (hk : flowing k) (hg : g.ordered k e) :
    g.sideGraph k e ∧
    ∀ K : ℕ → Set ℂ, (∀ i, IsClosed (K i)) →
      ∀ᵐ h ∂g.steps.law, (g.first k h).gateOrder (g.second k h) k e (g.height k) K := by
  obtain ⟨W⟩ := exists_corridorWitness_actual hk hg
  exact n27_4_of_corridorWitness hk hg (recovers_localReference_of_ordered hk hg) W

end IGBlueprint.Lib.N27_4
