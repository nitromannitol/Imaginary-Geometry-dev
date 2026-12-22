import IGBlueprint.S27OrderData
import IGBlueprint.Lib.N27_4Assembly
import IGBlueprint.Lib.N27_4LocalRef
import IGBlueprint.Lib.N27_4CaptureAgree
import IGBlueprint.Lib.N27_4RefTransfer

/-!
# Node 27.4: the corridor witness and the node, from the reference data and the clear-cap facts
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

theorem exists_corridorWitness_of_supply {k : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e) (href : RefSupply k e g) (hclear : ClearSupply k e g) :
    Nonempty (CorridorWitness k e g) := by
  obtain ⟨δ_eff, hδ_eff, hdata⟩ := corridor_data_of_supply hk hg href hclear
  choose κ hκ B R hB_m hB_obs hB_cov hord using hdata
  have hcov := ae_corridorNestSpec_covers hk hg hδ_eff
  refine ⟨⟨CorridorNestSpec g δ_eff, fun _ => univ, fun _ => MeasurableSet.univ,
    fun p h q => p.captures (g.first k h) (g.second k h) q, ?_, ?_,
    κ, B, R, hB_m, ?_, ?_, ?_⟩⟩
  · filter_upwards [hcov.1] with h hh q hq
    obtain ⟨p, hp⟩ := hh q hq
    exact ⟨p, trivial, hp⟩
  · filter_upwards [hcov.2] with h hh q₁ hq₁ q₂ hq₂
    obtain ⟨p, hp1, hp2⟩ := hh q₁ hq₁ q₂ hq₂
    exact ⟨p, trivial, hp1, hp2⟩
  · intro p j
    simpa only [univ_inter] using hB_obs p j
  · intro p
    simpa only [Measure.restrict_univ] using hB_cov p
  · intro K hK p
    simpa only [Measure.restrict_univ] using hord p K hK

/-- Node 27.4 follows from the reference data and from the null test, validity and coverage of the
clear caps. -/
theorem n27_4_of_supply (k : ℝ) (e : Side) (g : GatePair) (hk : flowing k)
    (hg : g.ordered k e) (href : RefSupply k e g) (hclear : ClearSupply k e g) :
    g.sideGraph k e ∧
    ∀ K : ℕ → Set ℂ, (∀ i, IsClosed (K i)) →
      ∀ᵐ h ∂g.steps.law, (g.first k h).gateOrder (g.second k h) k e (g.height k) K := by
  obtain ⟨W⟩ := exists_corridorWitness_of_supply hk hg href hclear
  exact n27_4_of_corridorWitness hk hg
    (recovers_localReference e hk
      (by linarith [div_pos hg.2.2 (N4_3.lam_pos hk.1)])) W

end IGBlueprint.Lib.N27_4
