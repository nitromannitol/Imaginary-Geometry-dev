import IGBlueprint.Lib.N34_4LandingLate
import IGBlueprint.Lib.N34_4LateGeom
import IGBlueprint.Lib.N34_4RecordOfCap
import IGBlueprint.Lib.N34_4AtlasDefs
import IGBlueprint.Lib.N27_4_Actual
import IGBlueprint.Lib.N27_4GateReady
import IGBlueprint.Lib.N27_3_OrientPrefix

/-! The chart statement of node 34.4 for the fixed policy: `covers_all44`. The almost sure facts
about the two gate lines are `site44`; the charts come from the geometry at a late contact
(`landing_late44`) and from `accum_of_late44`, the record cap from `record_of_cap44`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4
open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N27_3 IGBlueprint.Lib.N27_4

/-- Every late contact lands in a cap. -/
theorem landing_late44 {k d : ℝ} {e : Side} {a b : Passage} (hS : Site44 k e a b d) :
    LandingLate44 k e a b d :=
  landing_late44_of late_geom44 hS

/-- Almost surely the two gate lines have the properties used at a contact. -/
theorem site44 {k : ℝ} (hk : flowing k) (g : GatePair) (e : Side) (hg : g.ordered k e) :
    ∀ᵐ h ∂g.steps.law, Site44 k e (g.first k h) (g.second k h) (g.height k) := by
  have hA := ae_steps_line_simple (g := g) (x := g.x) (θ := g.α) hk hg.1.1 hg.1.2.2.1
  have hB := ae_steps_line_simple (g := g) (x := g.y) (θ := g.β) hk hg.1.1 hg.1.2.2.2
  have hO := (n27_4_actual k e g hk hg).2 (fun _ => ∅) (fun _ => isClosed_empty)
  obtain ⟨W⟩ := exists_corridorWitness_of_supply hk hg (reference_supply hk hg)
    (clear_supply hk hg)
  haveI := W.hι
  haveI := W.hκ
  have hvalid : ∀ᵐ h ∂g.steps.law, ∀ i j, h ∈ W.E i ∩ W.B i j →
      (W.R i j h).valid e (g.first k h) (g.second k h) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    exact (ae_restrict_iff' ((W.hE_meas i).inter (W.hB_meas i j))).1 (W.hB_obs i j).2.2
  have hcov : ∀ᵐ h ∂g.steps.law, ∀ i, h ∈ W.E i →
      ∀ p ∈ (g.first k h).gateContacts (g.second k h), W.inCorr i h p →
        ∃ j, h ∈ W.B i j ∧ (W.R i j h).covers (g.first k h) (g.second k h) p.1 p.2 := by
    rw [ae_all_iff]
    intro i
    exact (ae_restrict_iff' (W.hE_meas i)).1 (W.hB_cov i)
  filter_upwards [hA, hB, hO, W.hcover_one, hvalid, hcov] with h ha hb ho h1 h2 h3
  obtain ⟨hAc, hAi, -, hAl, -, -⟩ := regular_passage (k := k) (θ := g.α) (x := g.x) ha
  obtain ⟨hBc, hBi, -, hBl, -, -⟩ := regular_passage (k := k) (θ := g.β) (x := g.y) hb
  refine ⟨hAc, hBc, hAi, hBi, hAl, hBl, ?_, ho⟩
  intro q hq
  obtain ⟨i, hE, hc⟩ := h1 q hq
  obtain ⟨j, hj, hcv⟩ := h3 i hE q hq hc
  exact ⟨W.R i j h, h2 i j ⟨hE, hj⟩, hcv⟩

/-- Almost surely the fixed policy covers every contact in every gate chart. -/
theorem covers_all44 {k : ℝ} (hk : flowing k) (g : GatePair) (hg : g.valid k) :
    ∀ᵐ h ∂g.steps.law, ∀ C : GateChart, h ∈ covers44 k policy44 g C := by
  have hside : ∀ e : Side, ∀ᵐ h ∂g.steps.law, g.ordered k e →
      Site44 k e (g.first k h) (g.second k h) (g.height k) := by
    intro e
    by_cases he : g.ordered k e
    · filter_upwards [site44 hk g e he] with h hh _
      exact hh
    · exact Eventually.of_forall fun h h' => absurd h' he
  filter_upwards [hside Side.left, hside Side.right] with h hl hr' C
  intro O hC e he
  have hS : Site44 k e (g.first k h) (g.second k h) (g.height k) := by
    cases e
    · exact hl he
    · exact hr' he
  intro a b s t hq hs u hu v hv hau hbv r hr
  have late : LandingLate44 k e a b (g.height k) := landing_late44 hS
  obtain ⟨s₀, t₁, f, hf⟩ : ∃ (s₀ t₁ : ℝ) (f : ℂ → ℂ), Cap44 C e a b s t u v r s₀ t₁ f := by
    by_cases hiso : Isolated44 a b u t
    · obtain ⟨δ, hδ, h'⟩ := late C O hC s t hq hs u v r hu hv hau hbv hr
      obtain ⟨f, hf⟩ := h' s t hq ⟨by linarith, le_rfl⟩ le_rfl hiso
      exact ⟨s, t, f, hf⟩
    · exact accum_of_late44 hS late C O hC hq hs hu hv hau hbv hr
  exact record_of_cap44 hS C O hC hq hu hv hau hbv hf

end IGBlueprint.Lib.N34_4
