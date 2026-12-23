import IGBlueprint.Lib.N48_5FinDefs
import IGBlueprint.Lib.N49_2FinPck
import IGBlueprint.Lib.N36_2FinFubSwp

/-!
# Node 48.5: the order of the plain filling at almost every fixed pair (`PairStep`)

Fubini for the order `Sorted` of 49.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N48_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_1Fin (Cts RT)

/-- The pairs with the rule, as a set of triples. -/
def Rst (K : ℝ) : Set ((ℂ × ℂ) × HField) := {p | p.1.1 ∈ H ∧ p.1.2 ∈ H ∧ Cts (RT K p.1.1 p.2) ∧ Rule K p.1.1 p.1.2 p.2}

/-- On the points of the half-plane with continuous paths the set is the rule. -/
theorem mem_Rst {K : ℝ} {v w : ℂ} {g : HField} (hv : v ∈ H) (hw : w ∈ H) (hc : Cts (RT K v g)) : ((v, w), g) ∈ Rst K ↔ Rule K v w g :=
  ⟨fun h => h.2.2.2, fun h => ⟨hv, hw, hc, h⟩⟩

theorem cts_ae (S : N49_2Fin.Steps) {K : ℝ} (hK : narrow K) {v : ℂ} (hv : v ∈ H) : ∀ᵐ g ∂Word.bare.field K, Cts (RT K v g) := by
  filter_upwards [S.fineP K hK v hv] with g hg using ⟨hg.cW, hg.cV⟩

theorem pairStep : PairStep := by
  intro S K hK
  have hm : MeasurableSet (Rst K) := (S.measP K hK).2
  have hc : MeasurableSet {p : ℂ × HField | p.1 ∈ H ∧ Cts (RT K p.1 p.2)} := (S.measP K hK).1
  obtain ⟨hF, hs⟩ := S.sort K hK
  have h1 : MeasurableSet {q : HField × (ℂ × ℂ) | Prior (plainFill K q.1) q.2.2 q.2.1 ↔ (q.2, q.1) ∈ Rst K} :=
    (((hF.1.comp measurable_fst).prodMk measurable_snd) N49_2Fin.meas_prior).iff (measurable_swap hm)
  -- the paths are continuous for almost every field and point
  have h2 : ∀ᵐ g ∂Word.bare.field K, ∀ᵐ v ∂HA, v ∈ H ∧ Cts (RT K v g) := by
    refine (Measure.ae_ae_comm (p := fun v g => v ∈ H ∧ Cts (RT K v g)) hc).1 ?_
    filter_upwards [N36_2Fin.Fub.HA_mem] with v hv
    filter_upwards [cts_ae S hK hv] with g hg using ⟨hv, hg⟩
  have h3 : ∀ᵐ g ∂Word.bare.field K, ∀ᵐ p ∂HA.prod HA, (g, p) ∈ {q : HField × (ℂ × ℂ) | Prior (plainFill K q.1) q.2.2 q.2.1 ↔ (q.2, q.1) ∈ Rst K} := by
    filter_upwards [hs, h2] with g a b
    filter_upwards [a.1, Measure.quasiMeasurePreserving_fst.ae b, N36_2Fin.Fub.HA_mem2] with p c d e
    exact c.trans (mem_Rst e.1 e.2 d.2).symm
  have h4 := (Measure.ae_ae_comm (p := fun g p => (g, p) ∈ {q : HField × (ℂ × ℂ) | Prior (plainFill K q.1) q.2.2 q.2.1 ↔ (q.2, q.1) ∈ Rst K}) h1).1 h3
  filter_upwards [h4, N36_2Fin.Fub.HA_mem2] with p a b
  filter_upwards [a, cts_ae S hK b.1] with g c d
  exact c.trans (mem_Rst b.1 b.2 d)

end IGBlueprint.Lib.N48_5Fin
