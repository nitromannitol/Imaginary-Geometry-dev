import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N27_4_LabelTests
import IGBlueprint.Lib.N27_4_RefCutData
import IGBlueprint.Lib.N27_4_RefSupply
import IGBlueprint.Lib.N27_4_SlotDefs
import IGBlueprint.Lib.N27_4_ThinMixture

/-! The visible law as a mixture over labels (Node 27.4, card 210). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

attribute [local instance] N7_1F.isProb_word

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem RefCut.mixture {k : ℝ} {e : Side} {g : GatePair} (z : RefCut k e g)
    (hk : flowing k) (hg : g.ordered k e) {G : Set HField} {L R : HField → Curve}
    (hc : z.Carrier G L R) {Z : Type} [MeasurableSpace Z]
    {r : HField → Z} (hr : Measurable r) {D : Set HField}
    (hp : 0 < (refWordL k (e.sign * g.height k)).field k D)
    (hl : ∀ᵐ h ∂(refWordL k (e.sign * g.height k)).field k, h ∈ D →
      z.LabelCase G h (condDistrib id r ((refWordL k (e.sign * g.height k)).field k) (r h))) :
    RefSupply k e g := by
  have hδ : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have b : ∀ (n : ℕ) (p : CorridorNestSpec g (1 / ((n : ℝ) + 1))), z.Tests G L R p :=
    fun n p => Classical.choice (z.tests hk hg hc p)
  have hs := fun (n : ℕ) (p : CorridorNestSpec g (1 / ((n : ℝ) + 1))) =>
    z.supply hk hg hc (hδ n) (b n p)
  obtain ⟨n, hn⟩ := thin_mixture (P := (refWordL k (e.sign * g.height k)).field k) hr
    (I := fun n : ℕ => CorridorNestSpec g (1 / ((n : ℝ) + 1))) (Y := fun _ p => Fld p.obsWin)
    (fun _ p => g.steps.law.map (restrictField p.obsWin))
    (fun _ p => refVisible k e g p z.f z.angle) (fun n p => (b n p).E ∩ (b n p).D)
    (fun n p => (hs n p).1.hE) (fun n p => (hs n p).1.hT) hp (by
      filter_upwards [hl] with h hh hD
      obtain ⟨ε, hε, hall⟩ := z.label_tests hk hg hc (hh hD)
      filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (gt_mem_nhds hε)] with n hn p
      exact hall (1 / ((n : ℝ) + 1)) ⟨hδ n, hn⟩ (b n p))
  exact ⟨1 / ((n : ℝ) + 1), hδ n, fun p => ⟨gateSlots k p (b n p).X (b n p).Y, z.u, z.v,
    (b n p).E ∩ (b n p).D, z.f, z.angle, z.lo, z.hi, (hs n p).1, hn p, (b n p).gate, (hs n p).2⟩⟩

end IGBlueprint.Lib.N27_4
