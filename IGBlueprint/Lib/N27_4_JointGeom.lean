import IGBlueprint.Lib.N27_4_LinkFacts
import IGBlueprint.Lib.N27_4_JointData
import IGBlueprint.Lib.N27_4_PastedPaths

/-! The joint chart gives the reference geometry (Node 27.4, card 152). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem joint_geom {k : ℝ} {g : GatePair} {e : Side} (hk : flowing k) (hg : g.ordered k e)
    (u v : ℚ) {G : Set HField} (hG : MeasurableSet G) :
    let d := e.sign * g.height k
    let x := e.select g.y g.x
    let y := e.select g.x g.y
    let a := fun h => N62_4.uniformStageGraph ((k, refWordL k d), h)
    let b := fun h => N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d))
    let s := (u : ℝ).toNNReal
    let t := (v : ℝ).toNNReal
    (∀ h ∈ G, InnerStage (a h) ∧ InnerStage (b h) ∧ ActiveCapSep (a h) (b h) u v ∧
      jointLo (a h) (b h) s t < jointHi (a h) (b h) s t) →
    RefGeom k e g u v G (fun h => jointF x y (a h) (b h) s t)
      (fun h => jointAngle x y (a h) (b h) s t)
      (fun h => jointLo (a h) (b h) s t) (fun h => jointHi (a h) (b h) s t) := by
  intro d x y a b s t hgood
  have hxy : x < y := ordered_select hg
  unfold RefGeom
  filter_upwards [ae_restrict_mem hG, ae_restrict_of_ae (pasted_paths hk hg.2.2)] with h hh hp
  obtain ⟨ha, hb, hs, hlt⟩ := hgood h hh
  obtain ⟨hga, hWa, h0a, hla, hsa, hha, hia⟩ := id ha
  obtain ⟨hgb, hWb, h0b, hlb, hsb, hhb, hib⟩ := id hb
  have hB : IsHPHull (fillH (jointSet (a h) (b h) s t)) :=
    (jointSet_data (Ω := Unit) (a := fun _ => a h) (b := fun _ => b h) measurable_const
      measurable_const (fun _ => ha) (fun _ => hb) s t).2.2.2 ()
  have hc : 0 < jointScale x y (a h) (b h) s t := div_pos (sub_pos.2 hlt) (sub_pos.2 hxy)
  obtain ⟨j1, j2, j3, j4⟩ := joint_map_spec hB hc
    (jointLo (a h) (b h) s t - jointScale x y (a h) (b h) s t * x)
  exact ⟨hs, hB, hlt, j1, j2, j3, j4, fun _ _ => rfl, hga, hWa, h0a, hla, hsa, hha, hia,
    hgb, hWb, h0b, hlb, hsb, hhb, hib, hp.1, hp.2⟩

end IGBlueprint.Lib.N27_4
