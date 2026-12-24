import IGBlueprint.Lib.N72_8FinOryTrn
import IGBlueprint.Lib.N43_3FinVerB
import IGBlueprint.Lib.N42_4FinChd

/-!
# Node 72.8, `ChartRay`: a constant of the field goes into the angle of a ray

`ray_height`: the ray of the angle `θ` in the field `h + c` is the ray of the angle `θ + c/χ` in the field `h`. (Pattern of `Ory.ray_turn`.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Wry

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_1Fin (half_greenian)
open IGBlueprint.Lib.N43_2Fin (version)
open IGBlueprint.Lib.N43_3Fin (valid_height mean_height maximal_congr)

variable {k : ℝ} {b : Steps} {z : ℂ}

/-- **A constant of the field goes into the angle of the ray.** -/
theorem ray_height (hk : flowing k) (hb : b.valid) (hz : z ∈ H) (θ θ' : ℝ) :
    ∀ᵐ h ∂b.law, halfRay k θ (b.withHeight ((θ' - θ) * chi k)) z (shift h ((θ' - θ) * chi k)) = halfRay k θ' b z h := by
  set c : ℝ := (θ' - θ) * chi k with hc
  set p : Seed := .flow k 0 0 with hp
  have hb' := valid_height hb c
  have ht : (hWin : Window) ≠ ⊤ := half_greenian.2.1
  have a1 := (version (θ := θ') hk hb hz).2.2.2
  have a2 := (version (θ := θ) hk hb' hz).2.2.2
  dsimp only at a1 a2
  rw [ite_eq_right (show ¬ (Background.proper hWin b.mean).U = ⊤ from ht)] at a1
  rw [ite_eq_right (show ¬ (Background.proper hWin (b.withHeight c).mean).U = ⊤ from ht)] at a2
  have hz' : z ∈ points hWin := N7_3Fin.points_hWin ▸ hz
  have hg : p.good := PlaneTurn.flow_good hk
  have hσ : θ * p.σ + c = θ' * p.σ := by show θ * chi k + (θ' - θ) * chi k = θ' * chi k; ring
  have hW : properData (around hWin z) fun w => b.mean (w + z) + θ' * p.σ :=
    N30_2Around.properData_around _ half_greenian.1 ht half_greenian.2.2.1 (N25_6Fin.mean_spec hb).1 hz'
  have hcap : N72_0FinSrc.Cps (around hWin z) := Ory.cps_half (z := z) (by rw [N25_6Fin.points_around ht, N7_3Fin.points_hWin])
  have e : maximal p (around hWin z) (fun w => (b.withHeight c).mean (w + z) + θ * p.σ) = maximal p (around hWin z) fun w => b.mean (w + z) + θ' * p.σ :=
    maximal_congr fun w hw => by
      rw [mean_height hb c (N25_1Fin.mem_around.1 hw), ← hσ]; ring
  have hF : ∃ F, PlaneVersion p F := (N28_4Fin.graph28_3 N29_12Fin.frozen27_5 N28_2Proof.n28_2 hk).2.1
  obtain ⟨G, hG⟩ := N72_1Fin.known_ae hg hF hW hcap
  have a1' : b.law.map _ = maximal p (around hWin z) (fun w => b.mean (w + z) + θ' * p.σ) := a1.2
  have a2' : (b.withHeight c).law.map _ = maximal p (around hWin z) (fun w => (b.withHeight c).mean (w + z) + θ * p.σ) := a2.2
  rw [e] at a2'
  have b1 := hG
  have b2 := hG
  rw [← a1'] at b1
  rw [← a2'] at b2
  have b3 := ae_of_ae_map a2.1 b2
  have a2m : (b.withHeight c).law = b.law.map (fun g => shift g c) := (N42_4Fin.law_height hb c).symm
  rw [a2m] at b3
  filter_upwards [ae_of_ae_map a1.1 b1, ae_of_ae_map (N25_2.measurable_add_fld _).aemeasurable b3] with h h1 h2
  dsimp only [id] at h1 h2
  rw [h1]
  refine Eq.trans h2 (congrArg G ?_)
  show moveField (around hWin z) z (θ * p.σ) (shift h c) = _
  rw [N29_8Prop.moveField_shift N28_2Fin.around_maps, hσ]; rfl

end IGBlueprint.Lib.N72_8Fin.Wry
