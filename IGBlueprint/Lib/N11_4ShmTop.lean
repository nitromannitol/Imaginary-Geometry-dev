import IGBlueprint.Lib.N11_4ShmOff
import IGBlueprint.Lib.N11_4ShmSof

/-! # Node 11.4: `KeepStep`

`keepStep`: **the path of a walk of `Mid` up to the next start of a stroke is `Far`**: it ends off the windows (`stop_fin`), it is `Sofar` (`sofar_pre`), and it keeps off the core
of the other end (`off_box`, `off_flat`, `off_twin`). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Shb (KeepStep)

/-- **`KeepStep` holds.** -/
theorem keepStep (i : Bool) (k : ℝ) (p : Profile) : KeepStep i k p := by
  intro n B _ _ _
  refine Eventually.of_forall fun L A _ J₀ J₁ _ _ s => ⟨(), 0, fun C D D₀ D₁ => ?_⟩
  intro Φ S x y w φ P
  filter_upwards [spot_fair S P] with c F M m r₀ r₁ hm hf h0 T hV H
  obtain ⟨r1, hw, h1⟩ := stop_fin S P h0 T hV H
  rw [← hf] at h1
  refine ⟨h1, sofar_pre S.geo M hm fun h => h1 (Or.inl h), ?_⟩
  have h2 := fun h => h1 (Or.inr h)
  by_cases hb : Boxed Φ.i Φ.b Φ.u
  · exact off_box S hb M hm h2
  · rcases N11_4Sdj.states Φ.i Φ.b Φ.u with h | h | h
    · exact absurd h hb
    · exact off_flat S h hb M hm h2
    · exact off_twin S P F h hb M hm r1 hw hf hV

end IGBlueprint.Lib.N11_4Shm

end
