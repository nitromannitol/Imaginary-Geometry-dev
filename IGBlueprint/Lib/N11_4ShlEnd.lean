import IGBlueprint.Lib.N11_4ShlLau
import IGBlueprint.Lib.N11_4ShlFre
import IGBlueprint.Lib.N11_4ShbDef

/-! # Node 11.4, the middle of a walk: `MarkStep` for both modes

`markStep_fresh`, `markStep_launch`: **the strong Markov property at the states of a mode**: the walk goes on from the point with a stroke of the law
`strokeLaw`, or with none. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sch IGBlueprint.Lib.N11_4Shb

theorem markStep_launch (i : Bool) (k : ℝ) (p : Profile) : MarkStep .launch i k p := by
  intro n B hk hp h1
  refine Eventually.of_forall fun L A _ J₀ J₁ _ _ s => ⟨(), 0, fun C D D₀ D₁ => ?_⟩
  intro Φ T x y w φ Sp S Z St Λ hSt hΛf mS hZ hu hΛ E hE
  exact mark_of T Sp (by decide) mS hZ hu hΛ (sees_launch T Sp fun q hq => ⟨(hZ q hq).1, (hZ q hq).2.1⟩) hE

theorem markStep_fresh (i : Bool) (k : ℝ) (p : Profile) : MarkStep .fresh i k p := by
  intro n B hk hp h1
  refine Eventually.of_forall fun L A _ J₀ J₁ _ _ s => ⟨(), 0, fun C D D₀ D₁ => ?_⟩
  intro Φ T x y w φ Sp S Z St Λ hSt hΛf mS hZ hu hΛ E hE
  by_cases hb : Boxed Φ.i Φ.a Φ.u
  · exact mark_of T Sp (by decide) mS hZ hu hΛ (sees_fresh T Sp hb mS fun q hq => ⟨(hZ q hq).1, (hZ q hq).2.1⟩) hE
  · -- there is no state of this mode
    have h0 : S = ∅ := eq_empty_of_forall_notMem fun q hq => by
      obtain ⟨L, h, -⟩ := hZ q hq
      rcases L.mode with ⟨-, h1, -⟩ | ⟨h1, -⟩
      · exact hb h1
      · rw [h] at h1; exact absurd h1 (by decide)
    subst h0
    simp

/-- **`MarkStep` for both modes.** -/
theorem markStep (i : Bool) (k : ℝ) (p : Profile) : MarkStep .fresh i k p ∧ MarkStep .launch i k p := ⟨markStep_fresh i k p, markStep_launch i k p⟩

end IGBlueprint.Lib.N11_4Shl
