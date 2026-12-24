import IGBlueprint.Lib.N11_4LabelRoom
import IGBlueprint.Lib.N11_4ArcMiss

/-!
# A crossing of the box which goes far (11.4)

`FarArc J κ`: the compact set of crossings of the box of `J` has a member which starts on the side `v` of the box and ends beyond the
level `-20 L`.  Every `Arc` of the middle comparison gives one, its central part (`farArc_of_arc`), so without it there is nothing to record.
The statements of the gates of 11.4 ask it of the first junction: with the set of crossings empty, or holding only curves which stay near the tip,
the other pieces of the box may pass between the tip and the far crossings, and there is no gate of bounded size.
-/

set_option autoImplicit false

noncomputable section

open Set

namespace IGBlueprint.Lib.N11_4
open IGBlueprint IGBlueprint.Lib

namespace Junction

/-- Some crossing in the compact set of the box starts on `v` and goes beyond `-20 L`. -/
def FarArc (J : Junction) (κ : Shape) : Prop :=
  ∃ c ∈ (J.box κ).K, c.start ∈ (J.box κ).F.box.v ∧ c.finish ∉ J.e.near (-(20 * J.L))

end Junction

open IGBlueprint.Lib.N11_4F

/-- An arc gives a crossing which goes far. -/
theorem farArc_of_arc {J₀ J₁ : Junction} {κ : Shape} {x : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (hJ : J₀.OK) (hκ : J₀.allows κ) (hx : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) {m : Curve} (hm : x.Arc J₀ J₁ κ m) : J₀.FarArc κ := by
  have hjoin : (x.cross J₀ κ).finish = (zoomEnd J₀.e (x.height₀ J₀ κ) m).start := by
    have e : (zoomEnd J₀.e (x.height₀ J₀ κ) m).start = dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ κ))) m.start :=
      N62_6Fin.start_map' (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn
    rw [e, hm.start, hx.tip]
    exact cross_finish hx
  obtain ⟨t, -, hK, hfar, -⟩ := hm.central₀
  refine ⟨_, hK, ?_, ?_⟩
  · have h := (cross_crosses hJ hκ hx).2.1
    rw [N1_1J.part_start]
    obtain ⟨u, hu, hpre⟩ := N10_9Fin.prefix_join hjoin
    have e : ((x.cross J₀ κ).join (zoomEnd J₀.e (x.height₀ J₀ κ) m)).run 0 = (x.cross J₀ κ).start := by
      conv_rhs => rw [← hpre]
      exact (N1_1J.part_start _ 0 u).symm
    rw [e]
    exact h
  · rw [N1_1J.part_finish]
    exact hfar

end IGBlueprint.Lib.N11_4
