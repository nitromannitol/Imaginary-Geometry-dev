import IGBlueprint.Lib.N11_4LabelRoom
import IGBlueprint.Lib.N11_4ArcMiss
import IGBlueprint.Lib.S2_N11_4Stop

/-!
# A crossing of the box which goes far (11.4)

`FarArc J κ` (`N11_4LabelRoom`, part of `LabelRoom`): the compact set of crossings of the box of `J` has a member which starts on the side `v` of the box
and ends beyond the level `-20 L`.  Without it the gates of 11.4 do not exist: with the set of crossings empty, or holding only curves which stay near the
tip, the other pieces of the box may pass between the tip and the far crossings.  It holds for every junction with `J.OK` whose first middle is used by a
chord (`farArc_of_uses`), for the middle box; and wherever there is an `Arc` (`farArc_of_arc`).
-/

set_option autoImplicit false

noncomputable section

open Set

namespace IGBlueprint.Lib.N11_4
open IGBlueprint IGBlueprint.Lib

/-- A junction whose first middle is used by a chord has the far crossing, for the middle box. -/
theorem farArc_of_uses {J : Junction} (hJ : J.OK) (h : ∃ c, Uses (J.A.mid J.i) J.e c) {κ : Shape} (hκ : J.box κ = J.midPiece) :
    J.FarArc κ := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨t, -, hK, hfar, -⟩ := hJ.central.midArc J.i c hc
  have hbox := (hJ.models.midBox J.i).box
  have hB : (J.A.mid J.i).B.valid := hbox ▸ (hJ.models.midBox J.i).valid.1
  have hv := (stop_tip hB hc.2.2.1).1
  unfold Junction.FarArc
  rw [hκ]
  refine ⟨_, hK, ?_, ?_⟩
  · rw [N1_1J.part_start]
    show _ ∈ (J.mid J.i).box.v
    rw [hbox]
    exact hv
  · rw [N1_1J.part_finish]
    exact hfar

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
