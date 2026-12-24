import IGBlueprint.Lib.N11_4TgmFlk
import IGBlueprint.Lib.N11_4Tgg

/-! # Node 11.4, `TrimLaneStep`: the slit

`slit_facts`: the slit of the alternative chord (completion, piece of `v`, crossing) is compact and connected, starts on the wall, contains the launch point and stays in the
window `6L` of the first end. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Tfa

variable {J₀ J₁ : Junction} {x : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}

theorem cross_area (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) : (x.cross J₀ .redraw).trace ⊆ (J₀.box .redraw).F.box.area := fun p hp => by
  have hV := (box_data E.ok₀ (κ := .redraw) trivial).1.valid
  have hK := (hV.2.2.2.2.2.2.2.1 _ ok.front.2.2.1).2.2.2
  obtain ⟨w, hw, e⟩ := hK hp
  exact ⟨w, hw.1.1, e⟩

structure SlitOK (J₀ : Junction) (x : MidChord) (S : Set Sph) (l : Sph) : Prop where
  comp : IsCompact S
  conn : IsPreconnected S
  wall : (S ∩ halfᶜ).Nonempty
  tip : l ∈ S
  win : S ⊆ win J₀ x.D₀ 6

/-- **The slit.** -/
theorem slit_facts (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) {x₀ : MidChord} {R : Curve}
    (hR : TrimFit J₀ J₁ .redraw x₀ R (trim J₀ J₁ .redraw x)) (hn : R.trace ⊆ J₀.e.near (-(5 * J₀.L))) :
    SlitOK J₀ x (N11_4Tgb.slitSet J₀ .redraw R x) x.d.launch := by
  have hL := E.ok₀.pos
  have hV := (box_data E.ok₀ (κ := .redraw) trivial).1.valid
  have H := (N11_4F.hangs_midBase hV.1 hR.first hR.joinR hR.joinx).dilate (Real.exp_pos (J₀.e.sign * x.height₀ J₀ .redraw))
  have ed : N11_4Tgb.slitSet J₀ .redraw R x = dilation (Real.exp (J₀.e.sign * x.height₀ J₀ .redraw)) '' N11_4F.midBase (J₀.box .redraw).F.box R (x.cross J₀ .redraw) := rfl
  have h1 : ∀ p, p ∈ J₀.e.near (-(5 * J₀.L)) → dilation (Real.exp (J₀.e.sign * x.height₀ J₀ .redraw)) p ∈ win J₀ x.D₀ 6 := fun p hp => by
    refine (dilP_near _ _ _ _).2 (N11_4Rdn.near_mono ?_ hp)
    have a0 := deep_le E.ok₀ x.D₀
    have a1 := off_nonneg E.ok₀ .redraw
    show -(6 * J₀.L) + J₀.deep x.D₀ - (x.D₀ + (J₀.box .redraw).off) ≤ _
    linarith
  have h2 : (J₀.box .redraw).F.box.area ⊆ J₀.e.near (-(5 * J₀.L)) := fun p hp => band_sub J₀.e (by linarith) (N11_4Tff.box_area E.ok₀ (κ := .redraw) trivial hp)
  refine ⟨H.compact, H.connected.isPreconnected, H.wall, ?_, ?_⟩
  · rw [ok.tip, ← N11_4Tgg.cross_tip E.ok₀ ok]
    exact ⟨_, Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, rfl⟩
  · rw [ed]
    rintro _ ⟨p, (hp | ⟨u, -, rfl⟩) | hp, rfl⟩
    · exact h1 p (hn hp)
    · exact h1 _ (h2 ⟨_, N11_4F.vPoint_mem_frame _ _ _, rfl⟩)
    · exact h1 p (h2 (cross_area E ok hp))

end IGBlueprint.Lib.N11_4Tgm
