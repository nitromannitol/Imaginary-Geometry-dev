import IGBlueprint.Lib.N11_4TgmStp
import IGBlueprint.Lib.N11_4TgmTwo

/-! # Node 11.4: `TrimLaneStep` is proved

The alternative chords of two chords with the same key run in a common lane: near the first end they see the same set (slit, closings, first pieces of the flanks), near the
other end the same closings, and between the flanks from the level `10L` at one end to the level `10L` at the other. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Tfa IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4BorelChart

/-- **`TrimLaneStep`.** -/
theorem trimLaneStep : N11_4Tgb.TrimLaneStep .redraw := by
  intro J₀ J₁ E _ _ r₀ r₁ _ _ ρ _ N₀ B₀ N B phys W x₀ R Φ S all x y okx oky hx hy e J hJ a hm
  choose s α β r τ σ T using fun t => exists_times E okx hx t
  choose s' α' β' r' τ' σ' T' using fun t => exists_times E oky hy t
  have Sx := strip_of E S okx hx (all x okx hx).1 (all x okx hx).2.2 T
  have Sy := strip_of E S oky hy (all y oky hy).1 (all y oky hy).2.2 T'
  have mx := base_mem S okx hx (all x okx hx).1
  have my := base_mem S oky hy (all y oky hy).1
  have lx := (farAlt_start_goal (ρ := ρ) (q₀ := r₀) (r₁ := r₁) (N := N) okx (S.normal x okx hx)).1
  have ly := (farAlt_start_goal (ρ := ρ) (q₀ := r₀) (r₁ := r₁) (N := N) oky (S.normal y oky hy)).1
  have d0 : x.D₀ = y.D₀ := congrArg (fun k => k.1.1) e
  have d1 : x.D₁ = y.D₁ := congrArg (fun k => k.1.2) e
  have hc : x.cross J₀ .redraw = y.cross J₀ .redraw := congrArg (fun k => k.2.1.2) e
  have hh : x.height₀ J₀ .redraw = y.height₀ J₀ .redraw := by unfold MidChord.height₀; rw [d0]
  rw [← S.key x y okx oky hx hy e, ← base₀_eq E hx hy e T T', ← base₁_eq E hx hy e T T', ← d0, ← d1] at Sy
  have hms : midS J₁ .redraw (trim J₀ J₁ .redraw y) = midS J₁ .redraw (trim J₀ J₁ .redraw x) := by
    show -(J₁.e.sign * (y.D₁ + _)) = -(J₁.e.sign * (x.D₁ + _)); rw [d1]
  rw [hms] at my
  have hl : x.d.launch = y.d.launch := by
    rw [okx.tip, oky.tip, ← N11_4Tgg.cross_tip E.ok₀ okx, ← N11_4Tgg.cross_tip E.ok₀ oky, hc, hh]
  have lane := fun h₀ h₁ hZ => lane_of_strips (h₀ := h₀) (h₁ := h₁) (Z := J.e.near a) Sx Sy (same_of E hx hy e T T').1 E.other rfl (lx.trans (hl.trans ly.symm)) ⟨_, mx, my⟩ hZ
    fun t => match_flk (hm t)
  rcases hJ with rfl | rfl
  · exact ⟨a, -(6 * J₁.L) + J₁.deep x.D₁, _, _, _, _, subset_union_left, lane _ _ (union_subset (subset_union_left.trans subset_union_left) subset_union_right)⟩
  · exact ⟨-(6 * J₀.L) + J₀.deep x.D₀, a, _, _, _, _, subset_union_right, lane _ _ (union_subset (subset_union_right.trans subset_union_left) (subset_union_left.trans subset_union_left))⟩

end IGBlueprint.Lib.N11_4Tgm
