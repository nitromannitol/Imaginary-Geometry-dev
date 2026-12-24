import IGBlueprint.Lib.N11_4TtpTop
import IGBlueprint.Lib.N11_4TtpLbl
import IGBlueprint.Lib.N11_4TrimGateStmt

/-! # Node 11.4: `TrimTipStmt`

The chart of a middle chord sends only `0` to the end of the path: for every shape. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Ttp
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2

/-- `departSide` is onto. -/
theorem depart_onto (e : End) (t : Side) : ∃ s, departSide e s = t := by
  cases e
  · exact ⟨t, rfl⟩
  · exact ⟨t.opp, by cases t <;> rfl⟩

/-- **`TrimTipStmt`**, for every shape. -/
theorem trimTip (κ : Shape) : TrimTipStmt κ := by
  intro J₀ J₁ E hκ₀ _ r₀ r₁ _ _ ρ _ N₀ B₀ x ok hx u hu e
  obtain ⟨hw, g, g1, g2, g3, g4⟩ := tip_path E.ok₀ hκ₀ ok.front
  have hh := (tip_box E.ok₀ hκ₀ hw).1
  obtain ⟨t, ht⟩ := one_off E.ok₀ hκ₀ ok hx
  obtain ⟨s, rfl⟩ := depart_onto J₀.e t
  have hg : x.d.f pole ∉ half := by
    rw [show x.d.f pole = J₁.e.turn (pt 0) from ok.goal]
    exact fun h => zero_off ((N11_4F.turn_mem_half J₁.e _).1 h)
  rw [← g3] at ht hh
  exact one_tip g1 hx (g2 ▸ ok.region) ok.good.2.1 (ok.tip.trans g3.symm) hg hh g4 (g2 ▸ ok.banks s) ht hu (e.trans (ok.tip.trans g3.symm))

/-- The case which is asked. -/
theorem trimTip_redraw : TrimTipStmt .redraw := trimTip .redraw

end IGBlueprint.Lib.N11_4Ttp
