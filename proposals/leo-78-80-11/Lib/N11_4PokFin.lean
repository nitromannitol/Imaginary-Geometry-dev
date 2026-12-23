import IGBlueprint.Lib.S2_WallChange
import IGBlueprint.Lib.N11_4PokRed
import IGBlueprint.Lib.N11_4PokChord
import IGBlueprint.Lib.N11_4PokGeo

/-!
# Node 11.4: `pastOk`

For almost every departure of the redrawn chord, the chord with the walls of the protected chord past this departure is
admissible with the constants of the protected chord, and an arc of the redrawn chord is an arc of it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.R11w.Wall

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Protected IGBlueprint.Lib.N11_4Gate
open IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.R11w.Redrawn IGBlueprint.Lib.N11_4Pok

/-- **The past chord is admissible**, with the constants of the protected chord. The hypothesis `Pieces` is not used:
its constants are hidden, and `chord_at` proves the same with constants which are known. -/
theorem pastOk : PastOkStmt := by
  intro k hk p hp hw _
  obtain ⟨good, hleg, -⟩ := depart_ok hp hk
  refine ⟨good, hleg, rayC, fun s => (p.protectedWord k).cum s 0, fun s => (p.protectedWord k).total s,
    wallReading (p.protectedWord k), sizeN (p.protectedWord k), sizeB (p.protectedWord k),
    fun s => hleg.2 s 0 le_rfl, total_gt hleg, measurable_wallReading _, ?_⟩
  filter_upwards [chord_at hp hk, eventually_gt_atTop 0] with L hc hL0
  intro A _ J₀ J₁ hE hbot htop hJp hJL _ _
  obtain ⟨Dm, hc⟩ := hc J₀ J₁ hE hbot htop hJp hJL
  refine ⟨max Dm (100 * L + |J₀.H| + |J₁.H| + 1), fun D₀ D₁ h0 h1 c0 c1 =>
    ⟨hc D₀ D₁ ((le_max_left _ _).trans h0) ((le_max_left _ _).trans h1) c0 c1, ?_⟩⟩
  intro C _ D _ out _ _ _ _ w hwT
  have hus : usable (shields w) := hwT.1.1
  obtain ⟨rgood, rleg, rl, rg⟩ := redraw_good hk hp hus
  have hrw : ∀ s, p.redrawWeight k s = avoid k := fun s => ite_eq_left (Or.inl hw)
  have hin : ∀ᵐ c ∂(redrawData k p (shields w)).law k, IGBlueprint.Lib.N11_4Pok.Inner c := by
    have := between_inner hk hus
    unfold redrawData
    rwa [hrw, hrw]
  filter_upwards [departure hk rgood rleg rl rg hin hE.ok₀ D₀] with u hu _
  obtain ⟨hfu, hst, hlau, hreg⟩ := hu
  obtain ⟨-, -, -, -, -, -, -, -, -, xtip, -, xreg⟩ := past_facts hleg good hst
  refine ⟨past_ok hp hk hL0 hE hbot htop hJp hJL ((le_max_right _ _).trans h0) ((le_max_right _ _).trans h1) c0 c1
    hfu rfl hst, fun m hm => ?_⟩
  exact
    { simple := hm.simple
      start := hm.start.trans (hlau.trans xtip.symm)
      inside := hm.inside.trans (hreg.trans xreg.symm.subset)
      finish := hm.finish
      first := hm.first
      central₀ := hm.central₀
      central₁ := hm.central₁
      crossing₁ := hm.crossing₁
      center₀ := hm.center₀
      center₁ := hm.center₁ }

end IGBlueprint.R11w.Wall

end
