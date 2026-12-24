import IGBlueprint.Lib.N78_MuaChg
import IGBlueprint.Lib.N78_MuaTur
import IGBlueprint.Lib.N78_MtoGeo
import IGBlueprint.Lib.N78_MytSec

/-!
# Node 78.1, `heldValue_unique` and `held_harmonic` from `SideLowerStep` and the clause

`lastStep_of`: the value read in the last chamber does not depend on the exit, the word and the turn. `turnStep_low`, `value_unique_low`, `harmonic_low`: the two
statements for a held path with clean pockets, from `SideLowerStep` (`side_lower` of the other group) alone.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N78_Mua

open IGBlueprint IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N79_1RulHld
open IGBlueprint.E3 (HeldPath HeldValueAt HeldTurn ChamberWord HeldCross heldDomain heldValue)

/-- **`LastStep`.** -/
theorem lastStep_of (hl : SideLowerStep) : LastStep := by
  intro p hp I hI A second hA D hD D' hD' hU hne v v' hv hv' τ τ' hτ hτ' ζ hζ ζ' hζ' hz
  have hne' : (closure D'.U ∩ I.oneEdge).Nonempty := hU ▸ hne
  have word : ∀ {D v}, ChamberWord p I A second D v → (closure D.U ∩ I.oneEdge).Nonempty → I.terminalWord p second A D v := fun h h1 => by
    rcases h with h | h
    · exact absurd h.1 (Set.not_disjoint_iff_nonempty_inter.2 h1)
    · exact h.2.1
  obtain ⟨B, o⟩ := id hA
  obtain ⟨f, g, e, e', s₀, s₀', H₀, Y, Y', ρ, σ, S⟩ := seat_of hI hA
  obtain ⟨α, β, hα, hG, hb, T, hT, hh⟩ := edge_change I p hp hI A second D D' hD hD' v v' (word hv hne) (word hv' hne') hU
    (N78_Mto.last_same hI o hD hD' hne hne').2 (N78_Mto.last_facts hI o hD hne) (N78_Mto.last_facts hI o hD' hne')
  have h1 := mean_change (z := ζ') (k := p.q) hα hT hh hζ'
  have h2 := turn_mob hl hI hA (last_of S hD hne) (last_of S hD' hne') hU hα hG hb hτ hτ' hζ'
  have hm : ζ = mob α β ζ' := by
    have cl : ∀ {u : ℂ}, u ∈ H → pt u ∈ closure half := fun hu => subset_closure ⟨_, hu, rfl⟩
    refine pt_emb.injective (N79_1Rul.chart_inj hD.2.1 (cl hζ) (cl (mob_mem hα hζ')) ?_)
    rw [hz]; exact hG ζ' (le_of_lt (show 0 < ζ'.im from hζ')) (den_ne hζ')
  rw [h1, h2, hm]; ring

/-- **`heldTurn_unique`** from `SideLowerStep`. -/
theorem turnStep_low (hl : SideLowerStep) : TurnStep := turnStep_of hl sideSameStep N78_Mue.secantStep

/-- **`heldValue_unique`** (43f34445, l. 106) for a held path with clean pockets. -/
theorem heldValue_unique_low (hl : SideLowerStep) (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool)
    (hA : HeldPath I A second) (hc : second = false → CleanBank I A) (x : ℂ) (y y' : ℝ) (h : HeldValueAt p I A second x y)
    (h' : HeldValueAt p I A second x y') : y = y' :=
  heldValue_unique_of hl sideSameStep N78_Mue.secantStep (lastStep_of hl) p hp I hI A second hA hc x y y' h h'

/-- **`held_harmonic`** (43f34445, l. 2262) for a held path with clean pockets. -/
theorem held_harmonic_low (hl : SideLowerStep) (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.marked) (j : Bool) (F A : Curve)
    (hA : HeldCross I j F A) (hc : (!j) = false → CleanBank I A) (o : OuterObservation) :
    Harmonic (heldDomain (o, I, F)) (heldValue p I A (!j)) :=
  held_harmonic_of_clean hl sideSameStep N78_Mue.secantStep (lastStep_of hl) p hp I hI j F A hA hc o

end IGBlueprint.Lib.N78_Mua
