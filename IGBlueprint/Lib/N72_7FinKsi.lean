import IGBlueprint.Lib.N72_7FinKsiNea
import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N72_7FinKsiCut
import IGBlueprint.Lib.N72_7FinFsi

/-!
# Node 72.7, the part `SideP`

`sideP_of`: 42.2, `CutP` and `LineP` give `SideP`; `sideP_of_parts`: the same with the parts of `CutP`. A candidate whose tip lies between the visit of `Q` and the present time has a left side which goes through `Q` (`Pic.hit`); from
there on it is the line (`Pic.line`); the edge `A` ends with a stretch of the left side before this time (`Pic.near`, `Pic.before`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Ksi

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (Chd WalkTests lc fr turn_fr tp Full bs)
open IGBlueprint.Lib.N72_7Fin.Fkr (Wc cp ExtremeP OuterP Along SideP)
open IGBlueprint.Lib.N72_7Fin.Fot (part_end)

/-- **The program follows the edge, and then the line.** -/
theorem along_of {X L A : Curve} {Z : BankPair} {x c₀ τ v₀ v₁ Q : ℝ} (h : Pic X L Z x c₀ τ v₀ v₁ Q) {C : Curve} (hC : L.part 0 c₀ = C) (hA : OuterP X Q v₁ A) :
    Along x C L Q A := by
  obtain ⟨c, q', hc⟩ := h.exists_hit
  obtain ⟨r₀, ψ, hN⟩ := h.near hc hA
  have hr0 : r₀ ∈ Icc r₀ 1 := ⟨le_rfl, hN.mem.2.le⟩
  have hr1 : (1 : ℝ) ∈ Icc r₀ 1 := ⟨hN.mem.2.le, le_rfl⟩
  have h2 : ψ r₀ < c := h.before hc hN ⟨le_rfl, hN.mem.2⟩
  have hmono : StrictMonoOn ψ (Icc r₀ 1) :=
    (hN.cont.strictMonoOn_of_injOn_Icc' hN.mem.2.le hN.inj).resolve_right fun h1 => by
      have h3 := h1 hr0 hr1 hN.mem.2
      rw [hN.one] at h3
      exact absurd h2 (not_lt.2 h3.le)
  have h3 : c₀ ≤ ψ r₀ := (hN.maps hr0).1
  refine ⟨⟨h.beg, h.fin, h.upp⟩, h.smp, c₀, ψ r₀, c, h.mem.1, h3, h2, hc.mem.2, hC, ⟨r₀, hN.mem, ?_⟩, h.line hc⟩
  obtain ⟨σ, hσ⟩ := N47_2Fin.exists_seen (c := L) (turn_fr x).cont.continuousOn (turn_fr x).inj.injOn
  have hI : MapsTo ψ (Icc r₀ 1) unitInterval := fun s hs => ⟨h.mem.1.trans (hN.maps hs).1, (hN.maps hs).2⟩
  have h5 := N47_2Fin.part_of (d := L.map (fr x)) (G := A.run) (σ := σ ∘ ψ) hN.mem.2.le (hσ.cont.comp_continuousOn hN.cont)
    (fun s hs t ht hst => hσ.mono.monotoneOn (hI hs) (hI ht) (hmono.monotoneOn hs ht hst)) fun s hs => (hσ.run _ (hI hs)).trans (hN.run s hs)
  have h6 := hσ.part (hI hr0) (hI hr1) (hmono hr0 hr1 hN.mem.2).le
  rw [hN.one] at h6
  rw [← h6]
  show _ = Curve.ofFun _
  rw [← h5]
  show _ = (L.map (fr x)).part (σ (ψ r₀)) (σ (ψ 1))
  rw [hN.one]

/-- **`SideP` holds, if 42.2, `CutP` and `LineP` hold.** -/
theorem sideP_of (h42 : N72_2Fin.Open42_2L) (hc : CutP) (hL : LineP) : SideP := by
  intro K hK
  have hv := wc_legal hK
  have hS : Full (dual K) fun _ _ => univ := fun _ _ _ _ _ => Eventually.of_forall fun _ => mem_univ _
  obtain ⟨B, hBc, hB, hBd⟩ := N72_2Fin.Ch.tipStep h42 K (Wc K) Complex.I pole hK hv N72_2Fin.I_mem rfl (OnePoint.infty_ne_coe _)
  refine ⟨B, hBc, hB, ?_⟩
  have e1 : ∀ᵐ g ∂(Wc K).field K, ∀ d ∈ B, d.available K (Wc K) g → Fac K (fun _ _ => univ) g d :=
    (ae_ball_iff hBc).2 fun d hd => fac_ae h42 hL hK (hB d hd).1 (hB d hd).2 hS
  filter_upwards [N49_3Fin.graph_side (by linarith : 0 < K) hv, hBd, e1, fill_order hK, hc K hK] with g ⟨_, _, g3⟩ g4 g5 g6 g7 Q v₀ v₁ hE A hA
  obtain ⟨α, hα⟩ := N72_2Fin.seenH N72_2Fin.round (graphPath K (Wc K) g)
  have haI : v₀ ∈ unitInterval := ⟨hE.mem.1.le, (hE.mem.2.1.trans hE.mem.2.2).le⟩
  have hbI : v₁ ∈ unitInterval := ⟨(hE.mem.1.trans hE.mem.2.1).le, hE.mem.2.2.le⟩
  obtain ⟨d, hd, hav, hft⟩ := g4 (α v₀) (α v₁) (hα.mem haI).1 (hα.mono haI hbI hE.mem.2.1) (hα.mem hbI).2
  have hF := g5 d hd hav
  rw [N72_2Fin.Ch.branch_eq rfl, N72_2Fin.map_round g3, hF.toChd.tip_eq] at hft
  rw [hα.first (hF.toChd.tp_on g3)] at hft
  have hτ := N4_1.firstTime_mem (graphPath K (Wc K) g) {tp d K (Wc K) g}
  obtain ⟨c₀, h, hpt⟩ := pic_of_fac hF g3 hE ⟨(hα.mono.lt_iff_lt haI hτ).1 hft.1, (hα.mono.lt_iff_lt hτ hbI).1 hft.2⟩ (g6 Q v₀ haI hE.hit) (g7 Q v₀)
  exact ⟨d, hd, along_of h hpt hA⟩

/-- **`SideP` from the open parts.** -/
theorem sideP_of_parts (h42 : N72_2Fin.Open42_2L) (h1 : SurvP) (h2 : GridP) (h3 : MeetP) (hL : LineP) : SideP := sideP_of h42 (cutP_of h1 h2 h3) hL

end IGBlueprint.Lib.N72_7Fin.Ksi
