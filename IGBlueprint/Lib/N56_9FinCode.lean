import IGBlueprint.Lib.N59_2FinBase
import IGBlueprint.Lib.N56_9FinMap
import IGBlueprint.Lib.N4_6ClosedHit
import IGBlueprint.Lib.N28_2P2bRide
import IGBlueprint.Lib.N7_4FinBS
import IGBlueprint.Lib.N9_5FinCpl

/-!
# Node 56.9: the interior part of a stopped arm

`codeStep`: the step `CodeStep`. The stop lies on the real line, so it is not before the first real point (`through_part`); and the exchange
`-1/z` commutes with the cut at the real line (`through_exch`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N56_9Fin

open IGBlueprint IGBlueprint.Lib

local notation "𝕀" => unitInterval

theorem exch_front {q : Sph} : q ∈ frontier half ↔ exchange q ∈ frontier half := by
  have h : ∀ q ∈ frontier half, exchange q ∈ frontier half := fun q hq => by
    obtain ⟨q', h1, h2⟩ := N17_2Ends.exists_exchange hq
    rwa [← h2, N3_2.exchange_exchange]
  exact ⟨h q, fun h1 => by have := h _ h1; rwa [N3_2.exchange_exchange] at this⟩

/-- The exchange commutes with the cut at the real line. -/
theorem through_exch (Y : Curve) : (Y.map exchange).through (frontier half) = (Y.through (frontier half)).map exchange := by
  have hu : IsCompact (univ : Set Sph) := isCompact_univ
  have he := N17_2Rev.continuous_exchange.continuousOn (s := univ)
  obtain ⟨τ, h1, h2⟩ := N7_4Fin.raw_first Y.rep (isClosed_frontier (s := half))
  have e1 : Y.through (frontier half) = Curve.ofRaw (N6_1C.cut.curry (Y.rep, τ)) := by
    have := N6_1.through_ofRaw Y.rep h1 h2
    rwa [N17_2Chart.ofRaw_rep] at this
  set q := N17_2Chart.comp exchange Y.rep he (fun _ => mem_univ _) with hq
  have e2 : (Y.through (frontier half)).map exchange = Curve.ofRaw (N6_1C.cut.curry (q, τ)) := by
    rw [e1, N17_2Chart.map_ofRaw hu (fun _ => mem_univ _) he]
    rfl
  have e3 : Y.map exchange = Curve.ofRaw q := N17_2Chart.map_eq hu (subset_univ _) he
  rw [e2, e3]
  exact N6_1.through_ofRaw q (fun u hu hm => h1 u hu (exch_front.2 hm)) (h2.imp (fun h3 => exch_front.1 h3) id)

theorem codeStep : CodeStep := by
  intro K w u g hu hZ hl s
  have hc : ContinuousOn (coverIn u) (geometricBanks K w u g s).trace := by
    refine (IGBlueprint.Lib.N59_2Fin.continuous_diskToHalf u hu).comp_continuousOn (hZ.2.2.2.2.2.1.mono fun x hx => ?_)
    exact Or.inr (by cases s; exacts [Or.inl hx, Or.inr hx])
  have h1 : (geometricBanks K w u g s).map (coverOut u) = (stoppedBank K w u g s).map exchange :=
    (N17_2Chart.map_map (N19_2.isCompact_trace _) isCompact_univ subset_rfl hc (mapsTo_univ _ _)
      N17_2Rev.continuous_exchange.continuousOn).symm
  rw [h1, through_exch, N9_5Fin.exch_exch]
  obtain ⟨⟨hm, -⟩, -⟩ := hl s
  set X := stoppedBank K w u g s
  set a := matchingAccess K w u g s
  have hE : X.run a.time ∈ frontier half := by
    rw [hm.2.2.1, hm.2.2.2.1]
    have := N17_2Far.pt_real_mem (value a.vertex).re
    exact this
  have hb : BddBelow (insert (1 : ℝ) {t ∈ 𝕀 | X.run t ∈ frontier half}) := ⟨0, by
    rintro t (rfl | ht)
    · exact zero_le_one
    · exact ht.1.1⟩
  have htI : a.time ∈ 𝕀 := ⟨hm.2.1.1.le, hm.2.1.2.le⟩
  have h2 : X.firstTime (frontier half) ≤ a.time := csInf_le hb (Or.inr ⟨htI, hE⟩)
  exact N4_6ClosedHit.through_part htI h2 (N28_2P2b.first_hit isClosed_frontier (h2.trans_lt hm.2.1.2))

end IGBlueprint.Lib.N56_9Fin
