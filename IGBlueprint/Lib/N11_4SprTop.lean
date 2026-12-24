import IGBlueprint.Lib.N11_4SdmPar
import IGBlueprint.Lib.N11_4SprEqv
import IGBlueprint.Lib.N11_4SprAf

/-! # Node 11.4: `PairStep`

Two laws in one gate with the same readings at the rails are equivalent, with affinity bounded below. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N11_4Spr
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.Wid.N11_4Spr

/-- **Two laws in one gate with the same readings on the rails.** -/
theorem pairStep : N11_4Sdm.PairStep := by
  intro _ k δ B N hk hδ hB
  obtain ⟨c, hc, haf⟩ := af_pair k δ B 1 N hk hB
  refine ⟨c, hc, fun P P' h h' hpl hrd e e' K K' m m' hL hL' => ?_⟩
  have hpl' : ∀ i : Fin 1, EqOn (P.place i) (P'.place i) Wid.withRails := fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hpl
  have hrd' : ∀ i : Fin 1, ∀ z ∈ Wid.withRails \ Wid.rect, P.d.sameReading P'.d (P.gate i z) (P'.gate i z) := fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hrd
  refine ⟨?_, haf P P' h h' hpl' hrd' e e' K K' m m' hL hL'⟩
  -- `P'` is the first chord of the pair, `P` the second one
  have hC : Duo (fun t : Bool => if t then P else P') N B δ :=
    ⟨fun t => by cases t; exacts [h', h], fun i z hz => (hpl' i hz).symm⟩
  have hM := mean_pair h h' hrd' hL hL' 0
  exact equiv_laws (e := fun t => if t then e else e') (K := fun t => if t then K else K') (m := fun t => if t then m else m') hC
    (fun t => by cases t; exacts [hL', hL]) hM.1 hM.2

end IGBlueprint.Lib.N11_4Spr
