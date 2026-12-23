import IGBlueprint.Lib.Stm13_2
import IGBlueprint.Lib.N13_2FinSJ
import IGBlueprint.Lib.N13_1Fin
import IGBlueprint.Lib.N9_4FinCnjE
import IGBlueprint.Lib.N13_2FinOv
import IGBlueprint.Lib.N13_2FinRed
import IGBlueprint.Bridges

/-!
# Node 13.2

`support`: the pair of end segments under the law `Q` of a profile comes close to every given pair with positive
probability. `n13_2_of` proves the frozen statement of node 13.2 from the frozen statement of node 7.4. Node 7.4 enters
only through node 9.4, and only for the finiteness of the weighted law of the profile.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N13_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_2Fin IGBlueprint.Lib.N13_1Fin IGBlueprint.Lib.N9_4Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {p : Profile} {k n : ℝ}

/-- **The end segments under the reference law.** -/
theorem near_ref (hk : ordinary k) (hp : p.valid) (hw : p.one = none) {e : StubPair} (he : e.inside half n) {ε : ℝ}
    (hε : 0 < ε) : p.reference k {X | e.dist (takeStubs n X) < ε} ≠ 0 := by
  have hG : Channel.good none := fun t ht => by cases ht
  obtain ⟨h1, h2⟩ := P0_map hG hp hw hk
  rw [← P0_none p k, h2]
  intro h0
  refine near_word hk (dat hp hw k hG).ge he hε (le_antisymm (le_trans (measure_mono fun X hX => ?_)
    ((Measure.le_map_apply h1 _).trans h0.le)) bot_le)
  show e.dist (takeStubs n (X.map id)) < ε
  rw [N1_1.map_id]
  exact hX

/-- **The support of the end segments**, part (3) of the node. -/
theorem support (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (hf : p.weighted k univ < ⊤) {e : StubPair}
    (he : e.inside half n) {ε : ℝ} (hε : 0 < ε) : 0 < ((p.Q k).map (takeStubs n)) {f | e.dist f < ε} := by
  refine lt_of_lt_of_le (pos_iff_ne_zero.2 fun h0 => ?_)
    (Measure.le_map_apply (measurable_stubs n).aemeasurable _)
  exact near_ref hk hp hw he hε (ref_Q hk hp hf h0)

/-- **Node 13.2**, from the statement of node 7.4. -/
theorem n13_2_of (h7_4 : type_of% @IGBlueprint.n7_4) : IGBlueprint.Lib.Stm.n13_2 := by
  intro k hk p hp hw n hn e he
  refine ⟨fun x y hx hy => overlap hk hp hx hy, fun s hs heG => ?_, fun ε hε => ?_⟩
  · exact domination hk hp hw (G := some s) (fun _ h => by cases h; exact hs) heG he
  · obtain ⟨⟨h1, -⟩, -⟩ := (n9_4_of h7_4 k p hk hp hw).1
    exact support hk hp hw ((wt_univ hk hp).2 h1) he hε

end IGBlueprint.Lib.N13_2Fin
