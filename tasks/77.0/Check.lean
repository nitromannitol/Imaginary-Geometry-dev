import IGBlueprint.S81Ends
import IGBlueprint.Lib.N77_0Canon

/-! `n77_0` from the frozen statements of the tree and the inputs of `canon_of`, `n77_0_of`. -/

open IGBlueprint IGBlueprint.Lib.N77_0 MeasureTheory

/-- The winding limits of the canonical pair, read off `n81_1`. -/
theorem ends_of (hR : Resample) (h81 : type_of% @IGBlueprint.n81_1) : PairEnds := by
  intro p hp β
  obtain ⟨h1, _, _, _, h5, _⟩ := h81 p hp (canonicalPair p β) (hR p hp β)
  filter_upwards [h1, h5 β] with x hx hβ
  exact ⟨(windingStats p x.1).2, hβ ▸ hx.1, hβ ▸ hx.2.1⟩

example (hR : Resample) (hM : Marg) (h81 : type_of% @IGBlueprint.n81_1) (hK : Constant) :
    type_of% @IGBlueprint.n77_0 :=
  fun p hp => n77_0_of (canon_of hR hM (ends_of hR h81)) dil_holds hK p hp
