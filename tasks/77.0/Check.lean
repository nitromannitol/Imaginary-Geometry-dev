import IGBlueprint.S81Ends
import IGBlueprint.Lib.N77_0DilB

/-! `n77_0_of` against the frozen statement. -/

open IGBlueprint IGBlueprint.Lib.N77_0

example (hC : Canon) (hK : Constant) : type_of% @IGBlueprint.n77_0 :=
  fun p hp => n77_0_of hC dil_holds hK p hp
