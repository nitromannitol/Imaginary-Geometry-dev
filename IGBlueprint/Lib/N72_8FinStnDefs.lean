import IGBlueprint.Lib.N72_7FinAbvDefs

/-!
# Node 72.8, `StartRun`: its text with all names opened

`StartRaw` is `Inn.StartRun` with `AtCur`, `Zero`, `Runs 0 univ univ` and `ins` replaced by their definitions (`startRaw_iff` in `N72_8FinStn`, by `Iff.rfl`). It needs only
`N72_7FinAbvDefs`: at present the file of `StartRun` and the file of `AbsBankN` cannot be imported together (both import a definition with the name `N72_7Fin.Beyond`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Stn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_5Fin (passageField Calibrated)
open IGBlueprint.Lib.N72_7Fin

/-- **The constant is `0` at the start of the lap**, with the names opened. -/
def StartRaw : Prop := ∀ p, Fit p → crit p.K < p.c → ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p,
  x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) → ∀ d : IGBlueprint.ConeCollision, Cur p S x d →
  ∀ e ∈ Ioo (0 : ℝ) 1, (banks p x .left).run e = d.lap.start → ∃ l ∈ Ioo (0 : ℝ) e, ∃ r ∈ Ioo e 1,
  ∃ (U : Region) (f : SphereMap) (a : ℂ → ℝ) (b : Steps) (u : BoundaryPlan) (O : Region) (V : Window) (G : HField),
    ChordChart f U (f (pt 0)) (f pole) ∧ U ⊆ half ∧ InjOn coneProjection U ∧ f '' closure half ⊆ univ ∧
    Lift H (localCoord f) a ∧ b.valid ∧ u.valid ∧ b.permits (dual p.K) u ∧
    IsOpen O ∧ O ⊆ univ ∧ onSphere V = O ∩ half ∧ G ∈ S b u ∧
    restrictField V G = shift (restrictField V (passageField p x f a)) 0 ∧
    ∃ n < u.length, (∀ i ∈ u.drop n, i.θ = Side.left.θ + π - π) ∧
      let R := (Outward.result (dual p.K) b u G).state.past
      let C := (Outward.result (dual p.K) b (u.take n) G).state.past
      ∃ c ∈ unitInterval, ∃ q ∈ Icc c 1, ∃ w ∈ Icc q 1, R.part 0 c = C ∧
        (R.part q w).trace ⊆ O ∧ (R.part q w).map f = (banks p x .left).part l r ∧ (∀ v ∈ Icc q w, f (R.run v) ∈ d.embed '' half → R.run v ∈ half) ∧
        Calibrated f a (banks p x .left) R (Ioo l r) (Ioo q w)

end IGBlueprint.Lib.N72_8Fin.Stn
