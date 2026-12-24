import IGBlueprint.Lib.N78_MuaLst
import IGBlueprint.Lib.N78_MubTop
import IGBlueprint.Lib.N78_MucCrs
import IGBlueprint.Lib.N78_Mug
import IGBlueprint.Lib.N78_MxsLow

/-!
# Node 78.1, `means_exist`: what rests on `SideLowerStep` alone

The bank side of a pocket is off both lifts by the words of `Pocket` (commit b32e1e63 of team/w3, `cleanBank`). So `heldUnique_of` and `heldHarm_of` give
`HeldUnique p` and `HeldHarm p` from `SideLowerStep` (`side_lower` of the other group). Then `pair_harmonic`, `pair_harmonic_second`, `held_off_self`,
`held_measurable`, `pair_aemeasurable` with `SideLowerStep` as the only hypothesis on the held value. `pair_aemeasurable_low` needs `ChamberAna p` too.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_Mua

open IGBlueprint IGBlueprint.E3

variable {p : PairParameters}

/-- **`heldValue_unique`**, from `SideLowerStep`. -/
theorem heldUnique_of (hl : SideLowerStep) (hp : p.good) : HeldUnique p := fun I hI A second hA x y y' h h' =>
  heldValue_unique_low hl p hp I hI A second hA (fun _ => cleanBank I A) x y y' h h'

/-- **`held_harmonic`**, from `SideLowerStep`. -/
theorem heldHarm_of (hl : SideLowerStep) (hp : p.good) : HeldHarm p := fun I hI j F A hA o =>
  held_harmonic_low hl p hp I hI j F A hA (fun _ => cleanBank I A) o

/-- **`pair_harmonic`**, from `SideLowerStep`. -/
theorem pair_harmonic_low (hl : SideLowerStep) (hp : p.good) (I : AnnularCut) (hI : I.marked) (X : DirectedPair) (hX : I.ordered X)
    (h1 : pole ∉ X.1.trace) (h2 : pole ∉ X.2.trace) : Harmonic (pairDomain (I, X)) (pairValue p I false X) :=
  pair_harmonic p (heldHarm_of hl hp) hp I hI X hX h1 h2

/-- **`pair_harmonic_second`**, from `SideLowerStep`. -/
theorem pair_harmonic_second_low (hl : SideLowerStep) (hp : p.good) (I : AnnularCut) (hI : I.marked) (X : DirectedPair) (hX : I.ordered X)
    (h1 : pole ∉ X.1.trace) (h2 : pole ∉ X.2.trace) : Harmonic (pairDomain (I, X)) (pairValue p I true X) :=
  pair_harmonic_second p (heldHarm_of hl hp) hp I hI X hX h1 h2

/-- **`held_off_self`**, from `SideLowerStep`. -/
theorem held_off_self_low (hl : SideLowerStep) (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool) (hA : HeldPath I A second) :
    ∀ x : ℂ, pt x ∉ inRegion I A → pt x ∉ I.fill → IntegrableAtFilter (heldValue p I A second) (𝓝 x) :=
  N78_Mhd.held_off_self_of (fun x y y' => heldUnique_of hl hp I hI A second hA x y y') hI hA

/-- **`held_measurable`**, from `SideLowerStep`. -/
theorem held_measurable_low (hl : SideLowerStep) (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool) (hA : HeldPath I A second) :
    Measurable (heldValue p I A second) ∧ ∃ c : ℝ, ∀ x ∉ (fun z => value (I.logPoint z)) '' I.openStrip, heldValue p I A second x = c :=
  held_measurable_of p (heldUnique_of hl hp) I hI A second hA

/-- **`pair_aemeasurable`**, from `SideLowerStep` and `ChamberAna p`. -/
theorem pair_aemeasurable_low (hl : SideLowerStep) (hC : N78_Muc.ChamberAna p) (hp : p.good) (M : Measure (AnnularCut × DirectedPair)) [SFinite M]
    (h : ∀ᵐ w ∂M, w.1.marked ∧ w.1.ordered w.2 ∧ pole ∉ w.2.1.trace ∧ pole ∉ w.2.2.trace) :
    AEMeasurable (fun w : (AnnularCut × DirectedPair) × ℂ => pairValue p w.1.1 false w.1.2 w.2) (M.prod volume) :=
  pair_aemeasurable_exact (heldUnique_of hl hp) hC (N78_Mug.corrAna hp) M h

/-! ### Without hypotheses

`SideLowerStep` is a theorem, `N78_Mxs.sideLowerStep`. -/

/-- **`heldValue_unique`**: the held value has one value at each point. -/
theorem heldUnique (hp : p.good) : HeldUnique p := heldUnique_of N78_Mxs.sideLowerStep hp

/-- **`held_harmonic`**: the held value is harmonic off the held path. -/
theorem heldHarm (hp : p.good) : HeldHarm p := heldHarm_of N78_Mxs.sideLowerStep hp

/-- **`pair_harmonic`**. -/
theorem pair_harmonic_end (hp : p.good) (I : AnnularCut) (hI : I.marked) (X : DirectedPair) (hX : I.ordered X)
    (h1 : pole ∉ X.1.trace) (h2 : pole ∉ X.2.trace) : Harmonic (pairDomain (I, X)) (pairValue p I false X) :=
  pair_harmonic_low N78_Mxs.sideLowerStep hp I hI X hX h1 h2

/-- **`pair_harmonic_second`**. -/
theorem pair_harmonic_second_end (hp : p.good) (I : AnnularCut) (hI : I.marked) (X : DirectedPair) (hX : I.ordered X)
    (h1 : pole ∉ X.1.trace) (h2 : pole ∉ X.2.trace) : Harmonic (pairDomain (I, X)) (pairValue p I true X) :=
  pair_harmonic_second_low N78_Mxs.sideLowerStep hp I hI X hX h1 h2

/-- **`held_off_self`**. -/
theorem held_off_self_end (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool) (hA : HeldPath I A second) :
    ∀ x : ℂ, pt x ∉ inRegion I A → pt x ∉ I.fill → IntegrableAtFilter (heldValue p I A second) (𝓝 x) :=
  held_off_self_low N78_Mxs.sideLowerStep hp I hI A second hA

/-- **`held_measurable`**. -/
theorem held_measurable_end (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool) (hA : HeldPath I A second) :
    Measurable (heldValue p I A second) ∧ ∃ c : ℝ, ∀ x ∉ (fun z => value (I.logPoint z)) '' I.openStrip, heldValue p I A second x = c :=
  held_measurable_low N78_Mxs.sideLowerStep hp I hI A second hA

end IGBlueprint.Lib.N78_Mua
