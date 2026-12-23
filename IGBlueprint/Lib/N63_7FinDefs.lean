import IGBlueprint.S63GraphsData
import IGBlueprint.Lib.N63_6FinDefs
import IGBlueprint.Lib.N57_2FinDefs
import IGBlueprint.Lib.N49_2FinDefs
import IGBlueprint.Lib.N43_2FinDefs

/-!
# Node 63.7: the statement, and the steps

`byReturns`, `rootReturns` and the text of `Goal` are the definitions of `S63GraphsData.lean` and `S63Graphs.lean`, with their mirrored
field (`N43_3Fin.flip`), their graph (`N47_2Fin.jointGraph`) and their radial data (the exports of `N57_2FinDefs`), as for 62.5, 62.7 and
63.6.

The steps; each stands alone:
* `LandStep`: the ray of a root word lands at a regular point.
* `RayStep`: two launches with the same total height modulo the period have the same ray.
* `TwinStep`, `MarkStep` (deterministic): the completed curve is read from the ray, the field and the heights; the integer of a landing.
* `MainStep`: for a root word the completed curve is the bank. The rest of the proof is in this step.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_7Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint (byReturns rootReturns)
export IGBlueprint.Lib.N56_9Fin (geometricBanks liftedGeometry fullLift)
export IGBlueprint (rootPhysical rootBanks onFusion)
export IGBlueprint.Lib.N36_2Fin (Open35_3)
export IGBlueprint.Lib.N57_2Fin (Used50_2)
export IGBlueprint.Lib.N49_2Fin (JR RR)
export IGBlueprint (jointGraph)

/-! ### The statement -/

/-- `returnLaw`, `Arrival.pieces`, `Arrival.completed`. -/
abbrev returnLaw := N62_7Fin.returnLaw N43_3Fin.flip N47_2Fin.jointGraph
abbrev pieces := N62_7Fin.pieces N43_3Fin.flip N47_2Fin.jointGraph
abbrev completed := N62_7Fin.completed N43_3Fin.flip N47_2Fin.jointGraph

/-- **63.3**. -/
def Open63_3 : Prop := ∀ (K : ℝ) (u : ℂ) (_hK : narrow K) (_hu : u ∈ H),
    liftedGeometry K .bare u ∧ ∀ s, byReturns K .bare u s ∧
    (6 ≤ K → ∀ᵐ g ∂Word.bare.field K,
      (outwardArrival K .bare u (s.θ+π) g).index = s.select 1 0)

/-- **63.7**. -/
def Goal : Prop := ∀ (K : ℝ) (_hK : narrow K),
    (∀ s : Side, ∀ u ∈ H, ∀ᵐ h ∂s.rootLaw K, rootReturns K s u h) ∧
    (∀ s : Side, ∀ u ∈ H, ∀ e, byReturns K (s.rootWord K) u e) ∧
    (∀ w : Word, w.branching K → ∀ u ∈ H,
      onFusion K w u (fun s => rootReturns K s Complex.I)) ∧
    ∀ (k c : ℝ) (n m : ℤ), k = dual K →
      genuineJump k (c+m*period k) (n+m) = genuineJump k c n

/-! ### The steps -/

/-- The outward arrival of a root word, for the color `e`. -/
abbrev outw (K : ℝ) (s : Side) (v : ℂ) (e : Side) (g : HField) : Arrival := outwardArrival K (s.rootWord K) v (e.θ + π) g

/-- **The ray of a root word lands at a regular point.** -/
def LandStep : Prop := N43_2Fin.R25.Repaired25_6 → ∀ (K : ℝ) (s : Side) (v : ℂ) (e : Side), narrow K → v ∈ H →
  ∀ᵐ g ∂JR K s, (outw K s v e g).regularHit

/-- **Two launches with the same total height modulo the period have the same ray**, and the ray is closed at its landing point. -/
def RayStep : Prop := ∀ (k θ θ' : ℝ) (b b' : Steps) (z : ℂ) (m : ℤ), flowing k → b.valid → b'.valid → z ∈ H →
  (∀ x, x ∉ b.changes → x ∉ b'.changes → b.value x + θ*chi k = b'.value x + θ'*chi k + m*period k) →
    let S : HField → HField := fun h => shift h (θ*chi k - θ'*chi k - m*period k)
    HasLawOn b.law S b'.law ∧ ∀ᵐ h ∂b.law, halfPath k θ b z h = halfPath k θ' b' z (S h) ∧
      Ray.closedAt hWin z (halfRay k θ' b' z (S h)) (halfPath k θ' b' z (S h))

/-- Two arrivals with one stem and one field; the heights differ by `m` periods. -/
structure Twin (m : ℤ) (a b : Arrival) : Prop where
  k : a.k = b.k
  z : a.z = b.z
  seed : a.z ∈ H
  stem : a.stem = b.stem
  field : a.angleField = shift b.angleField (m*period b.k)
  data : ∀ x, x ∉ a.b.changes → x ∉ b.b.changes → a.angleData.value x = b.angleData.value x + m*period b.k
  val : a.b.valid
  val' : b.b.valid
  hit : a.regularHit
  hit' : b.regularHit

/-- **The integer of a landing** moves with the height. -/
def MarkStep : Prop := ∀ (m : ℤ) (a b : Arrival), Twin m a b → ∀ n : ℤ, b.marked n → a.marked (n+m)

/-- **The completed curve** is read from the stem, the field and the heights. -/
def TwinStep : Prop := ∀ a b : Arrival, Twin 0 a b → a.jumpLaw → b.jumpLaw → N62_7Fin.Slit a.stem a.z a.x a.port a.seam →
  completed a = completed b ∧ (pieces a → pieces b)

/-- **For a root word the completed curve is the bank.** -/
def MainStep : Prop := Open35_3 → Open63_3 → N63_6Fin.Goal → ∀ (K : ℝ) (s : Side) (v : ℂ), narrow K → v ∈ H →
  (∀ e, ∀ᵐ g ∂JR K s, (outw K s v e g).regularHit) →
    ∀ᵐ g ∂JR K s, ∀ e, completed (outw K s v e g) = (geometricBanks K (s.rootWord K) v g e).map (coverOut v)

end IGBlueprint.Lib.N63_7Fin
