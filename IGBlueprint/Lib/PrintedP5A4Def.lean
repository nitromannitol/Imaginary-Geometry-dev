import IGBlueprint.Lib.PrintedP5LocalRecord
import IGBlueprint.Lib.PrintedP5Carry
import IGBlueprint.Lib.N30_4FinBanBk
import IGBlueprint.Lib.N25_3

/-!
# IG IV, Theorem 1.7: an ordinary ray read in one disk

The label `cl q ρ N` is the disk with centre `q` and radius `2ρ`, away from `0`, with one branch of the logarithm. The ray
starts at a seed `sk w i` in the disk with radius `ρ`. `Follows` says that a curve is this ray, run to the clock `o` or to
its exit from the disk with radius `ρ` (`o = none`: to the exit). It is tested with every good plane field `g` which fits
`h` in the larger disk; `Bgd.lift` gives such a field (a background of the core is one of `Bgd`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {b : Background}

/-- The clock at which the ray `e` from `z` is stopped: `o`, or the exit from the disk `(q, ρ)` if that is earlier. -/
def seedStop (q : ℚ × ℚ) (ρ : ℚ) (z : ℂ) (o : Option ℝ) (e : PlaneRay) : ℝ :=
  N30_2Fin.stp o (around (TravelDisk.inside ⟨ratC q, ρ⟩) z) e

/-- The curve `c` is the stopped ray from the seed `sk w i` in the field `h`, read on the sheet of the label. -/
def Follows (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (φ : ℝ) (w : ℂ)
    (i : ℕ) (q : ℚ × ℚ) (ρ : ℚ) (N : ℤ) (o : Option ℝ) (h : Fld b.U) (c : Curve) : Prop :=
  ∀ g : PlaneField, Gd hk hG F φ w g → Gr F φ w g → Fits p.q p h (cl q ρ N) g →
    c = ((ray F φ (sk w i) g).prefixTo (seedStop q ρ (sk w i) o (ray F φ (sk w i) g))).map (translate (sk w i))

end IGBlueprint.PrintedP5
