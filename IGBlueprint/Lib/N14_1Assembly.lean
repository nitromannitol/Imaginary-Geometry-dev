import IGBlueprint.Lib.N14_1Kernel
import IGBlueprint.Lib.N14_1Limit

set_option autoImplicit false
noncomputable section
open Set MeasureTheory

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- The two genuine pocket conditionals and a comparison of left marginals
suffice for every part of the frozen bichord theorem, including at four. -/
theorem n14_1_of_conditionals_and_bound {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    {U : Region} {a b : Sph} {f : SphereMap} (hf : StripChart f U a b)
    (hL : Given (pairLaw k w) Prod.snd Prod.fst
      (fun y => shoreLaw k w (alongRay .left) y true false))
    (hR : Given (pairLaw k w) Prod.fst Prod.snd
      (fun x => shoreLaw k w x (alongRay .right) false true))
    (hcomp : ∀ ν π, Bichord k w ν → Bichord k w π →
      LimitBound (ν.map Prod.fst) (π.map Prod.fst) ∨
      LimitBound (π.map Prod.fst) (ν.map Prod.fst)) :
    (∃! μ, BichordIn f k w μ) ∧
    ∀ μ, BichordIn f k w μ →
      μ.map Prod.fst = chordIn f k (w.more 0 2) ∧ μ.map Prod.snd = chordIn f k (w.more 2 0) :=
  n14_1_of_pair hk hw hf.1.1.2 (pairLaw_bichord_of_conditionals hk hw hL hR)
    (bichord_unique_of_bound hcomp)

end IGBlueprint.Lib.N14_1
