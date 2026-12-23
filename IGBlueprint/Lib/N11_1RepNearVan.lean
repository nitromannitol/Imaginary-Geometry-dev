import IGBlueprint.Lib.N11_1RepNearRai
import IGBlueprint.Lib.N11_1RepNearGat
import IGBlueprint.Lib.N11_1FinTop
import IGBlueprint.Lib.N11_1FinClose
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N42_1FinCum
import IGBlueprint.Lib.N11_1RepNearEdg
import IGBlueprint.Lib.N11_1RepNearPnt
import IGBlueprint.Lib.N11_1RepNearBet

/-! # Node 11.1, `Near`: the difference of the means is small in the gates -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Metric InnerProductSpace
open IGBlueprint.Lib.N11_1FinCov (box box_mono isOpen_box)
open IGBlueprint.Lib.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs
open IGBlueprint.Lib.N11_1FinDec (Van)

namespace IGBlueprint.Lib.N11_1RepNear

open IGBlueprint IGBlueprint.Lib.N11_1Rep

variable {n : ℕ} {P P' : Partition n} {N : ℕ} {B δ k R : ℝ} {e e' : Curve} {K K' : Measure HField} {m m' : ℂ → ℝ}

theorem band_le {l r R : ℝ} (h : r ≤ R) : band l r ⊆ band l R := fun p hp => by
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact hp.1 (Or.inl h1)
    · exact hp.1 (Or.inr ⟨h1, by linarith⟩)
  · rintro (h1 | ⟨h1, h2⟩)
    · exact hp.2 (Or.inl h1)
    · exact hp.2 (Or.inr ⟨h1, by linarith⟩)

end IGBlueprint.Lib.N11_1RepNear
