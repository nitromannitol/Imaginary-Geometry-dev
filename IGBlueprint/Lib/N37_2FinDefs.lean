import IGBlueprint.S37TwoData

/-!
# Node 37.2: the corrected statement

`pastC` tells nothing about the second ray at the seed, `ZC` are the data with this past. All other parts of the statement, also `stop`, are
unchanged.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N37_2Fin
open IGBlueprint

/-- **The corrected past.** At the seed nothing is told about the second ray. -/
def pastC {p : Seed} {U : Window} {Ω : Type} (d : ConeSample p U Ω) (x : Ω) (c : RayCut) : Ray × Ray :=
  if c = .seed then (d.first x, default) else d.past x c

/-- **The corrected data at a stop.** -/
def ZC {p : Seed} {U : Window} {Ω : Type} (d : ConeSample p U Ω) (S : Ω → RayCut) (x : Ω) := (S x, pastC d x (S x))

/-- **The corrected statement of 37.2.** -/
def Corrected : Prop :=
  ∀ {p : Seed} {U : Window} {Ω : Type} [MeasurableSpace Ω] (d : ConeSample p U Ω) (m : ℂ → ℝ) (P : Measure Ω),
    d.valid P m → ∀ S : Ω → RayCut, d.stop P S →
      Recovers P (ZC d S) (fun x => (S x).sample (d.second x)) ∧
      ∃ M : Ω → Fld U, Recovers P (ZC d S) M ∧
        GreenGiven P (readSigma P (ZC d S)) d.h M (points ∘ d.remains S) ∧
        ∀ᵐ x ∂P, HarmonicDist (M x) (points (d.remains S x)) ∧ ∀ t, S x = .cut t → d.free x t → d.tip S x t (M x)

/-- **The frozen statement for a second ray which is started**: the frozen text with one more hypothesis. -/
def Started : Prop :=
  ∀ {p : Seed} {U : Window} {Ω : Type} [MeasurableSpace Ω] (d : ConeSample p U Ω) (m : ℂ → ℝ) (P : Measure Ω),
    d.valid P m → ∀ S : Ω → RayCut, d.stop P S → (∀ᵐ x ∂P, S x ≠ .seed) →
      Recovers P (d.Z S) (fun x => (S x).sample (d.second x)) ∧
      ∃ M : Ω → Fld U, Recovers P (d.Z S) M ∧
        GreenGiven P (readSigma P (d.Z S)) d.h M (points ∘ d.remains S) ∧
        ∀ᵐ x ∂P, HarmonicDist (M x) (points (d.remains S x)) ∧ ∀ t, S x = .cut t → d.free x t → d.tip S x t (M x)

end IGBlueprint.Lib.N37_2Fin
