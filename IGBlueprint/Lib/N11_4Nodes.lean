import IGBlueprint.Lib.N11_4TgpLast
import IGBlueprint.Lib.N11_4ChoiceJoin
import IGBlueprint.Lib.N11_4OurParts
import IGBlueprint.Lib.N11_4WordRoot
import IGBlueprint.Lib.N11_4TrimFarSeen
import IGBlueprint.Lib.N11_4TrimFarBeyond

/-! # Nodes 11.4, 12.2 and 13.5

The description of the sides of the alternative chord for `.redraw` follows from `farBeyondStep`.  With it the choice
step, the region step and the word step give the three nodes. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter

namespace IGBlueprint.Lib.N11_4
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

/-- Each side of the alternative chord. -/
theorem sidesRedraw : TrimAltSidesStep .redraw := trimAltSidesStep_of_leaves .redraw farBeyondStep

/-- Node 11.4. -/
theorem node11_4
    (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    ∃ (n : ℕ) (a : Fin n → ℝ), coversGates a ∧
      ∀ᶠ L : ℝ in atTop, ∀ T : End → BandTests,
        (∀ e, (T e).valid p e 40 L (fun i => a i * L)) →
        ∃ A : Scheme,
          (∀ e, (A e).valid p e L ∧ (A e).covers p e L (T e)) ∧
          Factorization A p k L :=
  have h : TrimAltChoiceStep .redraw ∧ TrimAltRegionStep .redraw ∧ TrimAltWordStep .redraw :=
    ⟨trimAltChoice_redraw, ourRegion sidesRedraw, ourWord sidesRedraw⟩
  N11_4Tgp.n11_4_ofThree h.1 h.2.1 h.2.2 k hk p hp hw

/-- Node 12.2. -/
theorem node12_2
    (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none)
    (ν : Measure Curve) (A : Measure Update) (hA : p.stepLaw k ν A) (hs : A.map Update.new = ν) :
    A.map Update.swap = A ∧ Given A Update.draws Update.old (p.redraw k ∘ shields) :=
  have h : TrimAltChoiceStep .redraw ∧ TrimAltRegionStep .redraw ∧ TrimAltWordStep .redraw :=
    ⟨trimAltChoice_redraw, ourRegion sidesRedraw, ourWord sidesRedraw⟩
  N11_4Tgp.n12_2_ofThree h.1 h.2.1 h.2.2 k hk p hp hw ν A hA hs

/-- Node 13.5. -/
theorem node13_5
    (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    ∀ μ, p.stationary k μ ↔ μ = p.Q k :=
  have h : TrimAltChoiceStep .redraw ∧ TrimAltRegionStep .redraw ∧ TrimAltWordStep .redraw :=
    ⟨trimAltChoice_redraw, ourRegion sidesRedraw, ourWord sidesRedraw⟩
  N11_4Tgp.n13_5_ofThree h.1 h.2.1 h.2.2 k hk p hp hw

end IGBlueprint.Lib.N11_4
