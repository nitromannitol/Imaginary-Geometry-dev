import IGBlueprint.Lib.N11_4ScwDef

/-! # Node 11.4, the middle of a walk: a corrected text of `LocStep` (proposal, not proved)

`N11_4Scw.LocStep` is false: the end of the shut gate can be seen from `c` without its rails, and then nothing fixes its place in the order of the line
(the goal can lie on either side of it). Here the gate is seen as a whole, or not at all. -/

set_option autoImplicit false
open Set

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Scw

/-- The edges of the band of radius `r` round the level of `c` do not cut the gate. -/
def Whole (g : ℂ → Sph) (c : Sph) (r : ℝ) : Prop := g '' long ⊆ interior (band (level c) r) ∨ Disjoint (g '' long) (band (level c) r)

/-- `LocStep` for the radii with `Whole`. -/
def LocStepR : Prop := ∀ (k : ℝ) (N : ℕ) (B δ : ℝ) (far : Bool) (g : ℂ → Sph) (E E' : Comparison 1), ordinary k → 0 < δ →
  Comparison.validW E N B δ → Comparison.validW E' N B δ → Shut far δ g E → Shut far δ g E' → SameRails E E' →
  ∀ σ σ', Run E.before.d σ → Run E'.before.d σ' → Disjoint σ.trace (g '' long) → Disjoint σ'.trace (g '' long) →
    ∀ c, c ∈ E.alt.d.region → c ∈ E'.alt.d.region → ∀ r : ℝ, 0 < r → Whole g c r →
      Twn k c r E.before.d σ E'.before.d σ' → Twn k c r E.alt.d σ E'.alt.d σ'

theorem LocStepR.of_loc (h : LocStep) : LocStepR := fun k N B δ far g E E' hk hδ v v' s s' hr σ σ' hσ hσ' d d' c hc hc' r r0 _ =>
  h k N B δ far g E E' hk hδ v v' s s' hr σ σ' hσ hσ' d d' c hc hc' r r0

end IGBlueprint.Lib.N11_4Sqc
