import IGBlueprint.Lib.N51_1FinTreLim
import MoT.S11C1E
import MoT.S11M2

/-!
# 11.C1 and 11.C2: the coupling at the root, and the exact identities at a finite height

**11.C1 repaired.** `S11C1.coupling'` is false as first written: the event "the curves are different" is not
measurable in the uncountable product. Here the curves are compared at a countable dense set of times; all else is unchanged.
Parts: A (maximal coupling with a kernel), B (one window, windows which grow slowly), C (lengths in affine charts, the scale at a large
height), D (the slit in an affine frame, equal lengths from the root), E (one good sample).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11C1

open Anc Sk11

/-- **11.C2, the exact identities at a finite height**, almost surely for all large heights. -/
theorem exact_identities : ∀ {γ w : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → Stage} {G : Ω → HField} {σ : Test hWin} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) {y : Ω → ℝ}
    (hy : ∀ᵐ ω ∂P, 0 < y ω ∧ bdry (slitMap (S ω)) (y ω) = 0),
    ∀ᵐ ω ∂P, ∀ᶠ b in atTop, ∃ p, ZoomExact γ w σ (y ω) (S ω) (G ω) b p := by
  intro γ w Ω _ P S G σ hγ hw hS y hy
  have hgeo := S11S2.slit_geometry hγ hw
  rw [← hS.chord.2] at hgeo
  filter_upwards [ae_of_ae_map hS.chord.1 hgeo, S11S4.slit_len hγ hw hS, S11M2.equal_slit hγ hw hS, hy] with ω ⟨y₀, h⟩ L hM h0
  rw [access_unique h h0.1 h0.2]
  exact exact_of hγ h L hM

end MoT.S11C1
