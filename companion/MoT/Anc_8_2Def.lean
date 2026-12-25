import MoT.Anc8Def
import MoT.Anc6EDef

/-! # Definitions and lemmas for `Anc_8_2` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc8

/-- **The chordal experiment**, seen in the terminal frame of the reverse block, where the slit is the forward
process: a chord `SLE_k(0; w-2)`, and given the chord the free field `- (w/γ) log|z|`, modulo constants; `ℓ`
is the local time of its zero set, normalized by the count of gaps. -/
structure ChordPair (γ w : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (a : Ω → Stage)
    (ℓ : Ω → ℝ≥0 → ℝ≥0) (h : Ω → HField) : Prop where
  meas : Measurable a
  law : P.map a = stageLaw (γ ^ 2) (.one .right 0 (w - 2))
  clock : ∀ᵐ ω ∂P, Lev.IsClock (zeros (a ω)) (ℓ ω) ∧ Lev.GapClock (1 / 2 - w / γ ^ 2) (zeros (a ω)) (ℓ ω)
  field : Anc6.FreeGiven (MeasurableSpace.comap a inferInstance) P hWin S03F1.kerH
    (fun _ z => -(w / γ) * Real.log ‖z‖) h

/-- The **clock in reverse order** on `[0, T]`: `lam v` is the limit of the normalized numbers of the
components of size `> ε` whose excursion is in `[v, T]`, uniformly in `v`. -/
def BackClock (γ w : ℝ) {a : Stage} {T : ℝ≥0} (f : ArcGap a T → HField) (m : Anc6.Size)
    (lam : ℝ≥0 → ℝ≥0) : Prop :=
  (∀ ε : ℝ, 0 < ε → {g | ENNReal.ofReal ε < m.of γ (f g)}.Finite) ∧
  TendstoUniformlyOn
    (fun (ε : ℝ) v => ({g : ArcGap a T | v ≤ g.1.1 ∧ ENNReal.ofReal ε < m.of γ (f g)}.ncard : ℝ) /
      (Anc6.tailOf γ w m ε).toReal)
    (fun v => (lam v : ℝ)) (𝓝[>] 0) (Icc 0 T)

end MoT.Anc8
