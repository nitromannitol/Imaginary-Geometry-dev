import MoT.S15A4C
import MoT.S15A4K

/-!
# Pieces 15.A41 and 15.A42: the records of a chain (`21-thin.tex` 1 to 36, 89 to 120)

* `record_local` is `Sk15.n15_A42` **with one more hypothesis**, `BanksRead γ r h c`, in its last clause ("the test succeeds"). Without it the
  statement is false: `beadLen` is read from `qLen`, the limit on both rays; if the length does not converge on the bank along the chord, it is `0`
  for the left bank too, and `LengthReadings γ h` says nothing about the field along the chord. (Add to `h` a singularity `|z - z_n|⁻¹` at an inner
  point `z_n` of the chord on each bead: every `beadLen` is `0`, every record is the whole chain, and it is not read near the root.) The first
  clause, "on success the rule gives the record", has the old hypotheses.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A4

open MoT.Anc MoT.Sk15

/-- **15.A41, the records of a chain** (`21-thin` 1-36).
1. `record γ L` is a Borel map of chains.
2. The records at the levels `0, 1, 2, …` determine the chain by a Borel map, for every chain with the properties `LeftGood`.
3. For `w < k/2` the laws `P_w` and `W_w` are laws of such chains. -/
theorem records {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    (∀ L, Measurable (record γ L)) ∧
    (∃ Φ : (ℕ → Chain (Bead γ)) → Chain (Bead γ), Measurable Φ ∧
      ∀ r, LeftGood γ r → Φ (fun n => record γ n (plainBeads γ r)) = plainBeads γ r) ∧
    ∀ w, 0 < w → w < γ ^ 2 / 2 → ∀ μ, μ = auxLaw γ w ∨ μ = wedge γ w →
      ∃ ρ : Measure (RawChain HField), IsProbabilityMeasure ρ ∧ HasLawOn ρ (plainBeads γ) μ ∧ ∀ᵐ r ∂ρ, LeftGood γ r :=
  records_aux hγ

/-- **15.A42, a record is read near the root** (`21-thin` 14-36, 89-120). Deterministic. `S` is the test of success, `Ψ` the rule: both see only the
height `b`, the field on the half-disk of radius `r` and the chord up to its exit from the ball of radius `r`. On success the rule gives the record
`B_L` of the left sector for the field `h + b`. If the banks near the root can be read, the test succeeds as soon as the chord has, before its exit,
a contact `-y < 0` with length at least `L + 1` between `-y` and `0`. -/
theorem record_local {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ (Ψ : ℝ × Fld (ballWin hWin r) × Curve → Chain (Bead γ)) (S : Set (ℝ × Fld (ballWin hWin r) × Curve)),
      Measurable Ψ ∧ MeasurableSet S ∧ ∀ (h : HField) (c : Curve) (b : ℝ), ArmGood c → LengthReadings γ h → qLen γ h c.realTrace = 0 →
        ((b, near r h, c.stub r) ∈ S →
          record γ L (sector γ 0 (RawChain.single (shift h b, fun _ : Fin 1 => c))) = Ψ (b, near r h, c.stub r)) ∧
        (BanksRead γ r h c → ∀ y : ℝ, 0 < y → realPt (-y) ∈ (c.stub r).trace →
          ENNReal.ofReal (L + 1) ≤ qLen γ (shift h b) (Ioo (-y) 0) → (b, near r h, c.stub r) ∈ S) :=
  ⟨rule γ L r, test γ L r, meas_rule γ L r, meas_test γ L r, fun _h _c _b hc hL h0 =>
    ⟨fun hS => rule_eq ⟨hc.simple, hc.chord⟩ hr hr' hS,
      fun hb _y hy hyk hlen => test_mem ⟨hc.simple, hc.chord⟩ hr hr' hL h0 hb hy hyk hlen⟩⟩

end MoT.S15A4
