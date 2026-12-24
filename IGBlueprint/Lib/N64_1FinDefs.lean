import IGBlueprint.S64TurnData
import IGBlueprint.S60LapData
import IGBlueprint.S62JumpsData
import IGBlueprint.Lib.N60_3FinDefs
import IGBlueprint.Lib.N58_1FinDefs
import IGBlueprint.Lib.N57_2FinCov

/-!
# Node 64.1: the statement, and the steps

Only one listed input is used: 35.3 (`Open35_3`). 58.1, 60.2 and 63.7 are not inputs: the proof of 60.2 from 35.3 is used, and the proved
step `clearStep` of 58.1. In place of 63.7 the law of the unsigned field (`LawStep` of 51.1) is enough.

The proof. `T` is the time of the full fusion, `L` the lifted tip `radialCoverTip` (`exp (i L t)` is the tip), `F_t` the lifted inverse chart.
* `LogStep` (plane): if a path and an arc on the boundary of its complement leave a boundary point accessible from `0`, the
  logarithm along the path and the one along the arc fit together at common points.
* `SignStep`: shortly before `T`, at a time `t`, the rest of the path lands at an angle `θ` of the chart at `t`, over a point `ξ` which is still
  accessible. For gaps which go to `0` we have `W_t < ξ < θ < W_t + 2π`. `LogStep` for the arc from `θ` to `W_t + 2π` gives `L T = L p + 2π`
  for an earlier visit `p` of the end point. The other side is the same with the other sign.
* `MinusStep`: the two birth visits in the cover are `L p` and `L T`.
* `LapStep`: the perimeter of the side `s` in the cover: its end minus its start is `-s.sign * 2π`.
* `HeightStep`: the unsigned field has the constant boundary value of its side, by the law of 51.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_1Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Fusion (Γ oldShape oldBanks oldLap rootRay turned)
export IGBlueprint (radialTarget)
export IGBlueprint.Lib.N36_2Fin (Open35_3)
export IGBlueprint.Fusion (old birthTimes rPlus rMinus oneTurn)
export IGBlueprint.Fusion (perimeter perimeterWord)

/-! ### The statement -/

section Rep

/-- **64.1**. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K)
    (_hw : w.branching K) (_hu : u ∈ H),
    ∀ᵐ g ∂w.field K, turned (fusedAt K w g u)

end Rep

/-! ### The steps -/

section Steps

open IGBlueprint.Lib.N49_3Fin (Run)
open IGBlueprint.Lib.N23_1 (radialCoverTip)
open IGBlueprint.Lib.N62_7Fin (up)

/-- **Two logarithms with a common free point** (plane). `P` is a logarithm along a path, `Q` one along an arc; `0` is joined off both to a
point of the unit circle which is on neither. Then the differences of `P` and of `Q` agree between common points. -/
def LogStep : Prop := ∀ (P Q : ℝ → ℂ) (a c e x : ℝ) (U : Set ℂ), 0 ≤ a → c ≤ e → ContinuousOn P (Icc 0 a) → ContinuousOn Q (Icc c e) →
  let A := (fun s => Complex.exp (P s)) '' Icc 0 a ∪ (fun y => Complex.exp (Q y)) '' Icc c e
  (∀ z ∈ A, ‖z‖ ≤ 1) → IsPreconnected U → U ⊆ D \ A → (0 : ℂ) ∈ U → cis x ∉ A → cis x ∈ closure U →
    ∀ s ∈ Icc 0 a, ∀ s' ∈ Icc 0 a, ∀ y ∈ Icc c e, ∀ y' ∈ Icc c e, Complex.exp (P s) = Complex.exp (Q y) →
      Complex.exp (P s') = Complex.exp (Q y') → P s' - P s = Q y' - Q y

/-- **The sign of the last turn** (deterministic). -/
def SignStep : Prop := ∀ (a : CircleWord) (r : Radial), a.data ≠ [] → (∀ i, a.offset i = 0) → (∀ t, Monotone fun i => r.gap a i t) →
  Run a r → N58_1Fin.Clear a r → ∀ p < r.firstFull a, r.tip p = r.tip (r.firstFull a) →
    ((∀ i, r.gap a i (r.firstFull a) = 0) → radialCoverTip r.W (r.firstFull a) = radialCoverTip r.W p + 2 * π) ∧
      ((∀ i, r.gap a i (r.firstFull a) = fullTurn) → radialCoverTip r.W (r.firstFull a) = radialCoverTip r.W p - 2 * π)

/-- The place in the cover of the tip at the time `t`. -/
def spot (d : Fusion) (t : ℝ≥0) : Sph := up (Complex.I * (radialCoverTip (Fusion.r d).W t - radialCoverTip (Fusion.r d).W 0))

/-- **The two birth visits in the cover** (deterministic). -/
def MinusStep : Prop := ∀ d : Fusion, d.u ∈ H → Run d.a (Fusion.r d) → (Fusion.r d).W 0 = 2 * d.u.arg → 0 < Fusion.time d → oneTurn d →
  ∃ p < Fusion.time d, (Fusion.r d).tip p = (Fusion.r d).tip (Fusion.time d) ∧ rMinus d = spot d p ∧ rPlus d = spot d (Fusion.time d)

/-- **The perimeter in the cover** (deterministic). -/
def LapStep : Prop := ∀ (d : Fusion) (s : Side) (I : Curve) (p : ℝ≥0), d.u ∈ H → Run d.a (Fusion.r d) → (Fusion.r d).W 0 = 2 * d.u.arg →
  I.trace ⊆ closure half \ {pt 0} → I.start = spot d (Fusion.time d) → I.finish = spot d p → I.map (coverIn d.u) = perimeter d s →
    radialCoverTip (Fusion.r d).W (Fusion.time d) = radialCoverTip (Fusion.r d).W p + s.sign * (2 * π)

/-- **The boundary value of the unsigned field.** -/
def HeightStep : Prop := Open35_3 → ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ᵐ g ∂w.field K,
  let d := fusedAt K w g u
  boundaryValue (Fusion.unsigned d) univ ((Fusion.side d).rootHeight K)

end Steps

end IGBlueprint.Lib.N64_1Fin
