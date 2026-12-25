import MoTWeld.Dictionary
import MoTWeld.SlitBead
import MoTWeld.StripChart
import MoT.LevDriftDef
import MoT.S13C0Def

/-!
# The objects of the proof of 76.2 and 76.3

The range of the weights and the drift of a bead; the point measure of a sequence of labelled beads; the two boundary lengths of a bead and the
properties of their jump measure; the densities of the two total lengths; what is used of a thin cone which is cut by an independent curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld

open MoT.Anc

/-- The range of 76.2 and 76.3. -/
def Rng (γ W : ℝ) : Prop := γ ∈ Ioo 0 2 ∧ W ∈ Ioo 0 (γ ^ 2 / 2)

/-- The drift of a bead. -/
def dr (γ W : ℝ) : ℝ := γ / 2 - W / γ

/-! ## The Poisson collection -/

/-- The labelled fields of a bead sequence, as a point measure. -/
def points₇₆ (D : BeadSequence) : Measure (ℝ × Fld quantumStrip) := Measure.sum fun n => Measure.dirac ((D n).1, (D n).2.field)

/-- The two lengths of a strip field. -/
def lens (γ : ℝ) (k : Fld quantumStrip) : ℝ × ℝ :=
  ((stripLengthLimit γ (stripShore k .left) univ).toReal, (stripLengthLimit γ (stripShore k .right) univ).toReal)

/-- The scalar product. -/
def dot (ξ z : ℝ × ℝ) : ℝ := ξ.1 * z.1 + ξ.2 * z.2

/-- What the jump measure of the two lengths satisfies, with `α = 1 - 2W/γ²`. -/
structure Jumps (α : ℝ) (Λ : Measure (ℝ × ℝ)) : Prop where
  pos : ∀ᵐ z ∂Λ, 0 < z.1 ∧ 0 < z.2
  small : ∫⁻ z, ENNReal.ofReal (min 1 (z.1 + z.2)) ∂Λ < ⊤
  scale : ∀ t : ℝ, 0 < t → Λ.map (fun z => (t * z.1, t * z.2)) = ENNReal.ofReal (t ^ α) • Λ
  ratio : ∀ a b : ℝ, 0 < a → a < b → 0 < Λ {z | a * z.2 < z.1 ∧ z.1 < b * z.2}

/-! ## The cut cone -/

/-- What is used of a sample of cone and curve. `n ↦ e n` enumerates the occupied entries of the list `d`. -/
structure SeamSample (γ : ℝ) (q : Dec ⊤ 1) (d : CutData) (e : ℕ → ℕ) (τ : ℕ → ℝ) (l : ℕ → ℝ) : Prop where
  cut : IsSlitCut γ q d
  geo : Sk16.SlitGeometry (q.2 0) d
  start : (q.2 0).start = pt 0
  finish : (q.2 0).finish = pole
  len : Sk16.SlitLengths γ d
  shores : shoreLen γ d .left = shoreLen γ d .right
  ends : ∀ m, (d.out m).isSome → ∀ s, 0 < (d.piece m).a s ∧ (d.piece m).b s < 1
  enum : BijOn e univ {m | (d.out m).isSome}
  label : ∀ n, 0 < l n
  order : ∀ n k, l n < l k ↔ lab d.out (e n) < lab d.out (e k)
  read : ∀ n s, ((slitBead γ (d.piece (e n)) q.1 (τ n)).length γ s).map (fun y => Real.exp (τ n + s.sign * y)) =
    bankLen γ (fieldAt d.out (e n)) s
  fin : ∀ n s, bankTotal γ (fieldAt d.out (e n)) s < ⊤

/-- A cone of weight `W` in any embedding with an independent curve. -/
structure ConeCurve (γ W : ℝ) {Ω : Type} [MeasurableSpace Ω] (R : Measure Ω) (h : Ω → PlaneField) (c : Ω → Curve) : Prop where
  prob : IsProbabilityMeasure R
  cone : HasLawOn R (fun ω => DSphere.mk γ (h ω, (Fin.elim0 : Fin 0 → Curve))) (cone γ W)
  curve : HasLawOn R (fun ω => (h ω, fun _ : Fin 1 => c ω)) ((R.map h).prod (oneCurve (wpTrace (γ ^ 2) (W - 2) 0)))



/-- `q` is a family of densities, jointly continuous in the time `T > 0` and the place, of the probability measures on the quadrant with the
characteristic function `exp (-T ∫ (1 - e^{iξ·z}) dΛ)`. -/
def Densities (Λ : Measure (ℝ × ℝ)) (q : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn (fun x : ℝ × (ℝ × ℝ) => q x.1 x.2) (Ioi 0 ×ˢ univ) ∧
    ∀ (T : ℝ) (μ : Measure (ℝ × ℝ)), 0 < T → IsProbabilityMeasure μ →
      (∀ ξ, ∫ z, cis (dot ξ z) ∂μ = Complex.exp (-(T * ∫ z, (1 - cis (dot ξ z)) ∂Λ))) → (∀ᵐ z ∂μ, 0 ≤ z.1 ∧ 0 ≤ z.2) →
        μ = weight volume (q T)

end MoT.Weld
