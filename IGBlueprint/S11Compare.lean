import IGBlueprint.Rectangles

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace Comparison

variable {n : ℕ}

def bankMeans (C : Comparison n) (k : ℝ) (ok : Set Curve)
    (m : Bool → Curve → ℂ → ℝ) : Prop :=
  ∀ t : Bool,
    let P := C.A t
    let R := (paired k P.d.w).restrict
      {x | P.confined C.S x.1 ∧ P.read C.S x.1 ∈ C.keep}
    ∃ K : Curve → Measure HField,
      Given R (fun x => P.read C.S x.1) Prod.snd K ∧
      ∀ c ∈ ok,
        let U := H \ pt ⁻¹' (c.map P.core).trace
        Harmonic U (m t c) ∧
        ∀ φ : Test hWin, tsupport φ ⊆ U →
          Integrable (fun h : HField => h φ) (K c) ∧
          (∫ h : HField, h φ ∂K c) = ∫ z, m t c z * φ z

/-- Compare at all accesses inside the observation window, including the
two banks of a slit. The outer edge of the window is a free cutoff. -/
def bankMatch (k : ℝ) (Z : Region) (P Q : Partition n) (c e : Curve)
    (m m' : ℂ → ℝ) : Prop :=
  let T := localCoord (InverseOn Q.d.f half ∘ P.d.f)
  let D := H ∩ (P.d.f ∘ pt) ⁻¹' interior Z
  let V := D \ pt ⁻¹' (c.map P.core).trace
  let W := (H ∩ (Q.d.f ∘ pt) ⁻¹' interior Z) \ pt ⁻¹' (e.map Q.core).trace
  BijOn T V W ∧
  ∃ a : ℂ → ℝ, Lift D T a ∧
    let same := fun (U : Set ℂ) (h h' : ℂ → ℝ) =>
      let b := fun z => h z - h' (T z) + chi k * a z
      Harmonic U b ∧
      ∀ u ∈ closure (pt '' U) \ pt '' U, P.d.f u ∈ interior Z →
        Tendsto b (comap pt (𝓝 u) ⊓ 𝓟 U) (𝓝 0)
    same D (P.d.w.mean k) (Q.d.w.mean k) ∧ same V m m'

end Comparison

/-- 11.1. One choice of versions and full-measure sets works for all
distances. As usual, a confinement of probability zero gives the zero
measure on each side. The physical band length and the number of wall
contacts are absent from the constants. -/
theorem n11_1 (k δ B : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (n N : ℕ) :
    ∃ (M : ℝ) (g : Comparison n → Curve → ℝ) (ok : Comparison n → Set Curve)
      (m : Comparison n → Bool → Curve → ℂ → ℝ),
    0 < M ∧
    (∀ C : Comparison n, C.valid N B δ →
      logDensity (C.law k true) (C.law k false) (g C) ∧
      C.bankMeans k (ok C) (m C) ∧
      MeasurableSet (ok C) ∧ (∀ᵐ c ∂C.law k false, c ∈ ok C) ∧
      ∀ c ∈ ok C, |g C c| ≤ M) ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
    ∀ C : Comparison n, C.valid N B δ → ∀ c ∈ ok C,
      (Disjoint (C.before.physical c).trace (C.before.nearby R) → |g C c| < ε) ∧
      ∀ E : Comparison n, E.valid N B δ → C.agrees E R → ∀ e ∈ ok E,
        OrderedMatch (C.before.nearby R) (C.before.physical c) (E.before.physical e) →
        (∀ t, Comparison.bankMatch k (C.before.nearby R) (C.A t) (E.A t)
          c e (m C t c) (m E t e)) →
          |g C c - g E e| < ε := by
  sorry

end IGBlueprint
