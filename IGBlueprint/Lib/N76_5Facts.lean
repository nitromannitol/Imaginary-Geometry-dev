import IGBlueprint.S76WeldingData

/-! Three facts from the proof of Lemma 76.4 which Lemma 76.5 uses and `n76_4` does not state.
Statements only; nothing here is proved. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.N765

/-- Density, against the unconditioned wedge, of the prefix through `s` of the bridge of duration
`T` ending at `b`. At `b = (ℓ,ℓ)` this is the density in `bridgeBeads`. -/
def prefixDensity (γ : ℝ) (q : ℝ → ℝ × ℝ → ℝ) (T s : ℝ) (b : ℝ × ℝ) (D : BeadSequence) : ℝ :=
  q (T-s) (b - beadTotals γ D (Ioo 0 s)) / q T b

/-- **(a)** Prefix continuity in total variation in the end point of the bridge. -/
def PrefixContinuity : Prop :=
  ∀ (γ W T s : ℝ), γ ∈ Ioo 0 2 → W ∈ Ioo 0 (γ^2/2) → 0 < T → s ∈ Ioo 0 T →
  ∀ (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ),
    quantumWedge γ W P → hasBeadDensities γ P q →
    ∀ b₀ : ℝ × ℝ, 0 < b₀.1 → 0 < b₀.2 →
      (∀ᶠ b in 𝓝 b₀, IsProbabilityMeasure (weight P (prefixDensity γ q T s b))) ∧
      Tendsto (fun b => ∫⁻ D, ENNReal.ofReal
          |prefixDensity γ q T s b D - prefixDensity γ q T s b₀ D| ∂P)
        (𝓝 b₀) (𝓝 0)

/-- `E` carries the welding of the bridge `D` with seam `A`: the body of `diagonalWeld`. -/
def weldsWith (γ ℓ : ℝ) (D : BeadSequence) (T : ℝ) (A : Curve) (E : ℕ → QuantumBead) : Prop :=
  (∀ n, (D n).1 ∈ Ioo 0 T →
    let B := E n
    B.field = (D n).2.field ∧
    B.geometry A) ∧
  orderedBeads D E (Ioo 0 T) A ∧
  bridgeShore γ D E T .left = bridgeShore γ D E T .right ∧
  (bridgeShore γ D E T .left) univ = ENNReal.ofReal ℓ ∧
  let c := fun t => (bridgeShore γ D E T .left (Icc 0 t)).toReal
  ContinuousOn c unitInterval ∧ StrictMonoOn c unitInterval ∧ c 0 = 0 ∧ c 1 = ℓ ∧
  clockQuotient γ D (Ioo 0 T) unitInterval A c ∧
  ∃ t ∈ Ioo (0 : ℝ) 1, A.run t = pt 1 ∧
    (bridgeShore γ D E T .left (Icc 0 t)).toReal = ℓ/2

/-- `weldsWith` is a copy of the definition in `diagonalWeld`. -/
example (γ ℓ : ℝ) (D : BeadSequence) (T : ℝ) (A : Curve) :
    diagonalWeld γ ℓ D T A ↔ A ∈ properCurves ∧ ∃ E, weldsWith γ ℓ D T A E := Iff.rfl

/-- The crosscut of a bead from the right shore point `yR` to the left shore point `yL` (bank
parameters): the image of a straight segment of the strip. -/
def overlapLoop (B : QuantumBead) (yL yR : ℝ) : Set Sph :=
  (fun r : ℝ => B.strip (pt ((1-(r:ℂ))*(yR:ℂ) + (r:ℂ)*(-(yL:ℂ) + π*Complex.I)))) '' Icc 0 1

/-- The seam clock `x` lies on both shores of the bead `n`, at the shore points `yL`, `yR`. -/
def OverlapAt (γ : ℝ) (D : BeadSequence) (n : ℕ) (x yL yR : ℝ) : Prop :=
  x = (beadTotals γ D (Ioo 0 (D n).1)).1 + ((D n).2.length γ .left (Ioi yL)).toReal ∧
  x = (beadTotals γ D (Ioo 0 (D n).1)).2 + ((D n).2.length γ .right (Iio yR)).toReal

/-- The field `g` on the chart domain `V` is the field `k` of the image chart pulled back by `f`,
seam clocks being multiplied by `lam`. Tested away from the initial tip. -/
def FieldAgrees (γ lam : ℝ) (f : SphereMap) (V : Region) (g k : PlaneField) : Prop :=
  PullAdd (V := win {z : ℂ | pt z ∈ V ∧ z ≠ 0}) (localCoord f)
    (fun z => quantumQ γ*Real.log ‖deriv (localCoord f) z‖ - 2/γ*Real.log lam)
    k (restrictField (win {z : ℂ | pt z ∈ V ∧ z ≠ 0}) g)

/-- **(b1)** Overlap loops of the diagonal sphere whose initial sides exhaust the plane. -/
def ExhaustingLoops : Prop :=
  ∀ (γ W T ℓ : ℝ), γ ∈ Ioo 0 2 → W ∈ Ioo 0 (γ^2/2) → T ∈ Icc 1 2 → ℓ ∈ Icc 1 2 →
  ∀ (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ),
    quantumWedge γ W P → hasBeadDensities γ P q →
  ∀ R, bridgeBeads γ T ℓ P q R →
  ∀ A : BeadSequence → Curve, (∀ᵐ D ∂R, diagonalWeld γ ℓ D T (A D)) →
  ∀ᵐ D ∂R, ∀ E, weldsWith γ ℓ D T (A D) E →
    ∃ (n : ℕ → ℕ) (x yL yR : ℕ → ℝ),
      (∀ k, (D (n k)).1 ∈ Ioo 0 T) ∧ StrictMono (fun k => (D (n k)).1) ∧
      Tendsto (fun k => (D (n k)).1) atTop (𝓝 T) ∧
      (∀ k, OverlapAt γ D (n k) (x k) (yL k) (yR k)) ∧
      let U := fun k => connectedComponentIn (overlapLoop (E (n k)) (yL k) (yR k))ᶜ (pt 0)
      (∀ k, closure (U k) ⊆ U (k+1)) ∧ (⋃ k, U k) = {pole}ᶜ ∧
      ∀ k m, (D m).1 ∈ Ioo 0 T →
        ((D m).1 < (D (n k)).1 → (E m).openDisk ⊆ U k) ∧
        ((D (n k)).1 < (D m).1 → Disjoint (E m).openDisk (closure (U k)))

/-- **(b2)** The diagonal sphere carries a field, and its chart agrees with the chart of a cone
with the same prefix on the initial side of every overlap loop of that prefix. The full set `G` of
cone samples is chosen before the duration, the length and the bridge. -/
def InitialSideAgreement : Prop :=
  ∀ (γ W : ℝ), γ ∈ Ioo 0 2 → W ∈ Ioo 0 (γ^2/2) →
  ∀ (P : Measure (C(ℝ, ℝ) × PlaneField)), thinCone γ W P →
  ∀ D : (Curve × C(ℝ, ℝ) × PlaneField) → BeadSequence,
    let J := (zipperOrientedLaw γ W).prod P
    AEMeasurable D J →
    (∀ᵐ x ∂J, weldedSeam γ (D x) x.1) →
    (∀ᵐ x ∂J, ∀ n, ((D x n).2).resolve γ x.1 x.2.2) →
    quantumWedge γ W (J.map D) →
  ∃ G : Set (Curve × C(ℝ, ℝ) × PlaneField), (∀ᵐ x ∂J, x ∈ G) ∧
  ∀ (T ℓ : ℝ), T ∈ Icc 1 2 → ℓ ∈ Icc 1 2 →
  ∀ q, hasBeadDensities γ (J.map D) q →
  ∀ R, bridgeBeads γ T ℓ (J.map D) q R →
  ∀ A : BeadSequence → Curve, (∀ᵐ D' ∂R, diagonalWeld γ ℓ D' T (A D')) →
  ∃ H : Set BeadSequence, (∀ᵐ D' ∂R, D' ∈ H) ∧
    ∀ D' ∈ H, ∀ E, weldsWith γ ℓ D' T (A D') E → ∃ h : PlaneField,
      NegSobolev (1/8) (restrictField (win {z : ℂ | z ≠ 0}) h) ∧
      (∀ n, (D' n).1 ∈ Ioo 0 T → (E n).pullsField γ (A D') h) ∧
      ∀ x ∈ G, ∀ s ∈ Ioo 0 T, bridgeConfiguration s (D x) = bridgeConfiguration s D' →
      ∀ (m n : ℕ) (x₀ yL yR : ℝ), (D' m).1 < s → (D x n).1 = (D' m).1 →
        OverlapAt γ D' m x₀ yL yR →
        let U' := connectedComponentIn (overlapLoop (E m) yL yR)ᶜ (pt 0)
        let U := connectedComponentIn (overlapLoop (D x n).2 yL yR)ᶜ (pt 0)
        ∃ f : SphereMap, IsUniformization f U' U ∧ f (pt 0) = pt 0 ∧
          (∀ k i, (D' k).1 = (D x i).1 → (D' k).1 ≤ (D' m).1 → ∀ z ∈ closure stripArea,
            (E k).strip (pt z) ∈ closure U' → f ((E k).strip (pt z)) = (D x i).2.strip (pt z)) ∧
          FieldAgrees γ 1 f U' h x.2.2

/-- **(c)** Two completions with the same beads past an overlap loop agree there up to a conformal
change. Lengths of the second are `lam` times those of the first and the two offsets of the shores
are in the same ratio. -/
def TailAgreement : Prop :=
  ∀ (γ W : ℝ), γ ∈ Ioo 0 2 → W ∈ Ioo 0 (γ^2/2) →
  ∀ (P : Measure (C(ℝ, ℝ) × PlaneField)), thinCone γ W P →
  ∀ D : (Curve × C(ℝ, ℝ) × PlaneField) → BeadSequence,
    let J := (zipperOrientedLaw γ W).prod P
    AEMeasurable D J →
    (∀ᵐ x ∂J, weldedSeam γ (D x) x.1) →
    (∀ᵐ x ∂J, ∀ n, ((D x n).2).resolve γ x.1 x.2.2) →
    quantumWedge γ W (J.map D) →
  ∃ G : Set (Curve × C(ℝ, ℝ) × PlaneField), (∀ᵐ x ∂J, x ∈ G) ∧
    ∀ x ∈ G, ∀ x' ∈ G, ∀ lam : ℝ, 0 < lam → ∀ (n₀ n₀' : ℕ) (σ : ℕ → ℕ),
      BijOn σ {n | (D x n₀).1 ≤ (D x n).1} {n | (D x' n₀').1 ≤ (D x' n).1} → σ n₀ = n₀' →
      (∀ n k, (D x n₀).1 ≤ (D x n).1 → (D x n).1 < (D x k).1 →
        (D x' (σ n)).1 < (D x' (σ k)).1) →
      (∀ n, (D x n₀).1 ≤ (D x n).1 → (D x' (σ n)).2.field =
        (D x n).2.field + regular quantumStrip (fun _ => 2/γ*Real.log lam)) →
      (let a := beadTotals γ (D x) (Ioo 0 (D x n₀).1)
       let a' := beadTotals γ (D x') (Ioo 0 (D x' n₀').1)
       a'.1 - a'.2 = lam*(a.1 - a.2)) →
      ∀ x₀ yL yR : ℝ, OverlapAt γ (D x) n₀ x₀ yL yR →
        let V := connectedComponentIn (overlapLoop (D x n₀).2 yL yR)ᶜ pole
        let V' := connectedComponentIn (overlapLoop (D x' n₀').2 yL yR)ᶜ pole
        ∃ f : SphereMap, IsUniformization f V V' ∧ f pole = pole ∧
          (∀ n, (D x n₀).1 ≤ (D x n).1 → ∀ z ∈ closure stripArea,
            (D x n).2.strip (pt z) ∈ closure V →
              f ((D x n).2.strip (pt z)) = (D x' (σ n)).2.strip (pt z)) ∧
          FieldAgrees γ lam f V x.2.2 x'.2.2

end IGBlueprint.N765
