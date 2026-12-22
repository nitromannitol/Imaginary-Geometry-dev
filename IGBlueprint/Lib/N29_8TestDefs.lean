import IGBlueprint.S29Support
import IGBlueprint.ForceMeans
import IGBlueprint.LensFields
import IGBlueprint.Boundary
import IGBlueprint.Laws

/-! The conditional field tests of node 29.8, word for word as in the compiled root. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_8

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

def Tests (Q : Measure Ω) (p : Seed) (d : ℝ) (Y : Ω → HField)
    (X : Ω → HalfPath) (W : Ω → ℝ≥0 → ℝ) (R : Ω → ℝ≥0)
    (E : Set Ω) (G : MeasurableSpace Ω) : Prop :=
  letI := mΩ
  let A := fun x => if x ∈ E then (X x).exterior (R x) else ∅
  G ≤ mΩ ∧ ProjectionTest Q G Y (coneHeights p d).mean A ∧
  ∀ φ : HTest, Known Q G {x | tsupport φ ⊆ A x} ∧
    ∀ᵐ x ∂Q, tsupport φ ⊆ A x →
      condExp G Q (fun y => cis (Y y φ)) x =
        charGaussian (∫ z, (X x).forceMean p.q (coneWord p d) (-lam p.q+d)
          (R x) (W x (R x)) 0 z * φ z) (greenCov (A x) φ φ)

def Clock (Q : Measure Ω) (p : Seed) (d : ℝ) (c : Ω → Curve) (Y : Ω → HField)
    (F : Filtration ℝ≥0 mΩ) (X : Ω → HalfPath) (W : Ω → ℝ≥0 → ℝ) : Prop :=
  GFF Q Y (coneHeights p d).mean ∧ F.IsRightContinuous ∧
  (∀ t, Measurable[F t] fun x => (X x).η t) ∧
  ∀ᵐ x ∂Q, (X x).valid ∧ Function.Injective (X x).η ∧ (X x).driven (W x) ∧
    (∀ t, W x t ∈ Icc ((X x).edge .left t) ((X x).edge .right t)) ∧
    c x = completedTrace (X x).η ⊤

def Mesh (Q : Measure Ω) (p : Seed) (d : ℝ) (Y : Ω → HField)
    (F : Filtration ℝ≥0 mΩ) (X : Ω → HalfPath) (W : Ω → ℝ≥0 → ℝ) : Prop :=
  ∀ T : Ω → ℝ≥0∞, ∀ hT : IsStoppingTime F T, (∀ᵐ x ∂Q, T x < ⊤) →
    ∃ (R : ℕ → Ω → ℝ≥0) (E : ℕ → Set Ω) (G : ℕ → MeasurableSpace Ω),
      (∀ᵐ x ∂Q, (∀ᶠ n in atTop, x ∈ E n ∧ (T x).toNNReal < R n x) ∧
        Tendsto (fun n => R n x) atTop (𝓝 (T x).toNNReal)) ∧
      ∀ n, (∀ B : Set Ω, MeasurableSet[hT.measurableSpace] B → Known Q (G n) (E n ∩ B)) ∧
        Tests Q p d Y X W (R n) (E n) (G n)

def Optional (Q : Measure Ω) (p : Seed) (d : ℝ) (Y : Ω → HField)
    (F : Filtration ℝ≥0 mΩ) (X : Ω → HalfPath) (W : Ω → ℝ≥0 → ℝ) : Prop :=
  ∀ T : Ω → ℝ≥0∞, ∀ hT : IsStoppingTime F T, (∀ᵐ x ∂Q, T x < ⊤) →
    Tests Q p d Y X W (fun x => (T x).toNNReal) univ hT.measurableSpace

end IGBlueprint.Lib.N29_8
end
