import IGBlueprint.S31InverseData
import IGBlueprint.S37TwoData
import IGBlueprint.Walk

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Interior ordinary graphs in a finite boundary field. The same
absolute chart and angle convention is used on both sides. -/

def HalfVersion (k θ : ℝ) (b : Steps) (z : ℂ) (F : HField → Ray) :=
  Measurable F ∧ RaySample (.proper hWin b.mean) (.flow k 0 0) b.law z θ id F

def halfRay (k θ : ℝ) (b : Steps) (z : ℂ) := Classical.epsilon (HalfVersion k θ b z)

def halfPath (k θ : ℝ) (b : Steps) (z : ℂ) (h : HField) :=
  Ray.limitPath hWin z (halfRay k θ b z h)

def boundarySample (k θ : ℝ) (b : Steps) (h : HField) :=
  sampleStage (k,b.word k 0 θ,shift h (θ*chi k))

def Stage.interiorPieces (a : Stage) (f : SphereMap) (codes : ℕ → OpenPath) :=
  ∀ r u v : ℝ≥0, r < u → u < v → (v : ℝ≥0∞) < a.life →
    a.η '' Icc r v ⊆ H → ∀ O ∈ 𝓝 (a.η r),
      ∃ i n, ∃ s ∈ Ioo r u, ∃ d : Curve,
        d.Nontrivial ∧ d.trace ⊆ f '' (pt '' (O ∩ H)) ∧ d.finish = f (pt (a.η s)) ∧
        (d.join (((a.segment v).after (a.segment s)).map f)).Prefix (codes i n)

/-- The old physical codes are sampled before disintegration.
Their prefix comparison only uses a part wholly inside this cell. -/
def conditionalHelpers (k θ : ℝ) :=
  ∀ {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    (P : Measure Ω) (B : Background) (H₀ : Ω → Fld B.U)
    (z : ℕ → ℂ) (γ : Ω → ℕ → Ray) (old : Ω → Y) (Q : Y → Measure Ω)
    (b : Y → Steps) (f : Y → SphereMap) (arg : Y → ℂ → ℝ) (h : Ω → HField),
    SameField B k P z (fun _ => θ) H₀ γ → denseList B.U z →
    Given P old id Q → AEMeasurable h P →
    (∀ᵐ y ∂P.map old,
      let V := f y '' half
      IsUniformization (f y) half V ∧ V ⊆ onSphere B.U ∧
      Lift H (localCoord (f y)) (arg y) ∧ (b y).valid ∧ ((b y).word k 0 θ).ready ∧
      HasLawOn (Q y) h (b y).law ∧
      ∀ᵐ x ∂Q y, h x = coordField hWin (localCoord (f y)) (arg y) (chi k) (H₀ x)) →
    ∀ᵐ y ∂P.map old, ∀ᵐ x ∂Q y,
      (boundarySample k θ (b y) (h x)).interiorPieces (f y) (geometries B.U z (γ x))

def Ray.closedAt (U : Window) (z : ℂ) (a : Ray) (q : Curve) :=
  directedLimit atTop (a.geometry U z) q ∧ Ray.lands U z a q.finish ∧
    q.start = pt z ∧ q.finish ∈ frontier (onSphere U)

def Steps.level (b : Steps) := ∃ m, ∀ x ∉ b.changes, b.value x = m

end IGBlueprint
