import IGBlueprint.S27CommonData
import IGBlueprint.S27ArrivalData
import IGBlueprint.S25FieldsData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- An ordinary helper in a larger disk V with harmonic mean zero
before the angle shift. A typicality test may inspect the entire
absolute sample. -/
abbrev HelperTest := (V : Window) → (w : ℂ) → ℝ → Set (MaxPair (around V w))

def typicalHelper (k : ℝ) (B : HelperTest) :=
  ∀ V w θ, w ∈ points V → Greenian V → IsConnected (points V) →
    ∀ᵐ y ∂maximal (.flow k 0 0) (around V w) (fun _ => θ*chi k), y ∈ B V w θ

def helperAt {U : Window} (h : Fld U) (γ : Ray) (p : Seed) (θ s : ℝ)
    (j : ℤ) (z : ℕ → ℂ) (B : HelperTest) :=
  let a := Passage.fromRay U 0 γ p θ j
  let β := θ + j*p.r/p.σ
  ∃ (V O : Window) (l : Sheet) (i : ℕ),
    Greenian V ∧ IsConnected (points V) ∧ insideCompactly V U ∧
    insideCompactly O V ∧ IsConnected (points O) ∧ l.z = 0 ∧ l.«over» V ∧
    l.marked U γ s j ∧ z i ∈ points O ∧
    ∃ y ∈ B V (z i) β,
      let c := Passage.ray V (z i) y.1 p.q β
      moveField O (-(z i)) (-β*chi p.q) y.2 = l.field O p h ∧
      ∃ r t u v, r < s ∧ s < t ∧ Icc r t ⊆ a.I ∧ c.freshInterval u v ∧
        c.earlier v ⊆ points O ∧ a.agreesOn c p.q r t u v

def representsReturns (p : Seed) :=
  ∀ (b : Background), b.fits p → ∀ (P : Measure (Fld b.U × Ray)) (θ : ℝ),
    IsProbabilityMeasure P → P.map Prod.fst = b.law →
    RaySample b p P 0 θ Prod.fst Prod.snd →
    ∀ z : ℕ → ℂ, denseList b.U z →
    ∀ B : HelperTest, typicalHelper p.q B →
      ∀ᵐ x ∂P, ∀ s, Ray.live (around b.U 0) x.2 s →
        ∀ j : ℤ, helperAt x.1 x.2 p θ s j z B

end IGBlueprint
