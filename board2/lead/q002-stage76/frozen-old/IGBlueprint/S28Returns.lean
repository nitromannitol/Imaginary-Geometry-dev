import IGBlueprint.S27Common
import IGBlueprint.S27Arrival
import IGBlueprint.S25Fields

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

/-- 28.2. The two-visit rule uses local arcs even at a multiple
physical visit. The two indices select the same argument window.
No requirement that the physical visits themselves be fresh. -/
theorem n28_2 (p : Seed) (hp : p.good) (hk : p.q < 4) (hc : p.ρ < avoid p.q) :
    representsReturns p ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray),
      RayFamily b p P (fun _ => 0) θ h γ →
      ∀ (O : Window) (l : Sheet), O ≤ b.U → l.z = 0 → l.«over» O →
      ∀ T, Typical p.q T →
      ∀ᵐ x ∂P, ∀ (m n : ℤ) (s t : ℝ),
        let a := Passage.fromRay b.U 0 (γ x 0) p (θ 0) m
        let c := Passage.fromRay b.U 0 (γ x 1) p (θ 1) n
        a.pairedAt c s t → a.pos s ∈ points O →
        l.marked b.U (γ x 0) s m → l.marked b.U (γ x 1) t n →
          LocalRule p.q T (l.field O p (h x)) a c s t := by
  sorry

end IGBlueprint
