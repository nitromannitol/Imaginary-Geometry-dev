import IGBlueprint.S31InverseData
import IGBlueprint.Lib.N31_7Fin
import IGBlueprint.Lib.N31_8Fin
import IGBlueprint.Lib.N31_9Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
variable {Ω : Type} [MeasurableSpace Ω] {U : Window}

/-- 31.7. Complete the restriction of either field on the larger disk
using the conditional whole-plane law. The distributional identity
is on the full small disk, including the interface set. -/
theorem n31_7 (P : Measure Ω) (m : ℂ → ℝ) (k θ : ℝ) (z w : ℕ → ℂ)
    (a b : TreeSample U Ω) (ha : a.valid P m k θ z w) (hb : b.valid P m k θ z w)
    (hw : range w = dyadicSeeds U) (he : a.observedAt z =ᵐ[P] b.observedAt z)
    (o : ℂ) (s : ℝ) (hs : 0 < s) (ho : insideCompactly (ballWin o (6*s)) U) :
    let V := ballWin o (4*s)
    let r := period k
    ∃ K, Given (wpField r) (fun f => f.part V) id K ∧
      ∀ᵐ x ∂P, ∀ e : Side,
        let H₀ := e.select (a.field x) (b.field x)
        let g := reduceField r (restrictField V H₀)
        ∀ᵐ f ∂K g, f.part V = g ∧ a.interfaces b w k θ x o s f.rep := by
  exact Lib.N31_7Fin.n31_7 P m k θ z w a b ha hb hw he o s hs ho

/-- 31.8. Absolute recovery from two directions at all variances
below four. In the nonintegral case even one suffices. -/
theorem n31_8 (P : Measure Ω) (m : ℂ → ℝ) (k θ : ℝ)
    (z : ℕ → ℂ) (h : Ω → Fld U) (γ : Ω → ℕ → Ray) (ha : denseRays P m k θ z h γ) :
    let Y := fun x => geometries U z (γ x)
    ((¬∃ i : ℤ, 2/(4-k) = i) → Recovers P Y h) ∧
    ∀ φ w δ, differentAngles θ φ → denseRays P m k φ w h δ →
      Recovers P (fun x => (Y x,geometries U w (δ x))) h := by
  exact Lib.N31_8Fin.n31_8 P m k θ z h γ ha

/-- 31.9. The one-angle theorem in general proper domains excludes κ = 2. -/
theorem n31_9 (P : Measure Ω) (m : ℂ → ℝ) (k θ : ℝ)
    (z : ℕ → ℂ) (h : Ω → Fld U) (γ : Ω → ℕ → Ray) (ha : denseRays P m k θ z h γ)
    (hk : k ≠ 2) :
    Recovers P (fun x => geometries U z (γ x)) h := by
  exact Lib.N31_9Fin.n31_9 P m k θ z h γ ha hk

end IGBlueprint
