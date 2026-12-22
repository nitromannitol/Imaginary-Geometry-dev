import IGBlueprint.RayFamilies
import IGBlueprint.S24Coordinate
import IGBlueprint.S28GraphData
import Mathlib.Probability.ProductMeasure

/-!
# Node 27.5: local readings of ordinary exit paths (statement)

`LocalRead k ν T`: one jointly measurable map `T z B O : Fld O → [0,1] → Curve` samples, from an independent
label with law `ν`, the path of the ordinary ray from `z` up to its exit from `B`, given the field in
`O ⊃⊃ B`, in every proper domain and for every angle (`one`, `fam`); the rays of an ordinary family use
independent labels (`fam`); the map is covariant under conformal charts (`conf`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint

/-- The path of the ray `γ` from `z` in `U` up to the exit from the window `B`, in physical coordinates. -/
def pth (U : Window) (z : ℂ) (B : Window) (γ : Ray) : Curve :=
  ((Ray.stop (around U z) (around B z) γ).exitPath (around B z)).map (translate z)

/-- An observation window `B` around `z`, inside the window `O`. -/
structure Obs (z : ℂ) (B O : Window) : Prop where
  mem : z ∈ points B
  conn : IsConnected (points B)
  inside : insideCompactly B O
  bdd : IsCompact (closure (points O))
  connO : IsConnected (points O)

/-- The image window of a chart. -/
def img (f : ℂ → ℂ) (B : Window) : Window := win (f '' points B)

/-- The constant field. -/
def cst (O : Window) (c : ℝ) : Fld O := regular O fun _ => c

/-- **Local readings of the ordinary exit paths.** -/
structure LocalRead (k : ℝ) (ν : Measure unitInterval)
    (T : ℂ → (B O : Window) → Fld O → unitInterval → Curve) : Prop where
  prob : IsProbabilityMeasure ν
  meas : ∀ z B O, Measurable (Function.uncurry (T z B O))
  per : ∀ z B O (h : Fld O) (n : ℤ) u, T z B O (h + cst O (n * period k)) u = T z B O h u
  one : ∀ {Ω : Type} [MeasurableSpace Ω] (Λ : Measure Ω) (U : Window) (z : ℕ → ℂ) (θ : ℕ → ℝ)
    (g : Ω → Fld U) (δ : Ω → ℕ → Ray), U ≠ ⊤ → OrdinaryFamily (.proper U 0) k Λ z θ g δ →
    ∀ B O : Window, Obs (z 0) B O → insideCompactly O U →
      AEMeasurable (fun x => (g x, pth U (z 0) B (δ x 0))) Λ ∧
      Λ.map (fun x => (g x, pth U (z 0) B (δ x 0))) =
        ((Λ.map g).prod ν).map fun y =>
          (y.1, T (z 0) B O (restrictField O y.1 + cst O (θ 0 * chi k)) y.2)
  fam : ∀ {Ω : Type} [MeasurableSpace Ω] (Λ : Measure Ω) (U : Window) (z : ℕ → ℂ) (θ : ℕ → ℝ)
    (g : Ω → Fld U) (δ : Ω → ℕ → Ray), U ≠ ⊤ → OrdinaryFamily (.proper U 0) k Λ z θ g δ →
    ∀ B O : ℕ → Window, (∀ i, Obs (z (i + 1)) (B i) (O i) ∧ insideCompactly (O i) U) →
      AEMeasurable (fun x => ((g x, δ x 0), fun i => pth U (z (i + 1)) (B i) (δ x (i + 1)))) Λ ∧
      Λ.map (fun x => ((g x, δ x 0), fun i => pth U (z (i + 1)) (B i) (δ x (i + 1)))) =
        ((Λ.map fun x => (g x, δ x 0)).prod (Measure.infinitePi fun _ : ℕ => ν)).map fun y =>
          (y.1, fun i => T (z (i + 1)) (B i) (O i)
            (restrictField (O i) y.1.1 + cst (O i) (θ (i + 1) * chi k)) (y.2 i))
  conf : ∀ (D : Window) (f : ℂ → ℂ) (α : ℂ → ℝ), IsSimplyConnected (points D) →
    Bornology.IsBounded (points D) → Bornology.IsBounded (f '' points D) →
    DifferentiableOn ℂ f (points D) → InjOn f (points D) → Lift (points D) f α →
    ∀ (z : ℂ) (B O : Window), Obs z B O → insideCompactly O D →
      ∀ᵐ u ∂(gffLaw (img f D) 0).map (restrictField (img f O)),
        ν.map (T (f z) (img f B) (img f O) u) =
          (ν.map (T z B O (coordField O f α (chi k) u))).map fun c => c.map (atInfinity f)

/-- The statement to be proved. -/
def HasLocalRead (k : ℝ) : Prop := ∃ ν T, LocalRead k ν T

end IGBlueprint.Lib.N27_5Fin
