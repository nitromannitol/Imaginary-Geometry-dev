import IGBlueprint.Lib.N27_3PanelDefs
import IGBlueprint.Lib.N27_3CapWitness

/-!
The data of one countable choice used to prove the boundary limit of the saved mean along a flank.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1.Q025 IGBlueprint.Lib.N27_1.Q025.Items

variable {k : ℝ} {Ω : Type} [MeasurableSpace Ω]

/-- What one countable choice of opening, nest, stage and half disk has to satisfy at the flank
point `t` of the spot `i`, for a flank of winding `j` and radius at least `ρ₁`. -/
def MeanGood (k : ℝ) (d : Background) (z : Fin 2 → ℂ) (γ : Ω → Fin 2 → Ray) (c : CutCode)
    (R : Ω → Store d.U) {U' : Window} {a : ℂ} {ρ : ℝ} {S : DiskSheet (U := d.U) z c U' a ρ}
    {sw : Bool} {pole : ℂ} (K : HalfSheet S sw pole)
    (F : Fin 2 → ℚ × ℚ → Store d.U → ℂ → ℂ) (A : Fin 2 → ℚ × ℚ → Store d.U → ℂ → ℝ)
    (i : Fin 2) (j : ℤ) (ρ₁ : ℝ) (n : ℚ × ℚ) (N : Nest) (m : ℕ) (r₀ x₀ x1 r1 : ℚ) (x : Ω)
    (t : ℝ) : Prop :=
  let U := around d.U (z i)
  let b := γ x i m
  let s : ℝ := ((c i).1 : ℝ)
  let o : Opening := ⟨b.lifted (Seed.flow k 0 0).ρ ((c i).1), ⟨n.1, n.2⟩, r₀, x₀⟩
  s < Ray.endTime U (γ x i) m ∧ o.usable N ∧ o.unforced ∧
  ((Seed.flow k 0 0).ρ = 0 ∨ baseLaunch.matchesOn N k o.model) ∧
  MapsTo (localCoord (b.inv ((c i).1)) ∘ o.f)
    (closure (points N.outer.inside)) (points (exhauster U m)) ∧
  LaunchFlank b s k (fun w => K.m (R x, (spot sw i : ℂ) + w) - z i)
    (fun w => K.arg (R x, (spot sw i : ℂ) + w)) j ρ₁ ∧
  ∃ q : ℂ → ℂ, ∃ r : ℝ, CollarMap q r ∧
    (∀ u ∈ H, q u = o.inv (b.jCoord s (K.m (R x, (spot sw i : ℂ) + u) - z i))) ∧
    closure (points N.outer.inside) ⊆ q '' (H ∪ Complex.ofReal '' Ioo (-r) r) ∧
    (∀ u ∈ H, F i n (R x) (q u) = u) ∧ Lift (q '' H) (F i n (R x)) (A i n (R x)) ∧
    Tendsto (A i n (R x)) (𝓝[q '' H] 0) (𝓝 0) ∧
    0 < (r1 : ℝ) ∧
    MapsTo (fun w => w + ((x1 : ℝ) : ℂ)) (points (hCap (2 * (r1 : ℝ))))
      (points N.middle.inside) ∧
    r ≤ ρ₁ ∧ t ∈ Ioo (-r) r ∧ (q t).re ∈ Ioo ((x1 : ℝ) - r1) ((x1 : ℝ) + r1)

end IGBlueprint.Lib.N27_3
