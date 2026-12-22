import IGBlueprint.Lib.N30_5FinDefs

/-!
# Node 30.5, `MarkedOn`: the separate steps

`Nor P G E Y V`: on the event `E`, given `G`, the variable `Y` is normal with variance `V` and a mean which is a
function of `G`. The class of σ-algebras with this property is closed under increasing limits (`LimNor`) and under the
approximation of a stopping time by the two ends of the cells of a mesh (`MeshNor`). `CutCov` is the continuity of the
covariance along one ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_5Fin
open IGBlueprint

/-- On `E`, given `G`, the variable `Y` is normal with variance `V`, and its mean is read from `G`. -/
def Nor {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (G : MeasurableSpace Ω) (E : Set Ω) (Y V : Ω → ℝ) : Prop :=
  ∃ c : Ω → ℝ, Measurable[G] c ∧ ∀ t : ℝ, ∀ᵐ x ∂P, x ∈ E →
    condExp G P (fun y => cis (t * Y y)) x = charGaussian (t * c x) (t ^ 2 * V x)

/-- **Increasing limits.** -/
def LimNor : Prop :=
  ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (H : ℕ → MeasurableSpace Ω)
    (E : Set Ω) (Y V : Ω → ℝ) (W : ℕ → Ω → ℝ), Monotone H → (∀ k, H k ≤ mΩ) → MeasurableSet[mΩ] E → AEMeasurable Y P →
    (∀ k, Nor P (H k) E Y (W k)) → (∀ᵐ x ∂P, x ∈ E → Tendsto (fun k => W k x) atTop (𝓝 (V x))) →
    Nor P (⨆ k, H k) E Y V

/-- **A stopping time between the two ends of a cell.** `G` is what is seen at the stopping time, `L q k ≤ H q k` what
is seen at the two ends of the cell `k` of the mesh `q`, `B q k` the event that the stopping time is in the cell. The
squares of the increments of the variance along a mesh sum to a small number, so the means at the two ends differ by
little in the fourth moment (`8 sin⁴(u/2) = 3 - 4 cos u + cos 2u`). -/
def MeshNor : Prop :=
  ∀ {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ → ℕ) (L H : ℕ → ℕ → MeasurableSpace Ω) (E C : Set Ω) (B : ℕ → ℕ → Set Ω) (Y V : Ω → ℝ)
    (Y' VL VH : ℕ → ℕ → Ω → ℝ) (Λ : ℝ), G ≤ mΩ → (∀ q k, L q k ≤ H q k) → (∀ q k, H q k ≤ mΩ) →
    MeasurableSet[G] E → (∀ q k, MeasurableSet[L q k] C) → (∀ q k, MeasurableSet[G] (B q k)) →
    -- the cells
    (∀ q, E = ⋃ k ∈ Finset.range (N q), B q k) → (∀ q k k', k ≠ k' → Disjoint (B q k) (B q k')) →
    (∀ q k, B q k ⊆ C) → (∀ q k T, MeasurableSet[G] T → MeasurableSet[H q k] (T ∩ B q k)) →
    (∀ q k T, MeasurableSet[L q k] T → MeasurableSet[G] (T ∩ B q k)) →
    -- the variables
    AEMeasurable Y P → (∀ q k, AEMeasurable (Y' q k) P) →
    (∀ q k, ∃ κ : Ω → ℝ, Measurable[G] κ ∧ ∀ᵐ x ∂P, x ∈ B q k → Y x = Y' q k x + κ x) →
    (∀ q k, Nor P (L q k) C (Y' q k) (VL q k)) → (∀ q k, Nor P (H q k) C (Y' q k) (VH q k)) →
    -- the variances
    Measurable[G] V → (∀ q k, Measurable[L q k] (VL q k)) → (∀ q k, Measurable[H q k] (VH q k)) →
    (∀ q k, ∀ᵐ x ∂P, x ∈ C → 0 ≤ VH q k x ∧ VH q k x ≤ VL q k x ∧ VL q k x ≤ Λ) →
    (∀ q k, ∀ᵐ x ∂P, x ∈ B q k → VH q k x ≤ V x ∧ V x ≤ VL q k x) →
    (∀ q, ∀ᵐ x ∂P, x ∈ C → ∑ k ∈ Finset.range (N q), (VL q k x - VH q k x) ^ 2 ≤ Λ ^ 2) →
    (∀ᵐ x ∂P, x ∈ C → Tendsto (fun q => ∑ k ∈ Finset.range (N q), (VL q k x - VH q k x) ^ 2) atTop (𝓝 0)) →
    Nor P G E Y V

/-- **The covariance along one ray.** The ray of the request `j` is cut at `t` or at its exit from the stage `l`; the
other requests are fixed. The covariance is continuous and nonincreasing in `t`. If the request `j` is complete it is
the limit of the covariances for the cuts `min k (exit from the stage k)`. In a proper window the completed rays
leave every compact set. -/
def CutCov {n : ℕ} (d : Survey n) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld d.b.U) (γ : Ω → Fin n → Ray), d.samples P h γ →
    ∀ᵐ x ∂P, ∀ (m : ℕ) (s : Schedule n m) (j : Fin m), d.cutsFit (γ x) s →
      (d.b.U = ⊤ ∨ ∀ k, (s k).atCut = .full → Ray.escapes d.b.U (d.z (s k).label) (γ x (s k).label)) →
      ∀ φ : Test d.b.U,
        let i := (s j).label
        let e := fun k => Ray.endTime (around d.b.U (d.z i)) (γ x i) k
        let v := fun t : ℝ =>
          greenCov (points (Schedule.outside d.b.U d.z (γ x) (Function.update s j ⟨i, .cut t, true⟩))) φ φ
        (∀ l, Continuous fun t => v (min t (e l))) ∧
        (∀ l t t', t ≤ t' → 0 ≤ v (min t' (e l)) ∧ v (min t' (e l)) ≤ v (min t (e l))) ∧
        ((s j).atCut = .full → Tendsto (fun k : ℕ => v (min k (e k))) atTop
          (𝓝 (greenCov (points (Schedule.outside d.b.U d.z (γ x) s)) φ φ)))

end IGBlueprint.Lib.N30_5Fin
