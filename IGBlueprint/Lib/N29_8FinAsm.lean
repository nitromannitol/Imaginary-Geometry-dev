import IGBlueprint.Lib.N29_8FinCnd
import IGBlueprint.S29ConesData

/-!
# Node 29.8: the assembly

`n29_8_from`: the frozen statement of node 29.8 from the exact statement of node 29.5 and the two graph statements
`PlaneGraphs` and `ProperGraphs`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib

/-- The seed of a flow line family. -/
theorem seed_good {k α β : ℝ} (hk : flowing k) (ha : -chi k < α) : (Seed.flow k α β).good := by
  have h0 := Real.sqrt_pos.2 hk.1
  have h1 := Real.sq_sqrt hk.1.le
  have hπ := Real.pi_pos
  refine ⟨hk.1, ?_⟩
  show -2 < 2 - k + 2 * π * α / (π / Real.sqrt k)
  have h2 : 2 * π * α / (π / Real.sqrt k) = 2 * α * Real.sqrt k := by field_simp
  have h3 : chi k * Real.sqrt k = 2 - k / 2 := by
    show (2 / Real.sqrt k - Real.sqrt k / 2) * Real.sqrt k = _
    rw [sub_mul, div_mul_cancel₀ _ h0.ne']; linear_combination -h1 / 2
  rw [h2]
  nlinarith [mul_lt_mul_of_pos_right ha h0]

/-- **Node 29.8** from the statement of node 29.5 and the two graph statements. -/
theorem n29_8_from
    (h29_5 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ → θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      ∀ᵐ x ∂P,
        let a := sheets p (θ 0) (γ x 0)
        let b := sheets p (θ 1) (γ x 1)
        logPartition (a 0) (b 0) (a 1))
    (hPl : PlaneGraphs) (hPr : ProperGraphs)
    {Ω : Type} [MeasurableSpace Ω] (k α β : ℝ) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (γ : Ω → Fin 2 → Ray)
    (hk : flowing k) (ha : -chi k < α) (hl : 0 ≤ θ 0) (ho : θ 0 < θ 1)
    (hr : θ 1 < (Seed.flow k α β).r/chi k) :
    let p := Seed.flow k α β
    let X := fun x => γ x 0
    let A := fun x => (X x).ground
    let B := fun x => (X x).companion (γ x 1)
    (∀ h, conicPair p P θ h γ →
      Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
      Conditional P A (fun x => (B x,(X x).groundField p (h x))) (LensGraphs p (θ 0) (θ 1))) ∧
    (∀ (U : Window) m (h : Ω → Fld U), properData U m →
      RayFamily (.proper U m) p P (fun _ => 0) θ h γ →
        ∀ᵐ x ∂P, properLensGraph p (θ 0) (θ 1) (h x) (X x) (γ x 1)) := by
  have hp : (Seed.flow k α β).good := seed_good hk ha
  have hd : θ 1 - θ 0 ∈ Ioo 0 ((Seed.flow k α β).r / (Seed.flow k α β).σ) :=
    ⟨sub_pos.2 ho, by
      have h1 : θ 1 < (Seed.flow k α β).r / (Seed.flow k α β).σ := hr
      linarith⟩
  exact ⟨fun h hg => ⟨N29_7Fin.recovers_ground hp hk.2 hg 0, conditional_graphs h29_5 hPl hp hk.2 hg hd⟩,
    fun U m h hU hF => hPr _ P θ γ U m h hp hk.2 hU hF hd⟩

end IGBlueprint.Lib.N29_8Fin
