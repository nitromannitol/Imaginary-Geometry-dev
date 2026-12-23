import IGBlueprint.Lib.N27_3K1Def

/-!
# Node 27.3: the joint conditional law in windows which need not contain the origin

`JointLawMFree`: word for word `JointLawM`, except that `properData U m` is replaced by its clauses without
`0 ∈ points U`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K1

open IGBlueprint IGBlueprint.Lib.N27_3Fin

/-- **The joint conditional law, given the records and the mean,** without `0 ∈ points U`. -/
def JointLawMFree (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (U : Window) (m : ℂ → ℝ) (P : Measure Ω) (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ)
    (h : Ω → Fld U) (γ : Ω → Fin 2 → Ray), Greenian U → IsConnected (points U) → U ≠ ⊤ →
    Harmonic (points U) m → OrdinaryFamily (.proper U m) k P z θ h γ →
    ∀ (n : ℕ) (T : Fin 2 → PlaneRay → ℝ),
      (∀ i, exitStop (exhauster (around U (z i)) n)
        (P.map fun x => (γ x i n, moveField (around U (z i)) (z i) (θ i * chi k) (h x))) (T i)) →
      let R : Ω → Fin 2 → Rcd := fun x i => rcdAt (T i) (γ x i n)
      ∃ (M : Ω → Fld U) (K : (Fin 2 → Rcd) × Fld U → Measure (Fld U)), Measurable M ∧
        Given P (fun x => (R x, M x)) h K ∧ ∀ᵐ x ∂P, ∃ g : ℂ → ℝ,
        Harmonic (points (rest U z (R x))) g ∧
        (K (R x, M x)).map (restrictField (rest U z (R x))) = gffLaw (rest U z (R x)) g ∧
        ∀ i, tipOf (z i) (R x i) ∉ closure (hul (z i.rev) (R x i.rev) \ hul (z i) (R x i)) →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t ∈ Ioo (-δ) δ → Tendsto (fun u => g (N27_3Fin.bank (z i) (R x i) u) -
            ownMean k (θ i) (z i) (R x i) (N27_3Fin.bank (z i) (R x i) u)) (𝓝[H] (t : ℂ)) (𝓝 0)

/-- The free form gives the form with `properData`. -/
theorem jointLawM_of_free {k : ℝ} (h : JointLawMFree k) : JointLawM k :=
  fun U m P z θ f γ hp => h U m P z θ f γ hp.1 hp.2.1 hp.2.2.2.1 hp.2.2.2.2

end IGBlueprint.Lib.N27_3K1
