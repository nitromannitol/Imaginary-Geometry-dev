import IGBlueprint.Lib.N27_3FinPairDef

/-!
# Node 27.3: the joint conditional law of the field given two stopped pasts and the mean

`JointLawM`: the statement `JointLaw` of `N27_3FinPairDef.lean`, with the mean `M` of the field given the two
pasts added to the record of the kernel (the paper conditions on both prefixes and the labelled germ).
This file is not changed any more.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K1

open IGBlueprint IGBlueprint.Lib.N27_3Fin

/-- **The joint conditional law, given the records and the mean.** Two rays of one family in a proper window
are stopped before the exits from the windows with number `n`. There is a measurable random distribution `M` such
that, given the two records and `M`, the field is a free field in the open rest, and its mean `g` there has at the
tip of each ray the boundary behaviour of the mean of this ray alone, if the other past does not add anything near
the tip. In the proof `M` is the mean of the field given the germ of the two pasts (node 25.1) and `g` is its
density on the open rest; the statement does not say this, and says nothing on `M` outside the open rest.
The records are a coordinate of `x ↦ (R x, M x)`: almost sure facts and maps measurable in the records pass
to the fibres. -/
def JointLawM (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (U : Window) (m : ℂ → ℝ) (P : Measure Ω) (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ)
    (h : Ω → Fld U) (γ : Ω → Fin 2 → Ray), properData U m → OrdinaryFamily (.proper U m) k P z θ h γ →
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

end IGBlueprint.Lib.N27_3K1
