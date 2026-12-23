import IGBlueprint.QScratch.E3Words

/-! Root of E4 (`IGBlueprint.E3.observed_exists`) of node 78.1 in two open pieces. By w1.

* `decor_law` (w1): the decoration `δ` of the outer datum: measurable, `DecorGood` and matched on `Base`, and the local
  observation. A member: receiver ends = disk angles of the ends of the receiver arc on the side of the line's colour,
  jumps of the outer datum read from the two lines, offsets fixed by the heights; `δ.field` = the field sampler (the GFF of
  the cut region with the boundary values of the two paths, a measurable function of the cut, the paths and one number). 26.2, 26.6, 29.5-29.8, 30.1, 37.3.
* `cuts` (s1): for EVERY such `δ` the cuts. E1, E2, lem:singlestub. Only `DecorGood` is used: adding a multiple of `r` to
  the jumps and a turn to the offsets keeps the heights, and the cut follows by moving the driver a turn. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P : Measure DirectedPair)

/-- The field `good` of `Observed`. -/
def GoodOn (δ : Decor) : Prop :=
  ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e),
    ∀ᵐ ω ∂S.μ, Base e (S.X ω) (S.Γ ω) → DecorGood p e δ (S.X ω) (S.Γ ω)

/-- E4, existence of the decoration and the local observation. -/
theorem decor_law (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) :
    ∃ δ : Decor, (∀ e, Measurable (δ e)) ∧ Measurable δ.field ∧ GoodOn p P δ ∧
      ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
        (∀ s, ∃ Q : Measure OuterTrial, OuterTrial.gaussianAfter Q p s ∧ OuterTrial.tested Q ∧
          Q.restrict {x | x.test = true} = onSuccess (S.R δ u D) ∧ FlowClause p Q s) ∧
        ∀ᵐ x ∂onSuccess (S.R δ u D), x.observation.matched p := by
  sorry

/-- E4, the cuts. -/
theorem cuts (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor) (hm : ∀ e, Measurable (δ e))
    (hg : GoodOn p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) :
    ∀ᵐ ω ∂S.μ, Base e (S.X ω) (S.Γ ω) →
      (∀ k : ℕ, stubHull (orderedPrefix (S.X ω).1 (u - (k : ℝ))) ⊆ (obs e δ (S.X ω) (S.Γ ω)).region →
        CutGood (obs e δ (S.X ω) (S.Γ ω)) (S.X ω) (u - (k : ℝ))) ∧
      ∀ D : ℝ, stubHull (orderedPrefix (S.X ω).1 (u - (cutLevel u D (obs e δ (S.X ω) (S.Γ ω)) : ℝ))) ⊆
          (obs e δ (S.X ω) (S.Γ ω)).region ∧
        D < (cut (obs e δ (S.X ω) (S.Γ ω)) (S.X ω) (u - (cutLevel u D (obs e δ (S.X ω) (S.Γ ω)) : ℝ))).modulus := by
  sorry

/-- The statement of `observed_exists`. -/
theorem observed_of_pieces (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) : ∃ δ, Observed p P u δ := by
  obtain ⟨δ, hm, hf, hg, hl⟩ := decor_law p P hp hP u hu
  exact ⟨δ, hm, hf, hg, fun J hJ e S => cuts p P hp hP u hu δ hm hg J hJ e S, hl⟩

#print axioms observed_of_pieces

end IGBlueprint.E3
