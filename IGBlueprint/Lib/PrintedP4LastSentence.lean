import IGBlueprint.Lib.PrintedIV1_8Tip
import IGBlueprint.Lib.PrintedP4UnionFree
import IGBlueprint.Lib.N30_4FinAsm
import IGBlueprint.Lib.PrintedP4Commutation
import IGBlueprint.Lib.PrintedP4DiskExist

/-! IG IV Theorem 1.8, last sentence: the continuation of line `i` from its tip is the flow line of
the conditional field from the tip, as one equality of curves up to the first contact.
Statements only. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-! The upper half plane, for a line from the real line or from inside: `B` is the line as a
passage, `A n` the helper rays from a dense list, `T` the other lines. -/

/-- `Y` is locally run by helper rays at every time of `[σ, t)`, the tip time included. -/
def RunOn (A : ℕ → Passage) (Y : Passage) (σ t : ℝ) : Prop :=
  ∀ v ∈ Ico σ t, ∃ n a c, a < v ∧ v < c ∧ Icc a c ⊆ Y.I ∧ joinedBy (A n) H (Y.piece a c)

/-- `Y` continues `B` from its tip at time `σ` as a flow line, off `T`, up to time `t`. -/
structure ContinuesH (A : ℕ → Passage) (T : Set ℂ) (B Y : Passage) (σ t : ℝ) : Prop where
  lt : σ < t
  past : ∀ v ∈ B.I, v ≤ σ → v ∈ Y.I ∧ Y.pos v = B.pos v
  free : ∀ v ∈ Icc σ t, v ∈ Y.I ∧ Y.pos v ∈ H ∧ Y.pos v ∉ T
  run : RunOn A Y σ t

/-- **The last sentence in H**, path by path: the line is such a continuation, and every such
continuation is the same curve as the line up to the first contact of either. -/
def UniqueContinuationH (A : ℕ → Passage) (T : Set ℂ) (B : Passage) (σ : ℝ) : Prop :=
  (∀ t, σ < t → (∀ v ∈ Icc σ t, v ∈ B.I ∧ B.pos v ∈ H ∧ B.pos v ∉ T) →
    ContinuesH A T B B σ t) ∧
  ∀ (Y : Passage) (t t₁ : ℝ), ContinuesH A T B Y σ t → σ < t₁ →
    (∀ v ∈ Icc σ t₁, v ∈ B.I ∧ B.pos v ∈ H ∧ B.pos v ∉ T) →
    SameUpTo (fun u => B.piece σ u) (fun u => Y.piece σ u) σ t₁ t

/-! Added: the continuation is a function of the pieces and the field in the rest, and it has flow
line boundary values. -/

/-- What is read from the record `F` and from the field `h` tested against functions supported in
the random domain `A`. -/
@[instance_reducible] def restSigma {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {U : Window} (P : Measure Ω) (F : Ω → X) (h : Ω → Fld U) (A : Ω → Set ℂ) : MeasurableSpace Ω :=
  readSigma P F ⊔ ⨆ φ : Test U,
    MeasurableSpace.comap (fun ω => if tsupport ⇑φ ⊆ A ω then h ω φ else 0) inferInstance

/-- **The continuation is a function of the pieces and the field in the rest**, interior starts:
where line `i` goes after its current tip time `s`, up to the first contact, is read from the record
and the field in the complement. -/
def ContinuationDetermined : Prop :=
  ∀ (n m : ℕ) (Ω : Type) [MeasurableSpace Ω] (d : Survey n) (P : Measure Ω)
    (r : SurveyRun d m Ω), r.legal P → r.compact P → d.ordinary →
  ∀ (i : Fin n) (s : Ω → ℝ), (∀ᵐ x ∂P, r.current x i (s x)) →
  ∀ (q : ℚ), 0 < q → ∀ B : Set ℂ, MeasurableSet B →
    Known P (restSigma P r.R r.field (points ∘ r.complement))
      {x | (∀ v ∈ Icc (s x) (s x + q), tipFree r x i v) ∧ r.position x i (s x + q) ∈ B}

/-- **Flow line boundary values of the continuation**, interior starts: the commutation statement
with one more stop. -/
theorem continuation_values_interior (C : CommutationInterior) (n m : ℕ) (Ω : Type)
    [MeasurableSpace Ω] (d : Survey n) (P : Measure Ω) (r : SurveyRun d (m + 1) Ω)
    (hl : r.legal P) : ∃ M, r.marked P M ∧ r.prescriptions P M := by
  obtain ⟨⟨M, hM, hp, -⟩, -⟩ := C n (m + 1) Ω d P r hl
  exact ⟨M, hM, hp⟩

end IGBlueprint.PrintedIV
