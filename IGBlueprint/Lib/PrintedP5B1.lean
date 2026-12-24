import IGBlueprint.Lib.PrintedP5Record

/-!
# Theorem 1.7 of Imaginary Geometry IV: two lines at stopping times

Each of two lines is stopped at a positive stopping time of its own record, which it reaches. The complement of the
union of the two stopped lines is allowed for the background, and the field splits given the record of the two curves.
The record is the pair of curves, not the union as a set.

With `T₁` and `T₂` this covers any truncation of a line which is a stopping time of this line alone. No particular
truncation is defined here.

`offStopped_local_two_germ` says the same with all of `LocalRecord` for the mean. Each line is a record which is seen in
a window (`seenRecord_line`), so the pair of them is one too (`SeenRecord.prod`), and no union of local sets is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint

set_option linter.unusedVariables false in
/-- **Two lines at stopping times**: measurability, the set, and a mean with all the properties of `LocalRecord` for the
pair of the two curves. -/
theorem offStopped_local_two_germ {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U)
    {u₁ u₂ : ℂ} (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U) {v₁ v₂ : ℝ}
    {F₁ F₂ : Fld b.U → OffRay} (hF₁ : OffGraph b p u₁ v₁ F₁) (hF₂ : OffGraph b p u₂ v₂ F₂)
    {T₁ T₂ : Fld b.U → ℝ} (hT₁ : RecordStop b.law (fun f => offPast (F₁ f)) T₁)
    (hT₂ : RecordStop b.law (fun f => offPast (F₂ f)) T₂)
    (hpos₁ : ∀ᵐ f ∂b.law, 0 < T₁ f ∧ ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T₁ f)
    (hpos₂ : ∀ᵐ f ∂b.law, 0 < T₂ f ∧ ∃ t : ℝ, 0 ≤ t ∧ (F₂ f).size t = T₂ f) :
    let H := fun f => (offStopped (F₁ f) (T₁ f), offStopped (F₂ f) (T₂ f))
    let K := fun f => offSet (H f).1 ∪ offSet (H f).2
    let A := fun f => win (points b.U \ K f)
    AEMeasurable H b.law ∧
    (∀ᵐ f ∂b.law, IsCompact (K f) ∧ (K f).Nonempty ∧ K f ⊆ points b.U ∧ b.allowed (A f) ∧
      b.wall (A f) = K f) ∧
    ∃ M : Fld b.U → Fld b.U, LocalRecord b H A M := by
  intro H K A
  have hq : flowing p.q := ⟨hp.1, hk⟩
  have := (show Bgd b p from hb.imp And.left id).isProb hp hq
  obtain ⟨G₁, R₁, h₁⟩ := seenRecord_line hb hp hk hF₁ hT₁ hpos₁
  obtain ⟨G₂, R₂, h₂⟩ := seenRecord_line hb hp hk hF₂ hT₂ hpos₂
  have R := R₁.prod R₂
  refine ⟨R.meas, ?_, R.exists_mean (valid_of_core hb hq) (plane_of_core hb hq)⟩
  filter_upwards [R.ae] with f hf
  exact ⟨(h₁ f hf.1).union (h₂ f hf.2), R.nonempty f hf, R.sub hf, R.allowed f hf, R.wall f hf⟩

/-- Two lines at stopping times: measurability, the set, and the splitting of the field given the two curves. -/
theorem offStopped_local_two {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U)
    {u₁ u₂ : ℂ} (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U) {v₁ v₂ : ℝ}
    {F₁ F₂ : Fld b.U → OffRay} (hF₁ : OffGraph b p u₁ v₁ F₁) (hF₂ : OffGraph b p u₂ v₂ F₂)
    {T₁ T₂ : Fld b.U → ℝ} (hT₁ : RecordStop b.law (fun f => offPast (F₁ f)) T₁)
    (hT₂ : RecordStop b.law (fun f => offPast (F₂ f)) T₂)
    (hpos₁ : ∀ᵐ f ∂b.law, 0 < T₁ f ∧ ∃ t : ℝ, 0 ≤ t ∧ (F₁ f).size t = T₁ f)
    (hpos₂ : ∀ᵐ f ∂b.law, 0 < T₂ f ∧ ∃ t : ℝ, 0 ≤ t ∧ (F₂ f).size t = T₂ f) :
    let H := fun f => (offStopped (F₁ f) (T₁ f), offStopped (F₂ f) (T₂ f))
    let K := fun f => offSet (H f).1 ∪ offSet (H f).2
    let A := fun f => win (points b.U \ K f)
    AEMeasurable H b.law ∧
    (∀ᵐ f ∂b.law, IsCompact (K f) ∧ (K f).Nonempty ∧ K f ⊆ points b.U ∧ b.allowed (A f) ∧
      b.wall (A f) = K f) ∧
    ∃ M : Fld b.U → Fld b.U,
      SplitMean b b.law (readSigma b.law fun f => (H f, b.gauge.pin (M f))) id A M := by
  obtain ⟨h1, h2, M, hM⟩ := offStopped_local_two_germ hb hp hk h0 hu₁ hu₂ hF₁ hF₂ hT₁ hT₂ hpos₁ hpos₂
  exact ⟨h1, h2, M, hM.mean⟩

end IGBlueprint.PrintedP5
