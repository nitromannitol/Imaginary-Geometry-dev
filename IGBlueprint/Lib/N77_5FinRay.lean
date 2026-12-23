import IGBlueprint.Lib.N77_2FinPth
import IGBlueprint.Lib.N77_2FinStb

/-!
# The coordinate ray of a curve that may touch itself (paper: lem:singlestub)

`future_outside`, `hasRay_of_selfOrdered`, `coordinateRay_spec`: what 77.5 reads on the coordinate ray.

The words are those of the shared main (`S77OrderedData.lean`). Two definitions of main differ from an older text of
`S77Ordered.lean`; they are repeated word for word in `Lib/N77_2FinDefs.lean`:

* `PlaneRay.capTime` on main is `N77_2Fin.capTime'` here;
* `coordinateRay` on main is `N77_2Fin.coordinateRay'` here.

`Passage.translate`, `Passage.lower`, `Passage.line`, `Passage.sharedAny`, `Passage.packedLine`, `expPacked`, `unboundedComp`,
`PlaneRay.generated`, `PlaneRay.path` and `PlaneRay.banksAt` have the same text in both trees.

Proof: a line weakly below its next translate and without a common arc with it is off all its translates at a dense set
of times (`cuts_of_selfOrdered`), that is `Cuts`. The rest is the library of node 77.2: `Cuts.exists_banked` (the generated ray
over the line, with its driver and its banks), `path_of_line`, `Banked.chosen`, `future_closure`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.RayLemma

open IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N29_5Fin

def hasRay (A : Curve) := ∃ e : PlaneRay, e.generated ∧ Filter.Tendsto e.η Filter.atTop (Bornology.cobounded ℂ) ∧
  e.path = A ∧ ∀ s, A.times (pt (e.η s)) = {capTime' e A s} → e.banksAt s

/-- A line weakly below its next translate, without a common arc, is off its translates at a dense set of times. -/
theorem cuts_of_selfOrdered (b : Passage) (hb : b.line) (h₁ : b.lower (b.translate 1))
    (h₂ : ¬ b.sharedAny (b.translate 1)) : Cuts b.pos := by
  obtain ⟨hf, hI⟩ := proper_of_line hb
  have hB : Below b.pos (deck 1 ∘ b.pos) := ⟨h₁.1, h₁.2.1⟩
  have h1 : ∀ s t : ℝ, s < t → ¬ b.pos '' Icc s t ⊆ range (deck 1 ∘ b.pos) := fun s t hst hs =>
    h₂ (shared_of_sub (b := b.translate 1) hf (proper_deck hf 1) hI hI hst hs)
  have hD : Below (deck (-1) ∘ b.pos) b.pos := by
    have h := below_deck hf hB (show (-1 : ℤ) ≤ 0 by norm_num)
    rwa [deck_zero_comp] at h
  refine cuts_of hf (proper_deck hf 1) (proper_deck hf (-1)) hB (Below.refl _) (Below.refl _) hD h1 fun s t hst hs => ?_
  -- a common arc with the previous translate, moved up by one turn
  have h2 : (deck 1 ∘ b.pos) '' Icc s t ⊆ range b.pos := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨v, hv⟩ := hs (mem_image_of_mem _ hu)
    refine ⟨v, ?_⟩
    have h3 : deck 1 (deck (-1) (b.pos v)) = deck 1 (b.pos u) := congrArg (deck 1) hv
    rwa [deck_add, show (1 : ℤ) + -1 = 0 by norm_num, show deck 0 (b.pos v) = b.pos v by simp [deck]] at h3
  obtain ⟨s', t', h3, h4⟩ := sub_symm hf (proper_deck hf 1) hst h2
  exact h1 s' t' h3 h4

/-- The future of the path stays in the closed outside of its past. First in the order of work: capacity, banks and driver use it. -/
theorem future_outside (b : Passage) (hb : b.line) (h₁ : b.lower (b.translate 1))
    (h₂ : ¬ b.sharedAny (b.translate 1)) {t s : ℝ} (hts : t ≤ s) :
    pt (Complex.exp (b.pos s)) ∈
      closure (unboundedComp (insert 0 ((Complex.exp ∘ b.pos) '' Iic t))) := by
  obtain ⟨e, c, hR, hη, -⟩ := (cuts_of_selfOrdered b hb h₁ h₂).exists_banked
  have h := future_closure hR.gen (c.symm.monotone hts)
  rw [hη, c.apply_symm_apply] at h
  have hT : e.trace (c.symm t) = insert 0 ((Complex.exp ∘ b.pos) '' Iic t) := by
    unfold PlaneRay.trace
    congr 1
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨c u, (c.le_symm_apply).1 hu, (hη u).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨c.symm u, c.symm.monotone hu, by rw [hη, c.apply_symm_apply]; rfl⟩
  rwa [PlaneRay.domain, hT] at h

/-- A curve from 0 to infinity whose lift is weakly below its next translate, without a common arc, has a coordinate ray. -/
theorem hasRay_of_selfOrdered (b : Passage) (hb : b.line) (h₁ : b.lower (b.translate 1))
    (h₂ : ¬ b.sharedAny (b.translate 1)) : hasRay (b.packedLine.map expPacked) := by
  obtain ⟨e, -, hB, -, -, hA⟩ := stub_of_lift (cuts_of_selfOrdered b hb h₁ h₂) ⟨hb, rfl⟩
  exact ⟨_, hB.chosen hA⟩

/-- What 77.5 reads: with `hasRay`, the choice `coordinateRay` has the wanted properties. -/
theorem coordinateRay_spec (A : Curve) (h : hasRay A) :
    (coordinateRay' A).generated ∧ Tendsto (coordinateRay' A).η atTop (Bornology.cobounded ℂ) ∧ (coordinateRay' A).path = A :=
  ⟨(Classical.epsilon_spec h).1, (Classical.epsilon_spec h).2.1, (Classical.epsilon_spec h).2.2.1⟩

/-- More: all clauses of `stubGeometry` (text of main) hold for such a curve. -/
theorem stubGeometry_of_selfOrdered (b : Passage) (hb : b.line) (h₁ : b.lower (b.translate 1))
    (h₂ : ¬ b.sharedAny (b.translate 1)) : stubGeometry' (b.packedLine.map expPacked) := by
  obtain ⟨e, -, hB, -, -, hA⟩ := stub_of_lift (cuts_of_selfOrdered b hb h₁ h₂) ⟨hb, rfl⟩
  exact hB.stub hA

end IGBlueprint.RayLemma
