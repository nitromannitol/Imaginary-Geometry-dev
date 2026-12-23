import IGBlueprint.Lib.N47_2FinLawDefs

/-!
# Node 47.2, step `LawStep`: the pieces of `MeaStep`

`MeaStep` (module `N47_2FinLawDefs`) says that the good laws form a null measurable set. Three pieces, each a statement which stands alone:
* `ChtStep`: the conditions on the chart of a code (`ChtRel`) form a Borel set.
* `WrdStep`: the conditions on the word and on the pin of a code (`WrdRel`) form a Borel set.
* `RestStep`: with a Borel relation of the codes, `MeaStep` holds (projections of Borel sets are universally measurable).
`meaStep_of` puts them together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin

/-- The part of `Rel` on the chart and the lifts. -/
structure ChtRel (L R : Curve) (n : ℕ) (c : Cod) : Prop where
  hol : DifferentiableOn ℂ c.f H
  val : ∀ z ∈ closure H, c.sp (pt z) = pt (c.f z)
  inj : InjOn c.sp (closure half)
  up : ∀ z ∈ H, c.f z ∈ H
  off : ∀ z ∈ H, pt (c.f z) ∉ L.trace ∧ pt (c.f z) ∉ R.trace
  base : ∃ z ∈ H, c.f z = planeList n
  first : ∀ i < n, ∀ z ∈ H, c.f z ≠ planeList i
  rgt : ∀ x : ℝ, 0 ≤ x → pt (c.f x) ∈ R.trace
  lft : ∀ x : ℝ, x ≤ 0 → pt (c.f x) ∈ L.trace
  far : c.sp pole ∈ L.trace ∧ c.sp pole ∈ R.trace
  ord : L.precedes (c.sp (pt 0)) (c.sp pole) ∧ R.precedes (c.sp (pt 0)) (c.sp pole)
  pair : ∀ z ∈ closure H, ∀ w ∈ closure H, z ≠ w → ArgOf (c.tn z w) ((c.f w - c.f z) / (w - z)) ∧ c.tn z w = c.tn w z
  arg : ∀ z ∈ H, Tendsto (fun m : ℕ => c.tn z (z + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ))) atTop (𝓝 (c.ar z))

/-- The part of `Rel` on the word and on the pin. -/
structure WrdRel (K : ℝ) (p : Word × ℝ) (L R : Curve) (c : Cod) : Prop where
  leg : c.v.legal
  fil : ∀ s r, 0 ≤ r → c.v.cum s r ≤ crit K
  wrd : WordOK K (tipB K p) c
  pin : Pin L R c

theorem rel_iff {K : ℝ} {p : Word × ℝ} {L R : Curve} {n : ℕ} {c : Cod} : Rel K p L R n c ↔ ChtRel L R n c ∧ WrdRel K p L R c :=
  ⟨fun h => ⟨⟨h.hol, h.val, h.inj, h.up, h.off, h.base, h.first, h.rgt, h.lft, h.far, h.ord, h.pair, h.arg⟩, ⟨h.leg, h.fil, h.wrd, h.pin⟩⟩,
    fun ⟨h, h'⟩ => ⟨h.hol, h.val, h.inj, h.up, h.off, h.base, h.first, h.rgt, h.lft, h.far, h.ord, h.pair, h.arg, h'.leg, h'.fil, h'.wrd, h'.pin⟩⟩

/-- **The conditions on the chart are Borel.** The value of the relation need only be read where the other conditions hold: with
continuous maps on `closure half`, `closure H` all quantifiers run over countable dense sets or over exhaustions by compact sets. -/
def ChtStep : Prop := ∀ n : ℕ, MeasurableSet {q : (Curve × Curve) × Cod | ChtRel q.1.1 q.1.2 n q.2}

/-- **The conditions on the word and on the pin are Borel.** -/
def WrdStep : Prop := ∀ K : ℝ, 4 < K → MeasurableSet {q : ((Word × ℝ) × (Curve × Curve)) × Cod | WrdRel K q.1.1 q.1.2.1 q.1.2.2 q.2}

/-- **The good laws, if the relation of the codes is Borel.** -/
def RestStep : Prop :=
  (∀ K : ℝ, 4 < K → ∀ n : ℕ, MeasurableSet {q : ((Word × ℝ) × (Curve × Curve)) × Cod | Rel K q.1.1 q.1.2.1 q.1.2.2 n q.2}) → MeaStep

theorem meaStep_of (h1 : ChtStep) (h2 : WrdStep) (h3 : RestStep) : MeaStep := h3 fun K hK n => by
  have e : {q : ((Word × ℝ) × (Curve × Curve)) × Cod | Rel K q.1.1 q.1.2.1 q.1.2.2 n q.2} =
      (fun q : ((Word × ℝ) × (Curve × Curve)) × Cod => (q.1.2, q.2)) ⁻¹' {q : (Curve × Curve) × Cod | ChtRel q.1.1 q.1.2 n q.2} ∩
        {q : ((Word × ℝ) × (Curve × Curve)) × Cod | WrdRel K q.1.1 q.1.2.1 q.1.2.2 q.2} := by
    ext q; exact rel_iff
  rw [e]
  exact ((h1 n).preimage (measurable_fst.snd.prodMk measurable_snd)).inter (h2 K hK)

end IGBlueprint.Lib.N47_2FinLaw
