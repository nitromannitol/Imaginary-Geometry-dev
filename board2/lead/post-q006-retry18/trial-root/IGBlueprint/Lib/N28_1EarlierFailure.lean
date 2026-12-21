import IGBlueprint.Lib.N28_1TrialRead

/-! Q011 A. Observe an earlier completed trial in a later actual
record. A fixed positive delay before the next antipodal start
ensures an intervening rational deterministic observation horizon. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N28_1EarlierFailure

abbrev PlaneRecord := ℝ × (ℝ→ℂ×ℝ × ℂ) × CircleWord

/-- An event known at a strictly earlier finite stop has a measurable
reader of the later complete physical record. -/
theorem earlier_event_read {P : Measure PlaneRay} {C S : PlaneRay→ℝ} {ρ : ℝ}
    (hCS : ∀ᵐ a∂P,C a<S a) (E : Set PlaneRay)
    (hRead : ∀ t : ℝ,Known P (observed (fun a : PlaneRay=>a.past t)) {a | C a≤t ∧ a∈E}) :
    ∃ B : Set PlaneRecord,MeasurableSet B ∧
      ∀ᵐ a∂P,a∈E ↔ a.record ρ (S a)∈B := by
  choose A hA hAe using fun q : ℚ=>hRead (q:ℝ)
  choose D hD hDe using fun q : ℚ=>MeasurableSpace.measurableSet_comap.1 (hA q)
  let read (q : ℚ) (z : PlaneRecord) (u : ℝ) := z.2.1 (min u (q:ℝ))
  have hm (q : ℚ) : Measurable (read q) := measurable_pi_iff.2 fun u=>
    (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
  let B : Set PlaneRecord := ⋃ q : ℚ,{z | (q:ℝ)<z.1 ∧ read q z∈D q}
  have hB : MeasurableSet B := MeasurableSet.iUnion fun q=>
    (measurableSet_lt measurable_const measurable_fst).inter (hm q (hD q))
  refine ⟨B,hB,?_⟩
  filter_upwards [hCS,ae_all_iff.2 hAe] with a hCSa hAeq
  have hprefix (q : ℚ) (hq : (q:ℝ)<S a) : read q (a.record ρ (S a))=a.past q := by
    funext u
    simp only [read,PlaneRay.record,PlaneRay.past]
    have he : min (S a) (min u (q:ℝ))=min (q:ℝ) u := by
      rw [min_comm u (q:ℝ),←min_assoc,min_eq_right hq.le]
    rw [he]
  have heq (q : ℚ) (hq : (q:ℝ)<S a) :
      read q (a.record ρ (S a))∈D q ↔ C a≤(q:ℝ) ∧ a∈E := by
    rw [hprefix q hq]
    change a∈(fun x : PlaneRay=>x.past (q:ℝ))⁻¹' D q ↔ _
    rw [hDe q]
    exact (hAeq q).symm
  change a∈E ↔ a.record ρ (S a)∈B
  simp only [B,mem_iUnion,mem_setOf_eq,PlaneRay.record]
  constructor
  · intro ha
    obtain ⟨q,hqC,hqS⟩ := exists_rat_btwn hCSa
    exact ⟨q,hqS,(heq q hqS).2 ⟨hqC.le,ha⟩⟩
  · rintro ⟨q,hq,hqD⟩
    exact ((heq q hq).1 hqD).2

end IGBlueprint.Lib.N28_1EarlierFailure

#print axioms IGBlueprint.Lib.N28_1EarlierFailure.PlaneRecord
#print axioms IGBlueprint.Lib.N28_1EarlierFailure.earlier_event_read
