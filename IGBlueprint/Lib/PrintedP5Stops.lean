import IGBlueprint.Lib.PrintedP5StopsLib

/-!
# IG IV, Theorem 1.7, last part: stopping times of a line

Three facts on the stopping times of a line in logarithmic coordinates. They hold for every such
time; no rule for finding one is used.

* `ReachedStop`: a stopping time of the line alone which is positive and reached.
* `reachedStop_min`: the minimum of a fixed size and such a time is such a time.
* `reachedStop_cut`: for two such times, the shorter line is a measurable function of the longer.
* `reachedStop_generate`, `reachedStop_of_past`: the lines stopped along a sequence of such times
  which passes every size of the line generate the record of the line, and are functions of it.

That there is a sequence of such times which passes every size of the line is not stated here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.PrintedP5.Stops
open IGBlueprint.Lib.N46_2Fin (Arcy)

section Stops

variable {Ω : Type} [MeasurableSpace Ω]

/-- `T` is a stopping time of the line `a` alone, almost surely positive and equal to the size of
the line at some time. For `P = b.law` this is `LineStop b a T`, word for word. -/
def ReachedStop (P : Measure Ω) (a : Ω → OffRay) (T : Ω → ℝ) : Prop :=
  RecordStop P (fun x => offPast (a x)) T ∧
    ∀ᵐ x ∂P, 0 < T x ∧ ∃ t : ℝ, 0 ≤ t ∧ (a x).size t = T x

variable {P : Measure Ω} [IsProbabilityMeasure P] {U : Window} {u : ℂ} {a : Ω → OffRay}

theorem arcy_of_maximal {a : OffRay} (h : a.maximal U u) : Arcy a :=
  ⟨h.1, fun q hq => Lib.N28_2Fin.locArc_of (h.2.2.2.1 q hq)⟩

/-- The record of the line is measurable up to a null set. -/
theorem aemeasurable_offPast (ha : AEMeasurable a P) (hm : ∀ᵐ x ∂P, (a x).maximal U u) (q : ℝ) :
    AEMeasurable (fun x => offPast (a x) q) P :=
  ((PassStop.measurable_pastOf q).comp_aemeasurable ha).congr
    (hm.mono fun _ h => PassStop.pastOf_eq (arcy_of_maximal h) q)

/-- One family of events describes a stopping time at all rational sizes. -/
theorem exists_tells {T : Ω → ℝ} (hT : ReachedStop P a T) :
    ∃ C : ℝ → Set (ℚ → Option Curve), (∀ t, MeasurableSet (C t)) ∧
      ∀ᵐ x ∂P, Tells C (a x) (T x) := by
  have hC : ∀ t : ℝ, ∃ C : Set (ℚ → Option Curve), MeasurableSet C ∧
      ∀ᵐ x ∂P, (T x ≤ t ↔ offPast (a x) t ∈ C) := fun t => by
    obtain ⟨B, hBm, hB⟩ := hT.1.2 t
    obtain ⟨C, hCm, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hBm
    exact ⟨C, hCm, hB⟩
  choose C hCm hCe using hC
  exact ⟨C, hCm, ae_all_iff.2 fun q => hCe q⟩

/-- The minimum of a fixed size and a stopping time is a stopping time. The line need not reach
the fixed size. -/
theorem reachedStop_min (hm : ∀ᵐ x ∂P, (a x).maximal U u) {T : Ω → ℝ} (hT : ReachedStop P a T)
    {q : ℝ} (hq : 0 < q) : ReachedStop P a fun x => min q (T x) := by
  refine ⟨⟨aemeasurable_const.min hT.1.1, fun t => ?_⟩, ?_⟩
  · by_cases hqt : q ≤ t
    · exact ⟨univ, MeasurableSet.univ, ae_of_all _ fun x =>
        iff_of_true (show min q (T x) ≤ t from (min_le_left _ _).trans hqt) (mem_univ x)⟩
    · obtain ⟨B, hB, h⟩ := hT.1.2 t
      refine ⟨B, hB, h.mono fun x hx => Iff.trans ?_ hx⟩
      show min q (T x) ≤ t ↔ T x ≤ t
      rw [min_le_iff]
      exact or_iff_right hqt
  · filter_upwards [hT.2, hm] with x h1 h2
    have h3 : 0 < min q (T x) := lt_min hq h1.1
    exact ⟨h3, hit_below h2.1 h1.2 ⟨h3.le, min_le_right _ _⟩⟩

/-- **The shorter line is a function of the longer one**, for two stopping times. -/
theorem reachedStop_cut (hm : ∀ᵐ x ∂P, (a x).maximal U u) {S T : Ω → ℝ}
    (hS : ReachedStop P a S) (hT : ReachedStop P a T) (hST : ∀ᵐ x ∂P, S x ≤ T x) :
    ∃ cut : Curve → Curve, Measurable cut ∧
      ∀ᵐ x ∂P, offStopped (a x) (S x) = cut (offStopped (a x) (T x)) := by
  obtain ⟨C, hCm, hC⟩ := exists_tells hS
  refine ⟨cutBy C, measurable_cutBy hCm, ?_⟩
  filter_upwards [hm, hC, hS.2, hT.2, hST] with x h1 h2 h3 h4 h5
  exact (cutBy_stopped h1.1 h4.2 h2 h3.1.le h5).symm

/-- The converse: a line stopped at a time of size at most `q` is a function of the record up to
the size `q`. For `q ≥ 1` every stopping time qualifies. -/
theorem reachedStop_of_past (ha : AEMeasurable a P) (hm : ∀ᵐ x ∂P, (a x).maximal U u) {T : Ω → ℝ}
    (hT : ReachedStop P a T) {q : ℝ} (hq : ∀ᵐ x ∂P, T x ≤ q) :
    Recovers P (fun x => offPast (a x) q) (fun x => offStopped (a x) (T x)) := by
  obtain ⟨C, hCm, hC⟩ := exists_tells hT
  refine ⟨aemeasurable_offPast ha hm q, lineOf C q, measurable_lineOf hCm q, ?_⟩
  filter_upwards [hm, hC, hT.2, hq] with x h1 h2 h3 h4
  exact lineOf_past h1.1 h3.2 h3.1 h2 h4

/-- The stopped line is measurable up to a null set. -/
theorem aemeasurable_reachedStop (ha : AEMeasurable a P) (hm : ∀ᵐ x ∂P, (a x).maximal U u) {T : Ω → ℝ}
    (hT : ReachedStop P a T) : AEMeasurable (fun x => offStopped (a x) (T x)) P := by
  obtain ⟨h1, f, hf, h2⟩ := reachedStop_of_past ha hm hT (q := 1)
    (hT.2.mono fun x h => hit_le_one h.2)
  exact (hf.comp_aemeasurable h1).congr h2

/-- **The stopped lines generate the record of the line** up to the size `q`, if the times pass
every size up to `q` which the line reaches. The size of a line is always below one, so for `q ≥ 1`
this is the record of the whole line, for times which pass every size of the line. For smaller `q`
the times `min q (T n)` will do. The times need not increase. -/
theorem reachedStop_generate (ha : AEMeasurable a P) (hm : ∀ᵐ x ∂P, (a x).maximal U u)
    {T : ℕ → Ω → ℝ} (hT : ∀ n, ReachedStop P a (T n)) {q : ℝ}
    (hpass : ∀ᵐ x ∂P, ∀ t : ℝ, 0 ≤ t → (a x).size t ≤ q → ∃ n, (a x).size t ≤ T n x) :
    Recovers P (fun x (n : ℕ) => offStopped (a x) (T n x)) (fun x => offPast (a x) q) := by
  refine ⟨aemeasurable_pi_iff.2 fun n => aemeasurable_reachedStop ha hm (hT n), joinRec q,
    measurable_joinRec q, ?_⟩
  filter_upwards [hm, ae_all_iff.2 fun n => (hT n).2, hpass] with x h1 h2 h3
  exact joinRec_stopped h1.1 (fun n => (h2 n).2) h3

/-- The record of a line at a size of at least one is the record of the whole line. -/
theorem offPast_eq_sample (a : OffRay) {q : ℝ} (hq : 1 ≤ q) : offPast a q = a.sample := by
  funext r
  unfold offPast
  by_cases hr : (r : ℝ) ≤ q
  · exact ite_eq_left hr
  · rw [ite_eq_right hr, sample_none fun h => hr ((hit_le_one h).trans hq)]

end Stops

end IGBlueprint.PrintedP5
