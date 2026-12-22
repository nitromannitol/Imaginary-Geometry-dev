import IGBlueprint.S33VisitsData
import IGBlueprint.Lib.N21_3Stop

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 33.2, task 02: the stopped past is read by every later raw visit. -/

namespace IGBlueprint.Lib.N33_2

theorem Earlier {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]
    (U : Window) (P : Measure Ω) [IsProbabilityMeasure P] (e : Visits Ω Y) (he : e.valid U P)
    (F : Filtration ℝ≥0 mΩ) (hf : e.usual P F) (S : Ω → ℝ≥0∞)
    (hs : IsStoppingTime F S) (hl : ∀ᵐ x ∂P, S x < e.T x) (j : ℕ) (D : Set Ω)
    (hd : MeasurableSet[hs.measurableSpace] D) :
    Known P (observed (e.raw (e.cursor j)))
      {x | x ∈ D ∧ S x < e.cursor j x ∧ e.cursor j x < e.T x} := by
  obtain ⟨-, -, -, -, hkeep, f, hfm, hfa⟩ := he.1
  let ι := {p : ℚ × ℚ // Real.toNNReal p.1 < Real.toNNReal p.2}
  have hG : ∀ p : ι, ∃ G : Set Y, MeasurableSet G ∧ ∀ᵐ x ∂P,
      (x ∈ D ∧ S x ≤ (Real.toNNReal p.1.1 : ℝ≥0∞)) ↔ e.record (Real.toNNReal p.1.2) x ∈ G := by
    intro p
    have h1 := ((hs.measurableSet D).1 hd).2 (Real.toNNReal p.1.1)
    obtain ⟨B, ⟨G, hGm, hGB⟩, hae⟩ := ((hf _ _).1 h1).2 _ p.2
    refine ⟨G, hGm, hae.mono fun x hx => ?_⟩
    rw [← hGB] at hx
    exact hx
  choose G hGm hGae using hG
  choose g hgm hg using fun p : ι => hkeep (Real.toNNReal p.1.2)
  obtain ⟨A, hA⟩ : ∃ A : ι → Set (ℝ≥0∞ × Y), A = fun p =>
      {q | (Real.toNNReal p.1.2 : ℝ≥0∞) < q.1 ∧ q.1 < ⊤ ∧ g p (q.1.toNNReal, q.2) ∈ G p ∧
        q.1 < (f (q.1.toNNReal, q.2)).2.2.1} := ⟨_, rfl⟩
  have hAm : ∀ p, MeasurableSet (A p) := by
    intro p
    have hpair : Measurable fun q : ℝ≥0∞ × Y => (q.1.toNNReal, q.2) :=
      (ENNReal.measurable_toNNReal.comp measurable_fst).prodMk measurable_snd
    have hv : Measurable fun q : ℝ≥0∞ × Y => (f (q.1.toNNReal, q.2)).2.2.1 :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (hfm.comp hpair)))
    rw [hA]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter
        (((hGm p).preimage ((hgm p).comp hpair)).inter (measurableSet_lt measurable_fst hv)))
  refine ⟨e.raw (e.cursor j) ⁻¹' ⋃ p, A p, ⟨_, MeasurableSet.iUnion hAm, rfl⟩, ?_⟩
  filter_upwards [hfa, ae_all_iff.2 hGae, ae_all_iff.2 hg] with x h1 h2 h3
  have hrev : e.cursor j x < ⊤ →
      (e.cursor j x < (f ((e.cursor j x).toNNReal, e.record (e.cursor j x).toNNReal x)).2.2.1 ↔
        e.cursor j x < e.T x) := by
    intro hc
    have : (f ((e.cursor j x).toNNReal, e.record (e.cursor j x).toNNReal x)).2.2.1 =
        Visits.revealed (e.T x) (e.cursor j x).toNNReal := by rw [h1 _]
    rw [this]
    unfold Visits.revealed
    rw [ENNReal.coe_toNNReal hc.ne]
    split_ifs with h
    · exact Iff.rfl
    · exact ⟨fun _ => not_le.1 h, fun _ => hc⟩
  have hrec : ∀ p : ι, (Real.toNNReal p.1.2 : ℝ≥0∞) < e.cursor j x → e.cursor j x < ⊤ →
      g p ((e.cursor j x).toNNReal, e.record (e.cursor j x).toNNReal x) =
        e.record (Real.toNNReal p.1.2) x := by
    intro p hp hc
    refine h3 p _ ?_
    have := ENNReal.toNNReal_mono hc.ne hp.le
    simpa using this
  simp only [mem_setOf_eq, mem_preimage, mem_iUnion, hA, Visits.raw]
  constructor
  · rintro ⟨hxD, hSc, hcT⟩
    have hc : e.cursor j x < ⊤ := lt_of_lt_of_le hcT le_top
    obtain ⟨s, -, hSs, hsc⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hSc
    obtain ⟨u, -, hsu, huc⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hsc
    let p : ι := ⟨(s,u), ENNReal.coe_lt_coe.1 hsu⟩
    refine ⟨p, huc, hc, ?_, (hrev hc).2 hcT⟩
    rw [hrec p huc hc]
    exact (h2 p).1 ⟨hxD, hSs.le⟩
  · rintro ⟨p, huc, hc, hmem, hlt⟩
    rw [hrec p huc hc] at hmem
    obtain ⟨hxD, hSs⟩ := (h2 p).2 hmem
    refine ⟨hxD, ?_, (hrev hc).1 hlt⟩
    exact lt_of_le_of_lt hSs (lt_trans (ENNReal.coe_lt_coe.2 p.2) huc)

end IGBlueprint.Lib.N33_2
