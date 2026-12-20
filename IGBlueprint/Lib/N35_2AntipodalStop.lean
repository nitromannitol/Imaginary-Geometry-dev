import IGBlueprint.Lib.N35_2ActualReturns
import IGBlueprint.Lib.N20_1LevelStop

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair

def antipodalStop (a : CircleWord) (j : a.Idx) (n : ℕ) (r : Radial) : ℝ≥0 :=
  sInf {t : ℝ≥0 | (n:ℝ≥0) ≤ t ∧ r.gap a j t=π}

theorem first_antipodal (a : CircleWord) (j : a.Idx) (n : ℕ) {r : Radial}
    (hc : Continuous (r.gap a j))
    (h : ∃ t : ℝ≥0, (n:ℝ≥0) ≤ t ∧ r.gap a j t=π) :
    IsLeast {t : ℝ≥0 | (n:ℝ≥0) ≤ t ∧ r.gap a j t=π} (antipodalStop a j n r) := by
  have hcl : IsClosed ({t : ℝ≥0 | (n:ℝ≥0) ≤ t ∧ r.gap a j t=π}) :=
    isClosed_Ici.inter (isClosed_singleton.preimage hc)
  exact ⟨hcl.csInf_mem h (OrderBot.bddBelow _),fun _ he => csInf_le (OrderBot.bddBelow _) he⟩

private theorem measurable_gap_past (a : CircleWord) (j : a.Idx) {u t : ℝ≥0} (hu : u ≤ t) :
    Measurable[observed (fun r : Radial => r.past t)] (fun r => r.gap a j u) := by
  let f (p : IGBlueprint.Lib.N20_1Z.Hist) := p.2.1 j.val u+a.offset j-p.1 u
  have hm : Measurable f :=
    (((measurable_pi_apply u).comp ((measurable_pi_apply j.val).comp
      (measurable_fst.comp measurable_snd))).add_const _).sub ((measurable_pi_apply u).comp measurable_fst)
  have he : (fun r : Radial => r.gap a j u) = f ∘ fun r => r.past t := by
    funext r
    simp [f,Radial.gap,Radial.past,min_eq_right hu]
  rw [he]
  exact hm.comp (Measurable.of_comap_le le_rfl)

theorem recordStop_antipodal {P : Measure Radial} (a : CircleWord) (j : a.Idx) (n : ℕ)
    (hc : ∀ᵐ r ∂P, Continuous (r.gap a j))
    (hh : ∀ᵐ r ∂P, ∃ t : ℝ≥0, (n:ℝ≥0) ≤ t ∧ r.gap a j t=π) :
    RecordStop P Radial.past (antipodalStop a j n) := by
  have hknown (t : ℝ≥0) : Known P (observed fun r : Radial => r.past t) {r | antipodalStop a j n r ≤ t} := by
    by_cases ht : (n:ℝ≥0) ≤ t
    · let E := {r : Radial | ∀ k : ℕ, ∃ q : ℚ,
          |r.gap a j (min t (max (n:ℝ≥0) ((q:ℝ).toNNReal)))-π| ≤ 1/((k:ℝ)+1)}
      refine ⟨E,?_,?_⟩
      · have he : E = ⋂ k : ℕ, ⋃ q : ℚ, {r : Radial |
            |r.gap a j (min t (max (n:ℝ≥0) ((q:ℝ).toNNReal)))-π| ≤ 1/((k:ℝ)+1)} := by ext r; simp [E]
        rw [he]
        letI : MeasurableSpace Radial := observed fun r : Radial => r.past t
        exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun q =>
          measurableSet_le ((measurable_gap_past a j (min_le_left t _)).sub_const π).abs measurable_const
      · filter_upwards [hc,hh] with r hr h
        have hmin := first_antipodal a j n hr h
        have he : antipodalStop a j n r ≤ t ↔ ∃ u ∈ Icc (n:ℝ≥0) t, r.gap a j u = π := by
          constructor
          · intro he
            exact ⟨_,⟨hmin.1.1,he⟩,hmin.1.2⟩
          · rintro ⟨u,hu,he⟩
            exact (hmin.2 ⟨hu.1,he⟩).trans hu.2
        exact he.trans (IGBlueprint.Lib.N20_1.exists_visit_iff_samples hr ht π)
    · refine ⟨∅,@MeasurableSet.empty Radial (observed fun r : Radial => r.past t),?_⟩
      filter_upwards [hc,hh] with r hr h
      have hmin := first_antipodal a j n hr h
      simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
      exact fun h => ht (hmin.1.1.trans h)
  refine ⟨?_,hknown⟩
  have hnull (t : ℝ≥0) : NullMeasurableSet {r | antipodalStop a j n r ≤ t} P := by
    obtain ⟨E,hE,he⟩ := hknown t
    exact ⟨E,(IGBlueprint.Lib.N20_1Z.measurable_past t).comap_le E hE,he.mono fun _ h => propext h⟩
  have h := measurable_of_Iic (δ := NullMeasurableSpace Radial P) (f := antipodalStop a j n) hnull
  exact (show NullMeasurable (antipodalStop a j n) P from fun E hE => h hE).aemeasurable

/-- The actual antipodal stops tend to late times and are record stopping
rules under every legal nonempty radial word. -/
theorem actual_antipodalStop {q μ : ℝ} (hq : 0 < q) {a : CircleWord}
    (ha : a.legal) (hc : -2<a.total) (hn : 0 < a.data.length) (n : ℕ) :
    let τ := antipodalStop a (lastLabel a hn) n
    RecordStop (radial q μ a) Radial.past τ ∧
      ∀ᵐ r ∂radial q μ a, (n:ℝ≥0) ≤ τ r ∧ r.gap a (lastLabel a hn) (τ r)=π := by
  intro τ
  have hcont : ∀ᵐ r ∂radial q μ a, Continuous (r.gap a (lastLabel a hn)) :=
    (ae_radial_live_cuts (μ := μ) hq ha.1 (legal_not_killed ha)).mono fun r hr =>
      ((hr.1.2 _).add continuous_const).sub hr.1.1
  have hhit := (ae_last_gap_antipodal (μ := μ) hq ha hc hn).mono fun _ hr => hr n
  refine ⟨recordStop_antipodal a (lastLabel a hn) n hcont hhit,?_⟩
  filter_upwards [hcont,hhit] with r hr hh
  exact (first_antipodal a (lastLabel a hn) n hr hh).1

end IGBlueprint.Lib.N35_2
