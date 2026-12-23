import IGBlueprint.Lib.N51_2FinLev
import IGBlueprint.Lib.CurveMeasCore

/-!
# Node 51.2: the levels of a curve are measurable
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

theorem closed_after_raw {P F : Set Sph} (hP : IsClosed P) (hF : IsClosed F) (a : ℝ) :
    IsClosed {p : RawCurve | ∃ x : I × I, (x.2 : ℝ) ≤ x.1 ∧ (x.1 : ℝ) ≤ a ∧ p x.1 ∈ F ∧ p x.2 ∈ P} := by
  have h1 : IsClosed {q : RawCurve × (I × I) | (q.2.2 : ℝ) ≤ q.2.1 ∧ (q.2.1 : ℝ) ≤ a ∧ q.1 q.2.1 ∈ F ∧ q.1 q.2.2 ∈ P} := by
    have g1 : Continuous fun q : RawCurve × (I × I) => (q.2.1 : ℝ) := continuous_subtype_val.comp continuous_snd.fst
    have g2 : Continuous fun q : RawCurve × (I × I) => (q.2.2 : ℝ) := continuous_subtype_val.comp continuous_snd.snd
    have g3 : Continuous fun q : RawCurve × (I × I) => q.1 q.2.1 := continuous_eval.comp (continuous_fst.prodMk continuous_snd.fst)
    have g4 : Continuous fun q : RawCurve × (I × I) => q.1 q.2.2 := continuous_eval.comp (continuous_fst.prodMk continuous_snd.snd)
    exact (isClosed_le g2 g1).inter ((isClosed_le g1 continuous_const).inter ((hF.preimage g3).inter (hP.preimage g4)))
  have := isClosedMap_fst_of_compactSpace _ h1
  convert this using 1
  ext p
  constructor
  · rintro ⟨x, hx⟩; exact ⟨(p, x), hx, rfl⟩
  · rintro ⟨⟨p', x⟩, hx, rfl⟩; exact ⟨x, hx⟩

theorem measurable_after {P F : Set Sph} (hP : IsClosed P) (hF : IsClosed F) (a : ℝ) :
    MeasurableSet {c : Curve | ∃ t ∈ after P F c, t ≤ a} := by
  convert (closed_after_raw hP hF a).measurableSet.preimage CurveRepMeasurable.measurable_rep using 1
  ext c
  constructor
  · rintro ⟨t, ⟨ht, h1, s, hs, h2⟩, h3⟩
    refine ⟨(⟨t, ht⟩, ⟨s, hs.1, hs.2.trans ht.2⟩), hs.2, h3, ?_, ?_⟩
    · show c.rep _ ∈ F
      rw [← N17_2Chart.run_coe]; exact h1
    · show c.rep _ ∈ P
      rw [← N17_2Chart.run_coe]; exact h2
  · rintro ⟨⟨t, s⟩, h1, h2, h3, h4⟩
    exact ⟨t, ⟨t.2, by rw [N17_2Chart.run_coe]; exact h3, s, ⟨s.2.1, h1⟩, by rw [N17_2Chart.run_coe]; exact h4⟩, h2⟩

variable {α : Type} {F : Set Sph} {Q : α → Set Sph}

theorem measurable_mis {h : Curve → ℝ} (hh : Measurable h) (hI : ∀ c, h c ∈ I) {a : α} (hQ : IsClosed (Q a)) :
    MeasurableSet {c : Curve | Mis Q c (h c) a} := by
  have e : {c : Curve | Mis Q c (h c) a} = ({c | ∃ t ∈ I, c.run t ∈ Q a} ∩ {c | c.firstTime (Q a) ≤ h c})ᶜ := by
    ext c
    rw [mem_compl_iff]
    constructor
    · rintro h1 ⟨h2, h3⟩
      exact h1 _ ⟨(N15_4Fin.ft_mem _ c).1, h3⟩ (run_ft hQ h2)
    · intro h1 s hs h2
      have hsI : s ∈ I := ⟨hs.1, hs.2.trans (hI c).2⟩
      exact h1 ⟨⟨s, hsI, h2⟩, (ft_le' hsI h2).trans hs.2⟩
  rw [e]
  exact ((measurable_visits hQ).inter (measurableSet_le (N37_3.measurable_firstTime hQ) hh)).compl

section Closed
variable [Finite α] (hF : IsClosed F) (hQ : ∀ a, IsClosed (Q a))
include hF hQ

theorem measurable_lev (k : ℕ) : Measurable (lev F Q k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    refine measurable_of_Iic fun a => ?_
    rcases le_or_gt 1 a with ha | ha
    · convert MeasurableSet.univ
      exact eq_univ_of_forall fun c => (lev_mem (k + 1) c).2.trans ha
    · have e : lev F Q (k + 1) ⁻¹' Iic a = ⋃ b, {c | Mis Q c (lev F Q k c) b} ∩ {c | ∃ t ∈ after (Q b) F c, t ≤ a} := by
        ext c
        rw [mem_iUnion]
        constructor
        · intro h
          have h : lev F Q (k + 1) c ≤ a := h
          have h0 : IsClosed (insert (1 : ℝ) {t | ∃ a, Mis Q c (lev F Q k c) a ∧ t ∈ after (Q a) F c}) := by
            rw [insert_eq]
            exact isClosed_singleton.union (isClosed_cand hF hQ k c)
          have h1 := h0.csInf_mem (insert_nonempty _ _) (lev_bdd k c)
          rcases h1 with h1 | ⟨b, hb, h1⟩
          · exact absurd (h.trans_lt ha) (not_lt.2 (ge_of_eq h1))
          · exact ⟨b, hb, _, h1, h⟩
        · rintro ⟨b, hb, t, ht, h1⟩
          exact (lev_le hb ht).trans h1
      rw [e]
      exact MeasurableSet.iUnion fun b => (measurable_mis ih (lev_mem k) (hQ b)).inter (measurable_after (hQ b) hF a)

theorem measurable_reach (k : ℕ) : MeasurableSet {c | reach F Q k c} := by
  induction k with
  | zero => exact MeasurableSet.univ
  | succ k ih =>
    have e : {c | reach F Q (k + 1) c} =
        {c | reach F Q k c} ∩ ⋃ b, {c | Mis Q c (lev F Q k c) b} ∩ {c | ∃ t ∈ after (Q b) F c, t ≤ 1} := by
      ext c
      rw [mem_inter_iff, mem_iUnion]
      exact ⟨fun ⟨h1, b, h2, t, h3⟩ => ⟨h1, b, h2, t, h3, h3.1.2⟩, fun ⟨h1, b, h2, t, h3, _⟩ => ⟨h1, b, h2, t, h3⟩⟩
    rw [e]
    exact ih.inter (MeasurableSet.iUnion fun b =>
      (measurable_mis (measurable_lev hF hQ k) (lev_mem k) (hQ b)).inter (measurable_after (hQ b) hF 1))

theorem measurable_cut (k : ℕ) : Measurable (cut F Q k) :=
  CurveMeas.measurable_part.comp (measurable_id.prodMk (measurable_const.prodMk (measurable_lev hF hQ k)))

/-- The curves which reach level `k` with a cut in `A`. -/
theorem measurable_lvl (k : ℕ) {A : Set Curve} (hA : MeasurableSet A) :
    MeasurableSet {c | reach F Q k c ∧ cut F Q k c ∈ A} := (measurable_reach hF hQ k).inter (measurable_cut hF hQ k hA)

end Closed

theorem measurable_disj {E : Set Sph} (hE : IsClosed E) : MeasurableSet {q : Curve | Disjoint q.trace E} := by
  convert (measurable_visits hE).compl using 1
  ext c
  rw [mem_compl_iff]
  constructor
  · rintro h ⟨t, ht, h1⟩
    exact disjoint_left.1 h ⟨t, ht, rfl⟩ h1
  · intro h
    refine disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ h1
    exact h ⟨t, ht, h1⟩

end IGBlueprint.Lib.N51_2Fin
