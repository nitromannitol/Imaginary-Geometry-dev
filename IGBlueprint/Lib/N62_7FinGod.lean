import IGBlueprint.Lib.N62_7FinDefs
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N43_3FinSliCrv
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N11_1RepRec

/-!
# Node 62.7: the condition on the chords is measurable

`goodStep : GoodStep`, jointly in the length of the bank and the chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N62_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric sph_secondCountable PathMeasurable.sph_borel

/-- The bank of length `q` is not touched. -/
def Clear (q : ℝ) (c : Curve) : Prop := ∀ x ∈ Ico (-q) 0, realPt x ∉ c.trace

theorem meas_clear (q : ℝ) : MeasurableSet {c : Curve | Clear q c} := by
  have hC : ∀ m : ℕ, IsClosed ((realPt '' Icc (-q) (-(1/((m:ℝ)+1)))) ×ˢ (univ : Set Sph)) := fun m =>
    ((isCompact_Icc.image N43_3Fin.continuous_realPt).isClosed).prod isClosed_univ
  have he : {c : Curve | Clear q c} =
      ⋂ m : ℕ, {c : Curve | ∃ z ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, (c.run z.1, c.run z.2) ∈
        (realPt '' Icc (-q) (-(1/((m:ℝ)+1)))) ×ˢ (univ : Set Sph)}ᶜ := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
    constructor
    · rintro h m ⟨z, ⟨h1, -⟩, ⟨x, hx, hx'⟩, -⟩
      have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      exact h x ⟨hx.1, by linarith [hx.2]⟩ ⟨z.1, h1, hx'.symm⟩
    · rintro h x hx ⟨s, hs, hs'⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (neg_pos.2 hx.2)
      exact h m ⟨(s, s), ⟨hs, hs⟩, ⟨x, ⟨hx.1, by linarith⟩, hs'.symm⟩, trivial⟩
  rw [he]
  exact MeasurableSet.iInter fun m => (N4_5I.meas_exists (isCompact_Icc.prod isCompact_Icc) (hC m)).compl

/-- The condition is open in the length. -/
theorem clear_iff (r : ℝ) (c : Curve) : Clear r c ↔ r ≤ 0 ∨ ∃ q : ℚ, r < q ∧ Clear q c := by
  constructor
  · intro h
    rcases le_or_gt r 0 with hr | hr
    · exact .inl hr
    refine .inr ?_
    have h1 : realPt (-r) ∉ c.trace := h _ ⟨le_rfl, by linarith⟩
    have hcl : IsClosed (realPt ⁻¹' c.trace) :=
      ((isCompact_Icc.image (N59_2Fin.continuous_run c)).isClosed).preimage N43_3Fin.continuous_realPt
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl (-r) h1
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r < r + ε by linarith)
    refine ⟨q, hq1, fun x hx hc => ?_⟩
    rcases le_or_gt (-r) x with h2 | h2
    · exact h x ⟨h2, hx.2⟩ hc
    · refine hb (show x ∈ ball (-r) ε from ?_) hc
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1]
  · rintro (h | ⟨q, hq, h⟩) x hx
    · exact absurd hx.2 (not_lt.2 (by linarith [hx.1]))
    · exact h x ⟨by linarith [hx.1], hx.2⟩

/-- The order on the negative ray. -/
def Ordr (c : Curve) : Prop := ∀ p ∈ unitInterval, ∀ t ∈ unitInterval, p < t → ∀ x < (0 : ℝ), ∀ y < (0 : ℝ),
    c.run p = realPt x → c.run t = realPt y → y < x

theorem meas_ordr : MeasurableSet {c : Curve | Ordr c} := by
  let C : ℕ → Set (Sph × Sph) := fun m =>
    (fun z : ℝ × ℝ => (realPt z.1, realPt z.2)) '' ((Icc (-(m:ℝ)) (-(1/((m:ℝ)+1))) ×ˢ Icc (-(m:ℝ)) (-(1/((m:ℝ)+1)))) ∩
      {z | z.1 ≤ z.2})
  have hC : ∀ m, IsClosed (C m) := fun m => by
    refine (((isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_fst continuous_snd)).image ?_).isClosed
    exact (N43_3Fin.continuous_realPt.comp continuous_fst).prodMk (N43_3Fin.continuous_realPt.comp continuous_snd)
  have he : {c : Curve | Ordr c} = ⋂ n : ℕ, ⋂ m : ℕ, {c : Curve | ∃ z ∈ N4_5I.Kn n, (c.run z.1, c.run z.2) ∈ C m}ᶜ := by
    ext c
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
    constructor
    · rintro h n m ⟨z, ⟨⟨h1, h2⟩, h3⟩, ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hxy⟩, hz⟩⟩
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      simp only [mem_ofPred_eq] at h3 hxy
      have h4 := congrArg Prod.fst hz
      have h5 := congrArg Prod.snd hz
      have := h z.1 h1 z.2 h2 (by linarith) x (by have := hx.2; simp only at this; linarith) y
        (by have := hy.2; simp only at this; linarith) h4.symm h5.symm
      linarith
    · intro h p hp t ht hpt x hx y hy h1 h2
      by_contra hn
      obtain ⟨n, hn'⟩ := exists_nat_one_div_lt (sub_pos.2 hpt)
      obtain ⟨m1, hm1⟩ := exists_nat_one_div_lt (neg_pos.2 hy)
      obtain ⟨m2, hm2⟩ := exists_nat_gt (-x)
      set m := max m1 m2
      have h3 : 1 / ((m : ℝ) + 1) ≤ 1 / ((m1 : ℝ) + 1) := by
        have : (m1 : ℝ) ≤ m := by exact_mod_cast le_max_left _ _
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have h4 : (m2 : ℝ) ≤ m := by exact_mod_cast le_max_right _ _
      have hxy : x ≤ y := not_lt.1 hn
      exact h n m ⟨(p, t), ⟨⟨hp, ht⟩, by simp only [mem_ofPred_eq]; linarith⟩,
        ⟨(x, y), ⟨⟨⟨by simp only; linarith, by simp only; linarith⟩, ⟨by simp only; linarith, by simp only; linarith⟩⟩, hxy⟩,
          by rw [h1, h2]⟩⟩
  rw [he]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun m =>
    (N4_5I.meas_exists (N4_5I.isCompact_Kn n) (hC m)).compl

/-- **The condition on the chords is measurable.** -/
theorem goodStep : GoodStep := by
  have he : {p : ℝ × Curve | Good p.1 p.2} =
      (Prod.snd ⁻¹' ({c : Curve | c.Simple} ∩ {c | c.run 0 ∈ ({pt 0} : Set Sph)} ∩ {c | c.run 1 ∈ ({pole} : Set Sph)} ∩
        {c | c.trace ⊆ closure half} ∩ {c | Ordr c})) ∩
      ({p : ℝ × Curve | p.1 ≤ 0} ∪ ⋃ q : ℚ, Iio (q:ℝ) ×ˢ {c | Clear q c}) := by
    ext ⟨r, c⟩
    have h1 : (r, c) ∈ ({p : ℝ × Curve | p.1 ≤ 0} ∪ ⋃ q : ℚ, Iio (q:ℝ) ×ˢ {c | Clear q c}) ↔ Clear r c := by
      rw [clear_iff]
      simp [mem_iUnion]
    rw [mem_inter_iff, h1]
    constructor
    · intro h
      exact ⟨⟨⟨⟨⟨h.simple, h.start⟩, h.finish⟩, h.sub⟩, h.order⟩, h.clear⟩
    · rintro ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩
      exact ⟨a1, a2, a3, a4, a6, a5⟩
  unfold GoodStep
  rw [he]
  refine MeasurableSet.inter ?_ ?_
  · refine measurable_snd ((((N4_5I.measurableSet_simple.inter ?_).inter ?_).inter ?_).inter meas_ordr)
    · exact N1_1.measurable_run 0 (isClosed_singleton.measurableSet)
    · exact N1_1.measurable_run 1 (isClosed_singleton.measurableSet)
    · exact N11_1Rep.meas_sub isClosed_closure
  · refine (measurableSet_le measurable_fst measurable_const).union (MeasurableSet.iUnion fun q => ?_)
    exact measurableSet_Iio.prod (meas_clear q)

end IGBlueprint.Lib.N62_7Fin
