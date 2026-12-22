import IGBlueprint.Lib.N8_3FinFar
import IGBlueprint.Lib.N5_1End
import IGBlueprint.Lib.N4_5I
import InteractingSLE.Spec.Supplement.SB2VqEnd

/-!
# Node 8.3: where a chord ends

`ae_finish`: a chord that does not end at the pole ends at a real point whose cumulative on its
side is at most `-2`. `finish_left`: for a word with totals above `-2`, changed at `-L` by a last
left mark, such an end point outside the marks of the word lies in `(-∞, -L]`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3Fin

open IGBlueprint InteractingSLE.Theorem14.SB.Vq

theorem measurableSet_bad {w : Word} :
    MeasurableSet {z : ℂ | IsBadPoint w.xL w.xR w.ρL w.ρR z} := by
  have hR : Measurable fun z : ℂ => wR w.xR w.ρR z.re := by
    simp only [wR, Finset.sum_filter]
    exact Finset.measurable_sum _ fun j _ => Measurable.ite
      (measurableSet_le measurable_const Complex.measurable_re) measurable_const measurable_const
  have hL : Measurable fun z : ℂ => wL w.xL w.ρL z.re := by
    simp only [wL, Finset.sum_filter]
    exact Finset.measurable_sum _ fun j _ => Measurable.ite
      (measurableSet_le Complex.measurable_re measurable_const) measurable_const measurable_const
  exact (Complex.measurable_im (measurableSet_singleton 0)).inter
    (((measurableSet_le measurable_const Complex.measurable_re).inter
      (measurableSet_le hR measurable_const)).union
      ((measurableSet_le Complex.measurable_re measurable_const).inter
      (measurableSet_le hL measurable_const)))

theorem ae_finish {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) :
    ∀ᵐ c ∂chordal k w, c.finish ≠ pole →
      ∃ z : ℂ, c.finish = pt z ∧ IsBadPoint w.xL w.xR w.ρL w.ρR z := by
  have := PathMeasurable.sph_borel
  have hS : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hw.1)
  obtain ⟨e, X, ⟨-, ⟨F, B, hE⟩, hae⟩, hXa, hlaw⟩ := hS
  have := hE.1
  have hp : AEMeasurable Stage.path (e.law.map X) := by
    rw [hlaw]; exact PathMeasurable.aemeasurable_path hk.1 hw.1
  have hch : chordal k w = e.law.map (Stage.path ∘ X) := by
    unfold chordal
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable hp hXa]
  have hm : MeasurableSet {c : Curve | c.finish ≠ pole →
      ∃ z : ℂ, c.finish = pt z ∧ IsBadPoint w.xL w.xR w.ρL w.ρR z} := by
    have h1 : MeasurableSet (insert pole (pt '' {z | IsBadPoint w.xL w.xR w.ρL w.ρR z})) :=
      ((OnePoint.isOpenEmbedding_coe (X := ℂ)).measurableEmbedding.measurableSet_image.2
        measurableSet_bad).insert _
    have h2 := N1_1.measurable_run 1 h1
    convert h2 using 1
    ext c
    simp only [mem_ofPred_eq, mem_preimage, mem_insert_iff, mem_image]
    constructor
    · intro h
      by_cases hc : c.finish = pole
      · exact .inl hc
      · obtain ⟨z, hz, hb⟩ := h hc
        exact .inr ⟨z, hb, hz.symm⟩
    · rintro (h | ⟨z, hb, hz⟩) hc
      · exact absurd h hc
      · exact ⟨z, hz.symm, hb⟩
  rw [hch, ae_map_iff (hp.comp_aemeasurable hXa) hm]
  filter_upwards [hE.2.2.2.2.2, hae] with ω hpa hfg
  intro hne
  have hfin : (X ω).path.finish = (X ω).endPoint := N6_3Fin.path_finish_eq hfg.2
  have hl : (X ω).life ≠ ⊤ := fun h => hne (by
    show (X ω).path.finish = pole
    rw [hfin, Stage.endPoint, ite_eq_left h])
  set T := (X ω).life.toNNReal with hT
  have hTl : (T : ℝ≥0∞) = (X ω).life := ENNReal.coe_toNNReal hl
  have hT0 : 0 < T := by
    refine pos_iff_ne_zero.2 fun h0 => hw.2 (hpa.isForcePath.threshold_of_eq_zero ?_)
    show (X ω).life = 0
    rw [← hTl, h0]; rfl
  have hcV : Continuous fun s => ((X ω).W s, fun i : Fin w.left.length => (X ω).left w i s,
      fun i : Fin w.right.length => (X ω).right w i s) :=
    hfg.1.1.prodMk ((continuous_pi fun i : Fin w.left.length => hfg.1.2.1 .left i.val).prodMk
      (continuous_pi fun i : Fin w.right.length => hfg.1.2.1 .right i.val))
  have hlim := (hcV.tendsto T).mono_left (nhdsWithin_le_nhds (s := Iio T))
  refine ⟨(X ω).η T, ?_, ?_⟩
  · show (X ω).path.finish = _
    rw [hfin, Stage.endPoint, ite_eq_right hl]
  · refine tip_bad_of_tendsto (a := k) (β := fun t => B t ω) hT0 ?_ ?_ hlim
      (hpa.isForcePath.threshold_of_tendsto hT0 hTl hlim)
    · rw [hTl]; exact hpa
    · rw [hTl]; exact hfg.2.1

/-- The cumulative beyond all marks is the total. -/
theorem cum_beyond {u : Word} {s : Side} {r : ℝ} (h : ∀ m ∈ u.atSide s, |m.1| ≤ r) :
    u.cum s r = u.total s := by
  unfold Word.cum Word.total
  exact Finset.sum_congr rfl fun i _ => ite_eq_left (h _ (List.get_mem _ _))

theorem finish_left {u : Word} (hu : u.ordered) {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    (hb : ∀ s, ∀ m ∈ u.atSide s, |m.1| < R) (hbL : ∀ m ∈ u.left, |m.1| < L)
    (ht : ∀ s, -2 < u.total s) {z : ℂ}
    (h : IsBadPoint (u.lastLeft L).xL (u.lastLeft L).xR (u.lastLeft L).ρL (u.lastLeft L).ρR z)
    (hz : R ≤ ‖z‖) : ∃ x : ℝ, x ≤ -L ∧ pt z = realPt x := by
  obtain ⟨him, h⟩ := h
  have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  have hzn : ‖z‖ = |z.re| := by rw [hzr]; simp
  have ho := ordered_last hu hL hbL
  refine ⟨z.re, ?_, by rw [hzr]; simp [realPt]⟩
  rcases h with ⟨h0, h⟩ | ⟨h0, h⟩
  · rw [show wR (u.lastLeft L).xR (u.lastLeft L).ρR z.re = (u.lastLeft L).cum .right z.re from
      (N5_1End.cum_right_eq _ ho _).symm] at h
    rw [cum_last_right, cum_beyond fun m hm => ?_] at h
    · linarith [ht .right]
    · rw [hzn, abs_of_nonneg h0] at hz
      exact (hb .right m hm).le.trans hz
  · by_contra hlt
    push Not at hlt
    have hneg : z.re < 0 := by
      refine lt_of_le_of_ne h0 fun h1 => ?_
      rw [hzn, h1, abs_zero] at hz
      linarith
    have e : wL (u.lastLeft L).xL (u.lastLeft L).ρL z.re = (u.lastLeft L).cum .left |z.re| := by
      rw [N5_1End.cum_left_eq _ ho hneg]
      simp only [wL, Pi.neg_apply, neg_le_neg_iff]
    have hlt' : |z.re| < L := by rw [abs_of_neg hneg]; linarith
    rw [e, cum_last_left _ hL, ite_eq_right (not_le.2 hlt'), add_zero,
      cum_beyond fun m hm => ?_] at h
    · linarith [ht .left]
    · rw [hzn] at hz
      exact (hb .left m hm).le.trans hz

end IGBlueprint.Lib.N8_3Fin
