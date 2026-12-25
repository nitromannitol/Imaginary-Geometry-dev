import MoT.S04L2C

/-!
# Node L2: the last passage at `b` (text Lemma 4.1, first part)

The glued path (`glueP`, part A) has the law `R^{v,d}` (part C), its last visit to `b` is the gluing time, and there it falls into its two parts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S04L2

open S04L1

/-- **Lemma 4.1 of the text, first part** (statement of `Lev.lemma_4_1_last`): for `v > 0`, `d ≥ 0`, `b > 0` the motion `R^{v,d}` has a last
visit `T` to `b`; the pair (`T`, the path read backwards from `T`) has the law of (first zero, path stopped there) of `b + √v B_u - d u`; the
path after `T`, less `b`, has the law `R^{v,d}`; and the two are independent. -/
theorem last_passage {v d b : ℝ} (hv : 0 < v) (hd : 0 ≤ d) (hb : 0 < b) :
    (∀ᵐ x ∂Lev.condPosLaw v d, {t | x t = b}.Nonempty ∧ BddAbove {t | x t = b}) ∧
      (Lev.condPosLaw v d).map (fun x : C(ℝ≥0, ℝ) =>
          ((Lev.lastVisit x b, Lev.toC fun u => x (Lev.lastVisit x b - u)), Lev.toC fun u => x (Lev.lastVisit x b + u) - b)) =
        (Lev.stoppedLaw v d b).prod (Lev.condPosLaw v d) := by
  have hG := map_glueP hv hd hb
  have hgood : ∀ᵐ p ∂(Lev.driftLaw v (-d) b).prod (Lev.condPosLaw v d),
      (p.1 : HalfPath) 0 = b ∧ (p.2 : HalfPath) 0 = 0 ∧ ∀ u : ℝ≥0, 0 < u → 0 < p.2 u :=
    (measurePreserving_fst.quasiMeasurePreserving.ae (ae_driftLaw_zero v (-d) b)).and
      (measurePreserving_snd.quasiMeasurePreserving.ae (ae_condPosLaw hv hd))
  constructor
  · have ht := ae_tendsto_atTop hv hd le_rfl
    rw [condPosFrom_zero hv.le] at ht
    filter_upwards [ht, ae_condPosLaw hv hd] with x hx h0
    obtain ⟨s, hs⟩ := eventually_atTop.1 (hx.eventually_gt_atTop b)
    obtain ⟨t, -, htb⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ s) x.continuous.continuousOn
      ⟨by rw [h0.1]; exact hb.le, (hs s le_rfl).le⟩
    refine ⟨⟨t, htb⟩, ⟨s, fun u hu => ?_⟩⟩
    by_contra h
    exact absurd (hs u (not_le.1 h).le) (by rw [show x u = b from hu]; exact lt_irrefl b)
  · rw [← splitP_eq]
    conv_lhs => rw [← hG]
    rw [Measure.map_map (measurable_splitP b) measurable_glueP, Lev.stoppedLaw, ← stopP_eq]
    have h := Measure.map_prod_map (Lev.driftLaw v (-d) b) (Lev.condPosLaw v d) measurable_stopP measurable_id
    rw [Measure.map_id] at h
    rw [h]
    refine Measure.map_congr ?_
    filter_upwards [hgood] with p hp
    exact splitP_glueP hp.1 hp.2.1 hp.2.2

end MoT.S04L2
