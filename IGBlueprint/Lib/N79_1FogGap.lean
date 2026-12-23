import IGBlueprint.Lib.N79_1FogTxt
import IGBlueprint.Lib.N79_1ImageAe
import IGBlueprint.Lib.N40_2RepOrg
import IGBlueprint.Lib.N20_0Density
import IGBlueprint.Lib.N24_5H
import IGBlueprint.Lib.N21_2FinGlueJ

/-!
# Node 79.1, second line: the law of the gap, and statements on the canonical space

`gap_ac`: every property which holds for almost every gap of the sample holds for Lebesgue almost every gap in `(0, 2π)`.
`ae_push`: a property of the triple which holds almost surely on the sample holds almost surely for its law, without any measurability of the property.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fog

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N22_1Fin

theorem right_gt {p : PairParameters} (hp : p.good) : -2 < p.right := by
  have hl : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have := div_pos hp.2.1 hl
  unfold PairParameters.right; linarith

theorem left_gt {p : PairParameters} (hp : p.good) : -2 < p.left := by
  have hl : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have := div_pos (sub_pos.2 hp.2.2) hl
  unfold PairParameters.left; linarith

theorem ps_good {p : PairParameters} (hp : p.good) : (ps p).good := by
  refine ⟨hp.1.1, ?_⟩
  change -2 < p.left + p.right + 2
  linarith [right_gt hp, left_gt hp]

theorem one_version {p : PairParameters} (hp : p.good) : PlaneVersion (ps p) (planeVersion (ps p)) :=
  N40_2Rep.planeVersion_spec (ps_good hp) hp.1.2

theorem measurable_X (t : ℝ) : Measurable fun e : PlaneRay => e.X t :=
  (measurable_pi_apply t).comp (measurable_snd.fst.comp
    (comap_measurable fun a : PlaneRay => (a.U, a.X, a.η, decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X))))

theorem measurable_gap {p : PairParameters} (hp : p.good) : Measurable (gap p) :=
  (measurable_X 1).comp (one_version hp).1

/-- The gap of the sample has the stationary law. -/
theorem gap_law {p : PairParameters} (hp : p.good) :
    (wpField (ps p).r).map (gap p) = gapLaw (ps p).q (ps p).ρ (ps p).μ := by
  have hg := ps_good hp
  obtain ⟨h1, h2, h3⟩ := N24_5.planeLaw_rayLaw hg
  have h4 := (h3 1).2.1
  have := (N20_0.gapLaw_probability (μ := (ps p).μ) hg.1 hg.2).1
  have e1 : (ps p).rayLaw.map (fun e => e.X 1) = gapLaw (ps p).q (ps p).ρ (ps p).μ := by
    have hm : (ps p).rayLaw.map (fun e => (e.phase (ps p).ρ 1, e.X 1)) = _ := h4.2
    have hu : IsProbabilityMeasure uniformPhase := by
      have h5 : IsProbabilityMeasure (uniformPhase.prod (gapLaw (ps p).q (ps p).ρ (ps p).μ)) := by
        rw [← hm]; exact (Measure.isProbabilityMeasure_map_iff h4.1).2 h1
      have h6 := h5.measure_univ
      rw [← univ_prod_univ, Measure.prod_prod, this.measure_univ, mul_one] at h6
      exact ⟨h6⟩
    have h7 := congrArg (fun μ => μ.map Prod.snd) hm
    simp only [Measure.map_snd_prod, measure_univ, one_smul] at h7
    rw [← h7, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable h4.1]
    rfl
  have hv := one_version hp
  have hm1 : Measurable fun k => (planeVersion (ps p) k).X 1 := (measurable_X 1).comp hv.1
  rw [← e1, ← N24_5.map_fst_entrance hg, ← N24_5.map_snd_entrance hg]
  rw [show gap p = fun k => (planeVersion (ps p) k).X 1 from rfl, Measure.map_map hm1 measurable_snd,
    Measure.map_map (measurable_X 1) measurable_fst]
  exact Measure.map_congr (hv.2.mono fun x hx => by
    show (planeVersion (ps p) x.2).X 1 = x.1.X 1
    rw [hx])

theorem gap_ac {p : PairParameters} (hp : p.good) :
    volume.restrict (Ioo 0 (2 * π)) ≪ (wpField (ps p).r).map (gap p) := by
  have hg := ps_good hp
  rw [gap_law hp]
  have hD := N20_0.continuous_gapDensity (μ := (ps p).μ) hg.1 hg.2
  refine Measure.AbsolutelyContinuous.trans (withDensity_absolutelyContinuous' (f := fun x =>
    ENNReal.ofReal (gapDensity (ps p).q (ps p).ρ (ps p).μ x)) hD.measurable.ennreal_ofReal.aemeasurable ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact ENNReal.ofReal_ne_zero_iff.2 (N20_0.gapDensity_pos _ _ _ hx)
  · refine Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 ?_)
    intro h
    have h1 := (N20_0.gapLaw_probability (μ := (ps p).μ) hg.1 hg.2).1.measure_univ
    unfold gapLaw normalize at h1
    rw [Measure.smul_apply, h] at h1
    simp at h1

/-! ### The canonical space -/

theorem ae_cset {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → ℝ × DiskPair} (hT : Measurable T)
    (h : ∀ᵐ k ∂P, (T k).2.1 ∈ N21_3.Cset) : ∀ᵐ z ∂P.map T, z.2.1 ∈ N21_3.Cset :=
  (ae_map_iff hT.aemeasurable (measurable_snd.fst N21_3.measurableSet_Cset)).2 h

/-- The code of the triple. -/
def tc (z : ℝ × DiskPair) : ℝ × RadialCode × DiskField := (z.1, encodeRadial z.2.1, z.2.2)
/-- The triple of a code. -/
def td (c : ℝ × RadialCode × DiskField) : ℝ × DiskPair := (c.1, decodeRadial c.2.1, c.2.2)

theorem measurable_tc : Measurable tc :=
  measurable_fst.prodMk ((measurable_encodeRadial.comp measurable_snd.fst).prodMk measurable_snd.snd)
theorem measurable_td : Measurable td :=
  measurable_fst.prodMk ((measurable_decodeRadial.comp measurable_snd.fst).prodMk measurable_snd.snd)

theorem td_tc {z : ℝ × DiskPair} (h : z.2.1 ∈ N21_3.Cset) : td (tc z) = z := by
  unfold td tc
  rw [decodeRadial_encode h]

/-- **Transfer to the law of the triple.** -/
theorem ae_push {p : PairParameters} (hp : p.good) {T : Smp p → ℝ × DiskPair} (hT : Measurable T)
    (hc : ∀ᵐ k ∂wpField (ps p).r, (T k).2.1 ∈ N21_3.Cset) {q : ℝ × DiskPair → Prop}
    (h : ∀ᵐ k ∂wpField (ps p).r, q (T k)) : ∀ᵐ z ∂(wpField (ps p).r).map T, q z := by
  have hr := N21_2.seed_r_pos (ps_good hp)
  have : Fact (ps p).good := ⟨ps_good hp⟩
  have i0 : IsProbabilityMeasure (wpField (ps p).r) := (Classical.epsilon_spec
    (N21_2.existsUnique_isWPField_seed (ps_good hp)).exists : IsWPField (wpField (ps p).r)).1
  have i1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  have hm := N21_2.measurable_rep (r := (ps p).r) hr
  set Q : Measure PlaneField := (wpField (ps p).r).map fun k => k.rep
  have i2 : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 i0
  have hred := N21_2.measurable_reduce (ps p).r
  have hQ : Q.map (reduceField (ps p).r) = wpField (ps p).r := by
    rw [Measure.map_map hred hm, show reduceField (ps p).r ∘ (fun k : Smp p => k.rep) = id from
      funext fun k => N21_2.reduce_rep hr k, Measure.map_id]
  have h1 : ∀ᵐ g ∂Q, q (td (tc (T (reduceField (ps p).r g)))) := by
    rw [← hQ] at h hc
    filter_upwards [ae_of_ae_map hred.aemeasurable h, ae_of_ae_map hred.aemeasurable hc] with g h2 h3
    rw [td_tc h3]; exact h2
  have h2 := N79_1Image.ae_map_of_standard (P := fun c => q (td c))
    ((measurable_tc.comp (hT.comp hred)).aemeasurable (μ := Q)) h1
  have h3 : Q.map (tc ∘ (T ∘ reduceField (ps p).r)) = ((wpField (ps p).r).map T).map tc := by
    rw [Measure.map_map measurable_tc hT, ← hQ, Measure.map_map (measurable_tc.comp hT) hred]; rfl
  rw [h3] at h2
  filter_upwards [ae_of_ae_map measurable_tc.aemeasurable h2, ae_cset hT hc] with z h4 h5
  rwa [td_tc h5] at h4

end IGBlueprint.Lib.N79_1Fog
