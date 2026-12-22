import IGBlueprint.Lib.N35_4FinSew
import IGBlueprint.Lib.N35_4FinCho
import IGBlueprint.Lib.N35_2Fin
import IGBlueprint.Lib.N21_1PartsTerminal

/-!
# Node 35.4, second half: the radial paths

`ae_notMem_radial`: a fixed point of the punctured disk is missed.  `ae_volume_radial`: the trace has
area zero (Fubini, with the Borel version of the tip).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N35_4FinRad

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N35_4FinRes
open IGBlueprint.Lib.N35_4FinSew IGBlueprint.Lib.N20_1T

/-- The paths of a legal word with total force above `-2`. -/
structure Fine (r : Radial) : Prop where
  life : r.life = ⊤
  valid : r.valid
  lim : Tendsto r.tip atTop (𝓝 0)
  cont : Continuous r.W

theorem Fine.lt {r : Radial} (h : Fine r) (t : ℝ≥0) : (t:ℝ≥0∞) < r.life := by
  rw [h.life]; exact ENNReal.coe_lt_top

theorem Fine.tip_cont {r : Radial} (h : Fine r) : Continuous r.tip := by
  rw [← continuousOn_univ]
  exact h.valid.1.mono fun t _ => h.lt t

/-- The trace of the path consists of the tips and the target. -/
theorem Fine.trace_subset {r : Radial} (h : Fine r) : r.path.finiteTrace ⊆ range r.tip ∪ {0} := by
  set f : ℝ → Sph := fun u => if u < 1 then pt (r.tip (u/(1-u)).toNNReal) else pt 0 with hf
  have hpη : Continuous fun t => pt (r.tip t) := OnePoint.continuous_coe.comp h.tip_cont
  have hcont : ContinuousOn f unitInterval := by
    intro u hu
    rcases hu.2.lt_or_eq with h1 | h1
    · have hev : f =ᶠ[𝓝 u] fun v => pt (r.tip (v/(1-v)).toNNReal) := by
        filter_upwards [Iio_mem_nhds h1] with v hv
        simp [hf, show v < 1 from hv]
      refine (ContinuousAt.congr ?_ hev.symm).continuousWithinAt
      have hr : ContinuousAt (fun v : ℝ => v/(1-v)) u :=
        continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 (ne_of_gt h1))
      exact hpη.continuousAt.comp (continuous_real_toNNReal.continuousAt.comp hr)
    · subst h1
      have hsub : unitInterval ⊆ Iic (1:ℝ) := fun x hx => hx.2
      refine ContinuousWithinAt.mono ?_ hsub
      rw [← continuousWithinAt_Iio_iff_Iic]
      show Tendsto f (𝓝[<] 1) (𝓝 (f 1))
      have hf1 : f 1 = pt 0 := by simp [hf]
      rw [hf1]
      have hev : f =ᶠ[𝓝[<] 1] fun v => pt (r.tip (v/(1-v)).toNNReal) :=
        eventually_nhdsWithin_of_forall fun v hv => by simp [hf, show v < 1 from hv]
      refine Tendsto.congr' hev.symm ?_
      have hr : Tendsto (fun v : ℝ => (v/(1-v)).toNNReal) (𝓝[<] 1) atTop :=
        tendsto_real_toNNReal_atTop.comp IGBlueprint.Lib.N1_2.tendsto_ratio
      exact ((OnePoint.continuous_coe.tendsto (0:ℂ)).comp h.lim).comp hr
  intro z hz
  change pt z ∈ (Curve.ofFun f).trace at hz
  rw [N5_2.trace_ofFun hcont] at hz
  obtain ⟨u,-,hu⟩ := hz
  simp only [hf] at hu
  split_ifs at hu with h1
  · exact Or.inl ⟨_,OnePoint.coe_injective hu⟩
  · exact Or.inr (OnePoint.coe_injective hu).symm

theorem Fine.tip_mem {r : Radial} (h : Fine r) (t : ℝ≥0) : r.tip t ∈ closure D :=
  RadSew.tip_mem_closure h.cont (h.valid.2 t (h.lt t))

variable {q μ : ℝ} {a : CircleWord}

theorem not_killed (hq : 0 < q) (ha : a.legal) (hc : -2 < a.total) : ¬ a.killed := by
  intro hk
  have hprob := N21_1Parts.isProbabilityMeasure_radial (μ := 0) hq ha.1
  obtain ⟨r,h1,h2⟩ := ((N35_2Fin.clause_one (μ := 0) hq ha hc).and
    (radial_clauses_killed (μ := 0) hq ha.1 hk).2.2.2).exists
  exact ENNReal.zero_ne_top ((h2.2.2 hk).symm.trans h1.1)

theorem ae_fine (hq : 0 < q) (ha : a.legal) (hc : -2 < a.total) :
    ∀ᵐ r ∂radial q μ a, Fine r := by
  filter_upwards [N35_2Fin.clause_one (μ := μ) hq ha hc,
    ae_radial_live_cuts (μ := μ) hq ha.1 (not_killed hq ha hc)] with r h1 h2
  exact ⟨h1.1,h1.2.1,h1.2.2,h2.1.1⟩

/-- **The radial tip misses a fixed point of the disk at all times.** -/
theorem ae_tip_ne (hq : 0 < q) (hq8 : q < 8) (ha : a.legal) (hc : -2 < a.total) {z : ℂ}
    (hz : z ∈ D) : ∀ᵐ r ∂radial q μ a, ∀ t, r.tip t ≠ z := by
  have hrest := ae_all_iff.2 fun s : ℚ => ae_all_iff.2 fun n : ℕ =>
    ae_rest (μ := μ) hq hq8 ha.1 (not_killed hq ha hc) z (s:ℝ).toNNReal (len_pos n) (len_le n)
  filter_upwards [ae_fine (μ := μ) hq ha hc,hrest] with r hr h
  exact tip_ne hr.cont hr.valid hr.life hz fun s n => h s n (hr.lt _)

/-- **A fixed point of the punctured disk is missed.** -/
theorem ae_notMem_radial (hq : 0 < q) (hq8 : q < 8) (ha : a.legal) (hc : -2 < a.total) {z : ℂ}
    (hz : z ∈ D) (hz0 : z ≠ 0) : ∀ᵐ r ∂radial q μ a, pt z ∉ r.path.trace := by
  filter_upwards [ae_fine (μ := μ) hq ha hc,ae_tip_ne (μ := μ) hq hq8 ha hc hz] with r hr h hmem
  rcases hr.trace_subset hmem with ⟨t,ht⟩ | h0
  · exact h t ht
  · exact hz0 h0

/-- The tip stays away from `z` up to the time `n`, read at rational times. -/
def Far (n : ℕ) (z : ℂ) (r : Radial) : Prop :=
  ∃ m : ℕ, ∀ u : ℚ, 1/((m:ℝ)+1) ≤ ‖tipM (clip n u) r.W-z‖

theorem measurable_far (n : ℕ) : Measurable fun p : ℂ × Radial => Far n p.1 p.2 :=
  Measurable.exists fun _ => Measurable.forall fun u =>
    measurableSet_setOfPred.1 (measurableSet_le measurable_const
      ((((measurable_tipM (clip n u)).comp (N20_1T.measurable_W.comp measurable_snd)).sub
        measurable_fst).norm))

theorem Fine.far_iff {r : Radial} (h : Fine r) (n : ℕ) (z : ℂ) :
    Far n z r ↔ ∀ t ≤ (n:ℝ≥0), r.tip t ≠ z := by
  have he : ∀ t, tipM t r.W = r.tip t := fun t => tipM_eq h.cont (h.valid.2 t (h.lt t))
  have hd : Continuous fun t => ‖r.tip t-z‖ := (h.tip_cont.sub continuous_const).norm
  constructor
  · rintro ⟨m,hm⟩ t ht hz
    have h1 : 1/((m:ℝ)+1) ≤ ‖r.tip t-z‖ := all_of_rat (E := Ici (1/((m:ℝ)+1))) isClosed_Ici
      hd.continuousOn (fun u => by have := hm u; rwa [he] at this) t ht
    rw [hz,sub_self,norm_zero] at h1
    exact absurd h1 (not_le.2 (by positivity))
  · intro hm
    obtain ⟨t₀,ht₀,hmin⟩ := isCompact_Icc.exists_isMinOn
      ⟨0,left_mem_Icc.2 (bot_le : (0:ℝ≥0) ≤ n)⟩ hd.continuousOn
    obtain ⟨m,hm'⟩ := exists_nat_one_div_lt (norm_pos_iff.2 (sub_ne_zero.2 (hm t₀ ht₀.2)))
    refine ⟨m,fun u => ?_⟩
    rw [he]
    exact hm'.le.trans (hmin ⟨bot_le,min_le_left _ _⟩)

/-- **The radial trace has area zero.** -/
theorem ae_volume_radial (hq : 0 < q) (hq8 : q < 8) (ha : a.legal) (hc : -2 < a.total) :
    ∀ᵐ r ∂radial q μ a, volume r.path.finiteTrace = 0 := by
  have hprob := N21_1Parts.isProbabilityMeasure_radial (μ := μ) hq ha.1
  let S : Set (ℂ × Radial) := {p | p.1 ∈ D ∧ ∃ n : ℕ, ¬ Far n p.1 p.2}
  have hS : MeasurableSet S :=
    (measurable_fst Metric.isOpen_ball.measurableSet).inter
      (measurableSet_setOfPred.2 (Measurable.exists fun n => (measurable_far n).not))
  have h0 : ((volume : Measure ℂ).prod (radial q μ a)) S = 0 := by
    rw [Measure.measure_prod_null hS]
    refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ D
    · have h1 : ∀ᵐ r ∂radial q μ a, ¬ (z,r) ∈ S := by
        filter_upwards [ae_fine (μ := μ) hq ha hc,ae_tip_ne (μ := μ) hq hq8 ha hc hz] with r hr h
        rintro ⟨-,n,hn⟩
        exact hn ((hr.far_iff n z).2 fun t _ => h t)
      have h2 := ae_iff.1 h1
      have h3 : Prod.mk z ⁻¹' S = {r | ¬ ¬ (z,r) ∈ S} := by ext r; exact not_not.symm
      show (radial q μ a) (Prod.mk z ⁻¹' S) = 0
      rw [h3]
      exact h2
    · exact measure_mono_null (fun r hr => absurd hr.1 hz) measure_empty
  have h1 : ∀ᵐ r ∂radial q μ a, volume {z | (z,r) ∈ S} = 0 :=
    Measure.measure_ae_null_of_prod_null (μ := radial q μ a) (ν := (volume : Measure ℂ))
      (s := {p : Radial × ℂ | (p.2,p.1) ∈ S}) (by
        rw [← Measure.prod_swap, Measure.map_apply measurable_swap (by exact measurable_swap hS)]
        exact h0)
  filter_upwards [h1,ae_fine (μ := μ) hq ha hc] with r h2 hr
  have hsub : r.path.finiteTrace ⊆ {z | (z,r) ∈ S} ∪ (Metric.sphere (0:ℂ) 1 ∪ {0}) := by
    intro z hz
    rcases hr.trace_subset hz with ⟨t,ht⟩ | h3
    · have hcl := hr.tip_mem t
      rw [ht] at hcl
      unfold D at hcl
      rw [closure_ball _ one_ne_zero,← Metric.ball_union_sphere] at hcl
      rcases hcl with h4 | h4
      · left
        obtain ⟨n,hn⟩ := exists_nat_ge t
        exact ⟨h4,n,fun hf => (hr.far_iff n z).1 hf t hn ht⟩
      · exact Or.inr (Or.inl h4)
    · exact Or.inr (Or.inr h3)
  refine measure_mono_null hsub (measure_union_null h2 (measure_union_null ?_ (measure_singleton _)))
  exact Measure.addHaar_sphere _ _ _

end IGBlueprint.Lib.N35_4FinRad
