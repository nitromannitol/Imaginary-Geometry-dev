import IGBlueprint.Lib.N28_4FinDimD
import IGBlueprint.Lib.N28_4FinRot
import InteractingSLE.WangWu.BridgeTrace

/-!
# Companion of node 28.4: fixed points are missed

`ae_notMem_range`: a fixed point other than the seed is almost surely not on the trace of the
whole-plane path. The trace has dimension below two, hence zero area; by Fubini almost every point
is missed; by rotation and scale invariance of the law of the trace, every point is.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_4Fin
open IGBlueprint IGBlueprint.Lib

/-- A path which comes within every distance of `v` at rational times of one bounded interval. -/
def Hits : Set ((ℝ → ℂ) × ℂ) :=
  {x | ∃ N : ℕ, ∀ m : ℕ, ∃ r : ℚ, |(r : ℝ)| ≤ N ∧ ‖x.1 r - x.2‖ < 1/((m : ℝ)+1)}

theorem measurableSet_hits : MeasurableSet Hits := by
  refine measurableSet_setOfPred.2 (Measurable.exists fun N => Measurable.forall fun m =>
    Measurable.exists fun r => Measurable.and measurable_const (measurableSet_setOfPred.1 ?_))
  exact measurableSet_lt (((measurable_pi_apply (r : ℝ)).comp measurable_fst).sub measurable_snd).norm
    measurable_const

theorem mem_hits_iff {f : ℝ → ℂ} (hf : Continuous f) (v : ℂ) : (f, v) ∈ Hits ↔ v ∈ range f := by
  constructor
  · rintro ⟨N, h⟩
    choose r hr hv using h
    obtain ⟨t, -, φ, hφ, ht⟩ := (isCompact_Icc (a := -(N : ℝ)) (b := N)).tendsto_subseq
      (x := fun m => (r m : ℝ)) fun m => abs_le.1 (hr m)
    refine ⟨t, tendsto_nhds_unique ((hf.tendsto t).comp ht) ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => (hv (φ m)).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  · rintro ⟨t, rfl⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (|t|)
    refine ⟨N, fun m => ?_⟩
    have ho : IsOpen {x : ℝ | |x| < N ∧ ‖f x - f t‖ < 1/((m : ℝ)+1)} :=
      (isOpen_lt continuous_abs continuous_const).inter
        (isOpen_lt (hf.sub continuous_const).norm continuous_const)
    obtain ⟨r, hr⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open ho
      ⟨t, hN, by rw [sub_self, norm_zero]; positivity⟩
    exact ⟨r, hr.1.le, hr.2⟩

theorem ae_continuous_eta {p : Seed} (hp : p.good) : ∀ᵐ e ∂p.rayLaw, Continuous e.η :=
  (N24_5.planeLaw_rayLaw hp).2.1.mono fun _ h => N24_5.continuous_η_of_generated h.1

/-- The probability that a point is on the trace. -/
def hp (p : Seed) (v : ℂ) : ℝ≥0∞ := p.rayLaw.map PlaneRay.η {f | (f, v) ∈ Hits}

theorem measurableSet_hits_sec (v : ℂ) : MeasurableSet {f : ℝ → ℂ | (f, v) ∈ Hits} :=
  measurable_prodMk_right measurableSet_hits

theorem hp_eq {p : Seed} (hg : p.good) (v : ℂ) : hp p v = p.rayLaw {e | v ∈ range e.η} := by
  unfold hp
  rw [Measure.map_apply measurable_eta (measurableSet_hits_sec v)]
  refine measure_congr ?_
  filter_upwards [ae_continuous_eta hg] with e he
  exact propext (mem_hits_iff he v)

theorem hp_image {p : Seed} (hg : p.good) {g : ℝ → ℝ} (hgs : Function.Surjective g) {a : ℂ} (ha : a ≠ 0)
    (h : p.rayLaw.map (fun e t => a * e.η (g t)) = p.rayLaw.map PlaneRay.η) (hgc : Continuous g) (v : ℂ) :
    hp p (a * v) = hp p v := by
  have hm : Measurable fun (e : PlaneRay) (t : ℝ) => a * e.η (g t) :=
    Measurable.of_eval fun t => (N24_5.measurable_rayη (g t)).const_mul a
  rw [hp_eq hg v]
  unfold hp
  rw [← h, Measure.map_apply hm (measurableSet_hits_sec _)]
  refine measure_congr ?_
  filter_upwards [ae_continuous_eta hg] with e he
  refine propext ((mem_hits_iff (continuous_const.mul (he.comp hgc)) (a * v)).trans ?_)
  constructor
  · rintro ⟨t, ht⟩; exact ⟨g t, mul_left_cancel₀ ha ht⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨s, rfl⟩ := hgs t
    exact ⟨s, rfl⟩

/-- The probability does not depend on the point. -/
theorem hp_const {p : Seed} (hg : p.good) {v : ℂ} (hv : v ≠ 0) : hp p v = hp p 1 := by
  have h1 := hp_image (a := cis v.arg) hg Function.surjective_id (Complex.exp_ne_zero _) (rayLaw_rotate hg v.arg)
    continuous_id (‖v‖ : ℂ)
  have h2 := hp_image (a := (Real.exp (-(-Real.log ‖v‖)) : ℂ)) hg (g := fun t => t + -Real.log ‖v‖)
    (fun t => ⟨t + Real.log ‖v‖, by ring⟩) (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')
    (rayLaw_scale hg _) (by fun_prop) 1
  rw [neg_neg, Real.exp_log (norm_pos_iff.2 hv), mul_one] at h2
  rw [← h2, ← h1]
  congr 1
  rw [mul_comm]; exact (Complex.norm_mul_exp_arg_mul_I v).symm

theorem volume_zero_of_dimH {A : Set ℂ} {d : ℝ} (hd : d < 2) (h : dimH A ≤ ENNReal.ofReal d) :
    volume A = 0 := by
  refine InteractingSLE.volume_eq_zero_of_dimH_lt_two (h.trans_lt ?_)
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hd

/-- **A fixed point other than the seed is almost surely missed.** -/
theorem ae_notMem_range {p : Seed} (hg : p.good) (hq : p.q < 4) {v : ℂ} (hv : v ≠ 0) :
    ∀ᵐ e ∂p.rayLaw, v ∉ range e.η := by
  have hP : IsProbabilityMeasure p.rayLaw := (N24_5.planeLaw_rayLaw hg).1
  have hP' : IsProbabilityMeasure (p.rayLaw.map PlaneRay.η) :=
    (Measure.isProbabilityMeasure_map_iff measurable_eta.aemeasurable).2 hP
  have hvol : ∀ᵐ f ∂p.rayLaw.map PlaneRay.η, volume {v : ℂ | (f, v) ∈ Hits} = 0 := by
    refine (ae_map_iff measurable_eta.aemeasurable (measurableSet_eq_fun
      (measurable_measure_prodMk_left measurableSet_hits) measurable_const)).2 ?_
    filter_upwards [ae_continuous_eta hg, ae_dimH_range hg hq] with e he hd
    have : {v : ℂ | (e.η, v) ∈ Hits} = range e.η := by ext v; exact mem_hits_iff he v
    change volume {v : ℂ | (e.η, v) ∈ Hits} = 0
    rw [this]
    exact volume_zero_of_dimH (by linarith) hd
  have h0 : ((p.rayLaw.map PlaneRay.η).prod (volume : Measure ℂ)) Hits = 0 := by
    rw [Measure.prod_apply measurableSet_hits]
    exact (lintegral_congr_ae hvol).trans lintegral_zero
  have h1 : ∀ᵐ v : ℂ, hp p v = 0 := by
    rw [Measure.prod_apply_symm measurableSet_hits, lintegral_eq_zero_iff
      (measurable_measure_prodMk_right measurableSet_hits)] at h0
    exact h0
  obtain ⟨u, hu0, hu⟩ : ∃ u : ℂ, u ≠ 0 ∧ hp p u = 0 := by
    have h2 : ∀ᵐ v : ℂ, v ≠ 0 := by
      refine ae_iff.2 ?_
      simp
    exact (h2.and h1).exists
  have h3 := (hp_const hg hv).trans ((hp_const hg hu0).symm.trans hu)
  rw [hp_eq hg] at h3
  exact measure_eq_zero_iff_ae_notMem.1 h3

end IGBlueprint.Lib.N28_4Fin
