import IGBlueprint.Lib.N35_4FinIni
import IGBlueprint.Lib.N21_1PairValidity
import IGBlueprint.Lib.N21_1RestartMeanSum
import IGBlueprint.Lib.N8_1FinGiv
import IGBlueprint.Lib.N20_1T

/-!
# Node 35.4: restart of the avoidance at a fixed time

`Soft T z r` is a Borel version of "the tip misses `z` on `[0,T]`".  `ae_rest`: at a fixed time `s` the
rest of a radial path misses, on a short window, the image of `z` at the time `s`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_4FinRes

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N35_4FinIni
open IGBlueprint.Lib.N20_1T IGBlueprint.Lib.N21_1RestartMean
open IGBlueprint.Lib.RMk (Rec)

/-- A rational time clipped to `[0,T]`. -/
def clip (T : ℝ≥0) (v : ℚ) : ℝ≥0 := min T (v:ℝ).toNNReal

/-- The tip stays away from `z` on `[0,T]`, read at rational times, if the driver moves little. -/
def Soft (T : ℝ≥0) (z : ℂ) (r : Radial) : Prop :=
  (T:ℝ≥0∞) < r.life → (∀ v : ℚ, |r.W (clip T v)-r.W 0| ≤ π/16) →
    ∃ m : ℕ, ∀ u : ℚ, 1/((m:ℝ)+1) ≤ ‖tipM (clip T u) r.W-z‖

theorem measurable_soft (T : ℝ≥0) : Measurable fun p : ℂ × Radial => Soft T p.1 p.2 := by
  have hW (t : ℝ≥0) : Measurable fun p : ℂ × Radial => p.2.W t :=
    (IGBlueprint.Lib.RadTransfer.measurable_W t).comp measurable_snd
  have hl : Measurable fun p : ℂ × Radial => (T:ℝ≥0∞) < p.2.life :=
    measurableSet_setOfPred.1 (measurableSet_lt measurable_const
      (IGBlueprint.Lib.OneUnique.measurable_life.comp measurable_snd))
  refine hl.imp (Measurable.imp (Measurable.forall fun v => ?_)
    (Measurable.exists fun m => Measurable.forall fun u => ?_))
  · exact measurableSet_setOfPred.1 (measurableSet_le
      (continuous_abs.measurable.comp ((hW _).sub (hW 0))) measurable_const)
  · exact measurableSet_setOfPred.1 (measurableSet_le measurable_const
      ((((measurable_tipM (clip T u)).comp (N20_1T.measurable_W.comp measurable_snd)).sub
        measurable_fst).norm))

/-- Rational clipped times are dense in `[0,T]`. -/
theorem all_of_rat {T : ℝ≥0} {E : Set ℝ} (hE : IsClosed E) {f : ℝ≥0 → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (h : ∀ v : ℚ, f (clip T v) ∈ E) : ∀ t ≤ T, f t ∈ E := by
  intro t ht
  have hc : Continuous fun s : ℝ => f (min T s.toNNReal) :=
    hf.comp_continuous (continuous_const.min continuous_real_toNNReal)
      fun s => ⟨bot_le,min_le_left _ _⟩
  have := isClosed_property Rat.denseRange_cast (hE.preimage hc) h (t:ℝ)
  simpa only [mem_preimage, Real.toNNReal_coe, min_eq_right ht] using this

/-- For valid continuous paths `Clean` gives `Soft`. -/
theorem soft_of_clean {T : ℝ≥0} {z : ℂ} {r : Radial} (hc : Continuous r.W) (hv : r.valid)
    (h : Clean T z r) : Soft T z r := by
  intro hT hcl
  have hsub : Icc 0 T ⊆ {t : ℝ≥0 | (t:ℝ≥0∞) < r.life} := fun t ht =>
    (ENNReal.coe_le_coe.2 ht.2).trans_lt hT
  have hosc := all_of_rat (E := Iic (π/16)) isClosed_Iic (f := fun t => |r.W t-r.W 0|)
    ((hc.sub continuous_const).abs.continuousOn) hcl
  have hm := h hT fun v hv' => (show |r.W v-r.W 0| ≤ π/16 from hosc v hv').trans_lt
    (by linarith [Real.pi_pos])
  have hd : ContinuousOn (fun t => ‖r.tip t-z‖) (Icc 0 T) :=
    ((hv.1.mono hsub).sub continuousOn_const).norm
  obtain ⟨t₀,ht₀,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,left_mem_Icc.2 bot_le⟩ hd
  have hpos : 0 < ‖r.tip t₀-z‖ := norm_pos_iff.2 (sub_ne_zero.2 (hm t₀ ht₀.2).2)
  obtain ⟨m,hm'⟩ := exists_nat_one_div_lt hpos
  refine ⟨m,fun u => ?_⟩
  have hu : clip T u ∈ Icc 0 T := ⟨bot_le,min_le_left _ _⟩
  rw [tipM_eq hc (hv.2 _ (hsub hu))]
  exact hm'.le.trans (hmin hu)

/-- For valid continuous paths `Soft` gives the avoidance at all times of the window. -/
theorem miss_of_soft {T : ℝ≥0} {z : ℂ} {r : Radial} (hc : Continuous r.W) (hv : r.valid)
    (h : Soft T z r) (hT : (T:ℝ≥0∞) < r.life) (hcl : ∀ v ≤ T, |r.W v-r.W 0| ≤ π/16) :
    ∀ t ≤ T, r.tip t ≠ z := by
  have hsub : Icc 0 T ⊆ {t : ℝ≥0 | (t:ℝ≥0∞) < r.life} := fun t ht =>
    (ENNReal.coe_le_coe.2 ht.2).trans_lt hT
  obtain ⟨m,hm⟩ := h hT fun v => hcl _ (min_le_left _ _)
  have hd : ContinuousOn (fun t => ‖r.tip t-z‖) (Icc 0 T) :=
    ((hv.1.mono hsub).sub continuousOn_const).norm
  have hall := all_of_rat (E := Ici (1/((m:ℝ)+1))) isClosed_Ici hd fun u => by
    have hu : clip T u ∈ Icc 0 T := ⟨bot_le,min_le_left _ _⟩
    have := hm u
    rwa [tipM_eq hc (hv.2 _ (hsub hu))] at this
  intro t ht he
  have h1 : 1/((m:ℝ)+1) ≤ ‖r.tip t-z‖ := hall t ht
  rw [he,sub_self,norm_zero] at h1
  exact absurd h1 (not_le.2 (by positivity))

theorem ae_soft {q μ : ℝ} (hq : 0 < q) (hq8 : q < 8) {a : CircleWord} (ha : a.ordered)
    {z : ℂ} (hz : z ∈ D) {T : ℝ≥0} (hT0 : 0 < T) (hTπ : (T:ℝ) ≤ π/16) :
    ∀ᵐ r ∂radial q μ a, Soft T z r := by
  by_cases hk : a.killed
  · filter_upwards [(radial_clauses_killed (μ := μ) hq ha hk).2.2.2] with r hr
    intro h
    rw [hr.2.2 hk] at h
    exact absurd h not_lt_zero
  filter_upwards [ae_start (μ := μ) hq hq8 ha hz hT0 hTπ,ae_radial_live_cuts (μ := μ) hq ha hk,
    ae_radial_valid_all (μ := μ) hq ha] with r h1 h2 h3
  exact soft_of_clean h2.1.1 h3.1 h1

/-- The image of `z` at the time of the record (`z` itself if it is swallowed). -/
def image (z : ℂ) (x : Rec) : ℂ := diskMapRead ((InteractingSLE.Sec2.Assembly.enc x.2.1.1,x.1,z) : DiskFlowInput)

theorem measurable_image (z : ℂ) : Measurable (image z) :=
  measurable_diskMapRead.comp (measurable_recInput.comp (measurable_id.prodMk measurable_const))

theorem image_record {r : Radial} (hc : Continuous r.W) (a : CircleWord) (s : ℝ≥0) {z : ℂ}
    (hz : z ∈ radialDomain r.W s) : image z (r.record a s) = radialMap r.W s z := by
  have hpast : Continuous (r.past s).1 := hc.comp (continuous_const.min continuous_id)
  have hW : decodeAngle (InteractingSLE.Sec2.Assembly.enc (r.record a s).2.1.1) = (r.past s).1 :=
    decodeAngle_enc hpast
  have hE : EqOn (r.past s).1 r.W (Iic s) := fun v hv => congrArg r.W (min_eq_right hv)
  have hsol : DiskSol (r.past s).1 s z = DiskSol r.W s z :=
    funext fun y => propext (diskSol_congr_driver hE)
  have hdom : z ∈ radialDomain (r.past s).1 s := by
    change ∃ y, DiskSol (r.past s).1 s z y
    rw [hsol]; exact hz
  unfold image diskMapRead
  simp only [hW]
  rw [ite_eq_left (show z ∈ radialDomain (r.past s).1 (r.record a s).1 from hdom)]
  change (Classical.epsilon (DiskSol (r.past s).1 s z)) s = _
  rw [hsol]
  rfl

/-- **Restart at a fixed time.** The rest of the path misses the image of a surviving point `z` on a
short window, and it is a valid path. -/
theorem ae_rest {q μ : ℝ} (hq : 0 < q) (hq8 : q < 8) {a : CircleWord} (ha : a.ordered)
    (hk : ¬ a.killed) (z : ℂ) (s : ℝ≥0) {T : ℝ≥0} (hT0 : 0 < T) (hTπ : (T:ℝ) ≤ π/16) :
    ∀ᵐ r ∂radial q μ a, (s:ℝ≥0∞) < r.life → (r.rest s).valid ∧
      (z ∈ radialDomain r.W s → Soft T (radialMap r.W s z) (r.rest s)) := by
  have hτ : RecordStop (radial q μ a) Radial.past (fun _ => s) :=
    ⟨aemeasurable_const,fun u => ⟨{r | s≤u},MeasurableSet.const _,ae_of_all _ fun _ => Iff.rfl⟩⟩
  have hlive := ae_radial_live_cuts (μ := μ) hq ha hk
  have h1 := ae_imp_of_ae_restrict (ae_event_at_recordStop (μ := μ) hq ha hk hτ
    (measurable_radialValidityEvent _) fun b hb => ae_radialValidityEvent hq hb)
  have hgiv := radialMarkov_given_all (μ := μ) hq ha _ hτ
  have hS : MeasurableSet {r : Radial | (s:ℝ≥0∞) < r.life} :=
    measurableSet_lt measurable_const IGBlueprint.Lib.OneUnique.measurable_life
  obtain ⟨P,hP,F,X,hX,-,hL⟩ := exists_radialCode_experiment (μ := μ) hq ha hk
  have hprob : IsProbabilityMeasure (radial q μ a) := by
    rw [← hL]
    exact (Measure.isProbabilityMeasure_map_iff hX.2.1.aemeasurable).2 hP
  have hnon : Nonempty Radial := ⟨default⟩
  have h2 := N8_1Fin.ae_of_given hgiv (E := {p : Rec × Radial | image z p.1 ∈ D →
      Soft T (image z p.1) p.2}) (by
    refine measurableSet_setOfPred.2 (Measurable.imp ?_ ?_)
    · exact measurableSet_setOfPred.1
        (((measurable_image z).comp measurable_fst) Metric.isOpen_ball.measurableSet)
    · exact (measurable_soft T).comp
        (((measurable_image z).comp measurable_fst).prodMk measurable_snd)) (by
    filter_upwards [ae_restrict_of_ae hlive,ae_restrict_mem hS] with r hr hrs
    by_cases hD : image z (r.record a s) ∈ D
    · filter_upwards [ae_soft (μ := μ) hq hq8 (hr.2.2 s (le_of_lt hrs)) hD hT0 hTπ] with r' h _
      exact h
    · exact Eventually.of_forall fun _ h => absurd h hD)
  have h2' := ae_imp_of_ae_restrict h2
  filter_upwards [hlive,h1,h2'] with r hr hval hsoft hs
  refine ⟨radialValidityEvent_valid ⟨hr.1.1.comp (continuous_const.add continuous_id),
    fun i => (hr.1.2 i).comp (continuous_const.add continuous_id)⟩ (hval hs),fun hz => ?_⟩
  have h3 : image z (r.record a s) ∈ D → Soft T (image z (r.record a s)) (r.rest s) := hsoft hs
  rw [image_record hr.1.1 a s hz] at h3
  exact h3 (radialMap_mem hz)

end IGBlueprint.Lib.N35_4FinRes
