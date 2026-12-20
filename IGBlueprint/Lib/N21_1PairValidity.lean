import IGBlueprint.Lib.N21_1PairWindowRestart
import IGBlueprint.Lib.RMkResume

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.RadSew

/-- A countable Borel certificate for every rational start and pole. -/
def radialValidityEvent (N : ℕ) (r : Radial) : Prop :=
  ∀ s T x : ℚ,wordWindowEvent N (T:ℝ).toNNReal x ((decodeRadial (encodeRadial r)).rest (s:ℝ).toNNReal)

theorem measurable_radialValidityEvent (N : ℕ) : Measurable (radialValidityEvent N) := by
  exact Measurable.forall fun s => Measurable.forall fun T => Measurable.forall fun x =>
    (measurable_wordWindowEvent N (T:ℝ).toNNReal x).comp
      (measurable_restRadial_eval.comp (measurable_encodeRadial.prodMk measurable_const))

theorem wordWindowEvent_of_dead {N : ℕ} {T : ℝ≥0} {x : ℝ} {r : Radial} (hr : r.life=0) :
    wordWindowEvent N T x r := by simp [wordWindowEvent,decodeRadial,encodeRadial,hr]

/-- The initial-window theorem and conditional restart theorem give the
countable certificate for every ordered radial word. -/
theorem ae_radialValidityEvent {q μ : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.ordered) :
    ∀ᵐ r ∂radial q μ a,radialValidityEvent a.data.length r := by
  by_cases hk : a.killed
  · filter_upwards [(radial_clauses_killed (μ := μ) hq ha hk).2.2.2] with r hr
    intro s T x
    apply wordWindowEvent_of_dead
    change (decodeRadial (encodeRadial r)).life-((s:ℝ).toNNReal:ℝ≥0∞)=0
    simp [decodeRadial,encodeRadial,hr.2.2 hk]
  rw [show (fun r => radialValidityEvent a.data.length r)=(fun r => ∀ s T x : ℚ,
      wordWindowEvent a.data.length (T:ℝ).toNNReal x ((decodeRadial (encodeRadial r)).rest (s:ℝ).toNNReal)) from rfl,ae_all_iff]
  intro s
  rw [ae_all_iff]
  intro T
  rw [ae_all_iff]
  intro x
  let t := (s:ℝ).toNNReal
  have ht : RecordStop (radial q μ a) Radial.past (fun _ => t) :=
    ⟨aemeasurable_const,fun u => ⟨{r | t≤u},MeasurableSet.const _,ae_of_all _ fun _ => Iff.rfl⟩⟩
  have h := ae_event_at_recordStop hq ha hk ht (p := fun N r => wordWindowEvent N (T:ℝ).toNNReal x r)
    (measurable_wordWindowEvent _ _ _) (fun b hb => ae_wordWindowEvent hq hb _ _)
  have h' := ae_imp_of_ae_restrict h
  filter_upwards [h',ae_radial_live_cuts hq ha hk] with r hr hrc
  rw [decodeRadial_encode hrc.1]
  by_cases htl : (t:ℝ≥0∞)<r.life
  · exact hr htl
  · apply wordWindowEvent_of_dead
    exact tsub_eq_zero_of_le (not_lt.1 htl)

/-- A certificate of all finite rational windows gives validity on the
whole open lifetime interval, by the finite-labelled trace cover. -/
theorem radialValidityEvent_valid {N : ℕ} {r : Radial}
    (hc : Continuous r.W ∧ ∀ i,Continuous (r.V i)) (h : radialValidityEvent N r) : r.valid := by
  have hgen (t : ℝ≥0) (ht : (t:ℝ≥0∞)<r.life) :
      diskGenerated r.W t ∧ ContinuousOn r.tip (Icc 0 t) := by
    obtain ⟨L,htL,hL⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
    refine generated_of_traced_word_before hc.1 (fun i : Fin N => r.V i.val) (L := (L:ℝ))
      (fun s T x hs hT hsTL hav => ?_) t (NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 htL))
    let s' := (s:ℝ).toNNReal
    let T' := (T:ℝ).toNNReal
    have hs0 : (0:ℝ)≤(s:ℝ) := by exact_mod_cast hs
    have hT0 : (0:ℝ)≤(T:ℝ) := by exact_mod_cast hT.le
    have hsT : ((s'+T':ℝ≥0):ℝ≥0∞)<r.life := by
      refine lt_trans ?_ hL
      apply ENNReal.coe_lt_coe.2
      apply NNReal.coe_lt_coe.1
      simpa only [s',T',NNReal.coe_add,Real.coe_toNNReal _ hs0,Real.coe_toNNReal _ hT0,Rat.cast_add] using hsTL
    have hsl : (s':ℝ≥0∞)≤r.life := by
      exact (ENNReal.coe_le_coe.2 (le_self_add)).trans hsT.le
    have hTl : (T':ℝ≥0∞)<(r.rest s').life := by
      change (T':ℝ≥0∞)<r.life-s'
      rw [ENNReal.coe_add,← add_tsub_cancel_of_le hsl] at hsT
      exact (ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top).1 hsT
    have hRest : Continuous (r.rest s').W ∧ ∀ i,Continuous ((r.rest s').V i) :=
      ⟨hc.1.comp (continuous_const.add continuous_id),fun i => (hc.2 i).comp (continuous_const.add continuous_id)⟩
    have hcert := h s T x
    rw [decodeRadial_encode hc] at hcert
    have hwin := wordWindowEvent_traced hRest hcert hTl (fun i => by simpa only [Radial.rest,add_zero,s'] using hav i)
    rw [show (T':ℝ)=T from Real.coe_toNNReal _ hT0] at hwin
    have hwin' : WinTracedE (shiftW r.W s') 0 T x := hwin
    simpa only [add_zero,s'] using IGBlueprint.Lib.RMk.winTracedE_shift.1 hwin'
  refine ⟨?_,fun t ht => (hgen t ht).1⟩
  intro t ht
  obtain ⟨u,htu,hu⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  have hh := (hgen u hu).2 t ⟨bot_le,(ENNReal.coe_lt_coe.1 htu).le⟩
  have hn : Icc 0 u∈𝓝 t := mem_of_superset (Iic_mem_nhds (ENNReal.coe_lt_coe.1 htu)) fun a ha => ⟨bot_le,ha⟩
  exact (hh.continuousAt hn).continuousWithinAt

/-- Almost sure validity and the exact killing convention for all
ordered words, including finite lifetimes. -/
theorem ae_radial_valid_all {q μ : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.ordered) :
    ∀ᵐ r ∂radial q μ a,r.valid ∧ (r.life=0 ↔ a.killed) := by
  by_cases hk : a.killed
  · exact (radial_clauses_killed (μ := μ) hq ha hk).2.2.2
  filter_upwards [ae_radial_live_cuts hq ha hk,ae_radialValidityEvent hq ha] with r hr hcert
  exact ⟨radialValidityEvent_valid hr.1 hcert,by simp [hk,hr.2.1.ne']⟩

end IGBlueprint.Lib.N21_1Pair
