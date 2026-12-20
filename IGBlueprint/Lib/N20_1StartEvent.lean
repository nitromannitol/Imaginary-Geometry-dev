import IGBlueprint.Lib.N20_1StartArc
import IGBlueprint.Lib.N20_1InteriorLaw

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N20_1

open N20_1Z

/-- In the disk, the inverse at a fixed time depends only on the driver up to that time. -/
theorem inv_eq_past {r : Radial} (hW : Continuous r.W) (s : ℝ≥0) {z : ℂ} (hz : z ∈ D) :
    radialInv (N20_1T.toC (r.past s).1) s z = r.inv s z := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hW' : Continuous (r.past s).1 := hW.comp (continuous_const.min continuous_id)
  have hc := N20_1T.continuousOn_toNNReal (N20_1T.toC (r.past s).1) s
  have he := N20_1T.radialInv_stable hc
    (hW.comp continuous_real_toNNReal).continuousOn hz' le_rfl le_rfl (ε := 0) (by
      intro t ht
      have ht' : t.toNNReal ≤ s := (Real.toNNReal_le_iff_le_coe).2 ht.2
      rw [N20_1T.toC_of_continuous hW']
      change |r.W (min s t.toNNReal) - r.W t.toNNReal| ≤ 0
      simp [min_eq_right ht'])
  simp only [sub_self, norm_zero, mul_zero] at he
  simpa [gronwallBound_ε0, norm_le_zero_iff, sub_eq_zero, Radial.inv] using he

/-- A history event tests the force margin and the inverse on a countable set in the
open disk near the driver. -/
def startEvent (s : ℝ≥0) (δ c : ℝ) : Set Hist :=
  {h | h.2.1 0 s - h.1 s ∈ Icc δ (2 * π - δ) ∧
    ∀ z ∈ Sd ∩ D, ‖z - cis (h.1 s)‖ < δ → ‖radialInv (N20_1T.toC h.1) s z‖ ≤ c}

theorem measurableSet_startEvent (s : ℝ≥0) (δ c : ℝ) : MeasurableSet (startEvent s δ c) := by
  have hdriver : Measurable fun h : Hist => h.1 s := (measurable_pi_apply s).comp measurable_fst
  have hforce : Measurable fun h : Hist => h.2.1 0 s :=
    (measurable_pi_apply s).comp ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))
  have hc : (Sd ∩ D).Countable :=
    (TopologicalSpace.exists_countable_dense ℂ).choose_spec.1.mono inter_subset_left
  have heq : startEvent s δ c = {h | h.2.1 0 s - h.1 s ∈ Icc δ (2 * π - δ)} ∩
      ⋂ z ∈ Sd ∩ D, ({h | ¬ ‖z - cis (h.1 s)‖ < δ} ∪
        {h | ‖radialInv (N20_1T.toC h.1) s z‖ ≤ c}) := by
    ext h
    simp only [startEvent, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, imp_iff_not_or]
  rw [heq]
  refine ((hforce.sub hdriver) measurableSet_Icc).inter (MeasurableSet.biInter hc fun z hz => ?_)
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hnorm : Measurable fun h : Hist => ‖z - cis (h.1 s)‖ :=
    (measurable_const.sub (hcis.measurable.comp hdriver)).norm
  have hinv : Measurable fun h : Hist => ‖radialInv (N20_1T.toC h.1) s z‖ :=
    ((((N20_1T.continuous_radialInv_point s (mem_ball_zero_iff.1 hz.2)).measurable).comp
      (N20_1T.measurable_toC.comp measurable_fst))).norm
  exact (measurableSet_lt hnorm measurable_const).compl.union (measurableSet_le hinv measurable_const)

/-- Countability of the tests costs no geometric restriction, including at points on
the disk boundary where the inverse is extended. -/
theorem startEvent_spec {r : Radial} {s : ℝ≥0} (hW : Continuous r.W)
    (hg : diskGenerated r.W s) {δ c : ℝ} (hδ : 0 < δ) (hc : c < 1)
    (hh : r.past s ∈ startEvent s δ c) :
    r.oneGap s ∈ Icc δ (2 * π - δ) ∧
      ∀ v ∈ closure D, r.inv s v ∉ D → ∃ a ∈ Icc δ (2 * π - δ), v = cis (r.W s + a) := by
  have h : r.oneGap s ∈ Icc δ (2 * π - δ) ∧
      ∀ z ∈ Sd ∩ D, ‖z - cis (r.W s)‖ < δ → ‖r.inv s z‖ ≤ c := by
    refine ⟨?_, fun z hz hdist => ?_⟩
    · simpa [Radial.past, Radial.oneGap] using hh.1
    · rw [← inv_eq_past hW s hz.2]
      exact hh.2 z hz (by simpa [Radial.past] using hdist)
  refine ⟨h.1, preimages_in_startArc hW hδ fun v hv hdist => ?_⟩
  let B := ball (cis (r.W s)) δ
  have hvB : v ∈ B := by simpa [B, dist_eq_norm] using hdist
  have hB : IsOpen B := Metric.isOpen_ball
  have hcl : v ∈ closure (B ∩ D) := by
    rw [inter_comm]
    exact hB.closure_inter ⟨hv, hvB⟩
  have hdense : Dense Sd := (TopologicalSpace.exists_countable_dense ℂ).choose_spec.2
  have hD : IsOpen D := Metric.isOpen_ball
  have hsub := closure_mono (hdense.open_subset_closure_inter (hB.inter hD))
  rw [closure_closure] at hsub
  have hcl' : v ∈ closure ((B ∩ D) ∩ Sd) := hsub hcl
  haveI := mem_closure_iff_nhdsWithin_neBot.1 hcl'
  have hs : (B ∩ D) ∩ Sd ⊆ closure D := fun _ hz => subset_closure hz.1.2
  have ht : Tendsto (r.inv s) (𝓝[(B ∩ D) ∩ Sd] v) (𝓝 (r.inv s v)) :=
    ((hg.1 v hv).mono hs).tendsto
  have hvnorm : ‖r.inv s v‖ ≤ c := le_of_tendsto ht.norm
    (eventually_nhdsWithin_of_forall fun z hz => h.2 z ⟨hz.2, hz.1.2⟩
      (by simpa [B, dist_eq_norm] using hz.1.1))
  exact mem_ball_zero_iff.2 (hvnorm.trans_lt hc)

/-- A single angular margin and inverse radius work on a positive-probability
history event. -/
theorem exists_pos_startEvent {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    (hx : x ∈ Icc (0 : ℝ) (2 * π)) :
    ∃ s : ℝ≥0, 0 < s ∧ ∃ δ ∈ Ioo 0 π, ∃ c < 1,
      0 < OneRadial q ρ μ w x ((fun r => r.past s) ⁻¹' startEvent s δ c) := by
  let P := OneRadial q ρ μ w x
  obtain ⟨s, hs, hp⟩ := exists_pos_interior_separated (μ := μ) (w := w) hq hρ hx
  let E : Set Radial := {r | N20_1T.tipM s r.W ∈ D ∧ r.oneGap s ∈ Ioo 0 (2 * π)}
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
  let F (n m : ℕ) : Set Radial := (fun r => r.past s) ⁻¹' startEvent s (δ n) (1 - δ m)
  have hδpos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hsmall {a : ℝ} (ha : 0 < a) : ∃ n, δ n < a := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / a)
    refine ⟨n, (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 2)).2 ?_⟩
    have h := (div_lt_iff₀ ha).1 hn
    nlinarith
  have hae : ∀ᵐ r ∂P, r ∈ E → r ∈ ⋃ n : ℕ, ⋃ m : ℕ, F n m := by
    filter_upwards [N20_1G.good hq (μ := μ) (w := w) hρ hx] with r hr hE
    have hgen := hr.2.1.2 s (by rw [hr.1]; exact ENNReal.coe_lt_top)
    have hW := hr.2.2.1
    have htip : r.tip s ∈ D := by simpa only [N20_1T.tipM_eq hW hgen, Radial.tip] using hE.1
    have hv : cis (r.W s) ∈ closure D := RadSew.mem_closure_D_cis _
    let a := (1 + ‖r.tip s‖) / 2
    have ht : ‖r.tip s‖ < a := by dsimp [a]; linarith [mem_ball_zero_iff.1 htip]
    have ha : a < 1 := by dsimp [a]; linarith [mem_ball_zero_iff.1 htip]
    have hcont := (hgen.1.continuousWithinAt hv).norm
    have hmem : {v | ‖r.inv s v‖ < a} ∈ 𝓝[closure D] (cis (r.W s)) :=
      hcont (Iio_mem_nhds ht)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hmem
    obtain ⟨n, hn⟩ := hsmall (lt_min hε (lt_min hE.2.1 (sub_pos.2 hE.2.2)))
    obtain ⟨m, hm⟩ := hsmall (sub_pos.2 ha)
    refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨m, ?_⟩⟩
    change r.past s ∈ startEvent s (δ n) (1 - δ m)
    have hg₁ : δ n < r.oneGap s := hn.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hg₂ : δ n < 2 * π - r.oneGap s :=
      hn.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨?_, fun z hz hdist => ?_⟩
    · simpa only [Radial.past, min_self, Radial.oneGap] using
        (show r.oneGap s ∈ Icc (δ n) (2 * π - δ n) from ⟨hg₁.le, by linarith⟩)
    · rw [inv_eq_past hW s hz.2]
      have hzdist : ‖z - cis (r.W s)‖ < δ n := by simpa [Radial.past] using hdist
      have hnε : δ n < ε := hn.trans_le (min_le_left _ _)
      have hb : ‖r.inv s z‖ < a := hball ⟨by simpa [dist_eq_norm] using hzdist.trans hnε,
        subset_closure hz.2⟩
      linarith
  obtain ⟨n, m, hpos⟩ : ∃ n m, 0 < P (F n m) := by
    by_contra! hn
    have hnull : P (⋃ n : ℕ, ⋃ m : ℕ, F n m) = 0 :=
      measure_iUnion_null_iff.2 fun n => measure_iUnion_null_iff.2 fun m =>
        le_antisymm (hn n m) bot_le
    have hz : P E = 0 := measure_eq_zero_iff_ae_notMem.2 (by
      filter_upwards [hae, measure_eq_zero_iff_ae_notMem.1 hnull] with r hr hn'
      exact fun h => hn' (hr h))
    exact (ne_of_gt hp) hz
  refine ⟨s, hs, δ n, ⟨hδpos n, ?_⟩, 1 - δ m, by linarith [hδpos m], hpos⟩
  have hn : (0 : ℝ) ≤ n := by positivity
  exact ((div_le_iff₀ (by positivity : 0 < (n : ℝ) + 2)).2
    (show 1 ≤ 1 * ((n : ℝ) + 2) by linarith)).trans_lt (by linarith [Real.pi_gt_three])

end IGBlueprint.Lib.N20_1
