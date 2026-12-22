import IGBlueprint.Lib.N40_2RepPolA
import IGBlueprint.Lib.N40_2RepPartsC
import IGBlueprint.Lib.N23_1FirstCircleHit

/-!
# Node 40.2, repaired form: a given point of the circle is not hit

`ae_circle_polar`: the radial path of a strict word does not hit a given point of the circle other than its start. The
marks of the word may lie at the point. Before the first hit the point has one access in the chart at each rational time,
and this access is read from the past (`N23_1.cutAccess`). So the short window rule `ae_esc` applies to the restarts.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N24_2Fin

variable {q : ℝ} {j : ℕ} {r : Radial} {a : CircleWord}

/-- The access of the point `y` at the time `s` is not hit soon after `s`. -/
theorem ae_esc_rest (hq : ordinary q) (h : Strict q j a) (μ : ℝ) (y : ℂ) (s : ℝ≥0) :
    ∀ᵐ r ∂radial q μ a, cutAccess s y r.W ∈ circle → cutAccess s y r.W ≠ cis (r.W s) →
      (cutAccess s y r.W, r.rest s) ∈ Esc := by
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls h.legal
  have hrg := ae_rg (μ := μ) hq.1 hε hcl
  have : IsProbabilityMeasure (radial q μ a) := prob_radial hq.1 h.ord
  have hν : (radial q μ a).restrict {r | (s:ℝ≥0∞) < r.life} = radial q μ a :=
    Measure.restrict_eq_self_of_ae_mem (hrg.mono fun r h => by
      change (s:ℝ≥0∞) < r.life
      rw [h.good.life]; exact ENNReal.coe_lt_top)
  have hG := N21_1Pair.radialMarkov_given_all (μ := μ) hq.1 h.ord (fun _ => s) (N21_2Fin.recordStop_const s)
  rw [hν] at hG
  let A : ℝ≥0 × PastR × CircleWord → ℂ := fun z => accessRead s y z.2.1.1
  have hA : Measurable A := (measurable_accessRead s y).comp measurable_snd.fst.fst
  have hc : Measurable cis := by unfold cis; fun_prop
  have hw : Measurable fun z : ℝ≥0 × PastR × CircleWord => cis (z.2.1.1 s) :=
    hc.comp ((measurable_pi_apply s).comp measurable_snd.fst.fst)
  let E : Set ((ℝ≥0 × PastR × CircleWord) × Radial) :=
    ({x | A x.1 ∈ circle}ᶜ ∪ {x | A x.1 = cis (x.1.2.1.1 s)}) ∪ (fun x => (A x.1, x.2)) ⁻¹' Esc
  have hE : MeasurableSet E := by
    refine (MeasurableSet.union (MeasurableSet.compl ?_) ?_).union ?_
    · exact (hA.comp measurable_fst) (isClosed_sphere.measurableSet)
    · exact measurableSet_eq_fun (hA.comp measurable_fst) (hw.comp measurable_fst)
    · exact ((hA.comp measurable_fst).prodMk measurable_snd) measurableSet_esc
  have hread : ∀ r : Radial, A (r.record a s) = cutAccess s y r.W := fun r => by
    show accessRead s y (fun u => r.W (min s u)) = accessRead s y fun u => r.W (min u s)
    simp only [min_comm]
  have hdrv : ∀ r : Radial, (r.record a s).2.1.1 s = r.W s := fun r => by
    show r.W (min s s) = _
    rw [min_self]
  have h1 : ∀ᵐ r ∂radial q μ a, ∀ᵐ d ∂radial q μ (r.record a s).2.2, (r.record a s, d) ∈ E := by
    filter_upwards [hrg] with r hr
    by_cases h2 : cutAccess s y r.W ∈ circle ∧ cutAccess s y r.W ≠ cis (r.W s)
    · filter_upwards [ae_esc hq (h.cut (hr.good.cut s).ord) μ h2.1 h2.2] with d hd
      refine Or.inr ?_
      show (A (r.record a s), d) ∈ Esc
      rw [hread]; exact hd
    · refine ae_of_all _ fun d => Or.inl ?_
      by_cases h3 : cutAccess s y r.W ∈ circle
      · refine Or.inr ?_
        show A (r.record a s) = cis ((r.record a s).2.1.1 s)
        rw [hread, hdrv]
        by_contra h4
        exact h2 ⟨h3, h4⟩
      · refine Or.inl ?_
        show ¬ A (r.record a s) ∈ circle
        rw [hread]; exact h3
  filter_upwards [N8_1Fin.ae_of_given hG hE h1] with r hr h2 h3
  rcases hr with (h4 | h4) | h4
  · exact absurd (show A (r.record a s) ∈ circle by rw [hread]; exact h2) h4
  · have h5 : A (r.record a s) = cis ((r.record a s).2.1.1 s) := h4
    rw [hread, hdrv] at h5
    exact absurd h5 h3
  · have h5 : (A (r.record a s), r.rest s) ∈ Esc := h4
    rwa [hread] at h5

/-- The first hit is excluded by the restarts at rational times. -/
theorem no_hit (hA : AllGen r.W) {y : ℂ} (hy : y ∈ circle) (hy0 : y ≠ cis (r.W 0))
    (h : ∀ s : ℚ, cutAccess (s : ℝ).toNNReal y r.W ∈ circle →
      cutAccess (s : ℝ).toNNReal y r.W ≠ cis (r.W (s : ℝ).toNNReal) →
      (cutAccess (s : ℝ).toNNReal y r.W, r.rest (s : ℝ).toNNReal) ∈ Esc) (t₀ : ℝ≥0) : radialTip r.W t₀ ≠ y := by
  intro ht₀
  let S := {t : ℝ≥0 | radialTip r.W t = y}
  have hS : IsClosed S := isClosed_eq hA.tip0 continuous_const
  have hSb : BddBelow S := ⟨0, fun _ _ => bot_le⟩
  set t := sInf S
  have hhit : radialTip r.W t = y := hS.csInf_mem ⟨t₀, ht₀⟩ hSb
  have ht : 0 < t := pos_iff_ne_zero.2 fun h => by
    rw [h, radialTip_at_zero (hA.gen0 0)] at hhit
    exact hy0 hhit.symm
  have hnot {u : ℝ≥0} (hu : u < t) : radialTip r.W u ≠ y := fun he =>
    (not_le_of_gt hu) (csInf_le hSb (show u ∈ S from he))
  have huc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t + 1)).uniformContinuousOn_of_continuous hA.cont.continuousOn
  obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuousOn_iff.1 huc (1/128) (by norm_num)
  obtain ⟨d, hd0, hd1⟩ := exists_rat_btwn (show (0 : ℝ) < min δ (1/65536) by positivity)
  have hdδ : (d : ℝ) < δ := hd1.trans_le (min_le_left _ _)
  have hdl : (d : ℝ) < 1/65536 := hd1.trans_le (min_le_right _ _)
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show max 0 ((t : ℝ) - d) < (t : ℝ) from
    max_lt (NNReal.coe_pos.2 ht) (sub_lt_self _ hd0))
  have hs0 : (0 : ℝ) ≤ s := (le_max_left _ _).trans hs1.le
  have hsd := (le_max_right 0 _).trans_lt hs1
  have hE := h s
  set s' := (s : ℝ).toNNReal
  have hs' : (s' : ℝ) = s := Real.coe_toNNReal _ hs0
  have hst' : s' < t := by rw [← NNReal.coe_lt_coe, hs']; exact hs2
  obtain ⟨z, ⟨hz, hzy⟩, huniq⟩ := exists_unique_access_before_hit hA.cont hA.tip0 hA.gen0 hst'.le hy
    (fun u hu => hnot (hu.trans_lt hst')) hhit
  have hread : cutAccess s' y r.W = z := accessRead_stopped_eq hA.cont (hA.gen0 s') hz hzy
    fun b hb c hc => (huniq b hb).trans (huniq c hc).symm
  have hz0 : z ≠ cis (r.W s') := by
    intro h0
    rw [h0] at hzy
    exact hnot hst' hzy
  rw [hread] at hE
  have hAr : AllGen (r.rest s').W := N28_1Fin.allGen_shift hA s'
  have hosc : ∀ u ≤ (d : ℝ).toNNReal, |(r.rest s').W u - (r.rest s').W 0| ≤ 1/128 := by
    intro u hu
    have hu' : (u : ℝ) ≤ d := by rw [← Real.coe_toNNReal _ hd0.le]; exact NNReal.coe_le_coe.2 hu
    have hu1 : u ≤ 1 := NNReal.coe_le_coe.1 (by rw [NNReal.coe_one]; linarith)
    have h := hδc (s' + u) ⟨zero_le, add_le_add hst'.le hu1⟩ s' ⟨zero_le, hst'.le.trans (by simp)⟩ (by
      rw [NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg u.coe_nonneg]
      linarith)
    rw [Real.dist_eq] at h
    simpa only [Radial.rest, add_zero] using h.le
  obtain ⟨u, hu⟩ := exists_add_of_le hst'.le
  have hud : (u : ℝ) ≤ d := by
    have := congrArg NNReal.toReal hu
    rw [NNReal.coe_add, hs'] at this
    linarith
  have hmiss := miss_of_esc hAr (hE hz hz0) (by exact_mod_cast hd0) hdl hosc hud
  have hgr : diskGenerated (shiftW r.W s') u := hA.gen s' u
  have htread := hhit
  rw [hu, radialTip_add hA.cont (hA.gen0 s').1 hgr.1] at htread
  have hzcl := closure_mono (show radialDomain (shiftW r.W s') u ⊆ D from fun _ h => RadSew.radialDomain_subset_D h)
    (N20_2.radialTip_mem_closure hgr)
  have hnorm : ‖radialTip (shiftW r.W s') u‖ ≤ 1 := by
    rwa [D, closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hzcl
  rcases hnorm.lt_or_eq with hD | hC
  · have hm := (hA.gen0 s').2.2.1.mapsTo (mem_ball_zero_iff.2 hD)
    change radialInv r.W s' (radialTip (shiftW r.W s') u) ∈ radialDomain r.W s' at hm
    rw [htread] at hm
    have hyD := mem_ball_zero_iff.1 (RadSew.radialDomain_subset_D hm)
    rw [mem_sphere_zero_iff_norm.1 hy] at hyD
    linarith
  · exact hmiss (huniq _ ⟨mem_sphere_zero_iff_norm.2 hC, htread⟩)

/-- **The radial path of a strict word does not hit a given point of the circle other than its start.** -/
theorem ae_circle_polar (hq : ordinary q) (h : Strict q j a) (μ : ℝ) {y : ℂ} (hy : y ∈ circle) (hy0 : y ≠ cis a.w) :
    ∀ᵐ r ∂radial q μ a, ∀ t, r.tip t ≠ y := by
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls h.legal
  filter_upwards [ae_nice hq h μ, ae_rg (μ := μ) hq.1 hε hcl,
    ae_all_iff.2 fun s : ℚ => ae_esc_rest hq h μ y (s : ℝ).toNNReal] with r h1 h2 h3
  have h0 : r.W 0 = a.w := congrArg CircleWord.w h2.start
  exact no_hit h1.gen hy (by rwa [h0]) h3

/-- **A given point of the circle, other than the start of the path, is not hit.** -/
theorem polarPart : PolarPart := by
  intro K p S j θ a x hp hs hS ho hx
  exact ae_circle_polar (ordinary_of_sector hp) (hs.strict hp hS ho) _ (SectorSeparation.cis_mem_circle x) hx

end IGBlueprint.Lib.N40_2Rep
