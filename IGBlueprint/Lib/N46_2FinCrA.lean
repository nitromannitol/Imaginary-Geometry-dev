import IGBlueprint.Lib.N46_2FinDefs
import IGBlueprint.Lib.N47_3FinCrv
import IGBlueprint.Lib.N17_2Step
import IGBlueprint.Lib.N17_1FinCut

/-!
# Node 46.2: the area clock of a filling path (`AreaStep`)

`pre c t`: the part of the path before `t`; `ar c t`: its area. `ar` is continuous and strictly increasing, and the path in area is
continuous.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib

local notation "𝕀" => unitInterval

/-! ### The path before a time -/

def pre (c : Curve) (t : ℝ) : Set Sph := c.run '' Icc 0 t

theorem pre_part (c : Curve) {t : ℝ} (ht : t ∈ 𝕀) : (c.part 0 t).trace = pre c t := N47_3Fin.trace_part c le_rfl ht.1 ht.2

theorem pre_mono (c : Curve) {s t : ℝ} (h : s ≤ t) : pre c s ⊆ pre c t := image_mono (Icc_subset_Icc_right h)

theorem cont_run (c : Curve) : Continuous c.run := N17_2Window.continuous_run c

theorem pre_closed (c : Curve) (t : ℝ) : IsClosed (pre c t) := (isCompact_Icc.image (cont_run c)).isClosed

theorem trace_pre (c : Curve) : c.trace = pre c 1 := rfl

theorem first_mem (c : Curve) (w : Sph) : c.firstTime {w} ∈ 𝕀 := N37_3.firstTime_mem c _

theorem mem_pre {c : Curve} {w : Sph} {t : ℝ} (ht : t ∈ 𝕀) : w ∈ pre c t ↔ w ∈ c.trace ∧ c.firstTime {w} ≤ t := by
  refine ⟨fun h => ⟨pre_mono c ht.2 h, ?_⟩, fun ⟨h1, h2⟩ => ⟨_, ⟨(first_mem c w).1, h2⟩, (N17_2Step.firstTime_spec h1).2⟩⟩
  obtain ⟨u, hu, h1⟩ := h
  exact (N37_3.firstTime_le ⟨hu.1, hu.2.trans ht.2⟩ h1).trans hu.2

/-! ### The area -/

def dens (w : ℂ) : ℝ := 4/(1+‖w‖^2)^2

theorem dens_pos (w : ℂ) : 0 < dens w := by unfold dens; positivity

theorem dens_int : Integrable dens := by
  have h := (integrable_rpow_neg_one_add_norm_sq (E := ℂ) (μ := volume) (r := 4) (by rw [Complex.finrank_real_complex]; norm_num)).const_mul 4
  refine h.congr (ae_of_all _ fun w => ?_)
  show 4 * (1 + ‖w‖^2) ^ (-(4 : ℝ)/2) = 4/(1+‖w‖^2)^2
  rw [show -(4 : ℝ)/2 = -(2 : ℕ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
  rfl

def ar (c : Curve) (t : ℝ) : ℝ := sphericalArea (pre c t)

theorem sTime_eq (c : Curve) {t : ℝ} (ht : t ∈ 𝕀) : c.sTime t = ar c t := by
  unfold Curve.sTime ar; rw [pre_part c ht]

theorem meas_pre (c : Curve) (t : ℝ) : MeasurableSet (pt ⁻¹' pre c t) := ((pre_closed c t).preimage OnePoint.continuous_coe).measurableSet

theorem ar_eq (c : Curve) (t : ℝ) : ar c t = ∫ w, (pt ⁻¹' pre c t).indicator dens w := (integral_indicator (meas_pre c t)).symm

theorem ar_nonneg (c : Curve) (t : ℝ) : 0 ≤ ar c t := integral_nonneg fun w => (dens_pos w).le

theorem ar_mono (c : Curve) {s t : ℝ} (h : s ≤ t) : ar c s ≤ ar c t :=
  setIntegral_mono_set dens_int.integrableOn (ae_of_all _ fun w => (dens_pos w).le) (preimage_mono (pre_mono c h)).eventuallyLE

theorem ar_cont (c : Curve) : ContinuousOn (ar c) 𝕀 := by
  intro t ht
  have h0 : ∀ᵐ w : ℂ, pt w ≠ c.run t := by
    have h1 : {w : ℂ | ¬ pt w ≠ c.run t}.Subsingleton := fun a ha b hb =>
      OnePoint.coe_injective ((not_not.1 ha).trans (not_not.1 hb).symm)
    exact h1.measure_zero _
  show Tendsto (ar c) (𝓝[𝕀] t) (𝓝 (ar c t))
  simp only [show ar c = fun s => ∫ w, (pt ⁻¹' pre c s).indicator dens w from funext (ar_eq c)]
  refine tendsto_integral_filter_of_dominated_convergence dens
    (Eventually.of_forall fun s => (dens_int.indicator (meas_pre c s)).aestronglyMeasurable) (Eventually.of_forall fun s => ae_of_all _ fun w => ?_)
    dens_int ?_
  · refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [Real.norm_of_nonneg (dens_pos w).le]
  · filter_upwards [h0] with w hw
    refine tendsto_const_nhds.congr' ?_
    have hσ : c.firstTime {pt w} ≠ t ∨ pt w ∉ c.trace := by
      by_cases h : pt w ∈ c.trace
      · exact Or.inl fun h1 => hw (by rw [← h1]; exact (N17_2Step.firstTime_spec h).2.symm)
      · exact Or.inr h
    have key : ∀ᶠ s in 𝓝[𝕀] t, (pt w ∈ pre c t ↔ pt w ∈ pre c s) := by
      rcases hσ with h | h
      · rcases lt_or_gt_of_ne h with h1 | h1
        · filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds h1), self_mem_nhdsWithin] with s hs hsI
          rw [mem_pre ht, mem_pre hsI]
          exact and_congr_right fun _ => iff_of_true h1.le (le_of_lt hs)
        · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds h1), self_mem_nhdsWithin] with s hs hsI
          rw [mem_pre ht, mem_pre hsI]
          exact and_congr_right fun _ => iff_of_false (not_le.2 h1) (not_le.2 hs)
      · filter_upwards [self_mem_nhdsWithin] with s hsI
        rw [mem_pre ht, mem_pre hsI]
        exact iff_of_false (fun h' => h h'.1) fun h' => h h'.1
    filter_upwards [key] with s hs
    by_cases h1 : pt w ∈ pre c t
    · rw [indicator_of_mem (show w ∈ pt ⁻¹' pre c t from h1), indicator_of_mem (show w ∈ pt ⁻¹' pre c s from hs.1 h1)]
    · rw [indicator_of_notMem (show w ∉ pt ⁻¹' pre c t from h1), indicator_of_notMem (show w ∉ pt ⁻¹' pre c s from fun h => h1 (hs.2 h))]

/-! ### Filling paths -/

variable {c : Curve} {z : SeedList}

theorem run_zero (h : c.cellFilling z) : c.run 0 = pole := h.1

/-- Two times of a point which is visited once. -/
theorem once {w : Sph} (h : ∃! t, t ∈ c.times w) {u : ℝ} (hu : u ∈ 𝕀) (h1 : c.run u = w) : c.firstTime {w} = u := by
  have h2 := N17_2Step.firstTime_spec (c := c) (z := w) ⟨u, hu, h1⟩
  exact h.unique ⟨h2.1, h2.2⟩ ⟨hu, h1⟩

/-- A short piece of the path has an open part, made of points which are visited in it. -/
theorem piece_open (h : c.cellFilling z) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    ∃ O : Set ℂ, IsOpen O ∧ O.Nonempty ∧ O ⊆ interior c.finiteTrace ∧ ∀ w ∈ O, ∃ u ∈ Icc s t, c.run u = pt w := by
  refine ⟨interior (c.part s t).finiteTrace, isOpen_interior, h.2.2.2.2.2.2.2 s t hs hst ht, ?_, fun w hw => ?_⟩
  · refine interior_mono fun w hw => ?_
    have h1 : pt w ∈ (c.part s t).trace := hw
    rw [N47_3Fin.trace_part c hs hst.le ht] at h1
    obtain ⟨u, hu, h2⟩ := h1
    exact ⟨u, ⟨hs.trans hu.1, hu.2.trans ht⟩, h2⟩
  · have h0 : w ∈ (c.part s t).finiteTrace := interior_subset hw
    have h1 : pt w ∈ (c.part s t).trace := h0
    rw [N47_3Fin.trace_part c hs hst.le ht] at h1
    obtain ⟨u, hu, h2⟩ := h1
    exact ⟨u, hu, h2⟩

theorem ar_strict (h : c.cellFilling z) : StrictMonoOn (ar c) 𝕀 := by
  intro s hs t ht hst
  obtain ⟨O, hO, hne, hV, hu⟩ := piece_open h hs.1 hst ht.2
  have h1 : ∀ᵐ w ∂volume.restrict O, ∃! u, u ∈ c.times (pt w) := ae_restrict_of_ae_restrict_of_subset hV h.2.2.2.2.2.2.1
  have h2 : ∀ᵐ w ∂volume.restrict O, w ∈ pt ⁻¹' pre c t \ pt ⁻¹' pre c s := by
    have h0 : ∀ᵐ w ∂(volume : Measure ℂ).restrict O, pt w ≠ c.run s := ae_restrict_of_ae (by
      have h1 : {w : ℂ | ¬ pt w ≠ c.run s}.Subsingleton := fun a ha b hb =>
        OnePoint.coe_injective ((not_not.1 ha).trans (not_not.1 hb).symm)
      exact h1.measure_zero _)
    filter_upwards [h1, h0, ae_restrict_mem hO.measurableSet] with w a b hw
    obtain ⟨u, hu1, hu2⟩ := hu w hw
    have huI : u ∈ 𝕀 := ⟨hs.1.trans hu1.1, hu1.2.trans ht.2⟩
    have h3 := once a huI hu2
    refine ⟨⟨u, ⟨huI.1, hu1.2⟩, hu2⟩, fun h4 => b ?_⟩
    have h5 := ((mem_pre hs).1 h4).2
    rw [h3] at h5
    rw [← hu2, le_antisymm h5 hu1.1]
  have hd : ar c t - ar c s = ∫ w in pt ⁻¹' pre c t \ pt ⁻¹' pre c s, dens w :=
    (setIntegral_sdiff (meas_pre c s) dens_int.integrableOn (preimage_mono (pre_mono c hst.le))).symm
  have hp : 0 < ∫ w in pt ⁻¹' pre c t \ pt ⁻¹' pre c s, dens w := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun w => (dens_pos w).le) dens_int.integrableOn]
    have h3 : Function.support dens = univ := eq_univ_of_forall fun w => (dens_pos w).ne'
    rw [h3, univ_inter]
    refine (hO.measure_pos volume hne).trans_le ?_
    refine measure_mono_ae ?_
    exact ((ae_restrict_iff' hO.measurableSet).1 h2)
  linarith

theorem ar_zero (h : c.cellFilling z) : ar c 0 = 0 := by
  have : pt ⁻¹' pre c 0 = ∅ := by
    refine eq_empty_of_forall_notMem fun w hw => ?_
    obtain ⟨u, hu, h1⟩ := hw
    have : u = 0 := le_antisymm hu.2 hu.1
    rw [this, run_zero h] at h1
    exact OnePoint.infty_ne_coe _ h1
  unfold ar sphericalArea; rw [this]; simp

/-- The path in area, at a time of the path. -/
theorem sPath_at (h : c.cellFilling z) {t : ℝ} (ht : t ∈ 𝕀) : c.sPath (c.sTime t) = c.run t := by
  have hm := ar_strict h
  have h1I : (1 : ℝ) ∈ 𝕀 := ⟨zero_le_one, le_rfl⟩
  have h0I : (0 : ℝ) ∈ 𝕀 := ⟨le_rfl, zero_le_one⟩
  unfold Curve.sPath
  rw [sTime_eq c ht, sTime_eq c h1I]
  by_cases h1 : t = 0
  · rw [h1, ar_zero h, ite_eq_left le_rfl]; rfl
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h1)
  have h2 : 0 < ar c t := by rw [← ar_zero h]; exact hm h0I ht ht0
  rw [ite_eq_right (not_le.2 h2)]
  by_cases h3 : t = 1
  · rw [h3, ite_eq_left le_rfl]; rfl
  rw [ite_eq_right (not_le.2 (hm ht h1I (lt_of_le_of_ne ht.2 h3)))]
  congr 1
  have e : {u ∈ 𝕀 | ar c t ≤ c.sTime u} = Icc t 1 := by
    ext u
    refine ⟨fun ⟨a, b⟩ => ⟨?_, a.2⟩, fun a => ⟨⟨ht.1.trans a.1, a.2⟩, ?_⟩⟩
    · rw [sTime_eq c a] at b; exact (hm.le_iff_le ht a).1 b
    · rw [sTime_eq c ⟨ht.1.trans a.1, a.2⟩]; exact ar_mono c a.1
  rw [e, csInf_Icc ht.2]

/-- **`AreaStep`.** -/
theorem areaStep : AreaStep := by
  intro c z _ h
  have hm := ar_strict h
  have h1I : (1 : ℝ) ∈ 𝕀 := ⟨zero_le_one, le_rfl⟩
  have h0I : (0 : ℝ) ∈ 𝕀 := ⟨le_rfl, zero_le_one⟩
  have hc := ar_cont c
  refine ⟨fun s hs t ht hst => ?_, hc.congr fun t ht => sTime_eq c ht, ?_, fun t ht => sPath_at h ht⟩
  · rw [sTime_eq c hs, sTime_eq c ht]; exact hm hs ht hst
  let A : 𝕀 → ℝ := fun u => ar c u
  have hA : Continuous A := continuousOn_iff_continuous_domRestrict.1 hc
  have hAi : Function.Injective A := fun u v huv => Subtype.ext (hm.injOn u.2 v.2 huv)
  have hemb : IsClosedEmbedding A := hA.isClosedEmbedding hAi
  let e : 𝕀 ≃ₜ range A := hemb.isEmbedding.toHomeomorph
  have hr : ∀ x : ℝ, max 0 (min x (ar c 1)) ∈ range A := fun x => by
    have h1 := intermediate_value_Icc zero_le_one hc
    rw [ar_zero h] at h1
    obtain ⟨u, hu, hu'⟩ := h1 (show max 0 (min x (ar c 1)) ∈ Icc 0 (ar c 1) from ⟨le_max_left _ _, max_le (ar_nonneg c 1) (min_le_right _ _)⟩)
    exact ⟨⟨u, hu⟩, hu'⟩
  have key : c.sPath = fun x => c.run (e.symm ⟨max 0 (min x (ar c 1)), hr x⟩) := by
    funext x
    obtain ⟨u, hu⟩ := hr x
    have h1 : e.symm ⟨max 0 (min x (ar c 1)), hr x⟩ = u := by
      rw [Homeomorph.symm_apply_eq]; exact Subtype.ext hu.symm
    rw [h1, ← sPath_at h u.2, sTime_eq c u.2]
    have hu' : ar c u = max 0 (min x (ar c 1)) := hu
    rw [hu']
    have ha := ar_nonneg c 1
    unfold Curve.sPath
    rw [sTime_eq c h1I]
    rcases le_or_gt x 0 with hx | hx
    · rw [ite_eq_left hx, ite_eq_left (max_le le_rfl ((min_le_left _ _).trans hx))]
    · rw [ite_eq_right (not_le.2 hx)]
      have ha1 : 0 < ar c 1 := by rw [← ar_zero h]; exact hm h0I h1I one_pos
      rcases le_or_gt (ar c 1) x with hx' | hx'
      · rw [ite_eq_left hx', min_eq_right hx', max_eq_right ha, ite_eq_right (not_le.2 ha1), ite_eq_left le_rfl]
      · rw [ite_eq_right (not_le.2 hx'), min_eq_left hx'.le, max_eq_right hx.le, ite_eq_right (not_le.2 hx), ite_eq_right (not_le.2 hx')]
  rw [key]
  refine (cont_run c).comp (continuous_subtype_val.comp (e.symm.continuous.comp ?_))
  exact Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _

end IGBlueprint.Lib.N46_2Fin
