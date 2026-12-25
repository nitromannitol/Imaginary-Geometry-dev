import MoT.S03A2B

/-!
# A2, part E: dyadic circles

`Circ h A`: on compact subsets of `A` all small dyadic circle averages of `h` exist, for almost every centre. Additions of continuous
functions, windows and gluing for `Circ` and for the measures `localArea γ h 2^{-k}`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S03A2

open IGBlueprint.Lib.N76_1CirclePatch

variable {U V : Window} {h : Fld U}

/-- The dyadic radius. -/
def rad (k : ℕ) : ℝ := ((2 : ℝ) ^ k)⁻¹

theorem rad_pos (k : ℕ) : 0 < rad k := by unfold rad; positivity

theorem rad_zero : Tendsto rad atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

def Circ (h : Fld U) (A : Set ℂ) : Prop := ∀ K : Set ℂ, IsCompact K → K ⊆ A → ∀ᶠ k : ℕ in atTop, ∀ᵐ z : ℂ, z ∈ K →
  Tendsto (fun n => h (circleTest (U := U) z (rad k) n)) atTop (𝓝 (quantumCircle h z (rad k)))

/-- On compact sets small closed disks stay in `U`, also with twice the radius. -/
theorem fit {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U) :
    ∀ᶠ k : ℕ in atTop, ∀ z ∈ K, Metric.closedBall z (2 * rad k) ⊆ points U := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open U.isOpen hKU
  filter_upwards [rad_zero.eventually (gt_mem_nhds (half_pos hδ))] with k hk z hz
  exact Subset.trans (fun w hw => Metric.mem_cthickening_of_dist_le w z δ K hz
    ((Metric.mem_closedBall.1 hw).trans (by linarith))) hδU

theorem fit_term {z : ℂ} {r : ℝ} (hr : 0 < r) (hf : Metric.closedBall z (2 * r) ⊆ points U) :
    ∀ᶠ n : ℕ in atTop, Metric.closedBall z (r + ((n : ℝ) + 1)⁻¹) ⊆ points U := by
  filter_upwards [scales_limit.eventually (gt_mem_nhds hr)] with n hn
  exact (Metric.closedBall_subset_closedBall (by linarith)).trans hf

theorem scalarLimit_congr {a b : ℕ → ℝ} (H : a =ᶠ[atTop] b) : scalarLimit a = scalarLimit b := by
  by_cases h : ∃ v, Tendsto a atTop (𝓝 v)
  · obtain ⟨v, hv⟩ := h
    rw [scalarLimit_eq hv, scalarLimit_eq (hv.congr' H)]
  · have h' : ¬ ∃ v, Tendsto b atTop (𝓝 v) := fun ⟨v, hv⟩ => h ⟨v, hv.congr' H.symm⟩
    unfold scalarLimit
    rw [dite_eq_right h, dite_eq_right h']

theorem term_eq {z : ℂ} {r : ℝ} (hr : 0 < r) (hf : Metric.closedBall z (2 * r) ⊆ points U) :
    circleTerm h z r =ᶠ[atTop] fun n => h (circleTest (U := U) z r n) := by
  filter_upwards [fit_term hr hf] with n hn
  unfold circleTerm
  exact ite_eq_left ⟨hr, hn⟩

theorem qc_eq {z : ℂ} {r v : ℝ} (hr : 0 < r) (hf : Metric.closedBall z (2 * r) ⊆ points U)
    (H : Tendsto (fun n => h (circleTest (U := U) z r n)) atTop (𝓝 v)) : quantumCircle h z r = v :=
  scalarLimit_eq (H.congr' (term_eq hr hf).symm)

/-! ## Additions -/

theorem test_facts {z : ℂ} {r : ℝ} {n : ℕ} (hr : 0 < r) (hf : Metric.closedBall z (r + ((n : ℝ) + 1)⁻¹) ⊆ points U) :
    (∀ w, 0 ≤ circleTest (U := U) z r n w) ∧ ∫ w, circleTest (U := U) z r n w = 1 ∧
      tsupport (circleTest (U := U) z r n) ⊆ Metric.closedBall z (r + ((n : ℝ) + 1)⁻¹) := by
  have ht : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have he := Lib.N76_1Fin.circleTest_apply (U := U) hr hf
  refine ⟨fun w => ?_, ?_, ?_⟩
  · rw [he]; exact Lib.N76_1Fin.circleKernel_nonneg ht _ _
  · simp only [he]; exact Lib.N76_1Fin.integral_circleKernel ht z r
  · have h1 := Lib.N76_1CircleRead.circleKernel_support ht (z, r)
    rw [abs_of_pos hr] at h1
    rwa [show (circleTest (U := U) z r n : ℂ → ℝ) = _ from funext he]

/-- The circle averages of `h + u` exist where those of `h` exist, and differ from them by almost `u z`. -/
theorem circ_add {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ z ∈ K, ∀ q : ℝ, Tendsto (fun n => h (circleTest (U := U) z (rad k) n)) atTop (𝓝 q) →
      ∃ x, |x - u z| ≤ δ ∧ Tendsto (fun n => (h + regular U u) (circleTest (U := U) z (rad k) n)) atTop (𝓝 (q + x)) := by
  obtain ⟨r, hr, hur⟩ := unif_at hu hK hKU hδ
  filter_upwards [fit hK hKU, rad_zero.eventually (gt_mem_nhds (half_pos hr))] with k hk hkr z hz q hq
  have hp := rad_pos k
  have hav := Lib.N76_1Fin.tendsto_average hu hp (by linarith : rad k < 2 * rad k) (hk z hz)
  refine ⟨Real.circleAverage u z (rad k), ?_, ?_⟩
  · refine le_of_tendsto (hav.sub_const (u z)).abs ?_
    filter_upwards [fit_term hp (hk z hz), scales_limit.eventually (gt_mem_nhds hp)] with n hn hn'
    obtain ⟨h0, h1, h2⟩ := test_facts hp hn
    refine mean_near (circleTest (U := U) z (rad k) n).continuous (circleTest (U := U) z (rad k) n).hasCompactSupport h0 h1 hu
      (circleTest (U := U) z (rad k) n).tsupport_subset fun w hw => ?_
    refine hur z hz w ((circleTest (U := U) z (rad k) n).tsupport_subset hw) ?_
    exact (mem_closedBall_iff_norm.1 (h2 hw)).trans_lt (by linarith)
  · have e : ∀ n, (h + regular U u) (circleTest (U := U) z (rad k) n) =
        h (circleTest (U := U) z (rad k) n) + ∫ w, u w * circleTest (U := U) z (rad k) n w := fun n => by
      rw [← reg_apply hu]; rfl
    simp only [e]
    exact hq.add hav

theorem Circ.add (H : Circ h (points U)) {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) : Circ (h + regular U u) (points U) := by
  intro K hK hKU
  filter_upwards [H K hK hKU, circ_add (h := h) hu hK hKU one_pos, fit hK hKU] with k h1 h2 h3
  filter_upwards [h1] with z hz hzK
  obtain ⟨x, -, hx⟩ := h2 z hzK _ (hz hzK)
  rwa [qc_eq (rad_pos k) (h3 z hzK) hx]

/-! ## The measures -/

/-- The density of `localArea`. -/
def cden (γ : ℝ) (h : Fld U) (k : ℕ) (z : ℂ) : ℝ := rad k ^ (γ ^ 2 / 2) * Real.exp (γ * quantumCircle h z (rad k))

theorem cden_nonneg (γ : ℝ) (h : Fld U) (k : ℕ) (z : ℂ) : 0 ≤ cden γ h k z :=
  mul_nonneg (Real.rpow_nonneg (rad_pos k).le _) (Real.exp_pos _).le

theorem meas_cden (γ : ℝ) (h : Fld U) (k : ℕ) : Measurable (cden γ h k) := by
  have h1 : Measurable fun z : ℂ => quantumCircle h z (rad k) :=
    (Lib.N76_1Readings.measurable_quantumCircle U).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  exact (h1.const_mul γ).exp.const_mul _

theorem localArea_restrict (γ : ℝ) (h : Fld U) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U) : ∀ᶠ k : ℕ in atTop,
    (localArea γ h (rad k)).restrict K = (volume.restrict K).withDensity fun z => ENNReal.ofReal (cden γ h k z) := by
  filter_upwards [fit hK hKU] with k hk
  unfold localArea weight
  rw [restrict_withDensity hK.measurableSet, Measure.restrict_restrict hK.measurableSet, inter_eq_left.2]
  · rfl
  · exact fun z hz => (Metric.closedBall_subset_closedBall (by linarith [rad_pos k])).trans (hk z hz)

theorem circ_near {γ : ℝ} (H : Circ h (points U)) {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) :
    Near (points U) (fun z => Real.exp (γ * u z)) volume (fun k => localArea γ h (rad k))
      fun k => localArea γ (h + regular U u) (rad k) := by
  intro K hK hKU ε hε
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hu.mono hKU)
  obtain ⟨δ, hδ, hexp⟩ := exp_near γ M hε
  filter_upwards [H K hK hKU, circ_add (h := h) hu hK hKU hδ, fit hK hKU, localArea_restrict γ h hK hKU,
    localArea_restrict γ (h + regular U u) hK hKU] with k h1 h2 h3 h4 h5
  refine ⟨_, _, meas_cden γ h k, meas_cden γ _ k, cden_nonneg γ h k, cden_nonneg γ _ k, h4, h5, ?_⟩
  filter_upwards [h1] with z hz hzK
  obtain ⟨x, hxu, hx⟩ := h2 z hzK _ (hz hzK)
  have h6 := hexp (u z) x (by simpa using hM z hzK) hxu
  have h7 := cden_nonneg γ h k z
  have e : cden γ (h + regular U u) k z = Real.exp (γ * x) * cden γ h k z := by
    unfold cden
    rw [qc_eq (rad_pos k) (h3 z hzK) hx, mul_add, Real.exp_add]; ring
  rw [e, ← sub_mul, abs_mul, abs_of_nonneg h7]
  exact mul_le_mul_of_nonneg_right h6 h7

theorem Near.locFin {A : Set ℂ} {w : ℂ → ℝ} (hw : ContinuousOn w A) {m m' : ℕ → Measure ℂ} (hm : LocFin A m)
    (H : Near A w volume m m') : LocFin A m' := by
  intro K hK hKA
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hw.mono hKA)
  filter_upwards [hm K hK hKA, H K hK hKA 1 one_pos] with j hj ⟨D, D', hD, hD', h0, h0', he, he', hle⟩
  have e1 := congrArg (fun μ : Measure ℂ => μ univ) he
  have e2 := congrArg (fun μ : Measure ℂ => μ univ) he'
  simp only [Measure.restrict_apply_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at e1 e2
  rw [e2]
  have hb : ∫⁻ x in K, ENNReal.ofReal (D' x) ≤ ∫⁻ x in K, ENNReal.ofReal (C + 1) * ENNReal.ofReal (D x) := by
    refine lintegral_mono_ae ((ae_restrict_iff' hK.measurableSet).2 ?_)
    filter_upwards [hle] with x hx hxK
    have h1 := (le_abs_self _).trans (hC x hxK)
    have hC0 : 0 ≤ C + 1 := by have := (norm_nonneg _).trans (hC x hxK); linarith
    rw [← ENNReal.ofReal_mul hC0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := (abs_le.1 (hx hxK)).2
    have h3 := mul_le_mul_of_nonneg_right h1 (h0 x)
    linarith
  refine hb.trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← e1]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hj

/-! ## Windows -/

theorem circleTest_window (hVU : V ≤ U) (h : Fld U) {z : ℂ} {r : ℝ} (hr : 0 < r) (hf : Metric.closedBall z (2 * r) ⊆ points V) :
    (fun n => restrictField V h (circleTest (U := V) z r n)) =ᶠ[atTop] fun n => h (circleTest (U := U) z r n) := by
  filter_upwards [fit_term hr hf] with n hn
  rw [Lib.N2_3R.restrictField_apply hVU]
  congr 1
  ext w
  rw [S03F1.asTest_apply hVU, Lib.N76_1Fin.circleTest_apply hr hn, Lib.N76_1Fin.circleTest_apply hr (hn.trans hVU)]

theorem qc_window (hVU : V ≤ U) (h : Fld U) {z : ℂ} {r : ℝ} (hr : 0 < r) (hf : Metric.closedBall z (2 * r) ⊆ points V) :
    quantumCircle (restrictField V h) z r = quantumCircle h z r :=
  scalarLimit_congr ((term_eq hr hf).trans ((circleTest_window hVU h hr hf).trans (term_eq hr (hf.trans hVU)).symm))

theorem Circ.iff_window (hVU : V ≤ U) (h : Fld U) {K : Set ℂ} (hK : IsCompact K) (hKV : K ⊆ points V) : ∀ᶠ k : ℕ in atTop, ∀ z ∈ K,
    (Tendsto (fun n => restrictField V h (circleTest (U := V) z (rad k) n)) atTop (𝓝 (quantumCircle (restrictField V h) z (rad k))) ↔
      Tendsto (fun n => h (circleTest (U := U) z (rad k) n)) atTop (𝓝 (quantumCircle h z (rad k)))) := by
  filter_upwards [fit hK hKV] with k hk z hz
  rw [qc_window hVU h (rad_pos k) (hk z hz)]
  exact tendsto_congr' (circleTest_window hVU h (rad_pos k) (hk z hz))

theorem Circ.window (hVU : V ≤ U) (H : Circ h (points U)) : Circ (restrictField V h) (points V) := by
  intro K hK hKV
  filter_upwards [H K hK (hKV.trans hVU), Circ.iff_window hVU h hK hKV] with k h1 h2
  filter_upwards [h1] with z hz hzK using (h2 z hzK).2 (hz hzK)

theorem Circ.glue {W : ℕ → Window} (hW : ∀ i, W i ≤ U) (hUW : points U ⊆ ⋃ i, points (W i))
    (H : ∀ i, Circ (restrictField (W i) h) (points (W i))) : Circ h (points U) := by
  intro K hK hKU
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover _ (fun i => (W i).isOpen) (hKU.trans hUW)
  obtain ⟨L, hL, hLB, rfl⟩ := hK.finite_compact_cover t _ (fun i _ => (W i).isOpen) ht
  have h1 : ∀ i ∈ t, ∀ᶠ k : ℕ in atTop, ∀ᵐ z : ℂ, z ∈ L i →
      Tendsto (fun n => h (circleTest (U := U) z (rad k) n)) atTop (𝓝 (quantumCircle h z (rad k))) := fun i _ => by
    filter_upwards [H i (L i) (hL i) (hLB i), Circ.iff_window (hW i) h (hL i) (hLB i)] with k h1 h2
    filter_upwards [h1] with z hz hzK using (h2 z hzK).1 (hz hzK)
  filter_upwards [(eventually_all_finset t).2 h1] with k hk
  filter_upwards [(eventually_all_finset t).2 hk] with z hz hzK
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hzK
  exact hz i hi hzi

theorem localArea_window (γ : ℝ) (hVU : V ≤ U) (h : Fld U) {K : Set ℂ} (hK : IsCompact K) (hKV : K ⊆ points V) :
    ∀ᶠ k : ℕ in atTop, (localArea γ h (rad k)).restrict K = (localArea γ (restrictField V h) (rad k)).restrict K := by
  filter_upwards [localArea_restrict γ h hK (hKV.trans hVU), localArea_restrict γ (restrictField V h) hK hKV, fit hK hKV] with k h1 h2 h3
  rw [h1, h2]
  refine withDensity_congr_ae ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun z hz => ?_))
  simp only [cden, qc_window hVU h (rad_pos k) (h3 z hz)]

/-- `dyadicVague` in the words of part A. -/
theorem dyadic_iff {γ : ℝ} {μ : Measure ℂ} : dyadicVague (points U) (localArea γ h) μ ↔
    Vg (points U) (fun k => localArea γ h (rad k)) μ ∧ LocFin (points U) fun k => localArea γ h (rad k) :=
  ⟨fun H => ⟨⟨H.1, fun K hK hKU => H.2.1 K hKU hK, H.2.2.2⟩, fun K hK hKU => H.2.2.1 K hKU hK⟩,
    fun H => ⟨H.1.1, fun K hKU hK => H.1.2.1 K hK hKU, fun K hKU hK => H.2 K hK hKU, H.1.2.2⟩⟩

end MoT.S03A2
