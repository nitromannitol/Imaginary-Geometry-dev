import IGBlueprint.Lib.GapPath
import IGBlueprint.Lib.RadialFlow

/-!
# Node 79.1, `FlowStep`: a line of the boundary flow between two given lines

`w` is the driver, `p ≤ q` are two lines of the boundary flow, which may touch the driver. `barF` is the boundary field with the point clamped to `[p, q]`.
It decreases in the point and is bounded by `bnd`, which is integrable. `exists_clamped`: the equation of `barF` has a solution on the whole interval, as the
limit of the solutions with the gap clamped to `[ε, 2π - ε]`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Fol

open IGBlueprint.Lib.GapPath

/-- Clamp to `[a, b]`. -/
def cl (a b y : ℝ) : ℝ := max a (min y b)

theorem cl_lip (a b : ℝ) : LipschitzWith 1 (cl a b) := LipschitzWith.const_max (LipschitzWith.min_const LipschitzWith.id _) _

theorem cl_mono (a b : ℝ) : Monotone (cl a b) := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

theorem cl_mem {a b : ℝ} (h : a ≤ b) (y : ℝ) : cl a b y ∈ Icc a b := ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

theorem cl_eq {a b y : ℝ} (h : y ∈ Icc a b) : cl a b y = y := by unfold cl; rw [min_eq_left h.2, max_eq_right h.1]

theorem cot_le_abs {g c : ℝ} (hg : g ∈ Ioo 0 (2 * π)) (hc : c ∈ Ioo 0 (2 * π)) (h : min g π ≤ c) : Real.cot (c / 2) ≤ |Real.cot (g / 2)| := by
  have hp := Real.pi_pos
  rcases min_le_iff.1 h with h | h
  · exact (antitoneOn_cot_half' hg hc h).trans (le_abs_self _)
  · have h1 : Real.cot (c / 2) ≤ Real.cot (π / 2) := antitoneOn_cot_half' ⟨hp, by linarith⟩ hc h
    rw [Real.cot_eq_cos_div_sin (π / 2), Real.cos_pi_div_two, zero_div] at h1
    exact h1.trans (abs_nonneg _)

theorem neg_cot_le_abs {g c : ℝ} (hg : g ∈ Ioo 0 (2 * π)) (hc : c ∈ Ioo 0 (2 * π)) (h : c ≤ max g π) : -Real.cot (c / 2) ≤ |Real.cot (g / 2)| := by
  have hp := Real.pi_pos
  rcases le_max_iff.1 h with h | h
  · exact (neg_le_neg (antitoneOn_cot_half' hc hg h)).trans (neg_le_abs _)
  · have h1 : Real.cot (π / 2) ≤ Real.cot (c / 2) := antitoneOn_cot_half' hc ⟨hp, by linarith⟩ h
    rw [Real.cot_eq_cos_div_sin (π / 2), Real.cos_pi_div_two, zero_div] at h1
    linarith [abs_nonneg (Real.cot (g / 2))]

variable {w p q : ℝ → ℝ} {T x : ℝ}

/-- The bound of the clamped field. -/
def bnd (w p q : ℝ → ℝ) (r : ℝ) : ℝ := |Real.cot ((p r - w r) / 2)| + |Real.cot ((q r - w r) / 2)|

/-- The boundary field with the point clamped to `[p, q]`. -/
def barF (w p q : ℝ → ℝ) (r y : ℝ) : ℝ := Real.cot ((cl (p r) (q r) y - w r) / 2)

/-- The same with the gap clamped to `[ε, 2π - ε]`. -/
def epsF (w p q : ℝ → ℝ) (ε r y : ℝ) : ℝ := gDrift 1 0 ε (cl (p r) (q r) y - w r)

theorem epsF_def (ε r y : ℝ) : epsF w p q ε r y = Real.cot (clampE ε (cl (p r) (q r) y - w r) / 2) := by
  unfold epsF gDrift; rw [one_mul, sub_zero]

theorem epsF_lip {ε : ℝ} (h0 : 0 < ε) (h1 : ε < π) : ∃ K : ℝ≥0, ∀ r, LipschitzWith K (epsF w p q ε r) := by
  refine ⟨Real.toNNReal (1 * (1 / (2 * Real.sin (ε / 2) ^ 2))) * ((1 + 0) * 1), fun r => ?_⟩
  have h2 := (lipschitzWith_gDrift (a := 1) (m := 0) zero_le_one h0 h1).comp ((LipschitzWith.id.sub (LipschitzWith.const (w r))).comp (cl_lip (p r) (q r)))
  exact h2

theorem epsF_cont (hw : Continuous w) (hp : Continuous p) (hq : Continuous q) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < π) {y : ℝ → ℝ} {S : Set ℝ}
    (hy : ContinuousOn y S) : ContinuousOn (fun r => epsF w p q ε r (y r)) S := by
  refine (continuous_gDrift zero_le_one h0 h1).comp_continuousOn (ContinuousOn.sub ?_ hw.continuousOn)
  exact hp.continuousOn.sup (hy.inf hq.continuousOn)

theorem epsF_anti {ε : ℝ} (h0 : 0 < ε) (h1 : ε < π) (r : ℝ) : Antitone (epsF w p q ε r) := fun _ _ h =>
  antitone_gDrift zero_le_one h0 h1.le (sub_le_sub_right (cl_mono _ _ h) _)

theorem epsF_abs_le {ε : ℝ} (h0 : 0 < ε) (h1 : ε < π) {r : ℝ} (hpq : p r ≤ q r) (hpr : p r - w r ∈ Ioo 0 (2 * π)) (hqr : q r - w r ∈ Ioo 0 (2 * π)) (y : ℝ) :
    |epsF w p q ε r y| ≤ bnd w p q r := by
  have hc := cl_mem hpq y
  have hm := clampE_mem h1.le (cl (p r) (q r) y - w r)
  have hm' : clampE ε (cl (p r) (q r) y - w r) ∈ Ioo 0 (2 * π) := ⟨h0.trans_le hm.1, by linarith [hm.2]⟩
  rw [epsF_def, abs_le]
  constructor
  · have := neg_cot_le_abs hqr hm' (max_le (h1.le.trans (le_max_right _ _)) ((min_le_left _ _).trans ((sub_le_sub_right hc.2 _).trans (le_max_left _ _))))
    unfold bnd; linarith [abs_nonneg (Real.cot ((p r - w r) / 2))]
  · have := cot_le_abs hpr hm' (le_max_of_le_right (min_le_min (sub_le_sub_right hc.1 _) (by linarith)))
    unfold bnd; linarith [abs_nonneg (Real.cot ((q r - w r) / 2))]

theorem epsF_eq {ε : ℝ} {r : ℝ} (hpq : p r ≤ q r) (h1 : ε ≤ p r - w r) (h2 : q r - w r ≤ 2 * π - ε) (y : ℝ) : epsF w p q ε r y = barF w p q r y := by
  have hc := cl_mem hpq y
  rw [epsF_def, clampE_of_mem ⟨by linarith [hc.1], by linarith [hc.2]⟩]; rfl

/-- The solution with the gap clamped to `[ε, 2π - ε]`. -/
theorem exists_eps (hw : Continuous w) (hp : Continuous p) (hq : Continuous q) (hT : 0 ≤ T) (x : ℝ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < π) :
    ∃ y : ℝ → ℝ, ContinuousOn y (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, y t = x + ∫ r in (0:ℝ)..t, epsF w p q ε r (y r) := by
  obtain ⟨K, hK⟩ := epsF_lip (w := w) (p := p) (q := q) h0 h1
  obtain ⟨M, hM⟩ : ∃ M, ∀ r y, |epsF w p q ε r y| ≤ M := ⟨_, fun r y => abs_gDrift_le zero_le_one h0 h1 _⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  have hPL : IsPicardLindelof (epsF w p q ε) (tmin := 0) (tmax := T) ⟨0, le_rfl, hT⟩ x ⟨M * T, mul_nonneg hM0 hT⟩ 0 ⟨M, hM0⟩ K :=
    { lipschitzOnWith := fun r _ => (hK r).lipschitzOnWith
      continuousOn := fun y _ => epsF_cont hw hp hq h0 h1 continuousOn_const
      norm_le := fun r _ y _ => by rw [Real.norm_eq_abs]; exact hM r y
      mul_max_le := by
        show M * max (T - 0) (0 - 0) ≤ M * T - 0
        rw [sub_zero, sub_self, max_eq_left hT, sub_zero] }
  obtain ⟨y, hy0, -, hy⟩ := pl_exists_mem hPL (Metric.mem_closedBall_self (NNReal.coe_nonneg _))
  have hc : ContinuousOn y (Icc 0 T) := fun r hr => (hy r hr).continuousWithinAt
  refine ⟨y, hc, fun t ht => ?_⟩
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hc.mono hsub)
    (fun s hs => (hy s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
    ((epsF_cont hw hp hq h0 h1 (hc.mono hsub)).intervalIntegrable_of_Icc ht.1)
  have hy0' : y 0 = x := hy0
  rw [key, hy0']; ring

/-- Two solutions differ at most by the integral of the difference of the fields. -/
theorem eps_dist (hw : Continuous w) (hp : Continuous p) (hq : Continuous q) {ε ε' : ℝ} (h0 : 0 < ε) (h1 : ε < π) (h0' : 0 < ε') (h1' : ε' < π)
    {y z : ℝ → ℝ} (hyc : ContinuousOn y (Icc 0 T)) (hzc : ContinuousOn z (Icc 0 T))
    (hy : ∀ t ∈ Icc 0 T, y t = x + ∫ r in (0:ℝ)..t, epsF w p q ε r (y r)) (hz : ∀ t ∈ Icc 0 T, z t = x + ∫ r in (0:ℝ)..t, epsF w p q ε' r (z r))
    {d : ℝ → ℝ} (hd : IntervalIntegrable d volume 0 T) (hd0 : ∀ᵐ r ∂volume, r ∈ Icc 0 T → ∀ u, |epsF w p q ε r u - epsF w p q ε' r u| ≤ d r)
    (hdn : ∀ r, 0 ≤ d r) : ∀ t ∈ Icc 0 T, y t - z t ≤ ∫ r in (0:ℝ)..t, d r := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have i1 : IntervalIntegrable (fun r => epsF w p q ε r (y r)) volume 0 T := (epsF_cont hw hp hq h0 h1 hyc).intervalIntegrable_of_Icc hT
  have i2 : IntervalIntegrable (fun r => epsF w p q ε' r (z r)) volume 0 T := (epsF_cont hw hp hq h0' h1' hzc).intervalIntegrable_of_Icc hT
  have hsub : ∀ u ∈ Icc 0 T, ∀ f : ℝ → ℝ, IntervalIntegrable f volume 0 T → IntervalIntegrable f volume 0 u := fun u hu f hf => hf.mono_set (by
    rw [uIcc_of_le hu.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hu.2)
  have h00 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have e0 : y 0 - z 0 = 0 := by rw [hy 0 h00, hz 0 h00]; simp
  refine InteractingSLE.Bessel.le_of_sub_eq_integral (X := fun u => y u - z u) (Y := fun u => ∫ r in (0:ℝ)..u, d r)
    (f := fun r => epsF w p q ε r (y r) - epsF w p q ε' r (z r)) (h := d) (hyc.sub hzc) ?_ (i1.sub i2) hd ?_ ?_ ?_ t ht
  · have := intervalIntegral.continuousOn_primitive_interval' hd left_mem_uIcc
    rwa [uIcc_of_le hT] at this
  · show y 0 - z 0 ≤ ∫ r in (0:ℝ)..0, d r
    rw [e0, intervalIntegral.integral_same]
  · intro u hu
    show y u - z u - (∫ r in (0:ℝ)..u, d r) = y 0 - z 0 - (∫ r in (0:ℝ)..0, d r) + _
    rw [e0, intervalIntegral.integral_same, intervalIntegral.integral_sub (hsub u hu _ (i1.sub i2)) (hsub u hu _ hd),
      intervalIntegral.integral_sub (hsub u hu _ i1) (hsub u hu _ i2), hy u hu, hz u hu]
    ring
  · filter_upwards [hd0] with r h2 hr hlt
    have hnn : 0 ≤ ∫ v in (0:ℝ)..r, d v := intervalIntegral.integral_nonneg hr.1 fun v _ => hdn v
    have h3 : z r < y r := by linarith
    have h4 := epsF_anti (w := w) (p := p) (q := q) h0 h1 r h3.le
    have h5 := (le_abs_self _).trans (h2 hr (z r))
    linarith

/-- **The equation of the clamped field has a solution.** -/
theorem exists_clamped (hw : Continuous w) (hp : Continuous p) (hq : Continuous q) (hT : 0 ≤ T) (x : ℝ) (hpq : ∀ r ∈ Icc 0 T, p r ≤ q r)
    (hpi : IntervalIntegrable (fun r => Real.cot ((p r - w r) / 2)) volume 0 T) (hqi : IntervalIntegrable (fun r => Real.cot ((q r - w r) / 2)) volume 0 T)
    (hpo : ∀ᵐ r ∂volume, r ∈ Icc 0 T → p r - w r ∈ Ioo 0 (2 * π)) (hqo : ∀ᵐ r ∂volume, r ∈ Icc 0 T → q r - w r ∈ Ioo 0 (2 * π)) :
    ∃ y : ℝ → ℝ, IntervalIntegrable (fun r => barF w p q r (y r)) volume 0 T ∧ ∀ t ∈ Icc 0 T, y t = x + ∫ r in (0:ℝ)..t, barF w p q r (y r) := by
  have hpi3 := Real.pi_gt_three
  set ε : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1) with hε
  have e0 : ∀ n, 0 < ε n := fun n => Nat.one_div_pos_of_nat
  have e1 : ∀ n, ε n < π := fun n => lt_of_le_of_lt (by
    rw [hε]; exact (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])) (by linarith : (1:ℝ) < π)
  have emono : Antitone ε := fun m n h => Nat.one_div_le_one_div h
  have elim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose y hyc hy using fun n => exists_eps hw hp hq hT x (e0 n) (e1 n)
  have hbi : IntervalIntegrable (bnd w p q) volume 0 T := hpi.abs.add hqi.abs
  have hbn : ∀ r, 0 ≤ bnd w p q r := fun r => add_nonneg (abs_nonneg _) (abs_nonneg _)
  -- the set of times where the clamp of the gap acts
  set B : ℕ → Set ℝ := fun n => {r | p r - w r < ε n ∨ 2 * π - ε n < q r - w r} with hB
  have hBm : ∀ n, MeasurableSet (B n) := fun n =>
    ((isOpen_lt (hp.sub hw) continuous_const).union (isOpen_lt continuous_const (hq.sub hw))).measurableSet
  set d : ℕ → ℝ → ℝ := fun n => (B n).indicator fun r => 2 * bnd w p q r with hd
  have hdi : ∀ n, IntervalIntegrable (d n) volume 0 T := fun n => by
    have h1 := hbi.const_mul 2
    rw [intervalIntegrable_iff] at h1 ⊢
    exact h1.indicator (hBm n)
  have hdn : ∀ n r, 0 ≤ d n r := fun n r => indicator_nonneg (fun r _ => mul_nonneg zero_le_two (hbn r)) r
  have hoff : ∀ᵐ r ∂volume, r ∈ Icc 0 T → ∀ᶠ n in atTop, r ∉ B n := by
    filter_upwards [hpo, hqo] with r h1 h2 hr
    filter_upwards [elim.eventually (gt_mem_nhds (h1 hr).1), elim.eventually (gt_mem_nhds (show 0 < 2 * π - (q r - w r) by linarith [(h2 hr).2]))] with n h3 h4
    rintro (h5 | h5) <;> linarith
  have hd0 : Tendsto (fun n => ∫ r in (0:ℝ)..T, d n r) atTop (𝓝 0) := by
    have h1 := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume) (a := 0) (b := T) (F := d) (f := fun _ => (0:ℝ)) (l := atTop)
      (fun r => 2 * bnd w p q r) (Eventually.of_forall fun n => (intervalIntegrable_iff.1 (hdi n)).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun r _ => by
        rw [Real.norm_of_nonneg (hdn n r)]; exact indicator_le_self' (fun _ _ => mul_nonneg zero_le_two (hbn r)) r)
      (hbi.const_mul 2) (by
        filter_upwards [hoff] with r h1 hr
        rw [uIoc_of_le hT] at hr
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [h1 (Ioc_subset_Icc_self hr)] with n hn
        exact (indicator_of_notMem hn _).symm)
    simpa using h1
  have hdle : ∀ n t, t ∈ Icc 0 T → ∫ r in (0:ℝ)..t, d n r ≤ ∫ r in (0:ℝ)..T, d n r := fun n t ht =>
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (Eventually.of_forall (hdn n)) (hdi n)
  -- the solutions are a Cauchy sequence
  have hclose : ∀ N m n, N ≤ m → N ≤ n → ∀ t ∈ Icc 0 T, y m t - y n t ≤ ∫ r in (0:ℝ)..T, d N r := by
    intro N m n hm hn t ht
    refine (eps_dist hw hp hq (e0 m) (e1 m) (e0 n) (e1 n) (hyc m) (hyc n) (hy m) (hy n) (hdi N) ?_ (hdn N) t ht).trans (hdle N t ht)
    filter_upwards [hpo, hqo] with r h1 h2 hr u
    by_cases hb : r ∈ B N
    · have a1 := epsF_abs_le (e0 m) (e1 m) (hpq r hr) (h1 hr) (h2 hr) u
      have a2 := epsF_abs_le (e0 n) (e1 n) (hpq r hr) (h1 hr) (h2 hr) u
      rw [hd]; simp only; rw [indicator_of_mem hb]
      exact (abs_sub _ _).trans (by linarith)
    · have hb' : ε N ≤ p r - w r ∧ q r - w r ≤ 2 * π - ε N := by
        rw [hB] at hb; simpa only [mem_ofPred_eq, not_or, not_lt] using hb
      rw [epsF_eq (hpq r hr) ((emono hm).trans hb'.1) (by linarith [emono hm]), epsF_eq (hpq r hr) ((emono hn).trans hb'.1) (by linarith [emono hn]), sub_self, abs_zero]
      exact hdn N r
  have hcau : ∀ t ∈ Icc 0 T, ∃ z, Tendsto (fun n => y n t) atTop (𝓝 z) := fun t ht => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun η hη => ?_)
    obtain ⟨N, hN⟩ := (hd0.eventually (gt_mem_nhds hη)).exists
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h1 := hclose N n N hn le_rfl t ht
    have h2 := hclose N N n le_rfl hn t ht
    constructor <;> linarith
  choose! z hz using hcau
  -- the limit
  have hlim : ∀ᵐ r ∂volume, r ∈ Icc 0 T → Tendsto (fun n => epsF w p q (ε n) r (y n r)) atTop (𝓝 (barF w p q r (z r))) := by
    filter_upwards [hpo, hqo, hoff] with r h1 h2 h3 hr
    have h4 := cl_mem (hpq r hr) (z r)
    have h5 : cl (p r) (q r) (z r) - w r ∈ Ioo 0 (2 * π) := ⟨by linarith [(h1 hr).1, h4.1], by linarith [(h2 hr).2, h4.2]⟩
    have h6 : ContinuousAt (fun v : ℝ => Real.cot (v / 2)) (cl (p r) (q r) (z r) - w r) :=
      (GapContraction.hasDerivAt_cot_half (Real.sin_pos_of_pos_of_lt_pi (by linarith [h5.1]) (by linarith [h5.2])).ne').continuousAt
    have h7 : Tendsto (fun n => barF w p q r (y n r)) atTop (𝓝 (barF w p q r (z r))) :=
      h6.tendsto.comp (((cl_lip (p r) (q r)).continuous.tendsto _).comp (hz r hr) |>.sub_const _)
    refine h7.congr' ?_
    filter_upwards [h3 hr] with n hn
    have hb' : ε n ≤ p r - w r ∧ q r - w r ≤ 2 * π - ε n := by
      rw [hB] at hn; simpa only [mem_ofPred_eq, not_or, not_lt] using hn
    exact (epsF_eq (hpq r hr) hb'.1 hb'.2 _).symm
  have hle : ∀ n, ∀ᵐ r ∂volume, r ∈ Icc 0 T → ‖epsF w p q (ε n) r (y n r)‖ ≤ bnd w p q r := fun n => by
    filter_upwards [hpo, hqo] with r h1 h2 hr
    rw [Real.norm_eq_abs]; exact epsF_abs_le (e0 n) (e1 n) (hpq r hr) (h1 hr) (h2 hr) _
  have hmeas : ∀ n, IntervalIntegrable (fun r => epsF w p q (ε n) r (y n r)) volume 0 T := fun n =>
    (epsF_cont hw hp hq (e0 n) (e1 n) (hyc n)).intervalIntegrable_of_Icc hT
  have hIoc : ∀ {P : ℝ → Prop}, (∀ᵐ r ∂volume, r ∈ Icc 0 T → P r) → ∀ᵐ r ∂volume.restrict (Ioc 0 T), P r := fun h =>
    (ae_restrict_iff' measurableSet_Ioc).2 (h.mono fun r h1 h2 => h1 (Ioc_subset_Icc_self h2))
  have hint : IntervalIntegrable (fun r => barF w p q r (z r)) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hbi ⊢
    have hm : AEStronglyMeasurable (fun r => barF w p q r (z r)) (volume.restrict (Ioc 0 T)) :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun n => ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 (hmeas n)).aestronglyMeasurable) (hIoc hlim)
    refine Integrable.mono' hbi hm ?_
    filter_upwards [hIoc hlim, ae_all_iff.2 fun n => hIoc (hle n)] with r h1 h2
    exact le_of_tendsto h1.norm (Eventually.of_forall h2)
  refine ⟨z, hint, fun t ht => tendsto_nhds_unique (hz t ht) ?_⟩
  have h1 : Tendsto (fun n => ∫ r in (0:ℝ)..t, epsF w p q (ε n) r (y n r)) atTop (𝓝 (∫ r in (0:ℝ)..t, barF w p q r (z r))) := by
    have hs : uIcc 0 t ⊆ uIcc 0 T := by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
    have hm : ∀ r ∈ uIoc 0 t, r ∈ Icc 0 T := fun r hr => by
      rw [uIoc_of_le ht.1] at hr; exact ⟨hr.1.le, hr.2.trans ht.2⟩
    exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bnd w p q)
      (Eventually.of_forall fun n => (intervalIntegrable_iff.1 ((hmeas n).mono_set hs)).aestronglyMeasurable)
      (Eventually.of_forall fun n => (hle n).mono fun r h2 h3 => h2 (hm r h3)) (hbi.mono_set hs) (hlim.mono fun r h2 h3 => h2 (hm r h3))
  exact (h1.const_add x).congr fun n => (hy n t ht).symm

end IGBlueprint.Lib.N79_1Fol
