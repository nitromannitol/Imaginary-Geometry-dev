import IGBlueprint.Lib.N76_1FinTransport
import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import QuantumZipper.Proofs.Zipper.FieldLawler3Refl
import MoT.S13WA
import MoT.S03A4
import MoT.Sk09Def
import MoT.S09D2A

/-!
# Piece 9d2, part H: scales, and fields which are identical off small balls

* `cont_ball`, `scale_one`, `scale_lim`: the radius at which an increasing area function is one, and its convergence.
* `Near`: the plane fields `F k` are identical to `f` off balls about `0` which shrink to `0`, and the areas of these balls tend to zero for both.
* `area_lim`: then `F k` and `f` have asymptotically the same area on every Borel set.
* `test_agree`, `pair_lim`: tests of the fields in a chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09D2

open Anc Sk09

variable {γ : ℝ}

/-! ## Scales -/

/-- If circles about `0` have mass zero then the mass of the ball is continuous in the radius. -/
theorem cont_ball {μ : Measure ℂ} {R : ℝ} (hf : μ (Metric.ball 0 R) < ⊤) (h0 : ∀ r : ℝ, 0 < r → μ (Metric.sphere 0 r) = 0) :
    ContinuousOn (fun x => μ (Metric.ball 0 x)) (Ioo 0 R) := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  let ν := μ.restrict (Metric.ball 0 R)
  have hν : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hf⟩
  have h1 : Tendsto (fun y : ℝ => ∫⁻ z, (Metric.ball (0 : ℂ) y).indicator 1 z ∂ν) (𝓝 x) (𝓝 (∫⁻ z, (Metric.ball (0 : ℂ) x).indicator 1 z ∂ν)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1) (Eventually.of_forall fun y => measurable_one.indicator measurableSet_ball)
      (Eventually.of_forall fun y => ae_of_all _ fun z => indicator_le_self' (fun _ _ => zero_le) z) (by simp) ?_
    have hs : ∀ᵐ z ∂ν, z ∉ Metric.sphere (0 : ℂ) x :=
      measure_mono_null (fun z hz => not_not.1 hz) (le_antisymm ((Measure.restrict_apply_le _ _).trans (h0 x hx.1).le) bot_le)
    filter_upwards [hs] with z hz
    rw [mem_sphere_zero_iff_norm] at hz
    refine tendsto_const_nhds.congr' ?_
    rcases lt_or_gt_of_ne hz with h | h
    · filter_upwards [lt_mem_nhds h] with y hy
      rw [indicator_of_mem (mem_ball_zero_iff.2 h), indicator_of_mem (mem_ball_zero_iff.2 hy)]
    · filter_upwards [gt_mem_nhds h] with y hy
      rw [indicator_of_notMem fun h' => (mem_ball_zero_iff.1 h').not_gt h, indicator_of_notMem fun h' => (mem_ball_zero_iff.1 h').not_gt hy]
  have e : ∀ y ≤ R, ∫⁻ z, (Metric.ball (0 : ℂ) y).indicator 1 z ∂ν = μ (Metric.ball 0 y) := fun y hy => by
    rw [lintegral_indicator_one measurableSet_ball, Measure.restrict_apply measurableSet_ball, inter_eq_left.2 (Metric.ball_subset_ball hy)]
  rw [e x hx.2.le] at h1
  refine h1.congr' ?_
  filter_upwards [gt_mem_nhds hx.2] with y hy using e y hy.le

variable {A : ℝ → ℝ≥0∞} {s : ℝ}

theorem scale_one (hA : StrictMonoOn A (Ioi 0)) (hs : 0 < s) (e : A s = 1) : scaleOf A ⊤ 1 = s := by
  have h : {a : ℝ | 0 < a ∧ ENNReal.ofReal a < ⊤ ∧ A a = 1} = {s} := by
    ext a
    exact ⟨fun ha => hA.injOn ha.1 hs (ha.2.2.trans e.symm), fun ha => by rw [mem_singleton_iff.1 ha]; exact ⟨hs, ENNReal.ofReal_lt_top, e⟩⟩
  unfold scaleOf
  rw [h, ite_eq_left (singleton_nonempty s), csInf_singleton]

/-- **Convergence of the scale of area one.** -/
theorem scale_lim {B : ℕ → ℝ → ℝ≥0∞} (hA : StrictMonoOn A (Ioi 0)) (hs : 0 < s) (e : A s = 1) (hm : ∀ k, Monotone (B k))
    (hc : ∀ᶠ k in atTop, ContinuousOn (B k) (Ioo 0 (2 * s))) (hl : ∀ x, 0 < x → Tendsto (fun k => B k x) atTop (𝓝 (A x))) :
    Tendsto (fun k => scaleOf (B k) ⊤ 1) atTop (𝓝 s) := by
  refine tendsto_order.2 ⟨fun x hx => ?_, fun y hy => ?_⟩
  all_goals
    obtain ⟨x', h1, h2⟩ : ∃ x', max (0 : ℝ) (s / 2) < x' ∧ x' < s := exists_between (max_lt hs (half_lt_self hs))
    have hx0 : 0 < x' := (le_max_left _ _).trans_lt h1
  · obtain ⟨p, p1, p2⟩ := exists_between (max_lt hx h2)
    have p0 : 0 < p := hx0.trans ((le_max_right _ _).trans_lt p1)
    obtain ⟨q, q1, q2⟩ := exists_between (show s < 2 * s by linarith)
    have hp : A p < 1 := e ▸ hA p0 hs p2
    have hq : 1 < A q := e ▸ hA hs (hs.trans q1) q1
    filter_upwards [hc, (hl p p0).eventually (gt_mem_nhds hp), (hl q (hs.trans q1)).eventually (lt_mem_nhds hq)] with k h3 h4 h5
    obtain ⟨a, ha, ha'⟩ := intermediate_value_Icc (p2.trans q1).le (h3.mono fun u hu => ⟨p0.trans_le hu.1, hu.2.trans_lt q2⟩) ⟨h4.le, h5.le⟩
    have hne : {a : ℝ | 0 < a ∧ ENNReal.ofReal a < ⊤ ∧ B k a = 1}.Nonempty := ⟨a, p0.trans_le ha.1, ENNReal.ofReal_lt_top, ha'⟩
    unfold scaleOf
    rw [ite_eq_left hne]
    refine (le_max_left _ _).trans_lt (p1.trans_le (le_csInf hne fun u hu => le_of_not_gt fun h => ?_))
    exact h4.not_ge (hu.2.2 ▸ hm k h.le)
  · obtain ⟨q, q1, q2⟩ := exists_between (lt_min hy (show s < 2 * s by linarith))
    have hp : A x' < 1 := e ▸ hA hx0 hs h2
    have hq : 1 < A q := e ▸ hA hs (hs.trans q1) q1
    filter_upwards [hc, (hl x' hx0).eventually (gt_mem_nhds hp), (hl q (hs.trans q1)).eventually (lt_mem_nhds hq)] with k h3 h4 h5
    obtain ⟨a, ha, ha'⟩ := intermediate_value_Icc (h2.trans q1).le
      (h3.mono fun u hu => ⟨hx0.trans_le hu.1, hu.2.trans_lt (q2.trans_le (min_le_right _ _))⟩) ⟨h4.le, h5.le⟩
    have hmem : a ∈ {a : ℝ | 0 < a ∧ ENNReal.ofReal a < ⊤ ∧ B k a = 1} := ⟨hx0.trans_le ha.1, ENNReal.ofReal_lt_top, ha'⟩
    unfold scaleOf
    rw [ite_eq_left ⟨a, hmem⟩]
    exact (csInf_le ⟨0, fun u hu => hu.1.le⟩ hmem).trans_lt (ha.2.trans_lt (q2.trans_le (min_le_left _ _)))

/-! ## Fields which are identical off small balls -/

/-- The fields `F k` are identical to `f` on `|z| > e^{-D k}`, `D k → ∞`, and the areas of the ball `|z| ≤ e^{-D k}` tend to zero for both. -/
structure Near (γ : ℝ) (f : PlaneField) (F : ℕ → PlaneField) (D : ℕ → ℝ) : Prop where
  good : Sk03.AreaGood γ (restrictField deletedPlane f)
  goods : ∀ k, Sk03.AreaGood γ (restrictField deletedPlane (F k))
  far : Tendsto D atTop atTop
  agree : ∀ k, restrictField (outside (D k)) (F k) = restrictField (outside (D k)) f
  small : Tendsto (fun k => planeArea γ f (Metric.closedBall 0 (Real.exp (-D k)))) atTop (𝓝 0)
  smalls : Tendsto (fun k => planeArea γ (F k) (Metric.closedBall 0 (Real.exp (-D k)))) atTop (𝓝 0)

theorem mem_outside {t : ℝ} {z : ℂ} : z ∈ points (outside t) ↔ Real.exp (-t) < ‖z‖ := by
  have h : IsOpen {z : ℂ | Real.exp (-t) < ‖z‖} := isOpen_lt continuous_const continuous_norm
  show z ∈ interior {z : ℂ | Real.exp (-t) < ‖z‖} ↔ _
  rw [h.interior_eq]; rfl

theorem mem_deleted {z : ℂ} : z ∈ points deletedPlane ↔ z ≠ 0 := by
  show z ∈ interior ({0}ᶜ : Set ℂ) ↔ _
  rw [isOpen_compl_singleton.interior_eq]; rfl

theorem outside_le (t : ℝ) : outside t ≤ deletedPlane := fun _ hz =>
  mem_deleted.2 (norm_pos_iff.1 ((Real.exp_pos _).trans (mem_outside.1 hz)))

variable {f : PlaneField} {F : ℕ → PlaneField} {D : ℕ → ℝ}

theorem Near.area_off (N : Near γ f F D) (k : ℕ) {B : Set ℂ} (hB : MeasurableSet B) (h : ∀ z ∈ B, Real.exp (-D k) < ‖z‖) :
    planeArea γ (F k) B = planeArea γ f B := by
  have hs : B ∩ points (outside (D k)) = B := inter_eq_left.2 fun z hz => mem_outside.2 (h z hz)
  have h1 := S03A4.area_local (outside_le (D k)) (outside_le (D k)) (N.goods k).lim N.good.lim (by
    rw [S03S2.rest_rest (outside_le _) le_top, S03S2.rest_rest (outside_le _) le_top]; exact N.agree k)
  have h2 := congrArg (fun m : Measure ℂ => m B) h1
  simp only [Measure.restrict_apply hB, hs] at h2
  exact h2

/-- **The areas of a Borel set converge.** -/
theorem Near.area_lim (N : Near γ f F D) {B : Set ℂ} (hB : MeasurableSet B) :
    Tendsto (fun k => planeArea γ (F k) B) atTop (𝓝 (planeArea γ f B)) := by
  have split : ∀ (m : Measure ℂ) k, m B ≤ m (B \ Metric.closedBall 0 (Real.exp (-D k))) + m (Metric.closedBall 0 (Real.exp (-D k))) := fun m k =>
    (measure_mono fun z hz => by
      by_cases h : z ∈ Metric.closedBall (0 : ℂ) (Real.exp (-D k))
      exacts [Or.inr h, Or.inl ⟨hz, h⟩]).trans (measure_union_le _ _)
  have off : ∀ k, planeArea γ (F k) (B \ Metric.closedBall 0 (Real.exp (-D k))) = planeArea γ f (B \ Metric.closedBall 0 (Real.exp (-D k))) := fun k =>
    N.area_off k (hB.diff measurableSet_closedBall) fun z hz => not_le.1 fun h => hz.2 (mem_closedBall_zero_iff.2 h)
  have up : ∀ k, planeArea γ (F k) B ≤ planeArea γ f B + planeArea γ (F k) (Metric.closedBall 0 (Real.exp (-D k))) := fun k => by
    refine (split _ k).trans ?_
    rw [off]
    exact add_le_add (measure_mono sdiff_subset) le_rfl
  have dn : ∀ k, planeArea γ f B - planeArea γ f (Metric.closedBall 0 (Real.exp (-D k))) ≤ planeArea γ (F k) B := fun k => by
    refine tsub_le_iff_right.2 ((split _ k).trans ?_)
    rw [← off]
    exact add_le_add (measure_mono sdiff_subset) le_rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_ dn up
  · have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := planeArea γ f B) (f := atTop)) N.small (Or.inr ENNReal.zero_ne_top)
    rwa [tsub_zero] at this
  · have := (tendsto_const_nhds (x := planeArea γ f B) (f := atTop)).add N.smalls
    rwa [add_zero] at this

/-- A Borel set which is null for all `F k` is null for `f`. -/
theorem Near.null (N : Near γ f F D) {B : Set ℂ} (hB : MeasurableSet B) (h : ∀ k, planeArea γ (F k) B = 0) : planeArea γ f B = 0 :=
  tendsto_nhds_unique (N.area_lim hB) (by simp only [h]; exact tendsto_const_nhds)

/-! ## Tests in a chart -/

/-- Two plane fields which are identical on `O` have the same test in a chart which carries the support into `O`. -/
theorem test_agree {O V : Window} {p q : PlaneField} (h : restrictField O p = restrictField O q) {η : ℂ → ℂ} (hη : Conf η V ⊤) (φ : Test V)
    (hm : MapsTo η (tsupport φ) (points O)) : chg γ V η p φ = chg γ V η q φ := by
  let W : Window := ⟨points V ∩ η ⁻¹' points O, hη.diff.continuousOn.isOpen_inter_preimage V.isOpen O.isOpen⟩
  have hW : W ≤ V := fun _ hz => hz.1
  let φ' : Test W := ⟨φ, φ.contDiff, φ.hasCompactSupport, fun z hz => ⟨φ.tsupport_subset hz, hm hz⟩⟩
  have e : asTest V φ' = φ := DFunLike.ext _ _ fun z => S03F1.asTest_apply hW φ' z
  have cW : Conf η W O := ⟨hη.diff.mono fun _ hz => hz.1, hη.inj.mono fun _ hz => hz.1, fun _ hz => hz.2⟩
  have key : ∀ p : PlaneField, chg γ V η p φ = chg γ W η (restrictField O p) φ' := fun p => by
    rw [S03S2.chg_rest γ cW le_top, ← S03S2.rest_chg γ hη hW, S03F1.restrict_eval hW, e]
  rw [key, key, h]

theorem chg_dil (T : ℝ) (h : HField) : chg γ hWin (mulChart (Real.exp T)) h = shift (S04L4.dil hWin T h) (Q γ * T) := by
  have hc := conf_mul_half (Real.exp_pos T)
  have hd : ∀ z, corr γ (mulChart (Real.exp T)) z = Q γ * T := fun z => by
    have : deriv (mulChart (Real.exp T)) z = Real.exp T := by
      show deriv (fun z : ℂ => ((Real.exp T : ℝ) : ℂ) * z) z = _
      simp
    unfold corr
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos T), Real.log_exp]
  rw [S03S2.chg_eq γ hc, show corr γ (mulChart (Real.exp T)) = fun _ => Q γ * T from funext hd]
  rfl

theorem tendsto_dl (h : HField) (φ : Test hWin) {u : ℕ → ℝ} (hs : 0 < s) (hu : Tendsto u atTop (𝓝 s)) :
    Tendsto (fun k => dl γ (u k) h φ) atTop (𝓝 (dl γ s h φ)) := by
  have e : ∀ x : ℝ, 0 < x → dl γ x h φ = S04L4.dil hWin (Real.log x) h φ + Q γ * Real.log x * ∫ z, φ z := fun x hx => by
    have h1 := chg_dil (γ := γ) (Real.log x) h
    rw [Real.exp_log hx] at h1
    show chg γ hWin (mulChart x) h φ = _
    rw [h1, S03F1.shift_eval]
  have hl : Tendsto (fun k => Real.log (u k)) atTop (𝓝 (Real.log s)) := (Real.continuousAt_log hs.ne').tendsto.comp hu
  rw [e s hs]
  refine Tendsto.congr' ?_ ((((S13W.continuous_dil h φ).tendsto _).comp hl).add ((hl.const_mul (Q γ)).mul_const (∫ z, φ z)))
  filter_upwards [hu.eventually (lt_mem_nhds hs)] with k hk using (e _ hk).symm

/-- **The tests in the chart converge**, for scales which converge. -/
theorem Near.pair_lim (N : Near γ f F D) {θ : ℂ → ℂ} (hθ : Conf θ hWin deletedPlane) (φ : Test hWin) {u : ℕ → ℝ} (hs : 0 < s)
    (hu : Tendsto u atTop (𝓝 s)) :
    Tendsto (fun k => dl γ (u k) (chg γ hWin θ (F k)) φ) atTop (𝓝 (dl γ s (chg γ hWin θ f) φ)) := by
  have ht : Conf θ hWin ⊤ := ⟨hθ.diff, hθ.inj, fun _ _ => trivial⟩
  refine (tendsto_dl (chg γ hWin θ f) φ hs hu).congr' ?_
  -- the supports stay in a compact set
  let K : Set ℂ := (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) '' (Icc (s / 2) (2 * s) ×ˢ tsupport φ)
  have hK : IsCompact K := (isCompact_Icc.prod φ.hasCompactSupport.isCompact).image (by fun_prop)
  have hKH : K ⊆ points hWin := by
    rintro _ ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩
    exact (conf_mul_half ((half_pos hs).trans_le hx.1)).maps (φ.tsupport_subset hz)
  have hc : ContinuousOn (fun z => ‖θ z‖) K := (hθ.diff.continuousOn.mono hKH).norm
  obtain ⟨m, hm, hmK⟩ : ∃ m : ℝ, 0 < m ∧ ∀ z ∈ K, m ≤ ‖θ z‖ := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun z hz => by rw [h] at hz; exact hz.elim⟩
    · obtain ⟨z₀, h1, h2⟩ := hK.exists_isMinOn h hc
      exact ⟨_, norm_pos_iff.2 (mem_deleted.1 (hθ.maps (hKH h1))), fun z hz => h2 hz⟩
  have hD : Tendsto (fun k => Real.exp (-D k)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp N.far)
  filter_upwards [hu.eventually (Icc_mem_nhds (half_lt_self hs) (show s < 2 * s by linarith)), hD.eventually (gt_mem_nhds hm)] with k h1 h2
  have h0 : 0 < u k := (half_pos hs).trans_le h1.1
  have c1 := conf_mul_half h0
  unfold dl
  rw [chg_comp γ ht c1, chg_comp γ ht c1]
  exact (test_agree (N.agree k) (ht.comp c1) φ fun z hz => mem_outside.2 (h2.trans_le (hmK _ ⟨(u k, z), ⟨h1, hz⟩, rfl⟩))).symm

end MoT.S09D2
