import IGBlueprint.S22
import IGBlueprint.Lib.N27_5ExitStep
import IGBlueprint.Lib.N27_5ExitFibre
import IGBlueprint.Lib.N27_5ExitTipLog
import IGBlueprint.Lib.N27_1Fields
import IGBlueprint.Lib.N27_1_ProperStage
import IGBlueprint.Lib.N27_1_StageLog
import IGBlueprint.Lib.N22_1ExitClock
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N22_1Posterior
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N25_6CurveRead
import IGBlueprint.Lib.N25_6SeparatedCuts
import IGBlueprint.Lib.N30_1PastGeometry
import IGBlueprint.Lib.N27_1History
import IGBlueprint.Lib.N27_1StopAgree

/-!
# Signals of node 27.5: exit light

At the marked clear visits of an exit record the tests succeed. The statement is reduced to
countably many rational data, is checked in the fibre over the ray at a rational cut, and is then
read off at every time by compactness.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib LQGMetric InteractingSLE.GFF N20_0 N22_1 N29_1

/-- Rational times decide the simplicity of the ray on a stretch and that the stretch misses the
earlier trace. -/
def exitClear (η : ℝ → ℂ) (c w : ℚ) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∀ p q : ℚ, (c : ℝ) + 1 / (n + 1) ≤ p → (p : ℝ) ≤ w →
    (q : ℝ) ≤ p - 1 / (n + 1) →
    1 / ((m : ℝ) + 1) ≤ ‖η p - η q‖ ∧ 1 / ((m : ℝ) + 1) ≤ ‖η p‖

theorem exit_clear_apart {η : ℝ → ℂ} (hη : Continuous η) {c w : ℚ} (h : exitClear η c w)
    {s t : ℝ} (hst : s < t) (hct : (c : ℝ) < t) (htw : t ≤ w) : η s ≠ η t ∧ η t ≠ 0 := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt
    (show 0 < min ((t - s) / 3) ((t - c) / 3) from
      lt_min (by linarith) (by linarith))
  have hn0 : (0 : ℝ) < 1 / (n + 1) := by positivity
  have h1 : (1 : ℝ) / (n + 1) < (t - s) / 3 := hn.trans_le (min_le_left _ _)
  have h2 : (1 : ℝ) / (n + 1) < (t - c) / 3 := hn.trans_le (min_le_right _ _)
  obtain ⟨m, hm⟩ := h n
  have hm0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  set ε : ℝ := 1 / ((m : ℝ) + 1) / 2 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨δt, hδt, hbt⟩ := Metric.continuous_iff.1 hη t ε hε0
  obtain ⟨δs, hδs, hbs⟩ := Metric.continuous_iff.1 hη s ε hε0
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn
    (show t - min δt (1 / (n + 1)) < t by
      have := lt_min hδt hn0
      linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
    (show s - min δs (1 / (n + 1)) < s + min δs (1 / (n + 1)) by
      have := lt_min hδs hn0
      linarith)
  have hp3 : t - 1 / (n + 1) < p := lt_of_le_of_lt (by
    have := min_le_right δt (1 / ((n : ℝ) + 1))
    linarith) hp1
  have hq3 : (q : ℝ) < s + 1 / (n + 1) := lt_of_lt_of_le hq2 (by
    have := min_le_right δs (1 / ((n : ℝ) + 1))
    linarith)
  have hpt : dist (p : ℝ) t < δt := by
    rw [Real.dist_eq, abs_lt]
    have := min_le_left δt (1 / ((n : ℝ) + 1))
    exact ⟨by linarith, by linarith⟩
  have hqs : dist (q : ℝ) s < δs := by
    rw [Real.dist_eq, abs_lt]
    have := min_le_left δs (1 / ((n : ℝ) + 1))
    exact ⟨by linarith, by linarith⟩
  obtain ⟨h3, h4⟩ := hm p q (by linarith) (by linarith) (by linarith)
  have hηp := hbt p hpt
  have hηq := hbs q hqs
  constructor
  · intro heq
    have h5 : dist (η p) (η q) < 1 / ((m : ℝ) + 1) := by
      have h6 := dist_triangle_right (η p) (η q) (η t)
      rw [← heq] at h6 hηp
      linarith
    rw [dist_eq_norm] at h5
    exact absurd h3 (not_le.2 h5)
  · intro heq
    rw [heq, dist_zero_right] at hηp
    linarith

theorem exit_clear_of_apart {η : ℝ → ℂ} (hη : Continuous η) (hbot : Tendsto η atBot (𝓝 0))
    {c w : ℚ} (hinj : InjOn η (Icc (c : ℝ) w))
    (hdis : Disjoint (η '' Ioc (c : ℝ) w) (insert 0 (η '' Iic (c : ℝ)))) : exitClear η c w := by
  intro n
  set δ : ℝ := 1 / (n + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hne0 : ∀ p ∈ Icc ((c : ℝ) + δ) w, η p ≠ 0 := by
    intro p hp h0
    exact hdis.ne_of_mem (mem_image_of_mem η ⟨by linarith [hp.1], hp.2⟩) (mem_insert 0 _) h0
  have hne : ∀ p ∈ Icc ((c : ℝ) + δ) w, ∀ q ≤ p - δ, η p ≠ η q := by
    intro p hp q hq h0
    rcases le_or_gt q (c : ℝ) with h | h
    · exact hdis.ne_of_mem (mem_image_of_mem η ⟨by linarith [hp.1], hp.2⟩)
        (mem_insert_of_mem 0 (mem_image_of_mem η h)) h0
    · have h1 := hinj ⟨by linarith [hp.1], hp.2⟩ ⟨h.le, by linarith [hp.2]⟩ h0
      linarith
  have hmin : ∃ ρ > 0, ∀ p ∈ Icc ((c : ℝ) + δ) w, ∀ q ≤ p - δ, ρ ≤ ‖η p - η q‖ ∧ ρ ≤ ‖η p‖ := by
    rcases (Icc ((c : ℝ) + δ) w).eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun p hp => by
        rw [h0] at hp
        exact absurd hp (notMem_empty p)⟩
    obtain ⟨p0, hp0, hp0min⟩ := isCompact_Icc.exists_isMinOn h0 hη.norm.continuousOn
    set ρ0 := ‖η p0‖ with hρ0def
    have hρ0 : 0 < ρ0 := norm_pos_iff.2 (hne0 p0 hp0)
    have hev : ∀ᶠ q in atBot, ‖η q‖ < ρ0 / 2 := by
      have := Metric.tendsto_nhds.1 hbot (ρ0 / 2) (by linarith)
      simpa only [dist_zero_right] using this
    obtain ⟨M, hM⟩ := eventually_atBot.1 hev
    set S : Set (ℝ × ℝ) := (Icc ((c : ℝ) + δ) w ×ˢ Icc M w) ∩ {z | z.2 ≤ z.1 - δ} with hS
    have hSc : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_snd (continuous_fst.sub continuous_const))
    have hfc : Continuous fun z : ℝ × ℝ => ‖η z.1 - η z.2‖ :=
      ((hη.comp continuous_fst).sub (hη.comp continuous_snd)).norm
    have hρ1 : ∃ ρ1 > 0, ∀ z ∈ S, ρ1 ≤ ‖η z.1 - η z.2‖ := by
      rcases S.eq_empty_or_nonempty with h1 | h1
      · exact ⟨1, one_pos, fun z hz => by
          rw [h1] at hz
          exact absurd hz (notMem_empty z)⟩
      obtain ⟨z0, hz0, hz0min⟩ := hSc.exists_isMinOn h1 hfc.continuousOn
      exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 (hne z0.1 hz0.1.1 z0.2 hz0.2)), fun z hz =>
        hz0min hz⟩
    obtain ⟨ρ1, hρ1, hρ1min⟩ := hρ1
    refine ⟨min (ρ0 / 2) ρ1, lt_min (by linarith) hρ1, fun p hp q hq => ?_⟩
    have hpn : ρ0 ≤ ‖η p‖ := hp0min hp
    refine ⟨?_, (min_le_left _ _).trans (by linarith)⟩
    rcases le_total q M with h | h
    · have h1 := hM q h
      have h2 := norm_sub_norm_le (η p) (η q)
      exact (min_le_left _ _).trans (by linarith)
    · refine (min_le_right _ _).trans (hρ1min (p, q) ⟨⟨hp, h, ?_⟩, hq⟩)
      linarith [hp.2]
  obtain ⟨ρ, hρ, hρmin⟩ := hmin
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hρ
  refine ⟨m, fun p q hp1 hp2 hq => ?_⟩
  obtain ⟨h1, h2⟩ := hρmin p ⟨hp1, hp2⟩ q hq
  exact ⟨hm.le.trans h1, hm.le.trans h2⟩

/-- A closed condition holding at the rational times of an interval holds on the interval. -/
theorem exit_of_rat {f : ℝ → ℂ} (hf : Continuous f) {C : Set ℂ} (hC : IsClosed C) {c w : ℚ}
    (hcw : (c : ℝ) < w) (h : ∀ p : ℚ, (c : ℝ) ≤ p → (p : ℝ) ≤ w → f p ∈ C) :
    ∀ t ∈ Icc (c : ℝ) w, f t ∈ C := by
  intro t ht
  have h1 : Ioo (c : ℝ) w ⊆ closure (Ioo (c : ℝ) w ∩ range (fun p : ℚ => (p : ℝ))) :=
    Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
  have h2 : Ioo (c : ℝ) w ∩ range (fun p : ℚ => (p : ℝ)) ⊆ f ⁻¹' C := by
    rintro _ ⟨hx, p, rfl⟩
    exact h p hx.1.le hx.2.le
  have h3 : closure (Ioo (c : ℝ) w) ⊆ f ⁻¹' C := by
    refine closure_minimal ?_ (hC.preimage hf)
    exact h1.trans (closure_minimal h2 (hC.preimage hf))
  rw [closure_Ioo hcw.ne] at h3
  exact h3 ht

/-- Two continuous logarithms of the same nonvanishing function which agree at the right end of an
interval agree at the left end. -/
theorem exit_log_agree {f g : ℝ → ℂ} {c s : ℝ} (hcs : c ≤ s) (hf : ContinuousOn f (Icc c s))
    (hg : ContinuousOn g (Icc c s)) (he : ∀ t ∈ Icc c s, Complex.exp (f t) = Complex.exp (g t))
    (hs : f s = g s) : f c = g c := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hint : ∀ t ∈ Icc c s, ∃ n : ℤ, f t - g t = n * (2 * π * Complex.I) := fun t ht => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (he t ht)
    exact ⟨n, by rw [hn]; ring⟩
  set θ : ℝ → ℝ := fun t => (f t - g t).im / (2 * π) with hθ
  have hθc : ContinuousOn θ (Icc c s) :=
    (Complex.continuous_im.comp_continuousOn (hf.sub hg)).div_const _
  have hθi : ∀ t ∈ Icc c s, ∀ n : ℤ, f t - g t = n * (2 * π * Complex.I) → θ t = n := by
    intro t _ n hn
    simp only [hθ, hn]
    have : ((n : ℂ) * (2 * π * Complex.I)).im = n * (2 * π) := by simp
    rw [this, mul_div_assoc, div_self h2π.ne', mul_one]
  have hθs : θ s = 0 := by simp [hθ, hs]
  obtain ⟨n, hn⟩ := hint c ⟨le_rfl, hcs⟩
  have hθcn := hθi c ⟨le_rfl, hcs⟩ n hn
  have hn0 : n = 0 := by
    by_contra h0
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have h3 : ∃ t ∈ Icc c s, θ t = θ c / |(n : ℝ)| / 2 := by
      have h4 : θ c / |(n : ℝ)| / 2 ∈ uIcc (θ c) (θ s) := by
        rw [hθs, hθcn]
        rcases le_total 0 (n : ℝ) with h | h
        · rw [abs_of_nonneg h] at h1 ⊢
          rw [uIcc_of_ge h, div_self (by linarith : (n : ℝ) ≠ 0)]
          exact ⟨by norm_num, by linarith⟩
        · rw [abs_of_nonpos h] at h1 ⊢
          rw [uIcc_of_le h, div_neg, div_self (by linarith : (n : ℝ) ≠ 0)]
          exact ⟨by linarith, by norm_num⟩
      have h5 := intermediate_value_uIcc (f := θ) (a := c) (b := s) (by rwa [uIcc_of_le hcs])
      rw [uIcc_of_le hcs] at h5
      exact h5 h4
    obtain ⟨t, ht, htv⟩ := h3
    obtain ⟨m, hm⟩ := hint t ht
    rw [hθi t ht m hm, hθcn] at htv
    have h6 : |(m : ℝ)| = 1 / 2 := by
      rw [htv, abs_div, abs_div, abs_abs, div_self (by linarith : |(n : ℝ)| ≠ 0),
        abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have h7 : (2 : ℤ) * |m| = 1 := by
      have : (2 : ℝ) * |(m : ℝ)| = 1 := by rw [h6]; norm_num
      exact_mod_cast this
    omega
  rw [hn0, Int.cast_zero, zero_mul] at hn
  exact sub_eq_zero.1 hn

/-- The measurable recorded condition: the tests succeed on the arc of the target field. -/
theorem exit_measurableSet_areaHit {k : ℝ} {R : Test} (hr : Sites k R) {D : Window}
    (hD : Disk D) : MeasurableSet {y : Fld D × Curve | AreaHit R y.1 y.2} := by
  have h1 : MeasurableSet {z : (Fld D × Curve) × ℂ | z.2 ∈ points D ∧ R D z.1.1 z.2 z.1.2} := by
    refine MeasurableSet.inter (s₁ := {z : (Fld D × Curve) × ℂ | z.2 ∈ points D})
      (measurable_snd D.2.measurableSet) ?_
    have hm : Measurable fun z : (Fld D × Curve) × ℂ => (z.1.1, z.2, z.1.2) :=
      (measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact hm (hr.1 D hD)
  have h2 := measurable_measure_prodMk_left (ν := (volume : Measure ℂ)) h1
  exact measurableSet_lt measurable_const h2

theorem exit_measurable_target (p : Seed) (l : Sheet) {D U : Window} (j : ℤ)
    (hΔU : ∀ w ∈ points D, w - l.z ∈ points U) :
    Measurable (fun h : Fld U => exitTarget p l D j h) := by
  have h1 : Measurable (moveField (U := U) D (-l.z) 0) :=
    N25_1.measurable_moveField _ _ fun w hw => by
      change w + -l.z ∈ points U
      rw [← sub_eq_add_neg]
      exact hΔU w hw
  have : MeasurableAdd₂ (Fld D) := N25_2.measurableAdd₂_fld
  unfold exitTarget shift
  exact (h1.add_const _).add_const _

/-- **Exit light.** -/
theorem exitLight {k : ℝ} {R : Test} (hk : flowing k) (hr : Sites k R) (ht : Travel k R)
    (ho : OpenLight k R) (hi : InteriorTests k) : ExitLight k R := by
  intro p U V μ hp hpk hU hV l D hD hDV hover hz
  have h22 : N27_1.H22 := fun p U m hp hU => IGBlueprint.n22_1 p U m hp hU
  have hspec := N27_1.exitJoint_spec h22 hp hU hV
  have hμ : Harmonic (points U) μ := hU.2.2.2.2
  have hμc : ContinuousOn μ (points U) := fun w hw => (hμ w hw).1.continuousAt.continuousWithinAt
  have hμl : LocallyIntegrableOn μ (points U) := hμc.locallyIntegrableOn U.2.measurableSet
  have hfield := N27_1.exitJoint_field h22 hp hU hV hμl
  set J := exitJoint p μ V U with hJ
  have hUadm : ZBAdmissible U := hU.1.2
  have : IsProbabilityMeasure J := by
    have h2 : IsProbabilityMeasure (J.map Prod.snd) := by
      rw [hfield]
      exact N25_2.isProbabilityMeasure_gffLaw hUadm hμl
    exact Measure.isProbabilityMeasure_of_map measurable_snd.aemeasurable
  have hVU : V ≤ U := fun w hw => hV.2.2.2 (subset_closure hw)
  have hDne : D ≠ ⊤ := by
    intro h
    have h1 : l.z ∈ points D := by rw [h]; trivial
    exact hz (subset_closure h1)
  have hΔV : ∀ w ∈ points D, w - l.z ∈ points V := fun w hw => by
    refine hDV.2 (subset_closure ?_)
    unfold around
    rw [if_neg hDne]
    change w - l.z ∈ interior {v : ℂ | v + l.z ∈ points D}
    have hopen : IsOpen {v : ℂ | v + l.z ∈ points D} :=
      D.2.preimage (continuous_id.add continuous_const)
    rw [hopen.interior_eq]
    change w - l.z + l.z ∈ points D
    rw [sub_add_cancel]
    exact hw
  have hΔU : ∀ w ∈ points D, w - l.z ∈ points U := fun w hw => hVU (hΔV w hw)
  -- the arc and the recorded condition
  set arc : ℚ × ℚ → ExitPair U → Curve := fun q x =>
    Curve.ofFun fun t => pt (x.1.η (q.1 + ((q.2 : ℝ) - q.1) * t) + l.z) with harc
  have hpc : ∀ᵐ x ∂J, x.1 ∈ planeCont := N22_1.exit_continuous hspec
  have : BorelSpace Sph := ⟨rfl⟩
  have harcm (q : ℚ × ℚ) : AEMeasurable (arc q) J := by
    refine N25_6.aemeasurable_curve_ofFun ?_ fun u => ?_
    · filter_upwards [hpc] with x hx
      exact OnePoint.continuous_coe.comp
        ((hx.1.2.comp (by fun_prop)).add continuous_const)
    · refine Measurable.aemeasurable ?_
      have h1 : Measurable fun x : ExitPair U => x.1.η (q.1 + ((q.2 : ℝ) - q.1) * u) :=
        (measurable_pi_apply _).comp (N20_0.measurable_planeη.comp measurable_fst)
      exact OnePoint.continuous_coe.measurable.comp (h1.add_const _)
  set Good : ℤ → ℚ × ℚ → ExitPair U → Prop := fun j q x =>
    AreaHit R (exitTarget p l D j x.2) ((harcm q).mk (arc q) x) with hGood
  have hGoodm (j : ℤ) (q : ℚ × ℚ) : MeasurableSet {x | Good j q x} := by
    have h1 : Measurable fun x : ExitPair U => (exitTarget p l D j x.2, (harcm q).mk (arc q) x) :=
      ((exit_measurable_target p l j hΔU).comp measurable_snd).prodMk (harcm q).measurable_mk
    exact h1 (exit_measurableSet_areaHit hr hD)
  have harcae : ∀ᵐ x ∂J, ∀ q : ℚ × ℚ, (harcm q).mk (arc q) x = arc q x :=
    ae_all_iff.2 fun q => (harcm q).ae_eq_mk.symm
  -- the logarithm at the cut
  choose Mc hMcm hMc using fun c : ℚ => exit_measurable_tipLog (c : ℝ)
  set lg : ℂ → ℂ := (points D).piecewise l.log 0 with hlg
  have hlgm : Measurable lg :=
    hover.1.continuousOn.measurable_piecewise continuousOn_const D.2.measurableSet
  -- the countable data
  set cond : ℤ → ℚ → ℚ → ℚ × ℚ × ℚ → ExitPair U → Prop := fun j c w z x =>
    (w : ℝ) < (planeContinuous x.1).exitTime V ∧ exitClear x.1.η c w ∧
      (∀ p : ℚ, (c : ℝ) ≤ p → (p : ℝ) ≤ w → x.1.η p + l.z ∈ closedBall (⟨z.1, z.2.1⟩ : ℂ) z.2.2) ∧
      lg (x.1.η c + l.z) = deck j (Mc c x.1) with hcond
  have hηm (t : ℝ) : Measurable fun x : ExitPair U => x.1.η t :=
    (measurable_pi_apply t).comp (N20_0.measurable_planeη.comp measurable_fst)
  have hcondm (j : ℤ) (c w : ℚ) (z : ℚ × ℚ × ℚ) : MeasurableSet {x | cond j c w z x} := by
    have h1 : MeasurableSet {x : ExitPair U | (w : ℝ) < (planeContinuous x.1).exitTime V} :=
      measurableSet_lt measurable_const
        ((measurable_exitTime_version V).comp measurable_fst)
    have h2 : MeasurableSet {x : ExitPair U | exitClear x.1.η c w} := by
      simp only [exitClear, setOf_forall, setOf_exists]
      refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
        MeasurableSet.iInter fun p => MeasurableSet.iInter fun q =>
        MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
      exact (measurableSet_le measurable_const ((hηm p).sub (hηm q)).norm).inter
        (measurableSet_le measurable_const (hηm p).norm)
    have h3 : MeasurableSet {x : ExitPair U | ∀ p : ℚ, (c : ℝ) ≤ p → (p : ℝ) ≤ w →
        x.1.η p + l.z ∈ closedBall (⟨z.1, z.2.1⟩ : ℂ) z.2.2} := by
      simp only [setOf_forall]
      refine MeasurableSet.iInter fun p => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ => ?_
      exact ((hηm p).add_const _) measurableSet_closedBall
    have h4 : MeasurableSet {x : ExitPair U | lg (x.1.η c + l.z) = deck j (Mc c x.1)} := by
      refine measurableSet_eq_fun (hlgm.comp ((hηm c).add_const _)) ?_
      unfold deck
      exact ((hMcm c).comp measurable_fst).add_const _
    exact h1.inter (h2.inter (h3.inter h4))
  set Pc : ℚ → ExitPair U → Prop := fun c x =>
    ∀ (j : ℤ) (u u' v' w : ℚ) (z : ℚ × ℚ × ℚ),
      c < u → u < u' → u' < v' → v' < w →
      closedBall (⟨z.1, z.2.1⟩ : ℂ) z.2.2 ⊆ points D →
      cond j c w z x →
      ∃ F : Finset (ℚ × ℚ), (Icc (u' : ℝ) v' ⊆ ⋃ q ∈ F, Ioo (q.1 : ℝ) q.2) ∧
        ∀ q ∈ F, u ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ w ∧ Good j q x with hPc
  have hPcm (c : ℚ) : MeasurableSet {x | Pc c x} := by
    simp only [hPc, setOf_forall]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun u =>
      MeasurableSet.iInter fun u' => MeasurableSet.iInter fun v' =>
      MeasurableSet.iInter fun w => MeasurableSet.iInter fun z =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
    have h1 : {x : ExitPair U | cond j c w z x →
        ∃ F : Finset (ℚ × ℚ), (Icc (u' : ℝ) v' ⊆ ⋃ q ∈ F, Ioo (q.1 : ℝ) q.2) ∧
          ∀ q ∈ F, u ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ w ∧ Good j q x} =
        {x | cond j c w z x}ᶜ ∪ ⋃ F : Finset (ℚ × ℚ),
          ⋃ _ : (Icc (u' : ℝ) v' ⊆ ⋃ q ∈ F, Ioo (q.1 : ℝ) q.2) ∧
            (∀ q ∈ F, u ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ w),
          ⋂ q ∈ F, {x | Good j q x} := by
      ext x
      simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_iUnion, mem_iInter, exists_prop]
      constructor
      · intro h
        by_cases hc : cond j c w z x
        · obtain ⟨F, hF, hq⟩ := h hc
          exact Or.inr ⟨F, ⟨hF, fun q hqF => ⟨(hq q hqF).1, (hq q hqF).2.1, (hq q hqF).2.2.1⟩⟩,
            fun q hqF => (hq q hqF).2.2.2⟩
        · exact Or.inl hc
      · rintro (h | ⟨F, ⟨hF, hq⟩, hg⟩) hc
        · exact absurd hc h
        · exact ⟨F, hF, fun q hqF =>
            ⟨(hq q hqF).1, (hq q hqF).2.1, (hq q hqF).2.2, hg q hqF⟩⟩
    rw [h1]
    exact (hcondm j c w z).compl.union (MeasurableSet.iUnion fun F => MeasurableSet.iUnion fun _ =>
      MeasurableSet.biInter F.countable_toSet fun q _ => hGoodm j q)
  -- the almost sure facts
  have hstage := N27_1.ProperStage hp (hpk ▸ hk.2) hU hV
  have hsep := N25_6.proper_rational_separated p hp hU hV
  have hstop : ∀ᵐ x ∂J, x.1.stoppedAt V ∧ x.1.admissibleTo (x.1.exitTime V) :=
    hspec.2.1.mono fun x hx => ⟨hx.1, hx.2.1⟩
  have hloc : ∀ᵐ x ∂J, ∀ (j : ℤ) (qa qb : ℚ × ℚ × ℚ), 0 < qa.2.2 →
      insideCompactly (exitBall qa) (exitBall qb) → insideCompactly (exitBall qb) D →
      ∀ K : Curve, K.Simple → K.Nontrivial → K.trace ⊆ onSphere (exitBall qa) →
        AreaHit R (restrictField (exitBall qa) (exitTarget p l D j x.2)) K →
        ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → AreaHit R (exitTarget p l D j x.2) (K.part u v) := by
    have h1 := exit_local ht hVU hUadm hμ p hD hDV hover hz
    rw [← hfield] at h1
    exact ae_of_ae_map measurable_snd.aemeasurable h1
  set Q : ExitPair U → Prop := fun x =>
    (x.1 ∈ planeCont ∧ x.1.stoppedAt V ∧ x.1.admissibleTo (x.1.exitTime V)) ∧ N27_1.logStage V x.1 ∧
    (∀ s : ℚ, (s : ℝ) ≤ x.1.exitTime V → x.1.X s ∈ Ioo 0 (2 * π)) ∧
    (∀ q, (harcm q).mk (arc q) x = arc q x) ∧
    (∀ (j : ℤ) (qa qb : ℚ × ℚ × ℚ), 0 < qa.2.2 →
      insideCompactly (exitBall qa) (exitBall qb) → insideCompactly (exitBall qb) D →
      ∀ K : Curve, K.Simple → K.Nontrivial → K.trace ⊆ onSphere (exitBall qa) →
        AreaHit R (restrictField (exitBall qa) (exitTarget p l D j x.2)) K →
        ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → AreaHit R (exitTarget p l D j x.2) (K.part u v))
    with hQdef
  have hQ : ∀ᵐ x ∂J, Q x := by
    filter_upwards [hpc, hstop, hstage, hsep, harcae, hloc] with x h1 h2 h3 h4 h5 h6
    exact ⟨⟨h1, h2.1, h2.2⟩, h3, h4, h5, h6⟩
  have hPcae (c : ℚ) : ∀ᵐ x ∂J, Pc c x := by
    have hGeom : ∀ᵐ e ∂J.map Prod.fst, e ∈ planeCont ∧ e.stoppedAt V :=
      N25_6.ae_ray_of_pair hpc (hpc.and (hstop.mono fun _ h => h.1))
    have hτ : exitStop V J (fun e => min (c : ℝ) (e.exitTime V)) :=
      ⟨N22_1.exit_clock_recordStop hGeom c, ae_of_all _ fun _ => min_le_right _ _⟩
    have hcond := hi.2 U V μ hU hV p hp hpk _ hτ
    rw [ae_iff]
    refine exit_fibre_null (τ := fun e => min (c : ℝ) (e.exitTime V)) hpc hcond (Q := Q) hQ
      (hPcm c).compl ?_
    intro y L hL hR hae
    obtain ⟨y1, e⟩ := y
    rw [measure_eq_zero_iff_ae_notMem]
    simp only [mem_compl_iff, mem_setOf_eq, not_not]
    by_cases hy : y1 = c
    swap
    · filter_upwards [hae] with x hx j u u' v' w z h1 h2 h3 h4 _ hcnd
      exfalso
      have h5 : min (c : ℝ) (x.1.exitTime V) = y1 := congrArg Prod.fst hx.2
      have hT : x.1.exitTime V < c := by
        rcases lt_or_ge (x.1.exitTime V) c with h | h
        · exact h
        · rw [min_eq_left h] at h5
          exact absurd h5.symm hy
      have hw := hcnd.1
      rw [N27_1.planeContinuous_eq_of_mem hx.1.1.1] at hw
      have : (c : ℝ) < w := by exact_mod_cast h1.trans (h2.trans (h3.trans h4))
      linarith
    subst hy
    have hGood : ∀ᵐ x ∂L, x.1 ∈ planeCont ∧ x.1.stoppedAt V ∧ (c : ℝ) ≤ x.1.exitTime V ∧
        x.1.admissibleTo (x.1.exitTime V) ∧ x.1.absolute c = e := by
      filter_upwards [hae] with x hx
      have h1 : min (c : ℝ) (x.1.exitTime V) = c := congrArg Prod.fst hx.2
      have h3 : x.1.absolute (min (c : ℝ) (x.1.exitTime V)) = e := congrArg Prod.snd hx.2
      rw [h1] at h3
      exact ⟨hx.1.1.1, hx.1.1.2.1, min_eq_left_iff.1 h1, hx.1.1.2.2, h3⟩
    obtain ⟨x0, hx0, hx0'⟩ := (hGood.and hae).exists
    obtain ⟨-, -, hcT, hadm0, habs0⟩ := hx0
    have he : reciprocalDisk (e.trace c) c (e.inv c) := by
      have h := (hadm0.1.2.2.2 c hcT).2.1.1
      rw [← habs0, N27_1.StopAgree.inv_absolute (e := x0.1) le_rfl,
        N27_1.StopAgree.trace_absolute (e := x0.1) le_rfl]
      exact h
    have hX : e.X c ∈ Ioo 0 fullTurn := by
      have h : e.X c = x0.1.X c := by
        rw [← habs0]
        change x0.1.X (min (c : ℝ) c) = _
        rw [min_self]
      rw [h]
      exact hx0'.1.2.2.1 c hcT
    have htest := fun (o : Opening) (N : Nest) h1 h2 h3 h4 => hR o N h1 h2 h3 h4
    have hshine := exit_fibre_shines ho hpk hVU he hGood htest
    have htravel := exit_fibre_travel hk.1 ht hVU he hGood htest l.z
    filter_upwards [hae, hGood, hshine, htravel] with x hx hg hsh htr
    intro j u u' v' w z h1 h2 h3 h4 hball hcnd
    obtain ⟨hwT, hclear, hstay, hmark⟩ := hcnd
    obtain ⟨⟨⟨hxc, hxstop, hxadm⟩, hxlog, -, hxarc, hxloc⟩, -⟩ := hx
    obtain ⟨-, -, hcT, -, habs⟩ := hg
    rw [N27_1.planeContinuous_eq_of_mem hxc] at hwT
    have hcu : (c : ℝ) < u := by exact_mod_cast h1
    have huu : (u : ℝ) < u' := by exact_mod_cast h2
    have huv : (u' : ℝ) < v' := by exact_mod_cast h3
    have hvw : (v' : ℝ) < w := by exact_mod_cast h4
    have hcw : (c : ℝ) < w := by linarith
    have happ {s t : ℝ} (hst : s < t) (hct : (c : ℝ) < t) (htw : t ≤ w) :=
      exit_clear_apart hxc.1.2 hclear hst hct htw
    have hinj : InjOn x.1.η (Icc (c : ℝ) w) := by
      intro a ha b hb hab
      rcases lt_trichotomy a b with h | h | h
      · exact absurd hab (happ h (ha.1.trans_lt h) hb.2).1
      · exact h
      · exact absurd hab.symm (happ h (hb.1.trans_lt h) ha.2).1
    have hdis : Disjoint (x.1.η '' Ioc (c : ℝ) w) (x.1.trace c) := by
      rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ (h0 | ⟨s, hs, hst⟩)
      · exact (happ ht.1 ht.1 ht.2).2 h0
      · exact (happ (lt_of_le_of_lt hs ht.1) ht.1 ht.2).1 hst
    have htip : ∀ t ≤ x.1.exitTime V, Complex.exp (x.1.tipLog t) = x.1.η t :=
      (N27_1.StageLog hV hxlog).2.2.1
    have hstayI : ∀ t ∈ Icc (c : ℝ) w,
        x.1.η t + l.z ∈ closedBall (⟨z.1, z.2.1⟩ : ℂ) z.2.2 :=
      exit_of_rat (hxc.1.2.add continuous_const) isClosed_closedBall hcw hstay
    have hΔ : ∀ t ∈ Icc (c : ℝ) w, x.1.η t + l.z ∈ points D := fun t ht => hball (hstayI t ht)
    have hηc : e.η c = x.1.η c := by
      rw [← habs]
      change x.1.η (min (c : ℝ) c) = _
      rw [min_self]
    have hmark' : l.log (e.η c + l.z) = deck j (e.tipLog c) := by
      have h5 : e.tipLog c = x.1.tipLog c := by
        rw [← habs]
        exact N29_1.tipLog_absolute le_rfl
      have h6 : Mc c x.1 = x.1.tipLog c := by
        refine hMc c x.1 (N30_1PastGeometry.geometricTo_mono hxadm.1 hcT) ?_
        rw [← htip c hcT]
        exact Complex.exp_ne_zero _
      rw [hηc, h5, ← h6, ← hmark]
      exact (piecewise_eq_of_mem _ _ _ (hΔ c ⟨le_rfl, hcw.le⟩)).symm
    have harcs : ∀ s ∈ Icc (u' : ℝ) v',
        s ∈ ⋃ q ∈ {q : ℚ × ℚ | u ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ w ∧ Good j q x},
          Ioo (q.1 : ℝ) q.2 := by
      intro s hs
      obtain ⟨a, b, ha1, _, ha3, ha4, ha5, hhit⟩ :=
        exit_step (k := k) (R := R) hp hpk hVU hover hΔU (e := e) (c := c) (w := w) (x := x)
          hxc hxstop hxadm hcw hwT habs he hX hinj hdis htip hΔ (j := j) hmark' hsh htr (hxloc j)
          (s := s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (m := u) (by linarith [hs.1])
      refine mem_iUnion₂.2 ⟨(a, b), ⟨?_, ?_, ?_, ?_⟩, ha3, ha4⟩
      · exact_mod_cast ha1.le
      · exact_mod_cast ha3.trans ha4
      · exact_mod_cast ha5.le
      · change AreaHit R _ ((harcm (a, b)).mk (arc (a, b)) x)
        rw [hxarc (a, b)]
        exact hhit
    obtain ⟨S, hS, hSf, hcover⟩ := (isCompact_Icc (a := (u' : ℝ)) (b := v')).elim_finite_subcover_image
      (b := {q : ℚ × ℚ | u ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ w ∧ Good j q x})
      (c := fun q => Ioo (q.1 : ℝ) q.2) (fun _ _ => isOpen_Ioo) harcs
    refine ⟨hSf.toFinset, ?_, fun q hq => hS (hSf.mem_toFinset.1 hq)⟩
    intro s hs
    obtain ⟨q, hq, hsq⟩ := mem_iUnion₂.1 (hcover hs)
    exact mem_iUnion₂.2 ⟨q, hSf.mem_toFinset.2 hq, hsq⟩
  -- reading the data at a given time
  filter_upwards [hQ, ae_all_iff.2 hPcae] with x hx hP j s hclear hvs hmark
  obtain ⟨⟨hxc, hxstop, hxadm⟩, hxlog, -, hxarc, -⟩ := hx
  obtain ⟨a0, b0, ha0, hb0, hbT, hinj0, hdis0⟩ := hclear
  obtain ⟨z, hz0, hzs, hz3⟩ := exit_three_balls D.2 hvs
  set z' : ℚ × ℚ × ℚ := (z.1, z.2.1, 3 * z.2.2) with hz'
  have hsB : x.1.η s + l.z ∈ ball (⟨z.1, z.2.1⟩ : ℂ) (3 * z.2.2 : ℚ) := by
    refine ball_subset_ball ?_ hzs
    have : (0 : ℝ) < z.2.2 := by exact_mod_cast hz0
    push_cast
    linarith
  have hball : closedBall (⟨z'.1, z'.2.1⟩ : ℂ) z'.2.2 ⊆ points D := by
    have h : ((3 * z.2.2 : ℚ) : ℝ) = 3 * (z.2.2 : ℝ) := by push_cast; ring
    change closedBall (⟨z.1, z.2.1⟩ : ℂ) ((3 * z.2.2 : ℚ) : ℝ) ⊆ points D
    rw [h]
    exact hz3
  have hvc : Continuous fun t => x.1.η t + l.z := hxc.1.2.add continuous_const
  obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_iff.1 (isOpen_ball.preimage hvc) s hsB
  have hL : max a0 (s - δ) < s := max_lt ha0 (by linarith)
  have hRr : s < min b0 (s + δ) := lt_min hb0 (by linarith)
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn hL
  obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn hc2
  obtain ⟨u', hu'1, hu'2⟩ := exists_rat_btwn hu2
  obtain ⟨v', hv1, hv2⟩ := exists_rat_btwn hRr
  obtain ⟨w, hw1, hw2⟩ := exists_rat_btwn hv2
  have hac : a0 < c := (le_max_left _ _).trans_lt hc1
  have hδc : s - δ < c := (le_max_right _ _).trans_lt hc1
  have hwb : (w : ℝ) < b0 := hw2.trans_le (min_le_left _ _)
  have hwδ : (w : ℝ) < s + δ := hw2.trans_le (min_le_right _ _)
  have hcw : (c : ℝ) < w := by linarith
  have hcT : (c : ℝ) ≤ x.1.exitTime V := by linarith
  have hsT : s ≤ x.1.exitTime V := by linarith
  have hinj : InjOn x.1.η (Icc (c : ℝ) w) := hinj0.mono (Icc_subset_Icc hac.le hwb.le)
  have hdis : Disjoint (x.1.η '' Ioc (c : ℝ) w) (insert 0 (x.1.η '' Iic (c : ℝ))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ h0
    have htm : x.1.η t ∈ x.1.η '' Ioc a0 b0 :=
      ⟨t, ⟨hac.trans ht.1, ht.2.trans hwb.le⟩, rfl⟩
    rcases h0 with h0 | ⟨r, hr, hrt⟩
    · exact Set.disjoint_left.1 hdis0 htm (Or.inl h0)
    · rcases le_or_gt r a0 with h | h
      · exact Set.disjoint_left.1 hdis0 htm (Or.inr ⟨r, h, hrt⟩)
      · have hrc : r ≤ c := hr
        have h5 := hinj0 ⟨h.le, by linarith⟩ ⟨(hac.trans ht.1).le, ht.2.trans hwb.le⟩ hrt
        linarith [ht.1]
  have hclear : exitClear x.1.η c w := exit_clear_of_apart hxc.1.2 hxadm.1.1 hinj hdis
  have hstay : ∀ t ∈ Icc (c : ℝ) w,
      x.1.η t + l.z ∈ ball (⟨z.1, z.2.1⟩ : ℂ) (3 * z.2.2 : ℚ) := fun t ht => by
    refine hδB ?_
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hD' : ∀ t ∈ Icc (c : ℝ) w, x.1.η t + l.z ∈ points D := fun t ht =>
    hball (ball_subset_closedBall (hstay t ht))
  have htip : ∀ t ≤ x.1.exitTime V, Complex.exp (x.1.tipLog t) = x.1.η t :=
    (N27_1.StageLog hV hxlog).2.2.1
  have htipc : ContinuousOn x.1.tipLog (Iic (x.1.exitTime V)) := (N27_1.StageLog hV hxlog).1
  have hsub : Icc (c : ℝ) s ⊆ Icc (c : ℝ) w := Icc_subset_Icc le_rfl (by linarith)
  have hmarkc : l.log (x.1.η c + l.z) = deck j (x.1.tipLog c) := by
    refine exit_log_agree (f := fun t => l.log (x.1.η t + l.z))
      (g := fun t => deck j (x.1.tipLog t)) hc2.le ?_ ?_ ?_ hmark
    · exact hover.1.continuousOn.comp hvc.continuousOn fun t ht => hD' t (hsub ht)
    · unfold deck
      exact (htipc.mono fun t ht => ht.2.trans hsT).add continuousOn_const
    · intro t ht
      have h1 : Complex.exp ((fullTurn : ℂ) * j * Complex.I) = 1 :=
        Complex.exp_eq_one_iff.2 ⟨j, by unfold fullTurn; push_cast; ring⟩
      unfold deck
      rw [hover.2 _ (hD' t (hsub ht)), Complex.exp_add, h1, mul_one,
        htip t (ht.2.trans hsT)]
      ring
  have hcnd : cond j c w z' x := by
    refine ⟨?_, hclear, fun p hp1 hp2 => ball_subset_closedBall (hstay p ⟨hp1, hp2⟩), ?_⟩
    · rw [N27_1.planeContinuous_eq_of_mem hxc]
      linarith
    · have h6 : Mc c x.1 = x.1.tipLog c := by
        refine hMc c x.1 (N30_1PastGeometry.geometricTo_mono hxadm.1 hcT) ?_
        rw [← htip c hcT]
        exact Complex.exp_ne_zero _
      rw [h6, ← hmarkc]
      exact piecewise_eq_of_mem _ _ _ (hD' c ⟨le_rfl, hcw.le⟩)
  obtain ⟨F, hF, hFq⟩ := hP c j u u' v' w z' (by exact_mod_cast hu1) (by exact_mod_cast hu'1)
    (by exact_mod_cast hu'2.trans hv1) (by exact_mod_cast hw1) hball hcnd
  obtain ⟨q, hq, hsq⟩ := mem_iUnion₂.1 (hF ⟨hu'2.le, hv1.le⟩)
  obtain ⟨hq1, _, hq3, hgood⟩ := hFq q hq
  have hqu : (u : ℝ) ≤ q.1 := by exact_mod_cast hq1
  have hqw : (q.2 : ℝ) ≤ w := by exact_mod_cast hq3
  have hqI : Icc (q.1 : ℝ) q.2 ⊆ Icc (c : ℝ) w :=
    Icc_subset_Icc (by linarith) hqw
  refine ⟨q.1, q.2, hsq.1, hsq.2, by linarith, ?_⟩
  intro v
  refine ⟨fun t ht => hD' t (hqI ht), fun a ha b hb hab =>
    hinj (hqI ha) (hqI hb) (add_right_cancel hab), ?_⟩
  change AreaHit R (exitTarget p l D j x.2) ((harcm q).mk (arc q) x) at hgood
  rw [hxarc q] at hgood
  exact hgood

end IGBlueprint.Lib.N27_5
