import IGBlueprint.Lib.N36_3Ends
import IGBlueprint.Lib.StageLaw
import IGBlueprint.Lib.N14_2Ends
import IGBlueprint.Lib.N15_2
import IGBlueprint.Lib.N6_3Init
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.N61_1C
import IGBlueprint.Lib.N8_1StageAlign
import IGBlueprint.Lib.N20_1Forward
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N5_2W

/-! A branch of the bare tree does not come back to its starting point before it
disconnects its probe: up to that time it follows the chordal curve from `0`. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N36_3
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.RadGen IGBlueprint.Lib.RadSew
open IGBlueprint.Lib.ChartPath (GapOn kg)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-! ### The bare chordal curve -/

theorem chordal_bare_ends {K : ℝ} (hK : 0 < K) :
    ∀ᵐ c ∂chordal K .bare, c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace := by
  have hw : Word.bare.ordered := N4_6.ready_bare.1
  obtain ⟨e, X, hR', hXa, hlaw₀⟩ : IsStageLaw K .bare (stageLaw K .bare) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
  have hch := N6_3.chordal_eq_raw hK hw hR'
  have hlife : ∀ᵐ ω ∂e.law, (X ω).life = ⊤ := by
    refine N15_2.life_eq_top_of_neg ?_ ?_ hR'
    · have : IsEmpty (Fin Word.bare.left.length) := (inferInstance : IsEmpty (Fin 0))
      rw [Finset.univ_eq_empty, Finset.sum_empty]; norm_num
    · have : IsEmpty (Fin Word.bare.right.length) := (inferInstance : IsEmpty (Fin 0))
      rw [Finset.univ_eq_empty, Finset.sum_empty]; norm_num
  obtain ⟨hXm, -, hae⟩ := hR'
  have hmeas : Measurable fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    PathMeasurable.measurable_path'.comp hXm
  have hst := N4_3Start.ae_start hK hw (PathMeasurable.aemeasurable_path hK hw)
  rw [hch] at hst ⊢
  refine (ae_map_iff hmeas.aemeasurable N14_2.measurable_ends).2 ?_
  filter_upwards [hlife, hae, ae_of_ae_map hmeas.aemeasurable hst] with ω hl hfg h0
  have hgood := PathMeasurable.good_of_generated hfg.2
  have hraw : ∀ u, PathMeasurable.raw (X ω) u = (X ω).fromTime u := fun u => by
    rw [PathMeasurable.raw_apply, if_pos hgood]
  refine N14_2.raw_endpoints ?_ ?_ fun t ht => ?_
  · rw [N4_3Rep.start_ofRaw] at h0
    exact h0
  · rw [hraw]
    simp [Stage.fromTime, Stage.endPoint, hl]
  · rw [hraw]
    have h1 : (t : ℝ) < 1 := ht.2
    rw [Stage.fromTime, if_pos h1]
    exact OnePoint.coe_ne_infty _

theorem chordal_bare_dilate {K : ℝ} (hK : 0 < K) {a : ℝ} (ha : 0 < a) :
    (chordal K .bare).map (N14_2.dilate ha) = chordal K .bare := by
  have hw : Word.bare.ordered := N4_6.ready_bare.1
  set d : ℝ≥0 := a.toNNReal with hd
  have hda : (d : ℝ) = a := Real.coe_toNNReal _ ha.le
  have hd0 : 0 < d := Real.toNNReal_pos.2 ha
  set c : ℝ≥0 := d⁻¹ ^ 2 with hc
  have hc0 : c ≠ 0 := pow_ne_zero 2 (inv_ne_zero hd0.ne')
  have hmap : (stageLaw K .bare).map (N61_1.sdil c) = stageLaw K .bare := by
    rw [hc, N8_1StageAlign.map_sdil_inv_sq_stageLaw hK hw hd0]
    rfl
  have hsm : Measurable (N61_1.sdil c) := N61_1.measurable_sdil hc0
  have hsq : (Real.sqrt (c : ℝ))⁻¹ = a := by
    rw [hc]
    push_cast
    rw [Real.sqrt_sq (inv_nonneg.2 d.coe_nonneg), inv_inv, hda]
  have hp := PathMeasurable.aemeasurable_path hK hw
  obtain ⟨e, X, ⟨hXm, -, hae⟩, -, hlaw⟩ : IsStageLaw K .bare (stageLaw K .bare) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
  have hp1 : AEMeasurable Stage.path (e.law.map X) := by rwa [hlaw]
  have hp2 : AEMeasurable Stage.path ((e.law.map X).map (N61_1.sdil c)) := by
    rw [hlaw, hmap]; exact hp
  have e1 : chordal K .bare = e.law.map (Stage.path ∘ X) := by
    unfold chordal
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable hp1 hXm.aemeasurable]
  have e2 : chordal K .bare = e.law.map (Stage.path ∘ N61_1.sdil c ∘ X) := by
    have : chordal K .bare = ((e.law.map X).map (N61_1.sdil c)).map Stage.path := by
      unfold chordal; rw [hlaw, hmap]
    rw [this, Measure.map_map hsm hXm,
      AEMeasurable.map_map_of_aemeasurable (by rwa [Measure.map_map hsm hXm] at hp2)
        (hsm.comp hXm).aemeasurable]
  conv_lhs => rw [e1]
  rw [AEMeasurable.map_map_of_aemeasurable (N14_2.dilate ha).measurable.aemeasurable
    (hp1.comp_aemeasurable hXm.aemeasurable)]
  conv_rhs => rw [e2]
  refine Measure.map_congr (hae.mono fun ω hω => ?_)
  show (X ω).path.map (dilation a) = (N61_1.sdil c (X ω)).path
  rw [N61_1.path_sdil hc0 hω.2, hsq]

/-- The bare chordal curve does not return to its start. -/
theorem chordal_bare_origin {K : ℝ} (hK : 0 < K) :
    ∀ᵐ c ∂chordal K .bare,
      (c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace) ∧ pt 0 ∉ c.openTrace := by
  have hw : Word.bare.ordered := N4_6.ready_bare.1
  have : IsProbabilityMeasure (chordal K .bare) := StageLaw.isProbabilityMeasure_chordal hK hw
  have h := chordal_bare_ends hK
  exact h.and (N14_2.no_return h fun a ha => chordal_bare_dilate hK ha)

/-- A curve from `0` to `pole` with no interior visit to either, read at natural speed. -/
theorem exists_curve_path {c : Curve} (hc : c.start = pt 0 ∧ c.finish = pole ∧ pole ∉ c.openTrace)
    (h0 : pt 0 ∉ c.openTrace) :
    ∃ q : ℝ≥0 → Sph, Continuous q ∧ Tendsto q atTop (𝓝 pole) ∧
      (∀ s t : ℝ≥0, s < t → ∃ u ∈ Icc s t, q u ≠ q s) ∧ q 0 = pt 0 ∧
      (∀ s, 0 < s → q s ≠ pt 0) ∧ c = Curve.ofFun (squeeze q pole) := by
  set f : ℝ≥0 → unitInterval := fun s => ⟨(s : ℝ) / (1 + s),
    div_nonneg s.coe_nonneg (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩ with hf
  have hfc : Continuous f := by
    refine Continuous.subtype_mk (NNReal.continuous_coe.div
      (continuous_const.add NNReal.continuous_coe) fun s => ?_) _
    show (1 : ℝ) + (s : ℝ) ≠ 0
    exact ne_of_gt (add_pos_of_pos_of_nonneg one_pos s.coe_nonneg)
  have hr0 : c.rep 0 = pt 0 := by rw [← hc.1, Curve.start, ← N7_1C.rep_zero]
  have hr1 : c.rep 1 = pole := by rw [← hc.2.1, Curve.finish, ← N7_1C.rep_one]
  have hL : 0 < N1_1.Lc c := N5_2.clock_pos_of_ne c.rep (a := 0) (b := 1) (by
    rw [hr0, hr1]; exact OnePoint.coe_ne_infty _)
  have hf1 : Tendsto f atTop (𝓝 1) := by
    rw [tendsto_subtype_rng]
    change Tendsto (fun s : ℝ≥0 => (s : ℝ) / (1 + s)) atTop (𝓝 1)
    have h1 : Tendsto (fun s : ℝ≥0 => (1 + (s : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left _ 1 (NNReal.tendsto_coe_atTop.2 tendsto_id))
    have h2 := h1.const_sub 1
    rw [sub_zero] at h2
    refine h2.congr fun s => ?_
    have : (0 : ℝ) < 1 + s := by positivity
    field_simp
    ring
  have hfinv : ∀ (x : ℝ) (hx : x ∈ unitInterval), x < 1 →
      f (x / (1 - x)).toNNReal = ⟨x, hx⟩ := by
    intro x hx hx1
    have h1 : 0 < 1 - x := by linarith
    refine Subtype.ext ?_
    change ((x / (1 - x)).toNNReal : ℝ) / (1 + ((x / (1 - x)).toNNReal : ℝ)) = x
    rw [Real.coe_toNNReal _ (div_nonneg hx.1 h1.le)]
    field_simp
    ring
  refine ⟨fun s => c.rep (f s), c.rep.continuous.comp hfc, ?_, ?_, ?_, ?_, ?_⟩
  · have := (c.rep.continuous.tendsto 1).comp hf1
    rwa [hr1] at this
  · intro s t hst
    have hab : f s < f t := by
      change (s : ℝ) / (1 + s) < (t : ℝ) / (1 + t)
      have hst' : (s : ℝ) < t := NNReal.coe_lt_coe.2 hst
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    obtain ⟨x, h1, h2, h3⟩ := N1_1.rep_ne_on_interval c hL hab
    have hx1 : (x : ℝ) < 1 := by
      refine lt_of_le_of_lt (show (x : ℝ) ≤ (t : ℝ) / (1 + t) from h2) ?_
      rw [div_lt_one (by positivity)]; linarith
    refine ⟨((x : ℝ) / (1 - x)).toNNReal, ?_, ?_⟩
    · have hx0 : 0 < 1 - (x : ℝ) := by linarith
      have h4 : (s : ℝ) / (1 + s) ≤ x := h1
      have h5 : (x : ℝ) ≤ (t : ℝ) / (1 + t) := h2
      rw [div_le_iff₀ (by positivity)] at h4
      rw [le_div_iff₀ (by positivity)] at h5
      constructor
      · refine (Real.le_toNNReal_iff_coe_le (div_nonneg x.2.1 hx0.le)).2 ?_
        rw [le_div_iff₀ hx0]; nlinarith
      · refine Real.toNNReal_le_iff_le_coe.2 ?_
        rw [div_le_iff₀ hx0]; nlinarith
    · change c.rep (f ((x : ℝ) / (1 - x)).toNNReal) ≠ c.rep (f s)
      rwa [hfinv x x.2 hx1]
  · have : f 0 = 0 := Subtype.ext (by simp [hf])
    change c.rep (f 0) = pt 0
    rw [this, hr0]
  · intro s hs hq
    have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
    refine h0 ⟨(s : ℝ) / (1 + s), ⟨div_pos hs' (by positivity), ?_⟩, ?_⟩
    · rw [div_lt_one (by positivity)]; linarith
    · exact (N1_2.run_eq_rep c (f s)).trans hq
  · rw [N17_2Chart.ofFun_eq (p := c.rep), N17_2Chart.ofRaw_rep]
    intro u
    unfold squeeze
    split_ifs with h
    · change c.rep u = c.rep (f ((u : ℝ) / (1 - u)).toNNReal)
      rw [hfinv u u.2 h]
    · have : u = 1 := Subtype.ext (le_antisymm u.2.2 (not_lt.1 h))
      rw [this, hr1]

/-! ### The force point of a branch -/

/-- While the gap is open, the force point stays on the boundary of the domain and the tip
of the branch does not reach it. -/
theorem force_point {a : CircleWord} {j : a.Idx} {r : Radial} (hj : a.turns j = 0)
    (hg : GoodBranch a j r) (h1 : cis (r.W 0 + r.gap a j 0) = 1) (s : ℝ≥0)
    (hX : ∀ x : ℝ≥0, x ≤ s → r.gap a j x ∈ Ioo 0 (2 * π)) :
    r.tip s ≠ 1 ∧ (1 : ℂ) ∈ closure (radialDomain r.W s) := by
  set X := r.gap a j with hXd
  have eX : ∀ x, X x = r.V j.val x - r.W x := fun x => by
    simp [hXd, Radial.gap, CircleWord.offset, hj]
  have hXc : Continuous X := by rw [funext eX]; exact hg.V.sub hg.W
  have hshift : shiftW r.W 0 = r.W := funext fun x => by simp [shiftW]
  constructor
  swap
  · obtain ⟨ρ, hρ, hn⟩ := force_nbhd hj hg 0 s fun x _ h2 => hX x (by rwa [zero_add] at h2)
    rw [hshift, ← hXd, h1] at hn
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    set δ : ℝ := min (min ρ ε) 1 / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; have := lt_min (lt_min hρ hε) one_pos; linarith
    have hδ1 : δ < 1 := by rw [hδ]; have := min_le_right (min ρ ε) (1 : ℝ); linarith
    have hδρ : δ < ρ := by
      rw [hδ]
      have := (min_le_left (min ρ ε) (1 : ℝ)).trans (min_le_left ρ ε)
      linarith
    have hδε : δ < ε := by
      rw [hδ]
      have := (min_le_left (min ρ ε) (1 : ℝ)).trans (min_le_right ρ ε)
      linarith
    have hd : dist ((1 - δ : ℝ) : ℂ) 1 = δ := by
      rw [← ofReal_one, dist_eq_norm, ← ofReal_sub, norm_real, sub_sub_cancel_left, norm_neg,
        Real.norm_of_nonneg hδ0.le]
    refine ⟨((1 - δ : ℝ) : ℂ), hn _ ?_ (by rw [hd]; exact hδρ), by rw [dist_comm, hd]; exact hδε⟩
    rw [IGBlueprint.D, Metric.mem_ball, dist_zero_right, norm_real,
      Real.norm_of_nonneg (by linarith)]
    linarith
  intro htip
  set f : ℝ → ℝ := fun x => Real.cot (X x.toNNReal / 2) with hf
  set e : ℝ → ℂ := fun x => cis (r.W x.toNNReal + X x.toNNReal) with he
  have hmem : ∀ x ∈ Icc (0 : ℝ) s, X x.toNNReal ∈ Ioo 0 (2 * π) := fun x hx =>
    hX _ (Real.toNNReal_le_iff_le_coe.2 hx.2)
  have hfc : ContinuousOn f (Icc (0 : ℝ) s) := by
    intro x hx
    have h2 : Real.sin (X x.toNNReal / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by have := (hmem x hx).1; linarith)
        (by have := (hmem x hx).2; linarith)).ne'
    have h3 : ContinuousAt (fun y : ℝ => X y.toNNReal / 2) x :=
      ((hXc.comp continuous_real_toNNReal).div_const 2).continuousAt
    have h4 : ContinuousAt (fun y : ℝ => Real.cos (X y.toNNReal / 2) /
        Real.sin (X y.toNNReal / 2)) x :=
      ContinuousAt.div (Real.continuous_cos.continuousAt.comp h3)
        (Real.continuous_sin.continuousAt.comp h3) h2
    refine (h4.congr ?_).continuousWithinAt
    exact Eventually.of_forall fun y => (Real.cot_eq_cos_div_sin _).symm
  have hGap := hg.gap s
  have hsol : ∀ x ∈ Icc (0 : ℝ) s, r.W x.toNNReal + X x.toNNReal =
      (r.W 0 + X 0) + ∫ v in (0 : ℝ)..x, f v := by
    intro x hx
    have h2 := hGap.eq x hx
    simp only [kg, Real.toNNReal_zero, ← hXd] at h2
    simp only [hf]
    rw [h2]; ring
  have hder : ∀ x ∈ Icc (0 : ℝ) s,
      HasDerivWithinAt e (radField r.W x (e x)) (Icc (0 : ℝ) s) x := by
    intro x hx
    have : Fact (x ∈ Icc (0 : ℝ) s) := ⟨hx⟩
    have hI : HasDerivWithinAt (fun u => ∫ v in (0 : ℝ)..u, f v) (f x) (Icc (0 : ℝ) s) x :=
      intervalIntegral.integral_hasDerivWithinAt_right
        (ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hx.1]; exact hfc.mono (Icc_subset_Icc le_rfl hx.2)))
        (hfc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hfc x hx)
    have hY : HasDerivWithinAt (fun u => r.W u.toNNReal + X u.toNNReal) (f x)
        (Icc (0 : ℝ) s) x :=
      (hI.const_add (r.W 0 + X 0)).congr hsol (hsol x hx)
    have hc := (hY.ofReal_comp.mul_const I).cexp
    have hne : cis (X x.toNNReal) ≠ 1 := cis_ne_one (hmem x hx)
    have h5 : radField r.W x (e x) =
        exp (((r.W x.toNNReal + X x.toNNReal : ℝ) : ℂ) * I) * ((f x : ℂ) * I) := by
      have h6 : e x * cis (-r.W x.toNNReal) = cis (X x.toNNReal) := by
        rw [he]
        change cis _ * cis _ = _
        rw [← cis_add]
        congr 1; ring
      rw [radField, h6, radQ, radQ_cis hne]
      change cis (r.W x.toNNReal + X x.toNNReal) * _ = cis (r.W x.toNNReal + X x.toNNReal) * _
      rw [mul_comm I]
    rw [h5]
    exact hc
  have hec : ContinuousOn (fun x => ‖1 - cis (X x.toNNReal)‖) (Icc (0 : ℝ) s) := by
    refine (continuous_const.sub ?_).norm.continuousOn
    unfold cis
    exact continuous_exp.comp ((continuous_ofReal.comp
      (hXc.comp continuous_real_toNNReal)).mul continuous_const)
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 s.coe_nonneg) hec
  have hκ : 0 < ‖1 - cis (X x0.toNNReal)‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 (cis_ne_one (hmem x0 hx0)).symm)
  have hsep : ∀ x ∈ Icc (0 : ℝ) s, ‖1 - cis (X x0.toNNReal)‖ ≤
      ‖1 - e x * cis (-r.W x.toNNReal)‖ := by
    intro x hx
    have h6 : e x * cis (-r.W x.toNNReal) = cis (X x.toNNReal) := by
      rw [he]
      change cis _ * cis _ = _
      rw [← cis_add]
      congr 1; ring
    rw [h6]
    exact hmin hx
  have hlim := IGBlueprint.Lib.N20_1.tendsto_radialMap_near_circle (W := r.W) (T := s) hder hκ hsep
  have he0 : e 0 = 1 := by
    rw [he]
    change cis (r.W (0 : ℝ).toNNReal + X (0 : ℝ).toNNReal) = 1
    rw [Real.toNNReal_zero]; exact h1
  have hes : e s = cis (r.W s + X s) := by
    rw [he]; change cis _ = _; rw [Real.toNNReal_coe]
  rw [he0, hes] at hlim
  obtain ⟨hfcont, -, hbij, hinv, -⟩ := hg.valid.2 s (by rw [hg.life]; exact ENNReal.coe_lt_top)
  set w : ℂ := cis (r.W s) with hw
  have hw1 : ‖w‖ = 1 := by rw [hw]; unfold cis; exact norm_exp_ofReal_mul_I _
  have hwc : w ∈ closure IGBlueprint.D := by
    rw [IGBlueprint.D, closure_ball _ one_ne_zero, Metric.mem_closedBall, dist_zero_right, hw1]
  have : NeBot (𝓝[IGBlueprint.D] w) := mem_closure_iff_nhdsWithin_neBot.1 hwc
  have h2 : Tendsto (radialInv r.W s) (𝓝[IGBlueprint.D] w) (𝓝 1) := by
    have h3 := (hfcont w hwc).mono_left (nhdsWithin_mono w subset_closure)
    have h4 : radialInv r.W s w = 1 := htip
    rwa [h4] at h3
  have h5 : Tendsto (radialInv r.W s) (𝓝[IGBlueprint.D] w) (𝓝[radialDomain r.W s] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨h2, eventually_nhdsWithin_of_forall fun z hz => hbij.mapsTo hz⟩
  have h6 : Tendsto id (𝓝[IGBlueprint.D] w) (𝓝 (cis (r.W s + X s))) :=
    (hlim.comp h5).congr' (eventually_nhdsWithin_of_forall fun z hz => hinv.1 hz)
  have h7 : cis (r.W s + X s) = w :=
    tendsto_nhds_unique h6 (tendsto_id.mono_left nhdsWithin_le_nhds)
  have h8 : cis (X s) = 1 := by
    rw [cis_add, ← hw] at h7
    have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hw1; exact zero_ne_one hw1
    exact mul_left_cancel₀ hw0 (h7.trans (mul_one w).symm)
  exact cis_ne_one (hX s le_rfl) h8

/-! ### The branch up to its first gap end -/

/-- A branch does not return to `0` up to its first gap end. -/
theorem pos_ne_origin {K : ℝ} {h : HField} {u : ℂ} (hu : 0 < u.im) {a : CircleWord}
    {j : a.Idx} (hj : a.turns j = 0) (hv : a.v j = 2 * π)
    (hg : GoodBranch a j (radialTarget K .bare u h)) {T : ℝ≥0} (hT : 0 < T)
    (hX : ∀ s < T, (radialTarget K .bare u h).gap a j s ∈ Ioo 0 (2 * π))
    (hc : (graphPath K .bare h).start = pt 0 ∧ (graphPath K .bare h).finish = pole ∧
      pole ∉ (graphPath K .bare h).openTrace)
    (h0 : pt 0 ∉ (graphPath K .bare h).openTrace)
    (hA : agreeToSplit half (exchange (pt u)) (exchange pole)
      ((targetBranch K .bare (pt u) h).map exchange)
      ((targetBranch K .bare pole h).map exchange)) :
    pos K .bare h u T ≠ pt 0 := by
  intro hret
  set r := radialTarget K .bare u h with hr
  obtain ⟨q, hqc, hql, hqn, hq0, hqp, hqe⟩ := exists_curve_path hc h0
  have hexc : Continuous exchange := N17_2Rev.continuous_exchange
  set q' : ℝ≥0 → Sph := fun s => exchange (q s) with hq'
  have hq'c : Continuous q' := hexc.comp hqc
  have hq'l : Tendsto q' atTop (𝓝 (exchange pole)) := (hexc.tendsto _).comp hql
  have hq'n : ∀ s t : ℝ≥0, s < t → ∃ x ∈ Icc s t, q' x ≠ q' s := fun s t hst => by
    obtain ⟨x, hx, hne⟩ := hqn s t hst
    exact ⟨x, hx, fun e => hne (exchange_inj e)⟩
  have hgraph : (targetBranch K .bare pole h).map exchange =
      Curve.ofFun (squeeze q' (exchange pole)) := by
    have h1 : (pole : Sph) ≠ pt 0 := (OnePoint.coe_ne_infty _).symm
    rw [targetBranch, if_neg h1, if_pos rfl]
    conv_lhs => rw [hqe]
    rw [N5_2.map_ofFun (continuousOn_squeeze hqc hql) hexc]
    congr 1
    funext x
    simp only [Function.comp_apply, squeeze, hq']
    split_ifs <;> rfl
  rw [branch_curve hu hg, hgraph] at hA
  have h1c : cis (r.W 0 + r.gap a j 0) = 1 := by
    have e : r.W 0 + r.gap a j 0 = 2 * π := by
      have h2 : r.gap a j 0 = r.V j.val 0 - r.W 0 := by
        simp [Radial.gap, CircleWord.offset, hj]
      rw [h2, hg.V0, hv]; ring
    rw [e, cis_two_pi]
  have hclk : ∀ t < T, ∃ clk : ℝ≥0 → ℝ≥0, MonotoneOn clk (Icc 0 t) ∧
      ∀ s ≤ t, exPos K .bare h u s = q' (clk s) := by
    intro t ht
    have himg : exPos K .bare h u '' Icc 0 t = exchange '' (pos K .bare h u '' Icc 0 t) := by
      rw [image_image]; rfl
    set P := pos K .bare h u '' Icc 0 t with hP
    have huP : pt u ∈ half \ P := ⟨mem_image_of_mem pt hu, target_not_mem hu hg t⟩
    have hfp := fun s (hs : s ≤ t) => force_point hj hg h1c s
      fun x hx => hX x (lt_of_le_of_lt (hx.trans hs) ht)
    have hpP : pole ∉ P := by
      rintro ⟨s, hs, e⟩
      change diskToHalf u (pt (r.tip s)) = pole at e
      rw [diskToHalf_pt, if_neg (hfp s hs.2).1] at e
      exact OnePoint.coe_ne_infty _ e
    have hdiff : half \ exchange '' P = exchange '' (half \ P) := by
      rw [image_diff exchange_inj, exchange_image_half]
    have hpole : pole ∈ closure (connectedComponentIn (half \ P) (pt u)) := by
      have h1 := cay_domain hu (r := r) (Pu := P) (τ := t) rfl huP.2 (hg.domain t)
      have huΩ : u ∈ {m : ℂ | 0 < m.im ∧ pt m ∉ P} := ⟨hu, huP.2⟩
      rw [half_diff_eq, cc_image_pt huΩ, ← h1.1, image_image]
      have h2 := (hfp t le_rfl).2
      have h3 : diskToHalf u (pt 1) = pole := by rw [diskToHalf_pt, if_pos rfl]
      rw [← h3]
      have hcont : Continuous fun z : ℂ => diskToHalf u (pt z) :=
        (N59_2.diskToHalf_continuous hu).comp OnePoint.continuous_coe
      refine closure_mono ?_ (image_closure_subset_closure_image hcont (mem_image_of_mem _ h2))
      rintro _ ⟨z, hz, rfl⟩
      have hz1 : ‖z‖ < 1 := by
        have := h1.2 hz
        rwa [IGBlueprint.D, Metric.mem_ball, dist_zero_right] at this
      exact ⟨z, hz, (show diskToHalf u (pt z) = pt (cay u z) by
        rw [diskToHalf_pt, if_neg (ne_one_of_norm_lt hz1)]).symm⟩
    obtain ⟨clk, -, hm, -, he⟩ :=
      timeChange_of_agree (continuous_exPos hu hg) hq'c (tendsto_exPos hu hg) hq'l
        (exPos_not_const hu hg) hq'n hA t
        (by rw [himg, exchange_inj.mem_set_image]; exact huP.2)
        (by rw [himg, exchange_inj.mem_set_image]; exact hpP)
        (by
          refine ⟨exchange '' connectedComponentIn (half \ P) (pt u),
            ⟨exchange (pt u), ?_, ?_⟩, ?_, ?_⟩
          · rw [himg, hdiff]; exact mem_image_of_mem _ huP
          · rw [himg, hdiff]
            exact exchangeHomeo.image_connectedComponentIn huP
          · exact subset_closure (mem_image_of_mem _ (mem_connectedComponentIn huP))
          · exact image_closure_subset_closure_image hexc (mem_image_of_mem _ hpole))
    exact ⟨clk, hm, he⟩
  -- times increasing to `T`
  set t : ℕ → ℝ≥0 := fun n => T * (1 - (1 / 2) ^ (n + 1)) with ht
  have htT : ∀ n, t n < T := fun n => by
    have h1 : (1 : ℝ≥0) - (1 / 2) ^ (n + 1) < 1 :=
      tsub_lt_self one_pos (pow_pos (by norm_num) _)
    calc t n < T * 1 := by rw [ht]; exact mul_lt_mul_of_pos_left h1 hT
      _ = T := mul_one T
  have htl : Tendsto t atTop (𝓝 T) := by
    have h1 : Tendsto (fun n : ℕ => ((1 : ℝ≥0) / 2) ^ (n + 1)) atTop (𝓝 0) :=
      (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
        rw [div_lt_one two_pos]; exact one_lt_two)).comp (tendsto_add_atTop_nat 1)
    have h2 := (tendsto_const_nhds (x := (1 : ℝ≥0))).sub h1
    rw [tsub_zero] at h2
    have h3 := (tendsto_const_nhds (x := T)).mul h2
    rwa [mul_one] at h3
  choose clk hm he using fun n => hclk (t n) (htT n)
  set c : ℕ → ℝ≥0∞ := fun n => (clk n (t n) : ℝ≥0∞) with hcdef
  obtain ⟨l, -, φ, hφ, hl⟩ := isCompact_univ.tendsto_subseq (x := c) fun n => mem_univ _
  have hpt : Tendsto (fun n => q' (clk (φ n) (t (φ n)))) atTop (𝓝 (exchange (pt 0))) := by
    have h1 : Tendsto (fun n => exPos K .bare h u (t (φ n))) atTop
        (𝓝 (exPos K .bare h u T)) :=
      ((continuous_exPos hu hg).tendsto T).comp (htl.comp hφ.tendsto_atTop)
    have h2 : exPos K .bare h u T = exchange (pt 0) := congrArg exchange hret
    rw [h2] at h1
    exact h1.congr fun n => he (φ n) _ le_rfl
  have h0p : (pt 0 : Sph) ≠ pole := OnePoint.coe_ne_infty _
  by_cases hltop : l = ⊤
  · have h1 : Tendsto (fun n => clk (φ n) (t (φ n))) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      rw [hltop] at hl
      filter_upwards [hl.eventually (Ioi_mem_nhds (ENNReal.coe_lt_top (r := b)))] with n hn
      exact (ENNReal.coe_lt_coe.1 hn).le
    exact h0p (exchange_inj (tendsto_nhds_unique hpt (hq'l.comp h1)))
  · obtain ⟨b, hb⟩ : ∃ b : ℝ≥0, l = b := ⟨l.toNNReal, (ENNReal.coe_toNNReal hltop).symm⟩
    have h1 : Tendsto (fun n => clk (φ n) (t (φ n))) atTop (𝓝 b) := by
      rw [hb] at hl
      exact ENNReal.tendsto_coe.1 hl
    have h2 : q b = pt 0 :=
      exchange_inj (tendsto_nhds_unique ((hq'c.tendsto b).comp h1) hpt)
    have hb0 : b = 0 := by
      by_contra hne
      exact hqp b (pos_iff_ne_zero.2 hne) h2
    rw [hb0] at h1
    have hconst : ∀ s < T, exPos K .bare h u s = q' 0 := by
      intro s hs
      have hev : ∀ᶠ n in atTop, s ≤ t (φ n) :=
        ((htl.comp hφ.tendsto_atTop).eventually (Ioi_mem_nhds hs)).mono fun n hn => hn.le
      have h3 : Tendsto (fun n => clk (φ n) s) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
          (Eventually.of_forall fun n => zero_le) (hev.mono fun n hn => ?_)
        exact hm (φ n) ⟨zero_le, hn⟩ ⟨zero_le, le_rfl⟩ hn
      have h4 := (hq'c.tendsto 0).comp h3
      exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun n hn =>
        he (φ n) s hn)) h4
    obtain ⟨x, hx, hne⟩ := exPos_not_const hu hg 0 (T / 2) (half_pos hT)
    exact hne ((hconst x (lt_of_le_of_lt hx.2 (NNReal.half_lt_self hT.ne'))).trans
      (hconst 0 hT).symm)

end IGBlueprint.Lib.N36_3
