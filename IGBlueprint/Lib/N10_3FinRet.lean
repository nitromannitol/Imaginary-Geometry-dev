import IGBlueprint.Lib.N10_7FinRet
import IGBlueprint.Lib.N10_3FinVal
import IGBlueprint.Lib.N5_4FinLand

/-!
# Node 10.3: chords rarely come back from far away

`no_back`: the estimate of `N10_7Fin.no_return` when the partial sums are more than `-2` on both sides.
`ae_ret`: a chord that is near the origin after its first visit of the outside of a ball comes from a stage
that comes back. `dist_far`: two chords with the same part up to that visit that do not come back are close.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_3Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N10_6Fin IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N9_3Fin (prob_chordal)
open IGBlueprint.Lib.N8_2Fin (outB isClosed_outB)

/-- **No return**, when the partial sums are more than `-2` on both sides. -/
theorem no_back {k : ℝ} (hk : ordinary k) {r₀ B : ℝ} (hr₀ : -2 < r₀) (hB : 0 ≤ B) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ {w : Word} {ρ L : ℝ}, w.ready →
      (∀ σ z, 0 ≤ z → r₀ ≤ w.cum σ z) → (∀ σ z, 0 ≤ z → |w.cum σ z| ≤ B) → 0 < ρ → 1 ≤ L →
      stageLaw k w (Back ρ (Real.exp (-L) * ρ)) ≤ ENNReal.ofReal (K * Real.exp (-c * L)) := by
  set r := min r₀ 0 with hr
  have hr2 : -2 < r := lt_min hr₀ (by norm_num)
  have hr0 : r ≤ 0 := min_le_right _ _
  obtain ⟨a₀, C₀, ha₀, hC₀, hdisk⟩ := disk_gen hk hr2 hB
  obtain ⟨K, c, hK, hc, hlow⟩ := low_of_disk a₀ C₀ ha₀ hC₀
  refine ⟨2 * K * Real.exp c, c, by positivity, hc, fun {w ρ L} hw hin hb hρ hL1 => ?_⟩
  have hprob := isProbabilityMeasure_stageLaw' hk.1 hw.1
  have hS := exitS_valid ρ
  have hpos : ∀ a ∈ ES (exitS ρ), 0 < Tm (exitS ρ) a := fun a ha => (exit_spec hρ ha).1
  have hall : ∀ σ : Side, ∀ z ∈ Ico 0 (40 * ρ), r ≤ w.cum σ z := fun σ z hz =>
    (min_le_left _ _).trans (hin σ z hz.1)
  have hnr : ∀ σ : Side, ∀ᵐ a ∂stageLaw k w, realPt (σ.sign * ρ) ∉ a.path.trace := fun σ => by
    have h1 := no_real hk hr2 hB (s := σ) hw hb hρ
      (fun z hz => hall σ z ⟨hz.1, by linarith [hz.2]⟩)
    exact ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 hw.1) h1
  refine restart_open hk hw hS hpos (OnePoint.isOpenMap_coe _ isOpen_ball) ?_
  filter_upwards [N8_2Fin.ae_stage hk hw, hnr .left, hnr .right,
    ae_ready_at hk hw (measurable_Tm hS) (measurableSet_ES hS) (fun a ha => (ES_spec hS ha).1)]
    with a hF hn1 hn2 hrdy haE
  obtain ⟨hT0, hlt, hTn⟩ := exit_spec hρ haE
  have hTl := (ES_spec hS haE).1
  have hG := Gd.gst haE.1
  have him : 0 < (a.η (Tm (exitS ρ) a)).im := by
    refine lt_of_le_of_ne (hG.1.2.1 _ hTl.le) fun h => ?_
    set z := a.η (Tm (exitS ρ) a) with hz
    have h1 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
    have h2 : |z.re| = ρ := by
      rw [← hTn]; conv_rhs => rw [h1, Complex.norm_real, Real.norm_eq_abs]
    have h3 : realPt z.re ∈ a.path.trace := by
      show pt _ ∈ _
      rw [← h1]; exact N4_5Q.mem_finiteTrace hG.1 _
    rcases abs_choice z.re with h4 | h4
    · rw [h2] at h4
      rw [show Side.right.sign * ρ = z.re by rw [h4]; exact one_mul _] at hn2
      exact hn2 h3
    · rw [h2] at h4
      rw [show Side.left.sign * ρ = z.re by rw [h4]; simp [Side.sign]] at hn1
      exact hn1 h3
  have hvP := prob_chordal hk (hrdy haE)
  have h := stage_bound hk hr0 hB hdisk hlow hw hb hρ le_rfl hall hL1 hF hG hT0 hTl hlt hTn him (hrdy haE)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (chordal k (a.reword w (Tm (exitS ρ) a))) _)]
  refine ENNReal.ofReal_le_ofReal (h.trans (le_of_eq ?_))
  have h1 : Real.exp (-c * (L - 1)) = Real.exp c * Real.exp (-c * L) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1]
  ring

/-! ### The curve after its first visit of the outside of a ball -/

/-- The curves that are in the ball of radius `ρ` after the first visit of the outside of the ball of
radius `R`. -/
def Ret (R ρ : ℝ) : Set Curve :=
  {c | ∃ t ∈ Icc (c.firstTime (outB R)) 1, c.run t ∈ pt '' ball (0 : ℂ) ρ}

theorem pt_mem_outB {R : ℝ} {z : ℂ} : pt z ∈ outB R ↔ R ≤ ‖z‖ := by
  rw [N8_2Fin.outB_eq, N8_3Fin.pt_mem_farSet]

theorem back_of_ret {w : Word} {a : Stage} (hF : Facts w a) (hG : a ∈ Gd) (hl : a.life = ⊤)
    {R ρ : ℝ} (hR : 0 < R) (hρR : ρ ≤ R) (h : a.path ∈ Ret R ρ) : a ∈ Back R ρ := by
  obtain ⟨t, ⟨ht0, ht1⟩, z, hz, hzt⟩ := h
  rw [mem_ball_zero_iff] at hz
  obtain ⟨φ, hφm, hφs, hφ0, hφ1, hrun, hlife⟩ := N5_2Fin.path_clock hF.gen hF.simple (by rw [hl]; simp)
  obtain ⟨hτI, hτ⟩ := N5_4Fin.firstTime_hit (isClosed_outB R) a.path
  set τ := a.path.firstTime (outB R) with hτd
  have hfin : a.path.run 1 = pole := path_finish' hF.gen hl
  have hτ' : a.path.run τ ∈ outB R := by
    rcases hτ with h1 | h1
    · exact h1
    · rw [h1, hfin]; exact Or.inl rfl
  have hne : t ≠ τ := fun h => by
    rw [← h, ← hzt, pt_mem_outB] at hτ'
    linarith
  have hτt : τ < t := lt_of_le_of_ne ht0 hne.symm
  have ht1' : t ≠ 1 := fun h => by
    rw [h, hfin] at hzt
    exact OnePoint.coe_ne_infty z hzt
  obtain ⟨u₀, hu₀⟩ := hφs ⟨τ, hτI⟩
  obtain ⟨u, hu⟩ := hφs ⟨t, hτI.1.trans ht0, ht1⟩
  have hv₀ : (φ u₀ : ℝ) = τ := congrArg Subtype.val hu₀
  have hv : (φ u : ℝ) = t := congrArg Subtype.val hu
  have hu1 := (hlife u (by rw [hv]; exact lt_of_le_of_ne ht1 ht1')).1
  have hu₀1 := (hlife u₀ (by rw [hv₀]; exact hτt.trans (lt_of_le_of_ne ht1 ht1'))).1
  have huu : (u₀ : ℝ) ≤ u := by
    by_contra hn
    have := hφm (show u ≤ u₀ from (not_le.1 hn).le)
    have h2 : (φ u : ℝ) ≤ φ u₀ := this
    rw [hv, hv₀] at h2
    linarith
  have e0 := hrun u₀
  have e1 := hrun u
  rw [hv₀] at e0
  rw [hv, ← hzt] at e1
  unfold Stage.fromTime at e0 e1
  rw [ite_eq_left hu₀1] at e0
  rw [ite_eq_left hu1] at e1
  set s₀ : ℝ≥0 := ((u₀ : ℝ) / (1 - u₀)).toNNReal with hs₀
  set s : ℝ≥0 := ((u : ℝ) / (1 - u)).toNNReal with hs
  have hss : s₀ ≤ s := by
    refine Real.toNNReal_le_toNNReal ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hz' : a.η s = z := (OnePoint.coe_injective e1).symm
  rw [e0, pt_mem_outB] at hτ'
  have hlt : ∀ v : ℝ≥0, (v : ℝ≥0∞) < a.life := fun v => by rw [hl]; exact ENNReal.coe_lt_top
  obtain ⟨hE, -, hle⟩ := of_hit (exitS_valid R) hG (u := s₀) (hlt _) (not_disjoint_iff.2
    ⟨pt (a.η s₀), (mem_seg hF.gen).2 ⟨s₀, le_rfl, rfl⟩, N8_3Fin.pt_mem_farSet.2 hτ'⟩)
  obtain ⟨-, -, hTn⟩ := exit_spec hR hE
  rw [(ES_spec (exitS_valid R) hE).2.2.2] at hle
  have hTs : Tm (exitS R) a ≤ s := (ENNReal.coe_le_coe.1 hle).trans hss
  refine ⟨hE, s, lt_of_le_of_ne hTs fun h => ?_, hlt _, z, mem_ball_zero_iff.2 hz, by rw [hz']⟩
  rw [h, hz'] at hTn
  linarith

/-- The return estimate for chords. -/
theorem ret_le {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) {R ρ : ℝ} (hR : 0 < R) (hρ : ρ ≤ R) :
    chordal k w (Ret R ρ) ≤ stageLaw k w (Back R ρ) := by
  have hr := N5_2.ready_of_legal hw
  obtain ⟨h1, h2, -, -⟩ := N8_1Fin.rdr_spec hk hr
  have h3 : ∀ᵐ c ∂chordal k w, N8_1Fin.rdr k w c ∈ Gd := by
    have := ae_Gd hk.1 hw.1
    rw [← h2] at this
    exact ae_of_ae_map h1.aemeasurable this
  refine le_trans (measure_mono_ae ?_) (Measure.le_map_apply h1.aemeasurable (Back R ρ) |>.trans_eq (by rw [h2]))
  filter_upwards [h3, ae_rdr hk hw] with c h4 h5 hc
  exact back_of_ret h5.2.1 h4 h5.2.2 hR hρ (by rw [h5.1]; exact hc)

section Dist

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem near_pole {δ : ℝ} (hδ : 0 < δ) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ p ∈ outB ρ, dist p pole ≤ δ := by
  have h1 : Tendsto (fun x : ℝ => 2 * Real.arcsin (1 / √(1 + x ^ 2))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => √(1 + x ^ 2)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero))
    have h3 := (Real.continuous_arcsin.tendsto 0).comp (h2.const_div_atTop 1)
    rw [Real.arcsin_zero] at h3
    simpa using h3.const_mul 2
  obtain ⟨ρ, hρ⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hδ))
  refine ⟨max ρ 1, lt_max_of_lt_right one_pos, fun p hp => ?_⟩
  rw [dist_comm]
  by_cases h : p = pole
  · rw [h, dist_self]; exact hδ.le
  · have h2 : max ρ 1 ≤ ‖value p‖ := hp.resolve_left h
    rw [← N17_2Chart.pt_value h]
    refine (CurveBorel.dist_le_sdist _ _).trans ?_
    rw [N1_1.sdist_pole_pt]
    exact (hρ _ ((le_max_left _ _).trans h2)).le

/-- The part of a curve after its first visit. -/
theorem tail_near {c : Curve} {R ρ δ : ℝ} (hδ : 0 ≤ δ) (hp : ∀ p ∈ outB ρ, dist p pole ≤ δ)
    (hc : c ∉ Ret R ρ) : dist (c.part (c.firstTime (outB R)) 1) (.const pole) ≤ Real.pi / 2 * δ := by
  obtain ⟨hτI, -⟩ := N5_4Fin.firstTime_hit (isClosed_outB R) c
  refine N8_2Fin.dist_const_le hδ fun q hq => ?_
  rw [N15_1.trace_part c hτI.1 hτI.2 le_rfl] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  refine hp _ ?_
  rw [N8_2Fin.outB_eq]
  exact fun h => hc ⟨t, ht, h⟩

theorem cut_parts {c : Curve} (hs : c.Simple) (hc : halfChord c) {R : ℝ} (hR : 0 < R) :
    c = (c.through (outB R)).join (c.part (c.firstTime (outB R)) 1) ∧
      (c.through (outB R)).finish = (c.part (c.firstTime (outB R)) 1).start := by
  obtain ⟨hτI, hτ⟩ := N5_4Fin.firstTime_hit (isClosed_outB R) c
  set τ := c.firstTime (outB R) with hτd
  have h0 : c.run 0 = pt 0 := hc.1
  have h1 : c.run 1 = pole := hc.2.1
  refine ⟨?_, by rw [N31_6.start_part]; exact N31_6.finish_part _ _ _⟩
  have hτ0 : 0 < τ := by
    refine lt_of_le_of_ne hτI.1 fun h => ?_
    rcases hτ with h2 | h2
    · rw [← h, h0, pt_mem_outB, norm_zero] at h2; linarith
    · rw [← h] at h2; exact zero_ne_one h2
  show c = (c.part 0 τ).join (c.part τ 1)
  rcases hτI.2.lt_or_eq with h | h
  · rw [N14_1.join_prefix_tail hs hτ0 h le_rfl, N1_1.part_zero_one]
  · rw [h, part_same, N1_1.part_zero_one]
    exact (N42_1Fin.join_const c).symm

/-- **Two chords with the same part up to the first visit.** -/
theorem dist_far {c d : Curve} (hs : c.Simple) (hc : halfChord c) (hs' : d.Simple) (hd : halfChord d)
    {R ρ δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ) (hp : ∀ p ∈ outB ρ, dist p pole ≤ δ)
    (he : c.through (outB R) = d.through (outB R)) (h1 : c ∉ Ret R ρ) (h2 : d ∉ Ret R ρ) :
    dist c d ≤ Real.pi * δ := by
  obtain ⟨e1, e2⟩ := cut_parts hs hc hR
  obtain ⟨e3, e4⟩ := cut_parts hs' hd hR
  rw [e1, e3]
  refine (CurveMeas.dist_join_le e2 e4).trans (max_le ?_ ?_)
  · rw [he, dist_self]; positivity
  · refine (dist_triangle_right _ _ (.const pole)).trans ?_
    linarith [tail_near hδ hp h1, tail_near hδ hp h2]

end Dist

end IGBlueprint.Lib.N10_3Fin
