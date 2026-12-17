import IGBlueprint.Lib.N15_1
import IGBlueprint.Lib.N15_1RetF
import IGBlueprint.Lib.N15_3Pole
import IGBlueprint.Lib.N1_1Access
import IGBlueprint.Lib.N1_1Curve
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.ChordLaunchSeparation

/-!
# Node 15.1 (B): the screening of the opening

The deterministic part of IG.tex 7076-7083: "Between opposite visits use the first on the second
ray and last preceding one on the first. A simple crosscut in this excursion screens a
neighborhood of zero."

A path in the closed half-plane minus `0` from a negative to a positive real point, together
with its reflection, separates `0` from `∞` (Leo's Eilenberg criterion
`QuantumZipper.CA.Topo.hasLogOn_of_not_separates`: a logarithm of `z` on the doubled path would
glue two branches of the argument that differ by `2π` at the negative end). So the unbounded
components of the half-plane minus an initial part that has visited both rays stay away from `0`.

* `no_log`, `separates`: the separation in `ℂ`.
* `endScreen_of`: `EndScreen c` from `RayStart c`, no return to `0`, no visit to `∞` before the
  end and a trace in the closed half-plane.
* `ae_halfQ`, `ae_poleEnd'`: chords lie in the closed half-plane and meet `∞` at most at their end.
* `rayStart_screen_of`, `chord_clauses_of_inputs`: (B), and the chord clauses of node 15.1, from
  the two inputs that use `K > 4` (rays visited early, no return to `0`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N15_1

open IGBlueprint

/-! ### The chordal distance to the origin -/

theorem continuous_sdist (x : Sph) : Continuous fun y => sdist x y := by
  have h : (fun y => sdist x y) =
      fun y => 2 * Real.arcsin (‖CurveBorel.vec x - CurveBorel.vec y‖ / 2) := by
    funext y
    rw [CurveBorel.norm_vec_sub, CurveBorel.sdist_eq, mul_div_cancel_left₀ _ two_ne_zero]
  rw [h]
  exact continuous_const.mul (Real.continuous_arcsin.comp
    ((continuous_const.sub CurveBorel.vec_continuous).norm.div_const 2))

theorem sdist_pos {x y : Sph} (h : x ≠ y) : 0 < sdist x y := by
  rw [CurveBorel.sdist_eq]
  have h1 : 0 < CurveBorel.sarg x y := lt_of_le_of_ne (CurveBorel.sarg_nonneg x y)
    (fun h0 => h (CurveBorel.eq_of_sarg_eq_zero h0.symm))
  have := Real.arcsin_pos.2 h1
  linarith

theorem sdist_zero_pt (z : ℂ) :
    sdist (pt 0) (pt z) = 2 * Real.arcsin (‖z‖ / Real.sqrt (1 + ‖z‖ ^ 2)) := by
  show 2 * Real.arcsin (‖(0 : ℂ) - z‖ / (Real.sqrt (1 + ‖(0 : ℂ)‖ ^ 2) *
    Real.sqrt (1 + ‖z‖ ^ 2))) = _
  simp

theorem norm_lt_of_sdist {z : ℂ} {ε : ℝ} (hε : ε ≤ 1) (h : sdist (pt 0) (pt z) < ε) :
    ‖z‖ < ε := by
  rw [sdist_zero_pt] at h
  set n := ‖z‖ with hn
  have hn0 : 0 ≤ n := norm_nonneg z
  have hgpos : 0 < Real.sqrt (1 + n ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hg : Real.sqrt (1 + n ^ 2) ≤ 1 + n := by
    rw [show (1 + n) = Real.sqrt ((1 + n) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  set y := n / Real.sqrt (1 + n ^ 2) with hy
  have hy0 : 0 ≤ y := div_nonneg hn0 hgpos.le
  have hy1 : y ≤ 1 := by
    rw [hy, div_le_one hgpos]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hsin : y ≤ Real.arcsin y := by
    have := Real.sin_le (Real.arcsin_nonneg.2 hy0)
    rwa [Real.sin_arcsin (by linarith) hy1] at this
  have hy2 : n / (1 + n) ≤ y := div_le_div_of_nonneg_left hn0 hgpos hg
  have h1 : 2 * (n / (1 + n)) < ε := by linarith
  have h2 : 2 * n < (1 + n) * ε := by
    have h3 : 2 * (n / (1 + n)) = 2 * n / (1 + n) := by ring
    rw [h3, div_lt_iff₀ (by linarith)] at h1
    linarith
  have h4 : n * ε ≤ n := mul_le_of_le_one_right hn0 hε
  nlinarith

theorem sdist_zero_pole : sdist (pt 0) pole = Real.pi := by
  show 2 * Real.arcsin (1 / Real.sqrt (1 + ‖(0 : ℂ)‖ ^ 2)) = _
  simp
  ring

/-! ### Screening -/

theorem pt_ne_pole (z : ℂ) : pt z ≠ pole := OnePoint.coe_ne_infty z

theorem pole_notMem_half' : pole ∉ half := by
  rintro ⟨z, -, hz⟩
  exact OnePoint.coe_ne_infty z hz

theorem im_pos_of_half {z : ℂ} (h : pt z ∈ half) : 0 < z.im := by
  obtain ⟨w, hw, e⟩ := h
  have : w = z := OnePoint.coe_injective e
  rw [← this]
  exact hw

/-- **Screening of the opening (deterministic).** A curve from `0` in the closed half-plane that
visits both rays arbitrarily early, never returns to `0` and reaches `∞` at most at its end cuts
off a neighborhood of `0` at every positive time. -/
theorem endScreen_of {c : Curve} (hray : RayStart c)
    (hnr : ∀ u ∈ Ioc (0 : ℝ) 1, c.run u ≠ pt 0)
    (hpole : ∀ u ∈ Ico (0 : ℝ) 1, c.run u ≠ pole)
    (hhalf : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, c.run u = pt z → 0 ≤ z.im) : EndScreen c := by
  intro t ht
  have hrc := N17_2Window.continuous_run c
  -- the remaining path stays away from `0`
  have hK₁ : IsCompact (c.run '' Icc t 1) := isCompact_Icc.image hrc
  obtain ⟨x₁, ⟨u₁, hu₁, rfl⟩, hmin⟩ := hK₁.exists_isMinOn
    ⟨c.run t, t, ⟨le_rfl, ht.2⟩, rfl⟩ (continuous_sdist (pt 0)).continuousOn
  have hε₁ : 0 < sdist (pt 0) (c.run u₁) :=
    sdist_pos (fun h => hnr u₁ ⟨ht.1.trans_le hu₁.1, hu₁.2⟩ h.symm)
  -- both rays before `t`
  obtain ⟨tL, htL, hxL⟩ := hray .left t ht.1
  obtain ⟨tR, htR, hxR⟩ := hray .right t ht.1
  obtain ⟨xL, hxLr, hxLe⟩ := hxL
  obtain ⟨xR, hxRr, hxRe⟩ := hxR
  have hxL0 : xL < 0 := by
    have : 0 < Side.left.sign * xL := hxLr
    simp [Side.sign] at this
    exact this
  have hxR0 : 0 < xR := by
    have : 0 < Side.right.sign * xR := hxRr
    simpa [Side.sign] using this
  set a := min tL tR with ha
  set b := max tL tR with hb
  have ha0 : 0 < a := lt_min htL.1 htR.1
  have hbt : b < t := max_lt (htL.2.trans_le (min_le_left _ _)) (htR.2.trans_le (min_le_left _ _))
  have hab : a ≤ b := min_le_max
  have hb1 : b < 1 := hbt.trans_le ht.2
  set γS := c.run '' Icc a b with hγS
  have hγK : γS ⊆ (c.part 0 t).trace := by
    rw [trace_part c le_rfl ht.1.le ht.2]
    exact image_mono (Icc_subset_Icc ha0.le hbt.le)
  have hγr : γS ⊆ range pt := by
    rintro _ ⟨u, hu, rfl⟩
    exact OnePoint.ne_infty_iff_exists.1 (hpole u ⟨ha0.le.trans hu.1, hu.2.trans_lt hb1⟩)
  set J₀ : Set ℂ := pt ⁻¹' γS with hJ₀
  have hJimg : pt '' J₀ = γS := image_preimage_eq_of_subset hγr
  have hind : Topology.IsInducing (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isInducing
  have hJcpt : IsCompact J₀ := hind.isCompact_iff.2 (by rw [hJimg]; exact isCompact_Icc.image hrc)
  have hJpc : IsPreconnected J₀ :=
    hind.isPreconnected_image.1 (by rw [hJimg]; exact isPreconnected_Icc.image _ hrc.continuousOn)
  have hJH : ∀ z ∈ J₀, 0 ≤ z.im := by
    rintro z ⟨u, hu, hue⟩
    exact hhalf u ⟨ha0.le.trans hu.1, hu.2.trans hb1.le⟩ z hue
  have hJ0 : (0 : ℂ) ∉ J₀ := by
    rintro ⟨u, hu, hue⟩
    exact hnr u ⟨ha0.trans_le hu.1, hu.2.trans hb1.le⟩ hue
  have hLJ : (xL : ℂ) ∈ J₀ := ⟨tL, ⟨min_le_left _ _, le_max_left _ _⟩, hxLe.symm⟩
  have hRJ : (xR : ℂ) ∈ J₀ := ⟨tR, ⟨min_le_right _ _, le_max_right _ _⟩, hxRe.symm⟩
  obtain ⟨R, hR⟩ := hJcpt.isBounded.subset_ball (0 : ℂ)
  set J : Set ℂ := J₀ ∪ (starRingEnd ℂ) '' J₀ with hJ
  have hJcl : IsClosed J := (hJcpt.union (hJcpt.image Complex.continuous_conj)).isClosed
  have h0J : (0 : ℂ) ∉ J := by
    rintro (h | ⟨z, hz, hz0⟩)
    · exact hJ0 h
    · rw [map_eq_zero] at hz0
      exact hJ0 (hz0 ▸ hz)
  obtain ⟨d, hd, hdJ⟩ := Metric.isOpen_iff.1 hJcl.isOpen_compl 0 h0J
  have hball : ball (0 : ℂ) d ⊆ connectedComponentIn Jᶜ 0 :=
    (convex_ball (0 : ℂ) d).isPreconnected.subset_connectedComponentIn (mem_ball_self hd) hdJ
  refine ⟨min (sdist (pt 0) (c.run u₁)) (min d 1), lt_min hε₁ (lt_min hd one_pos), ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ hB
    have h1 : sdist (pt 0) (c.run u₁) ≤ sdist (pt 0) (c.run u) := hmin ⟨u, hu, rfl⟩
    have h2 : sdist (pt 0) (c.run u) < _ := hB
    linarith [min_le_left (sdist (pt 0) (c.run u₁)) (min d 1)]
  · intro U hU hpU
    obtain ⟨z₀, -, rfl⟩ := hU
    rw [Set.disjoint_left]
    intro x hxU hxB
    have hsub := connectedComponentIn_subset (half \ (c.part 0 t).trace) z₀
    have hxH := (hsub hxU).1
    obtain ⟨z, -, rfl⟩ := hxH
    have hzd : ‖z‖ < d := by
      have h1 : sdist (pt 0) (pt z) < min d 1 :=
        lt_of_lt_of_le hxB ((min_le_right _ _))
      exact (norm_lt_of_sdist (min_le_right _ _) h1).trans_le (min_le_left _ _)
    -- a far point of the component
    obtain ⟨y, hyU, hy⟩ := (mem_closure_iff_nhds_basis OnePoint.hasBasis_nhds_infty).1 hpU
      (closedBall 0 R) ⟨isClosed_closedBall, isCompact_closedBall _ _⟩
    rcases hy with ⟨w, hw, rfl⟩ | hy
    · have hwR : R < ‖w‖ := by
        simpa [mem_closedBall, dist_zero_right] using hw
      set U' : Set ℂ := pt ⁻¹' connectedComponentIn (half \ (c.part 0 t).trace) z₀ with hU'
      have hU'pc : IsPreconnected U' := by
        have hr : connectedComponentIn (half \ (c.part 0 t).trace) z₀ ⊆ range pt := fun v hv =>
          OnePoint.ne_infty_iff_exists.1 (fun h => pole_notMem_half' (by
            rw [show pole = v from h.symm]; exact (hsub hv).1))
        exact hind.isPreconnected_image.1 (by
          rw [image_preimage_eq_of_subset hr]; exact isPreconnected_connectedComponentIn)
      have hU'J : U' ⊆ Jᶜ := by
        intro v hv hvJ
        have hvh := hsub hv
        have hvim : 0 < v.im := im_pos_of_half hvh.1
        rcases hvJ with h | ⟨u, hu, rfl⟩
        · exact hvh.2 (hγK h)
        · have := hJH u hu
          simp at hvim
          linarith
      have hw' : w ∈ connectedComponentIn Jᶜ z :=
        hU'pc.subset_connectedComponentIn (show z ∈ U' from hxU) hU'J hyU
      have hz0 : z ∈ connectedComponentIn Jᶜ 0 := hball (mem_ball_zero_iff.2 hzd)
      rw [← connectedComponentIn_eq hz0] at hw'
      exact separates hJcpt hJpc hJH hJ0 hxL0 hxR0 hLJ hRJ
        (fun v hv => (mem_ball_zero_iff.1 (hR hv)).trans hwR) hw'
    · rw [mem_singleton_iff] at hy
      exact pole_notMem_half' (by rw [show pole = y from hy.symm]; exact (hsub hyU).1)

/-! ### The almost sure inputs available at every `K > 0` -/

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

/-- The curve lies in the closed half-plane at rational times. -/
def HalfQ (c : Curve) : Prop := ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ 1 → c.run q ∈ closure half

theorem measurableSet_halfQ : MeasurableSet {c : Curve | HalfQ c} :=
  measurableSet_setOf.2 (Measurable.forall fun q : ℚ => measurable_const.imp
    (measurable_const.imp (measurableSet_setOf.1
      (N1_1.measurable_run (q : ℝ) isClosed_closure.measurableSet))))

theorem half_of_halfQ {c : Curve} (h : HalfQ c) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    c.run u ∈ closure half := by
  rcases hu.2.lt_or_eq with h1 | h1
  · exact mem_of_rat_above₁ (N17_2Window.continuous_run c) isClosed_closure h1
      fun r hr1 hr2 => h r (hu.1.trans hr1.le) hr2.le
  · rw [h1]
    simpa using h 1 (by norm_num) (by norm_num)

/-- **Chords lie in the closed half-plane.** -/
theorem ae_halfQ {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) :
    ∀ᵐ c ∂chordal K w, HalfQ c :=
  ae_chordal_of_runs hK hw measurableSet_halfQ fun e X hR => by
    obtain ⟨-, -, hae⟩ := hR
    filter_upwards [hae] with ω hfg
    intro q hq0 hq1
    have hgood := PathMeasurable.good_of_generated hfg.2
    have hsub : (X ω).path.trace ⊆ closure half := by
      rw [PathMeasurable.path_eq_raw hgood]
      refine N17_2Comp.trace_ofRaw_subset isClosed_closure fun u => ?_
      rw [PathMeasurable.raw_apply, if_pos hgood]
      unfold Stage.fromTime Stage.endPoint
      split_ifs
      · exact N1_1.pt_mem_cl (im_nonneg_gen hfg.2 _)
      · exact N17_2Chart.pole_mem
      · exact N1_1.pt_mem_cl (im_nonneg_gen hfg.2 _)
    exact hsub ⟨q, ⟨hq0, hq1⟩, rfl⟩

/-- The path of a generated stage meets `pole` at most at its end. -/
theorem poleEnd_gen {a : Stage} (hg : a.generated) :
    N15_3P.PoleEnd (Curve.ofRaw (PathMeasurable.raw a)) := by
  have hgood := PathMeasurable.good_of_generated hg
  by_cases htop : a.life = ⊤
  · apply N15_3P.poleEnd_raw hg
    rw [N4_3Rep.finish_ofRaw, PathMeasurable.raw_apply, if_pos hgood]
    simp [Stage.fromTime, Stage.endPoint, htop]
  · intro u hu hp
    have hsub := N17_2Comp.trace_ofRaw_subset
      (isCompact_range (PathMeasurable.raw a).continuous).isClosed (fun v => mem_range_self v)
    obtain ⟨v, hv⟩ := hsub ⟨u, ⟨hu.1, hu.2.le⟩, hp⟩
    rw [PathMeasurable.raw_apply, if_pos hgood] at hv
    unfold Stage.fromTime Stage.endPoint at hv
    split_ifs at hv <;> first
      | exact OnePoint.coe_ne_infty _ hv
      | exact htop ‹a.life = ⊤›

/-- **Chords meet `pole` at most at their end.** -/
theorem ae_poleEnd' {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) :
    ∀ᵐ c ∂chordal K w, N15_3P.PoleEnd c :=
  (ae_chordal_of_runs (P := fun c => c ∈ N15_3P.Apole) hK hw N15_3P.measurableSet_Apole
    fun e X hR => by
      obtain ⟨-, -, hae⟩ := hR
      filter_upwards [hae] with ω hfg
      have hgood := PathMeasurable.good_of_generated hfg.2
      show (X ω).path ∈ N15_3P.Apole
      rw [PathMeasurable.path_eq_raw hgood]
      exact N15_3P.mem_of_poleEnd (poleEnd_gen hfg.2)).mono
    fun c hc => N15_3P.poleEnd_of_mem hc

/-- **(B) of node 15.1** from the two inputs that use `K > 4`: the rays are visited arbitrarily
early, and the opening is never revisited. -/
theorem rayStart_screen_of {K : ℝ} (hK : 4 < K)
    (hRS : ∀ w : Word, w.ready → (∀ s, w.cum s 0 ∈ Ioo (-2) (avoid K)) →
      ∀ᵐ c ∂chordal K w, RayStart c)
    (hNR : ∀ w : Word, w.ready → (∀ s, w.cum s 0 ∈ Ioo (-2) (avoid K)) →
      ∀ᵐ c ∂chordal K w, ∀ u ∈ Ioc (0 : ℝ) 1, c.run u ≠ pt 0) :
    ∀ w : Word, w.ready → (∀ s, w.cum s 0 ∈ Ioo (-2) (avoid K)) →
      ∀ᵐ c ∂chordal K w, RayStart c ∧ EndScreen c := by
  intro w hw hl
  have hK0 : 0 < K := by linarith
  filter_upwards [hRS w hw hl, hNR w hw hl, ae_halfQ hK0 hw.1, ae_poleEnd' hK0 hw.1]
    with c h1 h2 h3 h4
  refine ⟨h1, endScreen_of h1 h2 h4 fun u hu z hz => ?_⟩
  have := half_of_halfQ h3 hu
  rw [hz] at this
  exact N1_1.mem_closure_half this

/-- **The chord clauses of node 15.1** from the two `K > 4` inputs of (B); part (A) is
`ae_noSimplePiece`. -/
theorem chord_clauses_of_inputs {K : ℝ} (hK : 4 < K)
    (hRS : ∀ w : Word, w.ready → (∀ s, w.cum s 0 ∈ Ioo (-2) (avoid K)) →
      ∀ᵐ c ∂chordal K w, RayStart c)
    (hNR : ∀ w : Word, w.ready → (∀ s, w.cum s 0 ∈ Ioo (-2) (avoid K)) →
      ∀ᵐ c ∂chordal K w, ∀ u ∈ Ioc (0 : ℝ) 1, c.run u ≠ pt 0) :
    ∀ w : Word, w.ready → ∀ᵐ c ∂chordal K w,
      NoSimplePiece c ∧ ((∀ s, w.cum s 0 ∈ Ioo (-2) (avoid K)) →
        RayStart c ∧ EndScreen c ∧ c.times (pt 0) = {0}) :=
  chord_clauses_of_parts hK (fun w hw => ae_noSimplePiece K hK w hw)
    (rayStart_screen_of hK hRS hNR)

end IGBlueprint.Lib.N15_1
