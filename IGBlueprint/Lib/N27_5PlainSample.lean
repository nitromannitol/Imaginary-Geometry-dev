import IGBlueprint.Lib.N27_5PlainLift
import IGBlueprint.Lib.N27_1CapExit
import IGBlueprint.Lib.N27_1ChartCond
import IGBlueprint.Lib.N27_1MapBack
import IGBlueprint.Lib.N27_1ExitChainStep
import IGBlueprint.Lib.N25_6OpeningBranches
import IGBlueprint.Lib.N25_6OpeningAbsoluteField
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N24_5RayCore
import IGBlueprint.Lib.N25_1Replay
import IGBlueprint.Lib.N4_7
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N25_2
import IGBlueprint.Lib.N27_1CurveSplit
import IGBlueprint.Lib.CurvePartClock

/-! Node 27.5, `plainLight`: the deterministic step. Light seen along the maximal ray from zero is
carried by `Travel` to the light seen along the bare ray in a fixed middle window. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1

/-- Restriction is the pull by the identity with no regular correction. -/
theorem pullAdd_id_gen {U V : Window} (hV : V ≤ U) (g : ℂ → ℝ) (hg : ∀ z, g z = 0) (h : Fld U) :
    pullAdd V (fun z => z) g h = restrictField V h := by
  have hcoe : ∀ φ : IGBlueprint.Test V, ∀ z, asTest U φ z = φ z := fun φ => by
    have hex : ∃ ψ : IGBlueprint.Test U, ∀ z, ψ z = φ z :=
      ⟨TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := V) (Ω₂ := U) φ,
        fun z => by simp [TestFunction.monoCLM_apply, hV]⟩
    exact Classical.epsilon_spec hex
  have hint : ∀ φ : IGBlueprint.Test V, ∫ z, g z * φ z = 0 := fun φ => by simp [hg]
  have hP : PullAdd (fun z => z) g h (restrictField V h) := by
    intro φ
    refine ⟨asTest U φ, ?_, fun z _ => ?_, ?_⟩
    · rw [image_id']
      have : tsupport (asTest U φ : ℂ → ℝ) = tsupport (φ : ℂ → ℝ) := by
        congr 1
        funext z
        exact hcoe φ z
      rw [this]
      exact φ.tsupport_subset
    · simp only [deriv_id'', norm_one, one_pow, mul_one]
      exact hcoe φ z
    · rw [N4_7.restrictField_apply hV, hint, add_zero]
  have huniq : ∀ k : Fld V, PullAdd (fun z => z) g h k → k = restrictField V h := by
    intro k hk
    refine N25_2.fld_ext fun φ => ?_
    obtain ⟨ψ, hψs, hψ, hkφ⟩ := hk φ
    rw [image_id'] at hψs
    have hψe : ψ = asTest U φ := by
      ext z
      rw [hcoe]
      by_cases hz : z ∈ points V
      · have := hψ z hz
        simp only [deriv_id'', norm_one, one_pow, mul_one] at this
        exact this
      · rw [image_eq_zero_of_notMem_tsupport (fun h' => hz (hψs h')),
          image_eq_zero_of_notMem_tsupport (fun h' => hz (φ.tsupport_subset h'))]
    rw [hkφ, hint, add_zero, hψe, N4_7.restrictField_apply hV]
  exact huniq _ (Classical.epsilon_spec (p := PullAdd (fun z => z) g h) ⟨_, hP⟩)

/-! ### The physical chart of a cut -/

/-- The physical inward chart. -/
def physF (e : PlaneRay) (s : ℝ) (o : Opening) : ℂ → ℂ := localCoord (e.inv s) ∘ o.f

/-- The argument branch of the derivative of the physical chart. -/
def physTheta (e : PlaneRay) (s : ℝ) (o : Opening) (N : Nest) (w : ℂ) : ℝ :=
  N25_6.exteriorPhase e s (physF e s o w) - 2 * Opening.sameBranch N o.f o.a.w w
    + Opening.sameBranch N (deriv o.f) (o.a.w + π / 2) w

/-- The inverse of the physical chart. -/
def physInv (e : PlaneRay) (s : ℝ) (o : Opening) (z : ℂ) : ℂ := o.inv (e.jCoord s z)

/-- The points where the physical chart is conformal. -/
def chartDom (o : Opening) : Set ℂ := {w | 0 < w.im ∧ w ≠ o.z}

theorem isOpen_chartDom (o : Opening) : IsOpen (chartDom o) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ne

theorem chart_geom {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s))
    {o : Opening} (hz : 0 < o.z.im) :
    DifferentiableOn ℂ (physF e s o) (chartDom o) ∧ InjOn (physF e s o) (chartDom o) ∧
      MapsTo (physF e s o) (chartDom o) (e.exterior s) ∧
      (∀ w ∈ chartDom o, e.jCoord s (physF e s o w) = o.f w) ∧
      (∀ w ∈ chartDom o, physInv e s o (physF e s o w) = w) ∧
      ∀ w ∈ chartDom o, DifferentiableAt ℂ (physInv e s o) (physF e s o w) ∧
        deriv (physInv e s o) (physF e s o w) * deriv (physF e s o) w = 1 := by
  have hF := N21_3.isConformalBijection_chart hf
  have hns : ∀ w ∈ chartDom o, w ≠ star o.z := fun w hw => ChartCond.ne_star hz hw.1
  have hmapf : MapsTo o.f (chartDom o) (N21_3.puncDisc : Set ℂ) := fun w hw =>
    OpeningLift.f_mem_puncDisc o hz hw.1 hw.2
  have hfd : DifferentiableOn ℂ o.f (chartDom o) := fun w hw =>
    (OpeningLift.hasDerivAt_f o (hns w hw)).differentiableAt.differentiableWithinAt
  have hcd : DifferentiableOn ℂ (N21_3.chart (e.inv s)) (N21_3.puncDisc : Set ℂ) := hF.1
  have hd : DifferentiableOn ℂ (physF e s o) (chartDom o) := hcd.comp hfd hmapf
  have hmapx : MapsTo (physF e s o) (chartDom o) (e.exterior s) := fun w hw => by
    rw [← N21_3.exterior_eq hf]
    exact ⟨o.f w, hmapf hw, rfl⟩
  have hinj : InjOn (N21_3.chart (e.inv s) ∘ o.f) (chartDom o) :=
    hF.2.injOn.comp (ChartCond.f_injOn o hz hns) hmapf
  have hj : ∀ w ∈ chartDom o, e.jCoord s (physF e s o w) = o.f w := fun w hw =>
    N21_3.jCoord_chart hf (hmapf hw)
  have hleft : ∀ w ∈ chartDom o, physInv e s o (physF e s o w) = w := fun w hw => by
    show o.inv (e.jCoord s (physF e s o w)) = w
    rw [hj w hw, ChartCond.inv_f o hz (hns w hw)]
  refine ⟨hd, hinj, hmapx, hj, hleft, fun w hw => ?_⟩
  have hP : o.f w ≠ o.poleImage := by
    intro h
    have h1 := ChartCond.inv_f o hz (hns w hw)
    rw [h] at h1
    have h2 : o.inv o.poleImage = 0 := by
      unfold Opening.inv
      rw [sub_self, div_zero]
    rw [h2] at h1
    have h3 := hw.1
    rw [← h1] at h3
    simp at h3
  have hinvd : DifferentiableAt ℂ o.inv (o.f w) := by
    unfold Opening.inv
    exact ((differentiableAt_id.mul_const _).sub_const _).div
      (differentiableAt_id.sub_const _) (sub_ne_zero.2 hP)
  have hjd := (N21_3.hasDerivAt_jCoord hf (hmapx hw)).differentiableAt
  have hinvd' : DifferentiableAt ℂ o.inv (e.jCoord s (physF e s o w)) := by
    rw [hj w hw]; exact hinvd
  have hfdiff : DifferentiableAt ℂ (physInv e s o) (physF e s o w) := hinvd'.comp _ hjd
  refine ⟨hfdiff, ?_⟩
  have hFd := hd.differentiableAt ((isOpen_chartDom o).mem_nhds hw)
  have hcomp := hfdiff.hasDerivAt.comp w hFd.hasDerivAt
  have hid : (physInv e s o ∘ physF e s o) =ᶠ[𝓝 w] fun z => z := by
    filter_upwards [(isOpen_chartDom o).mem_nhds hw] with z hz'
    exact hleft z hz'
  exact (hcomp.congr_of_eventuallyEq hid.symm).unique (hasDerivAt_id' w)

theorem outer_subset_chartDom {o : Opening} {N : Nest} (hN : N.valid) (hu : o.usable N) :
    points N.outer.inside ⊆ chartDom o := fun w hw =>
  ⟨N4_1.inside_le_hWin hN.2.2.1 hw, fun h => hu.2.2 (h ▸ subset_closure hw)⟩

theorem lift_physF {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s))
    {o : Opening} (hz : 0 < o.z.im) {N : Nest} (hN : N.valid) (hu : o.usable N) :
    Lift (points N.outer.inside) (physF e s o) (physTheta e s o N) := by
  have hg := chart_geom hf hz
  have hS := outer_subset_chartDom hN hu
  have hb := N25_6.opening_sameBranch_specs o N hu
  have hG : IsOpen (points N.outer.inside) := N.outer.inside.isOpen
  refine chart_lift_open (e := e) (s := s) hf (F := physF e s o)
    (δ := Opening.sameBranch N o.f o.a.w)
    (θ := Opening.sameBranch N (deriv o.f) (o.a.w + π / 2)) hG (hg.1.mono hS)
    (fun w hw => hg.2.2.1 (hS hw)) (hb.1.1.mono subset_closure) (fun w hw => ?_)
    ⟨hb.2.1.mono subset_closure, fun w hw => ?_⟩
  · rw [hg.2.2.2.1 w (hS hw)]
    exact hb.1.2.2 w (subset_closure hw)
  · have h : (fun w => e.jCoord s (physF e s o w)) =ᶠ[𝓝 w] o.f := by
      filter_upwards [hG.mem_nhds hw] with z hz'
      exact hg.2.2.2.1 z (hS hz')
    rw [h.deriv_eq]
    exact hb.2.2.2 w (subset_closure hw)

/-! ### What `Travel` gives -/

theorem points_win_ball (c : ℂ) (r : ℝ) : points (win (Metric.ball c r)) = Metric.ball c r :=
  Metric.isOpen_ball.interior_eq

theorem disk_win_ball (c : ℂ) {r : ℝ} (hr : 0 < r) : Disk (win (Metric.ball c r)) :=
  ⟨c, r, hr, points_win_ball c r⟩

theorem insideCompactly_ball (c : ℂ) {r : ℝ} {V : Window} (h : Metric.closedBall c r ⊆ points V) :
    insideCompactly (win (Metric.ball c r)) V := by
  have hc : closure (points (win (Metric.ball c r))) ⊆ Metric.closedBall c r := by
    rw [points_win_ball]
    exact Metric.closure_ball_subset_closedBall
  exact ⟨(isCompact_closedBall c r).of_isClosed_subset isClosed_closure hc, hc.trans h⟩

/-- The statement of `Travel` carried through the physical chart, for all rational disks whose
double lies in the image of `A`. -/
def Carried (k : ℝ) (R : Test) (e : PlaneRay) (s : ℝ) (o : Opening) (N : Nest) (A : Window)
    (g : Fld A) : Prop :=
  ∀ u v r : ℚ, 0 < r →
    Metric.ball (⟨u, v⟩ : ℂ) (2 * r) ⊆ physF e s o '' points A →
    ∀ J : Curve, J.Simple → J.Nontrivial →
      J.trace ⊆ onSphere (win (Metric.ball (⟨u, v⟩ : ℂ) r)) →
      AreaHit R (coordField (win (Metric.ball (⟨u, v⟩ : ℂ) r)) (physInv e s o)
        (fun z => -physTheta e s o N (physInv e s o z)) (chi k) g) J →
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        AreaHit R g ((J.part a b).map (atInfinity (physInv e s o)))

theorem carried_ae {k : ℝ} {R : Test} (ht : Travel k R) {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {o : Opening} (hz : 0 < o.z.im) {N : Nest}
    (hN : N.valid) (hu : o.usable N) {A W : Window} (hA : Disk A) (hW : Disk W)
    (hAM : points A ⊆ points N.middle.inside) (hAW : insideCompactly A W) :
    ∀ᵐ h ∂gffLaw W (fun _ => 0), Carried k R e s o N A (restrictField A h) := by
  have hg := chart_geom hf hz
  have hAO : points A ⊆ points N.outer.inside :=
    hAM.trans (points_subset_of_within hN.2.2.2.2)
  have hAS : points A ⊆ chartDom o := hAO.trans (outer_subset_chartDom hN hu)
  have hΘ := lift_physF hf hz hN hu
  unfold Carried
  refine ae_all_iff.2 fun u => ae_all_iff.2 fun v => ae_all_iff.2 fun r => ?_
  by_cases hr : 0 < r
  swap
  · exact ae_of_all _ fun h h' => absurd h' hr
  set c : ℂ := ⟨u, v⟩ with hc
  by_cases hB : Metric.ball c (2 * r) ⊆ physF e s o '' points A
  swap
  · exact ae_of_all _ fun h _ h' => absurd h' hB
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hfB : ∀ z ∈ Metric.ball c (2 * r), physInv e s o z ∈ points A ∧
      physF e s o (physInv e s o z) = z ∧ DifferentiableAt ℂ (physInv e s o) z ∧
      ArgOf (-physTheta e s o N (physInv e s o z)) (deriv (physInv e s o) z) := by
    intro z hz'
    obtain ⟨w, hw, rfl⟩ := hB hz'
    have hwS := hAS hw
    have h1 := hg.2.2.2.2.1 w hwS
    have h2 := hg.2.2.2.2.2 w hwS
    rw [h1]
    refine ⟨hw, rfl, h2.1, ?_⟩
    have h3 := hΘ.2 w (hAO hw)
    have h4 : deriv (physInv e s o) (physF e s o w) = (deriv (physF e s o) w)⁻¹ :=
      eq_inv_of_mul_eq_one_left h2.2
    rw [h4]
    refine ⟨inv_ne_zero h3.1, ?_⟩
    set d := deriv (physF e s o) w with hd
    have h5 : d = (‖d‖ : ℂ) * cis (physTheta e s o N w) := h3.2
    have h6 : cis (-physTheta e s o N w) = (cis (physTheta e s o N w))⁻¹ := by
      unfold cis
      rw [← Complex.exp_neg]
      congr 1
      push_cast
      ring
    rw [h6, norm_inv]
    push_cast
    conv_lhs => rw [h5]
    rw [mul_inv]
  have hB' : points (win (Metric.ball c (2 * r))) = Metric.ball c (2 * r) := points_win_ball _ _
  have h := ht (win (Metric.ball c r)) A W (disk_win_ball c hr') hA hW hAW
    (win (Metric.ball c (2 * r))) (physInv e s o)
    (fun z => -physTheta e s o N (physInv e s o z))
    (insideCompactly_ball c (by rw [hB']; exact Metric.closedBall_subset_ball (by linarith)))
    (by
      rw [hB']
      exact fun z hz' => (hfB z hz').2.2.1.differentiableWithinAt)
    (by
      rw [hB']
      intro z hz' z' hz'' hzz
      rw [← (hfB z hz').2.1, ← (hfB z' hz'').2.1, hzz])
    (by
      rw [hB']
      exact fun z hz' => (hfB z hz').1)
    (by
      rw [hB']
      refine ⟨?_, fun z hz' => (hfB z hz').2.2.2⟩
      refine (hΘ.1.comp (fun z hz' => (hfB z hz').2.2.1.continuousAt.continuousWithinAt)
        fun z hz' => hAO (hfB z hz').1).neg)
  filter_upwards [h] with x hx _ _
  exact hx

/-! ### The boundary of the half-plane stays outside the image -/

theorem continuousWithinAt_physF {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {o : Opening} (hz : 0 < o.z.im) {p : ℂ}
    (hp : p.im = 0) (hfin : e.inv s (pt (o.f p)) ≠ pole) :
    ContinuousWithinAt (physF e s o) {w | 0 ≤ w.im} p := by
  have hps : p ≠ star o.z := by
    intro h
    have := congrArg Complex.im h
    simp [hp] at this
    linarith
  have hfc : ContinuousAt o.f p := (OpeningLift.hasDerivAt_f o hps).continuousAt
  have hcl : ∀ w : ℂ, ‖w‖ ≤ 1 → pt w ∈ closure (disc : Set Sph) := by
    intro w hw
    have h1 : w ∈ closure D := by
      rw [show closure D = Metric.closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero]
      simpa using hw
    exact map_mem_closure OnePoint.continuous_coe h1 fun z hz' => ⟨z, hz', rfl⟩
  have hpt : Continuous pt := OnePoint.continuous_coe
  have h0 : ContinuousWithinAt (fun w => pt (o.f w)) {w : ℂ | 0 ≤ w.im} p :=
    (hpt.continuousAt.comp hfc).continuousWithinAt
  have h1 : ContinuousWithinAt (fun w => e.inv s (pt (o.f w))) {w : ℂ | 0 ≤ w.im} p := by
    have h2 := hf.1.2 _ (hcl _ (OpeningLift.norm_f_le_one o hz (w := p) (by rw [hp])))
    exact h2.comp (f := fun w => pt (o.f w)) h0
      fun w hw => hcl _ (OpeningLift.norm_f_le_one o hz hw)
  obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 hfin
  have h2 : ContinuousAt value (e.inv s (pt (o.f p))) := by
    rw [← hy, ← OnePoint.isOpenEmbedding_coe.continuousAt_iff]
    exact continuousAt_id
  exact ContinuousAt.comp_continuousWithinAt (f := fun w => e.inv s (pt (o.f w))) h2 h1

theorem physF_boundary_ne {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s))
    {o : Opening} (hz : 0 < o.z.im) {p : ℂ} (hp : p.im = 0) {A : Set ℂ} (hAo : IsOpen A)
    (hAc : IsPreconnected A) (hAS : A ⊆ chartDom o) {w : ℂ} (hw : w ∈ A)
    (hfin : e.inv s (pt (o.f p)) ≠ pole) : physF e s o p ≠ physF e s o w := by
  intro heq
  have hg := chart_geom hf hz
  have hwS := hAS hw
  obtain ⟨ρ, hρ, hρA⟩ := Metric.isOpen_iff.1 hAo w hw
  have hpw : 0 < ‖p - w‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro h
    have := hwS.1
    rw [← h, hp] at this
    exact lt_irrefl _ this
  set δ := min ρ (‖p - w‖ / 2) with hδ
  have hδ0 : 0 < δ := lt_min hρ (by linarith)
  have hBS : Metric.ball w δ ⊆ chartDom o :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans (hρA.trans hAS)
  have hopen : IsOpen (physF e s o '' Metric.ball w δ) := by
    have han : AnalyticOnNhd ℂ (physF e s o) (Metric.ball w δ) :=
      (hg.1.mono hBS).analyticOnNhd Metric.isOpen_ball
    rcases han.is_constant_or_isOpen (convex_ball w δ).isPreconnected with ⟨y, hy⟩ | h
    · exfalso
      have hw' : w + ((δ / 2 : ℝ) : ℂ) ∈ Metric.ball w δ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        linarith
      have h1 := hg.2.1 (hBS hw') (hBS (Metric.mem_ball_self hδ0))
        ((hy _ hw').trans (hy _ (Metric.mem_ball_self hδ0)).symm)
      have h2 : ((δ / 2 : ℝ) : ℂ) = 0 := by simpa using h1
      rw [Complex.ofReal_eq_zero] at h2
      linarith
    · exact h _ subset_rfl Metric.isOpen_ball
  have hmem : physF e s o ⁻¹' (physF e s o '' Metric.ball w δ) ∈ 𝓝[{w | 0 ≤ w.im}] p := by
    refine continuousWithinAt_physF hf hz hp hfin (hopen.mem_nhds ?_)
    rw [heq]
    exact mem_image_of_mem _ (Metric.mem_ball_self hδ0)
  obtain ⟨η, hη, hηs⟩ := Metric.mem_nhdsWithin_iff.1 hmem
  -- an interior point near `p`, away from the pole of the opening
  have hz0 : p ≠ o.z := fun h => by rw [← h, hp] at hz; exact lt_irrefl _ hz
  have hdz : 0 < ‖p - o.z‖ := by rwa [norm_pos_iff, sub_ne_zero]
  set τ := min (min η (‖p - w‖ / 2)) ‖p - o.z‖ / 2 with hτ
  have hτ0 : 0 < τ := by
    have := lt_min (lt_min hη (half_pos hpw)) hdz
    positivity
  have hτη : τ < η := by
    have h1 : min (min η (‖p - w‖ / 2)) ‖p - o.z‖ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
    rw [hτ]; linarith [hτ0]
  have hτw : τ < ‖p - w‖ / 2 := by
    have h1 : min (min η (‖p - w‖ / 2)) ‖p - o.z‖ ≤ ‖p - w‖ / 2 :=
      (min_le_left _ _).trans (min_le_right _ _)
    rw [hτ]; linarith [hτ0]
  have hτz : τ < ‖p - o.z‖ := by
    have h1 : min (min η (‖p - w‖ / 2)) ‖p - o.z‖ ≤ ‖p - o.z‖ := min_le_right _ _
    rw [hτ]; linarith [hτ0]
  set q : ℂ := p + (τ : ℂ) * Complex.I with hq
  have hqp : ‖q - p‖ = τ := by
    rw [hq, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hτ0.le]
  have hqim : q.im = τ := by simp [hq, hp]
  have hqS : q ∈ chartDom o := by
    refine ⟨hqim ▸ hτ0, fun h => ?_⟩
    rw [h, norm_sub_rev] at hqp
    linarith
  have hqm := hηs ⟨by rw [Metric.mem_ball, dist_eq_norm, hqp]; exact hτη,
    show 0 ≤ q.im by rw [hqim]; exact hτ0.le⟩
  obtain ⟨q', hq', hqq⟩ := hqm
  have h1 : q' = q := hg.2.1 (hBS hq') hqS hqq
  rw [h1, Metric.mem_ball, dist_eq_norm] at hq'
  have h2 := norm_sub_le_norm_sub_add_norm_sub p q w
  rw [norm_sub_rev p q, hqp] at h2
  have h3 : δ ≤ ‖p - w‖ / 2 := min_le_right _ _
  linarith

theorem exists_rat_near (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u v : ℚ, ‖(⟨u, v⟩ : ℂ) - z‖ < ε := by
  obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re + ε / 2 by linarith)
  obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn (show z.im - ε / 2 < z.im + ε / 2 by linarith)
  refine ⟨u, v, lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_⟩
  simp only [Complex.sub_re, Complex.sub_im]
  have h1 : |(u : ℝ) - z.re| < ε / 2 := by rw [abs_lt]; constructor <;> linarith
  have h2 : |(v : ℝ) - z.im| < ε / 2 := by rw [abs_lt]; constructor <;> linarith
  linarith

/-! ### The deterministic step -/

theorem isOpen_image_physF {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {o : Opening} (hz : 0 < o.z.im) {A : Set ℂ}
    (hAo : IsOpen A) (hAc : IsPreconnected A) (hAS : A ⊆ chartDom o) :
    IsOpen (physF e s o '' A) := by
  have hg := chart_geom hf hz
  have han : AnalyticOnNhd ℂ (physF e s o) A := (hg.1.mono hAS).analyticOnNhd hAo
  rcases han.is_constant_or_isOpen hAc with ⟨y, hy⟩ | h
  · rcases A.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · simp
    exfalso
    obtain ⟨ρ, hρ, hρA⟩ := Metric.isOpen_iff.1 hAo w hw
    have hw' : w + ((ρ / 2 : ℝ) : ℂ) ∈ A := hρA (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith)
    have h1 := hg.2.1 (hAS hw') (hAS hw) ((hy _ hw').trans (hy _ hw).symm)
    have h2 : ((ρ / 2 : ℝ) : ℂ) = 0 := by simpa using h1
    rw [Complex.ofReal_eq_zero] at h2
    linarith
  · exact h _ subset_rfl hAo

/-- The light seen along the passage `a` in the plane field `h` is carried to the edge curve read
through the opening, in any field whose restrictions obey `Travel`. -/
theorem shines_fromExit {k : ℝ} (hk : flowing k) {R : Test} {e : PlaneRay} (hg : e.generated)
    {s : ℝ} (o : Opening) (N : Nest) (hN : N.valid) (hu : o.usable N)
    (ho : o.a = e.lifted (Seed.flow k 0 0).ρ s)
    {V : Window} (hV0 : 0 ∈ points V) (hVb : Bornology.IsBounded (points V))
    (hmaps : MapsTo (physF e s o) (closure (points N.outer.inside)) (points V))
    (hs : s < e.exitTime V) {U : Window} (hVU : points V ⊆ points U) (h : Fld U)
    (a : Passage) (hoff : a.offset = 0) (hI : ∀ t ≤ e.exitTime V, t ∈ a.I)
    (hpos : ∀ t ≤ e.exitTime V, a.pos t = e.η t) (hc : ContinuousOn a.pos a.I)
    (hloc : ∀ t ∈ a.I, a.localArc t)
    (hzero : ∀ A, QBall A → insideCompactly A U → ∀ t, a.fresh t → a.pos t ∈ points A →
      Visible R (restrictField A h) a t)
    (hsimple : (o.fromExit N (Seed.flow k 0 0) s ((e, h) : ExitPair U)).1.Simple)
    (hQ : ∀ A, QBall A → insideCompactly A N.middle.inside →
      Carried k R e s o N A
        (restrictField A (o.fromExit N (Seed.flow k 0 0) s ((e, h) : ExitPair U)).2)) :
    Shines R (o.fromExit N (Seed.flow k 0 0) s ((e, h) : ExitPair U)) := by
  set p : Seed := Seed.flow k 0 0 with hp
  set r : Radial := e.inward s with hr
  obtain ⟨hW, hv, hl⟩ := MapBack.inward_good_at hg s
  rw [← hr] at hW hv hl
  have hz0 : 0 < o.z.im := by
    obtain ⟨-, hR, h8, -⟩ := hu.1
    linarith
  have hio : points N.inner.inside ⊆ points N.outer.inside :=
    (points_subset_of_within hN.2.2.2.1).trans (points_subset_of_within hN.2.2.2.2)
  have hmo : points N.middle.inside ⊆ points N.outer.inside :=
    points_subset_of_within hN.2.2.2.2
  have hzN : o.z ∉ closure (points N.inner.inside) := fun h' => hu.2.2 (closure_mono hio h')
  have h0 : r.tip 0 = cis o.a.w := by
    rw [hr, ho]
    exact CapExit.inward_tip_zero hg s _
  set T : ℝ≥0 := o.exitClock N r with hT
  have hexit := CapExit.exit_mem o hz0 N hN.1 hv hl hW h0 hzN
  rw [← hT] at hexit
  have hT0 : (0 : ℝ) < T := by
    rcases eq_or_lt_of_le T.2 with h' | h'
    · exfalso
      have hTz : T = 0 := NNReal.eq h'.symm
      rw [hTz, h0, CapTrap.inv_cis_w o hz0] at hexit
      exact CapExit.zero_not_mem_edge hN.1 hexit
    · exact h'
  have hsT : s + (T : ℝ) ≤ e.exitTime V :=
    ExitChainStep.cap_exit_le_exitTime_of_le hg o hz0 N hN.1 hV0 hVb h0
      (hmaps.mono (closure_mono hio) subset_rfl) hs.le
  have htr : ∀ t ≤ T, r.tip t ≠ o.poleImage ∧ o.inv (r.tip t) ∈ closure (points N.inner.inside) :=
    CapTrap.before_exit o hz0 N hN.1 hv hl (h0 ▸ CapTrap.cis_w_ne_poleImage o hz0)
      (by rw [h0, CapTrap.inv_cis_w o hz0]; exact zero_mem_closure_points hN.1)
  -- the opening coordinate of the edge
  set w : ℝ → ℂ := fun x => o.inv (r.tip ((T : ℝ) * x).toNNReal) with hw
  set g : ℝ → Sph := fun x => pt (w x) with hgdef
  have hle : ∀ x ∈ Icc (0 : ℝ) 1, ((T : ℝ) * x).toNNReal ≤ T := fun x hx => by
    rw [Real.toNNReal_le_iff_le_coe]
    exact mul_le_of_le_one_right T.2 hx.2
  have hco : ∀ x ∈ Icc (0 : ℝ) 1, ((((T : ℝ) * x).toNNReal : ℝ≥0) : ℝ) = (T : ℝ) * x :=
    fun x hx => Real.coe_toNNReal _ (mul_nonneg T.2 hx.1)
  have hwc : ContinuousOn w (Icc 0 1) := fun x hx => by
    have h1 : ContinuousAt (fun x : ℝ => r.tip ((T : ℝ) * x).toNNReal) x :=
      ((CapTrap.continuous_tip hv hl).comp
        (continuous_real_toNNReal.comp (continuous_const.mul continuous_id))).continuousAt
    exact ((OpeningLift.continuousAt_inv o (htr _ (hle x hx)).1).comp_of_eq h1
      rfl).continuousWithinAt
  have hgc : ContinuousOn g (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn hwc
  have hstep : ∀ t : ℝ≥0, e.step s t := fun t => by
    have h1 : s ≤ s + (t : ℝ) + 1 := by linarith [t.2]
    obtain ⟨-, -, -, h2⟩ := (hg (s + (t : ℝ) + 1)).2.2.2 s h1
    exact h2 t (by linarith)
  have hFw : ∀ x ∈ Icc (0 : ℝ) 1, physF e s o (w x) = e.η (s + (T : ℝ) * x) := fun x hx => by
    have h1 := MapBack.mapBack_tip o hz0 e s (hstep ((T : ℝ) * x).toNNReal)
      (htr _ (hle x hx)).1
    rw [← hr, hco x hx] at h1
    exact congrArg value h1
  have hgs : (Curve.ofFun g).Simple := hsimple
  have hηc : Continuous e.η := continuous_iff_continuousAt.2 fun u =>
    ((hg (u + 1)).2.2.1).continuousAt (Iic_mem_nhds (by linarith))
  have hginj : InjOn g (Icc 0 1) := by
    refine injOn_of_simple hgc (fun x y hx hy hxy => ?_) hgs
    by_contra hcon
    push Not at hcon
    refine N24_5Ray.not_const_eta hg (a := s + (T : ℝ) * x) (b := s + (T : ℝ) * y)
      (by have := mul_lt_mul_of_pos_left hxy hT0; linarith) fun z hz => ?_
    set u : ℝ := (z - s) / T with hu'
    have hzu : s + (T : ℝ) * u = z := by
      rw [hu']
      field_simp
      ring
    have hux : u ∈ Icc x y := by
      constructor
      · rw [hu', le_div_iff₀ hT0]; nlinarith [hz.1]
      · rw [hu', div_le_iff₀ hT0]; nlinarith [hz.2]
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans hux.1, hux.2.trans hy.2⟩
    have h1 : w u = w x := OnePoint.coe_injective (hcon u hux)
    rw [← hzu, ← hFw u huI, ← hFw x hx, h1]
  have hf : reciprocalDisk (e.trace s) s (e.inv s) := ((hg s).2.2.2 s le_rfl).2.1.1
  have hgeo := chart_geom hf hz0
  have hΘ := lift_physF hf hz0 hN hu
  have hMV : N.middle.inside ≤ N.middle.inside := le_rfl
  -- the edge field is the coordinate field of the plane field
  have hfield : (o.fromExit N p s ((e, h) : ExitPair U)).2 =
      pullAdd N.middle.inside (physF e s o) (fun z => -chi k * physTheta e s o N z) h := by
    show pullAdd N.middle.inside (physF e s o)
      (fun z => o.windowTerm N p.q p.b z - e.chartTerm p s (physF e s o z)) h = _
    refine N14_1.pullAdd_congrOn (fun z _ => rfl) (fun z hz => ?_) h
    exact N25_6.ordinary_opening_field_term hk hf ho hu (hmo hz)
  change Shines R (Curve.ofFun g, (o.fromExit N p s ((e, h) : ExitPair U)).2)
  refine shines_of_local hgc hginj _ fun A hA hAM τ hτ hτA => ?_
  have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.le⟩
  have hAMs : points A ⊆ points N.middle.inside := subset_closure.trans hAM.2
  have hAO : points A ⊆ points N.outer.inside := hAMs.trans hmo
  have hAS : points A ⊆ chartDom o := hAO.trans (outer_subset_chartDom hN hu)
  set w0 := w τ with hw0
  have hw0A : w0 ∈ points A := by
    obtain ⟨y, hy, hyw⟩ := hτA
    have : y = w0 := OnePoint.coe_injective hyw
    exact this ▸ hy
  set v : ℝ := s + (T : ℝ) * τ with hvdef
  have hFw0 : physF e s o w0 = e.η v := hFw τ hτI
  have hAc : IsPreconnected (points A) := by
    obtain ⟨_, _, q, _, hq⟩ := hA
    rw [hq]
    exact (convex_ball _ _).isPreconnected
  have hFA : IsOpen (physF e s o '' points A) :=
    isOpen_image_physF hf hz0 A.isOpen hAc hAS
  have hFAV : physF e s o '' points A ⊆ points V := by
    rintro _ ⟨z, hz, rfl⟩
    exact hmaps (subset_closure (hAO hz))
  obtain ⟨δ0, hδ0, hδ⟩ := Metric.isOpen_iff.1 hFA (e.η v) ⟨w0, hw0A, hFw0⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show δ0 / 8 < δ0 / 4 by linarith)
  have hq0 : (0 : ℝ) < q := lt_trans (by linarith) hq1
  obtain ⟨cu, cv, hcuv⟩ := exists_rat_near (e.η v) (show 0 < δ0 / 16 by linarith)
  set c : ℂ := ⟨cu, cv⟩ with hcdef
  have hdc : dist c (e.η v) < δ0 / 16 := by rw [dist_eq_norm]; exact hcuv
  have hcl2 : Metric.closedBall c (2 * q) ⊆ Metric.ball (e.η v) δ0 := by
    intro z hz
    rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    have := dist_triangle z c (e.η v)
    linarith
  have hcl : Metric.closedBall c q ⊆ Metric.ball (e.η v) δ0 :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hcl2
  have h2A : Metric.ball c (2 * q) ⊆ physF e s o '' points A :=
    (Metric.ball_subset_closedBall.trans hcl2).trans hδ
  have hηvc : e.η v ∈ Metric.ball c q := by
    rw [Metric.mem_ball, dist_comm]
    linarith
  set A' : Window := win (Metric.ball c q) with hA'
  have hA'p : points A' = Metric.ball c q := points_win_ball _ _
  have hA'U : insideCompactly A' U :=
    insideCompactly_ball c ((hcl.trans hδ).trans (hFAV.trans hVU))
  have hA'Q : QBall A' := ⟨cu, cv, q, by exact_mod_cast hq0, hA'p⟩
  have hvT : v < s + (T : ℝ) := by
    have := mul_lt_mul_of_pos_left hτ.2 hT0
    rw [mul_one] at this
    rw [hvdef]
    linarith
  have hsv : s < v := by
    have := mul_pos hT0 hτ.1
    rw [hvdef]
    linarith
  have hvle : v ≤ e.exitTime V := hvT.le.trans hsT
  have hvI : v ∈ a.I := hI v hvle
  have hav : a.pos v = e.η v := hpos v hvle
  -- the point is new at time `v`
  have htrace : ∀ u ≤ s, e.η u ∈ e.trace s := fun u hu => Or.inr ⟨u, hu, rfl⟩
  have hnew : a.pos v ∉ e.trace s := by
    rw [hav, ← hFw0]
    intro hmem
    have h1 := hgeo.2.2.1 (hAS hw0A)
    exact (connectedComponentIn_subset _ _ h1) ⟨_, hmem, rfl⟩
  have hfresh : a.fresh v := by
    have hsub : Icc s v ⊆ a.I := fun u hu => hI u (hu.2.trans hvle)
    refine fresh_of_closed hvI hsv (hloc v hvI) (hc.mono hsub) (fun u hu huv => ?_)
      (N25_1.isCompact_trace_of_cont hηc (hg s).1 s).isClosed
      (fun u _ hus => ?_) hnew
    swap
    · rw [hpos u (hus.trans (hsv.le.trans hvle))]
      exact htrace u hus
    have hule : u ≤ e.exitTime V := hu.2.trans hvle
    rw [hpos u hule, hav] at huv
    rcases eq_or_lt_of_le hu.1 with hus | hus
    · exfalso
      refine hnew ?_
      rw [hav, ← huv, ← hus]
      exact htrace s le_rfl
    set x : ℝ := (u - s) / T with hx'
    have hxu : s + (T : ℝ) * x = u := by
      rw [hx']
      field_simp
      ring
    have hxτ : x ≤ τ := by
      rw [hx', div_le_iff₀ hT0]
      have := hu.2
      rw [hvdef] at this
      linarith
    have hxI : x ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hT0.le, hxτ.trans hτ.2.le⟩
    have hFx : physF e s o (w x) = physF e s o w0 := by
      rw [hFw x hxI, hxu, hFw0, huv]
    have hwx := htr _ (hle x hxI)
    have him : 0 ≤ (w x).im :=
      OpeningLift.im_inv_nonneg o hz0 (MapBack.tip_norm_le_one hv hl _) hwx.1
    have hwz : w x ≠ o.z := fun h' => hzN (h' ▸ hwx.2)
    rcases eq_or_lt_of_le him with h0' | h0'
    · exfalso
      refine physF_boundary_ne hf hz0 h0'.symm A.isOpen hAc hAS hw0A ?_ hFx
      have h1 := MapBack.mapBack_tip o hz0 e s (hstep ((T : ℝ) * x).toNNReal) hwx.1
      rw [← hr] at h1
      change e.inv s (pt (o.f (w x))) = _ at h1
      rw [h1]
      exact OnePoint.coe_ne_infty _
    · have h1 : w x = w0 := hgeo.2.1 ⟨h0', hwz⟩ (hAS hw0A) hFx
      have h2 : x = τ := hginj hxI hτI (congrArg pt h1)
      rw [← hxu, h2]
  have hvA' : a.pos v ∈ points A' := by
    rw [hav, hA'p]
    exact hηvc
  obtain ⟨r1, t1, hr1, ht1, hsubI, hmapD, hinjD, hvol⟩ := hzero A' hA'Q hA'U v hfresh hvA'
  rw [hoff, neg_zero, N21_2.shift_zero_window] at hvol
  set qc : ℝ → Sph := fun x => pt (a.pos (r1 + ((t1 : ℝ) - r1) * x)) with hqc
  have hrt : (r1 : ℝ) < t1 := hr1.trans ht1
  have haff : ∀ x ∈ Icc (0 : ℝ) 1, (r1 : ℝ) + ((t1 : ℝ) - r1) * x ∈ Icc (r1 : ℝ) t1 := by
    intro x hx
    constructor
    · nlinarith [hx.1]
    · nlinarith [hx.2]
  have hqcc : ContinuousOn qc (Icc 0 1) :=
    OnePoint.continuous_coe.comp_continuousOn
      ((hc.mono hsubI).comp (by fun_prop) haff)
  have hqci : InjOn qc (Icc 0 1) := by
    intro x hx y hy hxy
    have h1 := hinjD (haff x hx) (haff y hy) (OnePoint.coe_injective hxy)
    have h2 : (t1 : ℝ) - r1 ≠ 0 := (sub_pos.2 hrt).ne'
    exact mul_left_cancel₀ h2 (by linarith)
  set J : Curve := Curve.ofFun qc with hJ
  have hJp : a.piece r1 t1 = J := rfl
  rw [hJp] at hvol
  obtain ⟨φ, hφ⟩ := run_param hqcc hqci
  rw [← hJ] at hφ
  have hJs : J.Simple := by
    intro x hx y hy hxy
    have h1 := hφ ⟨x, hx⟩
    have h2 := hφ ⟨y, hy⟩
    simp only at h1 h2
    rw [h1, h2] at hxy
    have h3 := hqci (φ ⟨x, hx⟩).2 (φ ⟨y, hy⟩).2 hxy
    exact congrArg Subtype.val (φ.injective (Subtype.ext h3))
  have hJtr : J.trace = qc '' Icc 0 1 := N5_2.trace_ofFun hqcc
  have hJn : J.Nontrivial := by
    show J.trace.Nontrivial
    rw [hJtr]
    refine ⟨qc 0, mem_image_of_mem _ (by simp), qc 1, mem_image_of_mem _ (by simp), fun h' => ?_⟩
    have := hqci (by simp) (by simp) h'
    exact zero_ne_one this
  have hJA : J.trace ⊆ onSphere A' := by
    rw [hJtr]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hmapD (haff x hx), rfl⟩
  -- the light in the opening coordinate
  have hcar := hQ A hA hAM
  have hrestr : restrictField A (o.fromExit N p s ((e, h) : ExitPair U)).2 =
      coordField A (physF e s o) (physTheta e s o N) (chi k) h := by
    rw [hfield]
    exact N21_2.restrictField_pullAdd (W := A) (V := N.middle.inside) hAMs
      (hgeo.1.mono (hmo.trans (outer_subset_chartDom hN hu)))
      (hgeo.2.1.mono (hmo.trans (outer_subset_chartDom hN hu)))
      (fun z hz => hVU (hmaps (subset_closure (hmo hz))))
      (continuousOn_const.mul (hΘ.1.mono hmo)) h
  have hfB : ∀ z ∈ points A', physInv e s o z ∈ points A ∧
      physF e s o (physInv e s o z) = z ∧ DifferentiableAt ℂ (physInv e s o) z := by
    intro z hz
    rw [hA'p] at hz
    obtain ⟨y, hy, rfl⟩ := h2A (Metric.ball_subset_ball (by linarith) hz)
    rw [hgeo.2.2.2.2.1 y (hAS hy)]
    exact ⟨hy, rfl, (hgeo.2.2.2.2.2 y (hAS hy)).1⟩
  have hdown : coordField A' (physInv e s o)
        (fun z => -physTheta e s o N (physInv e s o z)) (chi k)
        (coordField A (physF e s o) (physTheta e s o N) (chi k) h) = restrictField A' h := by
    have h1 := N14_1.coordField_comp_on (U := U) (V := A) (W := A') (f := physF e s o)
      (g := physInv e s o) (j := fun z => z) (a := physTheta e s o N)
      (b := fun z => -physTheta e s o N (physInv e s o z)) (c := fun _ => 0) (chi k)
      (hgeo.1.mono hAS) (hgeo.2.1.mono hAS)
      (fun z hz => hVU (hmaps (subset_closure (hAO hz)))) (hΘ.1.mono hAO)
      (fun z hz => (hfB z hz).2.2.differentiableWithinAt)
      (fun y hy z hz hyz => by rw [← (hfB y hy).2.1, ← (hfB z hz).2.1, hyz])
      (fun z hz => (hfB z hz).1)
      ((hΘ.1.comp (fun z hz => (hfB z hz).2.2.continuousAt.continuousWithinAt)
        fun z hz => hAO (hfB z hz).1).neg)
      (fun z hz => (hfB z hz).2.1) (fun z _ => add_neg_cancel _) h
    rw [h1]
    exact pullAdd_id_gen (subset_closure.trans hA'U.2) _ (fun _ => mul_zero _) h
  have hcar' := hcar cu cv q (by exact_mod_cast hq0) h2A J hJs hJn hJA (by
    rw [hrestr]
    exact (congrArg (fun H => AreaHit R H J) hdown).mpr hvol)
  -- the parameters
  set α : ℝ := (max (((r1 : ℝ) - s) / T) 0 + τ) / 2 with hα
  set β : ℝ := (min (((t1 : ℝ) - s) / T) 1 + τ) / 2 with hβ
  have hm1 : max (((r1 : ℝ) - s) / T) 0 < τ := by
    refine max_lt ?_ hτ.1
    rw [div_lt_iff₀ hT0]
    rw [hvdef] at hr1
    linarith
  have hm2 : τ < min (((t1 : ℝ) - s) / T) 1 := by
    refine lt_min ?_ hτ.2
    rw [lt_div_iff₀ hT0]
    rw [hvdef] at ht1
    linarith
  have hm0 : 0 ≤ max (((r1 : ℝ) - s) / T) 0 := le_max_right _ _
  have hm3 : min (((t1 : ℝ) - s) / T) 1 ≤ 1 := min_le_right _ _
  refine ⟨α, β, by rw [hα]; linarith, by rw [hα]; linarith, by rw [hβ]; linarith,
    by rw [hβ]; linarith, fun α' β' h1 h2 h3 h4 => ?_⟩
  have hα' : max (((r1 : ℝ) - s) / T) 0 < α' := lt_of_lt_of_le (by rw [hα]; linarith) h1
  have hβ' : β' < min (((t1 : ℝ) - s) / T) 1 := lt_of_le_of_lt h4 (by rw [hβ]; linarith)
  have hab : α' < β' := h2.trans h3
  have hα0 : 0 ≤ α' := hm0.trans hα'.le
  have hβ1 : β' ≤ 1 := hβ'.le.trans hm3
  have hlow : (r1 : ℝ) < s + (T : ℝ) * α' := by
    have := (le_max_left _ _).trans_lt hα'
    rw [div_lt_iff₀ hT0] at this
    linarith
  have hhigh : s + (T : ℝ) * β' < t1 := by
    have := lt_of_lt_of_le hβ' (min_le_left _ _)
    rw [lt_div_iff₀ hT0] at this
    linarith
  have hrt0 : (0 : ℝ) < (t1 : ℝ) - r1 := sub_pos.2 hrt
  set P : ℝ := (s + (T : ℝ) * α' - r1) / ((t1 : ℝ) - r1) with hP
  set P' : ℝ := (s + (T : ℝ) * β' - r1) / ((t1 : ℝ) - r1) with hP'
  have hPP : P < P' := by
    rw [hP, hP']
    have := mul_lt_mul_of_pos_left hab hT0
    gcongr
  have hP0 : 0 ≤ P := by
    rw [hP]
    exact div_nonneg (by linarith) hrt0.le
  have hP1 : P' ≤ 1 := by
    rw [hP', div_le_one hrt0]
    linarith
  set iu : unitInterval := φ.symm ⟨P, hP0, hPP.le.trans hP1⟩ with hiu
  set iv : unitInterval := φ.symm ⟨P', hP0.trans hPP.le, hP1⟩ with hiv
  have hiuv : iu < iv := by
    rw [hiu, hiv]
    exact φ.symm.strictMono (show (⟨P, _⟩ : unitInterval) < ⟨P', _⟩ from hPP)
  have hpart := hcar' iu iv iu.2.1 hiuv iv.2.2
  have hφu : ((φ iu : unitInterval) : ℝ) = P := by rw [hiu, φ.apply_symm_apply]
  have hφv : ((φ iv : unitInterval) : ℝ) = P' := by rw [hiv, φ.apply_symm_apply]
  set q2 : ℝ → Sph := fun x => qc (P + (P' - P) * x) with hq2
  have hJpart : J.part iu iv = Curve.ofFun q2 := by
    rw [hJ, part_ofFun_param hqcc hφ hiuv, hφu, hφv]
  have haff2 : ∀ x ∈ Icc (0 : ℝ) 1, P + (P' - P) * x ∈ Icc (0 : ℝ) 1 := by
    intro x hx
    constructor
    · nlinarith [hx.1]
    · nlinarith [hx.2]
  have hq2c : ContinuousOn q2 (Icc 0 1) := hqcc.comp (by fun_prop) haff2
  have hq2i : InjOn q2 (Icc 0 1) := by
    intro x hx y hy hxy
    have h1 := hqci (haff2 x hx) (haff2 y hy) hxy
    have h2 : P' - P ≠ 0 := (sub_pos.2 hPP).ne'
    exact mul_left_cancel₀ h2 (by linarith)
  obtain ⟨ψ, hψ⟩ := run_param hq2c hq2i
  set gg : ℝ → Sph := fun x => g (α' + (β' - α') * x) with hgg
  have haff3 : ∀ x ∈ Icc (0 : ℝ) 1, α' + (β' - α') * x ∈ Icc (0 : ℝ) 1 := by
    intro x hx
    constructor
    · nlinarith [hx.1]
    · nlinarith [hx.2]
  have hggc : ContinuousOn gg (Icc 0 1) := hgc.comp (by fun_prop) haff3
  set ψr : ℝ → ℝ := fun x => (ψ (projIcc (0 : ℝ) 1 zero_le_one x) : ℝ) with hψr
  have hmap : (J.part iu iv).map (atInfinity (physInv e s o)) = Curve.ofFun gg := by
    rw [hJpart]
    have h1 : (Curve.ofFun q2).map (atInfinity (physInv e s o)) = Curve.ofFun (gg ∘ ψr) := by
      unfold Curve.map
      refine CurveSplit.ofFun_congr_I fun ⟨x, hx⟩ => ?_
      have hx1 : ψr x = (ψ ⟨x, hx⟩ : ℝ) := by
        rw [hψr]
        simp only [projIcc_of_mem zero_le_one hx]
      have hy : (ψ ⟨x, hx⟩ : ℝ) ∈ Icc (0 : ℝ) 1 := (ψ ⟨x, hx⟩).2
      have hrun := hψ ⟨x, hx⟩
      simp only at hrun
      simp only [Function.comp_apply, hrun, hx1]
      set y : ℝ := (ψ ⟨x, hx⟩ : ℝ) with hy'
      have hz := haff3 y hy
      set z : ℝ := α' + (β' - α') * y with hz'
      have hzle : s + (T : ℝ) * z ≤ e.exitTime V := by
        have := mul_le_of_le_one_right hT0.le hz.2
        linarith
      have harg : (r1 : ℝ) + ((t1 : ℝ) - r1) * (P + (P' - P) * y) = s + (T : ℝ) * z := by
        rw [hz', hP, hP']
        field_simp
        ring
      have hq2y : q2 y = pt (physF e s o (w z)) := by
        show pt (a.pos ((r1 : ℝ) + ((t1 : ℝ) - r1) * (P + (P' - P) * y))) = _
        rw [harg, hpos _ hzle, hFw z hz]
      have hwz : w z ∈ chartDom o := by
        have hzA : physF e s o (w z) ∈ physF e s o '' points A := by
          have h5 : a.pos ((r1 : ℝ) + ((t1 : ℝ) - r1) * (P + (P' - P) * y)) ∈ points A' :=
            hmapD (haff _ (haff2 y hy))
          rw [harg, hpos _ hzle, ← hFw z hz, hA'p] at h5
          exact h2A (Metric.ball_subset_ball (by linarith) h5)
        obtain ⟨y0, hy0, hFy⟩ := hzA
        have hmem := htr _ (hle z hz)
        have hne : w z ≠ o.z := fun h' => hzN (h' ▸ hmem.2)
        have him : 0 ≤ (w z).im :=
          OpeningLift.im_inv_nonneg o hz0 (MapBack.tip_norm_le_one hv hl _) hmem.1
        rcases eq_or_lt_of_le him with h0' | h0'
        · exfalso
          refine physF_boundary_ne hf hz0 h0'.symm A.isOpen hAc hAS hy0 ?_ hFy.symm
          have h6 := MapBack.mapBack_tip o hz0 e s (hstep ((T : ℝ) * z).toNNReal) hmem.1
          rw [← hr] at h6
          change e.inv s (pt (o.f (w z))) = _ at h6
          rw [h6]
          exact OnePoint.coe_ne_infty _
        · have h6 : y0 = w z := hgeo.2.1 (hAS hy0) ⟨h0', hne⟩ hFy
          exact h6 ▸ hAS hy0
      change OnePoint.map (physInv e s o) (q2 y) = gg y
      rw [hq2y]
      show pt (physInv e s o (physF e s o (w z))) = g z
      rw [hgeo.2.2.2.2.1 _ hwz]
    rw [h1]
    refine N5_2.ofFun_comp hggc (fun x _ => (ψ _).2) ?_ ?_ ?_ ?_
    · exact (continuous_subtype_val.comp
        ((ψ.toHomeomorph.continuous).comp continuous_projIcc)).continuousOn
    · intro x _ y _ hxy
      exact ψ.monotone (monotone_projIcc _ hxy)
    · rw [hψr]
      simp only [projIcc_left]
      have : ψ (⟨0, left_mem_Icc.2 zero_le_one⟩ : unitInterval) = ⊥ := ψ.map_bot
      rw [this]
      rfl
    · rw [hψr]
      simp only [projIcc_right]
      have : ψ (⟨1, right_mem_Icc.2 zero_le_one⟩ : unitInterval) = ⊤ := ψ.map_top
      rw [this]
      rfl
  rw [hmap] at hpart
  exact hpart

end IGBlueprint.Lib.N27_5
