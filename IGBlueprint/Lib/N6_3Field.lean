import IGBlueprint.Lib.N6_3Rest
import IGBlueprint.Lib.N4_7
import IGBlueprint.Lib.N25_2
import SmallGammaGeodesics.CC.Pullback
import SupercriticalConformalCovariance.ZBConformal.Pullback

/-!
# Node 6.3: the field of the chart launch is measurable, and `hrest` along runs

For an injective holomorphic map `f` of a window `V` into `ℍ` with nonvanishing derivative and
a continuous `g`, the pullback `pullAdd V f g h` tests `φ` as `h (P φ) + ∫ g φ` for a fixed
test `P φ`: the conformal push of `φ` onto the open image `f V`, seen as a test of `ℍ`.
The push exists (Leo's `confPushTest`), and any test satisfying the clauses of `PullAdd` is
equal to it. So `h ↦ pullAdd V f g h` is measurable (`measurable_pullAdd`).

With the segment of `N6_3Rest`, this gives `ChartRest` for every Loewner driver
(`chartRest_of`), then the hypothesis `hrest` of `N6_3Arg.hsemi_of_rest` along runs
(`hrest_of`), and node 6.3 from the terminal identification alone (`n6_3_of_hid`).
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N6_3Field

open IGBlueprint N6_3Launch N6_3Arg N6_3Rest

/-! ### The pullback by an injective holomorphic map is measurable -/

section Pull

variable {V : Window} {f : ℂ → ℂ} {g : ℂ → ℝ}

theorem pullAdd_eq (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hH : MapsTo f (points V) IGBlueprint.H) (hd0 : ∀ z ∈ points V, deriv f z ≠ 0)
    (hg : ContinuousOn g (points V)) :
    ∃ P : Test V → HTest, ∀ (h : HField) (φ : Test V),
      pullAdd V f g h φ = h (P φ) + ∫ z, g z * φ z := by
  set Wo : Window := ⟨f '' points V, SmallGammaGeodesics.CC.isOpen_image_conf V.isOpen hd hi⟩
    with hWodef
  have hbij : SupercriticalConformalCovariance.IsConformalBijection f V Wo :=
    ⟨hd, hi.bijOn_image⟩
  have hWo : Wo ≤ hWin := by
    rintro _ ⟨z, hz, rfl⟩
    exact hH hz
  set P : Test V → HTest := fun φ =>
    asTest hWin (SupercriticalConformalCovariance.confPushTest hbij φ) with hPdef
  have hval : ∀ φ y, P φ y = SupercriticalConformalCovariance.confPushTest hbij φ y :=
    fun φ y => N4_7.asTest_apply hWo _ y
  have hinv : ∀ z ∈ points V, Function.invFunOn f (points V) (f z) = z :=
    fun z hz => hi.leftInvOn_invFunOn hz
  have hderiv : ∀ z ∈ points V,
      deriv (Function.invFunOn f (points V)) (f z) = (deriv f z)⁻¹ := by
    intro z hz
    have h := SmallGammaGeodesics.CC.hasDerivAt_leftInv V.isOpen hd hi hinv ⟨z, hz, rfl⟩
    rw [hinv z hz] at h
    exact h.deriv
  have hP2 : ∀ φ : Test V, ∀ z ∈ points V, P φ (f z) * ‖deriv f z‖ ^ 2 = φ z := by
    intro φ z hz
    rw [hval]
    change (Wo : Set ℂ).indicator (fun y => ‖deriv (Function.invFunOn f (points V)) y‖ ^ 2 *
      φ (Function.invFunOn f (points V) y)) (f z) * _ = _
    rw [indicator_of_mem (show f z ∈ (Wo : Set ℂ) from ⟨z, hz, rfl⟩), hderiv z hz, hinv z hz,
      norm_inv]
    have hn : ‖deriv f z‖ ≠ 0 := norm_ne_zero_iff.2 (hd0 z hz)
    field_simp
  have hP1 : ∀ φ : Test V, tsupport (P φ : ℂ → ℝ) ⊆ f '' points V := by
    intro φ
    have he : (P φ : ℂ → ℝ) = SupercriticalConformalCovariance.confPushTest hbij φ :=
      funext (hval φ)
    rw [he]
    exact (SupercriticalConformalCovariance.confPushTest hbij φ).tsupport_subset
  have hspec : ∀ h : HField, PullAdd f g h (pullAdd V f g h) := by
    intro h
    refine Classical.epsilon_spec (p := PullAdd f g h)
      ⟨SupercriticalConformalCovariance.ZBConformal.distPullback hbij (restrictField Wo h) +
        Distribution.ofFun V g volume ⊤, fun φ => ⟨P φ, hP1 φ, hP2 φ, ?_⟩⟩
    show SupercriticalConformalCovariance.ZBConformal.distPullback hbij (restrictField Wo h) φ +
      Distribution.ofFun V g volume ⊤ φ = _
    rw [SupercriticalConformalCovariance.ZBConformal.distPullback_apply,
      N4_7.restrictField_apply hWo,
      Distribution.ofFun_apply (hg.locallyIntegrableOn V.isOpen.measurableSet)]
    congr 1
    congr 1
    funext z
    rw [smul_eq_mul, mul_comm]
  refine ⟨P, fun h φ => ?_⟩
  obtain ⟨ψ, hψs, hψ, hkφ⟩ := hspec h φ
  have hψe : ψ = P φ := by
    ext y
    by_cases hy : y ∈ f '' points V
    · obtain ⟨z, hz, rfl⟩ := hy
      have hn : ‖deriv f z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (hd0 z hz))
      exact mul_right_cancel₀ hn ((hψ z hz).trans (hP2 φ z hz).symm)
    · rw [image_eq_zero_of_notMem_tsupport (fun h' => hy (hψs h')),
        image_eq_zero_of_notMem_tsupport (fun h' => hy (hP1 φ h'))]
  rw [hkφ, hψe]

theorem measurable_pullAdd (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hH : MapsTo f (points V) IGBlueprint.H) (hd0 : ∀ z ∈ points V, deriv f z ≠ 0)
    (hg : ContinuousOn g (points V)) : Measurable (pullAdd V f g : HField → Fld V) := by
  obtain ⟨P, hP⟩ := pullAdd_eq hd hi hH hd0 hg
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  simp only [hP]
  exact (N25_2.measurable_eval (P φ)).add_const _

end Pull

/-! ### The chart launch -/

section Chart

variable {W : ℝ → ℝ} {T : ℝ} {η : ℝ → ℂ} (hη : InteractingSLE.IsLoewnerTrace W η)
  (hW : Continuous W) (hW0 : W 0 = 0) (hT : 0 < T)

include hW hW0 hT in
theorem measurable_localField {M ρ : ℝ} (hg : Good W T M (3 * ρ)) (k u v : ℝ) :
    Measurable fun h : HField => (chartLaunch W T u v).localField (N6_3Nest.semiNest ρ) k h := by
  have hρ : 0 < ρ := by have := hg.1; linarith
  have hsub : halfDisk (2 * ρ) ⊆ halfDisk (3 * ρ) := fun z hz =>
    ⟨hz.1, Metric.ball_subset_ball (by linarith) hz.2⟩
  have hpts : points (N6_3Nest.semiNest ρ).middle.inside = halfDisk (2 * ρ) :=
    points_hCap (2 * ρ)
  change Measurable (pullAdd (N6_3Nest.semiNest ρ).middle.inside (hc W T)
    (fun z => -chi k * argL W T z))
  refine measurable_pullAdd ?_ ?_ ?_ ?_ ?_ <;> rw [hpts]
  · exact (differentiableOn_hc hW hT hg).mono hsub
  · exact (injOn_hc hW hW0 hT hg).mono fun z hz => mem_K_of_halfDisk (hsub hz)
  · exact (mapsTo_hc hW hT hg).mono_left hsub
  · intro y hy
    have hy3 := hsub hy
    have hy0 := ne_zero_of_halfDisk hy3
    have hu : -y⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hy0)
    have hf0 := fwdMap_ne hg hy0 (mem_K_of_halfDisk hy3)
    rw [(hasDerivAt_hc hW hT hg hy3).deriv]
    exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ hu)) (pow_ne_zero _ hf0)
  · exact (continuousOn_const.mul (continuousOn_argL hW hW0 hT hg)).mono hsub

include hη hW hW0 hT in
/-- **`ChartRest` for every Loewner driver.** -/
theorem chartRest_of {k : ℝ} (hk : 0 < k) {u v : ℝ} (hu : -2 < u) (hv : -2 < v) :
    ChartRest k u v W T (N6_3Inv.uzChart W T) := by
  intro M ρ hg
  have hρ : 0 < ρ := by have := hg.1; linarith
  refine ⟨?_, stub_eq hη hW hW0 hT hg hρ hu hv⟩
  have hwo : (Word.adjacent u v).ordered := (N37_3.adjacent_ready hu hv).1
  have hE := (isCompact_edgeImg hη hW hW0 hT hg hρ hu hv).isClosed
  have hm : Measurable fun c : Curve => (c.through (edgeImg W T ρ)).map (psi W T) :=
    (N61_1.measurable_cmap (continuous_psi hη hW hW0 hT)).comp (N37_3.measurable_through hE)
  have hseg : AEMeasurable (fun x : Curve × HField =>
      (chartLaunch W T u v).segment (N6_3Nest.semiNest ρ) x.1) (paired k (Word.adjacent u v)) := by
    refine (hm.comp measurable_fst).aemeasurable.congr ?_
    filter_upwards [N37_3.ae_paired_geom hk hwo] with x hx
    exact (segment_eq hη hW hW0 hT hg hρ hu hv hx.1 hx.2).symm
  exact hseg.prodMk ((measurable_localField hW hW0 hT hg k u v).comp measurable_snd).aemeasurable

end Chart

/-- **The hypothesis `hrest` of `N6_3Arg.hsemi_of_rest`, along runs.** -/
theorem hrest_of {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) :
    ∀ t : ℝ≥0, 0 < t → N6_3.RunAe k w fun a =>
      ChartRest k (w.total .right) (w.total .left) a.toDrive.realDriver t
        (N6_3Inv.uzChart a.toDrive.realDriver t) := by
  intro t ht e X hR hlaw
  have hl : ∀ᵐ ω ∂e.law, (X ω).life = ⊤ := by
    have h := N6_3.ae_life_legal hk hw
    rw [← hlaw] at h
    exact ae_of_ae_map hR.1.aemeasurable h
  obtain ⟨-, ⟨F, B, hEv⟩, hae⟩ := hR
  filter_upwards [hEv.2.2.2.2.2, hae, hl] with ω hp hfg hlω
  have hγ : InteractingSLE.IsGeneratingTrace (X ω).W ⊤ (X ω).η := by
    have h := hfg.2.1
    rwa [hlω] at h
  have hcW : Continuous (X ω).toDrive.realDriver := hfg.1.1.comp continuous_real_toNNReal
  have hW0 : (X ω).toDrive.realDriver 0 = 0 := by
    show (X ω).W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero]
    exact hp.1
  exact chartRest_of (InteractingSLE.isLoewnerTrace_of_isGeneratingTrace hγ) hcW hW0
    (NNReal.coe_pos.2 ht) hk (N6_3.total_gt hw .right) (N6_3.total_gt hw .left)

/-- **Node 6.3 from the terminal identification.** -/
theorem n6_3_of_hid (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal)
    (hid : ∀ w' : Word, w'.legal → N6_3.TermIdent k w') :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) :=
  N6_3Nest.n6_3_of_hid_semi k w hk hw hid (hsemi_of_rest hw (hrest_of hk.1 hw))

end IGBlueprint.Lib.N6_3Field
