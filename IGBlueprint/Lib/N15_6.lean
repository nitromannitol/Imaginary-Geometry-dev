import IGBlueprint.Arms
import IGBlueprint.Lib.N37_3Stage
import IGBlueprint.Lib.N2_3Stage
import IGBlueprint.Lib.N2_6Core
import IGBlueprint.Lib.N2_3Write
import IGBlueprint.Lib.N9_5M
import SupercriticalConformalCovariance.ZBConformal.GFFLaw
import InteractingSLE.Impl.ForceBoundaryData
import IGBlueprint.Lib.N5_3

/-!
# Node 15.6: the outgoing arm in the strip

IG.tex 7362-7384. The strip field pulled back to `H` by `x ↦ z + log(1+x)/π`, plus
`χ(π/2 + arg(1+x))`, is the field of the outgoing word; its graph path is the chordal path of
that word.

* `coupled_fst`: the stage marginal of the IG I coupling is the stage law (uniqueness in law,
  node 2.3).
* `exists_fieldGraph`: the coupling has a measurable path graph (the stage graph of node 37.3,
  read through the measurable path map).
* `hasLawOn_graphPath`: under the field law of an ordered word, the graph path has the chordal
  law of that word.
* `outgoing_ordered`: the outgoing word is ordered.
* `n15_6_of`: node 15.6 from the law of the pulled back strip field and the landing statement.
* `isConformalBijection_sf`: the strip map `sf z x = z + log(1+x)/π` is a conformal bijection
  from `H` onto the unit strip, with inverse `w ↦ exp(π(w-z)) - 1`.
* `hasLawOn_pull`: conformal transport of the zero boundary field (Leo's
  `ZBConformal.isZBGFFProcess_pullProcess`): the strip field of mean `m`, pulled back plus `g`,
  has the field law on `H` of mean `m ∘ sf + g`.
* `pulled_mean`: that mean is `-λ' + χπ/2 + (2λ'/π) arg(1+x)`.
* `n15_6_of_mean`: node 15.6 from the closed form of the outgoing mean and the landing statement.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N15_6

open IGBlueprint IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric sph_secondCountable

/-! ### The graph path of an ordered word -/

/-- **The stage marginal of the coupled law is the stage law.** -/
theorem coupled_fst {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    (coupled k w).map Prod.fst = stageLaw k w := by
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hP, hC, -⟩, hae⟩, hXh, hlaw⟩ := N37_3.coupled_spec hk hw
  have hS : IsStageLaw k w (e.law.map X) :=
    ⟨e, X, ⟨hXm, ⟨F, B, hP, hC.1⟩, hae⟩, hXm.aemeasurable, rfl⟩
  rw [← hlaw, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hXh]
  exact N2_3.isStageLaw_unique hk hw hS (N2_6.isStageLaw_stageLaw hk hw)

open PathMeasurable in
/-- **The coupling has a measurable path graph.** -/
theorem exists_fieldGraph {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∃ G, FieldGraph k w G := by
  obtain ⟨S, hSm, hS⟩ := N37_3Stage.exists_stageGraph hk hw
  have hm : Measurable fun g : HField => Curve.ofRaw (raw (S g)) := measurable_path'.comp hSm
  refine ⟨fun g => Curve.ofRaw (raw (S g)), hm, ?_⟩
  unfold paired
  refine (ae_map_iff (p := fun y : Curve × HField => Curve.ofRaw (raw (S y.2)) = y.1)
    (N37_3.aemeasurable_pathPair hk hw)
    (measurableSet_eq_fun (hm.comp measurable_snd) measurable_fst)).2 ?_
  filter_upwards [hS, N37_3.ae_good2 hk hw] with a ha hg
  show Curve.ofRaw (raw (S a.2)) = a.1.path
  rw [ha, path_eq_raw hg.1]

theorem fieldGraph_graphPath {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    FieldGraph k w (graphPath k w) :=
  Classical.epsilon_spec (exists_fieldGraph hk hw)

open PathMeasurable in
/-- The path marginal of the paired law is the chordal law. -/
theorem paired_fst {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    (paired k w).map Prod.fst = chordal k w := by
  have hR : Measurable fun a : Stage => Curve.ofRaw (raw a) := measurable_path'
  have e1 : (paired k w).map Prod.fst =
      (coupled k w).map fun a : Stage × HField => Curve.ofRaw (raw a.1) := by
    unfold paired
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      (N37_3.aemeasurable_pathPair hk hw)]
    refine Measure.map_congr ?_
    filter_upwards [N37_3.ae_good2 hk hw] with a ha
    show a.1.path = Curve.ofRaw (raw a.1)
    exact path_eq_raw ha.1
  have hg : ∀ᵐ a ∂stageLaw k w, a ∈ good := by
    rw [← coupled_fst hk hw]
    refine (ae_map_iff measurable_fst.aemeasurable measurableSet_good).2 ?_
    filter_upwards [N37_3.ae_good2 hk hw] with a ha
    exact ha.1
  have e2 : chordal k w = (stageLaw k w).map fun a => Curve.ofRaw (raw a) := by
    unfold chordal
    refine Measure.map_congr ?_
    filter_upwards [hg] with a ha
    exact path_eq_raw ha
  rw [e1, e2, ← coupled_fst hk hw, Measure.map_map hR measurable_fst]
  rfl

/-- **The graph path has the chordal law** under the field law of an ordered word. -/
theorem hasLawOn_graphPath {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    HasLawOn (w.field k) (graphPath k w) (chordal k w) := by
  obtain ⟨hGm, hG⟩ := fieldGraph_graphPath hk hw
  refine ⟨hGm.aemeasurable, ?_⟩
  rw [← N37_3.paired_snd hk hw, Measure.map_map hGm measurable_snd, ← paired_fst hk hw]
  exact Measure.map_congr (hG.mono fun p hp => hp)

/-! ### The outgoing word -/

theorem outgoing_ordered (k : ℝ) : (outgoing k).ordered := by
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j _ => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [Word.xL, outgoing]
  · fin_cases i <;> simp [Word.xL, outgoing]
  · fin_cases i; fin_cases j; exact le_rfl
  · fin_cases i; simp [Word.xR, outgoing]

theorem dual_pos {K : ℝ} (hK : narrow K) : 0 < dual K := by
  unfold dual
  exact div_pos (by norm_num) (by linarith [hK.1])

/-! ### Node 15.6 from its two parts -/

/-- **Node 15.6** from the law of the pulled back strip field and the landing statement. -/
theorem n15_6_of (K : ℝ) (hK : narrow K) (z : ℝ)
    (hpull : HasLawOn (stripGff (dual K))
      (pullAdd hWin (fun x : ℂ => (z : ℂ) + Complex.log (1 + x) / π)
        (fun x => chi (dual K) * (π / 2 + (1 + x).arg)))
      ((outgoing (dual K)).field (dual K)))
    (hland : ∀ᵐ c ∂chordal (dual K) (outgoing (dual K)), landed c) :
    HasLawOn (stripGff (dual K)) (stripFlow (dual K) z) (chordal (dual K) (outgoing (dual K))) ∧
      ∀ᵐ c ∂chordal (dual K) (outgoing (dual K)), landed c := by
  refine ⟨?_, hland⟩
  obtain ⟨hGm, hG⟩ := hasLawOn_graphPath (dual_pos hK) (outgoing_ordered (dual K))
  obtain ⟨hFm, hF⟩ := hpull
  have hGm' : Measurable (graphPath (dual K) (outgoing (dual K))) :=
    (fieldGraph_graphPath (dual_pos hK) (outgoing_ordered (dual K))).1
  refine ⟨hGm'.comp_aemeasurable hFm, ?_⟩
  have e : stripFlow (dual K) z = graphPath (dual K) (outgoing (dual K)) ∘
      pullAdd hWin (fun x : ℂ => (z : ℂ) + Complex.log (1 + x) / π)
        (fun x => chi (dual K) * (π / 2 + (1 + x).arg)) := rfl
  rw [e, ← AEMeasurable.map_map_of_aemeasurable hGm'.aemeasurable hFm, hF, hG]

/-! ### The strip map -/

open SupercriticalConformalCovariance (IsConformalBijection confPushTest)

/-- The strip coordinate of node 15.6, from `H` onto the unit strip. -/
def sf (z : ℝ) (x : ℂ) : ℂ := (z : ℂ) + Complex.log (1 + x) / π

/-- Its inverse. -/
def sfInv (z : ℝ) (w : ℂ) : ℂ := Complex.exp (π * (w - z)) - 1

theorem isOpen_strip : IsOpen {w : ℂ | w.im ∈ Ioo 0 1} :=
  isOpen_Ioo.preimage Complex.continuous_im

theorem points_unitHeight : points UnitHeight = {w : ℂ | w.im ∈ Ioo 0 1} :=
  interior_eq_iff_isOpen.2 isOpen_strip

theorem pi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero

theorem im_one_add (x : ℂ) : (1 + x).im = x.im := by simp

theorem one_add_ne {x : ℂ} (hx : 0 < x.im) : 1 + x ≠ 0 := fun h => by
  have := congrArg Complex.im h
  rw [im_one_add, Complex.zero_im] at this
  exact hx.ne' this

theorem slit_of {x : ℂ} (hx : 0 < x.im) : 1 + x ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inr (by rw [im_one_add]; exact hx.ne'))

theorem arg_pos' {x : ℂ} (hx : 0 < x.im) : 0 < (1 + x).arg := by
  rcases (Complex.arg_nonneg_iff.2 (by rw [im_one_add]; exact hx.le)).eq_or_lt with h | h
  · exact absurd (Complex.arg_eq_zero_iff.1 h.symm).2 (by rw [im_one_add]; exact hx.ne')
  · exact h

theorem arg_lt_pi' {x : ℂ} (hx : 0 < x.im) : (1 + x).arg < π :=
  Complex.arg_lt_pi_iff.2 (Or.inr (by rw [im_one_add]; exact hx.ne'))

theorem im_sf (z : ℝ) (x : ℂ) : (sf z x).im = (1 + x).arg / π := by
  simp [sf, Complex.div_ofReal_im, Complex.log_im]

theorem sf_mem {z : ℝ} {x : ℂ} (hx : 0 < x.im) : (sf z x).im ∈ Ioo 0 1 := by
  rw [im_sf]
  exact ⟨div_pos (arg_pos' hx) Real.pi_pos, (div_lt_one Real.pi_pos).2 (arg_lt_pi' hx)⟩

theorem one_add_sfInv (z : ℝ) (w : ℂ) : 1 + sfInv z w = Complex.exp (π * (w - z)) := by
  unfold sfInv
  ring

theorem im_mul_sub (z : ℝ) (w : ℂ) : ((π : ℂ) * (w - z)).im = π * w.im := by
  simp

theorem sfInv_im_pos {z : ℝ} {w : ℂ} (hw : w.im ∈ Ioo 0 1) : 0 < (sfInv z w).im := by
  have h1 : (sfInv z w).im = (1 + sfInv z w).im := (im_one_add _).symm
  rw [h1, one_add_sfInv, Complex.exp_im, im_mul_sub]
  refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hw.1) ?_)
  nlinarith [Real.pi_pos, hw.2]

theorem sf_sfInv {z : ℝ} {w : ℂ} (hw : w.im ∈ Ioo 0 1) : sf z (sfInv z w) = w := by
  unfold sf
  rw [one_add_sfInv, Complex.log_exp]
  · have e : (π : ℂ) * (w - z) / π = w - z := by field_simp [pi_ne]
    rw [e]
    ring
  · rw [im_mul_sub]
    nlinarith [Real.pi_pos, hw.1]
  · rw [im_mul_sub]
    nlinarith [Real.pi_pos, hw.2]

theorem sfInv_sf {z : ℝ} {x : ℂ} (hx : 0 < x.im) : sfInv z (sf z x) = x := by
  unfold sfInv sf
  have e : (π : ℂ) * ((z : ℂ) + Complex.log (1 + x) / π - z) = Complex.log (1 + x) := by
    field_simp [pi_ne]
    ring
  rw [e, Complex.exp_log (one_add_ne hx)]
  ring

theorem hasDerivAt_sf (z : ℝ) {x : ℂ} (hx : 0 < x.im) :
    HasDerivAt (sf z) (1 / (1 + x) / π) x :=
  ((((hasDerivAt_id' x).const_add 1).clog (slit_of hx)).div_const (π : ℂ)).const_add (z : ℂ)

theorem hasDerivAt_sfInv (z : ℝ) (w : ℂ) :
    HasDerivAt (sfInv z) (Complex.exp (π * (w - z)) * (π * 1)) w :=
  ((((hasDerivAt_id' w).sub_const (z : ℂ)).const_mul (π : ℂ)).cexp).sub_const 1

theorem sf_crit (z : ℝ) : ∀ x ∈ points hWin, deriv (sf z) x ≠ 0 := fun x hx => by
  rw [(hasDerivAt_sf z hx).deriv]
  exact div_ne_zero (one_div_ne_zero (one_add_ne hx)) pi_ne

/-- **The strip map is a conformal bijection** from `H` onto the unit strip. -/
theorem isConformalBijection_sf (z : ℝ) : IsConformalBijection (sf z) hWin UnitHeight := by
  refine ⟨fun x hx => (hasDerivAt_sf z hx).differentiableAt.differentiableWithinAt,
    fun x hx => ?_, fun a ha b hb hab => ?_, fun w hw => ?_⟩
  · show sf z x ∈ points UnitHeight
    rw [points_unitHeight]
    exact sf_mem hx
  · rw [← sfInv_sf (z := z) ha, hab, sfInv_sf hb]
  · have hw' : w ∈ points UnitHeight := hw
    rw [points_unitHeight] at hw'
    exact ⟨sfInv z w, sfInv_im_pos hw', sf_sfInv hw'⟩

theorem image_sf (z : ℝ) : sf z '' points hWin = points UnitHeight := by
  rw [points_unitHeight]
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact sf_mem hx
  · intro hw
    exact ⟨sfInv z w, sfInv_im_pos hw, sf_sfInv hw⟩

theorem invFunOn_sf {z : ℝ} {w : ℂ} (hw : w.im ∈ Ioo 0 1) :
    Function.invFunOn (sf z) (points hWin) w = sfInv z w := by
  have hex : ∃ a ∈ points hWin, sf z a = w := ⟨sfInv z w, sfInv_im_pos hw, sf_sfInv hw⟩
  have h1 : 0 < (Function.invFunOn (sf z) (points hWin) w).im := Function.invFunOn_mem hex
  rw [← sfInv_sf (z := z) h1, Function.invFunOn_eq hex]

/-- The pushed test along the strip map. -/
theorem confPush_sf (z : ℝ) (φ : Test hWin) {x : ℂ} (hx : 0 < x.im) :
    confPushTest (isConformalBijection_sf z) φ (sf z x) * ‖deriv (sf z) x‖ ^ 2 = φ x := by
  have hs : (sf z x).im ∈ Ioo 0 1 := sf_mem hx
  have hm : sf z x ∈ points UnitHeight := by
    rw [points_unitHeight]
    exact hs
  have he : Function.invFunOn (sf z) (points hWin) =ᶠ[𝓝 (sf z x)] sfInv z :=
    Filter.eventuallyEq_of_mem (isOpen_strip.mem_nhds hs) fun y hy => invFunOn_sf hy
  change (points UnitHeight).indicator (fun y => ‖deriv (Function.invFunOn (sf z) (points hWin)) y‖ ^ 2 *
    φ (Function.invFunOn (sf z) (points hWin) y)) (sf z x) * _ = _
  rw [indicator_of_mem hm, he.deriv_eq, invFunOn_sf hs, sfInv_sf hx, (hasDerivAt_sfInv z _).deriv,
    (hasDerivAt_sf z hx).deriv]
  have h1 : Complex.exp (π * (sf z x - z)) = 1 + x := by
    rw [← one_add_sfInv, sfInv_sf hx]
  rw [h1]
  have h2 : (1 + x) * (π * 1) * (1 / (1 + x) / π) = 1 := by
    field_simp [one_add_ne hx, pi_ne]
  calc ‖(1 + x) * (π * 1)‖ ^ 2 * φ x * ‖1 / (1 + x) / π‖ ^ 2
      = ‖(1 + x) * (π * 1) * (1 / (1 + x) / π)‖ ^ 2 * φ x := by
        rw [norm_mul ((1 + x) * (π * 1)) (1 / (1 + x) / π)]
        ring
    _ = φ x := by rw [h2, norm_one]; ring

/-! ### The pulled back field -/

theorem pullAdd_sf_spec (z : ℝ) {g : ℂ → ℝ} (hg : ContinuousOn g (points hWin))
    (h : Fld UnitHeight) : PullAdd (sf z) g h (pullAdd hWin (sf z) g h) := by
  refine Classical.epsilon_spec (p := PullAdd (sf z) g h)
    ⟨SupercriticalConformalCovariance.ZBConformal.distPullback (isConformalBijection_sf z) h +
      Distribution.ofFun hWin g volume ⊤, fun φ => ⟨confPushTest (isConformalBijection_sf z) φ,
        ?_, fun x hx => confPush_sf z φ hx, ?_⟩⟩
  · rw [image_sf]
    exact (confPushTest (isConformalBijection_sf z) φ).tsupport_subset
  · show h _ + Distribution.ofFun hWin g volume ⊤ φ = _
    rw [Distribution.ofFun_apply (hg.locallyIntegrableOn hWin.isOpen.measurableSet)]
    congr 1
    congr 1
    funext x
    rw [smul_eq_mul, mul_comm]

theorem pullAdd_sf_apply (z : ℝ) {g : ℂ → ℝ} (hg : ContinuousOn g (points hWin))
    (h : Fld UnitHeight) (φ : Test hWin) :
    pullAdd hWin (sf z) g h φ = h (confPushTest (isConformalBijection_sf z) φ) + ∫ x, g x * φ x := by
  obtain ⟨ψ, hψs, hψ, he⟩ := pullAdd_sf_spec z hg h φ
  have hs : tsupport (confPushTest (isConformalBijection_sf z) φ) ⊆ sf z '' points hWin := by
    rw [image_sf]
    exact (confPushTest (isConformalBijection_sf z) φ).tsupport_subset
  rw [he, N9_5.push_unique (sf_crit z) φ hψs hs hψ fun x hx => confPush_sf z φ hx]

theorem measurable_pullAdd_sf (z : ℝ) {g : ℂ → ℝ} (hg : ContinuousOn g (points hWin)) :
    Measurable (pullAdd hWin (sf z) g : Fld UnitHeight → HField) :=
  N9_5.measurable_pullAdd (sf_crit z) fun h => ⟨_, pullAdd_sf_spec z hg h⟩

theorem integrable_mul_test {f : ℂ → ℝ} (hf : ContinuousOn f (points hWin)) (φ : Test hWin) :
    Integrable fun x => f x * φ x := by
  have hI : IntegrableOn (fun x => f x * φ x) (tsupport φ) :=
    ((hf.mono φ.tsupport_subset).mul φ.continuous.continuousOn).integrableOn_compact
      φ.hasCompactSupport.isCompact
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 hI
  by_contra hns
  exact hx (by simp only [image_eq_zero_of_notMem_tsupport hns, mul_zero])

theorem unitHeight_adm : LQGMetric.ZBAdmissible UnitHeight :=
  LQGMetric.zbAdmissible_of_subset_H fun w hw => by
    have hw' : w ∈ points UnitHeight := hw
    rw [points_unitHeight] at hw'
    exact (show w.im ∈ Ioo 0 1 from hw').1

/-- **Conformal transport of the strip field**: the strip field of mean `m`, pulled back by the
strip map plus `g`, is the field on `H` of mean `m ∘ sf + g`. -/
theorem hasLawOn_pull (z : ℝ) {m g : ℂ → ℝ} (hm : ContinuousOn m (points UnitHeight))
    (hg : ContinuousOn g (points hWin)) :
    HasLawOn (gffLaw UnitHeight m) (pullAdd hWin (sf z) g)
      (gffLaw hWin fun x => m (sf z x) + g x) := by
  have hF := isConformalBijection_sf z
  have hmeas := measurable_pullAdd_sf z hg
  have hms : ContinuousOn (fun x => m (sf z x)) (points hWin) := by
    refine hm.comp (fun x hx => (hasDerivAt_sf z hx).continuousAt.continuousWithinAt) ?_
    intro x hx
    show sf z x ∈ points UnitHeight
    rw [points_unitHeight]
    exact sf_mem hx
  have hloc : LocallyIntegrableOn (fun x => m (sf z x) + g x) (points hWin) :=
    (hms.add hg).locallyIntegrableOn hWin.isOpen.measurableSet
  obtain ⟨hP, -, hZ⟩ := N25_2.gff_gffLaw unitHeight_adm
    (hm.locallyIntegrableOn UnitHeight.isOpen.measurableSet)
  have hZ' := SupercriticalConformalCovariance.ZBConformal.isZBGFFProcess_pullProcess hF hZ
  have hG : GFF (gffLaw UnitHeight m) (pullAdd hWin (sf z) g) (fun x => m (sf z x) + g x) := by
    refine ⟨hP, hmeas, ?_⟩
    convert hZ' using 2 with φ
    funext T
    rw [pullAdd_sf_apply z hg]
    unfold SupercriticalConformalCovariance.ZBConformal.pullProcess
    beta_reduce
    rw [SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest]
    have e : ∫ x, (m (sf z x) + g x) * φ x = (∫ x, m (sf z x) * φ x) + ∫ x, g x * φ x := by
      rw [← integral_add (integrable_mul_test hms φ) (integrable_mul_test hg φ)]
      congr 1
      funext x
      ring
    rw [e]
    simp only [id_eq]
    ring
  exact ⟨hmeas.aemeasurable, N37_3.map_eq_gffLaw hloc hG⟩

/-- The field law depends only on the mean inside the window. -/
theorem gffLaw_congr {U : Window} {m m' : ℂ → ℝ} (h : ∀ x ∈ points U, m x = m' x) :
    gffLaw U m = gffLaw U m' := by
  have e : ∀ φ : Test U, ∫ x, m x * φ x = ∫ x, m' x * φ x := fun φ => by
    congr 1
    funext x
    by_cases hx : x ∈ points U
    · rw [h x hx]
    · have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (φ.tsupport_subset hm)
      rw [this, mul_zero, mul_zero]
  unfold gffLaw GFF
  simp_rw [e]

/-- The pulled back mean of the strip field. -/
theorem pulled_mean (k z : ℝ) (x : ℂ) :
    (-lp k + (sf z x).im * (2 * lp k - π * chi k)) + chi k * (π / 2 + (1 + x).arg) =
      -lp k + chi k * π / 2 + 2 * lp k / π * (1 + x).arg := by
  rw [im_sf]
  field_simp
  ring

theorem continuousOn_g (k : ℝ) :
    ContinuousOn (fun x : ℂ => chi k * (π / 2 + (1 + x).arg)) (points hWin) := by
  intro x hx
  have hc : ContinuousAt (fun y : ℂ => (1 + y).arg) x :=
    (Complex.continuousAt_arg (slit_of hx)).comp (f := fun y : ℂ => 1 + y)
      (continuous_const.add continuous_id).continuousAt
  exact (continuousAt_const.mul (continuousAt_const.add hc)).continuousWithinAt

/-- **The pulled back strip field has the field law of the outgoing word**, given the mean of
the outgoing word in closed form. -/
theorem hasLawOn_strip (K : ℝ) (z : ℝ)
    (hmean : ∀ x : ℂ, 0 < x.im → (outgoing (dual K)).mean (dual K) x =
      -lp (dual K) + chi (dual K) * π / 2 + 2 * lp (dual K) / π * (1 + x).arg) :
    HasLawOn (stripGff (dual K))
      (pullAdd hWin (fun x : ℂ => (z : ℂ) + Complex.log (1 + x) / π)
        (fun x => chi (dual K) * (π / 2 + (1 + x).arg)))
      ((outgoing (dual K)).field (dual K)) := by
  have hm : ContinuousOn (fun w : ℂ => -lp (dual K) + w.im * (2 * lp (dual K) - π * chi (dual K)))
      (points UnitHeight) :=
    (continuous_const.add (Complex.continuous_im.mul continuous_const)).continuousOn
  have h := hasLawOn_pull z hm (continuousOn_g (dual K))
  refine ⟨h.1, h.2.trans (gffLaw_congr fun x hx => ?_)⟩
  rw [pulled_mean]
  exact (hmean x hx).symm

/-- **Node 15.6** from the closed form of the outgoing mean and the landing statement. -/
theorem n15_6_of_mean (K : ℝ) (hK : narrow K) (z : ℝ)
    (hmean : ∀ x : ℂ, 0 < x.im → (outgoing (dual K)).mean (dual K) x =
      -lp (dual K) + chi (dual K) * π / 2 + 2 * lp (dual K) / π * (1 + x).arg)
    (hland : ∀ᵐ c ∂chordal (dual K) (outgoing (dual K)), landed c) :
    HasLawOn (stripGff (dual K)) (stripFlow (dual K) z) (chordal (dual K) (outgoing (dual K))) ∧
      ∀ᵐ c ∂chordal (dual K) (outgoing (dual K)), landed c :=
  n15_6_of K hK z (hasLawOn_strip K z hmean) hland

/-! ### The mean of the outgoing word in closed form -/

section Mean

open InteractingSLE.Impl (jumpExt)

/-- The closed form of the outgoing mean. -/
def outMean (k : ℝ) (x : ℂ) : ℝ := -lp k + chi k * π / 2 + 2 * lp k / π * (1 + x).arg

theorem outMean_eq (k : ℝ) : outMean k =
    fun x => (-lp k + chi k * π / 2) + 2 * lp k * (1 - jumpExt (-1) x) := by
  funext x
  rw [InteractingSLE.Impl.jumpExt_eq]
  have e : x - ((-1 : ℝ) : ℂ) = 1 + x := by
    push_cast
    ring
  rw [e]
  unfold outMean
  field_simp
  ring

theorem sqrt_dual {k : ℝ} (hk : 0 < k) : √(dual k) = 4 / √k := by
  unfold dual
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 16), show (16 : ℝ) = 4 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]

theorem lp_eq {k : ℝ} (hk : 0 < k) : lp k = π * √k / 4 := by
  have hs := Real.sqrt_pos.2 hk
  simp only [lp, lam, InteractingSLE.sleLambda]
  rw [sqrt_dual hk]
  field_simp

/-- The sums over the left marks of the outgoing word. -/
theorem sumL (k : ℝ) (p : Fin (outgoing k).left.length → ℝ) :
    ∑ i, p i = p ⟨0, Nat.zero_lt_two⟩ + p ⟨1, Nat.one_lt_two⟩ :=
  Fin.sum_univ_two p

theorem sumR (k : ℝ) (p : Fin (outgoing k).right.length → ℝ) :
    ∑ i, p i = p ⟨0, Nat.zero_lt_one⟩ :=
  Fin.sum_univ_one p

theorem heights_neg {k x : ℝ} (h0 : x < 0) : (outgoing k).heights k x =
    -(π / √k) * (1 + ((if x < 0 then avoid k else 0) + (if x < -1 then -k / 2 else 0))) := by
  rw [Word.heights, InteractingSLE.forceBoundaryData, if_pos h0, Finset.sum_filter, sumL] <;> rfl

theorem heights_pos {k x : ℝ} (h0 : 0 < x) : (outgoing k).heights k x =
    π / √k * (1 + (if 0 ≤ x then -k / 2 else 0)) := by
  rw [Word.heights, InteractingSLE.forceBoundaryData, if_neg (not_lt.2 h0.le), Finset.sum_filter,
    sumR] <;> rfl

/-- Below `-1` the height is `λ`. -/
theorem value_far {k : ℝ} (hk : 0 < k) :
    (-lp k + chi k * π / 2) + 2 * lp k * (1 - 0) =
      -(π / √k) * (1 + (avoid k + -k / 2)) := by
  rw [lp_eq hk]
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = k :=
    ⟨√k, Real.sqrt_pos.2 hk, Real.sq_sqrt hk.le⟩
  simp only [chi, QuantumZipper.chiC, avoid, Real.sqrt_sq hs.le]
  have hs0 : s ≠ 0 := hs.ne'
  field_simp
  ring

/-- Between `-1` and `0` the height is `λ - 2λ'`. -/
theorem value_mid {k : ℝ} (hk : 0 < k) :
    (-lp k + chi k * π / 2) + 2 * lp k * (1 - 1) = -(π / √k) * (1 + avoid k) := by
  rw [lp_eq hk]
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = k :=
    ⟨√k, Real.sqrt_pos.2 hk, Real.sq_sqrt hk.le⟩
  simp only [chi, QuantumZipper.chiC, avoid, Real.sqrt_sq hs.le]
  have hs0 : s ≠ 0 := hs.ne'
  field_simp
  ring

/-- On the positive ray the height is `λ - 2λ'`. -/
theorem value_right {k : ℝ} (hk : 0 < k) :
    (-lp k + chi k * π / 2) + 2 * lp k * (1 - 1) = π / √k * (1 + -k / 2) := by
  rw [lp_eq hk]
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = k :=
    ⟨√k, Real.sqrt_pos.2 hk, Real.sq_sqrt hk.le⟩
  simp only [chi, QuantumZipper.chiC, Real.sqrt_sq hs.le]
  have hs0 : s ≠ 0 := hs.ne'
  field_simp
  ring

/-- **The closed form is a bounded harmonic extension of the outgoing heights.** -/
theorem isBHE_outMean {k : ℝ} (hk : 0 < k) :
    InteractingSLE.IsBoundedHarmonicExtension ((outgoing k).heights k) (outgoing k).marks
      (outMean k) := by
  rw [outMean_eq]
  refine ⟨(InnerProductSpace.harmonicOnNhd_const _).add
      (InteractingSLE.Impl.harmonicOnNhd_const_mul _
        ((InnerProductSpace.harmonicOnNhd_const 1).sub
          (InteractingSLE.Impl.harmonicOnNhd_jumpExt (-1)))),
    ⟨|-lp k + chi k * π / 2| + |2 * lp k| * 2, fun z hz => ?_⟩, fun x hx => ?_⟩
  · have hj := InteractingSLE.Impl.abs_jumpExt_le (-1) hz
    have h1 : |1 - jumpExt (-1) z| ≤ 2 := by
      calc |1 - jumpExt (-1) z| ≤ |(1 : ℝ)| + |jumpExt (-1) z| := abs_sub _ _
        _ ≤ 2 := by rw [abs_one]; linarith
    calc |(-lp k + chi k * π / 2) + 2 * lp k * (1 - jumpExt (-1) z)|
        ≤ |-lp k + chi k * π / 2| + |2 * lp k * (1 - jumpExt (-1) z)| := abs_add_le _ _
      _ = |-lp k + chi k * π / 2| + |2 * lp k| * |1 - jumpExt (-1) z| := by rw [abs_mul]
      _ ≤ |-lp k + chi k * π / 2| + |2 * lp k| * 2 := by gcongr
  · have hx0 : x ≠ 0 := fun e => hx (Or.inl e)
    have hx1 : x ≠ -1 := fun e => hx (Or.inr (Or.inl ⟨⟨1, Nat.one_lt_two⟩, by rw [e]; rfl⟩))
    have hb : (-1 : ℝ) ≠ x := fun e => hx1 e.symm
    have hT := tendsto_const_nhds (x := -lp k + chi k * π / 2) |>.add
      ((tendsto_const_nhds (x := 2 * lp k)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (InteractingSLE.Impl.tendsto_jumpExt hb)))
    convert hT using 2
    rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · rw [heights_neg hneg, if_pos hneg]
      by_cases h1 : x < -1
      · rw [if_pos h1, if_neg (not_le.2 h1), value_far hk]
      · have h1' : -1 < x := lt_of_le_of_ne (not_lt.1 h1) hb
        rw [if_neg h1, if_pos h1'.le, add_zero, value_mid hk]
    · rw [heights_pos hpos, if_pos hpos.le, if_pos (by linarith), value_right hk]

/-- **R1: the outgoing mean in closed form.** -/
theorem outgoing_mean {k : ℝ} (hk : 0 < k) (x : ℂ) (hx : 0 < x.im) :
    (outgoing k).mean k x = -lp k + chi k * π / 2 + 2 * lp k / π * (1 + x).arg := by
  obtain ⟨u, -, hu⟩ := InteractingSLE.existsUnique_isBoundedHarmonicExtension_forceBoundaryData k
    (outgoing k).ρL (outgoing k).ρR (outgoing k).xL (outgoing k).xR
  have h1 : (outgoing k).mean k x = u x := hu _ (N37_3.mean_spec k (outgoing k)) hx
  have h2 : outMean k x = u x := hu _ (isBHE_outMean hk) hx
  exact h1.trans h2.symm

end Mean

/-- **Node 15.6 from the landing statement alone.** -/
theorem n15_6_of_landed (K : ℝ) (hK : narrow K) (z : ℝ)
    (hland : ∀ᵐ c ∂chordal (dual K) (outgoing (dual K)), landed c) :
    HasLawOn (stripGff (dual K)) (stripFlow (dual K) z) (chordal (dual K) (outgoing (dual K))) ∧
      ∀ᵐ c ∂chordal (dual K) (outgoing (dual K)), landed c :=
  n15_6_of_mean K hK z (fun x hx => outgoing_mean (dual_pos hK) x hx) hland

end IGBlueprint.Lib.N15_6
