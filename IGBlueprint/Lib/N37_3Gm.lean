import IGBlueprint.Lib.N37_3Cross
import IGBlueprint.Lib.N37_3Hcap
import IGBlueprint.Lib.N37_3KillM
import IGBlueprint.Lib.N9_8D
import InteractingSLE.Spec.Sec5.StagedS5Chart
import InteractingSLE.GFF.PushforwardMeas
import QuantumZipper.Proofs.Zipper.UnzipInvariance
import QuantumZipper.Proofs.Zipper.FieldLawlerMeas

/-!
# Node 37.3: the observation function `g` of hobs and its measurability

* `measurable_unzip`, `measurable_deriv_unzip`: for a measurable family of stages with continuous
  drivers started at `0` and a measurable time, the unzipping map and its derivative at a point
  of `H` are measurable;
* `measurableSet_subset_dom`: "a compact set lies in the chart domain" is a measurable event;
* `pullT`: the pull-back of a test through the chart of a stage, as a test for every stage
  (`0` where the support is not in the domain); `measurable_eval_pullT`;
* `collar_eq_pullT`: a collar pairing of the field is a pairing of the active field with `pullT`;
* `obsV`, `gObs`: the observation function, measurable in (stage, field) (`measurable_gObs`);
* `density_eq_collar_fast`: `density_eq_collar` along a subsequence with summable `L²` steps;
* `density_eq_gObs`: the Cameron–Martin density is `gObs` of the stopped stage and the active
  field before the inner edge of the cap is met.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3Gm

open IGBlueprint QuantumZipper
open InteractingSLE (Chart)

section Family

variable {Ω : Type} [MeasurableSpace Ω] {G : Ω → Stage} (hGm : Measurable G)
  (hW : ∀ g, Continuous (G g).W) (hW0 : ∀ g, (G g).W 0 = 0)
include hGm hW

theorem continuous_realDriver' (g : Ω) : Continuous (G g).toDrive.realDriver :=
  (hW g).comp continuous_real_toNNReal

theorem measurable_W_rand {σ : Ω → ℝ≥0} (hσ : Measurable σ) :
    Measurable fun g => (G g).W (σ g) := by
  have hu : Measurable (Function.uncurry fun (r : ℝ≥0) (g : Ω) => (G g).W r) :=
    measurable_uncurry_of_continuous_of_measurable (fun g => hW g)
      (fun r => (N37_3Stage.measurable_W_at r).comp hGm)
  exact hu.comp (hσ.prodMk measurable_id)

include hW0

/-- The unzipping map at a fixed time is measurable in the stage. -/
theorem measurable_unzip_fixed (t : ℝ≥0) {w : ℂ} (hw : 0 < w.im) :
    Measurable fun g => fwdMapInv (G g).toDrive.realDriver t w := by
  have ht : (0 : ℝ) ≤ t := t.2
  have hr0 : ∀ g, (G g).toDrive.realDriver 0 = 0 := fun g => by
    simp [Drive.realDriver, hW0 g]
  let Φ : C(Icc (0 : ℝ) t, ℝ) → ℂ := fun f => revMap (fun r => f (projIcc (0 : ℝ) (t : ℝ) ht r)) t w
  let p : Ω → C(Icc (0 : ℝ) t, ℝ) := fun g =>
    ⟨fun x => (G g).toDrive.realDriver (t - x.1) - (G g).toDrive.realDriver t,
      ((continuous_realDriver' hGm hW g).comp (continuous_const.sub continuous_subtype_val)).sub
        continuous_const⟩
  have hp : Measurable p := ContinuousMap.measurable_iff_eval.2 fun x =>
    ((N37_3Stage.measurable_W_at _).comp hGm).sub ((N37_3Stage.measurable_W_at _).comp hGm)
  have hcontf : ∀ f : C(Icc (0 : ℝ) t, ℝ),
      Continuous fun r => f (projIcc (0 : ℝ) (t : ℝ) ht r) := fun f =>
    f.continuous.comp continuous_projIcc
  have hΦ : Continuous Φ := by
    have hL : LipschitzWith ⟨Real.exp (2 * t / w.im ^ 2), by positivity⟩ Φ := by
      refine LipschitzWith.of_dist_le_mul fun f f' => ?_
      rw [dist_eq_norm]
      have := ReverseFlow.norm_revMap_sub_revMap_le _ _ (hcontf f) (hcontf f') w hw ht
        (ε := dist f f') (fun r _ => by
          rw [← Real.dist_eq]
          exact ContinuousMap.dist_apply_le_dist _)
      show ‖Φ f - Φ f'‖ ≤ Real.exp (2 * t / w.im ^ 2) * dist f f'
      linarith
    exact hL.continuous
  have heq : (fun g => fwdMapInv (G g).toDrive.realDriver t w) = Φ ∘ p := by
    funext g
    rw [UnzipInvariance.fwdMapInv_eq_revMap_timeRev _ (continuous_realDriver' hGm hW g) (hr0 g) ht
      hw]
    apply ReverseFlow.revMap_congr_drive
    intro r hr
    show (G g).toDrive.realDriver (t - r) - (G g).toDrive.realDriver t =
      (G g).toDrive.realDriver (t - (projIcc (0 : ℝ) (t : ℝ) ht r : ℝ)) -
        (G g).toDrive.realDriver t
    rw [projIcc_of_mem ht hr]
  rw [heq]
  exact hΦ.measurable.comp hp

/-- **The unzipping map at a measurable time is measurable in the stage.** -/
theorem measurable_unzip {s : Ω → ℝ≥0} (hs : Measurable s) {w : ℂ} (hw : 0 < w.im) :
    Measurable fun g => fwdMapInv (G g).toDrive.realDriver (s g) w := by
  have hr0 : ∀ g, (G g).toDrive.realDriver 0 = 0 := fun g => by
    simp [Drive.realDriver, hW0 g]
  set u : ℝ≥0 → Ω → ℂ := fun t g => fwdMapInv (G g).toDrive.realDriver t w with hudef
  have hc : ∀ g, Continuous fun t => u t g := fun g =>
    FieldLawler.continuous_fwdMapInv_nnreal (continuous_realDriver' hGm hW g) (hr0 g) hw
  have hm : ∀ t, Measurable (u t) := fun t => measurable_unzip_fixed hGm hW hW0 t hw
  have hu : Measurable (Function.uncurry u) :=
    measurable_uncurry_of_continuous_of_measurable (ι := ℝ≥0) (β := ℂ) (α := Ω) hc hm
  exact (hu.comp (hs.prodMk measurable_id) :)

/-- **The derivative of the unzipping map at a measurable time is measurable in the stage.** -/
theorem measurable_deriv_unzip {s : Ω → ℝ≥0} (hs : Measurable s) {w : ℂ} (hw : 0 < w.im) :
    Measurable fun g => deriv (fwdMapInv (G g).toDrive.realDriver (s g)) w := by
  have hr0 : ∀ g, (G g).toDrive.realDriver 0 = 0 := fun g => by
    simp [Drive.realDriver, hW0 g]
  set e : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) with he
  have hepos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hmem : ∀ n, 0 < (w + e n).im := fun n => by
    simp only [he, Complex.add_im, Complex.ofReal_im, add_zero]
    exact hw
  refine measurable_of_tendsto_metrizable (f := fun n g => (e n)⁻¹ *
    (fwdMapInv (G g).toDrive.realDriver (s g) (w + e n) -
      fwdMapInv (G g).toDrive.realDriver (s g) w)) (fun n => ?_) ?_
  · exact ((measurable_unzip hGm hW hW0 hs (hmem n)).sub
      (measurable_unzip hGm hW hW0 hs hw)).const_mul (e n)⁻¹
  · rw [tendsto_pi_nhds]
    intro g
    have hc := N37_3.isConformal_lchart (continuous_realDriver' hGm hW g) (hr0 g) (s g).2
    have hd : DifferentiableAt ℂ (fwdMapInv (G g).toDrive.realDriver (s g)) w :=
      (hc.1 w hw).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw)
    have hl : Tendsto e atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 0).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa [he, Function.comp_def] using this
      · simp only [he, mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero]
        exact (hepos n).ne'
    simpa only [smul_eq_mul, Function.comp_def] using hd.hasDerivAt.tendsto_slope_zero.comp hl

/-- **"A compact set lies in the chart domain" is a measurable event.** -/
theorem measurableSet_subset_dom {s : Ω → ℝ≥0} (hs : Measurable s) {K : Set ℂ}
    (hK : IsCompact K) :
    MeasurableSet {g | K ⊆ (N37_3.lchart (G g).toDrive.realDriver (s g)).dom} := by
  obtain ⟨D, hDK, hDc, hKD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace K).exists_countable_dense_subset
  have e : {g | K ⊆ (N37_3.lchart (G g).toDrive.realDriver (s g)).dom} =
      ⋃ m : ℕ, ⋂ z ∈ D, {g | closedBall z (1 / ((m : ℝ) + 1)) ⊆
        (N37_3.lchart (G g).toDrive.realDriver (s g)).dom} := by
    ext g
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro hg
      obtain ⟨δ, hδ, hth⟩ := hK.exists_thickening_subset_open
        (N37_3.lchart (G g).toDrive.realDriver (s g)).dom.isOpen hg
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
      exact ⟨m, fun z hz => (closedBall_subset_ball hm).trans
        ((ball_subset_thickening (hDK hz) δ).trans hth)⟩
    · rintro ⟨m, hm⟩ x hx
      obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.1 (hKD hx) (1 / ((m : ℝ) + 1))
        (by positivity)
      exact hm z hz (mem_closedBall.2 hxz.le)
  rw [e]
  refine MeasurableSet.iUnion fun m => MeasurableSet.biInter hDc fun z _ => ?_
  exact InteractingSLE.Sec5.CrossCond.StagedS5.measurableSet_closedBall_subset_dom_loewnerChartAtTime
    (W := fun t g => (G g).W t) (τ := s) (fun g => hW g) hW0 hs
    (fun t => (N37_3Stage.measurable_W_at t).comp hGm) z _

end Family

/-! ### The pulled test of a stage -/

theorem continuous_clean (a : Stage) : Continuous (N37_3Hc.cleanStage a).toDrive.realDriver :=
  (N37_3Hc.clean_good a).1.comp continuous_real_toNNReal

theorem clean_zero (a : Stage) : (N37_3Hc.cleanStage a).toDrive.realDriver 0 = 0 := by
  simp [Drive.realDriver, (N37_3Hc.clean_good a).2]

/-- The chart of a stage at its life (through `cleanStage`). -/
abbrev chartS (a : Stage) : InteractingSLE.Chart :=
  N37_3.lchart (N37_3Hc.cleanStage a).toDrive.realDriver (N37_3K0.lifeT a)

theorem isConformal_chartS (a : Stage) : (chartS a).IsConformal :=
  N37_3.isConformal_lchart (continuous_clean a) (clean_zero a) (N37_3K0.lifeT a).2

open Classical in
/-- **The pull-back of a test through the chart of a stage**, `0` when the support of the test is
not in the chart domain. -/
def pullT (a : Stage) (ψ : HTest) : HTest :=
  if hψ : tsupport ψ ⊆ (chartS a).dom then N37_3.pullTest (isConformal_chartS a) ψ hψ else 0

theorem pullT_eq (a : Stage) (ψ : HTest) (hψ : tsupport ψ ⊆ (chartS a).dom) :
    pullT a ψ = N37_3.pullTest (isConformal_chartS a) ψ hψ := by
  classical
  unfold pullT
  rw [dif_pos hψ]

theorem measurableSet_dom (ψ : HTest) :
    MeasurableSet {a : Stage | tsupport ψ ⊆ (chartS a).dom} :=
  measurableSet_subset_dom (G := N37_3Hc.cleanStage) N37_3Hc.measurable_clean
    (fun a => (N37_3Hc.clean_good a).1) (fun a => (N37_3Hc.clean_good a).2)
    N37_3K0.measurable_lifeT ψ.hasCompactSupport

/-- **The pulled test is measurable in the stage, at every point.** -/
theorem measurable_pullT (ψ : HTest) (w : ℂ) : Measurable fun a => pullT a ψ w := by
  classical
  by_cases hw : 0 < w.im
  · have e : (fun a => pullT a ψ w) = {a : Stage | tsupport ψ ⊆ (chartS a).dom}.indicator
        fun a => ‖deriv (fwdMapInv (N37_3Hc.cleanStage a).toDrive.realDriver
          (N37_3K0.lifeT a)) w‖ ^ 2 *
          ψ (fwdMapInv (N37_3Hc.cleanStage a).toDrive.realDriver (N37_3K0.lifeT a) w) := by
      funext a
      by_cases ha : tsupport ψ ⊆ (chartS a).dom
      · rw [indicator_of_mem (show a ∈ {a : Stage | tsupport ψ ⊆ (chartS a).dom} from ha),
          pullT_eq a ψ ha, N37_3.pullTest_apply _ ψ ha hw]
        rfl
      · rw [indicator_of_notMem (show a ∉ {a : Stage | tsupport ψ ⊆ (chartS a).dom} from ha)]
        unfold pullT
        rw [dif_neg ha]
        rfl
    rw [e]
    have hG := N37_3Hc.measurable_clean
    have hW := fun a => (N37_3Hc.clean_good a).1
    have hW0 := fun a => (N37_3Hc.clean_good a).2
    refine Measurable.indicator ?_ (measurableSet_dom ψ)
    exact ((measurable_deriv_unzip hG hW hW0 N37_3K0.measurable_lifeT hw).norm.pow_const 2).mul
      (ψ.continuous.measurable.comp (measurable_unzip hG hW hW0 N37_3K0.measurable_lifeT hw))
  · have h0 : ∀ a, pullT a ψ w = 0 := fun a =>
      (pullT a ψ).zero_on_compl (show w ∉ (hWin : Set ℂ) from hw)
    simp only [h0]
    exact measurable_const


/-! ### Stopped stages and the collar identity -/

/-- The chart of the stage stopped at `s`, at time `s`, is the chart of the stage. -/
theorem lchart_stopped {a : Stage} (hW : Continuous a.W) (s : ℝ≥0) :
    N37_3.lchart (RootData.stopped a s).toDrive.realDriver s =
      N37_3.lchart a.toDrive.realDriver s := by
  have hc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hc' : Continuous (RootData.stopped a s).toDrive.realDriver :=
    (hW.comp (continuous_const.min continuous_id)).comp continuous_real_toNNReal
  have h : ∀ r ∈ Icc (0 : ℝ) s, (RootData.stopped a s).toDrive.realDriver r =
      a.toDrive.realDriver r := fun r hr => N37_3Hc.realDriver_stopped a s hr
  have e0 := QuantumZipper.CharFunRhs.fwdMap_eq_of_eqOn h
  have e1 := N37_3Hc.fwdMapInv_eq_loc hc' hc s.2 h
  have e2 := QuantumZipper.CharFunRhs.logDerivFwd_eq_of_eqOn s.2 h
  simp only [N37_3.lchart, InteractingSLE.Chart.loewner, e0]
  refine Prod.ext rfl (Prod.ext (funext fun z => ?_) (funext fun z => ?_))
  · exact congrArg (fun x => InteractingSLE.Chart.id.2.1 x) (congrFun e1 z)
  · exact congrArg (fun x : ℂ => x.im + InteractingSLE.Chart.id.2.2 z) (congrFun e2 _)

theorem pullTest_congr {c c' : InteractingSLE.Chart} (h : c = c') (hc : c.IsConformal)
    (hc' : c'.IsConformal) (ψ : HTest) (hψ : tsupport ψ ⊆ c.dom) (hψ' : tsupport ψ ⊆ c'.dom) :
    N37_3.pullTest hc ψ hψ = N37_3.pullTest hc' ψ hψ' := by
  subst h
  rfl

/-- **The collar identity through `pullT`**: before the inner edge of cap `j` is met, a collar
pairing of the field is the pairing of the active field with the pulled test, less the pairing of
the active field of the zero field. -/
theorem collar_eq_pullT {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) {I : Set ℝ}
    (E : N37_3Ed.Exhaust I) {w : ℕ → ℂ → ℝ}
    (hwK : ∀ j, ∀ z ∈ E.K j, 0 < z.im → w j z = v z - d.word.mean d.k z) (j : ℕ)
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (w j)) (hGc : HasCompactSupport (w j)) (n : ℕ)
    {a : Stage} (hg : a.generated) (hc : N37_3Stage.DriveCont a) (ha0 : a.W 0 = 0) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) (hmiss : ∀ u ≤ t, pt (a.η u) ∉ (E.N j).inner.edge.trace)
    (q : ℝ) (h : HField) :
    h (N37_3Ob.collarT hG hGc n) =
      a.active q h t (pullT (RootData.stopped a t) (N37_3Ob.collarT hG hGc n)) -
        (N37_3Hc.cleanStage (RootData.stopped a t)).active q 0
          (N37_3K0.lifeT (RootData.stopped a t))
          (pullT (RootData.stopped a t) (N37_3Ob.collarT hG hGc n)) := by
  have hW : Continuous a.toDrive.realDriver := hc.1.comp continuous_real_toNNReal
  have hW0 : a.toDrive.realDriver 0 = 0 := by simp [Drive.realDriver, ha0]
  have hb : N37_3Stage.DriveCont (RootData.stopped a t) :=
    ⟨N37_3K0.continuous_stopped_W hc.1 t, N37_3K0.continuous_stopped_V hc.2 t⟩
  have hb0 : (RootData.stopped a t).W 0 = 0 := by
    show a.W (min t 0) = 0
    rw [min_eq_right (show (0 : ℝ≥0) ≤ t from bot_le), ha0]
  have hdom := N37_3Cr.collar_subset_dom hd E hwK j hG hGc n hg hW hW0 ht hmiss
  have hch : chartS (RootData.stopped a t) = N37_3.lchart a.toDrive.realDriver t := by
    rw [chartS, N37_3Hc.clean_of hb hb0, N37_3K0.lifeT_stopped, lchart_stopped hc.1]
  have hdom' : tsupport (N37_3Ob.collarT hG hGc n) ⊆ (chartS (RootData.stopped a t)).dom := by
    rw [hch]
    exact hdom
  rw [pullT_eq _ _ hdom', N37_3Hc.clean_of hb hb0, N37_3K0.lifeT_stopped,
    ← N37_3Hc.active_stopped hc.1,
    pullTest_congr hch _ (N37_3.isConformal_lchart hW hW0 t.2) _ hdom' hdom,
    N37_3Cr.collar_eval_active hd E hwK j hG hGc n hg hW hW0 ht hmiss q h,
    N37_3.active_apply a hW hW0 q 0]
  have e4 : ∀ x y : ℝ, x - y = x - ((0 : ℝ) + y) := fun x y => by rw [zero_add]
  exact e4 _ _

/-! ### The observation function -/

/-- The observed value: the upper limit of the pulled pairings, corrected by the active field of the
zero field and by the constants `b`. -/
def obsV (q : ℝ) (ψ : ℕ → HTest) (b : ℕ → ℝ) (a : Stage) (F : HField) : ℝ :=
  limsup (fun k => F (pullT a (ψ k)) -
    (N37_3Hc.cleanStage a).active q 0 (N37_3K0.lifeT a) (pullT a (ψ k)) - b k) atTop

/-- **The observation function** `g`. -/
def gObs (q : ℝ) (ψ : ℕ → HTest) (b : ℕ → ℝ) (c : ℝ) (a : Stage) (F : HField) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (obsV q ψ b a F - c / 2))

theorem measurable_obsV (q : ℝ) (ψ : ℕ → HTest) (b : ℕ → ℝ) :
    Measurable (Function.uncurry (obsV q ψ b)) := by
  refine Measurable.limsup fun k => ?_
  have h1 : Measurable fun p : Stage × HField => p.2 (pullT p.1 (ψ k)) :=
    InteractingSLE.RandomTest.measurable_apply_of_forall_measurable measurable_snd
      (T := fun p : Stage × HField => pullT p.1 (ψ k))
      (fun z => (measurable_pullT (ψ k) z).comp measurable_fst)
  have hA : Measurable fun p : Stage × HField =>
      (N37_3Hc.cleanStage p.1).active q 0 (N37_3K0.lifeT p.1) :=
    N37_3Hc.measurable_active' (N37_3Hc.measurable_clean.comp measurable_fst)
      (fun p => (N37_3Hc.clean_good p.1).1) (fun p => (N37_3Hc.clean_good p.1).2)
      (N37_3K0.measurable_lifeT.comp measurable_fst) measurable_const q
  have h2 : Measurable fun p : Stage × HField =>
      (N37_3Hc.cleanStage p.1).active q 0 (N37_3K0.lifeT p.1) (pullT p.1 (ψ k)) :=
    InteractingSLE.RandomTest.measurable_apply_of_forall_measurable hA
      (T := fun p : Stage × HField => pullT p.1 (ψ k))
      (fun z => (measurable_pullT (ψ k) z).comp measurable_fst)
  exact (h1.sub h2).sub_const _

theorem measurable_gObs (q : ℝ) (ψ : ℕ → HTest) (b : ℕ → ℝ) (c : ℝ) :
    Measurable (Function.uncurry (gObs q ψ b c)) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((measurable_obsV q ψ b).sub_const _))

/-! ### A fast collar subsequence -/

/-- An index map that is strictly increasing and dominates a given sequence. -/
def domIdx (N : ℕ → ℕ) (k : ℕ) : ℕ := k + ∑ i ∈ Finset.range (k + 1), N i

theorem strictMono_domIdx (N : ℕ → ℕ) : StrictMono (domIdx N) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  simp only [domIdx, Finset.sum_range_succ _ (k + 1)]
  omega

theorem le_domIdx (N : ℕ → ℕ) (k : ℕ) : N k ≤ domIdx N k := by
  have := Finset.single_le_sum (f := N) (fun i _ => Nat.zero_le (N i))
    (Finset.self_mem_range_succ k)
  unfold domIdx
  omega

/-- **`density_eq_collar` along a fast subsequence**: in addition, the collar pairings of
consecutive indices differ by at most `2⁻ᵏ` in `L²` of the GFF of mean `0`. -/
theorem density_eq_collar_fast {m G : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin))
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hGc : HasCompactSupport G)
    (hG0 : ∀ x : ℝ, G x = 0) {Y : HField → ℝ} {c : ℝ} (hYm : Measurable Y)
    (hD : gffLaw hWin (m + G) = (gffLaw hWin m).withDensity
        (fun T => ENNReal.ofReal (Real.exp (Y (T - regular hWin m) - c / 2)))) :
    ∃ (ns : ℕ → ℕ) (c' : ℝ), StrictMono ns ∧
      (∀ k, eLpNorm (fun T : HField => T (N37_3Ob.collarT hG hGc (ns (k + 1))) -
          T (N37_3Ob.collarT hG hGc (ns k))) 2 (gffLaw hWin fun _ => 0) ≤ (1 / 2 : ℝ≥0∞) ^ k) ∧
      ∀ᵐ h ∂gffLaw hWin m, ∃ y : ℝ,
        Tendsto (fun k => h (N37_3Ob.collarT hG hGc (ns k)) -
          ∫ z, m z * N37_3Ob.collarT hG hGc (ns k) z) atTop (𝓝 y) ∧
        ENNReal.ofReal (Real.exp (Y (h - regular hWin m) - c / 2)) =
          ENNReal.ofReal (Real.exp (y - c' / 2)) := by
  set ν := gffLaw hWin fun _ => (0 : ℝ) with hν
  obtain ⟨ns, c', hns, hae⟩ := N37_3Ob.density_eq_collar hm hG hGc hG0 hYm hD
  obtain ⟨Y', -, hY'm, -, hL2⟩ := N37_3Ob.exists_density_shift_L2 hG hGc hG0
  have hpsi := N37_3Ob.tendsto_collarT hG hGc hG0 hY'm hL2
  have hN : ∀ k : ℕ, ∃ N, ∀ n ≥ N, eLpNorm (fun T : HField => T (N37_3Ob.collarT hG hGc n) - Y' T)
      2 ν ≤ (1 / 2 : ℝ≥0∞) ^ (k + 1) := fun k =>
    (ENNReal.tendsto_atTop_zero.1 hpsi) _ (ENNReal.pow_pos (by norm_num) _)
  choose N hN using hN
  set φ := domIdx N with hφ
  refine ⟨ns ∘ φ, c', hns.comp (strictMono_domIdx N), fun k => ?_, ?_⟩
  · have hmeas : ∀ n, AEStronglyMeasurable
        (fun T : HField => T (N37_3Ob.collarT hG hGc n) - Y' T) ν := fun n =>
      ((N25_2.measurable_eval _).sub hY'm).aestronglyMeasurable
    have hge : ∀ k, N k ≤ ns (φ k) := fun k =>
      (le_domIdx N k).trans (hns.id_le _)
    have e : (fun T : HField => T (N37_3Ob.collarT hG hGc (ns (φ (k + 1)))) -
        T (N37_3Ob.collarT hG hGc (ns (φ k)))) =
        (fun T : HField => T (N37_3Ob.collarT hG hGc (ns (φ (k + 1)))) - Y' T) -
          (fun T : HField => T (N37_3Ob.collarT hG hGc (ns (φ k))) - Y' T) := by
      funext T
      simp only [Pi.sub_apply]
      ring
    show eLpNorm (fun T : HField => T (N37_3Ob.collarT hG hGc (ns (φ (k + 1)))) -
        T (N37_3Ob.collarT hG hGc (ns (φ k)))) 2 ν ≤ _
    rw [e]
    refine (eLpNorm_sub_le (hmeas _) (hmeas _) one_le_two).trans ?_
    have h1 := hN (k + 1) _ (hge (k + 1))
    have h2 := hN k _ (hge k)
    calc _ ≤ (1 / 2 : ℝ≥0∞) ^ (k + 1 + 1) + (1 / 2 : ℝ≥0∞) ^ (k + 1) := add_le_add h1 h2
      _ ≤ (1 / 2 : ℝ≥0∞) ^ (k + 1) + (1 / 2 : ℝ≥0∞) ^ (k + 1) :=
          add_le_add_left (pow_le_pow_of_le_one bot_le
            (by rw [one_div]; exact ENNReal.inv_le_one.2 one_le_two) (by omega)) _
      _ = (1 / 2 : ℝ≥0∞) ^ k := by
          rw [← two_mul, pow_succ, mul_comm (2 : ℝ≥0∞), mul_assoc, one_div,
            ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  · filter_upwards [hae] with h ⟨y, hy, hdy⟩
    exact ⟨y, hy.comp (strictMono_domIdx N).tendsto_atTop, hdy⟩

/-- **The observed value is the collar limit** before the inner edge of cap `j` is met. -/
theorem obsV_eq_of {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) {I : Set ℝ}
    (E : N37_3Ed.Exhaust I) {w : ℕ → ℂ → ℝ}
    (hwK : ∀ j, ∀ z ∈ E.K j, 0 < z.im → w j z = v z - d.word.mean d.k z) (j : ℕ)
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (w j)) (hGc : HasCompactSupport (w j))
    (ns : ℕ → ℕ) (G : HField → Stage) (h : HField) {y : ℝ}
    (hy : Tendsto (fun k => h (N37_3Ob.collarT hG hGc (ns k)) -
      ∫ z, d.word.mean d.k z * N37_3Ob.collarT hG hGc (ns k) z) atTop (𝓝 y))
    {t t' : ℝ≥0} (htt' : t < t') (ht' : (t' : ℝ≥0∞) < (G h).life)
    (hgen : (RootData.stopped (G h) t').generated) (hac : N37_3Kl.AllCont (G h))
    (ha0 : (G h).W 0 = 0)
    (hcap : RootData.stopped (G h) t ∈ N37_3Rs.capA (E.N j).inner.edge.trace) :
    y = obsV d.k (fun k => N37_3Ob.collarT hG hGc (ns k))
      (fun k => ∫ z, d.word.mean d.k z * N37_3Ob.collarT hG hGc (ns k) z)
      (RootData.stopped (G h) t) ((G h).active d.k h t) := by
  set a' := RootData.stopped (G h) t' with ha'
  have hac' := N37_3Kl.allCont_stopped hac t'
  have ha'0 : a'.W 0 = 0 := by
    show (G h).W (min t' 0) = 0
    rw [min_eq_right (show (0 : ℝ≥0) ≤ t' from bot_le), ha0]
  have hlt : (t : ℝ≥0∞) < a'.life := ENNReal.coe_lt_coe.2 htt'
  have hT : IsClosed (E.N j).inner.edge.trace := N9_8.isClosed_trace _
  have hTne : (E.N j).inner.edge.trace.Nonempty :=
    ⟨_, Set.mem_image_of_mem _ unitInterval.zero_mem⟩
  have hmiss0 := (N37_3Rs.stopped_mem_capA_iff hT hTne hac.2 t).1 hcap
  have hmiss : ∀ u ≤ t, pt (a'.η u) ∉ (E.N j).inner.edge.trace := fun u hu => by
    have e : a'.η u = (G h).η u := by
      show (G h).η (min t' u) = (G h).η u
      rw [min_eq_right (hu.trans htt'.le)]
    rw [e]
    exact hmiss0 u hu
  have hst : RootData.stopped a' t = RootData.stopped (G h) t := N37_3Kl.stopped_stopped _ htt'.le
  have hact : a'.active d.k h t = (G h).active d.k h t := by
    rw [N37_3Hc.active_stopped hac'.1.1, hst, ← N37_3Hc.active_stopped hac.1.1]
  have key : ∀ k, h (N37_3Ob.collarT hG hGc (ns k)) -
      ∫ z, d.word.mean d.k z * N37_3Ob.collarT hG hGc (ns k) z =
      (G h).active d.k h t (pullT (RootData.stopped (G h) t) (N37_3Ob.collarT hG hGc (ns k))) -
        (N37_3Hc.cleanStage (RootData.stopped (G h) t)).active d.k 0
          (N37_3K0.lifeT (RootData.stopped (G h) t))
          (pullT (RootData.stopped (G h) t) (N37_3Ob.collarT hG hGc (ns k))) -
        ∫ z, d.word.mean d.k z * N37_3Ob.collarT hG hGc (ns k) z := fun k => by
    rw [collar_eq_pullT hd E hwK j hG hGc (ns k) hgen hac'.1 ha'0 hlt hmiss d.k h, hst, hact]
  unfold obsV
  simp only [← key]
  exact hy.limsup_eq.symm

/-- **The density read through `g`** (item 2 of hobs). Along the collar subsequence of
`density_eq_collar_fast`, almost surely, at every time `t` before the inner edge of cap `j` is met
(with a later time `t'` before the life at which the stopped stage is generated), the
Cameron–Martin density is `gObs` of the stopped stage and the active field. -/
theorem density_eq_gObs {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) {I : Set ℝ}
    (E : N37_3Ed.Exhaust I) {w : ℕ → ℂ → ℝ}
    (hwK : ∀ j, ∀ z ∈ E.K j, 0 < z.im → w j z = v z - d.word.mean d.k z) (j : ℕ)
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (w j)) (hGc : HasCompactSupport (w j))
    (hG0 : ∀ x : ℝ, w j x = 0) (hm : LocallyIntegrableOn (d.word.mean d.k) (points hWin))
    {Y : HField → ℝ} {c : ℝ} (hYm : Measurable Y)
    (hD : gffLaw hWin (d.word.mean d.k + w j) = (gffLaw hWin (d.word.mean d.k)).withDensity
        (fun T => ENNReal.ofReal (Real.exp (Y (T - regular hWin (d.word.mean d.k)) - c / 2))))
    (G : HField → Stage) :
    ∃ (ψ : ℕ → HTest) (b : ℕ → ℝ) (c' : ℝ),
      (∀ k, eLpNorm (fun T : HField => T (ψ (k + 1)) - T (ψ k)) 2 (gffLaw hWin fun _ => 0) ≤
        (1 / 2 : ℝ≥0∞) ^ k) ∧
      ∀ᵐ h ∂gffLaw hWin (d.word.mean d.k),
      ∀ t t' : ℝ≥0, t < t' → (t' : ℝ≥0∞) < (G h).life →
        (RootData.stopped (G h) t').generated → N37_3Kl.AllCont (G h) → (G h).W 0 = 0 →
        RootData.stopped (G h) t ∈ N37_3Rs.capA (E.N j).inner.edge.trace →
        ENNReal.ofReal (Real.exp (Y (h - regular hWin (d.word.mean d.k)) - c / 2)) =
          gObs d.k ψ b c' (RootData.stopped (G h) t) ((G h).active d.k h t) := by
  obtain ⟨ns, c', -, hfast, hae⟩ := density_eq_collar_fast hm hG hGc hG0 hYm hD
  refine ⟨fun k => N37_3Ob.collarT hG hGc (ns k),
    fun k => ∫ z, d.word.mean d.k z * N37_3Ob.collarT hG hGc (ns k) z, c', hfast, ?_⟩
  filter_upwards [hae] with h ⟨y, hy, hdy⟩ t t' htt' ht' hgen hac ha0 hcap
  rw [hdy]
  unfold gObs
  congr 3
  exact obsV_eq_of hd E hwK j hG hGc ns G h hy htt' ht' hgen hac ha0 hcap

end IGBlueprint.Lib.N37_3Gm
