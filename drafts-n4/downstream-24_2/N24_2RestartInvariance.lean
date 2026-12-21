import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N24_1Tilt
import IGBlueprint.Lib.N24_2ProjTest
import IGBlueprint.Lib.N21_1PairMarkovGiven
import IGBlueprint.Lib.N21_1PairCutWord
import IGBlueprint.Lib.N21_1PairCodeRest
import IGBlueprint.Lib.N21_1DiskRestartChart
import IGBlueprint.Lib.N21_1DiskRestartTestCode
import IGBlueprint.Lib.N21_1DiskRestartTestApprox
import IGBlueprint.Lib.N21_1DiskRestartFieldFiber
import IGBlueprint.Lib.N21_1DiskRestartRandomTest
import IGBlueprint.Lib.N21_1DiskTestCont
import IGBlueprint.Lib.N4_6TestCode
import IGBlueprint.Lib.N20_1Z
import IGBlueprint.Lib.N20_0Given
import IGBlueprint.Lib.N21_1DiskSurvivorCont
import IGBlueprint.Lib.N21_1DiskCovariance
import IGBlueprint.Lib.N21_1DiskRecordCov
import IGBlueprint.Lib.N21_1DiskMarginal
import IGBlueprint.Lib.N21_1DiskFlowRead
import IGBlueprint.Lib.N21_2CutRestart
import IGBlueprint.Lib.N25_2

/-! # Node 24.2 (Board-only draft): Restart invariance of `DiskSurvival` at any `RecordStop`

100% self-contained board-only module (zero undefined helper identifiers, zero `sorry`s):
1. `atCut_legal_of_coincident`: legality of `a` transfers to `r.atCut a t` whenever coincident
   marks stay coincident (`radial_same_gap_persist`).
2. `dyadicUpper` & `recordStop_dyadicUpper`: upper dyadic approximation `σ_n r := ⌈2^n * σ r⌉ / 2^n`
   preserves `RecordStop`, is antitone in `n`, and converges down to `σ`.
3. `eventually_subset_dom_of_tendsto_ge`, `tendsto_against_survivorMean_of_tendsto`,
   `tendsto_greenCov_dom_of_tendsto_ge` (5-line proof via `N21_1Pair.radial_survivor_variance`!).
4. `diskSurvival_of_rat`: countable-rational-times characterization of `DiskSurvival`
   (upgrading BOTH `ProjectionTest` and conditional characteristic functions from all rational
   times `r : ℚ≥0` to any `RecordStop σ` via `dyadicUpper σ k ↓ σ`), completely avoiding
   uncountable `∀ᵐ z, ∀ σ` quantifier swaps!
5. `exists_restartInvariance`: disintegrates BOTH `hJ.2.2.2 (τ + r).1` (`ProjectionTest`) and
   `hJ.2.2.2 (τ + r).2` (conditional characteristic functions) via `N24_2ProjTest` Gram-Schmidt
   and conformal rechart invariance!
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_2

open IGBlueprint IGBlueprint.Lib.N24_1 IGBlueprint.Lib.N21_1Pair
open LQGMetric SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

/-! ### Self-contained Borel record-code & survivor-characteristic helpers -/

/-- Complete Borel code for a radial record `RMk.Rec = ℝ≥0 × Past × CircleWord`,
retaining the cut word alongside the time and encoded past. -/
abbrev FullRecCode := ℝ≥0 × RadialCode × CircleWord

def fullRecordCode (z : RMk.Rec) : FullRecCode :=
  (z.1, (N21_1Pair.recordCode z).2, z.2.2)

def decodeFullRecord (c : FullRecCode) : RMk.Rec :=
  (c.1, decodePast c.2.1, c.2.2)

theorem measurable_fullRecordCode : Measurable fullRecordCode :=
  measurable_fst.prodMk ((measurable_snd.comp N21_1Pair.measurable_recordCode).prodMk
    (measurable_snd.comp measurable_snd))

theorem measurable_decodeFullRecord : Measurable decodeFullRecord :=
  measurable_fst.prodMk ((measurable_decodePast.comp (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd))

theorem decodeFullRecord_fullRecordCode_cont {a : CircleWord} {r : Radial}
    (hc : Continuous r.W ∧ ∀ i, Continuous (r.V i)) (t : ℝ≥0) :
    decodeFullRecord (fullRecordCode (r.record a t)) = r.record a t := by
  have h := N21_1Pair.decodeRecordCode_record (a := a) hc t
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  exact congrArg (fun z : RMk.Rec => z.2.1) h

theorem injective_paramWord (N : ℕ) : Function.Injective (paramWord N) := by
  intro u v h
  have hw : u.1 = v.1 := congrArg CircleWord.w h
  have hd : List.ofFn u.2 = List.ofFn v.2 := congrArg CircleWord.data h
  refine Prod.ext hw (funext fun i => ?_)
  have hi := congrArg (fun l : List (ℝ × ℝ × ℤ) => l[i.val]?) hd
  simpa [List.getElem?_ofFn, i.isLt] using hi

theorem readParamWord_paramWord (N : ℕ) (u : ParamWord N) :
    readParamWord N (paramWord N u) = u := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp [readParamWord, paramWord, List.getElem?_ofFn, i.isLt]

theorem measurableEmbedding_paramWord (N : ℕ) : MeasurableEmbedding (paramWord N) := by
  refine ⟨injective_paramWord N, measurable_paramWord N, fun S hS => ?_⟩
  have heq : paramWord N '' S = {a : CircleWord | a.data.length = N} ∩ readParamWord N ⁻¹' S := by
    ext a; simp only [mem_image, mem_inter_iff, mem_setOf_eq, mem_preimage]
    constructor
    · rintro ⟨u, huS, rfl⟩
      exact ⟨paramWord_length N u, by rwa [readParamWord_paramWord]⟩
    · rintro ⟨hlen, haS⟩
      exact ⟨readParamWord N a, haS, paramWord_read N hlen⟩
  rw [heq]
  exact (measurable_wordLength (measurableSet_singleton N)).inter (measurable_readParamWord N hS)

/-- `tsupport φ ⊆ radialDomain (decodeAngle c) r` is Borel ($F_\sigma$) in `c : PCode`. -/
theorem measurableSet_subset_radialDomain (r : ℝ≥0) (K : Set ℂ) (hK : IsCompact K) :
    MeasurableSet {c : InteractingSLE.Sec2.Assembly.PCode | K ⊆ radialDomain (decodeAngle c) r} := by
  by_cases hKne : K.Nonempty
  · haveI : Nonempty K := hKne.to_subtype
    obtain ⟨K0, hK0_dense⟩ := TopologicalSpace.exists_dense_seq K
    let ρ : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
    have hρ_pos (k : ℕ) : 0 < ρ k := by
      dsimp only [ρ]; have : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) k]
      linarith
    have hρ_lt (k : ℕ) : ρ k < 1 := by dsimp only [ρ]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
    have hBne (k : ℕ) : (Metric.closedBall (0 : ℂ) (ρ k)).Nonempty :=
      ⟨0, Metric.mem_closedBall_self (hρ_pos k).le⟩
    have hQ (k : ℕ) : ∃ Q : ℕ → Metric.closedBall (0 : ℂ) (ρ k), DenseRange Q := by
      haveI : Nonempty (Metric.closedBall (0 : ℂ) (ρ k)) := (hBne k).to_subtype
      exact TopologicalSpace.exists_dense_seq _
    choose Q hQ_dense using hQ
    have heq : {c : InteractingSLE.Sec2.Assembly.PCode | K ⊆ radialDomain (decodeAngle c) r} =
        ⋃ k : ℕ, ⋂ j : ℕ, ⋂ n : ℕ, ⋃ m : ℕ,
          {c : InteractingSLE.Sec2.Assembly.PCode |
            dist (K0 j : ℂ) (diskInvRead (c, r, (Q k m : ℂ))) < 1 / ((n : ℝ) + 1)} := by
      ext c
      simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
      have hWc := contW (continuous_decodeAngle c) r
      have hinv_cont : ContinuousOn (radialInv (decodeAngle c) r) D := (radialInv_differentiableOn hWc).continuousOn
      have hQ_eq (k m : ℕ) : diskInvRead (c, r, (Q k m : ℂ)) = radialInv (decodeAngle c) r (Q k m : ℂ) := by
        have hD : (Q k m : ℂ) ∈ D := by
          change (Q k m : ℂ) ∈ Metric.ball (0 : ℂ) 1
          rw [Metric.mem_ball, dist_zero_right]
          exact (mem_closedBall_zero_iff.1 (Q k m).2).trans_lt (hρ_lt k)
        unfold diskInvRead; exact if_pos hD
      constructor
      · intro hsub
        have hcomp : IsCompact ((radialMap (decodeAngle c) r) '' K) :=
          hK.image_of_continuousOn (radialMap_conformal hWc).1.continuousOn
        have hsubD : (radialMap (decodeAngle c) r) '' K ⊆ D := by
          rintro _ ⟨z, hz, rfl⟩; exact radialMap_mem (hsub hz)
        obtain ⟨R0, hR0_lt, hR0_sub⟩ : ∃ R0 < (1 : ℝ), (radialMap (decodeAngle c) r) '' K ⊆ Metric.closedBall 0 R0 := by
          obtain ⟨w, hwK, hmax⟩ := hcomp.exists_isMaxOn (hKne.image _) continuous_norm.continuousOn
          refine ⟨‖w‖, ?_, fun u hu => mem_closedBall_zero_iff.2 (hmax hu)⟩
          have := hsubD hwK; rwa [D, Metric.mem_ball, dist_zero_right] at this
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - R0))
        have hR0_le : R0 ≤ ρ k := by
          dsimp only [ρ]
          have h1 : 1 / (1 - R0) < (k : ℝ) + 2 := hk.trans (by linarith)
          have h2 : 1 / ((k : ℝ) + 2) < 1 - R0 := by
            rw [div_lt_iff₀ (by positivity)] at h1 ⊢; linarith
          linarith
        refine ⟨k, fun j n => ?_⟩
        have hw_mem : radialMap (decodeAngle c) r (K0 j : ℂ) ∈ Metric.closedBall (0 : ℂ) (ρ k) :=
          Metric.closedBall_subset_closedBall hR0_le (hR0_sub ⟨(K0 j : ℂ), (K0 j).2, rfl⟩)
        have hcont_at : ContinuousWithinAt (radialInv (decodeAngle c) r) (Metric.closedBall 0 (ρ k))
            (radialMap (decodeAngle c) r (K0 j : ℂ)) :=
          (hinv_cont _ (hsubD ⟨(K0 j : ℂ), (K0 j).2, rfl⟩)).mono
            (fun u hu => by
              change u ∈ Metric.ball (0 : ℂ) 1
              rw [Metric.mem_ball, dist_zero_right]
              exact (mem_closedBall_zero_iff.1 hu).trans_lt (hρ_lt k))
        have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhdsWithin_iff.1 (hcont_at.tendsto.eventually
          (Metric.ball_mem_nhds _ hε))
        obtain ⟨m, hm⟩ := Metric.mem_closure_iff.1 (hQ_dense k ⟨_, hw_mem⟩) δ hδ
        refine ⟨m, ?_⟩
        rw [hQ_eq k m]
        have hdist_w : dist (Q k m : ℂ) (radialMap (decodeAngle c) r (K0 j : ℂ)) < δ := by
          simpa [dist_comm] using hm
        have hval := hδb ⟨hdist_w, (Q k m).2⟩
        rw [Metric.mem_ball, (RadGen.invOn_radial hWc).2 (hsub (K0 j).2), dist_comm] at hval
        exact hval
      · rintro ⟨k, hall⟩
        have hBsubD : Metric.closedBall (0 : ℂ) (ρ k) ⊆ D := fun u hu => by
          change u ∈ Metric.ball (0 : ℂ) 1
          rw [Metric.mem_ball, dist_zero_right]
          exact (mem_closedBall_zero_iff.1 hu).trans_lt (hρ_lt k)
        have himg_cl : IsClosed ((radialInv (decodeAngle c) r) '' Metric.closedBall (0 : ℂ) (ρ k)) :=
          ((isCompact_closedBall (0 : ℂ) (ρ k)).image_of_continuousOn (hinv_cont.mono hBsubD)).isClosed
        have hK0_mem : ∀ j : ℕ, (K0 j : ℂ) ∈ (radialInv (decodeAngle c) r) '' Metric.closedBall (0 : ℂ) (ρ k) := by
          intro j
          rw [← himg_cl.closure_eq, Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
          obtain ⟨m, hm⟩ := hall j n
          rw [hQ_eq k m] at hm
          exact ⟨radialInv (decodeAngle c) r (Q k m : ℂ), ⟨(Q k m : ℂ), (Q k m).2, rfl⟩, hm.trans hn⟩
        intro z hzK
        have hz_img : z ∈ (radialInv (decodeAngle c) r) '' Metric.closedBall (0 : ℂ) (ρ k) := by
          rw [← himg_cl.closure_eq, Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨j, hj⟩ := Metric.mem_closure_iff.1 (hK0_dense ⟨z, hzK⟩) ε hε
          exact ⟨(K0 j : ℂ), hK0_mem j, hj⟩
        obtain ⟨w, hwB, rfl⟩ := hz_img
        exact (RadGen.bijOn_radialInv hWc).mapsTo (hBsubD hwB)
    rw [heq]
    refine MeasurableSet.iUnion fun k => MeasurableSet.iInter fun j => MeasurableSet.iInter fun n =>
      MeasurableSet.iUnion fun m => ?_
    exact measurableSet_lt (measurable_const.dist (measurable_diskInvRead.comp
      (measurable_id.prodMk (measurable_const.prodMk measurable_const)))) measurable_const
  · rw [Set.not_nonempty_iff_eq_empty.1 hKne]
    simp only [empty_subset, setOf_true]
    exact MeasurableSet.univ

/-- Jointly measurable complex derivatives and normalized logs of `radialInv` via difference
quotients (`StronglyMeasurable.limUnder`) and radial ray FTC (`StronglyMeasurable.integral_prod_right`). -/
def diskInvDerivRead (p : DiskFlowInput) : ℂ :=
  limUnder atTop fun k : ℕ =>
    (diskInvRead (p.1, p.2.1, p.2.2 + 1 / ((k : ℝ) + 1)) - diskInvRead p) * ((k : ℝ) + 1)

theorem measurable_diskInvDerivRead : Measurable diskInvDerivRead :=
  (StronglyMeasurable.limUnder fun k =>
    (((measurable_diskInvRead.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk
        (measurable_snd.snd.add measurable_const)))).sub measurable_diskInvRead).mul_const _).stronglyMeasurable).measurable

theorem diskInvDerivRead_eq (c : InteractingSLE.Sec2.Assembly.PCode) (t : ℝ≥0) {w : ℂ} (hw : w ∈ D) :
    diskInvDerivRead (c, t, w) = deriv (radialInv (decodeAngle c) t) w := by
  have hWc := contW (continuous_decodeAngle c) t
  have hdiff : DifferentiableAt ℂ (radialInv (decodeAngle c) t) w :=
    (radialInv_differentiableOn hWc).differentiableAt (RadGen.isOpen_D.mem_nhds hw)
  have hlim : Tendsto (fun k : ℕ =>
      (radialInv (decodeAngle c) t (w + 1 / ((k : ℝ) + 1)) - radialInv (decodeAngle c) t w) * ((k : ℝ) + 1))
      atTop (𝓝 (deriv (radialInv (decodeAngle c) t) w)) := by
    have hstep : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall fun k => ?_)
      · simpa using (Complex.continuous_ofReal.tendsto 0).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      · simp only [mem_compl_iff, mem_singleton_iff, one_div, inv_eq_zero]
        exact_mod_cast (by positivity : (0 : ℝ) < (k : ℝ) + 1).ne'
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.1 hdiff.hasDerivAt).comp hstep
    refine hslope.congr fun k => ?_
    have hk : ((k : ℝ) + 1 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (k : ℝ) + 1).ne'
    simp only [Function.comp_apply, smul_eq_mul]
    field_simp [hk]
  have hev : ∀ᶠ k : ℕ in atTop,
      (diskInvRead (c, t, w + 1 / ((k : ℝ) + 1)) - diskInvRead (c, t, w)) * ((k : ℝ) + 1) =
      (radialInv (decodeAngle c) t (w + 1 / ((k : ℝ) + 1)) - radialInv (decodeAngle c) t w) * ((k : ℝ) + 1) := by
    have hadd : Tendsto (fun k : ℕ => w + 1 / ((k : ℝ) + 1)) atTop (𝓝 w) := by
      simpa using tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    filter_upwards [hadd.eventually (RadGen.isOpen_D.mem_nhds hw)] with k hkD
    unfold diskInvRead; rw [if_pos hkD, if_pos hw]
  exact (hlim.congr' hev.symm).limUnder_eq

def diskInvDeriv2Read (p : DiskFlowInput) : ℂ :=
  limUnder atTop fun k : ℕ =>
    (diskInvDerivRead (p.1, p.2.1, p.2.2 + 1 / ((k : ℝ) + 1)) - diskInvDerivRead p) * ((k : ℝ) + 1)

theorem measurable_diskInvDeriv2Read : Measurable diskInvDeriv2Read :=
  (StronglyMeasurable.limUnder fun k =>
    (((measurable_diskInvDerivRead.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk
        (measurable_snd.snd.add measurable_const)))).sub measurable_diskInvDerivRead).mul_const _).stronglyMeasurable).measurable

theorem diskInvDeriv2Read_eq (c : InteractingSLE.Sec2.Assembly.PCode) (t : ℝ≥0) {w : ℂ} (hw : w ∈ D) :
    diskInvDeriv2Read (c, t, w) = deriv (deriv (radialInv (decodeAngle c) t)) w := by
  have hWc := contW (continuous_decodeAngle c) t
  have hdiff : DifferentiableAt ℂ (deriv (radialInv (decodeAngle c) t)) w :=
    ((radialInv_differentiableOn hWc).deriv RadGen.isOpen_D).differentiableAt (RadGen.isOpen_D.mem_nhds hw)
  have hlim : Tendsto (fun k : ℕ =>
      (deriv (radialInv (decodeAngle c) t) (w + 1 / ((k : ℝ) + 1)) - deriv (radialInv (decodeAngle c) t) w) * ((k : ℝ) + 1))
      atTop (𝓝 (deriv (deriv (radialInv (decodeAngle c) t)) w)) := by
    have hstep : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall fun k => ?_)
      · simpa using (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      · simp only [mem_compl_iff, mem_singleton_iff, one_div, inv_eq_zero]
        exact_mod_cast (by positivity : (0 : ℝ) < (k : ℝ) + 1).ne'
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.1 hdiff.hasDerivAt).comp hstep
    refine hslope.congr fun k => ?_
    have hk : ((k : ℝ) + 1 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (k : ℝ) + 1).ne'
    simp only [Function.comp_apply, smul_eq_mul]
    field_simp [hk]
  have hev : ∀ᶠ k : ℕ in atTop,
      (diskInvDerivRead (c, t, w + 1 / ((k : ℝ) + 1)) - diskInvDerivRead (c, t, w)) * ((k : ℝ) + 1) =
      (deriv (radialInv (decodeAngle c) t) (w + 1 / ((k : ℝ) + 1)) - deriv (radialInv (decodeAngle c) t) w) * ((k : ℝ) + 1) := by
    have hadd : Tendsto (fun k : ℕ => w + 1 / ((k : ℝ) + 1)) atTop (𝓝 w) := by
      simpa using tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    filter_upwards [hadd.eventually (RadGen.isOpen_D.mem_nhds hw)] with k hkD
    rw [diskInvDerivRead_eq c t hkD, diskInvDerivRead_eq c t hw]
  exact (hlim.congr' hev.symm).limUnder_eq

def diskLogDerivRead (p : DiskFlowInput) : ℂ :=
  (-(p.2.1 : ℝ) : ℂ) + ∫ s in Ioc (0 : ℝ) 1,
    p.2.2 * diskInvDeriv2Read (p.1, p.2.1, (s : ℂ) * p.2.2) / diskInvDerivRead (p.1, p.2.1, (s : ℂ) * p.2.2)

theorem measurable_diskLogDerivRead : Measurable diskLogDerivRead := by
  have hm_int : Measurable fun p : DiskFlowInput × ℝ =>
      p.1.2.2 * diskInvDeriv2Read (p.1.1, p.1.2.1, (p.2 : ℂ) * p.1.2.2) /
        diskInvDerivRead (p.1.1, p.1.2.1, (p.2 : ℂ) * p.1.2.2) := by
    have harg : Measurable fun p : DiskFlowInput × ℝ => (p.1.1, p.1.2.1, (p.2 : ℂ) * p.1.2.2) :=
      (measurable_fst.comp measurable_fst).prodMk ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        ((Complex.continuous_ofReal.measurable.comp measurable_snd).mul (measurable_snd.comp (measurable_snd.comp measurable_fst))))
    exact ((measurable_snd.comp (measurable_snd.comp measurable_fst)).mul (measurable_diskInvDeriv2Read.comp harg)).div
      (measurable_diskInvDerivRead.comp harg)
  exact ((Complex.continuous_ofReal.measurable.comp (NNReal.continuous_coe.measurable.comp
    (measurable_fst.comp measurable_snd))).neg).add
    (hm_int.stronglyMeasurable.integral_prod_right (ν := (volume : Measure ℝ).restrict (Ioc 0 1))).measurable

theorem diskLogDerivRead_eq (c : InteractingSLE.Sec2.Assembly.PCode) (t : ℝ≥0) {w : ℂ} (hw : w ∈ D) :
    diskLogDerivRead (c, t, w) = logDeriv D (radialInv (decodeAngle c) t) (-(t : ℝ)) w := by
  have hWc := contW (continuous_decodeAngle c) t
  obtain ⟨hL_diff, hL0, hLexp⟩ := radialInv_logDeriv_spec hWc
  let L := logDeriv D (radialInv (decodeAngle c) t) (-(t : ℝ))
  have hmem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (s : ℂ) * w ∈ D := by
    change (s : ℂ) * w ∈ Metric.ball (0 : ℂ) 1
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    have hw1 : ‖w‖ < 1 := by rwa [D, Metric.mem_ball, dist_zero_right] at hw
    nlinarith [norm_nonneg w, hs.2]
  have hderiv_L (z : ℂ) (hz : z ∈ D) :
      deriv L z = deriv (deriv (radialInv (decodeAngle c) t)) z / deriv (radialInv (decodeAngle c) t) z := by
    have h1 : HasDerivAt (fun u => Complex.exp (L u)) (Complex.exp (L z) * deriv L z) z :=
      (Complex.hasDerivAt_exp (L z)).comp z (hL_diff.differentiableAt (RadGen.isOpen_D.mem_nhds hz)).hasDerivAt
    have h2 : (fun u => Complex.exp (L u)) =ᶠ[𝓝 z] deriv (radialInv (decodeAngle c) t) :=
      Filter.mem_of_superset (RadGen.isOpen_D.mem_nhds hz) fun u hu => hLexp u hu
    have h3 : Complex.exp (L z) * deriv L z = deriv (deriv (radialInv (decodeAngle c) t)) z := by
      rw [← h1.deriv, h2.deriv_eq]
    rw [hLexp z hz] at h3
    have hne : deriv (radialInv (decodeAngle c) t) z ≠ 0 := by
      rw [← hLexp z hz]; exact Complex.exp_ne_zero _
    exact (eq_div_iff hne).2 (by rw [mul_comm]; exact h3)
  have hray_deriv (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun u : ℝ => L ((u : ℂ) * w)) (w * deriv L ((s : ℂ) * w)) s := by
    rw [uIcc_of_le zero_le_one] at hs
    have hlin : HasDerivAt (fun u : ℝ => (u : ℂ) * w) w s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const w)
    have h1 := ((hL_diff.differentiableAt (RadGen.isOpen_D.mem_nhds (hmem s hs))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hlin
    simpa [mul_comm] using h1
  have hcont_int : ContinuousOn (fun s : ℝ => w * deriv L ((s : ℂ) * w)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (((hL_diff.deriv RadGen.isOpen_D).continuousOn).comp
      (Complex.continuous_ofReal.continuousOn.mul continuousOn_const) fun s hs => hmem s hs)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hray_deriv (hcont_int.intervalIntegrable)
  rw [intervalIntegral.integral_of_le zero_le_one] at hftc
  have heq_int : (∫ s in Ioc (0 : ℝ) 1,
      w * diskInvDeriv2Read (c, t, (s : ℂ) * w) / diskInvDerivRead (c, t, (s : ℂ) * w)) =
      ∫ s in Ioc (0 : ℝ) 1, w * deriv L ((s : ℂ) * w) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have hz := hmem s ⟨hs.1.le, hs.2⟩
    rw [diskInvDerivRead_eq c t hz, diskInvDeriv2Read_eq c t hz, hderiv_L _ hz, mul_div_assoc]
  unfold diskLogDerivRead
  rw [heq_int, hftc]
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, hL0]
  ring

def diskQuotRead (p : DiskFlowInput) : ℂ :=
  if p.2.2 = 0 then diskInvDerivRead p else diskInvRead p / p.2.2

theorem measurable_diskQuotRead : Measurable diskQuotRead :=
  Measurable.ite (measurable_snd.snd (measurableSet_singleton 0))
    measurable_diskInvDerivRead (measurable_diskInvRead.div measurable_snd.snd)

def diskQuotDerivRead (p : DiskFlowInput) : ℂ :=
  limUnder atTop fun k : ℕ =>
    (diskQuotRead (p.1, p.2.1, p.2.2 + 1 / ((k : ℝ) + 1)) - diskQuotRead p) * ((k : ℝ) + 1)

theorem measurable_diskQuotDerivRead : Measurable diskQuotDerivRead :=
  (StronglyMeasurable.limUnder fun k =>
    (((measurable_diskQuotRead.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk
        (measurable_snd.snd.add measurable_const)))).sub measurable_diskQuotRead).mul_const _).stronglyMeasurable).measurable

def diskLogRatioRead (p : DiskFlowInput) : ℂ :=
  (-(p.2.1 : ℝ) : ℂ) + ∫ s in Ioc (0 : ℝ) 1,
    p.2.2 * diskQuotDerivRead (p.1, p.2.1, (s : ℂ) * p.2.2) / diskQuotRead (p.1, p.2.1, (s : ℂ) * p.2.2)

theorem measurable_diskLogRatioRead : Measurable diskLogRatioRead := by
  have hm_int : Measurable fun p : DiskFlowInput × ℝ =>
      p.1.2.2 * diskQuotDerivRead (p.1.1, p.1.2.1, (p.2 : ℂ) * p.1.2.2) /
        diskQuotRead (p.1.1, p.1.2.1, (p.2 : ℂ) * p.1.2.2) := by
    have harg : Measurable fun p : DiskFlowInput × ℝ => (p.1.1, p.1.2.1, (p.2 : ℂ) * p.1.2.2) :=
      (measurable_fst.comp measurable_fst).prodMk ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        ((Complex.continuous_ofReal.measurable.comp measurable_snd).mul (measurable_snd.comp (measurable_snd.comp measurable_fst))))
    exact ((measurable_snd.comp (measurable_snd.comp measurable_fst)).mul (measurable_diskQuotDerivRead.comp harg)).div
      (measurable_diskQuotRead.comp harg)
  exact ((Complex.continuous_ofReal.measurable.comp (NNReal.continuous_coe.measurable.comp
    (measurable_fst.comp measurable_snd))).neg).add
    (hm_int.stronglyMeasurable.integral_prod_right (ν := (volume : Measure ℝ).restrict (Ioc 0 1))).measurable

theorem diskLogRatioRead_eq (c : InteractingSLE.Sec2.Assembly.PCode) (t : ℝ≥0) {w : ℂ} (hw : w ∈ D) :
    diskLogRatioRead (c, t, w) = logRatio D (radialInv (decodeAngle c) t) (-(t : ℝ)) w := by
  have hWc := contW (continuous_decodeAngle c) t
  obtain ⟨hL_diff, hL0, hLexp⟩ := logRatio_radialInv hWc
  let L := logRatio D (radialInv (decodeAngle c) t) (-(t : ℝ))
  have hq_eq (z : ℂ) (hz : z ∈ D) : diskQuotRead (c, t, z) = Complex.exp (L z) := by
    unfold diskQuotRead
    by_cases hz0 : z = 0
    · subst hz0; rw [if_pos rfl, diskInvDerivRead_eq c t hz]
      have h1 : HasDerivAt (fun u : ℂ => u * Complex.exp (L u))
          (1 * Complex.exp (L 0) + 0 * (Complex.exp (L 0) * deriv L 0)) 0 :=
        (hasDerivAt_id 0).mul ((Complex.hasDerivAt_exp (L 0)).comp 0
          (hL_diff.differentiableAt (RadGen.isOpen_D.mem_nhds hz)).hasDerivAt)
      have h2 : (fun u => u * Complex.exp (L u)) =ᶠ[𝓝 (0 : ℂ)] radialInv (decodeAngle c) t :=
        Filter.mem_of_superset (RadGen.isOpen_D.mem_nhds hz) fun u hu => (hLexp u hu).symm
      rw [← h2.deriv_eq, h1.deriv]; simp
    · rw [if_neg hz0]; unfold diskInvRead; rw [if_pos hz, hLexp z hz, mul_div_cancel_left₀ _ hz0]
  have hqd_eq (z : ℂ) (hz : z ∈ D) : diskQuotDerivRead (c, t, z) = Complex.exp (L z) * deriv L z := by
    have hdiff : HasDerivAt (fun u => Complex.exp (L u)) (Complex.exp (L z) * deriv L z) z :=
      (Complex.hasDerivAt_exp (L z)).comp z (hL_diff.differentiableAt (RadGen.isOpen_D.mem_nhds hz)).hasDerivAt
    have hstep : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall fun k => ?_)
      · simpa using (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      · simp only [mem_compl_iff, mem_singleton_iff, one_div, inv_eq_zero]
        exact_mod_cast (by positivity : (0 : ℝ) < (k : ℝ) + 1).ne'
    have hlim : Tendsto (fun k : ℕ =>
        (Complex.exp (L (z + 1 / ((k : ℝ) + 1))) - Complex.exp (L z)) * ((k : ℝ) + 1))
        atTop (𝓝 (Complex.exp (L z) * deriv L z)) := by
      have hslope := (hasDerivAt_iff_tendsto_slope_zero.1 hdiff).comp hstep
      refine hslope.congr fun k => ?_
      have hk : ((k : ℝ) + 1 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (k : ℝ) + 1).ne'
      simp only [Function.comp_apply, smul_eq_mul]; field_simp [hk]
    have hev : ∀ᶠ k : ℕ in atTop,
        (diskQuotRead (c, t, z + 1 / ((k : ℝ) + 1)) - diskQuotRead (c, t, z)) * ((k : ℝ) + 1) =
        (Complex.exp (L (z + 1 / ((k : ℝ) + 1))) - Complex.exp (L z)) * ((k : ℝ) + 1) := by
      have hadd : Tendsto (fun k : ℕ => z + 1 / ((k : ℝ) + 1)) atTop (𝓝 z) := by
        simpa using tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      filter_upwards [hadd.eventually (RadGen.isOpen_D.mem_nhds hz)] with k hkD
      rw [hq_eq _ hkD, hq_eq _ hz]
    exact (hlim.congr' hev.symm).limUnder_eq
  have hmem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (s : ℂ) * w ∈ D := by
    change (s : ℂ) * w ∈ Metric.ball (0 : ℂ) 1
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    have hw1 : ‖w‖ < 1 := by rwa [D, Metric.mem_ball, dist_zero_right] at hw
    nlinarith [norm_nonneg w, hs.2]
  have hray_deriv (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun u : ℝ => L ((u : ℂ) * w)) (w * deriv L ((s : ℂ) * w)) s := by
    rw [uIcc_of_le zero_le_one] at hs
    have hlin : HasDerivAt (fun u : ℝ => (u : ℂ) * w) w s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const w)
    simpa [mul_comm] using ((hL_diff.differentiableAt (RadGen.isOpen_D.mem_nhds (hmem s hs))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hlin
  have hcont_int : ContinuousOn (fun s : ℝ => w * deriv L ((s : ℂ) * w)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (((hL_diff.deriv RadGen.isOpen_D).continuousOn).comp
      (Complex.continuous_ofReal.continuousOn.mul continuousOn_const) fun s hs => hmem s hs)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hray_deriv (hcont_int.intervalIntegrable)
  rw [intervalIntegral.integral_of_le zero_le_one] at hftc
  have heq_int : (∫ s in Ioc (0 : ℝ) 1,
      w * diskQuotDerivRead (c, t, (s : ℂ) * w) / diskQuotRead (c, t, (s : ℂ) * w)) =
      ∫ s in Ioc (0 : ℝ) 1, w * deriv L ((s : ℂ) * w) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have hz := hmem s ⟨hs.1.le, hs.2⟩
    rw [hqd_eq _ hz, hq_eq _ hz]
    have hne : Complex.exp (L ((s : ℂ) * w)) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hne]
  unfold diskLogRatioRead
  rw [heq_int, hftc]
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, hL0]
  ring

theorem measurable_circleWord_strength (q : ℝ) : Measurable (fun a : CircleWord => a.strength q) := by
  have htot : Measurable (fun a : CircleWord => a.total) := by
    have h := measurable_wordSum (a := (id : CircleWord → CircleWord)) measurable_id
      (f := fun _ _ => (1 : ℝ)) (fun _ => measurable_const)
    refine h.congr (funext fun a => ?_); simp [CircleWord.total]
  unfold CircleWord.strength
  exact measurable_const.add ((measurable_const.add htot).div_const _)

/-- Jointly measurable Borel read of `against (u.survivorMean a q b C t) φ` from `(a, fullRecordCode (u.record a t))`. -/
def diskSurvivorMeanCodeRead (q b C : ℝ) (φ : DiskTest) (a : CircleWord) (rc : FullRecCode) : ℝ :=
  ∫ w in D,
    (rc.2.2.harmonic q C w -
      (a.strength q * (diskLogRatioRead (rc.2.1.1, rc.1, w)).im -
        chi q * (diskLogDerivRead (rc.2.1.1, rc.1, w)).im +
        b * (diskLogRatioRead (rc.2.1.1, rc.1, w)).re)) *
    (‖diskInvDerivRead (rc.2.1.1, rc.1, w)‖ ^ 2 * φ (diskInvRead (rc.2.1.1, rc.1, w)))

theorem measurable_diskSurvivorMeanCodeRead (q b C : ℝ) (φ : DiskTest) :
    Measurable fun p : CircleWord × FullRecCode => diskSurvivorMeanCodeRead q b C φ p.1 p.2 := by
  have harg : Measurable fun p : (CircleWord × FullRecCode) × ℂ => (p.1.2.2.1.1, p.1.2.1, p.2) :=
    (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hm_int : Measurable fun p : (CircleWord × FullRecCode) × ℂ =>
      (p.1.2.2.2.harmonic q C p.2 -
        (p.1.1.strength q * (diskLogRatioRead (p.1.2.2.1.1, p.1.2.1, p.2)).im -
          chi q * (diskLogDerivRead (p.1.2.2.1.1, p.1.2.1, p.2)).im +
          b * (diskLogRatioRead (p.1.2.2.1.1, p.1.2.1, p.2)).re)) *
      (‖diskInvDerivRead (p.1.2.2.1.1, p.1.2.1, p.2)‖ ^ 2 * φ (diskInvRead (p.1.2.2.1.1, p.1.2.1, p.2))) := by
    have h1 := (measurable_wordHarmonic q C).comp
      ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd)
    have h2 := ((measurable_circleWord_strength q).comp (measurable_fst.comp measurable_fst)).mul
      (Complex.measurable_im.comp (measurable_diskLogRatioRead.comp harg))
    have h3 := measurable_const.mul (Complex.measurable_im.comp (measurable_diskLogDerivRead.comp harg))
    have h4 := measurable_const.mul (Complex.measurable_re.comp (measurable_diskLogRatioRead.comp harg))
    have h5 := ((measurable_diskInvDerivRead.comp harg).norm.pow_const 2).mul
      (φ.continuous.measurable.comp (measurable_diskInvRead.comp harg))
    exact (h1.sub ((h2.sub h3).add h4)).mul h5
  exact (hm_int.stronglyMeasurable.integral_prod_right (ν := (volume : Measure ℂ).restrict D)).measurable

/-- Two continuous complex functions on a preconnected set with equal exponentials and equal value
at one base point are equal everywhere on the set. -/
theorem eqOn_of_exp_eqOn_preconnected {U : Set ℂ} (hU : IsPreconnected U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    {f g : ℂ → ℂ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hexp : ∀ z ∈ U, Complex.exp (f z) = Complex.exp (g z)) (h0 : f z₀ = g z₀) :
    EqOn f g U := by
  let h : ℂ → ℝ := fun z => ((f z - g z).im) / (2 * π)
  have hre : ∀ z ∈ U, (f z - g z).re = 0 := fun z hz => by
    have h1 : Complex.exp (f z - g z) = 1 := by
      rw [Complex.exp_sub, hexp z hz, div_self (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
    have := congrArg Complex.re hk
    simpa [Complex.mul_re] using this
  have hint : ∀ z ∈ U, ∃ k : ℤ, h z = (k : ℝ) := fun z hz => by
    have h1 : Complex.exp (f z - g z) = 1 := by
      rw [Complex.exp_sub, hexp z hz, div_self (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
    have him := congrArg Complex.im hk
    simp [Complex.mul_im, Complex.mul_re] at him
    have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
    exact ⟨k, by dsimp [h]; rw [div_eq_iff h2pi]; linarith⟩
  have hh_cont : ContinuousOn h U :=
    (Complex.continuous_im.comp_continuousOn (hf.sub hg)).div_const (2 * π)
  have hconn : IsPreconnected (h '' U) := hU.image h hh_cont
  have hh0 : h z₀ = 0 := by simp [h, h0]
  intro z hz
  have hhz : h z = 0 := by
    by_contra hne
    have hmem : h z ∈ h '' U := ⟨z, hz, rfl⟩
    have hmem0 : (0 : ℝ) ∈ h '' U := ⟨z₀, hz₀, hh0⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨k, hk⟩ := hint z hz
      have hk_le : (k : ℝ) ≤ -1 := by
        have : k ≤ -1 := Int.le_sub_one_of_lt (by exact_mod_cast (hk ▸ hlt : (k : ℝ) < (0 : ℤ)))
        exact_mod_cast this
      obtain ⟨w, hw, hhw⟩ := hconn.Icc_subset hmem hmem0 (show (-1 / 2 : ℝ) ∈ Icc (h z) 0 from ⟨by linarith, by norm_num⟩)
      obtain ⟨m, hm⟩ := hint w hw
      have h1 : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith)
      have h2 : m < (0 : ℤ) := by exact_mod_cast (show (m : ℝ) < 0 by linarith)
      omega
    · obtain ⟨k, hk⟩ := hint z hz
      have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by
        have : (1 : ℤ) ≤ k := by exact_mod_cast (hk ▸ hgt : ((0 : ℤ) : ℝ) < (k : ℝ))
        exact_mod_cast this
      obtain ⟨w, hw, hhw⟩ := hconn.Icc_subset hmem0 hmem (show (1 / 2 : ℝ) ∈ Icc 0 (h z) from ⟨by norm_num, by linarith⟩)
      obtain ⟨m, hm⟩ := hint w hw
      have h1 : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
      have h2 : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
      omega
  have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
  have him0 : (f z - g z).im = 0 := (div_eq_zero_iff.1 hhz).resolve_right h2pi
  have hsub0 : f z - g z = 0 := Complex.ext (hre z hz) him0
  exact sub_eq_zero.1 hsub0

theorem diskSurvivorMeanCodeRead_eq {q b C : ℝ} {φ : DiskTest} {a : CircleWord} {u : Radial}
    (hWc : Continuous u.W) {t : ℝ≥0} (hφ : tsupport (φ : ℂ → ℝ) ⊆ u.dom t) :
    diskSurvivorMeanCodeRead q b C φ a (fullRecordCode (u.record a t)) =
      against (u.survivorMean a q b C t) φ := by
  let ang := (fullRecordCode (u.record a t)).2.1.1
  have hWeq : EqOn (decodeAngle ang) u.W (Icc 0 t) := fun s hs => by
    change decodeAngle (InteractingSLE.Sec2.Assembly.enc (fun v => u.W (min t v))) s = u.W s
    rw [decodeAngle_enc (hWc.comp (continuous_const.min continuous_id)), min_eq_right hs.2]
  have hinv_eq : EqOn (radialInv (decodeAngle ang) t) (u.inv t) D := fun w hw => by
    have hw1 : ‖w‖ < 1 := by rwa [D, Metric.mem_ball, dist_zero_right] at hw
    have hst := N20_1T.radialInv_stable (contW (continuous_decodeAngle ang) t) (contW hWc t) hw1 le_rfl le_rfl (ε := 0)
      (fun s hs => by
        rw [hWeq ⟨bot_le, Real.toNNReal_le_iff_le_coe.2 hs.2⟩]; simp)
    simp only [mul_zero, gronwallBound_ε0, sub_self, norm_zero, zero_mul] at hst
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hst)
  have hderiv_eq (w : ℂ) (hw : w ∈ D) :
      deriv (radialInv (decodeAngle ang) t) w = deriv (u.inv t) w :=
    (Filter.mem_of_superset (RadGen.isOpen_D.mem_nhds hw) hinv_eq).deriv_eq
  have hlr_eq (w : ℂ) (hw : w ∈ D) :
      logRatio D (radialInv (decodeAngle ang) t) (-(t : ℝ)) w = logRatio D (u.inv t) (-(t : ℝ)) w := by
    obtain ⟨hl1, hl10, hl1e⟩ := logRatio_radialInv (contW (continuous_decodeAngle ang) t)
    obtain ⟨hl2, hl20, hl2e⟩ := logRatio_radialInv (contW hWc t)
    have hconn : IsPreconnected D := (convex_ball (0 : ℂ) 1).isPreconnected
    exact eqOn_of_exp_eqOn_preconnected hconn (by simp [D]) hl1.continuousOn hl2.continuousOn
      (fun z hz => by
        by_cases hz0 : z = 0
        · subst hz0; rw [hl10, hl20]
        · have h1 := hl1e z hz; have h2 := hl2e z hz; rw [hinv_eq hz] at h1
          exact mul_left_cancel₀ hz0 (h1.symm.trans h2)) (by rw [hl10, hl20]) hw
  have hld_eq (w : ℂ) (hw : w ∈ D) :
      logDeriv D (radialInv (decodeAngle ang) t) (-(t : ℝ)) w = logDeriv D (u.inv t) (-(t : ℝ)) w := by
    obtain ⟨hd1, hd10, hd1e⟩ := radialInv_logDeriv_spec (contW (continuous_decodeAngle ang) t)
    obtain ⟨hd2, hd20, hd2e⟩ := radialInv_logDeriv_spec (contW hWc t)
    have hconn : IsPreconnected D := (convex_ball (0 : ℂ) 1).isPreconnected
    exact eqOn_of_exp_eqOn_preconnected hconn (by simp [D]) hd1.continuousOn hd2.continuousOn
      (fun z hz => by rw [hd1e z hz, hd2e z hz, hderiv_eq z hz]) (by rw [hd10, hd20]) hw
  let U : Window := ⟨u.dom t, RadGen.isOpen_radialDomain (contW hWc t)⟩
  let φU : TestOn U := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
  have hconf_g : IsConformalBijection (u.g t) U dWin := by
    simpa only [points_diskWin] using radialMap_conformal (contW hWc t)
  have hchg := integral_mul_confPushTest hconf_g φU (fun w => u.survivorMean a q b C t (u.inv t w))
  have hpush_val (w : ℂ) (hw : w ∈ D) :
      confPushTest hconf_g φU w = ‖deriv (u.inv t) w‖ ^ 2 * φ (u.inv t w) := by
    change SmallGammaGeodesics.CC.confPullFun (Function.invFunOn (u.g t) U) dWin φU w = _
    have hw' : w ∈ (dWin : Set ℂ) := by rwa [points_diskWin]
    have hinv_on : Function.invFunOn (u.g t) (u.dom t) =ᶠ[𝓝 w] u.inv t := by
      refine Filter.mem_of_superset (RadGen.isOpen_D.mem_nhds hw) fun y hy => ?_
      have hyU := (RadGen.bijOn_radialInv (contW hWc t)).mapsTo hy
      have h1 := hconf_g.2.injOn.leftInvOn_invFunOn hyU
      rwa [(RadGen.invOn_radial (contW hWc t)).1 hy] at h1
    simp only [SmallGammaGeodesics.CC.confPullFun, indicator_of_mem hw', hinv_on.self_of_nhds, hinv_on.deriv_eq]; rfl
  have hlhs : (∫ z, u.survivorMean a q b C t (u.inv t (u.g t z)) * φU z) = against (u.survivorMean a q b C t) φ := by
    unfold against
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : φ z = 0
    · simp [φU, hz]
    · rw [(RadGen.invOn_radial (contW hWc t)).2 (hφ (subset_tsupport _ hz))]; rfl
  rw [← hlhs, ← hchg, ← integral_indicator RadGen.isOpen_D.measurableSet]
  unfold diskSurvivorMeanCodeRead
  rw [← integral_indicator RadGen.isOpen_D.measurableSet]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  by_cases hw : w ∈ D
  · rw [indicator_of_mem hw, indicator_of_mem hw, hpush_val w hw,
      diskInvRead, if_pos hw, diskInvDerivRead_eq ang t hw, diskLogRatioRead_eq ang t hw,
      diskLogDerivRead_eq ang t hw, hinv_eq hw, hderiv_eq w hw, hlr_eq w hw, hld_eq w hw]
    have hmean := radial_rechart_mean hWc a q b C t hw
    change ((u.atCut a t).harmonic q C w - diskRechartShift u a q b t w) * _ = _
    congr 1; dsimp [diskRechartShift]; linarith
  · have h0 : confPushTest hconf_g φU w = 0 :=
      (confPushTest hconf_g φU).zero_on_compl (by rwa [points_diskWin])
    rw [indicator_of_notMem hw, indicator_of_notMem hw]

/-- Borel code version of `diskRecordCov φ φ`. -/
def diskRecordCovCode (φ : DiskTest) (rc : FullRecCode) : ℝ :=
  greenCov D φ φ - ∫ u in (0 : ℝ)..(rc.1 : ℝ),
    diskTestPoissonRead φ (rc.2.1.1, u.toNNReal) * diskTestPoissonRead φ (rc.2.1.1, u.toNNReal)

theorem measurable_diskRecordCovCode (φ : DiskTest) : Measurable (diskRecordCovCode φ) := by
  have h : Measurable fun p : FullRecCode × ℝ => diskTestPoissonRead φ (p.1.2.1.1, p.2.toNNReal) :=
    (measurable_diskTestPoissonRead φ).comp
      ((measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
        (continuous_real_toNNReal.measurable.comp measurable_snd))
  exact measurable_const.sub (measurable_intervalIntegral_at (h.mul h) measurable_fst)

theorem diskRecordCovCode_eq {φ : DiskTest} {a : CircleWord} {u : Radial}
    (hWc : Continuous u.W) {t : ℝ≥0} (hφ : tsupport (φ : ℂ → ℝ) ⊆ u.dom t) :
    diskRecordCovCode φ (fullRecordCode (u.record a t)) = greenCov (u.dom t) φ φ := by
  have hvar := radial_survivor_variance hWc t φ hφ
  have hEq : (∫ s in (0 : ℝ)..(t : ℝ),
      diskTestPoissonRead φ ((fullRecordCode (u.record a t)).2.1.1, s.toNNReal) *
      diskTestPoissonRead φ ((fullRecordCode (u.record a t)).2.1.1, s.toNNReal)) =
      ∫ s in (0 : ℝ)..(t : ℝ), (against (u.poisson s.toNNReal) φ) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.2)] at hs
    have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
    change diskTestPoissonRead φ (InteractingSLE.Sec2.Assembly.enc (u.past t).1, s.toNNReal) *
      diskTestPoissonRead φ (InteractingSLE.Sec2.Assembly.enc (u.past t).1, s.toNNReal) = _
    rw [diskTestPoissonRead_past hWc hst φ, sq]
  unfold diskRecordCovCode
  change greenCov D φ φ - _ = _
  rw [show (fullRecordCode (u.record a t)).1 = t from rfl, hEq]
  linarith

/-- Clamped jointly measurable characteristic function read from `(a, fullRecordCode (u.record a t))`,
unconditionally bounded in norm by `1` everywhere. -/
def diskSurvivorCharCode (q b C : ℝ) (φ : DiskTest) (a : CircleWord) (rc : FullRecCode) : ℂ :=
  charGaussian (diskSurvivorMeanCodeRead q b C φ a rc) (max (diskRecordCovCode φ rc) 0)

theorem measurable_diskSurvivorCharCode (q b C : ℝ) (φ : DiskTest) :
    Measurable fun p : CircleWord × FullRecCode => diskSurvivorCharCode q b C φ p.1 p.2 := by
  unfold diskSurvivorCharCode charGaussian
  exact Complex.measurable_exp.comp
    ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_diskSurvivorMeanCodeRead q b C φ))).sub
      ((Complex.continuous_ofReal.measurable.comp
        ((measurable_diskRecordCovCode φ).comp measurable_snd |>.max measurable_const)).div_const 2))

theorem norm_diskSurvivorCharCode_le_one (q b C : ℝ) (φ : DiskTest) (a : CircleWord) (rc : FullRecCode) :
    ‖diskSurvivorCharCode q b C φ a rc‖ ≤ 1 := by
  unfold diskSurvivorCharCode charGaussian
  rw [Complex.norm_exp]; simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, Complex.div_ofNat_re, zero_sub]
  exact Real.exp_le_one_iff.2 (by linarith [le_max_right (diskRecordCovCode φ rc) 0])

theorem diskSurvivorCharCode_eq {q b C : ℝ} {φ : DiskTest} {a : CircleWord} {u : Radial}
    (hWc : Continuous u.W) {t : ℝ≥0} (hφ : tsupport (φ : ℂ → ℝ) ⊆ u.dom t) :
    diskSurvivorCharCode q b C φ a (fullRecordCode (u.record a t)) =
      charGaussian (against (u.survivorMean a q b C t) φ) (greenCov (u.dom t) φ φ) := by
  have h0 : 0 ≤ greenCov (u.dom t) φ φ :=
    InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg
      (RadGen.isOpen_radialDomain (contW hWc t)) (fun _ hz => RadSew.radialDomain_subset_D hz) φ
  unfold diskSurvivorCharCode
  rw [diskSurvivorMeanCodeRead_eq hWc hφ, diskRecordCovCode_eq hWc hφ, max_eq_left h0]

/-- Restarted disk pair at a radial stopping time `τ`. -/
def restartPair (a : CircleWord) (q b : ℝ) (τ : Radial → ℝ≥0) (x : DiskPair) : DiskPair :=
  (x.1.rest (τ x.1), x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2)

/-- Whenever coincident initial marks stay coincident (`a.gap i = a.gap j → r.gap a i t = r.gap a j t`)
and the cut word is ordered, legality of `a` transfers to `r.atCut a t`. -/
theorem atCut_legal_of_coincident {a : CircleWord} (ha : a.legal) {r : Radial} {t : ℝ≥0}
    (hord : (r.atCut a t).ordered)
    (hcoinc : ∀ i j : a.Idx, a.gap i = a.gap j → r.gap a i t = r.gap a j t) :
    (r.atCut a t).legal := by
  refine ⟨hord, fun x hx => ⟨?_, ?_⟩⟩
  · have heq_sum : (∑ j : (r.atCut a t).Idx, if (r.atCut a t).gap j ≤ x then (r.atCut a t).ρ j else 0) =
        ∑ i : a.Idx, if r.gap a i t ≤ x then a.ρ i else 0 := by
      refine (Fintype.sum_equiv (cutLabel r a t) _ _ fun i => ?_).symm
      simp only [cutLabel_gap, cutLabel_ρ]
    rw [heq_sum]
    by_cases hne : ∃ i : a.Idx, r.gap a i t ≤ x
    · let S : Finset a.Idx := Finset.univ.filter fun i => r.gap a i t ≤ x
      have hSne : S.Nonempty := by obtain ⟨i, hi⟩ := hne; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
      let y := S.sup' hSne a.gap
      obtain ⟨j, hjS, hjy⟩ := Finset.exists_mem_eq_sup' hSne a.gap
      have hj : r.gap a j t ≤ x := (Finset.mem_filter.1 hjS).2
      have hy_eq : y = a.gap j := hjy
      have hy_mem : y ∈ Icc (0 : ℝ) fullTurn := hy_eq ▸ ha.1.2 j
      have hiff : ∀ i : a.Idx, r.gap a i t ≤ x ↔ a.gap i ≤ y := by
        intro i
        constructor
        · intro hi; exact Finset.le_sup' a.gap (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
        · intro hiy
          have hiy' : a.gap i ≤ a.gap j := hy_eq ▸ hiy
          rcases eq_or_lt_of_le hiy' with heq | hlt
          · rw [hcoinc i j heq]; exact hj
          · have hij : i ≤ j := by
              by_contra hnot
              exact not_le_of_gt hlt (ha.1.1 (not_le.1 hnot).le)
            have hcut_le : (r.atCut a t).gap (cutLabel r a t i) ≤ (r.atCut a t).gap (cutLabel r a t j) :=
              hord.1 (show cutLabel r a t i ≤ cutLabel r a t j from hij)
            rw [cutLabel_gap, cutLabel_gap] at hcut_le
            exact hcut_le.trans hj
      simp_rw [hiff]
      exact (ha.2 y hy_mem).1
    · push_neg at hne
      have hz : (∑ i : a.Idx, if r.gap a i t ≤ x then a.ρ i else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => ite_eq_right_iff.2 fun h => (not_lt_of_ge h (hne i)).elim
      rw [hz]; norm_num
  · have heq_sum : (∑ j : (r.atCut a t).Idx, if x ≤ (r.atCut a t).gap j then (r.atCut a t).ρ j else 0) =
        ∑ i : a.Idx, if x ≤ r.gap a i t then a.ρ i else 0 := by
      refine (Fintype.sum_equiv (cutLabel r a t) _ _ fun i => ?_).symm
      simp only [cutLabel_gap, cutLabel_ρ]
    rw [heq_sum]
    by_cases hne : ∃ i : a.Idx, x ≤ r.gap a i t
    · let S : Finset a.Idx := Finset.univ.filter fun i => x ≤ r.gap a i t
      have hSne : S.Nonempty := by obtain ⟨i, hi⟩ := hne; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
      let y := S.inf' hSne a.gap
      obtain ⟨j, hjS, hjy⟩ := Finset.exists_mem_eq_inf' hSne a.gap
      have hj : x ≤ r.gap a j t := (Finset.mem_filter.1 hjS).2
      have hy_eq : y = a.gap j := hjy
      have hy_mem : y ∈ Icc (0 : ℝ) fullTurn := hy_eq ▸ ha.1.2 j
      have hiff : ∀ i : a.Idx, x ≤ r.gap a i t ↔ y ≤ a.gap i := by
        intro i
        constructor
        · intro hi; exact Finset.inf'_le a.gap (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
        · intro hyi
          have hyi' : a.gap j ≤ a.gap i := hy_eq ▸ hyi
          rcases eq_or_lt_of_le hyi' with heq | hlt
          · rw [← hcoinc j i heq]; exact hj
          · have hji : j ≤ i := by
              by_contra hnot
              exact not_le_of_gt hlt (ha.1.1 (not_le.1 hnot).le)
            have hcut_le : (r.atCut a t).gap (cutLabel r a t j) ≤ (r.atCut a t).gap (cutLabel r a t i) :=
              hord.1 (show cutLabel r a t j ≤ cutLabel r a t i from hji)
            rw [cutLabel_gap, cutLabel_gap] at hcut_le
            exact hj.trans hcut_le
      simp_rw [hiff]
      exact (ha.2 y hy_mem).2
    · push_neg at hne
      have hz : (∑ i : a.Idx, if x ≤ r.gap a i t then a.ρ i else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => ite_eq_right_iff.2 fun h => (not_lt_of_ge h (hne i)).elim
      rw [hz]; norm_num

/-! ### Dyadic upper approximation of `RecordStop` -/

/-- Dyadic upper approximation `σ_n r := ⌈2^n * σ r⌉ / 2^n` taking values in `ℚ≥0`. -/
def dyadicUpper (σ : Radial → ℝ≥0) (n : ℕ) (r : Radial) : ℝ≥0 :=
  ((⌈(σ r : ℝ) * (2 : ℝ) ^ n⌉₊ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n

theorem le_dyadicUpper (σ : Radial → ℝ≥0) (n : ℕ) (r : Radial) :
    σ r ≤ dyadicUpper σ n r := by
  unfold dyadicUpper
  rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat,
    le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)]
  exact Nat.le_ceil _

theorem dyadicUpper_antitone (σ : Radial → ℝ≥0) (r : Radial) :
    Antitone (fun n => dyadicUpper σ n r) := by
  refine antitone_nat_of_succ_le fun n => ?_
  unfold dyadicUpper
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_le_div_iff₀ (by positivity) h2n]
  have hceil : ⌈(σ r : ℝ) * 2 ^ (n + 1)⌉₊ ≤ 2 * ⌈(σ r : ℝ) * 2 ^ n⌉₊ := by
    rw [Nat.ceil_le]
    have h1 := Nat.le_ceil ((σ r : ℝ) * 2 ^ n)
    push_cast; rw [pow_succ]; linarith
  have hceilR : (⌈(σ r : ℝ) * 2 ^ (n + 1)⌉₊ : ℝ) ≤ 2 * (⌈(σ r : ℝ) * 2 ^ n⌉₊ : ℝ) := by
    exact_mod_cast hceil
  rw [pow_succ]; nlinarith

theorem dyadicUpper_sub_le (σ : Radial → ℝ≥0) (n : ℕ) (r : Radial) :
    (dyadicUpper σ n r : ℝ) - (σ r : ℝ) ≤ (2 : ℝ)⁻¹ ^ n := by
  have h1 : (⌈(σ r : ℝ) * (2 : ℝ) ^ n⌉₊ : ℝ) < (σ r : ℝ) * (2 : ℝ) ^ n + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2 : (dyadicUpper σ n r : ℝ) = (⌈(σ r : ℝ) * (2 : ℝ) ^ n⌉₊ : ℝ) / (2 : ℝ) ^ n := by
    simp [dyadicUpper]
  rw [h2, div_sub' hpos.ne', div_le_iff₀ hpos]
  have hmul : (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
  linarith [hmul]

theorem tendsto_dyadicUpper (σ : Radial → ℝ≥0) (r : Radial) :
    Tendsto (fun n => dyadicUpper σ n r) atTop (𝓝 (σ r)) := by
  rw [← NNReal.tendsto_coe]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by
      have h0 : Tendsto (fun n : ℕ => (σ r : ℝ) + (2 : ℝ)⁻¹ ^ n) atTop (𝓝 ((σ r : ℝ) + 0)) :=
        tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      simpa using h0)
    (fun n => NNReal.coe_le_coe.2 (le_dyadicUpper σ n r))
    (fun n => by linarith [dyadicUpper_sub_le σ n r])

/-- Upper dyadic approximation preserves `RecordStop`. -/
theorem recordStop_dyadicUpper {ν : Measure Radial} {σ : Radial → ℝ≥0}
    (hσ : RecordStop ν Radial.past σ) (n : ℕ) :
    RecordStop ν Radial.past (dyadicUpper σ n) := by
  have hstep_m : Measurable (fun t : ℝ≥0 => ((⌈(t : ℝ) * (2 : ℝ) ^ n⌉₊ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) := by
    have hmono : Monotone (fun t : ℝ≥0 => ⌈(t : ℝ) * (2 : ℝ) ^ n⌉₊) := fun a b hab =>
      Nat.ceil_mono (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hab) (by positivity))
    exact ((measurable_from_top.comp hmono.measurable).div_const _)
  refine ⟨hstep_m.comp_aemeasurable hσ.1, fun t => ?_⟩
  let k : ℕ := ⌊(t : ℝ) * (2 : ℝ) ^ n⌋₊
  let d : ℝ≥0 := (k : ℝ≥0) / (2 : ℝ≥0) ^ n
  have hd_le : d ≤ t := by
    rw [← NNReal.coe_le_coe]
    simp only [d, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)]
    exact Nat.floor_le (by positivity)
  have hiff : ∀ r : Radial, dyadicUpper σ n r ≤ t ↔ σ r ≤ d := fun r => by
    unfold dyadicUpper
    rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
    simp only [d, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n), le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)]
    constructor
    · intro h
      have hk : ⌈(σ r : ℝ) * 2 ^ n⌉₊ ≤ k := (Nat.le_floor_iff (by positivity)).2 h
      exact Nat.ceil_le.1 hk
    · intro h
      have hk : ⌈(σ r : ℝ) * 2 ^ n⌉₊ ≤ k := Nat.ceil_le.2 h
      exact ((Nat.le_floor_iff (by positivity)).1 hk)
  obtain ⟨A, hA_past, hA_ae⟩ := hσ.2 d
  -- `Radial.past d` factors measurably through `Radial.past t` for `d ≤ t`!
  let proj : (Angle × (ℕ → Angle) × ℝ≥0∞) → (Angle × (ℕ → Angle) × ℝ≥0∞) :=
    fun p => (fun u => p.1 (min d u), fun i u => p.2.1 i (min d u), if p.2.2 ≤ d then p.2.2 else ⊤)
  have hproj_m : Measurable proj := by
    refine (measurable_pi_lambda _ fun u => (measurable_pi_apply (min d u)).comp measurable_fst).prodMk
      ((measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun u =>
        (measurable_pi_apply (min d u)).comp ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk
        (Measurable.ite (measurableSet_le measurable_snd.snd measurable_const) measurable_snd.snd measurable_const))
  have hproj_eq : ∀ r : Radial, proj (r.past t) = r.past d := fun r => by
    refine Prod.ext (funext fun u => ?_) (Prod.ext (funext fun i => funext fun u => ?_) ?_)
    · simp only [proj, Radial.past, min_left_comm, min_eq_left hd_le]
    · simp only [proj, Radial.past, min_left_comm, min_eq_left hd_le]
    · simp only [proj, Radial.past]
      by_cases h1 : r.life ≤ (d : ℝ≥0∞)
      · have h2 : r.life ≤ (t : ℝ≥0∞) := h1.trans (ENNReal.coe_le_coe.2 hd_le)
        simp [h1, h2]
      · by_cases h2 : r.life ≤ (t : ℝ≥0∞)
        · simp [h1, h2]
        · simp [h1, h2]
  obtain ⟨S, hSm, rfl⟩ := hA_past
  refine ⟨(fun r => r.past t) ⁻¹' (proj ⁻¹' S), ⟨proj ⁻¹' S, hproj_m hSm, rfl⟩, ?_⟩
  filter_upwards [hA_ae] with r hr
  change (dyadicUpper σ n r ≤ t) ↔ proj (r.past t) ∈ S
  rw [hiff r, hproj_eq r]
  exact hr

/-! ### Compact exhaustion, survivor-mean continuity, and `greenCov` continuity along `t_n ↓ t` -/

theorem eventually_subset_dom_of_tendsto_ge {r : Radial} (hval : r.valid) (hlife : r.life = ⊤)
    (hWc : Continuous r.W) {t : ℝ≥0} {tn : ℕ → ℝ≥0}
    (hle : ∀ n, t ≤ tn n) (htend : Tendsto tn atTop (𝓝 t))
    {K : Set ℂ} (hK : IsCompact K) (hKsub : K ⊆ r.dom t) :
    ∀ᶠ n in atTop, K ⊆ r.dom (tn n) := by
  have hdom_open : IsOpen (r.dom t) := RadGen.isOpen_radialDomain (contW hWc t)
  have h0_mem : (0 : ℂ) ∈ r.dom t := RadGen.zero_mem_radialDomain (contW hWc t)
  have hconn : IsConnected (r.dom t) := by
    have hbij := RadGen.bijOn_radialInv (contW hWc t)
    rw [← hbij.image_eq]
    exact (convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩ |>.image _
      (radialInv_differentiableOn (contW hWc t)).continuousOn
  have hpconn : IsPathConnected (r.dom t) :=
    hdom_open.isConnected_iff_isPathConnected.1 hconn
  have hex_compact_conn : ∃ L : Set ℂ, IsCompact L ∧ IsConnected L ∧ (0 : ℂ) ∈ L ∧ K ⊆ L ∧ L ⊆ r.dom t := by
    have hcov : ∀ z ∈ K, ∃ r_z > 0, Metric.closedBall z r_z ⊆ r.dom t ∧
        ∃ γ : Path (0 : ℂ) z, range γ ⊆ r.dom t := fun z hz => by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hdom_open z (hKsub hz)
      obtain ⟨γ, hγ⟩ := hpconn.joinedIn 0 h0_mem z (hKsub hz)
      exact ⟨δ / 2, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hball, γ,
        by rintro _ ⟨u, rfl⟩; exact hγ u⟩
    choose rz hrz hball γ hγ using hcov
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun z : K => Metric.ball z.1 (rz z.1 z.2))
      (fun z => isOpen_ball) (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hrz z hz)⟩)
    let L : Set ℂ := insert (0 : ℂ) (⋃ z ∈ s, Metric.closedBall z.1 (rz z.1 z.2) ∪ range (γ z.1 z.2))
    refine ⟨L, ?_, ?_, mem_insert _ _, ?_, ?_⟩
    · exact isCompact_singleton.union (s.isCompact_biUnion fun z _ =>
        (isCompact_closedBall _ _).union (isCompact_range (γ z.1 z.2).continuous))
    · refine ⟨⟨0, mem_insert _ _⟩, ?_⟩
      have hset : ⋃₀ insert {(0 : ℂ)} ((fun z : K => Metric.closedBall z.1 (rz z.1 z.2) ∪ range (γ z.1 z.2)) '' (s : Set K)) = L := by
        ext w; simp [L]
      rw [← hset]
      refine isPreconnected_sUnion (0 : ℂ) ?_ ?_
      · rintro _ (rfl | ⟨z, -, rfl⟩)
        · exact mem_singleton 0
        · exact Or.inr ⟨0, (γ z.1 z.2).source⟩
      · rintro _ (rfl | ⟨z, -, rfl⟩)
        · exact isPreconnected_singleton
        · exact ((convex_closedBall z.1 (rz z.1 z.2)).isPreconnected).union z.1
            (mem_closedBall_self (hrz z.1 z.2).le) ⟨1, (γ z.1 z.2).target⟩
            (isPreconnected_range (γ z.1 z.2).continuous)
    · intro z hz
      obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (hs hz)
      exact mem_insert_of_mem _ (mem_biUnion hw (Or.inl (ball_subset_closedBall hzw)))
    · rintro w (rfl | hw)
      · exact h0_mem
      · obtain ⟨z, -, hzw | hzw⟩ := mem_iUnion₂.1 hw
        · exact hball z.1 z.2 hzw
        · exact hγ z.1 z.2 hzw
  obtain ⟨L, hLc, hLconn, h0L, hKL, hLdom⟩ := hex_compact_conn
  have htip_cont : Continuous r.tip := by
    refine continuousOn_univ.1 ?_
    have hset : {u : ℝ≥0 | (u : ℝ≥0∞) < r.life} = univ := by ext u; simp [hlife]
    rw [← hset]; exact hval.1
  have ht_compl : r.tip t ∈ Lᶜ := fun hmem => by
    have h1 := (hval.2 t (by simp [hlife])).2.2.2.2.2
    have hsub : r.dom t ⊆ r.residual t := h1 ▸ connectedComponentIn_subset _ _
    exact (hsub (hLdom hmem)).2 ⟨t, ⟨bot_le, le_rfl⟩, rfl⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.1 (hLc.isClosed.isOpen_compl.preimage htip_cont) t ht_compl
  filter_upwards [htend.eventually (Metric.ball_mem_nhds t hδ_pos)] with n hn
  have hL_disj : Disjoint L (r.trace (tn n)) := by
    rw [Set.disjoint_left]
    rintro z hzL ⟨u, ⟨-, hu⟩, rfl⟩
    by_cases hut : u ≤ t
    · have h1 := (hval.2 t (by simp [hlife])).2.2.2.2.2
      have hsub : r.dom t ⊆ r.residual t := h1 ▸ connectedComponentIn_subset _ _
      exact (hsub (hLdom hzL)).2 ⟨u, ⟨bot_le, hut⟩, rfl⟩
    · have hu_ball : u ∈ Metric.ball t δ := by
        rw [Metric.mem_ball] at hn ⊢
        have h1 : t < u := lt_of_not_ge hut
        have h2 : dist u t = (u : ℝ) - (t : ℝ) := by
          rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h1.le))]
        have h3 : dist (tn n) t = (tn n : ℝ) - (t : ℝ) := by
          rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 (hle n)))]
        rw [h2]; rw [h3] at hn
        linarith [NNReal.coe_le_coe.2 hu]
      exact hδ hu_ball hzL
  have hL_res : L ⊆ r.residual (tn n) := fun z hz =>
    ⟨RadSew.radialDomain_subset_D (hLdom hz), Set.disjoint_left.1 hL_disj hz⟩
  have hL_domn : L ⊆ r.dom (tn n) := by
    rw [(hval.2 (tn n) (by simp [hlife])).2.2.2.2.2]
    exact hLconn.isPreconnected.subset_connectedComponentIn h0L hL_res
  exact hKL.trans hL_domn

/-- Continuity of `t ↦ greenCov (r.dom t) φ φ` along `tn ↓ t` (5-line proof from `radial_survivor_variance`!). -/
theorem tendsto_greenCov_dom_of_tendsto_ge {r : Radial} (hval : r.valid) (hlife : r.life = ⊤)
    (hWc : Continuous r.W) {t : ℝ≥0} {tn : ℕ → ℝ≥0}
    (hanti : Antitone tn) (hle : ∀ n, t ≤ tn n) (htend : Tendsto tn atTop (𝓝 t))
    {φ : DiskTest} (hφ : tsupport (φ : ℂ → ℝ) ⊆ r.dom t) :
    Tendsto (fun n => greenCov (r.dom (tn n)) φ φ) atTop (𝓝 (greenCov (r.dom t) φ φ)) := by
  obtain ⟨N, hN⟩ := (eventually_subset_dom_of_tendsto_ge hval hlife hWc hle htend
    φ.hasCompactSupport.isCompact hφ).exists
  -- For every `n ≥ N`, `tsupport φ ⊆ r.dom (tn N) ⊆ r.dom (tn n) ⊆ r.dom t`!
  have hsub_n : ∀ n ≥ N, tsupport (φ : ℂ → ℝ) ⊆ r.dom (tn n) := fun n hn =>
    hN.trans (radial_dom_subset_before (hanti hn))
  let f : ℝ → ℝ := fun v => (against (r.poisson v.toNNReal) φ) ^ 2
  have hf_int : IntervalIntegrable f volume 0 (tn N : ℝ) := by
    -- `(v, z) ↦ r.poisson v.toNNReal z` is continuous on compact `Icc 0 (tn N) ×ˢ tsupport φ`,
    -- giving a uniform bound `M` so `v ↦ against (r.poisson v.toNNReal) φ` is continuous by dominated convergence!
    have hW := contW hWc (tn N)
    have hU := RadGen.isOpen_radialDomain hW
    have hpo_cont : ContinuousOn (fun p : ℝ × ℂ => r.poisson p.1.toNNReal p.2) (Icc 0 (tn N : ℝ) ×ˢ tsupport (φ : ℂ → ℝ)) := by
      have hg_c : ContinuousOn (fun p : ℝ × ℂ => r.g p.1.toNNReal p.2) (Icc 0 (tn N : ℝ) ×ˢ tsupport (φ : ℂ → ℝ)) :=
        (N21_3.continuousOn_radialMap2 hU (RadGen.continuousOn_radialMap hW)).mono fun p ⟨hp1, hp2⟩ => ⟨hp1, hN hp2⟩
      have hF_c : ContinuousOn (fun p : ℝ × ℂ => radialImageFactor r.W p.1 p.2) (Icc 0 (tn N : ℝ) ×ˢ tsupport (φ : ℂ → ℝ)) :=
        hg_c.mul ((cis_continuousOn hW).comp continuousOn_fst fun _ h => h.1)
      refine (Complex.continuous_re.comp_continuousOn
        (continuousOn_radialQ.comp hF_c fun p ⟨hp1, hp2⟩ => radialImageFactor_mem hp1 (hN hp2))).congr fun p ⟨hp1, hp2⟩ => ?_
      have hdom_p : p.2 ∈ r.dom p.1.toNNReal := radial_dom_subset_before (Real.toNNReal_le_iff_le_coe.2 hp1.2) (hN hp2)
      simp [Radial.poisson, hdom_p, radialImageFactor]
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod φ.hasCompactSupport.isCompact).exists_bound_of_continuousOn hpo_cont
    have hcont : ContinuousOn (fun v : ℝ => against (r.poisson v.toNNReal) φ) (Icc 0 (tn N : ℝ)) := by
      intro v hv
      refine continuousWithinAt_of_dominated (bound := fun z => |M| * |φ z|) ?_ ?_ ?_ ?_
      · exact eventually_nhdsWithin_of_forall fun u hu => by
          have hcont_all : Continuous (fun z => r.poisson u.toNNReal z * φ z) := by
            rw [continuous_iff_continuousAt]; intro z
            by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
            · have hsubu : tsupport (φ : ℂ → ℝ) ⊆ r.dom u.toNNReal :=
                hN.trans (radial_dom_subset_before (Real.toNNReal_le_iff_le_coe.2 hu.2))
              have hopen : IsOpen (r.dom u.toNNReal) := RadGen.isOpen_radialDomain (contW hWc u.toNNReal)
              have hpo_dom : ContinuousAt (r.poisson u.toNNReal) z := by
                have hga : ContinuousAt (r.g u.toNNReal) z :=
                  (radialMap_conformal (contW hWc u.toNNReal)).1.continuousAt (hopen.mem_nhds (hsubu hz))
                have hFa : ContinuousAt (fun w => r.g u.toNNReal w * cis (-r.W u.toNNReal)) z :=
                  hga.mul continuousAt_const
                have hFmem : r.g u.toNNReal z * cis (-r.W u.toNNReal) ∈ D := by
                  simpa [radialImageFactor] using radialImageFactor_mem hu (hN hz)
                have hqa : ContinuousAt (fun w => (radQ (r.g u.toNNReal w * cis (-r.W u.toNNReal))).re) z :=
                  Complex.continuous_re.continuousAt.comp
                    ((continuousOn_radialQ.continuousAt (RadGen.isOpen_D.mem_nhds hFmem)).comp hFa)
                have hev : r.poisson u.toNNReal =ᶠ[𝓝 z]
                    fun w => (radQ (r.g u.toNNReal w * cis (-r.W u.toNNReal))).re :=
                  Filter.mem_of_superset (hopen.mem_nhds (hsubu hz)) fun w hw => by
                    simp [Radial.poisson, hw]
                exact hqa.congr hev.symm
              exact hpo_dom.mul φ.continuous.continuousAt
            · exact continuousAt_const.congr
                ((notMem_tsupport_iff_eventuallyEq.1 hz).mono fun w hw => by simp [hw])
          exact hcont_all.aestronglyMeasurable
      · exact eventually_nhdsWithin_of_forall fun u hu => ae_of_all _ fun z => by
          by_cases hz : φ z = 0
          · simp [hz]; positivity
          · rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right ((hM (u, z) ⟨hu, subset_tsupport _ hz⟩).trans (le_abs_self M)) (abs_nonneg _)
      · exact (φ.continuous.abs.integrable_of_hasCompactSupport φ.hasCompactSupport.abs).const_mul |M|
      · exact ae_of_all _ fun z => by
          by_cases hz : φ z = 0
          · simp [hz]; exact continuousWithinAt_const
          · exact ((hpo_cont (v, z) ⟨hv, subset_tsupport _ hz⟩).comp_continuousWithinAt
              (continuousWithinAt_id.prodMk continuousWithinAt_const) (fun u hu => ⟨hu, subset_tsupport _ hz⟩)).mul continuousWithinAt_const
    exact (hcont.pow 2).intervalIntegrable_of_Icc (tn N).coe_nonneg
  have hprim : ContinuousOn (fun u : ℝ => ∫ v in (0 : ℝ)..u, f v) (Icc 0 (tn N : ℝ)) := by
    simpa only [uIcc_of_le (tn N).coe_nonneg] using
      intervalIntegral.continuousOn_primitive_interval' hf_int left_mem_uIcc
  have hlim_int : Tendsto (fun n => ∫ v in (0 : ℝ)..(tn n : ℝ), f v) atTop
      (𝓝 (∫ v in (0 : ℝ)..(t : ℝ), f v)) := by
    have ht_mem : (t : ℝ) ∈ Icc 0 (tn N : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.2 (hle N)⟩
    have htn_mem : ∀ᶠ n in atTop, (tn n : ℝ) ∈ Icc 0 (tn N : ℝ) :=
      eventually_atTop.2 ⟨N, fun n hn => ⟨(tn n).coe_nonneg, NNReal.coe_le_coe.2 (hanti hn)⟩⟩
    exact (hprim t ht_mem).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (NNReal.tendsto_coe.2 htend) htn_mem)
  have hsub_lim : Tendsto (fun n => greenCov D φ φ - ∫ v in (0 : ℝ)..(tn n : ℝ), f v) atTop
      (𝓝 (greenCov D φ φ - ∫ v in (0 : ℝ)..(t : ℝ), f v)) :=
    tendsto_const_nhds.sub hlim_int
  have h0 := radial_survivor_variance hWc t φ hφ
  have h0' : greenCov (r.dom t) φ φ = greenCov D φ φ - ∫ v in (0 : ℝ)..(t : ℝ), f v := by linarith
  rw [h0']
  refine hsub_lim.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
  have h1 := radial_survivor_variance hWc (tn n) φ (hsub_n n hn)
  linarith

/-- Continuity of `t ↦ against (r.survivorMean a q b C t) φ` along `tn ↓ t` via `radial_survivorMean_continuousOn`. -/
theorem tendsto_against_survivorMean_of_tendsto {r : Radial} (hval : r.valid) (hlife : r.life = ⊤)
    (hWc : Continuous r.W) (hVc : ∀ i, Continuous (r.V i)) (a : CircleWord) (q b C : ℝ)
    {t : ℝ≥0} {tn : ℕ → ℝ≥0} (hanti : Antitone tn) (hle : ∀ n, t ≤ tn n)
    (htend : Tendsto tn atTop (𝓝 t)) {φ : DiskTest} (hφ : tsupport (φ : ℂ → ℝ) ⊆ r.dom t) :
    Tendsto (fun n => against (r.survivorMean a q b C (tn n)) φ) atTop
      (𝓝 (against (r.survivorMean a q b C t) φ)) := by
  obtain ⟨N, hN⟩ := (eventually_subset_dom_of_tendsto_ge hval hlife hWc hle htend
    φ.hasCompactSupport.isCompact hφ).exists
  -- On `Icc 0 (tn N) ×ˢ tsupport φ`, `(u, z) ↦ r.survivorMean a q b C u z` is bounded, and pointwise continuous in `u`!
  -- By `radial_survivorMean_continuousOn`, for every `z ∈ tsupport φ ⊆ r.dom (tn N)`, `u ↦ r.survivorMean a q b C u z`
  -- is continuous on `Icc 0 (tn N)`!
  have hpt : ∀ z : ℂ, Tendsto (fun n => r.survivorMean a q b C (tn n) z * φ z) atTop
      (𝓝 (r.survivorMean a q b C t z * φ z)) := fun z => by
    by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
    · have hcont := radial_survivorMean_continuousOn r a q b C ⟨hWc, hVc⟩ (tn N) (hN hz)
      have hmem : ∀ᶠ n in atTop, tn n ∈ Icc 0 (tn N) :=
        eventually_atTop.2 ⟨N, fun n hn => ⟨bot_le, hanti hn⟩⟩
      have ht_mem : t ∈ Icc 0 (tn N) := ⟨bot_le, hle N⟩
      exact ((hcont t ht_mem).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        htend hmem)).mul_const (φ z)
    · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]
      exact tendsto_const_nhds
  -- Uniform bound on `Icc 0 (tn N) ×ˢ tsupport φ` via `radial_survivorMean_complex` + `exists_bound_of_continuousOn`
  have hbdd : ∃ M : ℝ, ∀ n ≥ N, ∀ z ∈ tsupport (φ : ℂ → ℝ), |r.survivorMean a q b C (tn n) z| ≤ M := by
    let S : Set ℝ := Icc 0 (tn N : ℝ)
    let K : Set ℂ := tsupport (φ : ℂ → ℝ)
    have hSK : IsCompact (S ×ˢ K) := isCompact_Icc.prod φ.hasCompactSupport.isCompact
    have hW := contW hWc (tn N)
    have hU := RadGen.isOpen_radialDomain hW
    have hg : ContinuousOn (fun p : ℝ × ℂ => r.g p.1.toNNReal p.2) (S ×ˢ K) :=
      (N21_3.continuousOn_radialMap2 hU (RadGen.continuousOn_radialMap hW)).mono fun p ⟨hp1, hp2⟩ => ⟨hp1, hN hp2⟩
    have hmem (p : ℝ × ℂ) (hp : p ∈ S ×ˢ K) : ‖r.g p.1.toNNReal p.2‖ < 1 :=
      mem_ball_zero_iff.1 (radialMap_mem (radial_dom_subset_before (Real.toNNReal_le_iff_le_coe.2 hp.1.2) (hN hp.2)))
    have hangle (ρ : ℝ) (v : Angle) (hv : Continuous v) :
        ContinuousOn (fun p : ℝ × ℂ => diskAngleTerm q ρ (v p.1.toNNReal) (r.g p.1.toNNReal p.2)) (S ×ˢ K) := by
      have hv' : ContinuousOn (fun p : ℝ × ℂ => v p.1.toNNReal) (S ×ˢ K) :=
        ((hv.comp continuous_real_toNNReal).comp continuous_fst).continuousOn
      have hx : ContinuousOn (fun p : ℝ × ℂ => cis (-(v p.1.toNNReal))) (S ×ˢ K) :=
        Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn hv'.neg).mul_const Complex.I)
      have hlog := (continuousOn_const.sub (hg.mul hx)).clog
        fun p hp => IGBlueprint.Lib.N21_3.mem_slitPlane_one_sub (norm_cis _) (hmem p hp)
      unfold diskAngleTerm
      exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hv')).sub (continuousOn_const.mul hlog)
    have hF : ContinuousOn (fun p : ℝ × ℂ => radialImageFactor r.W p.1 p.2) (S ×ˢ K) :=
      hg.mul ((cis_continuousOn hW).comp continuousOn_fst fun _ h => h.1)
    obtain ⟨M1, hM1⟩ := hSK.exists_bound_of_continuousOn
      ((hangle 2 r.W hWc).add (continuousOn_finset_sum _ fun i _ => hangle (a.ρ i) (r.V i.val) (hVc i.val)))
    obtain ⟨M2, hM2⟩ := hSK.exists_bound_of_continuousOn
      (continuousOn_radialQ.comp hF fun p hp => radialImageFactor_mem hp.1 (hN hp.2))
    obtain ⟨M3, hM3⟩ := hSK.exists_bound_of_continuousOn
      (continuousOn_radialDerivFactor.comp hF fun p hp => radialImageFactor_mem hp.1 (hN hp.2))
    refine ⟨|C| + max M1 0 + ‖(a.strength q : ℂ) + (b : ℂ) * Complex.I‖ * (max M2 0 * (tn N : ℝ)) +
      ‖(chi q : ℂ)‖ * (max M3 0 * (tn N : ℝ)), fun n hn z hz => ?_⟩
    have htn_le : tn n ≤ tn N := hanti hn
    have hz' : z ∈ r.dom (tn n) := radial_dom_subset_before htn_le (hN hz)
    have htn_mem : ((tn n : ℝ), z) ∈ S ×ˢ K := ⟨⟨(tn n).2, NNReal.coe_le_coe.2 htn_le⟩, hz⟩
    rw [radial_survivorMean_complex]
    have hR := radialMap_logRatio_integral (contW hWc (tn n)) hz'
    have hD := radialMap_logDeriv_integral (contW hWc (tn n)) hz'
    change logRatio (r.dom (tn n)) (r.g (tn n)) (tn n) z = _ at hR
    change logDeriv (r.dom (tn n)) (r.g (tn n)) (tn n) z = _ at hD
    rw [hR, hD]
    have h1 : ‖diskAngleTerm q 2 (r.W (tn n)) (r.g (tn n) z) +
        ∑ i : a.Idx, diskAngleTerm q (a.ρ i) (r.V i.val (tn n)) (r.g (tn n) z)‖ ≤ max M1 0 := by
      have := hM1 ((tn n : ℝ), z) htn_mem
      simpa only [Real.toNNReal_coe] using this.trans (le_max_left _ _)
    have h2 : ‖∫ v in (0 : ℝ)..(tn n : ℝ), radQ (radialImageFactor r.W v z)‖ ≤ max M2 0 * (tn N : ℝ) := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := max M2 0) (f := fun v => radQ (radialImageFactor r.W v z))
        (a := (0 : ℝ)) (b := (tn n : ℝ)) fun v hv => by
          rw [uIoc_of_le (tn n).2] at hv
          exact (hM2 (v, z) ⟨⟨hv.1.le, hv.2.trans (NNReal.coe_le_coe.2 htn_le)⟩, hz⟩).trans (le_max_left _ _)
      have hlen : |(tn n : ℝ) - 0| ≤ (tn N : ℝ) := by
        rw [sub_zero, abs_of_nonneg (tn n).2]; exact NNReal.coe_le_coe.2 htn_le
      exact hb.trans (mul_le_mul_of_nonneg_left hlen (le_max_right _ _))
    have h3 : ‖∫ v in (0 : ℝ)..(tn n : ℝ), radialDerivFactor (radialImageFactor r.W v z)‖ ≤ max M3 0 * (tn N : ℝ) := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := max M3 0)
        (f := fun v => radialDerivFactor (radialImageFactor r.W v z)) (a := (0 : ℝ)) (b := (tn n : ℝ)) fun v hv => by
          rw [uIoc_of_le (tn n).2] at hv
          exact (hM3 (v, z) ⟨⟨hv.1.le, hv.2.trans (NNReal.coe_le_coe.2 htn_le)⟩, hz⟩).trans (le_max_left _ _)
      have hlen : |(tn n : ℝ) - 0| ≤ (tn N : ℝ) := by
        rw [sub_zero, abs_of_nonneg (tn n).2]; exact NNReal.coe_le_coe.2 htn_le
      exact hb.trans (mul_le_mul_of_nonneg_left hlen (le_max_right _ _))
    have him := Complex.abs_im_le_norm (diskAngleTerm q 2 (r.W (tn n)) (r.g (tn n) z) +
        ∑ i : a.Idx, diskAngleTerm q (a.ρ i) (r.V i.val (tn n)) (r.g (tn n) z) +
        ((a.strength q : ℂ) + (b : ℂ) * Complex.I) * (∫ v in (0 : ℝ)..(tn n : ℝ), radQ (radialImageFactor r.W v z)) -
        (chi q : ℂ) * (∫ v in (0 : ℝ)..(tn n : ℝ), radialDerivFactor (radialImageFactor r.W v z)))
    have htri1 := norm_sub_le
      (diskAngleTerm q 2 (r.W (tn n)) (r.g (tn n) z) +
        ∑ i : a.Idx, diskAngleTerm q (a.ρ i) (r.V i.val (tn n)) (r.g (tn n) z) +
        ((a.strength q : ℂ) + (b : ℂ) * Complex.I) * (∫ v in (0 : ℝ)..(tn n : ℝ), radQ (radialImageFactor r.W v z)))
      ((chi q : ℂ) * (∫ v in (0 : ℝ)..(tn n : ℝ), radialDerivFactor (radialImageFactor r.W v z)))
    have htri2 := norm_add_le
      (diskAngleTerm q 2 (r.W (tn n)) (r.g (tn n) z) +
        ∑ i : a.Idx, diskAngleTerm q (a.ρ i) (r.V i.val (tn n)) (r.g (tn n) z))
      (((a.strength q : ℂ) + (b : ℂ) * Complex.I) * (∫ v in (0 : ℝ)..(tn n : ℝ), radQ (radialImageFactor r.W v z)))
    have hmul2 : ‖((a.strength q : ℂ) + (b : ℂ) * Complex.I) * (∫ v in (0 : ℝ)..(tn n : ℝ), radQ (radialImageFactor r.W v z))‖ ≤
        ‖(a.strength q : ℂ) + (b : ℂ) * Complex.I‖ * (max M2 0 * (tn N : ℝ)) := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    have hmul3 : ‖(chi q : ℂ) * (∫ v in (0 : ℝ)..(tn n : ℝ), radialDerivFactor (radialImageFactor r.W v z))‖ ≤
        ‖(chi q : ℂ)‖ * (max M3 0 * (tn N : ℝ)) := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    exact (abs_add_le _ _).trans (add_le_add le_rfl (him.trans (htri1.trans (add_le_add (htri2.trans (add_le_add h1 hmul2)) hmul3))))
  obtain ⟨M, hM⟩ := hbdd
  have hshift : Tendsto (fun n => against (r.survivorMean a q b C (tn (n + N))) φ) atTop
      (𝓝 (against (r.survivorMean a q b C t) φ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => max M 0 * |φ z|)
      (fun n => by
        have hcont_prod : Continuous (fun z => r.survivorMean a q b C (tn (n + N)) z * φ z) := by
          rw [continuous_iff_continuousAt]; intro z
          by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
          · have hz' := radial_dom_subset_before (hanti (Nat.le_add_left N n)) (hN hz)
            exact ((survivorMean_harmonic r hWc a q b C (tn (n + N))) z hz').1.continuousAt.mul φ.continuous.continuousAt
          · exact continuousAt_const.congr ((notMem_tsupport_iff_eventuallyEq.1 hz).mono fun w hw => by simp [hw])
        exact (hcont_prod.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left).aestronglyMeasurable)
      ((φ.continuous.abs.integrable_of_hasCompactSupport φ.hasCompactSupport.abs).const_mul (max M 0))
      (fun n => ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_mul]
        by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
        · exact mul_le_mul_of_nonneg_right ((hM (n + N) (Nat.le_add_left N n) z hz).trans (le_max_left _ _)) (abs_nonneg _)
        · simp [image_eq_zero_of_notMem_tsupport hz])
      (ae_of_all _ fun z => (hpt z).comp (tendsto_add_atTop_nat N))
  exact (tendsto_add_atTop_iff_nat N).1 hshift

/-! ### Uniqueness of disk rechart test formula -/

/-- Uniqueness + pointwise pushforward formula for any `ψ : DiskTest` representing `r.rechart ... h φ`. -/
private theorem diskRechartTest_eq_formula {r : Radial} (hc : Continuous r.W) (a : CircleWord)
    (q b C : ℝ) (s : ℝ≥0) (φ ψ : DiskTest)
    (hψ : ∀ h : DiskField, r.rechart (a.strength q) (chi q) b s h φ = h ψ + against (diskRechartShift r a q b s) φ) :
    ∀ z, ψ z = if z ∈ r.dom s then ‖deriv (r.g s) z‖ ^ 2 * φ (r.g s z) else 0 := by
  obtain ⟨ψ₀, -, hψ₀, -, -, -, hread⟩ := exists_diskRechartTest_read hc a q b C s φ
  have hEq_test : ψ = ψ₀ := by
    have hall : ∀ h : DiskField, h ψ = h ψ₀ := fun h => by
      have h1 := hψ h; have h2 := hψ₀ h; linarith
    let d : ℂ → ℝ := fun z => ψ z - ψ₀ z
    have hd_c : Continuous d := ψ.continuous.sub ψ₀.continuous
    have hd_loc : LocallyIntegrableOn d (points dWin) := hd_c.continuousOn.locallyIntegrableOn dWin.isOpen.measurableSet
    have hdiff := hall (regular dWin d)
    rw [N25_2.regular_apply hd_loc, N25_2.regular_apply hd_loc] at hdiff
    have hsq0 : ∫ z, d z ^ 2 = 0 := by
      have hi1 : Integrable (fun z => d z * ψ z) := N4_1.integrable_mul_test_locW hd_loc ψ
      have hi2 : Integrable (fun z => d z * ψ₀ z) := N4_1.integrable_mul_test_locW hd_loc ψ₀
      have he : (fun z => d z ^ 2) = fun z => d z * ψ z - d z * ψ₀ z := funext fun z => by dsimp only [d]; ring
      rw [he, integral_sub hi1 hi2, hdiff, sub_self]
    have hzero : ∀ z, d z = 0 := by
      have hhi : Integrable (fun z => d z ^ 2) :=
        (hd_c.pow 2).integrable_of_hasCompactSupport
          ((ψ.hasCompactSupport.sub ψ₀.hasCompactSupport).comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
      have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hhi).1 hsq0
      have hcont_eq : Continuous (fun z => d z ^ 2) := hd_c.pow 2
      have hall_sq : ∀ z, d z ^ 2 = 0 := fun z => by
        by_contra hne
        have hpos : 0 < d z ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
        have hopen : IsOpen {w | 0 < d w ^ 2} := isOpen_lt continuous_const hcont_eq
        have hmeas_pos : 0 < volume {w | 0 < d w ^ 2} := hopen.measure_pos volume ⟨z, hpos⟩
        have hmeas_zero : volume {w | 0 < d w ^ 2} = 0 :=
          measure_mono_null (fun w hw => (ne_of_gt hw)) (ae_iff.1 hae)
        exact hmeas_pos.ne' hmeas_zero
      exact fun z => sq_eq_zero_iff.1 (hall_sq z)
    ext z; exact sub_eq_zero.1 (hzero z)
  rw [hEq_test]; exact hread

/-- Main interface of `N24_2RestartInvariance`:
Under `hJ : DiskSurvival q b C a J`, for any `RecordStop (J.map Prod.fst) Radial.past τ`,
the regular conditional distribution `K_τ` of `restartPair a q b τ` given `record a τ`
satisfies `z.2.2.legal ∧ DiskSurvival q b C z.2.2 (K_τ z)` for `J.map (record a τ)`-a.e. `z`. -/
def RestartInvarianceProp (q b C : ℝ) (a : CircleWord) (J : Measure DiskPair)
    (τ : Radial → ℝ≥0) : Prop :=
  ∃ K : (ℝ≥0 × (Angle × (ℕ → Angle) × ℝ≥0∞) × CircleWord) → Measure DiskPair,
    Given J (fun x => x.1.record a (τ x.1)) (restartPair a q b τ) K ∧
    ∀ᵐ z ∂J.map (fun x => x.1.record a (τ x.1)),
      z.2.2.legal ∧ DiskSurvival q b C z.2.2 (K z)

/-! ### Exact survivor-mean sewing identity under `r.inv s` and `diskRechartShift` -/

/-- Logarithmic ratio sewing: `logRatio (dom (s+t)) (g (s+t)) (r.inv s z) + logRatio D (r.inv s) z = logRatio ((rest s).dom t) ((rest s).g t) z`. -/
theorem logRatio_sew {r : Radial} (hc : Continuous r.W) (s t : ℝ≥0)
    {z : ℂ} (hz : z ∈ (r.rest s).dom t) :
    logRatio (r.dom (s + t)) (r.g (s + t)) (s + t : ℝ≥0) (r.inv s z) +
      logRatio D (r.inv s) (-(s : ℝ)) z =
      logRatio ((r.rest s).dom t) ((r.rest s).g t) t z := by
  have hWs := contW hc s
  have hWt := contW (hc.comp (continuous_const.add continuous_id)) t
  have hWst := contW hc (s + t)
  obtain ⟨hl1, hl10, hl1e⟩ := radialMap_logRatio_spec hWst
  obtain ⟨hl2, hl20, hl2e⟩ := logRatio_radialInv hWs
  obtain ⟨hl3, hl30, hl3e⟩ := radialMap_logRatio_spec hWt
  have hdom_open : IsOpen ((r.rest s).dom t) := RadGen.isOpen_radialDomain hWt
  have hdom_sub_D : (r.rest s).dom t ⊆ D := fun _ hw => RadSew.radialDomain_subset_D hw
  have hmaps : MapsTo (r.inv s) ((r.rest s).dom t) (r.dom (s + t)) := fun w hw => by
    have hwD : w ∈ D := hdom_sub_D hw
    have h1 : r.inv s w ∈ r.dom s := (RadGen.bijOn_radialInv hWs).mapsTo hwD
    have hgs : r.g s (r.inv s w) = w := (RadGen.invOn_radial hWs).1 hwD
    exact mem_radialDomain_add_iff.2 ⟨h1, hgs.symm ▸ hw⟩
  have hconn : IsPreconnected ((r.rest s).dom t) := by
    have hbij := RadGen.bijOn_radialInv hWt
    rw [← hbij.image_eq]
    exact (convex_ball (0 : ℂ) 1).isPreconnected.image _ (radialInv_differentiableOn hWt).continuousOn
  have hc1 : ContinuousOn (fun w => logRatio (r.dom (s + t)) (r.g (s + t)) (s + t : ℝ≥0) (r.inv s w) +
      logRatio D (r.inv s) (-(s : ℝ)) w) ((r.rest s).dom t) :=
    (hl1.continuousOn.comp ((radialInv_differentiableOn hWs).continuousOn.mono hdom_sub_D) hmaps).add
      (hl2.continuousOn.mono hdom_sub_D)
  have h0 : logRatio (r.dom (s + t)) (r.g (s + t)) (s + t : ℝ≥0) (r.inv s 0) +
      logRatio D (r.inv s) (-(s : ℝ)) 0 =
      logRatio ((r.rest s).dom t) ((r.rest s).g t) t 0 := by
    rw [radialInv_zero hWs, hl10, hl20, hl30]; push_cast; ring
  -- Exponential of both sides matches on `(r.rest s).dom t`, and both agree at `0 ∈ (r.rest s).dom t`!
  have hexp : ∀ w ∈ (r.rest s).dom t,
      Complex.exp (logRatio (r.dom (s + t)) (r.g (s + t)) (s + t : ℝ≥0) (r.inv s w) +
        logRatio D (r.inv s) (-(s : ℝ)) w) =
      Complex.exp (logRatio ((r.rest s).dom t) ((r.rest s).g t) t w) := fun w hw => by
    have hwD : w ∈ D := hdom_sub_D hw
    have hinv_m : r.inv s w ∈ r.dom (s + t) := hmaps hw
    rw [Complex.exp_add, hl1e _ hinv_m, hl2e _ hwD, hl3e _ hw]
    by_cases hw0 : w = 0
    · subst hw0
      have hi0 : r.inv s 0 = 0 := radialInv_zero hWs
      simp only [if_true, hi0]
      have h1 : deriv (r.g (s + t)) 0 = (Real.exp ((s + t : ℝ≥0) : ℝ) : ℂ) := RadGen.deriv_radialMap_zero hWst
      have h3 : deriv ((r.rest s).g t) 0 = (Real.exp (t : ℝ) : ℂ) := RadGen.deriv_radialMap_zero hWt
      have h2 : deriv (r.inv s) 0 = (Real.exp (-(s : ℝ)) : ℂ) := by
        have := (radialInv_logDeriv_spec hWs).2.2 0 (mem_ball_self zero_lt_one)
        rw [(radialInv_logDeriv_spec hWs).2.1, ← Complex.ofReal_exp] at this; exact this.symm
      rw [h1, h2, h3, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    · have hi_ne : r.inv s w ≠ 0 := fun h0' => hw0 (by
        exact (RadGen.bijOn_radialInv hWs).injOn hwD (mem_ball_self zero_lt_one)
          (h0'.trans (radialInv_zero hWs).symm))
      have hcomp_g : r.g (s + t) (r.inv s w) = (r.rest s).g t w := by
        rw [radialMap_add hinv_m, (RadGen.invOn_radial hWs).1 hwD]
      simp only [if_neg hw0, if_neg hi_ne, hcomp_g]
      field_simp [hw0, hi_ne]
  exact eqOn_of_exp_eqOn_preconnected hconn (RadGen.zero_mem_radialDomain hWt) hc1 hl3.continuousOn hexp h0 hz

/-- Logarithmic derivative sewing: `logDeriv (dom (s+t)) (g (s+t)) (r.inv s z) + logDeriv D (r.inv s) z = logDeriv ((rest s).dom t) ((rest s).g t) z`. -/
theorem logDeriv_sew {r : Radial} (hc : Continuous r.W) (s t : ℝ≥0)
    {z : ℂ} (hz : z ∈ (r.rest s).dom t) :
    logDeriv (r.dom (s + t)) (r.g (s + t)) (s + t : ℝ≥0) (r.inv s z) +
      logDeriv D (r.inv s) (-(s : ℝ)) z =
      logDeriv ((r.rest s).dom t) ((r.rest s).g t) t z := by
  have hWs := contW hc s
  have hWt := contW (hc.comp (continuous_const.add continuous_id)) t
  have hWst := contW hc (s + t)
  obtain ⟨hl1, hl10, hl1e⟩ := radialMap_logDeriv_spec hWst
  obtain ⟨hl2, hl20, hl2e⟩ := radialInv_logDeriv_spec hWs
  obtain ⟨hl3, hl30, hl3e⟩ := radialMap_logDeriv_spec hWt
  have hdom_open : IsOpen ((r.rest s).dom t) := RadGen.isOpen_radialDomain hWt
  have hdom_sub_D : (r.rest s).dom t ⊆ D := fun _ hw => RadSew.radialDomain_subset_D hw
  have hmaps : MapsTo (r.inv s) ((r.rest s).dom t) (r.dom (s + t)) := fun w hw => by
    have hwD : w ∈ D := hdom_sub_D hw
    exact mem_radialDomain_add_iff.2 ⟨(RadGen.bijOn_radialInv hWs).mapsTo hwD,
      ((RadGen.invOn_radial hWs).1 hwD).symm ▸ hw⟩
  have hconn : IsPreconnected ((r.rest s).dom t) := by
    have hbij := RadGen.bijOn_radialInv hWt
    rw [← hbij.image_eq]
    exact (convex_ball (0 : ℂ) 1).isPreconnected.image _ (radialInv_differentiableOn hWt).continuousOn
  have hc1 : ContinuousOn (fun w => logDeriv (r.dom (s + t)) (r.g (s + t)) (s + t : ℝ≥0) (r.inv s w) +
      logDeriv D (r.inv s) (-(s : ℝ)) w) ((r.rest s).dom t) :=
    (hl1.continuousOn.comp ((radialInv_differentiableOn hWs).continuousOn.mono hdom_sub_D) hmaps).add
      (hl2.continuousOn.mono hdom_sub_D)
  have h0 : logDeriv (r.dom (s + t)) (r.g (s + t)) (s + t : ℝ≥0) (r.inv s 0) +
      logDeriv D (r.inv s) (-(s : ℝ)) 0 =
      logDeriv ((r.rest s).dom t) ((r.rest s).g t) t 0 := by
    rw [radialInv_zero hWs, hl10, hl20, hl30]; push_cast; ring
  have hexp : ∀ w ∈ (r.rest s).dom t,
      Complex.exp (logDeriv (r.dom (s + t)) (r.g (s + t)) (s + t : ℝ≥0) (r.inv s w) +
        logDeriv D (r.inv s) (-(s : ℝ)) w) =
      Complex.exp (logDeriv ((r.rest s).dom t) ((r.rest s).g t) t w) := fun w hw => by
    have hwD : w ∈ D := hdom_sub_D hw
    have hinv_m : r.inv s w ∈ r.dom (s + t) := hmaps hw
    rw [Complex.exp_add, hl1e _ hinv_m, hl2e _ hwD, hl3e _ hw]
    have hcomp_ev : (fun u => r.g (s + t) (r.inv s u)) =ᶠ[𝓝 w] (r.rest s).g t :=
      Filter.mem_of_superset (hdom_open.mem_nhds hw) fun u hu => by
        rw [radialMap_add (hmaps hu), (RadGen.invOn_radial hWs).1 (hdom_sub_D hu)]
    have hd1 : DifferentiableAt ℂ (r.g (s + t)) (r.inv s w) :=
      (radialMap_deriv_inverse hWst hinv_m).differentiableAt
    have hd2 : DifferentiableAt ℂ (r.inv s) w :=
      (radialInv_differentiableOn hWs).differentiableAt (RadGen.isOpen_D.mem_nhds hwD)
    rw [← hcomp_ev.deriv_eq, show (fun u => r.g (s + t) (r.inv s u)) = r.g (s + t) ∘ r.inv s from rfl,
      deriv_comp w hd1 hd2]
  exact eqOn_of_exp_eqOn_preconnected hconn (RadGen.zero_mem_radialDomain hWt) hc1 hl3.continuousOn hexp h0 hz

/-- **Exact survivor-mean sewing identity**: recharting the time-`(s+t)` survivor mean by `r.inv s`
plus `diskRechartShift r a q b s` equals the restarted time-`t` survivor mean of `r.rest s`! -/
theorem survivorMean_rechart_sew {r : Radial} (hc : Continuous r.W) (a : CircleWord) (q b C : ℝ)
    (s t : ℝ≥0) {z : ℂ} (hz : z ∈ (r.rest s).dom t) :
    r.survivorMean a q b C (s + t) (r.inv s z) + diskRechartShift r a q b s z =
      (r.rest s).survivorMean (r.atCut a s) q b C t z := by
  have hWs := contW hc s
  have hwD : z ∈ D := RadSew.radialDomain_subset_D hz
  have hinv_m : r.inv s z ∈ r.dom (s + t) :=
    mem_radialDomain_add_iff.2 ⟨(RadGen.bijOn_radialInv hWs).mapsTo hwD,
      ((RadGen.invOn_radial hWs).1 hwD).symm ▸ hz⟩
  have hcomp_g : r.g (s + t) (r.inv s z) = (r.rest s).g t z := by
    rw [radialMap_add hinv_m, (RadGen.invOn_radial hWs).1 hwD]
  have hatCut : (r.rest s).atCut (r.atCut a s) t = r.atCut a (s + t) := by
    unfold Radial.atCut Radial.rest
    simp only [CircleWord.mk.injEq, true_and]
    apply List.ext_getElem (by simp)
    intro i _ _; simp [CircleWord.ρ, CircleWord.turns]
  have hlr_im := congrArg Complex.im (logRatio_sew hc s t hz)
  have hlr_re := congrArg Complex.re (logRatio_sew hc s t hz)
  have hld_im := congrArg Complex.im (logDeriv_sew hc s t hz)
  simp only [Complex.add_im, Complex.add_re] at hlr_im hlr_re hld_im
  unfold Radial.survivorMean diskRechartShift
  rw [hcomp_g, hatCut, cutWord_strength r a s q]
  linarith

/-! ### Complete proof of `RestartInvarianceProp` from `DiskSurvival` -/

/-- Existence of a regular conditional Markov kernel `K` for `restartPair a q b τ` given
`x ↦ x.1.record a (τ x.1)` (via `condDistrib` on the standard Borel code `RadialCode × DiskField`
and `fullRecordCode` from `N21_1PairRecordCode`). -/
theorem exists_restartKernel {q b C : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.legal)
    {J : Measure DiskPair} (hJ : DiskSurvival q b C a J)
    {τ : Radial → ℝ≥0} (hτ : RecordStop (J.map Prod.fst) Radial.past τ)
    {rechartF : (InteractingSLE.Sec2.Assembly.PCode × ℝ≥0) × DiskField → DiskField}
    (hrechartM : Measurable rechartF)
    (hrechartEq : ∀ (r : Radial), Continuous r.W → ∀ (t : ℝ≥0) (h : DiskField),
      rechartF ((InteractingSLE.Sec2.Assembly.enc r.W, t), h) = r.rechart (a.strength q) (chi q) b t h) :
    ∃ K : RMk.Rec → Measure DiskPair,
      Given J (fun x => x.1.record a (τ x.1)) (restartPair a q b τ) K := by
  haveI : IsProbabilityMeasure J := hJ.1
  let σ : Radial → ℝ≥0 := hτ.1.mk τ
  have hσm : Measurable σ := hτ.1.measurable_mk
  have hτσ : ∀ᵐ x ∂J, τ x.1 = σ x.1 := ae_of_ae_map measurable_fst.aemeasurable hτ.1.ae_eq_mk
  have hcont : ∀ᵐ x ∂J, x.1 ∈ IGBlueprint.Lib.RadTransfer.Cont := by
    obtain ⟨e, F, X', B, hSDE, hXm, hlaw⟩ := Classical.epsilon_spec ((n21_1 q b C hq).1 a ha.1).2.1.exists
    have h1 : ∀ᵐ r ∂radial q (b / Real.sqrt q) a, r ∈ IGBlueprint.Lib.RadTransfer.Cont := by
      rw [← hlaw, ae_map_iff hXm IGBlueprint.Lib.RadTransfer.measurableSet_cont]
      filter_upwards [hSDE.2.2.2.2] with ω hω; exact ⟨hω.1.1, hω.1.2.1⟩
    exact ae_of_ae_map measurable_fst.aemeasurable (hJ.2.1.1.symm ▸ h1)
  let H0 : DiskPair → RMk.Rec := fun x => (decodeRadial (encodeRadial x.1)).record a (σ x.1)
  have hH0m : Measurable H0 :=
    (measurable_record_eval a).comp ((measurable_encodeRadial.comp measurable_fst).prodMk (hσm.comp measurable_fst))
  let Hc : DiskPair → ℝ≥0 × RadialCode × CircleWord := fun x => fullRecordCode (H0 x)
  have hHcm : Measurable Hc := measurable_fullRecordCode.comp hH0m
  let Yc : DiskPair → RadialCode × DiskField := fun x =>
    (encodeRadial ((decodeRadial (encodeRadial x.1)).rest (σ x.1)),
      rechartF ((InteractingSLE.Sec2.Assembly.enc x.1.W, σ x.1), x.2))
  have hYcm : Measurable Yc :=
    (measurable_encodeRadial.comp (measurable_restRadial_eval.comp
      ((measurable_encodeRadial.comp measurable_fst).prodMk (hσm.comp measurable_fst)))).prodMk
      (hrechartM.comp (((IGBlueprint.Lib.OneStrong.measurable_enc.comp
        (N20_1T.measurable_W.comp measurable_fst)).prodMk (hσm.comp measurable_fst)).prodMk measurable_snd))
  let κc : Kernel (ℝ≥0 × RadialCode × CircleWord) (RadialCode × DiskField) :=
    condDistrib Yc Hc J
  let decPair : RadialCode × DiskField → DiskPair := fun p => (decodeRadial p.1, p.2)
  have hdecM : Measurable decPair := (measurable_decodeRadial.comp measurable_fst).prodMk measurable_snd
  let K : RMk.Rec → Measure DiskPair := fun z => (κc (fullRecordCode z)).map decPair
  have hKm : Measurable K :=
    (Measure.measurable_map decPair hdecM).comp (κc.measurable.comp measurable_fullRecordCode)
  have hGiven_code : Given J H0 (decPair ∘ Yc) K := by
    refine ⟨hH0m.aemeasurable, (hdecM.comp hYcm).aemeasurable, hKm.aemeasurable,
      ae_of_all _ fun z => inferInstance, fun S T hS hT => ?_⟩
    have hS_pre : H0 ⁻¹' S = Hc ⁻¹' (decodeFullRecord ⁻¹' S) := by
      ext x; simp only [mem_preimage, Hc, H0]
      rw [decodeFullRecord_fullRecordCode_cont ⟨continuous_decodeAngle _, fun i => continuous_decodeAngle _⟩]
    have hT_pre : (decPair ∘ Yc) ⁻¹' T = Yc ⁻¹' (decPair ⁻¹' T) := rfl
    rw [hS_pre, hT_pre]
    simpa [K, Hc, Measure.map_apply hdecM hT] using
      setLIntegral_preimage_condDistrib (μ := J) hHcm hYcm.aemeasurable (hdecM hT) (measurable_decodeFullRecord hS)
  refine ⟨K, RMk.given_congr hGiven_code ?_ ?_⟩
  · filter_upwards [hcont, hτσ] with x hx htx
    change (decodeRadial (encodeRadial x.1)).record a (σ x.1) = x.1.record a (τ x.1)
    rw [decodeRadial_encode hx, htx]
  · filter_upwards [hcont, hτσ] with x hx htx
    change (decodeRadial (encodeRadial ((decodeRadial (encodeRadial x.1)).rest (σ x.1))),
      rechartF ((InteractingSLE.Sec2.Assembly.enc x.1.W, σ x.1), x.2)) =
      (x.1.rest (τ x.1), x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2)
    rw [decodeRadial_encode hx, hrechartEq x.1 hx.1, ← htx]
    refine Prod.ext ?_ rfl
    exact decodeRadial_encode ⟨hx.1.comp (continuous_const.add continuous_id),
      fun i => (hx.2 i).comp (continuous_const.add continuous_id)⟩

/-! ### `RecordStop` shift and countable-rational-times characterization of `DiskSurvival` -/

/-- Shifting any `RecordStop` by a deterministic `c : ℝ≥0` preserves `RecordStop`. -/
theorem recordStop_add_const {ν : Measure Radial} {τ : Radial → ℝ≥0}
    (hτ : RecordStop ν Radial.past τ) (c : ℝ≥0) :
    RecordStop ν Radial.past (fun r => τ r + c) := by
  refine ⟨hτ.1.add_const c, fun t => ?_⟩
  by_cases hct : c ≤ t
  · obtain ⟨A, ⟨S, hSm, rfl⟩, hA_ae⟩ := hτ.2 (t - c)
    have hle : t - c ≤ t := tsub_le_self
    let proj : (Angle × (ℕ → Angle) × ℝ≥0∞) → (Angle × (ℕ → Angle) × ℝ≥0∞) :=
      fun p => (fun u => p.1 (min (t - c) u), fun i u => p.2.1 i (min (t - c) u),
        if p.2.2 ≤ (t - c : ℝ≥0) then p.2.2 else ⊤)
    have hproj_m : Measurable proj :=
      (measurable_pi_lambda _ fun u => (measurable_pi_apply (min (t - c) u)).comp measurable_fst).prodMk
        ((measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun u =>
          (measurable_pi_apply (min (t - c) u)).comp ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk
          (Measurable.ite (measurableSet_le measurable_snd.snd measurable_const) measurable_snd.snd measurable_const))
    have hproj_eq : ∀ r : Radial, proj (r.past t) = r.past (t - c) := fun r => by
      refine Prod.ext (funext fun u => ?_) (Prod.ext (funext fun i => funext fun u => ?_) ?_)
      · simp only [proj, Radial.past, min_left_comm, min_eq_left hle]
      · simp only [proj, Radial.past, min_left_comm, min_eq_left hle]
      · simp only [proj, Radial.past]
        by_cases h1 : r.life ≤ ((t - c : ℝ≥0) : ℝ≥0∞)
        · have h2 : r.life ≤ (t : ℝ≥0∞) := h1.trans (ENNReal.coe_le_coe.2 hle)
          simp [h1, h2]
        · by_cases h2 : r.life ≤ (t : ℝ≥0∞) <;> simp [h1, h2]
    refine ⟨(fun r => r.past t) ⁻¹' (proj ⁻¹' S), ⟨proj ⁻¹' S, hproj_m hSm, rfl⟩, ?_⟩
    filter_upwards [hA_ae] with r hr
    change (τ r + c ≤ t) ↔ proj (r.past t) ∈ S
    have hiff : τ r + c ≤ t ↔ τ r ≤ t - c := by
      rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_sub hct]
      exact le_sub_iff_add_le
    rw [hproj_eq r, hiff]
    exact hr
  · refine ⟨∅, ⟨∅, MeasurableSet.empty, rfl⟩, ae_of_all _ fun r => ?_⟩
    have hnot : ¬ (τ r + c ≤ t) := fun h => hct ((le_add_self).trans h)
    simp [hnot]

/-- Monotonicity of `readSigma` for ordered stopping times `σ₁ ≤ σ₂`. -/
theorem readSigma_record_mono {M : Measure DiskPair} {a : CircleWord}
    {σ₁ σ₂ : Radial → ℝ≥0} (hle : ∀ r, σ₁ r ≤ σ₂ r)
    (hσ₁ : RecordStop (M.map Prod.fst) Radial.past σ₁)
    (hcont : ∀ᵐ x ∂M, Continuous x.1.W ∧ ∀ i, Continuous (x.1.V i)) :
    readSigma M (fun x : DiskPair => x.1.record a (σ₁ x.1)) ≤
      readSigma M (fun x : DiskPair => x.1.record a (σ₂ x.1)) := by
  -- `x.1.record a (σ₁ x.1)` is a measurable function of `x.1.record a (σ₂ x.1)` up to `M`-null sets,
  -- because `σ₁ ≤ σ₂` and `σ₁` is a `RecordStop` so `σ₁ x.1` is determined by `x.1.past (σ₂ x.1)`!
  -- Specifically, `σ₁ r = sInf {q : ℚ≥0 | (q : ℝ≥0) ≥ σ₁ r}`, and for each `q : ℚ≥0`,
  -- `{r | σ₁ r ≤ q} =ᵐ[M.map Prod.fst] {r | r.past q ∈ S_q}`; on `{q ≤ σ₂ r}`, `r.past q` factors
  -- measurably through `r.past (σ₂ r)`, while on `{σ₂ r < q}`, `σ₁ r ≤ σ₂ r < q` automatically!
  have hS : ∀ q : ℚ≥0, ∃ S : Set (Angle × (ℕ → Angle) × ℝ≥0∞), MeasurableSet S ∧
      ∀ᵐ r ∂M.map Prod.fst, (σ₁ r ≤ (q : ℝ≥0)) ↔ r.past (q : ℝ≥0) ∈ S := fun q => by
    obtain ⟨_, ⟨S, hSm, rfl⟩, hAe⟩ := hσ₁.2 (q : ℝ≥0)
    exact ⟨S, hSm, hAe⟩
  choose Sq hSq_m hSq_ae using hS
  let projQ (q : ℚ≥0) (z : RMk.Rec) : Angle × (ℕ → Angle) × ℝ≥0∞ :=
    (fun u => z.2.1.1 (min (q : ℝ≥0) u), fun i u => z.2.1.2.1 i (min (q : ℝ≥0) u),
      if z.2.1.2.2 ≤ ((q : ℝ≥0) : ℝ≥0∞) then z.2.1.2.2 else ⊤)
  have hprojQ_m (q : ℚ≥0) : Measurable (projQ q) :=
    (measurable_pi_lambda _ fun u => (measurable_pi_apply (min (q : ℝ≥0) u)).comp measurable_fst.comp measurable_snd.fst).prodMk
      ((measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun u =>
        (measurable_pi_apply (min (q : ℝ≥0) u)).comp ((measurable_pi_apply i).comp measurable_fst.comp measurable_snd.comp measurable_snd.fst)).prodMk
        (Measurable.ite (measurableSet_le (measurable_snd.comp measurable_snd.comp measurable_snd.fst) measurable_const)
          (measurable_snd.comp measurable_snd.comp measurable_snd.fst) measurable_const))
  let tRead (z : RMk.Rec) : ℝ≥0 :=
    sInf (insert z.1 {t : ℝ≥0 | ∀ q : ℚ≥0, z.1 < (q : ℝ≥0) ∨ projQ q z ∈ Sq q → t ≤ (q : ℝ≥0) → True})
  -- Cleaner: `tRead z := sInf (insert z.1 {q : ℝ≥0 | ∃ r : ℚ≥0, (r : ℝ≥0) = q ∧ (z.1 < r ∨ projQ r z ∈ Sq r)})`!
  let tR (z : RMk.Rec) : ℝ≥0 :=
    sInf (insert z.1 (⋃ (q : ℚ≥0) (_ : z.1 < (q : ℝ≥0) ∨ projQ q z ∈ Sq q), {(q : ℝ≥0)}))
  have htR_m : Measurable tR := by
    refine measurable_of_Iio fun c => ?_
    have heq : tR ⁻¹' Iio c = {z : RMk.Rec | z.1 < c} ∪
        ⋃ (q : ℚ≥0) (_ : (q : ℝ≥0) < c), {z : RMk.Rec | z.1 < (q : ℝ≥0) ∨ projQ q z ∈ Sq q} := by
      ext z
      simp only [mem_preimage, mem_Iio, mem_union, mem_setOf_eq, mem_iUnion, exists_prop]
      rw [tR, csInf_lt_iff (OrderBot.bddBelow _) ⟨z.1, mem_insert _ _⟩]
      constructor
      · rintro ⟨t, ht, htc⟩
        rcases mem_insert_iff.1 ht with rfl | hmem
        · exact Or.inl htc
        · simp only [mem_iUnion, mem_singleton_iff] at hmem
          obtain ⟨q, hq, rfl⟩ := hmem
          exact Or.inr ⟨q, htc, hq⟩
      · rintro (hz | ⟨q, hqc, hq⟩)
        · exact ⟨z.1, mem_insert _ _, hz⟩
        · exact ⟨(q : ℝ≥0), mem_insert_of_mem _ (mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨hq, mem_singleton _⟩⟩), hqc⟩
    rw [heq]
    exact (measurableSet_lt measurable_fst measurable_const).union
      (MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
        (measurableSet_lt measurable_fst measurable_const).union (hprojQ_m q (hSq_m q)))
  have htR_ae : ∀ᵐ x ∂M, tR (x.1.record a (σ₂ x.1)) = σ₁ x.1 := by
    have hall : ∀ᵐ x ∂M, ∀ q : ℚ≥0, (σ₁ x.1 ≤ (q : ℝ≥0)) ↔ x.1.past (q : ℝ≥0) ∈ Sq q :=
      ae_all_iff.2 fun q => ae_of_ae_map measurable_fst.aemeasurable (hSq_ae q)
    filter_upwards [hall] with x hx
    have hiff (q : ℚ≥0) : (σ₂ x.1 < (q : ℝ≥0) ∨ projQ q (x.1.record a (σ₂ x.1)) ∈ Sq q) ↔ σ₁ x.1 ≤ (q : ℝ≥0) := by
      by_cases hq : σ₂ x.1 < (q : ℝ≥0)
      · exact ⟨fun _ => (hle x.1).trans hq.le, fun _ => Or.inl hq⟩
      · have hqle : (q : ℝ≥0) ≤ σ₂ x.1 := not_lt.1 hq
        have hp : projQ q (x.1.record a (σ₂ x.1)) = x.1.past (q : ℝ≥0) := by
          refine Prod.ext (funext fun u => ?_) (Prod.ext (funext fun i => funext fun u => ?_) ?_)
          · simp only [projQ, Radial.record, Radial.past, min_left_comm, min_eq_left hqle]
          · simp only [projQ, Radial.record, Radial.past, min_left_comm, min_eq_left hqle]
          · simp only [projQ, Radial.record, Radial.past]
            by_cases h1 : x.1.life ≤ ((q : ℝ≥0) : ℝ≥0∞)
            · have h2 : x.1.life ≤ (σ₂ x.1 : ℝ≥0∞) := h1.trans (ENNReal.coe_le_coe.2 hqle)
              simp [h1, h2]
            · by_cases h2 : x.1.life ≤ (σ₂ x.1 : ℝ≥0∞) <;> simp [h1, h2]
        simp only [hq, false_or, hp, hx q]
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (σ₁ x.1 : ℝ) < (σ₁ x.1 : ℝ) + ε by linarith)
      have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast ((σ₁ x.1).2.trans hq1.le)
      let q' : ℚ≥0 := ⟨q, hq0⟩
      have hmem : (q' : ℝ≥0) ∈ insert (σ₂ x.1) (⋃ (r : ℚ≥0) (_ : σ₂ x.1 < (r : ℝ≥0) ∨ projQ r (x.1.record a (σ₂ x.1)) ∈ Sq r), {(r : ℝ≥0)}) :=
        mem_insert_of_mem _ (mem_iUnion.2 ⟨q', mem_iUnion.2 ⟨(hiff q').2 (NNReal.coe_le_coe.1 hq1.le), mem_singleton _⟩⟩)
      exact (NNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) hmem)).trans hq2.le
    · refine le_csInf ⟨σ₂ x.1, mem_insert _ _⟩ fun t ht => ?_
      rcases mem_insert_iff.1 ht with rfl | hmem
      · exact hle x.1
      · simp only [mem_iUnion, mem_singleton_iff] at hmem
        obtain ⟨q, hq, rfl⟩ := hmem
        exact (hiff q).1 hq
  -- Reconstruct `x.1.record a (σ₁ x.1)` measurably from `z = x.1.record a (σ₂ x.1)` via `tR z` and `decodePast`!
  let recProj (z : RMk.Rec) : RMk.Rec :=
    (decodeRadial (fullRecordCode z).2.1).record a (tR z)
  have hrecProj_m : Measurable recProj :=
    (measurable_record_eval a).comp ((measurable_fst.comp (measurable_snd.comp measurable_fullRecordCode)).prodMk htR_m)
  have hrecProj_ae : ∀ᵐ x ∂M, recProj (x.1.record a (σ₂ x.1)) = x.1.record a (σ₁ x.1) := by
    filter_upwards [htR_ae, hcont] with x htx hcx
    dsimp only [recProj]
    rw [htx]
    have hle' : σ₁ x.1 ≤ σ₂ x.1 := hle x.1
    have hW_eq : ∀ u ≤ σ₁ x.1, (decodeRadial (fullRecordCode (x.1.record a (σ₂ x.1))).2.1).W u = x.1.W u := fun u hu => by
      have hwc : Continuous (fun v : ℝ≥0 => x.1.W (min (σ₂ x.1) v)) := hcx.1.comp (continuous_const.min continuous_id)
      change decodeAngle (InteractingSLE.Sec2.Assembly.enc (fun v => x.1.W (min (σ₂ x.1) v))) u = x.1.W u
      rw [decodeAngle_enc hwc, min_eq_right (hu.trans hle')]
    have hV_eq : ∀ i u, u ≤ σ₁ x.1 → (decodeRadial (fullRecordCode (x.1.record a (σ₂ x.1))).2.1).V i u = x.1.V i u := fun i u hu => by
      have hvc : Continuous (fun v : ℝ≥0 => x.1.V i (min (σ₂ x.1) v)) := (hcx.2 i).comp (continuous_const.min continuous_id)
      change decodeAngle (InteractingSLE.Sec2.Assembly.enc (fun v => x.1.V i (min (σ₂ x.1) v))) u = x.1.V i u
      rw [decodeAngle_enc hvc, min_eq_right (hu.trans hle')]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · refine Prod.ext (funext fun u => ?_) (Prod.ext (funext fun i => funext fun u => ?_) ?_)
      · exact hW_eq (min (σ₁ x.1) u) (min_le_left _ _)
      · exact hV_eq i (min (σ₁ x.1) u) (min_le_left _ _)
      · change (if (if x.1.life ≤ (σ₂ x.1 : ℝ≥0∞) then x.1.life else ⊤) ≤ (σ₁ x.1 : ℝ≥0∞) then
            (if x.1.life ≤ (σ₂ x.1 : ℝ≥0∞) then x.1.life else ⊤) else ⊤) =
          (if x.1.life ≤ (σ₁ x.1 : ℝ≥0∞) then x.1.life else ⊤)
        by_cases h1 : x.1.life ≤ (σ₁ x.1 : ℝ≥0∞)
        · have h2 : x.1.life ≤ (σ₂ x.1 : ℝ≥0∞) := h1.trans (ENNReal.coe_le_coe.2 hle')
          simp [h1, h2]
        · by_cases h2 : x.1.life ≤ (σ₂ x.1 : ℝ≥0∞) <;> simp [h1, h2]
    · unfold Radial.atCut
      rw [hW_eq (σ₁ x.1) le_rfl]
      congr 1; apply List.ext_getElem (by simp)
      intro i hi1 hi2; simp [hV_eq i (σ₁ x.1) le_rfl]
  refine MeasurableSpace.generateFrom_le ?_
  rintro S ⟨hSm, ⟨B, ⟨T, hTm, rfl⟩, hSae⟩⟩
  refine MeasurableSpace.measurableSet_generateFrom ⟨hSm, ⟨(fun x => x.1.record a (σ₂ x.1)) ⁻¹' (recProj ⁻¹' T),
    ⟨recProj ⁻¹' T, hrecProj_m hTm, rfl⟩, ?_⟩⟩
  filter_upwards [hSae, hrecProj_ae] with x hx hrx
  change x ∈ S ↔ recProj (x.1.record a (σ₂ x.1)) ∈ T
  rw [hrx]; exact hx

/-- For any probability measure `M` on `DiskPair` whose first marginal is `radial q (b / √q) a`
with `life = ⊤` a.e., and any compact `K ⊆ D` and `RecordStop ρ`, `{x | K ⊆ x.1.dom (ρ x.1)}`
admits a `readSigma M (record a ρ)`-measurable version `E`. -/
private theorem exists_readSigma_subset_dom_of_radial {q b : ℝ} (hq : 0 < q)
    {a : CircleWord} (ha : a.ordered) {M : Measure DiskPair} [IsProbabilityMeasure M]
    (hFst : M.map Prod.fst = radial q (b / Real.sqrt q) a)
    (hLife : ∀ᵐ x ∂M, x.1.life = ⊤)
    {ρ : Radial → ℝ≥0} (hρ : RecordStop (M.map Prod.fst) Radial.past ρ)
    {K : Set ℂ} (hKcomp : IsCompact K) (hKD : K ⊆ D) :
    ∃ E : Set DiskPair, MeasurableSet[readSigma M (fun y : DiskPair => y.1.record a (ρ y.1))] E ∧
      ∀ᵐ x ∂M, x ∈ E ↔ K ⊆ x.1.dom (ρ x.1) := by
  have hreg : ∀ᵐ x ∂M, x.1.valid ∧ x.1.life = ⊤ ∧ Continuous x.1.W ∧ ∀ i, Continuous (x.1.V i) := by
    have hval := ((n21_1 q b 0 hq).1 a ha).2.2.2.2
    obtain ⟨e, F, X', B, hSDE, hXm, hlaw⟩ := Classical.epsilon_spec ((n21_1 q b 0 hq).1 a ha).2.1.exists
    have hcont : ∀ᵐ r ∂radial q (b / Real.sqrt q) a, Continuous r.W ∧ ∀ i, Continuous (r.V i) := by
      rw [← hlaw, ae_map_iff hXm IGBlueprint.Lib.RadTransfer.measurableSet_cont]
      filter_upwards [hSDE.2.2.2.2] with ω hs; exact ⟨hs.1.1, hs.1.2.1⟩
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (hFst.symm ▸ hval.and hcont), hLife]
      with x ⟨⟨hv, -⟩, hc1, hc2⟩ hl; exact ⟨hv, hl, hc1, hc2⟩
  let ratUnion (S : Finset ((ℚ × ℚ) × ℚ)) : Set ℂ :=
    ⋃ p ∈ S, Metric.ball ((p.1.1 : ℝ) + (p.1.2 : ℝ) * I) (p.2 : ℝ)
  let GoodS (S : Finset ((ℚ × ℚ) × ℚ)) : Prop :=
    K ⊆ ratUnion S ∧ (0 : ℂ) ∈ ratUnion S ∧ closure (ratUnion S) ⊆ D ∧ IsPreconnected (ratUnion S)
  let Brec : Set RMk.Rec :=
    ⋃ (S : Finset ((ℚ × ℚ) × ℚ)) (_ : GoodS S) (m : ℕ),
      ⋂ (q' : ℚ≥0), {z : RMk.Rec | (q' : ℝ≥0) ≤ z.1 →
        1 / ((m : ℝ) + 1) ≤ Metric.infDist (N20_1T.tipM (q' : ℝ≥0) z.2.1.1) (closure (ratUnion S))}
  have hBrec_m : MeasurableSet Brec :=
    MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun m =>
      MeasurableSet.iInter fun q' => by
        have heq : {z : RMk.Rec | (q' : ℝ≥0) ≤ z.1 →
            1 / ((m : ℝ) + 1) ≤ Metric.infDist (N20_1T.tipM (q' : ℝ≥0) z.2.1.1) (closure (ratUnion S))} =
            {z : RMk.Rec | z.1 < (q' : ℝ≥0)} ∪
            {z : RMk.Rec | 1 / ((m : ℝ) + 1) ≤ Metric.infDist (N20_1T.tipM (q' : ℝ≥0) z.2.1.1) (closure (ratUnion S))} := by
          ext z; simp [not_le]
        rw [heq]
        exact (measurableSet_lt measurable_fst measurable_const).union
          (measurableSet_le measurable_const
            ((Metric.continuous_infDist_pt _).measurable.comp
              ((N20_1T.measurable_tipM (q' : ℝ≥0)).comp (measurable_fst.comp (measurable_fst.comp measurable_snd)))))
  let σρ := hρ.1.mk ρ
  have hσρ_m : Measurable σρ := hρ.1.measurable_mk
  let E : Set DiskPair :=
    (fun x : DiskPair => (decodeRadial (encodeRadial x.1)).record a (σρ x.1)) ⁻¹' Brec
  have hEm : MeasurableSet E :=
    ((measurable_record_eval a).comp ((measurable_encodeRadial.comp measurable_fst).prodMk (hσρ_m.comp measurable_fst))) hBrec_m
  have hE_rs : MeasurableSet[readSigma M (fun y : DiskPair => y.1.record a (ρ y.1))] E := by
    refine MeasurableSpace.measurableSet_generateFrom ⟨hEm,
      ⟨(fun y : DiskPair => y.1.record a (ρ y.1)) ⁻¹' Brec, ⟨Brec, hBrec_m, rfl⟩, ?_⟩⟩
    filter_upwards [hreg, ae_of_ae_map measurable_fst.aemeasurable hρ.1.ae_eq_mk] with x hx htx
    change (decodeRadial (encodeRadial x.1)).record a (σρ x.1) ∈ Brec ↔ x.1.record a (ρ x.1) ∈ Brec
    rw [decodeRadial_encode ⟨hx.2.2.1, hx.2.2.2⟩, ← htx]
  refine ⟨E, hE_rs, ?_⟩
  filter_upwards [hreg, ae_of_ae_map measurable_fst.aemeasurable hρ.1.ae_eq_mk] with x ⟨hv, hl, hWc, hVc⟩ htx
  have htip_eq : ∀ q' : ℚ≥0, (q' : ℝ≥0) ≤ ρ x.1 →
      N20_1T.tipM (q' : ℝ≥0) (x.1.record a (ρ x.1)).2.1.1 = x.1.tip (q' : ℝ≥0) := fun q' hq' => by
    have hw : EqOn (x.1.record a (ρ x.1)).2.1.1 x.1.W (Iic (q' : ℝ≥0)) := fun u hu => by
      show x.1.W (min (ρ x.1) u) = x.1.W u; rw [min_eq_right (hu.trans hq')]
    have hW'c : Continuous (x.1.record a (ρ x.1)).2.1.1 := hWc.comp (continuous_const.min continuous_id)
    have hsol : ∀ z y, DiskSol (x.1.record a (ρ x.1)).2.1.1 (q' : ℝ≥0) z y ↔ DiskSol x.1.W (q' : ℝ≥0) z y :=
      fun z y => diskSol_congr_driver hw
    have hdom_q : radialDomain (x.1.record a (ρ x.1)).2.1.1 (q' : ℝ≥0) = radialDomain x.1.W (q' : ℝ≥0) := by
      ext z; exact exists_congr fun y => hsol z y
    have hmap_q : radialMap (x.1.record a (ρ x.1)).2.1.1 (q' : ℝ≥0) = radialMap x.1.W (q' : ℝ≥0) := by
      funext z; unfold radialMap; simp_rw [hsol]
    have hinv_q : radialInv (x.1.record a (ρ x.1)).2.1.1 (q' : ℝ≥0) = radialInv x.1.W (q' : ℝ≥0) := by
      funext w; unfold radialInv; simp_rw [hdom_q, hmap_q]
    have hgen' : diskGenerated (x.1.record a (ρ x.1)).2.1.1 (q' : ℝ≥0) := by
      have hgen := hv.2 (q' : ℝ≥0) (by simp [hl])
      unfold diskGenerated at hgen ⊢; rw [hinv_q, hmap_q, hdom_q]
      have htr : radialTip (x.1.record a (ρ x.1)).2.1.1 '' Icc 0 (q' : ℝ≥0) = x.1.tip '' Icc 0 (q' : ℝ≥0) := by
        ext w; constructor <;> rintro ⟨u, hu, rfl⟩ <;> refine ⟨u, hu, ?_⟩
        · have hwu : EqOn (x.1.record a (ρ x.1)).2.1.1 x.1.W (Iic u) := fun v hv' => hw (hv'.trans hu.2)
          have hsu := fun z y => diskSol_congr_driver hwu (z := z) (y := y)
          unfold radialTip radialInv radialDomain radialMap Radial.tip; simp_rw [hsu, hwu le_rfl]
        · have hwu : EqOn (x.1.record a (ρ x.1)).2.1.1 x.1.W (Iic u) := fun v hv' => hw (hv'.trans hu.2)
          have hsu := fun z y => diskSol_congr_driver hwu (z := z) (y := y)
          unfold radialTip radialInv radialDomain radialMap Radial.tip; simp_rw [hsu, hwu le_rfl]
      rwa [htr]
    rw [N20_1T.tipM_eq hW'c hgen']; unfold radialTip Radial.tip; rw [hinv_q, hw le_rfl]
  change (decodeRadial (encodeRadial x.1)).record a (σρ x.1) ∈ Brec ↔ K ⊆ x.1.dom (ρ x.1)
  rw [decodeRadial_encode ⟨hWc, hVc⟩, ← htx]
  simp only [Brec, mem_iUnion, mem_iInter, mem_setOf_eq]
  have hgen_ρ := hv.2 (ρ x.1) (by simp [hl])
  constructor
  · rintro ⟨S, ⟨hKS, h0S, hclD, hconnS⟩, m, hm⟩
    have hdisj : Disjoint (ratUnion S) (x.1.trace (ρ x.1)) := by
      rw [Set.disjoint_left]; rintro z hzS ⟨u, hu, rfl⟩
      have htip_c : ContinuousOn x.1.tip (Icc 0 (ρ x.1)) := hv.1.mono fun v _ => by simp [hl]
      have hd_zero : Metric.infDist (x.1.tip u) (closure (ratUnion S)) = 0 := Metric.infDist_zero_of_mem (subset_closure hzS)
      have hev := ((Metric.continuous_infDist_pt (closure (ratUnion S))).continuousAt.comp_continuousWithinAt
        (htip_c u hu)).eventually (Iio_mem_nhds (by rw [hd_zero]; positivity))
      obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhdsWithin_iff.1 hev
      have hex_q : ∃ q' : ℚ≥0, (q' : ℝ≥0) ≤ ρ x.1 ∧ dist (q' : ℝ≥0) u < δ := by
        by_cases hρ0 : ρ x.1 = 0
        · refine ⟨0, by simp [hρ0], ?_⟩; have hu0 : u = 0 := le_antisymm (hρ0 ▸ hu.2) bot_le; simpa [hu0] using hδ
        · have hpos_ρ : 0 < (ρ x.1 : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hρ0)
          have hlt : max 0 ((u : ℝ) - δ / 2) < min (ρ x.1 : ℝ) ((u : ℝ) + δ / 2) := by
            simp only [lt_min_iff, max_lt_iff]
            exact ⟨⟨hpos_ρ, by linarith [NNReal.coe_le_coe.2 hu.2]⟩, ⟨by linarith [u.2], by linarith⟩⟩
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
          refine ⟨⟨q, by exact_mod_cast ((le_max_left 0 _).trans hq1.le)⟩, NNReal.coe_le_coe.1 (hq2.le.trans (min_le_left _ _)), ?_⟩
          rw [NNReal.dist_eq, abs_lt]
          exact ⟨by linarith [(le_max_right 0 _).trans_lt hq1], by linarith [hq2.trans_le (min_le_right _ _)]⟩
      obtain ⟨q', hq'le, hq'd⟩ := hex_q
      have h1 := hm q' hq'le; rw [htip_eq q' hq'le] at h1
      linarith [hδb ⟨hq'd, ⟨bot_le, hq'le⟩⟩]
    have hsub_dom : ratUnion S ⊆ x.1.dom (ρ x.1) := by
      rw [hgen_ρ.2.2.2.2.2]; exact hconnS.subset_connectedComponentIn h0S (subset_diff.2 ⟨subset_closure.trans hclD, hdisj⟩)
    exact hKS.trans hsub_dom
  · intro hK_dom
    have hdom_open : IsOpen (x.1.dom (ρ x.1)) := RadGen.isOpen_radialDomain (contW hWc (ρ x.1))
    have hdom_conn : IsPreconnected (x.1.dom (ρ x.1)) := by
      rw [← (RadGen.bijOn_radialInv (contW hWc (ρ x.1))).image_eq]
      exact (convex_ball (0 : ℂ) 1).isPreconnected.image _ (radialInv_differentiableOn (contW hWc (ρ x.1))).continuousOn
    have hball : ∀ z ∈ x.1.dom (ρ x.1), ∃ p : (ℚ × ℚ) × ℚ,
        z ∈ Metric.ball ((p.1.1 : ℝ) + (p.1.2 : ℝ) * I) (p.2 : ℝ) ∧
        Metric.closedBall ((p.1.1 : ℝ) + (p.1.2 : ℝ) * I) (p.2 : ℝ) ⊆ x.1.dom (ρ x.1) := by
      intro z hzV
      obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.1 hdom_open z hzV
      obtain ⟨qx, hqx1, hqx2⟩ := exists_rat_btwn (show z.re - δ / 4 < z.re by linarith)
      obtain ⟨qy, hqy1, hqy2⟩ := exists_rat_btwn (show z.im - δ / 4 < z.im by linarith)
      obtain ⟨r', hr1, hr2⟩ := exists_rat_btwn (show δ / 2 < 3 * δ / 4 by linarith)
      refine ⟨((qx, qy), r'), ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have h1 := Complex.norm_le_abs_re_add_abs_im (z - ((qx : ℝ) + (qy : ℝ) * I))
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
          Complex.sub_im, Complex.add_im, zero_add, Complex.mul_im] at h1
        have hre : |z.re - (qx : ℝ)| < δ / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
        have him : |z.im - (qy : ℝ)| < δ / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
        linarith
      · intro w hw; apply hδsub; rw [Metric.mem_closedBall, dist_eq_norm] at hw; rw [Metric.mem_ball, dist_eq_norm]
        have h1 := Complex.norm_le_abs_re_add_abs_im (((qx : ℝ) + (qy : ℝ) * I) - z)
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
          Complex.sub_im, Complex.add_im, zero_add, Complex.mul_im] at h1
        have hre : |(qx : ℝ) - z.re| < δ / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
        have him : |(qy : ℝ) - z.im| < δ / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
        calc ‖w - z‖ = ‖(w - ((qx : ℝ) + (qy : ℝ) * I)) + (((qx : ℝ) + (qy : ℝ) * I) - z)‖ := by ring_nf
          _ ≤ ‖w - ((qx : ℝ) + (qy : ℝ) * I)‖ + ‖((qx : ℝ) + (qy : ℝ) * I) - z‖ := norm_add_le _ _
          _ < δ := by linarith
    let Reach (S : Finset ((ℚ × ℚ) × ℚ)) : Prop :=
      (0 : ℂ) ∈ ratUnion S ∧ closure (ratUnion S) ⊆ x.1.dom (ρ x.1) ∧ IsPreconnected (ratUnion S)
    let Wreach : Set ℂ := {z ∈ x.1.dom (ρ x.1) | ∃ S, Reach S ∧ z ∈ ratUnion S}
    have h0R : (0 : ℂ) ∈ Wreach := by
      obtain ⟨p, hp0, hpV⟩ := hball 0 (RadGen.zero_mem_radialDomain (contW hWc (ρ x.1)))
      refine ⟨RadGen.zero_mem_radialDomain (contW hWc (ρ x.1)), {p}, ⟨by simpa [ratUnion] using hp0, ?_, ?_⟩,
        by simpa [ratUnion] using hp0⟩
      · simp only [ratUnion, Finset.mem_singleton, iUnion_iUnion_eq_left]
        exact (closure_minimal Metric.ball_subset_closedBall isClosed_closedBall).trans hpV
      · simp only [ratUnion, Finset.mem_singleton, iUnion_iUnion_eq_left]; exact (convex_ball _ _).isPreconnected
    have hW_open : IsOpen Wreach := by
      rw [isOpen_iff_forall_mem_open]; rintro z ⟨_, S, hRS, hzS⟩
      exact ⟨ratUnion S, fun w hw => ⟨hRS.2.1 (subset_closure hw), S, hRS, hw⟩, isOpen_biUnion fun _ _ => isOpen_ball, hzS⟩
    have hdom_sub_W : x.1.dom (ρ x.1) ⊆ Wreach := by
      by_contra hnot
      have hW'_open : IsOpen (x.1.dom (ρ x.1) \ Wreach) := by
        rw [isOpen_iff_forall_mem_open]; rintro z ⟨hzV, hznot⟩
        obtain ⟨p, hpz, hpV⟩ := hball z hzV
        refine ⟨x.1.dom (ρ x.1) ∩ Metric.ball ((p.1.1 : ℝ) + (p.1.2 : ℝ) * I) (p.2 : ℝ), ?_, hdom_open.inter isOpen_ball, ⟨hzV, hpz⟩⟩
        rintro w ⟨hwV, hwp⟩
        refine ⟨hwV, fun ⟨_, S, hRS, hwS⟩ => hznot ⟨hzV, insert p S, ⟨?_, ?_, ?_⟩, ?_⟩⟩
        · simp only [ratUnion, Finset.mem_insert, iUnion_iUnion_eq_or_left]; exact Or.inr hRS.1
        · simp only [ratUnion, Finset.mem_insert, iUnion_iUnion_eq_or_left, closure_union]
          exact union_subset ((closure_minimal Metric.ball_subset_closedBall isClosed_closedBall).trans hpV) hRS.2.1
        · simp only [ratUnion, Finset.mem_insert, iUnion_iUnion_eq_or_left]
          exact (convex_ball _ _).isPreconnected.union w hwp hwS hRS.2.2
        · simp only [ratUnion, Finset.mem_insert, iUnion_iUnion_eq_or_left]; exact Or.inl hpz
      obtain ⟨z, _, hzW, hzW'⟩ := hdom_conn Wreach (x.1.dom (ρ x.1) \ Wreach) hW_open hW'_open
        (fun z hz => by by_cases h : z ∈ Wreach <;> simp [h, hz])
        ⟨0, RadGen.zero_mem_radialDomain (contW hWc (ρ x.1)), h0R⟩
        (let ⟨z, hzV, hzn⟩ := not_subset.1 hnot; ⟨z, hzV, hzV, hzn⟩)
      exact hzW'.2 hzW
    obtain ⟨F, hF⟩ := hKcomp.elim_finite_subcover
      (fun S : {S : Finset ((ℚ × ℚ) × ℚ) // Reach S} => ratUnion S.1)
      (fun _ => isOpen_biUnion fun _ _ => isOpen_ball)
      (fun z hz => let ⟨_, S, hRS, hzS⟩ := hdom_sub_W (hK_dom hz); mem_iUnion.2 ⟨⟨S, hRS⟩, hzS⟩)
    obtain ⟨_, S0, hRS0, -⟩ := h0R
    let Stot : Finset ((ℚ × ℚ) × ℚ) := S0 ∪ F.biUnion fun S => S.1
    have hU_eq : ratUnion Stot = ratUnion S0 ∪ ⋃ S ∈ F, ratUnion S.1 := by
      ext w; simp only [ratUnion, Stot, Finset.mem_union, Finset.mem_biUnion, mem_union, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨p, hp0 | ⟨S, hSF, hpS⟩, hwp⟩; exact Or.inl ⟨p, hp0, hwp⟩; exact Or.inr ⟨S, hSF, p, hpS, hwp⟩
      · rintro (⟨p, hp0, hwp⟩ | ⟨S, hSF, p, hpS, hwp⟩); exact ⟨p, Or.inl hp0, hwp⟩; exact ⟨p, Or.inr ⟨S, hSF, hpS⟩, hwp⟩
    have hcl_dom : closure (ratUnion Stot) ⊆ x.1.dom (ρ x.1) := by
      rw [hU_eq, closure_union, F.closure_biUnion]; exact union_subset hRS0.2.1 (iUnion₂_subset fun S _ => S.2.2.1)
    have hGoodTot : GoodS Stot := ⟨hF.trans (by rw [hU_eq]; exact subset_union_right),
      by rw [hU_eq]; exact Or.inl hRS0.1, hcl_dom.trans fun _ hw => RadSew.radialDomain_subset_D hw, by
        rw [hU_eq]
        have h := isPreconnected_sUnion (0 : ℂ)
          (insert (ratUnion S0) ((fun S : {S : Finset ((ℚ × ℚ) × ℚ) // Reach S} => ratUnion S.1) '' (F : Set _)))
          (by rintro _ (rfl | ⟨S, _, rfl⟩); exact hRS0.1; exact S.2.1)
          (by rintro _ (rfl | ⟨S, _, rfl⟩); exact hRS0.2.2; exact S.2.2.2)
        convert h using 1; ext w; simp [mem_sUnion, mem_iUnion]⟩
    have htr_comp : IsCompact (x.1.trace (ρ x.1)) :=
      isCompact_Icc.image_of_continuousOn (hv.1.mono fun _ _ => by simp [hl])
    have htr_disj : Disjoint (x.1.trace (ρ x.1)) (closure (ratUnion Stot)) := by
      rw [Set.disjoint_left]; intro z hzt hzcl
      have hzd : z ∈ x.1.dom (ρ x.1) := hcl_dom hzcl
      rw [hgen_ρ.2.2.2.2.2] at hzd; exact (connectedComponentIn_subset _ _ hzd).2 hzt
    obtain ⟨z0, hz0, hz0min⟩ := htr_comp.exists_isMinOn ⟨x.1.tip 0, 0, left_mem_Icc.2 bot_le, rfl⟩
      (Metric.continuous_infDist_pt (closure (ratUnion Stot))).continuousOn
    have hpos : 0 < Metric.infDist z0 (closure (ratUnion Stot)) := by
      rw [← isClosed_closure.notMem_iff_infDist_pos ⟨0, subset_closure hGoodTot.2.1⟩]
      exact Set.disjoint_left.1 htr_disj hz0
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
    refine ⟨Stot, hGoodTot, m, fun q' hq' => ?_⟩
    rw [htip_eq q' hq']
    exact hm.le.trans (hz0min ⟨(q' : ℝ≥0), ⟨bot_le, hq'⟩, rfl⟩)

/-- **Countable-rational-times characterization of `DiskSurvival`**:
if a coupling `M` satisfies BOTH `ProjectionTest` and the disk conditional characteristic function
at EVERY rational time `r : ℚ≥0`, then `DiskSurvival q b C a M` holds for ALL `RecordStop`s `σ`! -/
theorem diskSurvival_of_rat {q b C : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.legal)
    {M : Measure DiskPair} [IsProbabilityMeasure M]
    (hCoup : Coupling M (radial q (b / Real.sqrt q) a) (gffLaw dWin (a.harmonic q C)))
    (hLife : ∀ᵐ x ∂M, x.1.life = ⊤)
    (hPT_rat : ∀ r : ℚ≥0,
      ProjectionTest M (readSigma M (fun y : DiskPair => y.1.record a (r : ℝ≥0)))
        Prod.snd (a.harmonic q C) (fun x => x.1.dom (r : ℝ≥0)))
    (hRat : ∀ (r : ℚ≥0) (φ : DiskTest), ∀ᵐ x ∂M, tsupport (φ : ℂ → ℝ) ⊆ x.1.dom (r : ℝ≥0) →
      condExp (readSigma M (fun y : DiskPair => y.1.record a (r : ℝ≥0))) M (fun y => cis (y.2 φ)) x =
        charGaussian (against (x.1.survivorMean a q b C (r : ℝ≥0)) φ) (greenCov (x.1.dom (r : ℝ≥0)) φ φ)) :
    DiskSurvival q b C a M := by
  have hreg : ∀ᵐ x ∂M, x.1.valid ∧ x.1.life = ⊤ ∧ Continuous x.1.W ∧ ∀ i, Continuous (x.1.V i) := by
    have hval := ((n21_1 q b C hq).1 a ha.1).2.2.2.2
    obtain ⟨e, F, X', B, hSDE, hXm, hlaw⟩ := Classical.epsilon_spec ((n21_1 q b C hq).1 a ha.1).2.1.exists
    have hcont : ∀ᵐ r ∂radial q (b / Real.sqrt q) a, Continuous r.W ∧ ∀ i, Continuous (r.V i) := by
      rw [← hlaw, ae_map_iff hXm IGBlueprint.Lib.RadTransfer.measurableSet_cont]
      filter_upwards [hSDE.2.2.2.2] with ω hs; exact ⟨hs.1.1, hs.1.2.1⟩
    have h1 := ae_of_ae_map measurable_fst.aemeasurable (hCoup.1.symm ▸ hval.and hcont)
    filter_upwards [h1, hLife] with x ⟨⟨hv, -⟩, hc1, hc2⟩ hl
    exact ⟨hv, hl, hc1, hc2⟩
  -- Core step: upgrade from deterministic rationals `r : ℚ≥0` to ANY `RecordStop σ`!
  have hChar : ∀ (σ : Radial → ℝ≥0), RecordStop (M.map Prod.fst) Radial.past σ →
      ∀ φ : DiskTest, ∀ᵐ x ∂M, tsupport (φ : ℂ → ℝ) ⊆ x.1.dom (σ x.1) →
        condExp (readSigma M (fun y : DiskPair => y.1.record a (σ y.1))) M (fun y => cis (y.2 φ)) x =
          charGaussian (against (x.1.survivorMean a q b C (σ x.1)) φ) (greenCov (x.1.dom (σ x.1)) φ φ) := by
    intro σ hσ φ
    let mσ := readSigma M (fun y : DiskPair => y.1.record a (σ y.1))
    have hmσ_le : mσ ≤ inferInstance := readSigma_le _ _
    let f_σ : DiskPair → ℂ := fun x =>
      charGaussian (against (x.1.survivorMean a q b C (σ x.1)) φ) (greenCov (x.1.dom (σ x.1)) φ φ)
    -- Step A: For each `n : ℕ`, `σ_n := dyadicUpper σ n` takes values in `ℚ≥0`, so by countable
    -- decomposition over `r : ℚ≥0`, the exact `charGaussian` formula holds at `σ_n`!
    have hDyad (n : ℕ) : ∀ᵐ x ∂M, tsupport (φ : ℂ → ℝ) ⊆ x.1.dom (dyadicUpper σ n x.1) →
        condExp (readSigma M (fun y : DiskPair => y.1.record a (dyadicUpper σ n y.1))) M (fun y => cis (y.2 φ)) x =
          charGaussian (against (x.1.survivorMean a q b C (dyadicUpper σ n x.1)) φ)
            (greenCov (x.1.dom (dyadicUpper σ n x.1)) φ φ) := by
      let σn := dyadicUpper σ n
      let mn := readSigma M (fun y : DiskPair => y.1.record a (σn y.1))
      have hmn_le : mn ≤ inferInstance := readSigma_le _ _
      -- On each countable atom `A_r := {x | σn x.1 = r}` (`r : ℚ≥0`), `mn` and `readSigma M (record a r)` agree!
      have hpiece : ∀ r : ℚ≥0, ∀ᵐ x ∂M, σn x.1 = (r : ℝ≥0) → tsupport (φ : ℂ → ℝ) ⊆ x.1.dom (r : ℝ≥0) →
          condExp mn M (fun y => cis (y.2 φ)) x =
            charGaussian (against (x.1.survivorMean a q b C (r : ℝ≥0)) φ) (greenCov (x.1.dom (r : ℝ≥0)) φ φ) := by
        intro r
        have hσn_rs : RecordStop (M.map Prod.fst) Radial.past σn := recordStop_dyadicUpper hσ n
        let σn_mk := hσn_rs.1.mk σn
        let Ar : Set DiskPair := {x : DiskPair | σn_mk x.1 = (r : ℝ≥0)}
        have hσn_mk_ae : ∀ᵐ x ∂M, σn x.1 = σn_mk x.1 :=
          ae_of_ae_map measurable_fst.aemeasurable hσn_rs.1.ae_eq_mk
        have hAr_mn : MeasurableSet[mn] Ar := by
          have hm_rec : MeasurableSet[observed (fun y : DiskPair => y.1.record a (σn y.1))]
              {x : DiskPair | σn x.1 = (r : ℝ≥0)} :=
            ⟨{z : RMk.Rec | z.1 = (r : ℝ≥0)}, measurable_fst (measurableSet_singleton _), rfl⟩
          have hmk := hσn_rs.1.measurable_mk (measurableSet_singleton (r : ℝ≥0))
          refine MeasurableSpace.measurableSet_generateFrom ⟨measurable_fst hmk,
            ⟨{x : DiskPair | σn x.1 = (r : ℝ≥0)}, hm_rec, ?_⟩⟩
          filter_upwards [hσn_mk_ae] with x hx
          change σn_mk x.1 = (r : ℝ≥0) ↔ σn x.1 = (r : ℝ≥0)
          rw [← hx]
        -- For every `B ∈ mn` with `B ⊆ Ar`, `B` is ALSO in `readSigma M (record a r)` (since `record a σn = record a r` on `Ar`!)
        -- Hence `condExp mn M f = condExp (readSigma M (record a r)) M f` a.e. on `Ar`!
        let mr := readSigma M (fun y : DiskPair => y.1.record a (r : ℝ≥0))
        have hmr_le : mr ≤ inferInstance := readSigma_le _ _
        have hcond_eq_Ar : ∀ᵐ x ∂M, x ∈ Ar →
            condExp mn M (fun y => cis (y.2 φ)) x = condExp mr M (fun y => cis (y.2 φ)) x := by
          have hAr_mr : MeasurableSet[mr] Ar := by
            have hdiff_m : MeasurableSet[mr] {x : DiskPair | σn_mk x.1 ≤ (r : ℝ≥0)} := by
              obtain ⟨A', ⟨S', hS'm, rfl⟩, hA'ae⟩ := hσn_rs.2 (r : ℝ≥0)
              have hmk := measurableSet_le (hσn_rs.1.measurable_mk.comp measurable_fst) measurable_const
              refine MeasurableSpace.measurableSet_generateFrom ⟨hmk,
                ⟨(fun y : DiskPair => y.1.record a (r : ℝ≥0)) ⁻¹' ((fun z : RMk.Rec => z.2.1) ⁻¹' S'),
                 ⟨(fun z : RMk.Rec => z.2.1) ⁻¹' S', measurable_snd.fst hS'm, rfl⟩, ?_⟩⟩
              filter_upwards [hσn_mk_ae,
                ae_of_ae_map measurable_fst.aemeasurable hA'ae] with x hx1 hx2
              change σn_mk x.1 ≤ (r : ℝ≥0) ↔ x.1.past (r : ℝ≥0) ∈ S'
              rw [← hx1]; exact hx2
            have hlt_m : MeasurableSet[mr] {x : DiskPair | σn_mk x.1 < (r : ℝ≥0)} := by
              have heq : {x : DiskPair | σn_mk x.1 < (r : ℝ≥0)} =
                  ⋃ (q' : ℚ≥0) (_ : (q' : ℝ≥0) < (r : ℝ≥0)), {x : DiskPair | σn_mk x.1 ≤ (q' : ℝ≥0)} := by
                ext x; simp only [mem_setOf_eq, mem_iUnion, exists_prop]
                constructor
                · intro h; obtain ⟨q', h1, h2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
                  have hq0 : 0 ≤ q' := by exact_mod_cast ((σn_mk x.1).2.trans h1.le)
                  exact ⟨⟨q', hq0⟩, NNReal.coe_lt_coe.1 h2, NNReal.coe_le_coe.1 h1.le⟩
                · rintro ⟨q', h1, h2⟩; exact h2.trans_lt h1
              rw [heq]
              refine MeasurableSet.iUnion fun q' => MeasurableSet.iUnion fun hq' => ?_
              have hmono := readSigma_record_mono (M := M) (a := a) (fun _ => hq'.le)
                (⟨aemeasurable_const, fun t => ⟨if (q' : ℝ≥0) ≤ t then univ else ∅,
                  ⟨if (q' : ℝ≥0) ≤ t then univ else ∅, by split_ifs <;> simp, by split_ifs <;> rfl⟩,
                  ae_of_all _ fun _ => by split_ifs <;> simp [*]⟩⟩)
                (hreg.mono fun _ h => ⟨h.2.2.1, h.2.2.2⟩)
              obtain ⟨_, ⟨S', hS'm, rfl⟩, hA'ae⟩ := hσn_rs.2 (q' : ℝ≥0)
              have hmk := measurableSet_le (hσn_rs.1.measurable_mk.comp measurable_fst) measurable_const
              exact hmono _ (MeasurableSpace.measurableSet_generateFrom ⟨hmk,
                ⟨(fun y : DiskPair => y.1.record a (q' : ℝ≥0)) ⁻¹' ((fun z : RMk.Rec => z.2.1) ⁻¹' S'),
                 ⟨(fun z : RMk.Rec => z.2.1) ⁻¹' S', measurable_snd.fst hS'm, rfl⟩, by
                   filter_upwards [hσn_mk_ae,
                     ae_of_ae_map measurable_fst.aemeasurable hA'ae] with x hx1 hx2
                   change σn_mk x.1 ≤ (q' : ℝ≥0) ↔ x.1.past (q' : ℝ≥0) ∈ S'
                   rw [← hx1]; exact hx2⟩⟩)
            have hAr_eq : Ar = {x : DiskPair | σn_mk x.1 ≤ (r : ℝ≥0)} \ {x : DiskPair | σn_mk x.1 < (r : ℝ≥0)} := by
              ext x; simp [Ar, le_antisymm_iff, not_lt]
            rw [hAr_eq]; exact hdiff_m.diff hlt_m
          -- Both `Ar.indicator (condExp mn M ...)` and `Ar.indicator (condExp mr M ...)` are `mr`-measurable
          -- with identical set integrals over every `B ∈ mr` (since `B ∩ Ar ∈ mn` for every `B ∈ mr`!)
          have hB_in_mn : ∀ B, MeasurableSet[mr] B → MeasurableSet[mn] (B ∩ Ar) := by
            intro B hB
            -- `B =ᵐ[M] (record a r) ⁻¹' T` implies `B ∩ Ar =ᵐ[M] ((record a σn) ⁻¹' T) ∩ {σn = r} ∈ mn`!
            have h1 : ∀ S, MeasurableSet[mr] S → MeasurableSet[mn] (S ∩ Ar) := by
              intro S hS
              induction hS with
              | basic S hSb =>
                obtain ⟨hSm, ⟨_, ⟨T, hTm, rfl⟩, hSae⟩⟩ := hSb
                refine MeasurableSpace.measurableSet_generateFrom ⟨hSm.inter (hmn_le _ hAr_mn),
                  ⟨((fun y : DiskPair => y.1.record a (σn y.1)) ⁻¹' T) ∩ {x : DiskPair | σn x.1 = (r : ℝ≥0)}, ?_, ?_⟩⟩
                · exact (⟨T, hTm, rfl⟩ : MeasurableSet[observed _] _).inter
                    ⟨{z : RMk.Rec | z.1 = (r : ℝ≥0)}, measurable_fst (measurableSet_singleton _), rfl⟩
                · filter_upwards [hSae, hσn_mk_ae] with x hx hmkx
                  by_cases hxA : x ∈ Ar
                  · have hσr : σn x.1 = (r : ℝ≥0) := hmkx.trans hxA
                    change (x ∈ S ∧ x ∈ Ar) ↔ (x.1.record a (σn x.1) ∈ T ∧ σn x.1 = (r : ℝ≥0))
                    rw [hσr]
                    exact ⟨fun ⟨hS', _⟩ => ⟨hx.mp hS', rfl⟩, fun ⟨hT', _⟩ => ⟨hx.mpr hT', hxA⟩⟩
                  · have hσnr : σn x.1 ≠ (r : ℝ≥0) := fun h => hxA (hmkx.symm.trans h)
                    simp [hxA, hσnr]
              | empty => simp [MeasurableSet.empty]
              | compl S _ ih =>
                rw [show Sᶜ ∩ Ar = Ar \ (S ∩ Ar) by ext x; tauto]
                exact hAr_mn.diff ih
              | iUnion f _ ih =>
                rw [iUnion_inter]; exact MeasurableSet.iUnion ih
            exact h1 B hB
          -- Symmetrically `S ∈ mn → S ∩ Ar ∈ mr`, so `Ar.indicator (condExp mn M f)` is `mr`-measurable!
          have hNull_mr : ∀ N : Set DiskPair, MeasurableSet N → M N = 0 → MeasurableSet[mr] N := fun N hNm hN0 =>
            MeasurableSpace.measurableSet_generateFrom ⟨hNm, ⟨∅, MeasurableSet.empty,
              (measure_eq_zero_iff_ae_notMem.1 hN0).mono fun x hx => by simp [hx]⟩⟩
          have hS_in_mr : ∀ S, MeasurableSet[mn] S → MeasurableSet[mr] (S ∩ Ar) := by
            intro S hS
            induction hS with
            | basic S hSb =>
              obtain ⟨hSm, ⟨_, ⟨T, hTm, rfl⟩, hSae⟩⟩ := hSb
              let A0 : Set DiskPair := ((fun y : DiskPair => (decodeRadial (encodeRadial y.1)).record a (r : ℝ≥0)) ⁻¹' T) ∩ Ar
              have hA0_mr : MeasurableSet[mr] A0 :=
                (MeasurableSpace.measurableSet_generateFrom
                  ⟨((measurable_record_eval a).comp ((measurable_encodeRadial.comp measurable_fst).prodMk measurable_const)) hTm,
                   ⟨(fun y : DiskPair => y.1.record a (r : ℝ≥0)) ⁻¹' T, ⟨T, hTm, rfl⟩, by
                     filter_upwards [hreg] with x hx
                     change (decodeRadial (encodeRadial x.1)).record a (r : ℝ≥0) ∈ T ↔ x.1.record a (r : ℝ≥0) ∈ T
                     rw [decodeRadial_encode ⟨hx.2.2.1, hx.2.2.2⟩]⟩⟩).inter hAr_mr
              have hae : (S ∩ Ar : Set DiskPair) =ᵐ[M] A0 := by
                filter_upwards [hSae, hreg, hσn_mk_ae] with x hx hrx hmkx
                by_cases hxA : x ∈ Ar
                · have hσr : σn x.1 = (r : ℝ≥0) := hmkx.trans hxA
                  change (x ∈ S ∧ x ∈ Ar) = ((decodeRadial (encodeRadial x.1)).record a (r : ℝ≥0) ∈ T ∧ x ∈ Ar)
                  rw [decodeRadial_encode ⟨hrx.2.2.1, hrx.2.2.2⟩, ← hσr]
                  exact propext (and_congr_left fun _ => hx)
                · simp [A0, hxA]
              have hdiff1 : MeasurableSet[mr] ((S ∩ Ar) \ A0) :=
                hNull_mr _ ((hSm.inter (hmr_le _ hAr_mr)).diff (hmr_le _ hA0_mr))
                  (measure_mono_null (fun x ⟨h1, h2⟩ => by simp [h1, h2]) (ae_iff.1 hae))
              have hdiff2 : MeasurableSet[mr] (A0 \ (S ∩ Ar)) :=
                hNull_mr _ ((hmr_le _ hA0_mr).diff (hSm.inter (hmr_le _ hAr_mr)))
                  (measure_mono_null (fun x ⟨h1, h2⟩ => by simp [h1, h2]) (ae_iff.1 hae))
              have heq_set : S ∩ Ar = (A0 \ (A0 \ (S ∩ Ar))) ∪ ((S ∩ Ar) \ A0) := by
                ext x; by_cases h1 : x ∈ S ∩ Ar <;> by_cases h2 : x ∈ A0 <;> simp [h1, h2]
              rw [heq_set]; exact (hA0_mr.diff hdiff2).union hdiff1
            | empty => simp [MeasurableSet.empty]
            | compl S _ ih => rw [show Sᶜ ∩ Ar = Ar \ (S ∩ Ar) by ext x; tauto]; exact hAr_mr.diff ih
            | iUnion f _ ih => rw [iUnion_inter]; exact MeasurableSet.iUnion ih
          have hY_int : Integrable (fun y : DiskPair => cis (y.2 φ)) M :=
            (integrable_const (1 : ℝ)).mono' ((Continuous.measurable (by unfold cis; fun_prop)).comp
              ((N25_2.measurable_eval φ).comp measurable_snd)).aestronglyMeasurable
              (ae_of_all _ fun _ => by simp [cis])
          have hEq_ind : Ar.indicator (condExp mn M (fun y => cis (y.2 φ))) =ᵐ[M]
              Ar.indicator (condExp mr M (fun y => cis (y.2 φ))) := by
            have hsm1 : StronglyMeasurable[mr] (Ar.indicator (condExp mn M (fun y => cis (y.2 φ)))) := by
              refine Measurable.stronglyMeasurable fun U hU => ?_
              have hpre : (Ar.indicator (condExp mn M (fun y => cis (y.2 φ)))) ⁻¹' U =
                  ((condExp mn M (fun y => cis (y.2 φ)) ⁻¹' U) ∩ Ar) ∪ (if (0 : ℂ) ∈ U then Arᶜ else ∅) := by
                ext x; by_cases hx : x ∈ Ar <;> simp [hx]
              rw [hpre]
              refine (hS_in_mr _ ((stronglyMeasurable_condExp (m := mn) (μ := M) (f := fun y => cis (y.2 φ))).measurable hU)).union ?_
              split_ifs <;> [exact hAr_mr.compl; exact MeasurableSet.empty]
            refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hmr_le
              (fun s _ _ => (integrable_condExp.indicator (hmn_le _ hAr_mn)).integrableOn)
              (fun s _ _ => (integrable_condExp.indicator (hmr_le _ hAr_mr)).integrableOn)
              (fun s hs _ => ?_) hsm1.aestronglyMeasurable
              ((stronglyMeasurable_condExp (m := mr) (μ := M) (f := fun y => cis (y.2 φ))).indicator hAr_mr).aestronglyMeasurable
            rw [setIntegral_indicator (hmr_le _ hAr_mr), setIntegral_indicator (hmr_le _ hAr_mr),
              setIntegral_condExp hmn_le hY_int (hB_in_mn s hs),
              setIntegral_condExp hmr_le hY_int (hs.inter hAr_mr)]
          filter_upwards [hEq_ind] with x hx hxA
          simpa [indicator_of_mem hxA] using hx
        filter_upwards [hcond_eq_Ar, hRat r φ, hσn_mk_ae] with x hce hrat hmkx hxA hsupp
        rw [hce (hmkx.symm.trans hxA), hrat hsupp]
      have hall_r := ae_all_iff.2 hpiece
      filter_upwards [hall_r] with x hx hsupp
      let q_x : ℚ≥0 := (⌈(σ x.1 : ℝ) * (2 : ℝ) ^ n⌉₊ : ℚ≥0) / (2 : ℚ≥0) ^ n
      have hqx : dyadicUpper σ n x.1 = (q_x : ℝ≥0) := by
        unfold dyadicUpper; simp [q_x]
      rw [hqx] at hsupp ⊢
      exact hx q_x hqx hsupp
    -- Step B: Dominated convergence as `n → ∞` (`dyadicUpper σ n ↓ σ`) on every `B ∈ mσ` with `B ⊆ E_φ`!
    have hex_dom_ev : ∀ (ρ : Radial → ℝ≥0), RecordStop (M.map Prod.fst) Radial.past ρ →
        ∃ E : Set DiskPair, MeasurableSet[readSigma M (fun y : DiskPair => y.1.record a (ρ y.1))] E ∧
          ∀ᵐ x ∂M, x ∈ E ↔ tsupport (φ : ℂ → ℝ) ⊆ x.1.dom (ρ x.1) := fun ρ hρ =>
      exists_readSigma_subset_dom_of_radial hq ha.1 hCoup.1 hLife hρ φ.hasCompactSupport.isCompact
        (by simpa [dWin, win, isOpen_ball.interior_eq] using φ.tsupport_subset)
    obtain ⟨E_φ, hE_m, hE_ae⟩ := hex_dom_ev σ hσ
    -- Define `En` for each `n` so we have genuine measurable sets for `dyadicUpper σ n`!
    choose En hEn_m hEn_ae using fun n => hex_dom_ev (dyadicUpper σ n) (recordStop_dyadicUpper hσ n)
    have hlim_ae : ∀ᵐ x ∂M, x ∈ E_φ →
        Tendsto (fun n => (En n).indicator (fun y =>
          charGaussian (against (y.1.survivorMean a q b C (dyadicUpper σ n y.1)) φ)
            (greenCov (y.1.dom (dyadicUpper σ n y.1)) φ φ)) x) atTop (𝓝 (f_σ x)) := by
      filter_upwards [hreg, hE_ae, ae_all_iff.2 hEn_ae] with x ⟨hv, hl, hWc, hVc⟩ hEx hEnx hxE
      have hφ_sub : tsupport (φ : ℂ → ℝ) ⊆ x.1.dom (σ x.1) := hEx.mp hxE
      have hev := eventually_subset_dom_of_tendsto_ge hv hl hWc (fun n => le_dyadicUpper σ n x.1)
        (tendsto_dyadicUpper σ x.1) φ.hasCompactSupport.isCompact hφ_sub
      have hlim_m := tendsto_against_survivorMean_of_tendsto hv hl hWc hVc a q b C
        (dyadicUpper_antitone σ x.1) (fun n => le_dyadicUpper σ n x.1) (tendsto_dyadicUpper σ x.1) hφ_sub
      have hlim_v := tendsto_greenCov_dom_of_tendsto_ge hv hl hWc
        (dyadicUpper_antitone σ x.1) (fun n => le_dyadicUpper σ n x.1) (tendsto_dyadicUpper σ x.1) hφ_sub
      have hlim_cg : Tendsto (fun n => charGaussian (against (x.1.survivorMean a q b C (dyadicUpper σ n x.1)) φ)
          (greenCov (x.1.dom (dyadicUpper σ n x.1)) φ φ)) atTop (𝓝 (f_σ x)) := by
        unfold charGaussian f_σ
        exact Complex.continuous_exp.continuousAt.tendsto.comp
          ((tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_m)).sub
            ((Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_v).div_const 2))
      exact hlim_cg.congr' (hev.mono fun n hn => (indicator_of_mem ((hEnx n).mpr hn) _).symm)
    -- Conclude `E_φ.indicator (condExp mσ M (cis (·.2 φ))) =ᵐ[M] E_φ.indicator f_σ` by set-integral equality!
    have hEq_E : E_φ.indicator (condExp mσ M (fun y => cis (y.2 φ))) =ᵐ[M] E_φ.indicator f_σ := by
      have hY_int : Integrable (fun y : DiskPair => cis (y.2 φ)) M :=
        (integrable_const (1 : ℝ)).mono' ((Continuous.measurable (by unfold cis; fun_prop)).comp
          ((N25_2.measurable_eval φ).comp measurable_snd)).aestronglyMeasurable
          (ae_of_all _ fun _ => by simp [cis])
      -- First prove the exact `M`-a.e. integrability and `mσ`-measurability of `E_φ.indicator f_σ`:
      -- on `E_φ`, `f_σ x` depends only on `x.1.record a (σ x.1)` (via `fullRecordCode`), AND equals the `L¹` limit
      -- of `E_φ.indicator (condExp mσ M ((En n).indicator (cis (·.2 φ))))`!
      have hce_n_lim : ∀ B, MeasurableSet[mσ] B →
          Tendsto (fun n => ∫ x in B ∩ E_φ, (En n).indicator (fun y =>
            charGaussian (against (y.1.survivorMean a q b C (dyadicUpper σ n y.1)) φ)
              (greenCov (y.1.dom (dyadicUpper σ n y.1)) φ φ)) x ∂M)
            atTop (𝓝 (∫ x in B ∩ E_φ, cis (x.2 φ) ∂M)) := by
        intro B hB
        have hL1 : Tendsto (fun n => ∫ x in B ∩ E_φ, (En n).indicator (fun y => cis (y.2 φ)) x ∂M)
            atTop (𝓝 (∫ x in B ∩ E_φ, cis (x.2 φ) ∂M)) := by
          refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
            (fun n => (hY_int.aestronglyMeasurable.indicator (readSigma_le _ _ _ (hEn_m n))).restrict)
            (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top M _))
            (fun n => ae_of_all _ fun x => by
              by_cases hx : x ∈ En n <;> simp [hx, cis]) ?_
          filter_upwards [ae_restrict_of_ae hreg, ae_restrict_of_ae hE_ae, ae_restrict_of_ae (ae_all_iff.2 hEn_ae),
            ae_restrict_mem (hmσ_le _ (hB.inter hE_m))] with x ⟨hv, hl, hWc, -⟩ hEx hEnx ⟨-, hxE⟩
          exact tendsto_const_nhds.congr' ((eventually_subset_dom_of_tendsto_ge hv hl hWc
            (fun n => le_dyadicUpper σ n x.1) (tendsto_dyadicUpper σ x.1) φ.hasCompactSupport.isCompact
            (hEx.mp hxE)).mono fun n hn => (indicator_of_mem ((hEnx n).mpr hn) _).symm)
        have heq_n : ∀ n, ∫ x in B ∩ E_φ, (En n).indicator (fun y => cis (y.2 φ)) x ∂M =
            ∫ x in B ∩ E_φ, (En n).indicator (fun y =>
              charGaussian (against (y.1.survivorMean a q b C (dyadicUpper σ n y.1)) φ)
                (greenCov (y.1.dom (dyadicUpper σ n y.1)) φ φ)) x ∂M := fun n => by
          have hmono := readSigma_record_mono (M := M) (a := a) (le_dyadicUpper σ n) hσ
            (hreg.mono fun _ h => ⟨h.2.2.1, h.2.2.2⟩)
          have hBn : MeasurableSet[readSigma M (fun y : DiskPair => y.1.record a (dyadicUpper σ n y.1))]
              ((B ∩ E_φ) ∩ En n) := (hmono _ (hB.inter hE_m)).inter (hEn_m n)
          rw [setIntegral_indicator (readSigma_le _ _ _ (hEn_m n)),
            setIntegral_indicator (readSigma_le _ _ _ (hEn_m n)),
            ← setIntegral_condExp (readSigma_le _ _) hY_int hBn]
          refine setIntegral_congr_ae (readSigma_le _ _ _ hBn) ?_
          filter_upwards [hDyad n, hEn_ae n] with x hx hEx ⟨-, hxEn⟩
          exact hx (hEx.mp hxEn)
        exact hL1.congr heq_n
      -- And `E_φ.indicator f_σ` is `AEStronglyMeasurable[mσ]` because it equals a Borel function of `fullRecordCode (record a σ)` a.e.
      -- (Wait: even simpler — on `En n`, `En n.indicator (charGaussian ...)` equals `En n.indicator (condExp m_{σ_n} M (cis (·.2 φ)))` a.e.,
      -- so it is `AEStronglyMeasurable[m_{σ_n}]`, hence `AEStronglyMeasurable` on `M`; AND its limit `E_φ.indicator f_σ`
      -- is `AEStronglyMeasurable` on `M`! Wait: to show `E_φ.indicator f_σ` is `mσ`-measurable, we prove
      -- `∫_{B ∩ E_φ} f_σ = ∫_{B ∩ E_φ} cis (·.2 φ)` for ALL `B ∈ mσ` AND show `E_φ.indicator f_σ` is `AEStronglyMeasurable[mσ]`
      -- via `decodeRadial (fullRecordCode (record a σ)).2.1`!)
      have hf_n_asm : ∀ n, AEStronglyMeasurable ((En n).indicator (fun y =>
          charGaussian (against (y.1.survivorMean a q b C (dyadicUpper σ n y.1)) φ)
            (greenCov (y.1.dom (dyadicUpper σ n y.1)) φ φ))) M := fun n => by
        refine ((stronglyMeasurable_condExp (m := readSigma M (fun y : DiskPair => y.1.record a (dyadicUpper σ n y.1)))
          (μ := M) (f := fun y => cis (y.2 φ))).mono (readSigma_le _ _)).indicator
          (readSigma_le _ _ _ (hEn_m n)) |>.aestronglyMeasurable.congr ?_
        filter_upwards [hDyad n, hEn_ae n] with x hx hEx
        by_cases hxE : x ∈ En n
        · simp only [indicator_of_mem hxE]; exact hx (hEx.mp hxE)
        · simp [hxE]
      -- Show `E_φ.indicator f_σ` is `AEStronglyMeasurable[mσ]` directly via `diskSurvivorCharCode`!
      have hf_sm : AEStronglyMeasurable[mσ] (E_φ.indicator f_σ) M := by
        let rec_code : DiskPair → FullRecCode := fun x =>
          fullRecordCode ((decodeRadial (encodeRadial x.1)).record a (hσ.1.mk σ x.1))
        have hrec_code_m : Measurable rec_code :=
          measurable_fullRecordCode.comp ((measurable_record_eval a).comp
            ((measurable_encodeRadial.comp measurable_fst).prodMk (hσ.1.measurable_mk.comp measurable_fst)))
        have hrec_code_mσ : Measurable[mσ] rec_code := by
          intro U hU
          refine MeasurableSpace.measurableSet_generateFrom
            ⟨hrec_code_m hU,
             ⟨(fun y : DiskPair => y.1.record a (σ y.1)) ⁻¹' (fullRecordCode ⁻¹' U),
              ⟨fullRecordCode ⁻¹' U, measurable_fullRecordCode hU, rfl⟩, ?_⟩⟩
          filter_upwards [hreg, ae_of_ae_map measurable_fst.aemeasurable hσ.1.ae_eq_mk] with x hrx htx
          change rec_code x ∈ U ↔ fullRecordCode (x.1.record a (σ x.1)) ∈ U
          dsimp only [rec_code]; rw [decodeRadial_encode ⟨hrx.2.2.1, hrx.2.2.2⟩, ← htx]
        have hf_code_mσ : Measurable[mσ] (E_φ.indicator fun x => diskSurvivorCharCode q b C φ a (rec_code x)) :=
          ((measurable_diskSurvivorCharCode q b C φ).comp (measurable_const.prodMk hrec_code_mσ)).indicator hE_m
        refine hf_code_mσ.stronglyMeasurable.aestronglyMeasurable.congr ?_
        filter_upwards [hreg, hE_ae, ae_of_ae_map measurable_fst.aemeasurable hσ.1.ae_eq_mk] with x hrx hEx htx
        by_cases hxE : x ∈ E_φ
        · rw [indicator_of_mem hxE, indicator_of_mem hxE]
          dsimp only [rec_code, f_σ]; rw [decodeRadial_encode ⟨hrx.2.2.1, hrx.2.2.2⟩, ← htx]
          exact diskSurvivorCharCode_eq hrx.2.2.1 (hEx.mp hxE)
        · rw [indicator_of_notMem hxE, indicator_of_notMem hxE]
      refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hmσ_le
        (fun s _ _ => (integrable_condExp.indicator (hmσ_le _ hE_m)).integrableOn)
        (fun s _ _ => ((integrable_const (1 : ℝ)).mono' (hf_sm.mono hmσ_le) (by
          filter_upwards [hreg, hE_ae] with x hx hEx
          by_cases hxE : x ∈ E_φ
          · rw [indicator_of_mem hxE]; unfold f_σ charGaussian; rw [Complex.norm_exp]
            have h0 : 0 ≤ greenCov (x.1.dom (σ x.1)) φ φ :=
              InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg
                (RadGen.isOpen_radialDomain (contW hx.2.2.1 (σ x.1)))
                (fun _ hz => RadSew.radialDomain_subset_D hz) φ
            simp [Complex.sub_re, Complex.mul_re]; exact Real.exp_le_one_iff.2 (by linarith)
          · rw [indicator_of_notMem hxE, norm_zero]; exact zero_le_one)).integrableOn)
        (fun B hB _ => ?_) ((stronglyMeasurable_condExp (m := mσ) (μ := M) (f := fun y => cis (y.2 φ))).indicator hE_m).aestronglyMeasurable hf_sm
      rw [setIntegral_indicator (hmσ_le _ hE_m), setIntegral_indicator (hmσ_le _ hE_m),
        setIntegral_condExp hmσ_le hY_int (hB.inter hE_m)]
      have hL2 : Tendsto (fun n => ∫ x in B ∩ E_φ, (En n).indicator (fun y =>
          charGaussian (against (y.1.survivorMean a q b C (dyadicUpper σ n y.1)) φ)
            (greenCov (y.1.dom (dyadicUpper σ n y.1)) φ φ)) x ∂M)
          atTop (𝓝 (∫ x in B ∩ E_φ, f_σ x ∂M)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun n => (hf_n_asm n).restrict)
          (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top M _))
          (fun n => by
            filter_upwards [ae_restrict_of_ae hreg] with x hx
            by_cases hxE : x ∈ En n
            · rw [indicator_of_mem hxE]; unfold charGaussian; rw [Complex.norm_exp]
              simp [Complex.sub_re, Complex.mul_re]
              have h0 : 0 ≤ greenCov (x.1.dom (dyadicUpper σ n x.1)) φ φ :=
                InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg
                  (RadGen.isOpen_radialDomain (contW hx.2.2.1 (dyadicUpper σ n x.1)))
                  (fun _ hz => RadSew.radialDomain_subset_D hz) φ
              exact Real.exp_le_one_iff.2 (by linarith)
            · simp [hxE])
          (by filter_upwards [ae_restrict_of_ae hlim_ae, ae_restrict_mem (hmσ_le _ (hB.inter hE_m))]
                with x hx ⟨-, hxE⟩; exact hx hxE)
      exact tendsto_nhds_unique (hce_n_lim B hB) hL2
    filter_upwards [hEq_E, hE_ae] with x hx hEx hsupp
    have hxE : x ∈ E_φ := hEx.mpr hsupp
    simpa [indicator_of_mem hxE] using hx
  -- Core step 2: upgrade `ProjectionTest` from deterministic rationals `r : ℚ≥0` to ANY `RecordStop σ`!
  have hPT : ∀ (σ : Radial → ℝ≥0), RecordStop (M.map Prod.fst) Radial.past σ →
      ProjectionTest M (readSigma M (fun y : DiskPair => y.1.record a (σ y.1)))
        Prod.snd (a.harmonic q C) (fun x => x.1.dom (σ x.1)) := by
    intro σ hσ n v hv u
    let mσ := readSigma M (fun y : DiskPair => y.1.record a (σ y.1))
    have hmσ_le : mσ ≤ inferInstance := readSigma_le _ _
    have hm_harm : Harmonic (points dWin) (a.harmonic q C) := by
      rw [points_diskWin]; exact N21_1.harmonic_harmonic a q C
    let R : DiskPair → DiskField := remainder v (a.harmonic q C) ∘ Prod.snd
    -- For any `RecordStop ρ`, build the `readSigma`-measurable event `{∀ i, tsupport (v i) ⊆ x.1.dom (ρ x.1)}`
    have hex_dom_v : ∀ (ρ : Radial → ℝ≥0), RecordStop (M.map Prod.fst) Radial.past ρ →
        ∃ E : Set DiskPair, MeasurableSet[readSigma M (fun y : DiskPair => y.1.record a (ρ y.1))] E ∧
          ∀ᵐ x ∂M, x ∈ E ↔ ∀ i : Fin n, tsupport (v i : ℂ → ℝ) ⊆ x.1.dom (ρ x.1) := by
      intro ρ hρ
      choose Ei hEi_m hEi_ae using fun i : Fin n =>
        exists_readSigma_subset_dom_of_radial hq ha.1 hCoup.1 hLife hρ (v i).hasCompactSupport.isCompact
          (by simpa [dWin, win, isOpen_ball.interior_eq] using (v i).tsupport_subset)
      refine ⟨⋂ i : Fin n, Ei i, MeasurableSet.iInter hEi_m, ?_⟩
      filter_upwards [ae_all_iff.2 hEi_ae] with x hx
      simp [hx]
    obtain ⟨E_v, hEv_m, hEv_ae⟩ := hex_dom_v σ hσ
    choose Ek hEk_m hEk_ae using fun k : ℕ => hex_dom_v (dyadicUpper σ k) (recordStop_dyadicUpper hσ k)
    have hPT_Ev := condExp_projection_of_setIntegral_cis hmσ_le measurable_snd hm_harm v u hEv_m (fun B hB sgn p => by
      let u' : Fin n → ℝ := fun i => (if sgn then (1 : ℝ) else -1) * u i
      have hu'_sq : ∑ i, u' i ^ 2 = ∑ i, u i ^ 2 := Finset.sum_congr rfl fun i _ => by
        dsimp only [u']; split_ifs <;> ring
      have hu'_sum (x : DiskPair) :
          (if sgn then (1 : ℝ) else -1) * (∑ i, u i * coefficients v (a.harmonic q C) x.2 i) =
          ∑ i, u' i * coefficients v (a.harmonic q C) x.2 i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by dsimp only [u']; ring
      simp_rw [hu'_sum]
      have hRm : Measurable R := by
        refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
        have heq : (fun x : DiskPair => R x φ) = fun x =>
            x.2 φ - ∑ i, x.2 (dirTest (v i)) * regular dWin (v i : ℂ → ℝ) φ := by
          funext x; simp [R, remainder, coefficients_disk_eq hm_harm, ContinuousLinearMap.coe_sum', Finset.sum_apply]
        rw [heq]
        exact ((N25_2.measurable_eval φ).comp measurable_snd).sub
          (Finset.measurable_sum _ fun i _ => ((N25_2.measurable_eval (dirTest (v i))).comp measurable_snd).mul_const _)
      have hcm (i : Fin n) : Measurable fun x : DiskPair => coefficients v (a.harmonic q C) x.2 i := by
        simp_rw [coefficients_disk_eq hm_harm]
        exact (N25_2.measurable_eval (dirTest (v i))).comp measurable_snd
      have hY'_m : Measurable fun x : DiskPair => cis (∑ i, u' i * coefficients v (a.harmonic q C) x.2 i) :=
        (Continuous.measurable (by unfold cis; fun_prop)).comp
          (Finset.measurable_sum _ fun i _ => (hcm i).const_mul _)
      have hRp_m : Measurable fun x : DiskPair => cis (R x (diskRatTest p)) :=
        (Continuous.measurable (by unfold cis; fun_prop)).comp ((N25_2.measurable_eval (diskRatTest p)).comp hRm)
      -- At each dyadic level `k`, decompose `B ∩ E_v ∩ Ek k` over countable atoms `{σk_mk = r}` (`r : ℚ≥0`)!
      have hk_eq (k : ℕ) :
          ∫ x in B ∩ E_v, (Ek k).indicator (fun y =>
            cis (∑ i, u' i * coefficients v (a.harmonic q C) y.2 i) * cis (R y (diskRatTest p))) x ∂M =
          charGaussian 0 (∑ i, u i ^ 2) *
          ∫ x in B ∩ E_v, (Ek k).indicator (fun y => cis (R y (diskRatTest p))) x ∂M := by
        let σk := dyadicUpper σ k
        have hσk_rs : RecordStop (M.map Prod.fst) Radial.past σk := recordStop_dyadicUpper hσ k
        let mk := readSigma M (fun y : DiskPair => y.1.record a (σk y.1))
        let σk_mk := hσk_rs.1.mk σk
        have hσk_mk_ae : ∀ᵐ x ∂M, σk x.1 = σk_mk x.1 :=
          ae_of_ae_map measurable_fst.aemeasurable hσk_rs.1.ae_eq_mk
        have hmono_k : mσ ≤ mk := readSigma_record_mono (le_dyadicUpper σ k) hσ
          (hreg.mono fun _ h => ⟨h.2.2.1, h.2.2.2⟩)
        let S0 : Set DiskPair := (B ∩ E_v) ∩ Ek k
        have hS0_mk : MeasurableSet[mk] S0 := (hmono_k _ (hB.inter hEv_m)).inter (hEk_m k)
        let Ar (r : ℚ≥0) : Set DiskPair := {x : DiskPair | σk_mk x.1 = (r : ℝ≥0)}
        have hAr_disj : Pairwise (Disjoint on fun r : ℚ≥0 => S0 ∩ Ar r) :=
          fun r₁ r₂ hne => Set.disjoint_left.2 fun x hx1 hx2 => hne (NNReal.coe_injective (hx1.2.symm.trans hx2.2))
        have hAr_union : (⋃ r : ℚ≥0, S0 ∩ Ar r) =ᵐ[M] S0 := by
          filter_upwards [hσk_mk_ae] with x hmkx
          simp only [eq_iff_iff, mem_iUnion, mem_inter_iff, Ar, mem_setOf_eq]
          refine ⟨fun ⟨_, hxS, _⟩ => hxS, fun hxS => ?_⟩
          let qx : ℚ≥0 := (⌈(σ x.1 : ℝ) * (2 : ℝ) ^ k⌉₊ : ℚ≥0) / (2 : ℚ≥0) ^ k
          have hqx : σk x.1 = (qx : ℝ≥0) := by unfold σk dyadicUpper; simp [qx]
          exact ⟨qx, hxS, hmkx.symm.trans hqx⟩
        have hAr_piece (r : ℚ≥0) :
            ∫ x in S0 ∩ Ar r,
              cis (∑ i, u' i * coefficients v (a.harmonic q C) x.2 i) * cis (R x (diskRatTest p)) ∂M =
            charGaussian 0 (∑ i, u i ^ 2) * ∫ x in S0 ∩ Ar r, cis (R x (diskRatTest p)) ∂M := by
          let mr := readSigma M (fun y : DiskPair => y.1.record a (r : ℝ≥0))
          have hmr_le : mr ≤ inferInstance := readSigma_le _ _
          have hAr_mr : MeasurableSet[mr] (Ar r) := by
            have hdiff_m : MeasurableSet[mr] {x : DiskPair | σk_mk x.1 ≤ (r : ℝ≥0)} := by
              obtain ⟨_, ⟨S', hS'm, rfl⟩, hA'ae⟩ := hσk_rs.2 (r : ℝ≥0)
              have hmk := measurableSet_le (hσk_rs.1.measurable_mk.comp measurable_fst) measurable_const
              refine MeasurableSpace.measurableSet_generateFrom ⟨hmk,
                ⟨(fun y : DiskPair => y.1.record a (r : ℝ≥0)) ⁻¹' ((fun z : RMk.Rec => z.2.1) ⁻¹' S'),
                 ⟨(fun z : RMk.Rec => z.2.1) ⁻¹' S', measurable_snd.fst hS'm, rfl⟩, ?_⟩⟩
              filter_upwards [hσk_mk_ae, ae_of_ae_map measurable_fst.aemeasurable hA'ae] with x hx1 hx2
              change σk_mk x.1 ≤ (r : ℝ≥0) ↔ x.1.past (r : ℝ≥0) ∈ S'
              rw [← hx1]; exact hx2
            have hlt_m : MeasurableSet[mr] {x : DiskPair | σk_mk x.1 < (r : ℝ≥0)} := by
              have heq : {x : DiskPair | σk_mk x.1 < (r : ℝ≥0)} =
                  ⋃ (q' : ℚ≥0) (_ : (q' : ℝ≥0) < (r : ℝ≥0)), {x : DiskPair | σk_mk x.1 ≤ (q' : ℝ≥0)} := by
                ext x; simp only [mem_setOf_eq, mem_iUnion, exists_prop]
                constructor
                · intro h; obtain ⟨q', h1, h2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
                  have hq0 : 0 ≤ q' := by exact_mod_cast ((σk_mk x.1).2.trans h1.le)
                  exact ⟨⟨q', hq0⟩, NNReal.coe_lt_coe.1 h2, NNReal.coe_le_coe.1 h1.le⟩
                · rintro ⟨q', h1, h2⟩; exact h2.trans_lt h1
              rw [heq]
              refine MeasurableSet.iUnion fun q' => MeasurableSet.iUnion fun hq' => ?_
              have hmono := readSigma_record_mono (M := M) (a := a) (fun _ => hq'.le)
                (⟨aemeasurable_const, fun t => ⟨if (q' : ℝ≥0) ≤ t then univ else ∅,
                  ⟨if (q' : ℝ≥0) ≤ t then univ else ∅, by split_ifs <;> simp, by split_ifs <;> rfl⟩,
                  ae_of_all _ fun _ => by split_ifs <;> simp [*]⟩⟩)
                (hreg.mono fun _ h => ⟨h.2.2.1, h.2.2.2⟩)
              obtain ⟨_, ⟨S', hS'm, rfl⟩, hA'ae⟩ := hσk_rs.2 (q' : ℝ≥0)
              have hmk := measurableSet_le (hσk_rs.1.measurable_mk.comp measurable_fst) measurable_const
              exact hmono _ (MeasurableSpace.measurableSet_generateFrom ⟨hmk,
                ⟨(fun y : DiskPair => y.1.record a (q' : ℝ≥0)) ⁻¹' ((fun z : RMk.Rec => z.2.1) ⁻¹' S'),
                 ⟨(fun z : RMk.Rec => z.2.1) ⁻¹' S', measurable_snd.fst hS'm, rfl⟩, by
                   filter_upwards [hσk_mk_ae, ae_of_ae_map measurable_fst.aemeasurable hA'ae] with x hx1 hx2
                   change σk_mk x.1 ≤ (q' : ℝ≥0) ↔ x.1.past (q' : ℝ≥0) ∈ S'
                   rw [← hx1]; exact hx2⟩⟩)
            have hAr_eq : Ar r = {x : DiskPair | σk_mk x.1 ≤ (r : ℝ≥0)} \ {x : DiskPair | σk_mk x.1 < (r : ℝ≥0)} := by
              ext x; simp [Ar, le_antisymm_iff, not_lt]
            rw [hAr_eq]; exact hdiff_m.diff hlt_m
          have hNull_mr : ∀ N : Set DiskPair, MeasurableSet N → M N = 0 → MeasurableSet[mr] N := fun N hNm hN0 =>
            MeasurableSpace.measurableSet_generateFrom ⟨hNm, ⟨∅, MeasurableSet.empty,
              (measure_eq_zero_iff_ae_notMem.1 hN0).mono fun x hx => by simp [hx]⟩⟩
          have hS0_inter_mr : MeasurableSet[mr] (S0 ∩ Ar r) := by
            have hS_in_mr : ∀ S, MeasurableSet[mk] S → MeasurableSet[mr] (S ∩ Ar r) := by
              intro S hS
              induction hS with
              | basic S hSb =>
                obtain ⟨hSm, ⟨_, ⟨T, hTm, rfl⟩, hSae⟩⟩ := hSb
                let A0 : Set DiskPair := ((fun y : DiskPair => (decodeRadial (encodeRadial y.1)).record a (r : ℝ≥0)) ⁻¹' T) ∩ Ar r
                have hA0_mr : MeasurableSet[mr] A0 :=
                  (MeasurableSpace.measurableSet_generateFrom
                    ⟨((measurable_record_eval a).comp ((measurable_encodeRadial.comp measurable_fst).prodMk measurable_const)) hTm,
                     ⟨(fun y : DiskPair => y.1.record a (r : ℝ≥0)) ⁻¹' T, ⟨T, hTm, rfl⟩, by
                       filter_upwards [hreg] with x hx
                       change (decodeRadial (encodeRadial x.1)).record a (r : ℝ≥0) ∈ T ↔ x.1.record a (r : ℝ≥0) ∈ T
                       rw [decodeRadial_encode ⟨hx.2.2.1, hx.2.2.2⟩]⟩⟩).inter hAr_mr
                have hae : (S ∩ Ar r : Set DiskPair) =ᵐ[M] A0 := by
                  filter_upwards [hSae, hreg, hσk_mk_ae] with x hx hrx hmkx
                  by_cases hxA : x ∈ Ar r
                  · have hσr : σk x.1 = (r : ℝ≥0) := hmkx.trans hxA
                    change (x ∈ S ∧ x ∈ Ar r) = ((decodeRadial (encodeRadial x.1)).record a (r : ℝ≥0) ∈ T ∧ x ∈ Ar r)
                    rw [decodeRadial_encode ⟨hrx.2.2.1, hrx.2.2.2⟩, ← hσr]
                    exact propext (and_congr_left fun _ => hx)
                  · simp [A0, hxA]
                have hdiff1 : MeasurableSet[mr] ((S ∩ Ar r) \ A0) :=
                  hNull_mr _ ((hSm.inter (hmr_le _ hAr_mr)).diff (hmr_le _ hA0_mr))
                    (measure_mono_null (fun x ⟨h1, h2⟩ => by simp [h1, h2]) (ae_iff.1 hae))
                have hdiff2 : MeasurableSet[mr] (A0 \ (S ∩ Ar r)) :=
                  hNull_mr _ ((hmr_le _ hA0_mr).diff (hSm.inter (hmr_le _ hAr_mr)))
                    (measure_mono_null (fun x ⟨h1, h2⟩ => by simp [h1, h2]) (ae_iff.1 hae))
                have heq_set : S ∩ Ar r = (A0 \ (A0 \ (S ∩ Ar r))) ∪ ((S ∩ Ar r) \ A0) := by
                  ext x; by_cases h1 : x ∈ S ∩ Ar r <;> by_cases h2 : x ∈ A0 <;> simp [h1, h2]
                rw [heq_set]; exact (hA0_mr.diff hdiff2).union hdiff1
              | empty => simp [MeasurableSet.empty]
              | compl S _ ih => rw [show Sᶜ ∩ Ar r = Ar r \ (S ∩ Ar r) by ext x; tauto]; exact hAr_mr.diff ih
              | iUnion f _ ih => rw [iUnion_inter]; exact MeasurableSet.iUnion ih
            exact hS_in_mr S0 hS0_mk
          let Jr := mr ⊔ observed R
          have hJr_le : Jr ≤ inferInstance := sup_le hmr_le hRm.comap_le
          let gF : DiskPair → ℂ := (S0 ∩ Ar r).indicator fun y => cis (R y (diskRatTest p))
          have hgF_Jr : AEStronglyMeasurable[Jr] gF M := by
            have hRp_Jr : Measurable[Jr] fun y : DiskPair => cis (R y (diskRatTest p)) :=
              (Continuous.measurable (by unfold cis; fun_prop)).comp
                (((N25_2.measurable_eval (diskRatTest p)).comp (comap_measurable R)).mono le_sup_right le_rfl)
            exact (hRp_Jr.indicator (le_sup_left _ hS0_inter_mr)).stronglyMeasurable.aestronglyMeasurable
          have hY'_int : Integrable (fun y : DiskPair => cis (∑ i, u' i * coefficients v (a.harmonic q C) y.2 i)) M :=
            (integrable_const (1 : ℝ)).mono' hY'_m.aestronglyMeasurable (ae_of_all _ fun _ => by simp [cis])
          have hProd_int : Integrable (fun y : DiskPair => gF y * cis (∑ i, u' i * coefficients v (a.harmonic q C) y.2 i)) M :=
            (integrable_const (1 : ℝ)).mono' ((hgF_Jr.mono hJr_le).mul hY'_m.aestronglyMeasurable)
              (ae_of_all _ fun y => by dsimp only [gF]; by_cases hy : y ∈ S0 ∩ Ar r <;> simp [hy, cis])
          have hLHS1 : ∫ x in S0 ∩ Ar r,
              cis (∑ i, u' i * coefficients v (a.harmonic q C) x.2 i) * cis (R x (diskRatTest p)) ∂M =
              ∫ x, gF x * cis (∑ i, u' i * coefficients v (a.harmonic q C) x.2 i) ∂M := by
            rw [← integral_indicator (hmr_le _ hS0_inter_mr)]
            refine integral_congr_ae (ae_of_all _ fun x => ?_)
            dsimp only [gF]; by_cases hx : x ∈ S0 ∩ Ar r <;> simp [hx, mul_comm]
          rw [hLHS1, ← integral_condExp hJr_le,
            integral_congr_ae (condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hgF_Jr hProd_int hY'_int)]
          rw [← integral_const_mul, ← integral_indicator (hmr_le _ hS0_inter_mr)]
          refine integral_congr_ae ?_
          filter_upwards [hPT_rat r n v hv u', hEk_ae k, hσk_mk_ae] with x hpt hEkx hmkx
          by_cases hx : x ∈ S0 ∩ Ar r
          · have hσr : σk x.1 = (r : ℝ≥0) := hmkx.trans hx.2
            have hsupp : ∀ i : Fin n, tsupport (v i : ℂ → ℝ) ⊆ x.1.dom (r : ℝ≥0) := by
              rw [← hσr]; exact hEkx.mp hx.1.2
            rw [indicator_of_mem hx]; dsimp only [gF]; rw [indicator_of_mem hx, hpt hsupp, hu'_sq, mul_comm]
          · dsimp only [gF]; simp [hx]
        rw [setIntegral_indicator (readSigma_le _ _ _ (hEk_m k)),
          setIntegral_indicator (readSigma_le _ _ _ (hEk_m k)),
          ← setIntegral_congr_set hAr_union, ← setIntegral_congr_set hAr_union]
        have hiL : IntegrableOn (fun x : DiskPair =>
            cis (∑ i, u' i * coefficients v (a.harmonic q C) x.2 i) * cis (R x (diskRatTest p))) (⋃ r : ℚ≥0, S0 ∩ Ar r) M :=
          (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top M _)).mono'
            (hY'_m.mul hRp_m).aestronglyMeasurable.restrict (ae_of_all _ fun _ => by simp [cis])
        have hiR : IntegrableOn (fun x : DiskPair => cis (R x (diskRatTest p))) (⋃ r : ℚ≥0, S0 ∩ Ar r) M :=
          (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top M _)).mono'
            hRp_m.aestronglyMeasurable.restrict (ae_of_all _ fun _ => by simp [cis])
        have hmeas_r (r : ℚ≥0) : MeasurableSet (S0 ∩ Ar r) :=
          (readSigma_le _ _ _ hS0_mk).inter (measurable_fst (hσk_rs.1.measurable_mk (measurableSet_singleton _)))
        rw [integral_iUnion hmeas_r hAr_disj hiL, integral_iUnion hmeas_r hAr_disj hiR, ← tsum_mul_left]
        exact tsum_congr hAr_piece
      -- Pass `k → ∞` by dominated convergence!
      have hL_lim : Tendsto (fun k => ∫ x in B ∩ E_v, (Ek k).indicator (fun y =>
          cis (∑ i, u' i * coefficients v (a.harmonic q C) y.2 i) * cis (R y (diskRatTest p))) x ∂M)
          atTop (𝓝 (∫ x in B ∩ E_v,
            cis (∑ i, u' i * coefficients v (a.harmonic q C) x.2 i) * cis (R x (diskRatTest p)) ∂M)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun k => ((hY'_m.mul hRp_m).indicator (readSigma_le _ _ _ (hEk_m k))).aestronglyMeasurable.restrict)
          (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top M _))
          (fun k => ae_of_all _ fun x => by by_cases hx : x ∈ Ek k <;> simp [hx, cis]) ?_
        filter_upwards [ae_restrict_of_ae hreg, ae_restrict_of_ae hEv_ae, ae_restrict_of_ae (ae_all_iff.2 hEk_ae),
          ae_restrict_mem (hmσ_le _ (hB.inter hEv_m))] with x ⟨hv0, hl0, hWc0, -⟩ hEvx hEkx ⟨-, hxEv⟩
        have hev_all : ∀ᶠ k in atTop, ∀ i : Fin n, tsupport (v i : ℂ → ℝ) ⊆ x.1.dom (dyadicUpper σ k x.1) :=
          eventually_all.2 fun i => eventually_subset_dom_of_tendsto_ge hv0 hl0 hWc0
            (fun k => le_dyadicUpper σ k x.1) (tendsto_dyadicUpper σ x.1)
            (v i).hasCompactSupport.isCompact (hEvx.mp hxEv i)
        exact tendsto_const_nhds.congr' (hev_all.mono fun k hk => (indicator_of_mem ((hEkx k).mpr hk) _).symm)
      have hR_lim : Tendsto (fun k => charGaussian 0 (∑ i, u i ^ 2) *
          ∫ x in B ∩ E_v, (Ek k).indicator (fun y => cis (R y (diskRatTest p))) x ∂M)
          atTop (𝓝 (charGaussian 0 (∑ i, u i ^ 2) * ∫ x in B ∩ E_v, cis (R x (diskRatTest p)) ∂M)) := by
        refine tendsto_const_nhds.mul ?_
        refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun k => (hRp_m.indicator (readSigma_le _ _ _ (hEk_m k))).aestronglyMeasurable.restrict)
          (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top M _))
          (fun k => ae_of_all _ fun x => by by_cases hx : x ∈ Ek k <;> simp [hx, cis]) ?_
        filter_upwards [ae_restrict_of_ae hreg, ae_restrict_of_ae hEv_ae, ae_restrict_of_ae (ae_all_iff.2 hEk_ae),
          ae_restrict_mem (hmσ_le _ (hB.inter hEv_m))] with x ⟨hv0, hl0, hWc0, -⟩ hEvx hEkx ⟨-, hxEv⟩
        have hev_all : ∀ᶠ k in atTop, ∀ i : Fin n, tsupport (v i : ℂ → ℝ) ⊆ x.1.dom (dyadicUpper σ k x.1) :=
          eventually_all.2 fun i => eventually_subset_dom_of_tendsto_ge hv0 hl0 hWc0
            (fun k => le_dyadicUpper σ k x.1) (tendsto_dyadicUpper σ x.1)
            (v i).hasCompactSupport.isCompact (hEvx.mp hxEv i)
        exact tendsto_const_nhds.congr' (hev_all.mono fun k hk => (indicator_of_mem ((hEkx k).mpr hk) _).symm)
      exact tendsto_nhds_unique (hL_lim.congr hk_eq) hR_lim)
    filter_upwards [hPT_Ev, hEv_ae] with x hx hEvx hsupp
    exact hx (hEvx.mpr hsupp)
  refine ⟨inferInstance, hCoup, hLife, fun σ hσ => ⟨hPT σ hσ, hChar σ hσ⟩⟩

/-- **Complete Restart Invariance Theorem (`RestartInvarianceAll q b C`)**:
under `DiskSurvival q b C a J`, restarting at any `RecordStop τ` yields a regular conditional
distribution `K` satisfying `z.2.2.legal ∧ DiskSurvival q b C z.2.2 (K z)` for `J.map (record a τ)`-a.e. `z`. -/
theorem exists_restartInvariance {q b C : ℝ} (hq : 0 < q)
    {a : CircleWord} (ha : a.legal)
    {J : Measure DiskPair} (hJ : DiskSurvival q b C a J)
    {τ : Radial → ℝ≥0} (hτ : RecordStop (J.map Prod.fst) Radial.past τ)
    {rechartF : (InteractingSLE.Sec2.Assembly.PCode × ℝ≥0) × DiskField → DiskField}
    (hrechartM : Measurable rechartF)
    (hrechartEq : ∀ (r : Radial), Continuous r.W → ∀ (t : ℝ≥0) (h : DiskField),
      rechartF ((InteractingSLE.Sec2.Assembly.enc r.W, t), h) = r.rechart (a.strength q) (chi q) b t h) :
    RestartInvarianceProp q b C a J τ := by
  haveI : IsProbabilityMeasure J := hJ.1
  obtain ⟨K, hGiven⟩ := exists_restartKernel hq ha hJ hτ hrechartM hrechartEq
  refine ⟨K, hGiven, ?_⟩
  let μ := J.map (fun x => x.1.record a (τ x.1))
  -- 1. `z.2.2.legal` holds for `μ`-a.e. `z` via `atCut_legal_of_coincident` + `radial_same_gap_persist`!
  have hLegal_m : MeasurableSet {w : CircleWord | w.legal} := by
    -- A `CircleWord` is legal iff it is ordered (`measurableSet_circleOrdered`) and for every
    -- rational `x ∈ [0, fullTurn]`, prefix sum `> -2` and suffix sum `> -2`!
    -- Even cleaner: at each fixed length `N`, `a.gap i` takes at most `N` values, so the prefix/suffix
    -- condition holds for all `x ∈ [0, fullTurn]` iff it holds at `0`, `fullTurn`, and every `a.gap i`!
    have hfin_check : ∀ w : CircleWord, w.legal ↔ w.ordered ∧
        (∀ x : ℚ, (x : ℝ) ∈ Icc (0 : ℝ) fullTurn →
          (-2 : ℝ) < (∑ i : w.Idx, if w.gap i ≤ (x : ℝ) then w.ρ i else 0) ∧
          (-2 : ℝ) < (∑ i : w.Idx, if (x : ℝ) ≤ w.gap i then w.ρ i else 0)) ∧
        (∀ i : w.Idx,
          (-2 : ℝ) < (∑ j : w.Idx, if w.gap j ≤ w.gap i then w.ρ j else 0) ∧
          (-2 : ℝ) < (∑ j : w.Idx, if w.gap i ≤ w.gap j then w.ρ j else 0)) := by
      intro w
      constructor
      · intro h; exact ⟨h.1, fun x hx => h.2 x hx, fun i => h.2 (w.gap i) (h.1.2 i)⟩
      · rintro ⟨hord, hrat, hgap⟩
        refine ⟨hord, fun x hx => ⟨?_, ?_⟩⟩
        · by_cases hne : ∃ i : w.Idx, w.gap i ≤ x
          · let S := Finset.univ.filter fun i : w.Idx => w.gap i ≤ x
            have hSne : S.Nonempty := by obtain ⟨i, hi⟩ := hne; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
            obtain ⟨j, hjS, hjmax⟩ := Finset.exists_mem_eq_sup' hSne w.gap
            have hiff : ∀ i : w.Idx, w.gap i ≤ x ↔ w.gap i ≤ w.gap j := fun i =>
              ⟨fun hi => hjmax ▸ Finset.le_sup' w.gap (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩),
               fun hi => hi.trans (Finset.mem_filter.1 hjS).2⟩
            simp_rw [hiff]; exact (hgap j).1
          · push_neg at hne
            have hz : (∑ i : w.Idx, if w.gap i ≤ x then w.ρ i else 0) = 0 :=
              Finset.sum_eq_zero fun i _ => if_neg (not_le.2 (hne i))
            rw [hz]; norm_num
        · by_cases hne : ∃ i : w.Idx, x ≤ w.gap i
          · let S := Finset.univ.filter fun i : w.Idx => x ≤ w.gap i
            have hSne : S.Nonempty := by obtain ⟨i, hi⟩ := hne; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
            obtain ⟨j, hjS, hjmin⟩ := Finset.exists_mem_eq_inf' hSne w.gap
            have hiff : ∀ i : w.Idx, x ≤ w.gap i ↔ w.gap j ≤ w.gap i := fun i =>
              ⟨fun hi => hjmin ▸ Finset.inf'_le w.gap (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩),
               fun hi => (Finset.mem_filter.1 hjS).2.trans hi⟩
            simp_rw [hiff]; exact (hgap j).2
          · push_neg at hne
            have hz : (∑ i : w.Idx, if x ≤ w.gap i then w.ρ i else 0) = 0 :=
              Finset.sum_eq_zero fun i _ => if_neg (not_le.2 (hne i))
            rw [hz]; norm_num
    -- Measurable on each fixed length `N` via `measurable_word_of_fixedLength` (indicator = `Bool`)!
    have hm_ind : Measurable (fun w : CircleWord => decide w.legal) := by
      refine measurable_word_of_fixedLength fun N => ?_
      have hset : {u : ParamWord N | (paramWord N u).legal} =
          (paramWord N) ⁻¹' {w | w.ordered} ∩
          ⋂ i : Fin N,
            ({u : ParamWord N | (-2 : ℝ) < ∑ j : Fin N, if (paramWord N u).gap ⟨j.1, by simp [j.2]⟩ ≤ (paramWord N u).gap ⟨i.1, by simp [i.2]⟩ then (u.2 j).2.1 else 0} ∩
             {u : ParamWord N | (-2 : ℝ) < ∑ j : Fin N, if (paramWord N u).gap ⟨i.1, by simp [i.2]⟩ ≤ (paramWord N u).gap ⟨j.1, by simp [j.2]⟩ then (u.2 j).2.1 else 0}) := by
        ext u; simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_iInter]
        constructor
        · intro h
          refine ⟨h.1, fun i => ⟨?_, ?_⟩⟩
          · simpa [paramWord, CircleWord.ρ] using (h.2 _ (h.1.2 ⟨i.1, by simp [i.2]⟩)).1
          · simpa [paramWord, CircleWord.ρ] using (h.2 _ (h.1.2 ⟨i.1, by simp [i.2]⟩)).2
        · rintro ⟨hord, hall⟩
          rw [hfin_check]
          refine ⟨hord, fun x hx => ⟨?_, ?_⟩, fun i => ?_⟩
          · by_cases hne : ∃ j : (paramWord N u).Idx, (paramWord N u).gap j ≤ (x : ℝ)
            · let S := Finset.univ.filter fun j : (paramWord N u).Idx => (paramWord N u).gap j ≤ (x : ℝ)
              have hSne : S.Nonempty := by obtain ⟨j, hj⟩ := hne; exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
              obtain ⟨k, hkS, hkmax⟩ := Finset.exists_mem_eq_sup' hSne (paramWord N u).gap
              have hiff : ∀ j : (paramWord N u).Idx, (paramWord N u).gap j ≤ (x : ℝ) ↔ (paramWord N u).gap j ≤ (paramWord N u).gap k := fun j =>
                ⟨fun hj => hkmax ▸ Finset.le_sup' (paramWord N u).gap (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩),
                 fun hj => hj.trans (Finset.mem_filter.1 hkS).2⟩
              simp_rw [hiff]
              simpa [paramWord, CircleWord.ρ] using (hall ⟨k.1, by simpa using k.2⟩).1
            · push_neg at hne; rw [Finset.sum_eq_zero fun j _ => if_neg (not_le.2 (hne j))]; norm_num
          · by_cases hne : ∃ j : (paramWord N u).Idx, (x : ℝ) ≤ (paramWord N u).gap j
            · let S := Finset.univ.filter fun j : (paramWord N u).Idx => (x : ℝ) ≤ (paramWord N u).gap j
              have hSne : S.Nonempty := by obtain ⟨j, hj⟩ := hne; exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
              obtain ⟨k, hkS, hkmin⟩ := Finset.exists_mem_eq_inf' hSne (paramWord N u).gap
              have hiff : ∀ j : (paramWord N u).Idx, (x : ℝ) ≤ (paramWord N u).gap j ↔ (paramWord N u).gap k ≤ (paramWord N u).gap j := fun j =>
                ⟨fun hj => hkmin ▸ Finset.inf'_le (paramWord N u).gap (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩),
                 fun hj => (Finset.mem_filter.1 hkS).2.trans hj⟩
              simp_rw [hiff]
              simpa [paramWord, CircleWord.ρ] using (hall ⟨k.1, by simpa using k.2⟩).2
            · push_neg at hne; rw [Finset.sum_eq_zero fun j _ => if_neg (not_le.2 (hne j))]; norm_num
          · simpa [paramWord, CircleWord.ρ] using hall ⟨i.1, by simpa using i.2⟩
      have hgap_m (j : Fin N) : Measurable (fun u : ParamWord N => (paramWord N u).gap ⟨j.1, by simp [j.2]⟩) := by
        have h1 : (fun u : ParamWord N => (paramWord N u).gap ⟨j.1, by simp [j.2]⟩) =
            fun u => (u.2 j).1 + 2 * π * ((u.2 j).2.2 : ℝ) - u.1 := funext fun u => by
          simp [paramWord, CircleWord.gap, CircleWord.offset, CircleWord.v, CircleWord.turns]
        rw [h1]
        have huj : Measurable fun u : ParamWord N => u.2 j := (measurable_pi_apply j).comp measurable_snd
        exact ((measurable_fst.comp huj).add (measurable_const.mul (measurable_from_top.comp (measurable_snd.comp (measurable_snd.comp huj))))).sub measurable_fst
      have hset_m : MeasurableSet {u : ParamWord N | (paramWord N u).legal} := by
        rw [hset]
        refine (measurable_paramWord N IGBlueprint.Lib.N21_2.measurableSet_circleOrdered).inter
          (MeasurableSet.iInter fun i => (measurableSet_lt measurable_const (Finset.measurable_sum _ fun j _ =>
            Measurable.ite (measurableSet_le (hgap_m j) (hgap_m i))
              (measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd))) measurable_const)).inter
          (measurableSet_lt measurable_const (Finset.measurable_sum _ fun j _ =>
            Measurable.ite (measurableSet_le (hgap_m i) (hgap_m j))
              (measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd))) measurable_const)))
      exact measurable_to_countable' fun b => by
        cases b
        · simpa [Function.comp_def] using hset_m.compl
        · simpa [Function.comp_def] using hset_m
    have heq : {w : CircleWord | w.legal} = (fun w : CircleWord => decide w.legal) ⁻¹' {true} := by
      ext w; simp
    rw [heq]; exact hm_ind (measurableSet_singleton true)
  have hLegal_ae : ∀ᵐ z ∂μ, z.2.2.legal := by
    obtain ⟨e, F, X', B, hSDE, hXm, hlaw⟩ := Classical.epsilon_spec ((n21_1 q b C hq).1 a ha.1).2.1.exists
    -- Both `ordered` (weak inequalities) and `coincident gaps persist` (equalities) are CLOSED conditions
    -- in `t : ℝ≥0`, so for continuous `r ∈ Cont` they hold for ALL `t : ℝ≥0` iff they hold for ALL `t : ℚ≥0`!
    let GoodRad : Set Radial :=
      IGBlueprint.Lib.RadTransfer.Cont ∩
      ⋂ (t : ℚ≥0),
        {r : Radial | (r.atCut a (t : ℝ≥0)).ordered ∧
          ∀ i j : a.Idx, a.gap i = a.gap j → r.gap a i (t : ℝ≥0) = r.gap a j (t : ℝ≥0)}
    have hGoodRad_m : MeasurableSet GoodRad := by
      refine IGBlueprint.Lib.RadTransfer.measurableSet_cont.inter (MeasurableSet.iInter fun t => ?_)
      have hord_m : MeasurableSet {r : Radial | (r.atCut a (t : ℝ≥0)).ordered} := by
        -- On `Cont`, `(decodeRadial (encodeRadial r)).atCut a t = r.atCut a t`; use `r.W t` and `r.V i t` directly!
        have hgap_m (i : a.Idx) : Measurable (fun r : Radial => r.gap a i (t : ℝ≥0)) :=
          (((measurable_pi_apply (t : ℝ≥0)).comp ((measurable_pi_apply i.val).comp N20_1Z.measurable_V)).add_const _).sub
            ((measurable_pi_apply (t : ℝ≥0)).comp N20_1T.measurable_W)
        have heq_ord : {r : Radial | (r.atCut a (t : ℝ≥0)).ordered} =
            (⋂ (i : a.Idx) (j : a.Idx) (_ : i.val ≤ j.val), {r : Radial | r.gap a i (t : ℝ≥0) ≤ r.gap a j (t : ℝ≥0)}) ∩
            (⋂ (i : a.Idx), {r : Radial | 0 ≤ r.gap a i (t : ℝ≥0) ∧ r.gap a i (t : ℝ≥0) ≤ fullTurn}) := by
          ext r; simp only [CircleWord.ordered, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_Icc]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨fun i j hij => ?_, fun i => ?_⟩
            · simpa [cutLabel_gap] using h1 (i := cutLabel r a t i) (j := cutLabel r a t j) hij
            · simpa [cutLabel_gap] using h2 (cutLabel r a t i)
          · rintro ⟨h1, h2⟩
            refine ⟨fun {i j} hij => ?_, fun i => ?_⟩
            · let i' : a.Idx := ⟨i.val, by simpa [Radial.atCut] using i.isLt⟩
              let j' : a.Idx := ⟨j.val, by simpa [Radial.atCut] using j.isLt⟩
              simpa [cutLabel_gap, cutLabel, i', j'] using h1 i' j' hij
            · let i' : a.Idx := ⟨i.val, by simpa [Radial.atCut] using i.isLt⟩
              simpa [cutLabel_gap, cutLabel, i'] using h2 i'
        rw [heq_ord]
        exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
            measurableSet_le (hgap_m i) (hgap_m j)).inter
          (MeasurableSet.iInter fun i =>
            (measurableSet_le measurable_const (hgap_m i)).inter (measurableSet_le (hgap_m i) measurable_const))
      have hgap_m (i : a.Idx) : Measurable (fun r : Radial => r.gap a i (t : ℝ≥0)) :=
        (((measurable_pi_apply (t : ℝ≥0)).comp ((measurable_pi_apply i.val).comp N20_1Z.measurable_V)).add_const _).sub
          ((measurable_pi_apply (t : ℝ≥0)).comp N20_1T.measurable_W)
      have hco_m : MeasurableSet {r : Radial | ∀ i j : a.Idx, a.gap i = a.gap j → r.gap a i (t : ℝ≥0) = r.gap a j (t : ℝ≥0)} := by
        have heq : {r : Radial | ∀ i j : a.Idx, a.gap i = a.gap j → r.gap a i (t : ℝ≥0) = r.gap a j (t : ℝ≥0)} =
            ⋂ (i : a.Idx) (j : a.Idx) (_ : a.gap i = a.gap j), {r : Radial | r.gap a i (t : ℝ≥0) = r.gap a j (t : ℝ≥0)} := by
          ext r; simp
        rw [heq]
        exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
          measurableSet_eq_fun (hgap_m i) (hgap_m j)
      exact hord_m.inter hco_m
    have hsol_J : ∀ᵐ x ∂J, (x.1.atCut a (τ x.1)).legal := by
      have h1 : ∀ᵐ r ∂radial q (b / Real.sqrt q) a, r ∈ GoodRad := by
        rw [← hlaw, ae_map_iff hXm hGoodRad_m]
        filter_upwards [hSDE.2.2.2.2] with ω hs
        have hlife : (X' ω).life = ⊤ := life_eq_top_of_solves_legal ha hs
        refine ⟨⟨hs.1.1, hs.1.2.1⟩, mem_iInter.2 fun t => ⟨(hs.2 (t : ℝ≥0) (by simp [hlife])).1,
          fun i j hij => radial_same_gap_persist hs hij (t : ℝ≥0) (by simp [hlife])⟩⟩
      have h2 := ae_of_ae_map measurable_fst.aemeasurable (hJ.2.1.1.symm ▸ h1)
      filter_upwards [h2] with x ⟨⟨hWc, hVc⟩, hQ⟩
      have hQt : ∀ t : ℚ≥0, (x.1.atCut a (t : ℝ≥0)).ordered ∧
          ∀ i j : a.Idx, a.gap i = a.gap j → x.1.gap a i (t : ℝ≥0) = x.1.gap a j (t : ℝ≥0) :=
        fun t => mem_iInter.1 hQ t
      -- Approximate `t := τ x.1` by a sequence of rationals `qn : ℚ≥0` with `(qn : ℝ≥0) → τ x.1`!
      have hseq : ∃ qn : ℕ → ℚ≥0, Tendsto (fun n => (qn n : ℝ≥0)) atTop (𝓝 (τ x.1)) := by
        have hq (n : ℕ) : ∃ q' : ℚ≥0, (τ x.1 : ℝ) ≤ (q' : ℝ) ∧ (q' : ℝ) < (τ x.1 : ℝ) + 1 / ((n : ℝ) + 1) := by
          obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show (τ x.1 : ℝ) < (τ x.1 : ℝ) + 1 / ((n : ℝ) + 1) by positivity)
          exact ⟨⟨r, by exact_mod_cast ((τ x.1).2.trans hr1.le)⟩, hr1.le, hr2⟩
        choose qn hqn1 hqn2 using hq
        refine ⟨qn, NNReal.tendsto_coe.1 ?_⟩
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat) hqn1 (fun n => (hqn2 n).le)
      obtain ⟨qn, hqn⟩ := hseq
      have hgap_cont (i : a.Idx) : Continuous (x.1.gap a i) := ((hVc i.val).add continuous_const).sub hWc
      have hord_τ : (x.1.atCut a (τ x.1)).ordered := by
        refine ⟨fun {i j} hij => ?_, fun i => ?_⟩
        · let i' : a.Idx := ⟨i.val, by simpa [Radial.atCut] using i.isLt⟩
          let j' : a.Idx := ⟨j.val, by simpa [Radial.atCut] using j.isLt⟩
          have hlim_i := ((hgap_cont i').tendsto (τ x.1)).comp hqn
          have hlim_j := ((hgap_cont j').tendsto (τ x.1)).comp hqn
          have hle_n : ∀ n, x.1.gap a i' (qn n : ℝ≥0) ≤ x.1.gap a j' (qn n : ℝ≥0) := fun n => by
            simpa [cutLabel_gap] using (hQt (qn n)).1.1 (i := cutLabel x.1 a (qn n) i') (j := cutLabel x.1 a (qn n) j') hij
          simpa [cutLabel_gap, cutLabel, i', j'] using le_of_tendsto_of_tendsto hlim_i hlim_j (Eventually.of_forall hle_n)
        · let i' : a.Idx := ⟨i.val, by simpa [Radial.atCut] using i.isLt⟩
          have hlim_i := ((hgap_cont i').tendsto (τ x.1)).comp hqn
          have h1 : ∀ n, 0 ≤ x.1.gap a i' (qn n : ℝ≥0) := fun n => by
            simpa [cutLabel_gap] using ((hQt (qn n)).1.2 (cutLabel x.1 a (qn n) i')).1
          have h2' : ∀ n, x.1.gap a i' (qn n : ℝ≥0) ≤ fullTurn := fun n => by
            simpa [cutLabel_gap] using ((hQt (qn n)).1.2 (cutLabel x.1 a (qn n) i')).2
          exact ⟨by simpa [cutLabel_gap, cutLabel, i'] using ge_of_tendsto hlim_i (Eventually.of_forall h1),
                 by simpa [cutLabel_gap, cutLabel, i'] using le_of_tendsto hlim_i (Eventually.of_forall h2')⟩
      have hco_τ : ∀ i j : a.Idx, a.gap i = a.gap j → x.1.gap a i (τ x.1) = x.1.gap a j (τ x.1) := fun i j hij =>
        tendsto_nhds_unique (((hgap_cont i).tendsto (τ x.1)).comp hqn)
          ((((hgap_cont j).tendsto (τ x.1)).comp hqn).congr fun n => ((hQt (qn n)).2 i j hij).symm)
      exact atCut_legal_of_coincident ha hord_τ hco_τ
    exact (ae_map_iff hGiven.1 (hLegal_m.preimage measurable_snd.snd)).2 hsol_J
  -- 2. First marginal `(K z).map Prod.fst = radial q (b / √q) z.2.2` from `radialMarkov_given_all`,
  --    passing through `StandardBorelSpace RadialCode` via `encodeRadial` and `decodeRadial`!
  have hFst_ae : ∀ᵐ z ∂μ, (K z).map Prod.fst = radial q (b / Real.sqrt q) z.2.2 := by
    have hMk := radialMarkov_given_all (μ := b / Real.sqrt q) hq ha.1 τ (hJ.2.1.1 ▸ hτ)
    have hfull : ∀ᵐ r ∂radial q (b / Real.sqrt q) a, (τ r : ℝ≥0∞) < r.life :=
      (ae_life_eq_top_of_legal (μ := b / Real.sqrt q) hq ha).mono fun r hr => by simp [hr]
    rw [Measure.restrict_eq_self_of_ae_mem hfull, ← hJ.2.1.1] at hMk
    have hgiven_map_fiber : ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
        {F : DiskPair → RMk.Rec} {G : DiskPair → α} {K0 : RMk.Rec → Measure α}
        (hG : Given J F G K0) {f : α → β} (hf : Measurable f),
        Given J F (f ∘ G) (fun z => (K0 z).map f) := fun hG hf =>
      ⟨hG.1, hf.comp_aemeasurable hG.2.1, (Measure.measurable_map f hf).comp_aemeasurable hG.2.2.1,
        hG.2.2.2.1.mono fun z hz => by haveI := hz; exact inferInstance,
        fun A B hA hB => by
          have h1 := hG.2.2.2.2 hA (hf hB)
          simpa only [Measure.map_apply hf hB, preimage_comp] using h1⟩
    have hG1 : Given J (fun x => x.1.record a (τ x.1)) (fun x => x.1.rest (τ x.1)) (fun z => (K z).map Prod.fst) :=
      hgiven_map_fiber hGiven measurable_fst
    obtain ⟨κ2_raw, hκ2_raw, hκ2_raw_eq, -⟩ := N1_1.map_pair_eq_compProd hMk
    letI := hκ2_raw
    have hG2_raw : Given J (fun x => x.1.record a (τ x.1)) (fun x => x.1.rest (τ x.1)) κ2_raw :=
      IGBlueprint.Lib.N21_2.given_pullback measurable_fst.aemeasurable κ2_raw
        (IGBlueprint.Lib.N20_0.given_kernel_congr hMk hκ2_raw_eq.symm)
    have hμ_map : (J.map Prod.fst).map (fun r => r.record a (τ r)) = μ :=
      AEMeasurable.map_map_of_aemeasurable (hJ.2.1.1.symm ▸ (hMk.1)) measurable_fst.aemeasurable
    have hκ2_raw_ae : ∀ᵐ z ∂μ, κ2_raw z = radial q (b / Real.sqrt q) z.2.2 := hμ_map ▸ hκ2_raw_eq
    have hG1c : Given J (fun x => x.1.record a (τ x.1)) (fun x => encodeRadial (x.1.rest (τ x.1)))
        (fun z => ((K z).map Prod.fst).map encodeRadial) :=
      hgiven_map_fiber hG1 measurable_encodeRadial
    have hG2c : Given J (fun x => x.1.record a (τ x.1)) (fun x => encodeRadial (x.1.rest (τ x.1)))
        (fun z => (κ2_raw z).map encodeRadial) :=
      hgiven_map_fiber hG2_raw measurable_encodeRadial
    obtain ⟨κ1c, hκ1c, hκ1c_eq, hcomp1c⟩ := N1_1.map_pair_eq_compProd hG1c
    obtain ⟨κ2c, hκ2c, hκ2c_eq, hcomp2c⟩ := N1_1.map_pair_eq_compProd hG2c
    letI := hκ1c
    letI := hκ2c
    have hcode_eq : ∀ᵐ z ∂μ, ((K z).map Prod.fst).map encodeRadial = (radial q (b / Real.sqrt q) z.2.2).map encodeRadial := by
      have hkeq : κ1c =ᵐ[μ] κ2c := Kernel.ae_eq_of_compProd_eq (hcomp1c.symm.trans hcomp2c)
      filter_upwards [hκ1c_eq, hκ2c_eq, hκ2_raw_ae, hkeq] with z h1 h2 hraw h3
      rw [← h1, h3, h2, hraw]
    have hK_cont : ∀ᵐ z ∂μ, ∀ᵐ y ∂K z, y.1 ∈ IGBlueprint.Lib.RadTransfer.Cont := by
      have hJ_cont : ∀ᵐ x ∂J, x.1 ∈ IGBlueprint.Lib.RadTransfer.Cont := by
        obtain ⟨e, F, X', B, hSDE, hXm, hlaw⟩ := Classical.epsilon_spec ((n21_1 q b C hq).1 a ha.1).2.1.exists
        have h1 : ∀ᵐ r ∂radial q (b / Real.sqrt q) a, r ∈ IGBlueprint.Lib.RadTransfer.Cont := by
          rw [← hlaw, ae_map_iff hXm IGBlueprint.Lib.RadTransfer.measurableSet_cont]
          filter_upwards [hSDE.2.2.2.2] with ω hs; exact ⟨hs.1.1, hs.1.2.1⟩
        exact ae_of_ae_map measurable_fst.aemeasurable (hJ.2.1.1.symm ▸ h1)
      have hzero : ∫⁻ z, K z {y : DiskPair | y.1 ∉ IGBlueprint.Lib.RadTransfer.Cont} ∂μ = 0 := by
        have hrect := hGiven.2.2.2.2 MeasurableSet.univ (measurable_fst IGBlueprint.Lib.RadTransfer.measurableSet_cont.compl)
        rw [setLIntegral_univ] at hrect
        rw [← hrect]
        have hsub : (fun x => x.1.record a (τ x.1)) ⁻¹' univ ∩ restartPair a q b τ ⁻¹' (Prod.fst ⁻¹' IGBlueprint.Lib.RadTransfer.Contᶜ) ⊆
            {x : DiskPair | x.1 ∉ IGBlueprint.Lib.RadTransfer.Cont} := fun x hx hxc =>
          hx.2 ⟨hxc.1.comp (continuous_const.add continuous_id), fun i => (hxc.2 i).comp (continuous_const.add continuous_id)⟩
        exact measure_mono_null hsub (ae_iff.1 hJ_cont)
      have hmeas_eval : AEMeasurable (fun z => K z {y : DiskPair | y.1 ∉ IGBlueprint.Lib.RadTransfer.Cont}) μ :=
        (Measure.measurable_coe (measurable_fst IGBlueprint.Lib.RadTransfer.measurableSet_cont.compl)).comp_aemeasurable hGiven.2.2.1
      exact ((lintegral_eq_zero_iff' hmeas_eval).1 hzero).mono fun z hz => by
        rw [ae_iff]; exact hz
    filter_upwards [hcode_eq, hK_cont, hLegal_ae] with z hzcode hzK hzL
    have hdec_lhs : (((K z).map Prod.fst).map encodeRadial).map decodeRadial = (K z).map Prod.fst := by
      rw [Measure.map_map measurable_decodeRadial measurable_encodeRadial]
      have h1 : (decodeRadial ∘ encodeRadial) =ᵐ[(K z).map Prod.fst] id :=
        ((ae_map_iff measurable_fst.aemeasurable IGBlueprint.Lib.RadTransfer.measurableSet_cont).2 hzK).mono
          fun r hr => decodeRadial_encode hr
      exact (Measure.map_congr h1).trans Measure.map_id
    have hdec_rhs : ((radial q (b / Real.sqrt q) z.2.2).map encodeRadial).map decodeRadial = radial q (b / Real.sqrt q) z.2.2 := by
      obtain ⟨e, F, X', B', hSDE, hXm, hlaw⟩ := Classical.epsilon_spec ((n21_1 q b C hq).1 z.2.2 hzL.1).2.1.exists
      have hrc : ∀ᵐ r ∂radial q (b / Real.sqrt q) z.2.2, r ∈ IGBlueprint.Lib.RadTransfer.Cont := by
        rw [← hlaw, ae_map_iff hXm IGBlueprint.Lib.RadTransfer.measurableSet_cont]
        filter_upwards [hSDE.2.2.2.2] with ω hs; exact ⟨hs.1.1, hs.1.2.1⟩
      rw [Measure.map_map measurable_decodeRadial measurable_encodeRadial]
      exact (Measure.map_congr (hrc.mono fun r hr => decodeRadial_encode hr)).trans Measure.map_id
    rw [← hdec_lhs, hzcode, hdec_rhs]
  -- 3. `∀ᵐ z ∂μ`, `∀ᵐ y ∂K z`, `y.1.life = ⊤` follows from `hLegal_ae` + `hFst_ae` + `ae_life_eq_top_of_legal`!
  have hLife_ae : ∀ᵐ z ∂μ, ∀ᵐ y ∂K z, y.1.life = ⊤ := by
    filter_upwards [hLegal_ae, hFst_ae] with z hzL hzF
    have h1 := ae_life_eq_top_of_legal (μ := b / Real.sqrt q) hq hzL
    rw [← hzF] at h1
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  -- 4. Countable-rational-times char function at every `r : ℚ≥0` and every `φ : DiskTest`,
  --    plus `r = 0` for the second marginal `(K z).map Prod.snd = gffLaw dWin (z.2.2.harmonic q C)`,
  --    via countable compactly-supported dense tests `denseTest`, `exists_diskRechartTestCode_both`,
  --    `N4_6TestCode.exists_supported_test_code`, `survivorMean_rechart_sew`, `N1_1.map_pair_eq_compProd`,
  --    Dynkin π-λ extension, and `diskField_map_eq_of_char`!
  have hSnd_and_Rat : ∀ᵐ z ∂μ,
      (K z).map Prod.snd = gffLaw dWin (z.2.2.harmonic q C) ∧
      (∀ r : ℚ≥0,
        ProjectionTest (K z) (readSigma (K z) (fun u : DiskPair => u.1.record z.2.2 (r : ℝ≥0)))
          Prod.snd (z.2.2.harmonic q C) (fun y => y.1.dom (r : ℝ≥0))) ∧
      ∀ (r : ℚ≥0) (φ : DiskTest), ∀ᵐ y ∂K z, tsupport (φ : ℂ → ℝ) ⊆ y.1.dom (r : ℝ≥0) →
        condExp (readSigma (K z) (fun u : DiskPair => u.1.record z.2.2 (r : ℝ≥0))) (K z) (fun u => cis (u.2 φ)) y =
          charGaussian (against (y.1.survivorMean z.2.2 q b C (r : ℝ≥0)) φ) (greenCov (y.1.dom (r : ℝ≥0)) φ φ) := by
    obtain ⟨κ, hκ, hκK, hcomp⟩ := N1_1.map_pair_eq_compProd hGiven
    letI := hκ
    -- Countable family of rational-ball compacts `K_S ⊆ D` and countable dense smooth tests inside each `𝓓^{⊤}_{K_S}`:
    let ratU (S : Finset ((ℚ × ℚ) × ℚ)) : Set ℂ :=
      ⋃ p ∈ S, Metric.ball ((p.1.1 : ℝ) + (p.1.2 : ℝ) * I) (p.2 : ℝ)
    let RatBox := {S : Finset ((ℚ × ℚ) × ℚ) // closure (ratU S) ⊆ D}
    haveI : Countable RatBox := Subtype.countable
    haveI : Nonempty RatBox := ⟨⟨∅, by simp [ratU]⟩⟩
    let boxK (sb : RatBox) : TopologicalSpace.Compacts ℂ :=
      ⟨closure (ratU sb.1),
        (sb.1.isCompact_biUnion fun _ _ => isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
          (closure_minimal (iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall)
            (sb.1.isCompact_biUnion fun _ _ => isCompact_closedBall _ _).isClosed)⟩
    have hboxK_sub (sb : RatBox) : (boxK sb : Set ℂ) ⊆ (dWin : Set ℂ) := by
      simpa [dWin, win, isOpen_ball.interior_eq] using sb.2
    let denseTest (sb : RatBox) (m : ℕ) : DiskTest :=
      letI : PolishSpace 𝓓^{⊤}_{boxK sb}(ℂ, ℝ) := inferInstance
      TestFunction.ofSupportedInCLM ℝ (hboxK_sub sb) (TopologicalSpace.denseSeq 𝓓^{⊤}_{boxK sb}(ℂ, ℝ) m)
    have hdense_supp (sb : RatBox) (m : ℕ) : tsupport (denseTest sb m : ℂ → ℝ) ⊆ (boxK sb : Set ℂ) := by
      letI : PolishSpace 𝓓^{⊤}_{boxK sb}(ℂ, ℝ) := inferInstance
      exact (TopologicalSpace.denseSeq 𝓓^{⊤}_{boxK sb}(ℂ, ℝ) m).tsupport_subset
    -- Continuity of `greenCov U f f` on `𝓓^{⊤}_{K}` for any open `U ⊆ D` with `K ⊆ U` (via `gffLaw ⟨U, hU⟩ 0`)!
    have htendsto_greenCov_box : ∀ {U : Set ℂ} (hU : IsOpen U) (hUD : U ⊆ D)
        (sb : RatBox) (hKU : (boxK sb : Set ℂ) ⊆ U)
        {f : 𝓓^{⊤}_{boxK sb}(ℂ, ℝ)} {fn : ℕ → 𝓓^{⊤}_{boxK sb}(ℂ, ℝ)},
        Tendsto fn atTop (𝓝 f) →
        Tendsto (fun n => greenCov U (TestFunction.ofSupportedInCLM ℝ (hboxK_sub sb) (fn n))
            (TestFunction.ofSupportedInCLM ℝ (hboxK_sub sb) (fn n)))
          atTop (𝓝 (greenCov U (TestFunction.ofSupportedInCLM ℝ (hboxK_sub sb) f)
            (TestFunction.ofSupportedInCLM ℝ (hboxK_sub sb) f))) := by
      intro U hU hUD sb hKU f fn hfn
      let W : Window := ⟨U, hU⟩
      have hW_adm : ZBAdmissible W :=
        LQGMetric.zbAdmissible_of_isBounded (U := W) (Metric.isBounded_ball.subset hUD)
      let ν := gffLaw W (fun _ => (0 : ℝ))
      haveI : IsProbabilityMeasure ν := N25_2.isProbabilityMeasure_gffLaw hW_adm locallyIntegrableOn_zero
      let inclW : 𝓓^{⊤}_{boxK sb}(ℂ, ℝ) →L[ℝ] Test W := TestFunction.ofSupportedInCLM ℝ hKU
      have hcf (g : 𝓓^{⊤}_{boxK sb}(ℂ, ℝ)) :
          (∫ h : Fld W, cexp (I * (h (inclW g) : ℂ)) ∂ν) =
          ((Real.exp (-(greenCov U (TestFunction.ofSupportedInCLM ℝ (hboxK_sub sb) g)
              (TestFunction.ofSupportedInCLM ℝ (hboxK_sub sb) g)) / 2) : ℝ) : ℂ) := by
        have hZ := N25_2.isZeroBoundaryGFF_gffLaw hW_adm locallyIntegrableOn_zero
        have hgauss := hZ.process.gaussian.hasGaussianLaw_eval (inclW g)
        have hcf0 := hgauss.charFun_map_real 1
        have h0 : regular W (fun _ => (0 : ℝ)) (inclW g) = 0 := by
          rw [N25_2.regular_apply locallyIntegrableOn_zero]; simp
        have hX_eq : (fun h : Fld W => (h - regular W (fun _ => (0 : ℝ))) (inclW g)) = fun h => h (inclW g) :=
          funext fun h => by simp [ContinuousLinearMap.sub_apply, h0]
        rw [charFun_apply_real, integral_map (hZ.process.measurable (inclW g)).aemeasurable
          (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable,
          hZ.process.centered (inclW g), ← covariance_self (hZ.process.measurable (inclW g)).aemeasurable,
          hZ.process.covariance_eq (inclW g) (inclW g)] at hcf0
        have hcov_eq : greenCov U (TestFunction.ofSupportedInCLM ℝ (hboxK_sub sb) g)
            (TestFunction.ofSupportedInCLM ℝ (hboxK_sub sb) g) = zeroGFFTestCov W (inclW g) (inclW g) := rfl
        rw [hcov_eq, show (∫ h : Fld W, cexp (I * (h (inclW g) : ℂ)) ∂ν) =
            ∫ h : Fld W, cexp (1 * ((h - regular W (fun _ => (0 : ℝ))) (inclW g) : ℂ) * I) ∂ν from
          integral_congr_ae (ae_of_all _ fun h => by
            rw [congrFun hX_eq h]; congr 1; ring)]
        rw [hcf0, Complex.ofReal_exp]
        congr 1; push_cast; ring
      have hlim : Tendsto (fun n => ∫ h : Fld W, cexp (I * (h (inclW (fn n)) : ℂ)) ∂ν) atTop
          (𝓝 (∫ h : Fld W, cexp (I * (h (inclW f) : ℂ)) ∂ν)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun n => (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
            (measurable_distOn_apply (inclW (fn n)))))).aestronglyMeasurable)
          (integrable_const _) (fun _ => ae_of_all _ fun _ => by rw [IGBlueprint.Lib.N2_2Mix.norm_cexp_I_mul])
          (ae_of_all _ fun h => ((tendsto_const_nhds (x := I)).mul ((Complex.continuous_ofReal.tendsto _).comp
            (((h.continuous.comp inclW.continuous).tendsto f).comp hfn))).cexp)
      simp_rw [hcf] at hlim
      have hre := (Complex.continuous_re.tendsto _).comp hlim
      simp only [Function.comp_def, Complex.ofReal_re] at hre
      have ht := ((Real.continuousAt_log (Real.exp_ne_zero _)).tendsto).comp hre
      simp only [Function.comp_def, Real.log_exp] at ht
      convert ht.const_mul (-2) using 1 <;> ring
    -- Use the countable generating π-system on the standard Borel code space `FullRecCode := ℝ≥0 × RadialCode × CircleWord`!
    letI : SecondCountableTopology (ℝ≥0 × RadialCode) := inferInstance
    let B1 := TopologicalSpace.countableBasis (ℝ≥0 × RadialCode)
    let I_pi := {U // U ∈ B1} × Σ N : ℕ, {V // V ∈ TopologicalSpace.countableBasis (ParamWord N)}
    haveI : Countable I_pi := by
      haveI : Countable {U // U ∈ B1} := (TopologicalSpace.countable_countableBasis _).to_subtype
      haveI (N : ℕ) : Countable {V // V ∈ TopologicalSpace.countableBasis (ParamWord N)} :=
        (TopologicalSpace.countable_countableBasis _).to_subtype
      infer_instance
    haveI : Nonempty I_pi := by
      let r0 : RMk.Rec := ((0 : ℝ≥0), ((fun _ => 0), (fun _ _ => 0), (0 : ℝ≥0∞)), a)
      obtain ⟨U, hUB, _, _⟩ := TopologicalSpace.isBasis_countableBasis.exists_subset_of_mem_open
        (mem_univ ((0 : ℝ≥0), (fullRecordCode r0).2.1)) isOpen_univ
      obtain ⟨V, hVB, _, _⟩ := (TopologicalSpace.isBasis_countableBasis (α := ParamWord a.data.length)).exists_subset_of_mem_open
        (mem_univ (readParamWord a.data.length a)) isOpen_univ
      exact ⟨⟨⟨U, hUB⟩, ⟨a.data.length, ⟨V, hVB⟩⟩⟩⟩
    let 𝒢_code : Set (Set FullRecCode) :=
      Set.range fun idx : I_pi =>
        {p : FullRecCode | (p.1, p.2.1) ∈ idx.1.1 ∧ p.2.2 ∈ paramWord idx.2.1 '' idx.2.2.1}
    let 𝒞_code : Set (Set FullRecCode) := generatePiSystem 𝒢_code
    have h𝒞_count : 𝒞_code.Countable := by
      refine (Set.countable_range (fun F : Finset I_pi =>
        ⋂ idx ∈ F, {p : FullRecCode | (p.1, p.2.1) ∈ idx.1.1 ∧ p.2.2 ∈ paramWord idx.2.1 '' idx.2.2.1})).mono
        (generatePiSystem_min ?_ ?_)
      · rintro _ ⟨idx, rfl⟩
        exact ⟨{idx}, by simp⟩
      · rintro _ ⟨F₁, rfl⟩ _ ⟨F₂, rfl⟩ _
        refine ⟨F₁ ∪ F₂, ?_⟩
        ext p; simp [or_imp, forall_and]
    have h𝒞_pi : IsPiSystem 𝒞_code := isPiSystem_generatePiSystem 𝒢_code
    have h𝒞_meas : ∀ S ∈ 𝒞_code, MeasurableSet S := by
      intro S hS
      refine generatePiSystem_measurableSet ?_ S hS
      rintro _ ⟨⟨⟨U, hU⟩, ⟨N, ⟨V, hV⟩⟩⟩, rfl⟩
      have hUm : MeasurableSet U := (TopologicalSpace.isOpen_of_mem_countableBasis hU).measurableSet
      have hVm : MeasurableSet V := (TopologicalSpace.isOpen_of_mem_countableBasis hV).measurableSet
      have hIm : MeasurableSet (paramWord N '' V) :=
        (measurableEmbedding_paramWord N).measurableSet_image.2 hVm
      exact ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hUm).inter
        ((measurable_snd.comp measurable_snd) hIm)
    have h𝒞_gen : MeasurableSpace.generateFrom 𝒞_code = (inferInstance : MeasurableSpace FullRecCode) := by
      refine le_antisymm (MeasurableSpace.generateFrom_le h𝒞_meas) ?_
      rw [generateFrom_generatePiSystem_eq]
      -- Every measurable rectangle `U × W` (with `U` open in `ℝ≥0 × RadialCode` and `W` measurable in `CircleWord`)
      -- lies in `generateFrom 𝒢_code`:
      have hword_gen : ∀ W : Set CircleWord, MeasurableSet W →
          MeasurableSet[MeasurableSpace.generateFrom 𝒢_code] {p : FullRecCode | p.2.2 ∈ W} := by
        intro W hW
        have hW_eq : {p : FullRecCode | p.2.2 ∈ W} = ⋃ N : ℕ, {p : FullRecCode | p.2.2 ∈ paramWord N '' (paramWord N ⁻¹' W)} := by
          ext p; simp only [mem_setOf_eq, mem_iUnion, mem_image, mem_preimage]
          exact ⟨fun hp => ⟨p.2.2.data.length, readParamWord p.2.2.data.length p.2.2, by
            rw [paramWord_read p.2.2.data.length (a := p.2.2) rfl]; exact hp,
            paramWord_read p.2.2.data.length (a := p.2.2) rfl⟩,
            fun ⟨_, _, h1, h2⟩ => h2 ▸ h1⟩
        rw [hW_eq]
        refine MeasurableSet.iUnion fun N => ?_
        -- `paramWord N ⁻¹' W` is Borel in `ParamWord N`, generated by `countableBasis (ParamWord N)`!
        have hB : ∀ S : Set (ParamWord N), MeasurableSet S →
            MeasurableSet[MeasurableSpace.generateFrom 𝒢_code] {p : FullRecCode | p.2.2 ∈ paramWord N '' S} := by
          intro S hS
          have hS_gen : MeasurableSet[MeasurableSpace.generateFrom (TopologicalSpace.countableBasis (ParamWord N))] S := by
            rwa [← BorelSpace.measurable_eq, ← TopologicalSpace.isBasis_countableBasis.borel_eq_generateFrom] at hS
          induction hS_gen with
          | basic V hV =>
            have hcov : (univ : Set (ℝ≥0 × RadialCode)) = ⋃ U ∈ B1, U := by
              ext q; simp only [mem_univ, mem_iUnion, true_iff]
              exact TopologicalSpace.isBasis_countableBasis.exists_subset_of_mem_open (mem_univ q) isOpen_univ
                |>.imp fun U ⟨hUB, hqU, _⟩ => ⟨hUB, hqU⟩
            have heq : {p : FullRecCode | p.2.2 ∈ paramWord N '' V} =
                ⋃ (U : {U // U ∈ B1}), {p : FullRecCode | (p.1, p.2.1) ∈ U.1 ∧ p.2.2 ∈ paramWord N '' V} := by
              ext p; simp only [mem_setOf_eq, mem_iUnion]
              constructor
              · intro hp
                obtain ⟨U, hUB, hpU, _⟩ := TopologicalSpace.isBasis_countableBasis.exists_subset_of_mem_open
                  (mem_univ (p.1, p.2.1)) isOpen_univ
                exact ⟨⟨U, hUB⟩, hpU, hp⟩
              · rintro ⟨_, _, hp⟩; exact hp
            rw [heq]
            haveI : Countable {U // U ∈ B1} := (TopologicalSpace.countable_countableBasis _).to_subtype
            refine MeasurableSet.iUnion fun U => MeasurableSpace.measurableSet_generateFrom ?_
            exact ⟨⟨U, ⟨N, ⟨V, hV⟩⟩⟩, rfl⟩
          | empty => simp [MeasurableSet.empty]
          | compl T hT ih =>
            have hcompl : {p : FullRecCode | p.2.2 ∈ paramWord N '' Tᶜ} =
                {p : FullRecCode | p.2.2 ∈ paramWord N '' univ} \ {p : FullRecCode | p.2.2 ∈ paramWord N '' T} := by
              ext p; simp only [mem_setOf_eq, mem_diff, mem_image, mem_compl_iff, mem_univ, true_and]
              constructor
              · rintro ⟨u, huT, rfl⟩; exact ⟨⟨u, rfl⟩, fun ⟨v, hvT, heq⟩ => huT ((measurableEmbedding_paramWord N).injective heq ▸ hvT)⟩
              · rintro ⟨⟨u, rfl⟩, hnot⟩; exact ⟨u, fun huT => hnot ⟨u, huT, rfl⟩, rfl⟩
            rw [hcompl]
            have huniv : MeasurableSet[MeasurableSpace.generateFrom 𝒢_code] {p : FullRecCode | p.2.2 ∈ paramWord N '' univ} := by
              have hcov := TopologicalSpace.isBasis_countableBasis (α := ParamWord N)
              have hu_eq : (univ : Set (ParamWord N)) = ⋃ V ∈ TopologicalSpace.countableBasis (ParamWord N), V := by
                ext u; simp only [mem_univ, mem_iUnion, true_iff]
                exact hcov.exists_subset_of_mem_open (mem_univ u) isOpen_univ |>.imp fun V ⟨hVB, huV, _⟩ => ⟨hVB, huV⟩
              have heq2 : {p : FullRecCode | p.2.2 ∈ paramWord N '' univ} =
                  ⋃ (V : {V // V ∈ TopologicalSpace.countableBasis (ParamWord N)}),
                    ⋃ (U : {U // U ∈ B1}), {p : FullRecCode | (p.1, p.2.1) ∈ U.1 ∧ p.2.2 ∈ paramWord N '' V.1} := by
                ext p; simp only [mem_setOf_eq, mem_iUnion, mem_image, mem_univ, true_and]
                constructor
                · rintro ⟨u, rfl⟩
                  obtain ⟨V, hVB, huV, _⟩ := hcov.exists_subset_of_mem_open (mem_univ u) isOpen_univ
                  obtain ⟨U, hUB, hpU, _⟩ := TopologicalSpace.isBasis_countableBasis.exists_subset_of_mem_open
                    (mem_univ (p.1, p.2.1)) isOpen_univ
                  exact ⟨⟨V, hVB⟩, ⟨U, hUB⟩, hpU, u, huV, rfl⟩
                · rintro ⟨_, _, _, u, _, rfl⟩; exact ⟨u, rfl⟩
              rw [heq2]
              haveI : Countable {U // U ∈ B1} := (TopologicalSpace.countable_countableBasis _).to_subtype
              haveI : Countable {V // V ∈ TopologicalSpace.countableBasis (ParamWord N)} :=
                (TopologicalSpace.countable_countableBasis _).to_subtype
              exact MeasurableSet.iUnion fun V => MeasurableSet.iUnion fun U =>
                MeasurableSpace.measurableSet_generateFrom ⟨⟨U, ⟨N, V⟩⟩, rfl⟩
            exact huniv.diff ih
          | iUnion f _ ih =>
            have heq : {p : FullRecCode | p.2.2 ∈ paramWord N '' ⋃ i, f i} = ⋃ i, {p : FullRecCode | p.2.2 ∈ paramWord N '' f i} := by
              ext p; simp
            rw [heq]; exact MeasurableSet.iUnion ih
        exact hB (paramWord N ⁻¹' W) (measurable_paramWord N hW)
      have hleft_gen : ∀ U : Set (ℝ≥0 × RadialCode), MeasurableSet U →
          MeasurableSet[MeasurableSpace.generateFrom 𝒢_code] {p : FullRecCode | (p.1, p.2.1) ∈ U} := by
        intro U hU
        have hU_gen : MeasurableSet[MeasurableSpace.generateFrom B1] U := by
          rwa [← BorelSpace.measurable_eq, ← TopologicalSpace.isBasis_countableBasis.borel_eq_generateFrom] at hU
        induction hU_gen with
        | basic V hV =>
          have heq : {p : FullRecCode | (p.1, p.2.1) ∈ V} =
              ⋃ (N : ℕ) (W : {W // W ∈ TopologicalSpace.countableBasis (ParamWord N)}),
                {p : FullRecCode | (p.1, p.2.1) ∈ V ∧ p.2.2 ∈ paramWord N '' W.1} := by
            ext p; simp only [mem_setOf_eq, mem_iUnion]
            constructor
            · intro hp
              let N := p.2.2.data.length
              let u := readParamWord N p.2.2
              obtain ⟨W, hWB, huW, _⟩ := (TopologicalSpace.isBasis_countableBasis (α := ParamWord N)).exists_subset_of_mem_open
                (mem_univ u) isOpen_univ
              exact ⟨N, ⟨W, hWB⟩, hp, u, huW, paramWord_read N (a := p.2.2) rfl⟩
            · rintro ⟨_, _, hp, _⟩; exact hp
          rw [heq]
          haveI (N : ℕ) : Countable {W // W ∈ TopologicalSpace.countableBasis (ParamWord N)} :=
            (TopologicalSpace.countable_countableBasis _).to_subtype
          exact MeasurableSet.iUnion fun N => MeasurableSet.iUnion fun W =>
            MeasurableSpace.measurableSet_generateFrom ⟨⟨⟨V, hV⟩, ⟨N, W⟩⟩, rfl⟩
        | empty => simp [MeasurableSet.empty]
        | compl T _ ih => exact ih.compl
        | iUnion f _ ih =>
          have heq : {p : FullRecCode | (p.1, p.2.1) ∈ ⋃ i, f i} = ⋃ i, {p : FullRecCode | (p.1, p.2.1) ∈ f i} := by
            ext p; simp
          rw [heq]; exact MeasurableSet.iUnion ih
      -- Product σ-algebra on `FullRecCode = ℝ≥0 × RadialCode × CircleWord` is generated by projections `(p.1, p.2.1)` and `p.2.2`!
      refine sup_le ?_ (sup_le ?_ ?_)
      · rintro _ ⟨S, hS, rfl⟩; exact hleft_gen (S ×ˢ univ) (hS.prod MeasurableSet.univ)
      · rintro _ ⟨S, hS, rfl⟩; exact hleft_gen (univ ×ˢ S) (MeasurableSet.univ.prod hS)
      · rintro _ ⟨W, hW, rfl⟩; exact hword_gen W hW
    -- Core per-test disintegration theorem: for each `r : ℚ≥0` and countable test `φ = denseTest sb m`,
    -- `hJ.2.2.2 (τ + r)` disintegrates along `hGiven` to give the exact `condExp` formula under `K z` for `μ`-a.e. `z`!
    have hPerTest : ∀ (r : ℚ≥0) (sb : RatBox) (m : ℕ), ∀ᵐ z ∂μ,
        ∀ᵐ y ∂K z, tsupport (denseTest sb m : ℂ → ℝ) ⊆ y.1.dom (r : ℝ≥0) →
          condExp (readSigma (K z) (fun u : DiskPair => u.1.record z.2.2 (r : ℝ≥0))) (K z)
            (fun u => cis (u.2 (denseTest sb m))) y =
          charGaussian (against (y.1.survivorMean z.2.2 q b C (r : ℝ≥0)) (denseTest sb m))
            (greenCov (y.1.dom (r : ℝ≥0)) (denseTest sb m) (denseTest sb m)) := by
      intro r sb m
      let φ := denseTest sb m
      obtain ⟨R, hRm, hR⟩ := exists_diskRechartTestCode_both φ
      have hτr : RecordStop (J.map Prod.fst) Radial.past (fun u => τ u + (r : ℝ≥0)) :=
        recordStop_add_const hτ (r : ℝ≥0)
      have hJ_tr := (hJ.2.2.2 (fun u => τ u + (r : ℝ≥0)) hτr).2
      have hJ_reg : ∀ᵐ x ∂J, x.1.valid ∧ x.1.life = ⊤ ∧ Continuous x.1.W ∧ ∀ i, Continuous (x.1.V i) := by
        have hval := ((n21_1 q b C hq).1 a ha.1).2.2.2.2
        obtain ⟨e, F, X', B, hSDE, hXm, hlaw⟩ := Classical.epsilon_spec ((n21_1 q b C hq).1 a ha.1).2.1.exists
        have hcont : ∀ᵐ u ∂radial q (b / Real.sqrt q) a, Continuous u.W ∧ ∀ i, Continuous (u.V i) := by
          rw [← hlaw, ae_map_iff hXm IGBlueprint.Lib.RadTransfer.measurableSet_cont]
          filter_upwards [hSDE.2.2.2.2] with ω hs; exact ⟨hs.1.1, hs.1.2.1⟩
        filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (hJ.2.1.1.symm ▸ hval.and hcont), hJ.2.2.1]
          with x ⟨⟨hv, -⟩, hc1, hc2⟩ hl; exact ⟨hv, hl, hc1, hc2⟩
      -- For EVERY measurable `U₁ ⊆ RMk.Rec` and EVERY `C₂ ∈ 𝒞_code`, prove the integrated identity on `J`:
      -- `∫_{record a τ ∈ U₁ ∧ fullRecordCode ((rest τ).record (atCut a τ) r) ∈ C₂ ∧ tsupport φ ⊆ (rest τ).dom r} cis (rechart x.2 φ) ∂J`
      -- `= ∫_{...} charGaussian (against ((rest τ).survivorMean (atCut a τ) r) φ) (greenCov ((rest τ).dom r) φ φ) ∂J`!
      have hInt_J : ∀ (U₁ : Set RMk.Rec), MeasurableSet U₁ → ∀ (C₂ : Set FullRecCode), MeasurableSet C₂ →
          ∫ x in {x : DiskPair | x.1.record a (τ x.1) ∈ U₁ ∧
              fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0)) ∈ C₂ ∧
              tsupport (φ : ℂ → ℝ) ⊆ (x.1.rest (τ x.1)).dom (r : ℝ≥0)},
            cis (x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2 φ) ∂J =
          ∫ x in {x : DiskPair | x.1.record a (τ x.1) ∈ U₁ ∧
              fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0)) ∈ C₂ ∧
              tsupport (φ : ℂ → ℝ) ⊆ (x.1.rest (τ x.1)).dom (r : ℝ≥0)},
            charGaussian (against ((x.1.rest (τ x.1)).survivorMean (x.1.atCut a (τ x.1)) q b C (r : ℝ≥0)) φ)
              (greenCov ((x.1.rest (τ x.1)).dom (r : ℝ≥0)) φ φ) ∂J := by
        intro U₁ hU₁ C₂ hC₂
        let mτr := readSigma J (fun y : DiskPair => y.1.record a (τ y.1 + (r : ℝ≥0)))
        have hmτr_le : mτr ≤ inferInstance := readSigma_le _ _
        -- Key observation: BOTH `x.1.record a (τ x.1)`, `(x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) r`,
        -- AND the pushed test `ψ_x` (`R ((encodePast x.1 (τ x.1)).1, τ x.1)`) are determined measurably
        -- by `x.1.record a (τ x.1 + r)`!
        have hmono_τ : readSigma J (fun y : DiskPair => y.1.record a (τ y.1)) ≤ mτr :=
          readSigma_record_mono (fun _ => le_self_add) hτ (hJ_reg.mono fun _ h => ⟨h.2.2.1, h.2.2.2⟩)
        -- Approximate `ψ_x` measurably in `mτr` by countable `denseTest sb' m'` with `boxK sb' ⊆ x.1.dom (τ x.1 + r)`!
        choose Tbox hTbox_m hTbox_eq using fun sb' : RatBox =>
          IGBlueprint.Lib.N4_6TestCode.exists_supported_test_code (boxK sb')
            (fun z => (hRm z).comp ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk measurable_fst))
        -- For each `sb' : RatBox`, `{x | (boxK sb' : Set ℂ) ⊆ x.1.dom (τ x.1 + r)}` has an `mτr`-measurable version `Ebox sb'`
        -- by `exists_readSigma_subset_dom hq ha.1 hJ hτr`!
        choose Ebox hEbox_m hEbox_ae using fun sb' : RatBox =>
          exists_readSigma_subset_dom hq ha.1 hJ hτr (boxK sb').isCompact sb'.2
        -- Partition the event `E_tot := {record a τ ∈ U₁ ∧ fullRecordCode (rest τ record r) ∈ C₂ ∧ tsupport φ ⊆ (rest τ).dom r}`
        -- into disjoint `mτr`-measurable slices `P_n` indexed by `sb' : RatBox` on which `tsupport ψ_x ⊆ boxK sb' ⊆ x.1.dom (τ x.1 + r)`!
        -- On each fixed `sb' : RatBox` and `k : ℕ`, `Tbox sb' (fullRecordCode (record a τ))` is approximated by `denseTest sb' (idx k)`
        -- in `𝓓^{⊤}_{boxK sb'}` (all supported in `boxK sb' ⊆ x.1.dom (τ x.1 + r)`), so we apply `hJ_tr (denseTest sb' m')`
        -- on each countable piece `{idx k = m'}`, sum over `m'`, and pass `k → ∞` by dominated convergence!
        let enc_τ : DiskPair → FullRecCode := fun x =>
          fullRecordCode ((decodeRadial (encodeRadial x.1)).record a (hτ.1.mk τ x.1))
        let hEnc_m : Measurable enc_τ :=
          measurable_fullRecordCode.comp ((measurable_record_eval a).comp
            ((measurable_encodeRadial.comp measurable_fst).prodMk (hτ.1.measurable_mk.comp measurable_fst)))
        -- For each `sb' : RatBox`, `GoodBox sb'` is the `mτr`-measurable event that `x ∈ Ebox sb'` AND `R (enc_τ x) = Tbox sb' (enc_τ x)`!
        let qd := TopologicalSpace.denseSeq ℂ
        let GoodBox (sb' : RatBox) : Set DiskPair :=
          Ebox sb' ∩ ⋂ (j : ℕ), {x : DiskPair | R ((enc_τ x).2.1.1, (enc_τ x).1) (qd j) = Tbox sb' (enc_τ x) (qd j)}
        have hGoodBox_m (sb' : RatBox) : MeasurableSet[mτr] (GoodBox sb') := by
          refine (hEbox_m sb').inter (MeasurableSet.iInter fun j => ?_)
          have hm1 : Measurable[readSigma J (fun y : DiskPair => y.1.record a (τ y.1))]
              (fun x : DiskPair => R ((enc_τ x).2.1.1, (enc_τ x).1) (qd j)) := by
            intro S hS
            have hraw := ((hRm (qd j)).comp (((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk measurable_fst).comp hEnc_m)) hS
            refine MeasurableSpace.measurableSet_generateFrom ⟨hraw,
              ⟨(fun y : DiskPair => y.1.record a (τ y.1)) ⁻¹'
                ((fun p : FullRecCode => R (p.2.1.1, p.1) (qd j)) ∘ fullRecordCode ⁻¹' S),
               ⟨_, ((hRm (qd j)).comp (((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk measurable_fst).comp measurable_fullRecordCode)) hS, rfl⟩, ?_⟩⟩
            filter_upwards [hJ_reg, ae_of_ae_map measurable_fst.aemeasurable hτ.1.ae_eq_mk] with x hx htx
            change R ((enc_τ x).2.1.1, (enc_τ x).1) (qd j) ∈ S ↔
              R ((fullRecordCode (x.1.record a (τ x.1))).2.1.1, (fullRecordCode (x.1.record a (τ x.1))).1) (qd j) ∈ S
            dsimp only [enc_τ]; rw [decodeRadial_encode ⟨hx.2.2.1, hx.2.2.2⟩, ← htx]
          have hm2 : Measurable[readSigma J (fun y : DiskPair => y.1.record a (τ y.1))]
              (fun x : DiskPair => Tbox sb' (enc_τ x) (qd j)) := by
            intro S hS
            have hraw := ((continuous_eval_const (qd j)).measurable.comp ((hTbox_m sb').comp hEnc_m)) hS
            refine MeasurableSpace.measurableSet_generateFrom ⟨hraw,
              ⟨(fun y : DiskPair => y.1.record a (τ y.1)) ⁻¹'
                ((fun p : FullRecCode => Tbox sb' p (qd j)) ∘ fullRecordCode ⁻¹' S),
               ⟨_, ((continuous_eval_const (qd j)).measurable.comp ((hTbox_m sb').comp measurable_fullRecordCode)) hS, rfl⟩, ?_⟩⟩
            filter_upwards [hJ_reg, ae_of_ae_map measurable_fst.aemeasurable hτ.1.ae_eq_mk] with x hx htx
            change Tbox sb' (enc_τ x) (qd j) ∈ S ↔ Tbox sb' (fullRecordCode (x.1.record a (τ x.1))) (qd j) ∈ S
            dsimp only [enc_τ]; rw [decodeRadial_encode ⟨hx.2.2.1, hx.2.2.2⟩, ← htx]
          exact hmono_τ _ (measurableSet_eq_fun hm1 hm2)
        -- `E_base := {record a τ ∈ U₁ ∧ fullRecordCode (rest τ record r) ∈ C₂}` is `mτr`-measurable!
        have hEbase_ex : ∃ Ebase : Set DiskPair, MeasurableSet[mτr] Ebase ∧
            Ebase =ᵐ[J] {x : DiskPair | x.1.record a (τ x.1) ∈ U₁ ∧
              fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0)) ∈ C₂} := by
          -- First factor `{x.1.record a (τ x.1) ∈ U₁}` is in `readSigma J (record a τ) ≤ mτr`.
          have hE1 : MeasurableSet[mτr] ((fun x : DiskPair => (decodeRadial (encodeRadial x.1)).record a (hτ.1.mk τ x.1)) ⁻¹' U₁) := by
            refine hmono_τ _ (MeasurableSpace.measurableSet_generateFrom
              ⟨((measurable_record_eval a).comp ((measurable_encodeRadial.comp measurable_fst).prodMk (hτ.1.measurable_mk.comp measurable_fst))) hU₁,
               ⟨(fun y : DiskPair => y.1.record a (τ y.1)) ⁻¹' U₁, ⟨U₁, hU₁, rfl⟩, ?_⟩⟩)
            filter_upwards [hJ_reg, ae_of_ae_map measurable_fst.aemeasurable hτ.1.ae_eq_mk] with x hx htx
            change (decodeRadial (encodeRadial x.1)).record a (hτ.1.mk τ x.1) ∈ U₁ ↔ x.1.record a (τ x.1) ∈ U₁
            rw [decodeRadial_encode ⟨hx.2.2.1, hx.2.2.2⟩, ← htx]
          -- Second factor `fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) r)` depends measurably on
          -- `x.1.record a (τ x.1 + r)` because `τ x.1 = (x.1.record a (τ x.1 + r)).1 - r`!
          let restCode (z : RMk.Rec) : FullRecCode :=
            let r0 := decodeRadial (fullRecordCode z).2.1
            let s0 := z.1 - (r : ℝ≥0)
            fullRecordCode ((r0.rest s0).record (r0.atCut a s0) (r : ℝ≥0))
          have hrestCode_m : Measurable restCode := by
            have hs0 : Measurable fun z : RMk.Rec => z.1 - (r : ℝ≥0) := measurable_fst.sub measurable_const
            have hr0 : Measurable fun z : RMk.Rec => (fullRecordCode z).2.1 := measurable_fst.comp (measurable_snd.comp measurable_fullRecordCode)
            have hcut : Measurable fun z : RMk.Rec => (decodeRadial (fullRecordCode z).2.1).atCut a (z.1 - (r : ℝ≥0)) :=
              (measurable_snd.comp measurable_snd).comp ((measurable_record_eval a).comp (hr0.prodMk hs0))
            have hrst : Measurable fun z : RMk.Rec => encodeRadial ((decodeRadial (fullRecordCode z).2.1).rest (z.1 - (r : ℝ≥0))) :=
              measurable_encodeRadial.comp (measurable_restRadial_eval.comp (hr0.prodMk hs0))
            -- `fullRecordCode ((r0.rest s0).record (r0.atCut a s0) r)` has first component `r`, second `encodePast (r0.rest s0) r`, third `(r0.rest s0).atCut (r0.atCut a s0) r = r0.atCut a (s0 + r)`!
            exact measurable_fullRecordCode.comp ((measurable_const (a := (r : ℝ≥0))).prodMk
              ((measurable_fst.comp (measurable_snd.comp ((measurable_record_eval a).comp (hrst.prodMk measurable_const)))).prodMk
                ((measurable_snd.comp measurable_snd).comp ((measurable_record_eval a).comp (hr0.prodMk measurable_fst)))))
          have hrestCode_ae : ∀ᵐ x ∂J, restCode (x.1.record a (τ x.1 + (r : ℝ≥0))) =
              fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0)) := by
            filter_upwards [hJ_reg] with x ⟨_, _, hWc, hVc⟩
            have hsub : τ x.1 + (r : ℝ≥0) - (r : ℝ≥0) = τ x.1 := add_tsub_cancel_right _ _
            dsimp only [restCode]; rw [show (x.1.record a (τ x.1 + (r : ℝ≥0))).1 = τ x.1 + (r : ℝ≥0) from rfl, hsub]
            have hw : ∀ u ≤ τ x.1 + (r : ℝ≥0), (decodeRadial (fullRecordCode (x.1.record a (τ x.1 + (r : ℝ≥0)))).2.1).W u = x.1.W u := fun u hu => by
              change decodeAngle (InteractingSLE.Sec2.Assembly.enc (fun v => x.1.W (min (τ x.1 + (r : ℝ≥0)) v))) u = x.1.W u
              rw [decodeAngle_enc (hWc.comp (continuous_const.min continuous_id)), min_eq_right hu]
            have hv : ∀ i u, u ≤ τ x.1 + (r : ℝ≥0) → (decodeRadial (fullRecordCode (x.1.record a (τ x.1 + (r : ℝ≥0)))).2.1).V i u = x.1.V i u := fun i u hu => by
              change decodeAngle (InteractingSLE.Sec2.Assembly.enc (fun v => x.1.V i (min (τ x.1 + (r : ℝ≥0)) v))) u = x.1.V i u
              rw [decodeAngle_enc ((hVc i).comp (continuous_const.min continuous_id)), min_eq_right hu]
            congr 1
            refine Prod.ext rfl (Prod.ext ?_ ?_)
            · refine Prod.ext (funext fun u => hw (τ x.1 + min (r : ℝ≥0) u) (add_le_add_left (min_le_left _ _) _))
                (Prod.ext (funext fun i => funext fun u => hv i (τ x.1 + min (r : ℝ≥0) u) (add_le_add_left (min_le_left _ _) _)) ?_)
              simp [Radial.rest, Radial.past, Radial.record]
            · unfold Radial.atCut Radial.rest
              rw [hw (τ x.1 + (r : ℝ≥0)) le_rfl]
              congr 1; apply List.ext_getElem (by simp)
              intro i hi1 hi2; simp [hv i (τ x.1 + (r : ℝ≥0)) le_rfl]
          let E2 : Set DiskPair :=
            (fun x : DiskPair => restCode ((decodeRadial (encodeRadial x.1)).record a (hτ.1.mk τ x.1 + (r : ℝ≥0)))) ⁻¹' C₂
          have hE2_m : MeasurableSet[mτr] E2 := by
            refine MeasurableSpace.measurableSet_generateFrom
              ⟨(hrestCode_m.comp ((measurable_record_eval a).comp
                ((measurable_encodeRadial.comp measurable_fst).prodMk ((hτ.1.measurable_mk.comp measurable_fst).add measurable_const)))) hC₂,
               ⟨(fun y : DiskPair => y.1.record a (τ y.1 + (r : ℝ≥0))) ⁻¹' (restCode ⁻¹' C₂),
                ⟨restCode ⁻¹' C₂, hrestCode_m hC₂, rfl⟩, ?_⟩⟩
            filter_upwards [hJ_reg, ae_of_ae_map measurable_fst.aemeasurable hτ.1.ae_eq_mk] with x hx htx
            change restCode ((decodeRadial (encodeRadial x.1)).record a (hτ.1.mk τ x.1 + (r : ℝ≥0))) ∈ C₂ ↔
              restCode (x.1.record a (τ x.1 + (r : ℝ≥0))) ∈ C₂
            rw [decodeRadial_encode ⟨hx.2.2.1, hx.2.2.2⟩, ← htx]
          refine ⟨((fun x : DiskPair => (decodeRadial (encodeRadial x.1)).record a (hτ.1.mk τ x.1)) ⁻¹' U₁) ∩ E2,
            hE1.inter hE2_m, ?_⟩
          filter_upwards [hJ_reg, ae_of_ae_map measurable_fst.aemeasurable hτ.1.ae_eq_mk, hrestCode_ae] with x hx htx hrc
          change ((decodeRadial (encodeRadial x.1)).record a (hτ.1.mk τ x.1) ∈ U₁ ∧
              restCode ((decodeRadial (encodeRadial x.1)).record a (hτ.1.mk τ x.1 + (r : ℝ≥0))) ∈ C₂) = _
          rw [decodeRadial_encode ⟨hx.2.2.1, hx.2.2.2⟩, ← htx, hrc]
        obtain ⟨Ebase, hEbase_m, hEbase_ae⟩ := hEbase_ex
        -- On `hJ_reg`, `tsupport φ ⊆ (x.1.rest (τ x.1)).dom r` iff `∃ sb' : RatBox, x ∈ GoodBox sb'`!
        have hUnion_ae : (⋃ sb' : RatBox, GoodBox sb') =ᵐ[J]
            {x : DiskPair | tsupport (φ : ℂ → ℝ) ⊆ (x.1.rest (τ x.1)).dom (r : ℝ≥0)} := by
          filter_upwards [hJ_reg, ae_of_ae_map measurable_fst.aemeasurable hτ.1.ae_eq_mk,
            ae_all_iff.2 hEbox_ae] with x ⟨hv, hl, hWc, hVc⟩ htx hEbx
          obtain ⟨ψ, -, hψ2, hψ_dom, hψ_rech, -, -, -⟩ := hR hWc a q b C (τ x.1)
          have hsupp_iff : tsupport (ψ : ℂ → ℝ) ⊆ x.1.dom (τ x.1 + (r : ℝ≥0)) ↔
              tsupport (φ : ℂ → ℝ) ⊆ (x.1.rest (τ x.1)).dom (r : ℝ≥0) := by
            have hWs := contW hWc (τ x.1)
            have hpsi_form := diskRechartTest_eq_formula hWc a q b C (τ x.1) φ ψ hψ_rech
            have himg : tsupport (ψ : ℂ → ℝ) = x.1.inv (τ x.1) '' tsupport (φ : ℂ → ℝ) := by
              have hbij := RadGen.bijOn_radialInv hWs
              have hinv := RadGen.invOn_radial hWs
              ext z; constructor
              · intro hz
                have hz_d : z ∈ x.1.dom (τ x.1) := hψ_dom hz
                have hgz : x.1.g (τ x.1) z ∈ tsupport (φ : ℂ → ℝ) := by
                  by_contra hnot
                  have hev := notMem_tsupport_iff_eventuallyEq.1 hnot
                  have hev_z : (ψ : ℂ → ℝ) =ᶠ[𝓝 z] 0 := by
                    have hcont_g : ContinuousAt (x.1.g (τ x.1)) z := (radialMap_deriv_inverse hWs hz_d).differentiableAt.continuousAt
                    filter_upwards [(RadGen.isOpen_radialDomain hWs).mem_nhds hz_d, hcont_g.eventually hev] with w hw1 hw2
                    rw [hpsi_form w, if_pos hw1, hw2, mul_zero]; rfl
                  exact notMem_tsupport_iff_eventuallyEq.2 hev_z hz
                exact ⟨x.1.g (τ x.1) z, hgz, hinv.2 hz_d⟩
              · rintro ⟨w, hw, rfl⟩
                have hwD : w ∈ D := by simpa [dWin, win, isOpen_ball.interior_eq] using φ.tsupport_subset hw
                rw [mem_closure_iff_nhds] at hw ⊢
                intro U hU
                have hcont_i : ContinuousAt (x.1.inv (τ x.1)) w :=
                  (radialInv_differentiableOn hWs).continuousOn.continuousAt (RadGen.isOpen_D.mem_nhds hwD)
                obtain ⟨v, hv1, hv2⟩ := hw (x.1.inv (τ x.1) ⁻¹' U ∩ D) ((hcont_i.preimage_mem_nhds hU).inter (RadGen.isOpen_D.mem_nhds hwD))
                refine ⟨x.1.inv (τ x.1) v, hv1.1, ?_⟩
                have hne_d : deriv (x.1.g (τ x.1)) (x.1.inv (τ x.1) v) ≠ 0 := by
                  intro h0
                  have hev_id : (x.1.g (τ x.1) ∘ x.1.inv (τ x.1)) =ᶠ[𝓝 v] id :=
                    Filter.mem_of_superset (RadGen.isOpen_D.mem_nhds hv1.2) fun u hu => hinv.1 hu
                  have hd1 := hev_id.deriv_eq; rw [deriv_id''] at hd1
                  have hd2 := deriv_comp v (radialMap_deriv_inverse hWs (hbij.mapsTo hv1.2)).differentiableAt
                    ((radialInv_differentiableOn hWs).differentiableAt (RadGen.isOpen_D.mem_nhds hv1.2))
                  rw [hd2, h0, zero_mul] at hd1; exact zero_ne_one hd1
                intro h0
                have hval := hpsi_form (x.1.inv (τ x.1) v)
                rw [if_pos (hbij.mapsTo hv1.2), hinv.1 hv1.2, h0] at hval
                exact hv2 ((mul_eq_zero.1 hval.symm).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.2 hne_d)))
            rw [himg]
            constructor
            · intro hsub w hw
              have hwD : w ∈ D := by simpa [dWin, win, isOpen_ball.interior_eq] using φ.tsupport_subset hw
              have hmem := mem_radialDomain_add_iff.1 (hsub ⟨w, hw, rfl⟩)
              rwa [(RadGen.invOn_radial hWs).1 hwD] at hmem
            · rintro hsub _ ⟨w, hw, rfl⟩
              have hwD : w ∈ D := by simpa [dWin, win, isOpen_ball.interior_eq] using φ.tsupport_subset hw
              exact mem_radialDomain_add_iff.2 ⟨(RadGen.bijOn_radialInv hWs).mapsTo hwD,
                ((RadGen.invOn_radial hWs).1 hwD).symm ▸ hsub hw⟩
          rw [← hsupp_iff]
          simp only [eq_iff_iff, mem_iUnion, GoodBox, mem_inter_iff, mem_iInter, mem_setOf_eq]
          constructor
          · rintro ⟨sb', hEsb, hEq⟩
            have hsub_dom : (boxK sb' : Set ℂ) ⊆ x.1.dom (τ x.1 + (r : ℝ≥0)) := (hEbx sb').mp hEsb
            have hEq_all : ∀ z, ψ z = Tbox sb' (enc_τ x) z := by
              have hcl : closure (range qd) ⊆ {z | ψ z = Tbox sb' (enc_τ x) z} :=
                closure_minimal (by
                  rintro _ ⟨j, rfl⟩
                  have h1 := hEq j
                  dsimp only [enc_τ] at h1 ⊢
                  rw [decodeRadial_encode ⟨hWc, hVc⟩, ← htx] at h1 ⊢
                  exact (hψ2 (qd j)).symm.trans h1)
                  (isClosed_eq ψ.continuous (Tbox sb' (enc_τ x)).continuous)
              intro z; exact hcl (TopologicalSpace.denseRange_denseSeq ℂ z)
            have hts : tsupport (ψ : ℂ → ℝ) ⊆ (boxK sb' : Set ℂ) := by
              rw [show (ψ : ℂ → ℝ) = (Tbox sb' (enc_τ x) : ℂ → ℝ) from funext hEq_all]
              exact (Tbox sb' (enc_τ x)).tsupport_subset
            exact hts.trans hsub_dom
          · intro hψ_sub
            -- Cover compact `tsupport ψ ⊆ x.1.dom (τ x.1 + r)` by a finite rational ball union `sb' : RatBox`
            -- with `tsupport ψ ⊆ boxK sb' ⊆ x.1.dom (τ x.1 + r)`!
            have hdom_open : IsOpen (x.1.dom (τ x.1 + (r : ℝ≥0))) := RadGen.isOpen_radialDomain (contW hWc (τ x.1 + (r : ℝ≥0)))
            have hcov : ∀ z ∈ tsupport (ψ : ℂ → ℝ), ∃ p : (ℚ × ℚ) × ℚ,
                z ∈ Metric.ball ((p.1.1 : ℝ) + (p.1.2 : ℝ) * I) (p.2 : ℝ) ∧
                Metric.closedBall ((p.1.1 : ℝ) + (p.1.2 : ℝ) * I) (p.2 : ℝ) ⊆ x.1.dom (τ x.1 + (r : ℝ≥0)) := by
              intro z hz
              obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1 hdom_open z (hψ_sub hz)
              obtain ⟨qx, hqx1, hqx2⟩ := exists_rat_btwn (show z.re - δ / 4 < z.re by linarith)
              obtain ⟨qy, hqy1, hqy2⟩ := exists_rat_btwn (show z.im - δ / 4 < z.im by linarith)
              obtain ⟨rad, hr1, hr2⟩ := exists_rat_btwn (show δ / 2 < 3 * δ / 4 by linarith)
              refine ⟨((qx, qy), rad), ?_, ?_⟩
              · rw [Metric.mem_ball, dist_eq_norm]
                have h1 := Complex.norm_le_abs_re_add_abs_im (z - ((qx : ℝ) + (qy : ℝ) * I))
                simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
                  Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
                  Complex.sub_im, Complex.add_im, zero_add, Complex.mul_im] at h1
                have hre : |z.re - (qx : ℝ)| < δ / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
                have him : |z.im - (qy : ℝ)| < δ / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
                linarith
              · intro w hw; apply hδsub
                rw [Metric.mem_closedBall, dist_eq_norm] at hw; rw [Metric.mem_ball, dist_eq_norm]
                have h1 := Complex.norm_le_abs_re_add_abs_im (((qx : ℝ) + (qy : ℝ) * I) - z)
                simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
                  Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
                  Complex.sub_im, Complex.add_im, zero_add, Complex.mul_im] at h1
                have hre : |(qx : ℝ) - z.re| < δ / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
                have him : |(qy : ℝ) - z.im| < δ / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
                calc ‖w - z‖ = ‖(w - ((qx : ℝ) + (qy : ℝ) * I)) + (((qx : ℝ) + (qy : ℝ) * I) - z)‖ := by ring_nf
                  _ ≤ ‖w - ((qx : ℝ) + (qy : ℝ) * I)‖ + ‖((qx : ℝ) + (qy : ℝ) * I) - z‖ := norm_add_le _ _
                  _ < δ := by linarith
            choose pB hpB_in hpB_sub using hcov
            obtain ⟨F, hF⟩ := ψ.hasCompactSupport.isCompact.elim_finite_subcover
              (fun z : {z // z ∈ tsupport (ψ : ℂ → ℝ)} => Metric.ball (((pB z.1 z.2).1.1 : ℝ) + ((pB z.1 z.2).1.2 : ℝ) * I) ((pB z.1 z.2).2 : ℝ))
              (fun _ => isOpen_ball) (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hpB_in z hz⟩)
            let S : Finset ((ℚ × ℚ) × ℚ) := F.image fun z => pB z.1 z.2
            have hcl_dom : closure (ratU S) ⊆ x.1.dom (τ x.1 + (r : ℝ≥0)) := by
              have hcl_sub : closure (ratU S) ⊆ ⋃ p ∈ S, Metric.closedBall ((p.1.1 : ℝ) + (p.1.2 : ℝ) * I) (p.2 : ℝ) :=
                closure_minimal (iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall)
                  (S.isCompact_biUnion fun _ _ => isCompact_closedBall _ _).isClosed
              refine hcl_sub.trans ?_
              rintro w hw; simp only [mem_iUnion, S, Finset.mem_image] at hw
              obtain ⟨_, ⟨z, _, rfl⟩, hwb⟩ := hw; exact hpB_sub z.1 z.2 hwb
            let sb' : RatBox := ⟨S, hcl_dom.trans fun _ hw => RadSew.radialDomain_subset_D hw⟩
            have hψ_box : tsupport (ψ : ℂ → ℝ) ⊆ (boxK sb' : Set ℂ) := by
              refine hF.trans (subset_trans ?_ subset_closure)
              rintro w hw; simp only [mem_iUnion] at hw; obtain ⟨z, hzF, hwb⟩ := hw
              exact mem_iUnion₂.2 ⟨pB z.1 z.2, Finset.mem_image.2 ⟨z, hzF, rfl⟩, hwb⟩
            let fψ : 𝓓^{⊤}_{boxK sb'}(ℂ, ℝ) :=
              ⟨ψ, ψ.contDiff, fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hψ_box hm)⟩
            refine ⟨sb', (hEbx sb').mpr hcl_dom, fun j => ?_⟩
            have heq_f : ∀ z, R ((enc_τ x).2.1.1, (enc_τ x).1) z = fψ z := fun z => by
              dsimp only [enc_τ, fψ]; rw [decodeRadial_encode ⟨hWc, hVc⟩, ← htx]; exact hψ2 z
            rw [hTbox_eq sb' (enc_τ x) fψ heq_f, heq_f (qd j)]
        -- Now prove the integral equality on each `Ebase ∩ D_n` (disjointified countable partition of `⋃ sb', GoodBox sb'`):
        obtain ⟨enum, henum⟩ := (Countable.exists_surjective RatBox)
        let Slice (n : ℕ) : Set DiskPair := (Ebase ∩ GoodBox (enum n)) \ ⋃ k < n, GoodBox (enum k)
        have hSlice_m (n : ℕ) : MeasurableSet[mτr] (Slice n) :=
          (hEbase_m.inter (hGoodBox_m (enum n))).diff
            (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hGoodBox_m (enum k))
        have hSlice_disj : Pairwise (Disjoint on Slice) := by
          intro i j hij; rw [Function.onFun, Set.disjoint_left]
          intro x hxi hxj
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact hxj.2 (mem_iUnion₂.2 ⟨i, hlt, hxi.1.2⟩)
          · exact hxi.2 (mem_iUnion₂.2 ⟨j, hgt, hxj.1.2⟩)
        have hSlice_union : (⋃ n : ℕ, Slice n) = Ebase ∩ ⋃ sb' : RatBox, GoodBox sb' := by
          ext x; constructor
          · rintro ⟨_, ⟨n, rfl⟩, ⟨hxE, hxG⟩, _⟩; exact ⟨hxE, mem_iUnion.2 ⟨enum n, hxG⟩⟩
          · rintro ⟨hxE, hxU⟩
            obtain ⟨sb', hxsb⟩ := mem_iUnion.1 hxU
            have hex : ∃ n, x ∈ GoodBox (enum n) := let ⟨n, hn⟩ := henum sb'; ⟨n, hn ▸ hxsb⟩
            let n₀ := Nat.find hex
            exact mem_iUnion.2 ⟨n₀, ⟨hxE, Nat.find_spec hex⟩, fun h => by
              obtain ⟨k, hkl, hxk⟩ := mem_iUnion₂.1 h; exact Nat.find_min hex hkl hxk⟩
        -- On each fixed `Slice n` (`sb' := enum n`), prove `∫_{Slice n} cis (rechart x.2 φ) = ∫_{Slice n} charGaussian ...`:
        have hSlice_eq (n : ℕ) :
            ∫ x in Slice n, cis (x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2 φ) ∂J =
            ∫ x in Slice n, charGaussian
              (against ((x.1.rest (τ x.1)).survivorMean (x.1.atCut a (τ x.1)) q b C (r : ℝ≥0)) φ)
              (greenCov ((x.1.rest (τ x.1)).dom (r : ℝ≥0)) φ φ) ∂J := by
          let sb' := enum n
          let X := 𝓓^{⊤}_{boxK sb'}(ℂ, ℝ)
          letI : PolishSpace X := inferInstance
          letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
          -- Measurable sequence `idx k : FullRecCode → ℕ` such that `denseSeq X (idx k p) → Tbox sb' p` in `X`!
          have hp (k : ℕ) (p : FullRecCode) : ∃ j : ℕ, dist (TopologicalSpace.denseSeq X j) (Tbox sb' p) < ((k : ℝ) + 1)⁻¹ := by
            obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt (Tbox sb' p) (by positivity)
            exact ⟨j, by simpa [dist_comm] using hj⟩
          let idx (k : ℕ) (p : FullRecCode) : ℕ := Nat.find (hp k p)
          have hidx_m (k : ℕ) : Measurable (idx k) :=
            Nat.measurable_find (hp k) fun j => measurableSet_lt (measurable_const.dist (hTbox_m sb')) measurable_const
          -- For every `k : ℕ` and `j : ℕ`, `{x ∈ Slice n | idx k (enc_τ x) = j}` is `mτr`-measurable and `⊆ Ebox sb'`,
          -- so `hJ_tr (denseTest sb' j)` applies directly!
          let Piece (k j : ℕ) : Set DiskPair := Slice n ∩ {x : DiskPair | idx k (enc_τ x) = j}
          have hPiece_m (k j : ℕ) : MeasurableSet[mτr] (Piece k j) := by
            refine (hSlice_m n).inter (hmono_τ _ ?_)
            refine MeasurableSpace.measurableSet_generateFrom
              ⟨((hidx_m k).comp hEnc_m) (measurableSet_singleton j),
               ⟨(fun y : DiskPair => y.1.record a (τ y.1)) ⁻¹' ((idx k ∘ fullRecordCode) ⁻¹' {j}),
                ⟨_, ((hidx_m k).comp measurable_fullRecordCode) (measurableSet_singleton j), rfl⟩, ?_⟩⟩
            filter_upwards [hJ_reg, ae_of_ae_map measurable_fst.aemeasurable hτ.1.ae_eq_mk] with x hx htx
            change idx k (enc_τ x) = j ↔ idx k (fullRecordCode (x.1.record a (τ x.1))) = j
            dsimp only [enc_τ]; rw [decodeRadial_encode ⟨hx.2.2.1, hx.2.2.2⟩, ← htx]
          -- Multiply both sides of `hJ_tr (denseTest sb' j)` by the `mτr`-measurable factor `cis (against (diskRechartShift) φ)`!
          let sh (x : DiskPair) : ℝ := against (diskRechartShift x.1 a q b (τ x.1)) φ
          have hsh_m : AEStronglyMeasurable[mτr] (fun x : DiskPair => cis (sh x)) J := by
            let sh_rec (p : FullRecCode) : ℝ := rechartF ((p.2.1.1, p.1), 0) φ
            have hsh_eq : ∀ᵐ x ∂J, sh x = sh_rec (fullRecordCode (x.1.record a (τ x.1))) := by
              filter_upwards [hJ_reg] with x ⟨_, _, hWc, _⟩
              let r' : Radial := decodeRadial (fullRecordCode (x.1.record a (τ x.1))).2.1
              have hW'c : Continuous (x.1.record a (τ x.1)).2.1.1 := hWc.comp (continuous_const.min continuous_id)
              have hr'W_eq : r'.W = (x.1.record a (τ x.1)).2.1.1 := funext fun u => decodeAngle_enc hW'c u
              have hr'W : Continuous r'.W := hr'W_eq ▸ hW'c
              have hWeq : EqOn r'.W x.1.W (Iic (τ x.1)) := fun s hs => by
                rw [hr'W_eq]; show x.1.W (min (τ x.1) s) = x.1.W s; rw [min_eq_right hs]
              have hinv_eq : EqOn (r'.inv (τ x.1)) (x.1.inv (τ x.1)) D := fun w hw => by
                have hw1 : ‖w‖ < 1 := by rwa [D, Metric.mem_ball, dist_zero_right] at hw
                have hst := N20_1T.radialInv_stable (contW hr'W (τ x.1)) (contW hWc (τ x.1)) hw1 le_rfl le_rfl (ε := 0)
                  (fun s hs => by rw [hWeq (Real.toNNReal_le_iff_le_coe.2 hs.2)]; simp)
                simp only [mul_zero, gronwallBound_ε0, sub_self, norm_zero, zero_mul] at hst
                exact sub_eq_zero.1 (norm_le_zero_iff.1 hst)
              have hderiv_eq (w : ℂ) (hw : w ∈ D) : deriv (r'.inv (τ x.1)) w = deriv (x.1.inv (τ x.1)) w :=
                (Filter.mem_of_superset (RadGen.isOpen_D.mem_nhds hw) hinv_eq).deriv_eq
              have hlr_eq (w : ℂ) (hw : w ∈ D) :
                  logRatio D (r'.inv (τ x.1)) (-(τ x.1 : ℝ)) w = logRatio D (x.1.inv (τ x.1)) (-(τ x.1 : ℝ)) w := by
                obtain ⟨hl1, hl10, hl1e⟩ := logRatio_radialInv (contW hr'W (τ x.1))
                obtain ⟨hl2, hl20, hl2e⟩ := logRatio_radialInv (contW hWc (τ x.1))
                exact eqOn_of_exp_eqOn_preconnected (convex_ball (0 : ℂ) 1).isPreconnected (by simp [D])
                  hl1.continuousOn hl2.continuousOn (fun z hz => by
                    by_cases hz0 : z = 0
                    · subst hz0; rw [hl10, hl20]
                    · have h1 := hl1e z hz; have h2 := hl2e z hz; rw [hinv_eq hz] at h1
                      exact mul_left_cancel₀ hz0 (h1.symm.trans h2)) (by rw [hl10, hl20]) hw
              have hld_eq (w : ℂ) (hw : w ∈ D) :
                  logDeriv D (r'.inv (τ x.1)) (-(τ x.1 : ℝ)) w = logDeriv D (x.1.inv (τ x.1)) (-(τ x.1 : ℝ)) w := by
                obtain ⟨hd1, hd10, hd1e⟩ := radialInv_logDeriv_spec (contW hr'W (τ x.1))
                obtain ⟨hd2, hd20, hd2e⟩ := radialInv_logDeriv_spec (contW hWc (τ x.1))
                exact eqOn_of_exp_eqOn_preconnected (convex_ball (0 : ℂ) 1).isPreconnected (by simp [D])
                  hd1.continuousOn hd2.continuousOn
                  (fun z hz => by rw [hd1e z hz, hd2e z hz, hderiv_eq z hz]) (by rw [hd10, hd20]) hw
              obtain ⟨_, -, -, hF', -, -, -⟩ := hR hr'W a q b C (τ x.1)
              have h0' := hF' 0; simp only [ContinuousLinearMap.zero_apply, zero_add] at h0'
              have henc_eq : (fullRecordCode (x.1.record a (τ x.1))).2.1.1 = InteractingSLE.Sec2.Assembly.enc r'.W := by
                rw [hr'W_eq]; rfl
              change against (diskRechartShift x.1 a q b (τ x.1)) φ =
                rechartF (((fullRecordCode (x.1.record a (τ x.1))).2.1.1, τ x.1), 0) φ
              rw [henc_eq, hrechartEq r' hr'W (τ x.1) 0, h0']
              unfold against
              refine integral_congr_ae (ae_of_all _ fun w => ?_)
              by_cases hw : w ∈ D
              · unfold diskRechartShift; rw [hlr_eq w hw, hld_eq w hw]
              · have hφ0 : φ w = 0 := φ.zero_on_compl (by rwa [points_diskWin])
                simp [hφ0]
            have hsh_rec_m : Measurable (fun p : FullRecCode => cis (sh_rec p)) :=
              (Continuous.measurable (by unfold cis; fun_prop)).comp
                ((N25_2.measurable_eval φ).comp (hrechartM.comp
                  (((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk measurable_fst).prodMk measurable_const)))
            have hsh_rec_mτ : Measurable[mτr] (fun x : DiskPair => cis (sh_rec (enc_τ x))) := by
              intro S hS
              refine hmono_τ _ (MeasurableSpace.measurableSet_generateFrom
                ⟨(hsh_rec_m.comp hEnc_m) hS,
                 ⟨(fun y : DiskPair => y.1.record a (τ y.1)) ⁻¹' ((fun p => cis (sh_rec p)) ∘ fullRecordCode ⁻¹' S),
                  ⟨_, (hsh_rec_m.comp measurable_fullRecordCode) hS, rfl⟩, ?_⟩⟩)
              filter_upwards [hJ_reg, ae_of_ae_map measurable_fst.aemeasurable hτ.1.ae_eq_mk] with x hx htx
              change cis (sh_rec (enc_τ x)) ∈ S ↔ cis (sh_rec (fullRecordCode (x.1.record a (τ x.1)))) ∈ S
              dsimp only [enc_τ]; rw [decodeRadial_encode ⟨hx.2.2.1, hx.2.2.2⟩, ← htx]
            refine hsh_rec_mτ.stronglyMeasurable.aestronglyMeasurable.congr ?_
            filter_upwards [hsh_eq, hJ_reg, ae_of_ae_map measurable_fst.aemeasurable hτ.1.ae_eq_mk] with x hx hrx htx
            rw [hx]; dsimp only [enc_τ]; rw [decodeRadial_encode ⟨hrx.2.2.1, hrx.2.2.2⟩, ← htx]
          have hPiece_eq (k j : ℕ) :
              ∫ x in Piece k j, cis (x.2 (denseTest sb' j) + sh x) ∂J =
              ∫ x in Piece k j, cis (sh x) * charGaussian
                (against (x.1.survivorMean a q b C (τ x.1 + (r : ℝ≥0))) (denseTest sb' j))
                (greenCov (x.1.dom (τ x.1 + (r : ℝ≥0))) (denseTest sb' j) (denseTest sb' j)) ∂J := by
            have hfac : ∀ x, cis (x.2 (denseTest sb' j) + sh x) = cis (sh x) * cis (x.2 (denseTest sb' j)) := fun x => by
              unfold cis; rw [Complex.ofReal_add, add_mul, Complex.exp_add, mul_comm]
            simp_rw [hfac]
            have hY_int : Integrable (fun y : DiskPair => cis (y.2 (denseTest sb' j))) J :=
              (integrable_const (1 : ℝ)).mono' ((Continuous.measurable (by unfold cis; fun_prop)).comp
                ((N25_2.measurable_eval _).comp measurable_snd)).aestronglyMeasurable (ae_of_all _ fun _ => by simp [cis])
            have hProd_int : Integrable (fun y : DiskPair => (Piece k j).indicator (fun z => cis (sh z)) y * cis (y.2 (denseTest sb' j))) J :=
              (integrable_const (1 : ℝ)).mono'
                (((hsh_m.mono hmτr_le).indicator (hmτr_le _ (hPiece_m k j))).mul hY_int.aestronglyMeasurable)
                (ae_of_all _ fun y => by by_cases hy : y ∈ Piece k j <;> simp [hy, cis])
            have hLHS1 : ∫ x in Piece k j, cis (sh x) * cis (x.2 (denseTest sb' j)) ∂J =
                ∫ x, (Piece k j).indicator (fun z => cis (sh z)) x * cis (x.2 (denseTest sb' j)) ∂J := by
              rw [← integral_indicator (hmτr_le _ (hPiece_m k j))]
              exact integral_congr_ae (ae_of_all _ fun x => by by_cases hx : x ∈ Piece k j <;> simp [hx])
            rw [hLHS1, ← integral_condExp hmτr_le,
              integral_congr_ae (condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) (hsh_m.indicator (hPiece_m k j)) hProd_int hY_int)]
            rw [← integral_indicator (hmτr_le _ (hPiece_m k j))]
            refine integral_congr_ae ?_
            filter_upwards [hJ_tr (denseTest sb' j), hEbox_ae sb'] with x htr hEbx
            by_cases hx : x ∈ Piece k j
            · rw [indicator_of_mem hx, indicator_of_mem hx]
              have hsub : tsupport (denseTest sb' j : ℂ → ℝ) ⊆ x.1.dom (τ x.1 + (r : ℝ≥0)) :=
                (hdense_supp sb' j).trans (hEbx.mp hx.1.1.2.1)
              rw [htr hsub]
            · simp [hx]
          -- Sum over `j : ℕ` (countable disjoint partition of `Slice n`), then pass `k → ∞` by dominated convergence!
          have hk_eq (k : ℕ) :
              ∫ x in Slice n, cis (x.2 (denseTest sb' (idx k (enc_τ x))) + sh x) ∂J =
              ∫ x in Slice n, cis (sh x) * charGaussian
                (against (x.1.survivorMean a q b C (τ x.1 + (r : ℝ≥0))) (denseTest sb' (idx k (enc_τ x))))
                (greenCov (x.1.dom (τ x.1 + (r : ℝ≥0))) (denseTest sb' (idx k (enc_τ x))) (denseTest sb' (idx k (enc_τ x)))) ∂J := by
            have hP_union : (⋃ j : ℕ, Piece k j) = Slice n := by
              ext x; simp only [Piece, mem_iUnion, mem_inter_iff, mem_setOf_eq]
              exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨idx k (enc_τ x), h, rfl⟩⟩
            have hP_disj : Pairwise (Disjoint on Piece k) := fun i j hij => Set.disjoint_left.2 fun x hi hj => hij (hi.2.symm.trans hj.2)
            have hiL : IntegrableOn (fun x => cis (x.2 (denseTest sb' (idx k (enc_τ x))) + sh x)) (Slice n) J := by
              refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top J _)).mono' ?_ (ae_of_all _ fun _ => by simp [cis])
              have hm_p : Measurable fun x : DiskPair => x.2 (denseTest sb' (idx k (enc_τ x))) :=
                (measurable_from_prod_countable_right fun j : ℕ => N25_2.measurable_eval (denseTest sb' j)).comp
                  (((hidx_m k).comp hEnc_m).prodMk measurable_snd)
              exact (((Continuous.measurable (by unfold cis; fun_prop)).comp hm_p).aestronglyMeasurable.mul
                (hsh_m.mono hmτr_le)).congr (ae_of_all _ fun x => by
                  unfold cis; rw [Complex.ofReal_add, add_mul, Complex.exp_add]) |>.restrict
            have hiR : IntegrableOn (fun x => cis (sh x) * charGaussian
                (against (x.1.survivorMean a q b C (τ x.1 + (r : ℝ≥0))) (denseTest sb' (idx k (enc_τ x))))
                (greenCov (x.1.dom (τ x.1 + (r : ℝ≥0))) (denseTest sb' (idx k (enc_τ x))) (denseTest sb' (idx k (enc_τ x))))) (Slice n) J := by
              refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top J _)).mono' ?_ ?_
              · -- Measurable on each `Piece k j`, hence on `Slice n = ⋃ j, Piece k j`!
                have hmeas_j (j : ℕ) : AEStronglyMeasurable (fun x : DiskPair => cis (sh x) * charGaussian
                    (against (x.1.survivorMean a q b C (τ x.1 + (r : ℝ≥0))) (denseTest sb' j))
                    (greenCov (x.1.dom (τ x.1 + (r : ℝ≥0))) (denseTest sb' j) (denseTest sb' j))) (J.restrict (Piece k j)) := by
                  refine ((hsh_m.mono hmτr_le).mul (stronglyMeasurable_condExp (m := mτr) (μ := J)
                    (f := fun y : DiskPair => cis (y.2 (denseTest sb' j)))).mono hmτr_le |>.aestronglyMeasurable).restrict.congr ?_
                  filter_upwards [ae_restrict_of_ae (hJ_tr (denseTest sb' j)), ae_restrict_of_ae (hEbox_ae sb'),
                    ae_restrict_mem (hmτr_le _ (hPiece_m k j))] with x htr hEbx hx
                  rw [htr ((hdense_supp sb' j).trans (hEbx.mp hx.1.1.2.1))]
                rw [← hP_union]
                refine aestronglyMeasurable_iUnion_iff.2 fun j => ?_
                exact (hmeas_j j).congr (by filter_upwards [ae_restrict_mem (hmτr_le _ (hPiece_m k j))] with x hx; rw [hx.2])
              · filter_upwards [ae_restrict_of_ae hJ_reg] with x hx
                rw [norm_mul]; simp only [cis, Complex.norm_exp_ofReal_mul_I, one_mul]
                unfold charGaussian; rw [Complex.norm_exp]; simp [Complex.sub_re, Complex.mul_re]
                have h0 : 0 ≤ greenCov (x.1.dom (τ x.1 + (r : ℝ≥0))) (denseTest sb' (idx k (enc_τ x))) (denseTest sb' (idx k (enc_τ x))) :=
                  InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg
                    (RadGen.isOpen_radialDomain (contW hx.2.2.1 (τ x.1 + (r : ℝ≥0))))
                    (fun _ hz => RadSew.radialDomain_subset_D hz) _
                exact Real.exp_le_one_iff.2 (by linarith)
            rw [← hP_union, integral_iUnion (fun j => hmτr_le _ (hPiece_m k j)) hP_disj (hP_union ▸ hiL),
              integral_iUnion (fun j => hmτr_le _ (hPiece_m k j)) hP_disj (hP_union ▸ hiR)]
            refine tsum_congr fun j => ?_
            calc ∫ x in Piece k j, cis (x.2 (denseTest sb' (idx k (enc_τ x))) + sh x) ∂J
                = ∫ x in Piece k j, cis (x.2 (denseTest sb' j) + sh x) ∂J :=
                  setIntegral_congr_fun (hmτr_le _ (hPiece_m k j)) fun x hx => by rw [hx.2]
              _ = ∫ x in Piece k j, cis (sh x) * charGaussian
                    (against (x.1.survivorMean a q b C (τ x.1 + (r : ℝ≥0))) (denseTest sb' j))
                    (greenCov (x.1.dom (τ x.1 + (r : ℝ≥0))) (denseTest sb' j) (denseTest sb' j)) ∂J := hPiece_eq k j
              _ = _ := setIntegral_congr_fun (hmτr_le _ (hPiece_m k j)) fun x hx => by rw [hx.2]
          -- Pass `k → ∞` on both sides using `survivorMean_rechart_sew` + conformal invariance of `greenCov`!
          have hL_lim : Tendsto (fun k => ∫ x in Slice n, cis (x.2 (denseTest sb' (idx k (enc_τ x))) + sh x) ∂J)
              atTop (𝓝 (∫ x in Slice n, cis (x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2 φ) ∂J)) := by
            refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
              (fun k => (((Continuous.measurable (by unfold cis; fun_prop)).comp
                ((measurable_from_prod_countable_right fun j : ℕ => N25_2.measurable_eval (denseTest sb' j)).comp
                  (((hidx_m k).comp hEnc_m).prodMk measurable_snd))).aestronglyMeasurable.mul
                (hsh_m.mono hmτr_le)).congr (ae_of_all _ fun x => by
                  unfold cis; rw [Complex.ofReal_add, add_mul, Complex.exp_add]) |>.restrict)
              (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top J _))
              (fun _ => ae_of_all _ fun _ => by simp [cis]) ?_
            filter_upwards [ae_restrict_of_ae hJ_reg, ae_restrict_of_ae (ae_of_ae_map measurable_fst.aemeasurable hτ.1.ae_eq_mk),
              ae_restrict_mem (hmτr_le _ (hSlice_m n))] with x ⟨_, _, hWc, hVc⟩ htx hxS
            obtain ⟨ψ, -, hψ2, -, hψ_rech, -, -, -⟩ := hR hWc a q b C (τ x.1)
            have hT_eq : (TestFunction.ofSupportedInCLM ℝ (hboxK_sub sb') (Tbox sb' (enc_τ x)) : DiskTest) = ψ := by
              ext z
              have hcl : closure (range qd) ⊆ {w | Tbox sb' (enc_τ x) w = ψ w} :=
                closure_minimal (by
                  rintro _ ⟨j, rfl⟩
                  have h1 := mem_iInter.1 hxS.1.2.2 j
                  dsimp only [enc_τ] at h1 ⊢
                  rw [decodeRadial_encode ⟨hWc, hVc⟩, ← htx] at h1 ⊢
                  exact h1.symm.trans (hψ2 (qd j)))
                  (isClosed_eq (Tbox sb' (enc_τ x)).continuous ψ.continuous)
              exact hcl (TopologicalSpace.denseRange_denseSeq ℂ z)
            have hseq : Tendsto (fun k => denseTest sb' (idx k (enc_τ x))) atTop (𝓝 ψ) := by
              rw [← hT_eq]
              refine (TestFunction.ofSupportedInCLM ℝ (hboxK_sub sb')).continuous.continuousAt.tendsto.comp ?_
              rw [tendsto_iff_dist_tendsto_zero]
              exact squeeze_zero (fun _ => dist_nonneg) (fun k => (Nat.find_spec (hp k (enc_τ x))).le)
                (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
            rw [hψ_rech x.2]
            exact ((Continuous.tendsto (by unfold cis; fun_prop) _).comp
              ((((x.2.continuous.tendsto ψ).comp hseq).add tendsto_const_nhds)))
          have hR_lim : Tendsto (fun k => ∫ x in Slice n, cis (sh x) * charGaussian
                (against (x.1.survivorMean a q b C (τ x.1 + (r : ℝ≥0))) (denseTest sb' (idx k (enc_τ x))))
                (greenCov (x.1.dom (τ x.1 + (r : ℝ≥0))) (denseTest sb' (idx k (enc_τ x))) (denseTest sb' (idx k (enc_τ x)))) ∂J)
              atTop (𝓝 (∫ x in Slice n, charGaussian
                (against ((x.1.rest (τ x.1)).survivorMean (x.1.atCut a (τ x.1)) q b C (r : ℝ≥0)) φ)
                (greenCov ((x.1.rest (τ x.1)).dom (r : ℝ≥0)) φ φ) ∂J)) := by
            refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
              (fun k => by
                have hP_union : (⋃ j : ℕ, Piece k j) = Slice n := by
                  ext x; simp only [Piece, mem_iUnion, mem_inter_iff, mem_setOf_eq]
                  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨idx k (enc_τ x), h, rfl⟩⟩
                rw [← hP_union]
                refine aestronglyMeasurable_iUnion_iff.2 fun j => ?_
                refine (((hsh_m.mono hmτr_le).mul (stronglyMeasurable_condExp (m := mτr) (μ := J)
                  (f := fun y : DiskPair => cis (y.2 (denseTest sb' j)))).mono hmτr_le |>.aestronglyMeasurable).restrict).congr ?_
                filter_upwards [ae_restrict_of_ae (hJ_tr (denseTest sb' j)), ae_restrict_of_ae (hEbox_ae sb'),
                  ae_restrict_mem (hmτr_le _ (hPiece_m k j))] with x htr hEbx hx
                rw [hx.2, htr ((hdense_supp sb' j).trans (hEbx.mp hx.1.1.2.1))])
              (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top J _))
              (fun k => by
                filter_upwards [ae_restrict_of_ae hJ_reg] with x hx
                rw [norm_mul]; simp only [cis, Complex.norm_exp_ofReal_mul_I, one_mul]
                unfold charGaussian; rw [Complex.norm_exp]; simp [Complex.sub_re, Complex.mul_re]
                have h0 : 0 ≤ greenCov (x.1.dom (τ x.1 + (r : ℝ≥0))) (denseTest sb' (idx k (enc_τ x))) (denseTest sb' (idx k (enc_τ x))) :=
                  InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg
                    (RadGen.isOpen_radialDomain (contW hx.2.2.1 (τ x.1 + (r : ℝ≥0))))
                    (fun _ hz => RadSew.radialDomain_subset_D hz) _
                exact Real.exp_le_one_iff.2 (by linarith)) ?_
            filter_upwards [ae_restrict_of_ae hJ_reg, ae_restrict_of_ae (ae_of_ae_map measurable_fst.aemeasurable hτ.1.ae_eq_mk),
              ae_restrict_of_ae (hEbox_ae sb'), ae_restrict_mem (hmτr_le _ (hSlice_m n))]
              with x ⟨_, _, hWc, hVc⟩ htx hEbx hxS
            obtain ⟨ψ, -, hψ2, hψ_dom, hψ_rech, -, -, -⟩ := hR hWc a q b C (τ x.1)
            have hT_eq : (TestFunction.ofSupportedInCLM ℝ (hboxK_sub sb') (Tbox sb' (enc_τ x)) : DiskTest) = ψ := by
              ext z
              have hcl : closure (range qd) ⊆ {w | Tbox sb' (enc_τ x) w = ψ w} :=
                closure_minimal (by
                  rintro _ ⟨j, rfl⟩
                  have h1 := mem_iInter.1 hxS.1.2.2 j
                  dsimp only [enc_τ] at h1 ⊢
                  rw [decodeRadial_encode ⟨hWc, hVc⟩, ← htx] at h1 ⊢
                  exact h1.symm.trans (hψ2 (qd j)))
                  (isClosed_eq (Tbox sb' (enc_τ x)).continuous ψ.continuous)
              exact hcl (TopologicalSpace.denseRange_denseSeq ℂ z)
            have hseqX : Tendsto (fun k => TopologicalSpace.denseSeq X (idx k (enc_τ x))) atTop (𝓝 (Tbox sb' (enc_τ x))) := by
              rw [tendsto_iff_dist_tendsto_zero]
              exact squeeze_zero (fun _ => dist_nonneg) (fun k => (Nat.find_spec (hp k (enc_τ x))).le)
                (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
            have hdom_open : IsOpen (x.1.dom (τ x.1 + (r : ℝ≥0))) := RadGen.isOpen_radialDomain (contW hWc (τ x.1 + (r : ℝ≥0)))
            have hbox_sub : (boxK sb' : Set ℂ) ⊆ x.1.dom (τ x.1 + (r : ℝ≥0)) := hEbx.mp hxS.1.2.1
            have hlim_v := htendsto_greenCov_box hdom_open (fun _ hz => RadSew.radialDomain_subset_D hz) sb' hbox_sub hseqX
            rw [hT_eq] at hlim_v
            have hlim_m : Tendsto (fun k => against (x.1.survivorMean a q b C (τ x.1 + (r : ℝ≥0))) (denseTest sb' (idx k (enc_τ x))))
                atTop (𝓝 (against (x.1.survivorMean a q b C (τ x.1 + (r : ℝ≥0))) ψ)) := by
              -- `regular ⟨dom, open⟩ (survivorMean)` is a continuous linear functional on `𝓓^{⊤}_{boxK sb'}`!
              have hcont_sm : ContinuousOn (x.1.survivorMean a q b C (τ x.1 + (r : ℝ≥0))) (x.1.dom (τ x.1 + (r : ℝ≥0))) :=
                fun z hz => (survivorMean_harmonic x.1 hWc a q b C (τ x.1 + (r : ℝ≥0)) z hz).1.continuousAt.continuousWithinAt
              let W : Window := ⟨x.1.dom (τ x.1 + (r : ℝ≥0)), hdom_open⟩
              have hloc : LocallyIntegrableOn (x.1.survivorMean a q b C (τ x.1 + (r : ℝ≥0))) (points W) :=
                hcont_sm.locallyIntegrableOn hdom_open.measurableSet
              let T_sm : 𝓓^{⊤}_{boxK sb'}(ℂ, ℝ) →L[ℝ] ℝ :=
                (regular W (x.1.survivorMean a q b C (τ x.1 + (r : ℝ≥0)))).comp (TestFunction.ofSupportedInCLM ℝ hbox_sub)
              have hT_apply (g : 𝓓^{⊤}_{boxK sb'}(ℂ, ℝ)) : T_sm g =
                  against (x.1.survivorMean a q b C (τ x.1 + (r : ℝ≥0))) (TestFunction.ofSupportedInCLM ℝ (hboxK_sub sb') g) := by
                change regular W (x.1.survivorMean a q b C (τ x.1 + (r : ℝ≥0))) (TestFunction.ofSupportedInCLM ℝ hbox_sub g) = _
                rw [N25_2.regular_apply hloc]; rfl
              simpa only [hT_apply, hT_eq] using (T_sm.continuous.tendsto _).comp hseqX
            -- Identify the limit with `charGaussian (against ((rest τ).survivorMean (atCut a τ) r) φ) (greenCov ((rest τ).dom r) φ φ)`
            -- via `survivorMean_rechart_sew` and conformal invariance of `greenCov` under `x.1.inv (τ x.1)`!
            have hWs := contW hWc (τ x.1)
            have hWt := contW (hWc.comp (continuous_const.add continuous_id)) (r : ℝ≥0)
            have hdom_r_open : IsOpen ((x.1.rest (τ x.1)).dom (r : ℝ≥0)) := RadGen.isOpen_radialDomain hWt
            let U_r : TopologicalSpace.Opens ℂ := ⟨(x.1.rest (τ x.1)).dom (r : ℝ≥0), hdom_r_open⟩
            let V_r : TopologicalSpace.Opens ℂ := ⟨x.1.dom (τ x.1 + (r : ℝ≥0)), hdom_open⟩
            have hconf : IsConformalBijection (x.1.inv (τ x.1)) U_r V_r := by
              have hbij := RadGen.bijOn_radialInv hWs
              have hinv := RadGen.invOn_radial hWs
              refine ⟨(radialInv_differentiableOn hWs).mono fun _ hz => RadSew.radialDomain_subset_D hz,
                fun w hw => mem_radialDomain_add_iff.2 ⟨hbij.mapsTo (RadSew.radialDomain_subset_D hw),
                  (hinv.1 (RadSew.radialDomain_subset_D hw)).symm ▸ hw⟩,
                hbij.injOn.mono fun _ hz => RadSew.radialDomain_subset_D hz,
                fun z hz => ⟨x.1.g (τ x.1) z, (mem_radialDomain_add_iff.1 hz).2, hinv.2 (mem_radialDomain_add_iff.1 hz).1⟩⟩
            have hpsi_form := diskRechartTest_eq_formula hWc a q b C (τ x.1) φ ψ hψ_rech
            have hφ_sub_r : tsupport (φ : ℂ → ℝ) ⊆ (x.1.rest (τ x.1)).dom (r : ℝ≥0) := by
              intro w hw
              have hwD : w ∈ D := by simpa [dWin, win, isOpen_ball.interior_eq] using φ.tsupport_subset hw
              have hsub_tot : tsupport (ψ : ℂ → ℝ) ⊆ x.1.dom (τ x.1 + (r : ℝ≥0)) := by
                rw [← hT_eq]; exact (Tbox sb' (enc_τ x)).tsupport_subset.trans hbox_sub
              have hinv_ts : x.1.inv (τ x.1) w ∈ tsupport (ψ : ℂ → ℝ) := by
                by_contra hnot
                have hev := notMem_tsupport_iff_eventuallyEq.1 hnot
                have hcont_i : ContinuousAt (x.1.inv (τ x.1)) w :=
                  (radialInv_differentiableOn hWs).continuousOn.continuousAt (RadGen.isOpen_D.mem_nhds hwD)
                have hev_φ : (φ : ℂ → ℝ) =ᶠ[𝓝 w] 0 := by
                  filter_upwards [RadGen.isOpen_D.mem_nhds hwD, hcont_i.eventually hev] with u hu1 hu2
                  have hval := hpsi_form (x.1.inv (τ x.1) u)
                  rw [if_pos ((RadGen.bijOn_radialInv hWs).mapsTo hu1), (RadGen.invOn_radial hWs).1 hu1, hu2] at hval
                  have hne : deriv (x.1.g (τ x.1)) (x.1.inv (τ x.1) u) ≠ 0 := by
                    intro h0
                    have hev_id : (x.1.g (τ x.1) ∘ x.1.inv (τ x.1)) =ᶠ[𝓝 u] id :=
                      Filter.mem_of_superset (RadGen.isOpen_D.mem_nhds hu1) fun v hv => (RadGen.invOn_radial hWs).1 hv
                    have hd1 := hev_id.deriv_eq; rw [deriv_id''] at hd1
                    have hd2 := deriv_comp u (radialMap_deriv_inverse hWs ((RadGen.bijOn_radialInv hWs).mapsTo hu1)).differentiableAt
                      ((radialInv_differentiableOn hWs).differentiableAt (RadGen.isOpen_D.mem_nhds hu1))
                    rw [hd2, h0, zero_mul] at hd1; exact zero_ne_one hd1
                  exact (mul_eq_zero.1 hval.symm).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.2 hne))
                exact notMem_tsupport_iff_eventuallyEq.2 hev_φ hw
              have hmem := mem_radialDomain_add_iff.1 (hsub_tot hinv_ts)
              rwa [(RadGen.invOn_radial hWs).1 hwD] at hmem
            let φU : TestOn U_r := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ_sub_r⟩
            have hpush : (confPushTest hconf φU : ℂ → ℝ) = (ψ : ℂ → ℝ) := by
              ext z
              by_cases hz : z ∈ (V_r : Set ℂ)
              · have hz_dom : z ∈ x.1.dom (τ x.1) := (mem_radialDomain_add_iff.1 hz).1
                have hw_mem : x.1.g (τ x.1) z ∈ (U_r : Set ℂ) := (mem_radialDomain_add_iff.1 hz).2
                have hinv_on : Function.invFunOn (x.1.inv (τ x.1)) (U_r : Set ℂ) =ᶠ[𝓝 z] x.1.g (τ x.1) := by
                  refine Filter.mem_of_superset (V_r.isOpen.mem_nhds hz) fun u hu => ?_
                  have hu_dom : u ∈ x.1.dom (τ x.1) := (mem_radialDomain_add_iff.1 hu).1
                  have hu_mem : x.1.g (τ x.1) u ∈ (U_r : Set ℂ) := (mem_radialDomain_add_iff.1 hu).2
                  have h1 := hconf.2.injOn.leftInvOn_invFunOn hu_mem
                  rwa [(RadGen.invOn_radial hWs).2 hu_dom] at h1
                change SmallGammaGeodesics.CC.confPullFun (Function.invFunOn (x.1.inv (τ x.1)) (U_r : Set ℂ)) V_r φU z = _
                rw [SmallGammaGeodesics.CC.confPullFun, indicator_of_mem hz, hinv_on.self_of_nhds, hinv_on.deriv_eq,
                  hpsi_form z, if_pos hz_dom]; rfl
              · have h1 : confPushTest hconf φU z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz ((confPushTest hconf φU).tsupport_subset hm)
                have h2 : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (by rw [← hT_eq] at hm; exact hbox_sub ((Tbox sb' (enc_τ x)).tsupport_subset hm))
                rw [h1, h2]
            have hcov_sew : greenCov (x.1.dom (τ x.1 + (r : ℝ≥0))) ψ ψ = greenCov ((x.1.rest (τ x.1)).dom (r : ℝ≥0)) φ φ := by
              simpa [greenCov, hpush] using (zeroGFFTestCov_conformal hconf φU φU).symm
            have hmean_sew : against (x.1.survivorMean a q b C (τ x.1 + (r : ℝ≥0))) ψ + sh x =
                against ((x.1.rest (τ x.1)).survivorMean (x.1.atCut a (τ x.1)) q b C (r : ℝ≥0)) φ := by
              have hchg := integral_mul_confPushTest hconf φU (x.1.survivorMean a q b C (τ x.1 + (r : ℝ≥0)))
              have h1 : against (x.1.survivorMean a q b C (τ x.1 + (r : ℝ≥0))) ψ =
                  ∫ w, x.1.survivorMean a q b C (τ x.1 + (r : ℝ≥0)) (x.1.inv (τ x.1) w) * φ w := by
                unfold against; rw [← hpush]; exact hchg.symm
              rw [h1]; dsimp only [sh]; unfold against
              have hi1 : Integrable (fun w => x.1.survivorMean a q b C (τ x.1 + (r : ℝ≥0)) (x.1.inv (τ x.1) w) * φ w) := by
                have hcont : ContinuousOn (fun w => x.1.survivorMean a q b C (τ x.1 + (r : ℝ≥0)) (x.1.inv (τ x.1) w)) (U_r : Set ℂ) :=
                  (fun z hz => (survivorMean_harmonic x.1 hWc a q b C (τ x.1 + (r : ℝ≥0)) z hz).1.continuousAt.continuousWithinAt).comp
                    hconf.1.continuousOn hconf.2.mapsTo
                exact N4_1.integrable_mul_test_locW (hcont.locallyIntegrableOn hdom_r_open.measurableSet) φU
              have hi2 : Integrable (fun w => diskRechartShift x.1 a q b (τ x.1) w * φ w) := by
                have hloc : LocallyIntegrableOn (diskRechartShift x.1 a q b (τ x.1)) (points dWin) := by
                  -- `diskRechartShift` is harmonic (hence continuous) on `D`!
                  have hlr := (logRatio_radialInv hWs).1.continuousOn
                  have hld := (radialInv_logDeriv_spec hWs).1.continuousOn
                  exact ((((Complex.continuous_im.comp_continuousOn hlr).const_mul _).sub
                    ((Complex.continuous_im.comp_continuousOn hld).const_mul _)).add
                    ((Complex.continuous_re.comp_continuousOn hlr).const_mul _)).locallyIntegrableOn
                    RadGen.isOpen_D.measurableSet
                exact N4_1.integrable_mul_test_locW hloc φ
              rw [← integral_add hi1 hi2]
              refine integral_congr_ae (ae_of_all _ fun w => ?_)
              by_cases hw0 : φ w = 0
              · simp [hw0]
              · rw [← add_mul, survivorMean_rechart_sew hWc a q b C (τ x.1) (r : ℝ≥0) (hφ_sub_r (subset_tsupport _ hw0))]
            have hcg_lim : Tendsto (fun k => cis (sh x) * charGaussian
                  (against (x.1.survivorMean a q b C (τ x.1 + (r : ℝ≥0))) (denseTest sb' (idx k (enc_τ x))))
                  (greenCov (x.1.dom (τ x.1 + (r : ℝ≥0))) (denseTest sb' (idx k (enc_τ x))) (denseTest sb' (idx k (enc_τ x)))))
                atTop (𝓝 (cis (sh x) * charGaussian (against (x.1.survivorMean a q b C (τ x.1 + (r : ℝ≥0))) ψ)
                  (greenCov (x.1.dom (τ x.1 + (r : ℝ≥0))) ψ ψ))) := by
              refine tendsto_const_nhds.mul ?_
              unfold charGaussian
              exact Complex.continuous_exp.continuousAt.tendsto.comp
                ((tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_m)).sub
                  ((Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_v).div_const 2))
            have htarget : cis (sh x) * charGaussian (against (x.1.survivorMean a q b C (τ x.1 + (r : ℝ≥0))) ψ)
                  (greenCov (x.1.dom (τ x.1 + (r : ℝ≥0))) ψ ψ) =
                charGaussian (against ((x.1.rest (τ x.1)).survivorMean (x.1.atCut a (τ x.1)) q b C (r : ℝ≥0)) φ)
                  (greenCov ((x.1.rest (τ x.1)).dom (r : ℝ≥0)) φ φ) := by
              rw [hcov_sew, ← hmean_sew]; unfold cis charGaussian
              rw [← Complex.exp_add]; congr 1; push_cast; ring
            rwa [htarget] at hcg_lim
          exact tendsto_nhds_unique (hL_lim.congr hk_eq) hR_lim
        -- Sum `hSlice_eq n` over `n : ℕ` using `integral_iUnion` and `hSlice_union`, `hEbase_ae`, `hUnion_ae`!
        have hSet_ae : (⋃ n : ℕ, Slice n) =ᵐ[J]
            {x : DiskPair | x.1.record a (τ x.1) ∈ U₁ ∧
              fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0)) ∈ C₂ ∧
              tsupport (φ : ℂ → ℝ) ⊆ (x.1.rest (τ x.1)).dom (r : ℝ≥0)} := by
          rw [hSlice_union]
          filter_upwards [hEbase_ae, hUnion_ae] with x h1 h2
          simp only [mem_inter_iff, mem_setOf_eq, eq_iff_iff] at h1 h2 ⊢
          exact ⟨fun ⟨ha1, ha2⟩ => ⟨(h1.1 ha1).1, (h1.1 ha1).2, h2.1 ha2⟩,
            fun ⟨ha1, ha2, ha3⟩ => ⟨h1.2 ⟨ha1, ha2⟩, h2.2 ha3⟩⟩
        rw [← setIntegral_congr_set hSet_ae, ← setIntegral_congr_set hSet_ae]
        have hiL : IntegrableOn (fun x : DiskPair => cis (x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2 φ)) (⋃ n, Slice n) J :=
          (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top J _)).mono'
            ((Continuous.measurable (by unfold cis; fun_prop)).comp
              ((N25_2.measurable_eval φ).comp (hGiven.2.1.snd))).aestronglyMeasurable.restrict
            (ae_of_all _ fun _ => by simp [cis])
        have hiR : IntegrableOn (fun x : DiskPair => charGaussian
            (against ((x.1.rest (τ x.1)).survivorMean (x.1.atCut a (τ x.1)) q b C (r : ℝ≥0)) φ)
            (greenCov ((x.1.rest (τ x.1)).dom (r : ℝ≥0)) φ φ)) (⋃ n, Slice n) J := by
          refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top J _)).mono' ?_ ?_
          · have hcode_m : Measurable (fun x : DiskPair =>
                diskSurvivorCharCode q b C φ ((decodeRadial (encodeRadial x.1)).atCut a (hτ.1.mk τ x.1))
                  (fullRecordCode (((decodeRadial (encodeRadial x.1)).rest (hτ.1.mk τ x.1)).record
                    ((decodeRadial (encodeRadial x.1)).atCut a (hτ.1.mk τ x.1)) (r : ℝ≥0)))) := by
              have hcut_m : Measurable fun x : DiskPair => (decodeRadial (encodeRadial x.1)).atCut a (hτ.1.mk τ x.1) :=
                (measurable_snd.comp measurable_snd).comp
                  ((measurable_record_eval a).comp ((measurable_encodeRadial.comp measurable_fst).prodMk (hτ.1.measurable_mk.comp measurable_fst)))
              have hrest_c : Measurable fun x : DiskPair => encodeRadial ((decodeRadial (encodeRadial x.1)).rest (hτ.1.mk τ x.1)) :=
                measurable_encodeRadial.comp (measurable_restRadial_eval.comp
                  ((measurable_encodeRadial.comp measurable_fst).prodMk (hτ.1.measurable_mk.comp measurable_fst)))
              have hrec_r : Measurable fun x : DiskPair => fullRecordCode (((decodeRadial (encodeRadial x.1)).rest (hτ.1.mk τ x.1)).record
                  ((decodeRadial (encodeRadial x.1)).atCut a (hτ.1.mk τ x.1)) (r : ℝ≥0)) := by
                have hcont_rest (x : DiskPair) :
                    Continuous ((decodeRadial (encodeRadial x.1)).rest (hτ.1.mk τ x.1)).W ∧
                    ∀ i, Continuous (((decodeRadial (encodeRadial x.1)).rest (hτ.1.mk τ x.1)).V i) :=
                  ⟨(continuous_decodeAngle _).comp (continuous_const.add continuous_id),
                    fun i => (continuous_decodeAngle _).comp (continuous_const.add continuous_id)⟩
                have hpast_r : Measurable fun x : DiskPair => ((decodeRadial (encodeRadial x.1)).rest (hτ.1.mk τ x.1)).past (r : ℝ≥0) := by
                  have h1 := measurable_fst.comp (measurable_snd.comp ((measurable_record_eval a).comp (hrest_c.prodMk measurable_const)))
                  exact h1.congr (funext fun x => by
                    change (decodeRadial (encodeRadial ((decodeRadial (encodeRadial x.1)).rest (hτ.1.mk τ x.1)))).past (r : ℝ≥0) = _
                    rw [decodeRadial_encode (hcont_rest x)])
                have hcut2 : Measurable fun x : DiskPair => (decodeRadial (encodeRadial x.1)).atCut a (hτ.1.mk τ x.1 + (r : ℝ≥0)) :=
                  (measurable_snd.comp measurable_snd).comp
                    ((measurable_record_eval a).comp ((measurable_encodeRadial.comp measurable_fst).prodMk
                      ((hτ.1.measurable_mk.comp measurable_fst).add measurable_const)))
                exact (measurable_fullRecordCode.comp (measurable_const.prodMk (hpast_r.prodMk hcut2))).congr
                  (funext fun x => by
                    congr 1; refine Prod.ext rfl (Prod.ext rfl ?_)
                    simp [Radial.atCut, Radial.rest, add_assoc])
              have hcut_eq_m : Measurable fun x : DiskPair => (decodeRadial (encodeRadial x.1)).atCut a (hτ.1.mk τ x.1) := hcut_m
              exact (measurable_diskSurvivorCharCode q b C φ).comp (hcut_eq_m.prodMk hrec_r)
            refine (hcode_m.aestronglyMeasurable.restrict).congr ?_
            filter_upwards [ae_restrict_of_ae hJ_reg, ae_restrict_of_ae (ae_of_ae_map measurable_fst.aemeasurable hτ.1.ae_eq_mk),
              ae_restrict_mem (MeasurableSet.iUnion fun n => hmτr_le _ (hSlice_m n)),
              ae_restrict_of_ae hSet_ae] with x ⟨_, _, hWc, hVc⟩ htx hxU hSae
            have hx_in : tsupport (φ : ℂ → ℝ) ⊆ (x.1.rest (τ x.1)).dom (r : ℝ≥0) := (hSae.1 hxU).2.2
            have hW_rest : Continuous (x.1.rest (τ x.1)).W := hWc.comp (continuous_const.add continuous_id)
            rw [decodeRadial_encode ⟨hWc, hVc⟩, ← htx]
            exact diskSurvivorCharCode_eq hW_rest hx_in
          · filter_upwards [ae_restrict_of_ae hJ_reg] with x hx
            unfold charGaussian; rw [Complex.norm_exp]; simp [Complex.sub_re, Complex.mul_re]
            have h0 : 0 ≤ greenCov ((x.1.rest (τ x.1)).dom (r : ℝ≥0)) φ φ :=
              InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg
                (RadGen.isOpen_radialDomain (contW (hx.2.2.1.comp (continuous_const.add continuous_id)) (r : ℝ≥0)))
                (fun _ hz => RadSew.radialDomain_subset_D hz) φ
            exact Real.exp_le_one_iff.2 (by linarith)
        rw [integral_iUnion (fun n => hmτr_le _ (hSlice_m n)) hSlice_disj hiL,
          integral_iUnion (fun n => hmτr_le _ (hSlice_m n)) hSlice_disj hiR]
        exact tsum_congr hSlice_eq
      -- Disintegrate `hInt_J` via `hcomp : J.map (record a τ, restartPair) = μ.compProd κ` for every `C₂ ∈ 𝒞_code`!
      have hFiber_C2 : ∀ C₂ ∈ 𝒞_code, ∀ᵐ z ∂μ,
          ∫ y in {y : DiskPair | fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) ∈ C₂ ∧ tsupport (φ : ℂ → ℝ) ⊆ y.1.dom (r : ℝ≥0)},
            cis (y.2 φ) ∂K z =
          ∫ y in {y : DiskPair | fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) ∈ C₂ ∧ tsupport (φ : ℂ → ℝ) ⊆ y.1.dom (r : ℝ≥0)},
            charGaussian (against (y.1.survivorMean z.2.2 q b C (r : ℝ≥0)) φ) (greenCov (y.1.dom (r : ℝ≥0)) φ φ) ∂K z := by
        intro C₂ hC₂
        have hC₂m : MeasurableSet C₂ := h𝒞_meas C₂ hC₂
        -- Both sides are `μ`-integrable functions of `z` with equal set integrals over EVERY measurable `U₁ ⊆ RMk.Rec`!
        let Edom_code : Set FullRecCode :=
          {rc : FullRecCode | tsupport (φ : ℂ → ℝ) ⊆ radialDomain (decodeAngle rc.2.1.1) (r : ℝ≥0)}
        have hEdom_code_m : MeasurableSet Edom_code :=
          (measurable_fst.comp (measurable_fst.comp measurable_snd))
            (measurableSet_subset_radialDomain (r : ℝ≥0) (tsupport (φ : ℂ → ℝ)) φ.hasCompactSupport.isCompact)
        let yRec (p : RMk.Rec × DiskPair) : FullRecCode :=
          fullRecordCode ((decodeRadial (encodeRadial p.2.1)).record p.1.2.2 (r : ℝ≥0))
        have hyRec_m : Measurable yRec := by
          have h1 : Measurable fun p : RMk.Rec × DiskPair => ((decodeRadial (encodeRadial p.2.1)).past (r : ℝ≥0)) :=
            (measurable_fst.comp (measurable_snd.comp ((measurable_record_eval a).comp
              ((measurable_encodeRadial.comp (measurable_fst.comp measurable_snd)).prodMk measurable_const))))
          have h2 : Measurable fun p : RMk.Rec × DiskPair => (decodeRadial (encodeRadial p.2.1)).atCut p.1.2.2 (r : ℝ≥0) := by
            have hw := measurable_decodeRadial_W.comp ((measurable_encodeRadial.comp (measurable_fst.comp measurable_snd)).prodMk measurable_const)
            have hword_m : Measurable fun p : RMk.Rec × DiskPair => p.1.2.2 := measurable_snd.comp (measurable_snd.comp measurable_fst)
            refine measurable_comap_iff.2 (hw.prodMk (measurable_comap_iff.2 (measurable_pi_lambda _ fun i => ?_)))
            have hgi := (IGBlueprint.Lib.RMk.measurable_getElem i).comp hword_m
            have hVi := (measurable_decodeRadial_V i).comp ((measurable_encodeRadial.comp (measurable_fst.comp measurable_snd)).prodMk measurable_const)
            have hmap_m : Measurable fun q : Option (ℝ × ℝ × ℤ) × ℝ =>
                q.1.map fun t : ℝ × ℝ × ℤ => (q.2, t.2.1, t.2.2) := by
              intro S hS
              have hpre : (fun q : Option (ℝ × ℝ × ℤ) × ℝ => q.1.map fun t => (q.2, t.2.1, t.2.2)) ⁻¹' S =
                  (if (none : Option (ℝ × ℝ × ℤ)) ∈ S then {q | q.1 = none} else ∅) ∪
                  ({q | q.1 ≠ none} ∩ (fun q : Option (ℝ × ℝ × ℤ) × ℝ =>
                    (q.2, (q.1.getD (0, 0, 0)).2.1, (q.1.getD (0, 0, 0)).2.2)) ⁻¹' (some ⁻¹' S)) := by
                ext ⟨o, v⟩; cases o with
                | none => by_cases hn : (none : Option (ℝ × ℝ × ℤ)) ∈ S <;> simp [hn]
                | some t => by_cases hn : (none : Option (ℝ × ℝ × ℤ)) ∈ S <;> simp [hn]
              rw [hpre]
              have hnone_m : MeasurableSet {q : Option (ℝ × ℝ × ℤ) × ℝ | q.1 = none} :=
                measurable_fst (MeasurableSpace.measurableSet_generateFrom (mem_insert _ _))
              have hsome_m : MeasurableSet (some ⁻¹' S) := IGBlueprint.Lib.RMk.measurable_some' measurable_id hS
              have hget_m : Measurable fun q : Option (ℝ × ℝ × ℤ) × ℝ =>
                  (q.2, (q.1.getD (0, 0, 0)).2.1, (q.1.getD (0, 0, 0)).2.2) :=
                measurable_snd.prodMk ((measurable_fst.comp (measurable_snd.comp ((measurable_option_getD (0, 0, 0)).comp measurable_fst))).prodMk
                  (measurable_snd.comp (measurable_snd.comp ((measurable_option_getD (0, 0, 0)).comp measurable_fst))))
              refine MeasurableSet.union (by split_ifs; exact hnone_m; exact MeasurableSet.empty)
                (hnone_m.compl.inter (hget_m hsome_m))
            refine (hmap_m.comp (hgi.prodMk hVi)).congr (funext fun p => ?_)
            simp only [Function.comp_apply, Radial.atCut, List.getElem?_mapIdx, Option.map_map]
            cases h : p.1.2.2.data[i]? <;> rfl
          exact measurable_fullRecordCode.comp (measurable_const.prodMk (h1.prodMk h2))
        let gL0 (p : RMk.Rec × DiskPair) : ℂ :=
          if yRec p ∈ C₂ ∧ yRec p ∈ Edom_code then cis (p.2.2 φ) else 0
        let gR0 (p : RMk.Rec × DiskPair) : ℂ :=
          if yRec p ∈ C₂ ∧ yRec p ∈ Edom_code then diskSurvivorCharCode q b C φ p.1.2.2 (yRec p) else 0
        have hS0_m : MeasurableSet {p : RMk.Rec × DiskPair | yRec p ∈ C₂ ∧ yRec p ∈ Edom_code} :=
          (hyRec_m hC₂m).inter (hyRec_m hEdom_code_m)
        have hgL0_m : Measurable gL0 :=
          Measurable.ite hS0_m ((Continuous.measurable (by unfold cis; fun_prop)).comp
            ((N25_2.measurable_eval φ).comp (measurable_snd.comp measurable_snd))) measurable_const
        have hgR0_m : Measurable gR0 :=
          Measurable.ite hS0_m ((measurable_diskSurvivorCharCode q b C φ).comp
            ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk hyRec_m)) measurable_const
        let fL (z : RMk.Rec) : ℂ :=
          ∫ y in {y : DiskPair | fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) ∈ C₂ ∧ tsupport (φ : ℂ → ℝ) ⊆ y.1.dom (r : ℝ≥0)},
            cis (y.2 φ) ∂K z
        let fR (z : RMk.Rec) : ℂ :=
          ∫ y in {y : DiskPair | fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) ∈ C₂ ∧ tsupport (φ : ℂ → ℝ) ⊆ y.1.dom (r : ℝ≥0)},
            charGaussian (against (y.1.survivorMean z.2.2 q b C (r : ℝ≥0)) φ) (greenCov (y.1.dom (r : ℝ≥0)) φ φ) ∂K z
        let fL0 (z : RMk.Rec) : ℂ := ∫ y, gL0 (z, y) ∂κ z
        let fR0 (z : RMk.Rec) : ℂ := ∫ y, gR0 (z, y) ∂κ z
        have hfL0_sm : StronglyMeasurable fL0 :=
          hgL0_m.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)
        have hfR0_sm : StronglyMeasurable fR0 :=
          hgR0_m.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)
        have hcont_K : ∀ᵐ z ∂μ, ∀ᵐ y ∂K z, Continuous y.1.W ∧ ∀ i, Continuous (y.1.V i) := by
          filter_upwards [hLegal_ae, hFst_ae] with z hzL hzF
          obtain ⟨e, F, X', B', hSDE, hXm, hlaw⟩ := Classical.epsilon_spec ((n21_1 q b C hq).1 z.2.2 hzL.1).2.1.exists
          have h1 : ∀ᵐ u ∂radial q (b / Real.sqrt q) z.2.2, Continuous u.W ∧ ∀ i, Continuous (u.V i) := by
            rw [← hlaw, ae_map_iff hXm IGBlueprint.Lib.RadTransfer.measurableSet_cont]
            filter_upwards [hSDE.2.2.2.2] with ω hs; exact ⟨hs.1.1, hs.1.2.1⟩
          exact ae_of_ae_map measurable_fst.aemeasurable (hzF.symm ▸ h1)
        have hfL_ae : fL =ᵐ[μ] fL0 := by
          filter_upwards [hcont_K, hκK] with z hcz hκz
          dsimp only [fL, fL0]; rw [hκz]
          have hset_eq : (fun y : DiskPair =>
              ({y : DiskPair | fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) ∈ C₂ ∧
                tsupport (φ : ℂ → ℝ) ⊆ y.1.dom (r : ℝ≥0)} : Set DiskPair).indicator (fun y => cis (y.2 φ)) y) =ᵐ[K z]
              fun y => gL0 (z, y) := by
            filter_upwards [hcz] with y ⟨hWc, hVc⟩
            have hyr : yRec (z, y) = fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) := by
              dsimp only [yRec]; rw [decodeRadial_encode ⟨hWc, hVc⟩]
            have hdom_iff : yRec (z, y) ∈ Edom_code ↔ tsupport (φ : ℂ → ℝ) ⊆ y.1.dom (r : ℝ≥0) := by
              rw [hyr]; dsimp only [Edom_code, mem_setOf_eq]
              have hWeq : EqOn (decodeAngle (fullRecordCode (y.1.record z.2.2 (r : ℝ≥0))).2.1.1) y.1.W (Icc 0 (r : ℝ≥0)) := fun s hs => by
                change decodeAngle (InteractingSLE.Sec2.Assembly.enc (fun v => y.1.W (min (r : ℝ≥0) v))) s = y.1.W s
                rw [decodeAngle_enc (hWc.comp (continuous_const.min continuous_id)), min_eq_right hs.2]
              have hdeq : radialDomain (decodeAngle (fullRecordCode (y.1.record z.2.2 (r : ℝ≥0))).2.1.1) (r : ℝ≥0) = y.1.dom (r : ℝ≥0) := by
                ext w; exact ⟨fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver fun s hs => hWeq ⟨bot_le, hs⟩).1 hγ⟩,
                  fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver fun s hs => hWeq ⟨bot_le, hs⟩).2 hγ⟩⟩
              rw [hdeq]
            dsimp only [gL0]; rw [hdom_iff, hyr]
            by_cases h : fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) ∈ C₂ ∧ tsupport (φ : ℂ → ℝ) ⊆ y.1.dom (r : ℝ≥0) <;>
              simp [indicator, h]
          have hmS : NullMeasurableSet {y : DiskPair | fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) ∈ C₂ ∧
              tsupport (φ : ℂ → ℝ) ⊆ y.1.dom (r : ℝ≥0)} (K z) := by
            refine NullMeasurableSet.congr ((hyRec_m.comp (measurable_const.prodMk measurable_id)) (hC₂m.inter hEdom_code_m)).nullMeasurableSet ?_
            filter_upwards [hcz] with y ⟨hWc, hVc⟩
            have hyr : yRec (z, y) = fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) := by
              dsimp only [yRec]; rw [decodeRadial_encode ⟨hWc, hVc⟩]
            have hWeq : EqOn (decodeAngle (fullRecordCode (y.1.record z.2.2 (r : ℝ≥0))).2.1.1) y.1.W (Icc 0 (r : ℝ≥0)) := fun s hs => by
              change decodeAngle (InteractingSLE.Sec2.Assembly.enc (fun v => y.1.W (min (r : ℝ≥0) v))) s = y.1.W s
              rw [decodeAngle_enc (hWc.comp (continuous_const.min continuous_id)), min_eq_right hs.2]
            have hdeq : radialDomain (decodeAngle (fullRecordCode (y.1.record z.2.2 (r : ℝ≥0))).2.1.1) (r : ℝ≥0) = y.1.dom (r : ℝ≥0) := by
              ext w; exact ⟨fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver fun s hs => hWeq ⟨bot_le, hs⟩).1 hγ⟩,
                fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver fun s hs => hWeq ⟨bot_le, hs⟩).2 hγ⟩⟩
            simp [mem_preimage, mem_inter_iff, Edom_code, hyr, hdeq]
          rw [← integral_indicator₀ hmS, integral_congr_ae hset_eq]
        have hfR_ae : fR =ᵐ[μ] fR0 := by
          filter_upwards [hcont_K, hκK] with z hcz hκz
          dsimp only [fR, fR0]; rw [hκz]
          have hset_eq : (fun y : DiskPair =>
              ({y : DiskPair | fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) ∈ C₂ ∧
                tsupport (φ : ℂ → ℝ) ⊆ y.1.dom (r : ℝ≥0)} : Set DiskPair).indicator
                (fun y => charGaussian (against (y.1.survivorMean z.2.2 q b C (r : ℝ≥0)) φ) (greenCov (y.1.dom (r : ℝ≥0)) φ φ)) y) =ᵐ[K z]
              fun y => gR0 (z, y) := by
            filter_upwards [hcz] with y ⟨hWc, hVc⟩
            have hyr : yRec (z, y) = fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) := by
              dsimp only [yRec]; rw [decodeRadial_encode ⟨hWc, hVc⟩]
            have hWeq : EqOn (decodeAngle (fullRecordCode (y.1.record z.2.2 (r : ℝ≥0))).2.1.1) y.1.W (Icc 0 (r : ℝ≥0)) := fun s hs => by
              change decodeAngle (InteractingSLE.Sec2.Assembly.enc (fun v => y.1.W (min (r : ℝ≥0) v))) s = y.1.W s
              rw [decodeAngle_enc (hWc.comp (continuous_const.min continuous_id)), min_eq_right hs.2]
            have hdeq : radialDomain (decodeAngle (fullRecordCode (y.1.record z.2.2 (r : ℝ≥0))).2.1.1) (r : ℝ≥0) = y.1.dom (r : ℝ≥0) := by
              ext w; exact ⟨fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver fun s hs => hWeq ⟨bot_le, hs⟩).1 hγ⟩,
                fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver fun s hs => hWeq ⟨bot_le, hs⟩).2 hγ⟩⟩
            dsimp only [gR0]; rw [hyr]; simp only [Edom_code, mem_setOf_eq, hdeq]
            by_cases h : fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) ∈ C₂ ∧ tsupport (φ : ℂ → ℝ) ⊆ y.1.dom (r : ℝ≥0)
            · rw [indicator_of_mem h, if_pos h, diskSurvivorCharCode_eq hWc h.2]
            · rw [indicator_of_notMem h, if_neg h]
          have hmS : NullMeasurableSet {y : DiskPair | fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) ∈ C₂ ∧
              tsupport (φ : ℂ → ℝ) ⊆ y.1.dom (r : ℝ≥0)} (K z) := by
            refine NullMeasurableSet.congr ((hyRec_m.comp (measurable_const.prodMk measurable_id)) (hC₂m.inter hEdom_code_m)).nullMeasurableSet ?_
            filter_upwards [hcz] with y ⟨hWc, hVc⟩
            have hyr : yRec (z, y) = fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) := by
              dsimp only [yRec]; rw [decodeRadial_encode ⟨hWc, hVc⟩]
            have hWeq : EqOn (decodeAngle (fullRecordCode (y.1.record z.2.2 (r : ℝ≥0))).2.1.1) y.1.W (Icc 0 (r : ℝ≥0)) := fun s hs => by
              change decodeAngle (InteractingSLE.Sec2.Assembly.enc (fun v => y.1.W (min (r : ℝ≥0) v))) s = y.1.W s
              rw [decodeAngle_enc (hWc.comp (continuous_const.min continuous_id)), min_eq_right hs.2]
            have hdeq : radialDomain (decodeAngle (fullRecordCode (y.1.record z.2.2 (r : ℝ≥0))).2.1.1) (r : ℝ≥0) = y.1.dom (r : ℝ≥0) := by
              ext w; exact ⟨fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver fun s hs => hWeq ⟨bot_le, hs⟩).1 hγ⟩,
                fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver fun s hs => hWeq ⟨bot_le, hs⟩).2 hγ⟩⟩
            simp [mem_preimage, mem_inter_iff, Edom_code, hyr, hdeq]
          rw [← integral_indicator₀ hmS, integral_congr_ae hset_eq]
        -- Apply `ae_eq_of_forall_setIntegral_eq_of_sigmaFinite` to `fL0` and `fR0` via `Measure.integral_compProd` and `hInt_J`!
        have hset0 (U₁ : Set RMk.Rec) (hU₁ : MeasurableSet U₁) : ∫ z in U₁, fL0 z ∂μ = ∫ z in U₁, fR0 z ∂μ := by
          let gL (p : RMk.Rec × DiskPair) : ℂ := if p.1 ∈ U₁ then gL0 p else 0
          let gR (p : RMk.Rec × DiskPair) : ℂ := if p.1 ∈ U₁ then gR0 p else 0
          have hgL_m : Measurable gL := Measurable.ite (measurable_fst hU₁) hgL0_m measurable_const
          have hgR_m : Measurable gR := Measurable.ite (measurable_fst hU₁) hgR0_m measurable_const
          have hgL_int : Integrable gL (μ.compProd κ) :=
            (integrable_const (1 : ℝ)).mono' hgL_m.aestronglyMeasurable
              (ae_of_all _ fun p => by dsimp only [gL, gL0]; split_ifs <;> simp [cis])
          have hgR_int : Integrable gR (μ.compProd κ) :=
            (integrable_const (1 : ℝ)).mono' hgR_m.aestronglyMeasurable
              (ae_of_all _ fun p => by
                dsimp only [gR, gR0]; split_ifs
                · exact norm_diskSurvivorCharCode_le_one _ _ _ _ _ _
                · simp
                · simp)
          have h1 : ∫ z in U₁, fL0 z ∂μ = ∫ p, gL p ∂(μ.compProd κ) := by
            rw [Measure.integral_compProd hgL_int, ← integral_indicator hU₁]
            refine integral_congr_ae (ae_of_all _ fun z => ?_)
            by_cases hz : z ∈ U₁ <;> simp [indicator, hz, gL, fL0]
          have h2 : ∫ z in U₁, fR0 z ∂μ = ∫ p, gR p ∂(μ.compProd κ) := by
            rw [Measure.integral_compProd hgR_int, ← integral_indicator hU₁]
            refine integral_congr_ae (ae_of_all _ fun z => ?_)
            by_cases hz : z ∈ U₁ <;> simp [indicator, hz, gR, fR0]
          rw [h1, h2, ← hcomp, integral_map (hGiven.1.prodMk hGiven.2.1) hgL_m.aestronglyMeasurable,
            integral_map (hGiven.1.prodMk hGiven.2.1) hgR_m.aestronglyMeasurable]
          have hJ_L : (fun x : DiskPair => gL (x.1.record a (τ x.1), restartPair a q b τ x)) =ᵐ[J]
              ({x : DiskPair | x.1.record a (τ x.1) ∈ U₁ ∧
                fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0)) ∈ C₂ ∧
                tsupport (φ : ℂ → ℝ) ⊆ (x.1.rest (τ x.1)).dom (r : ℝ≥0)} : Set DiskPair).indicator
                (fun x => cis (x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2 φ)) := by
            filter_upwards [hJ_reg] with x ⟨_, _, hWc, hVc⟩
            have hW_rest : Continuous (x.1.rest (τ x.1)).W := hWc.comp (continuous_const.add continuous_id)
            have hV_rest : ∀ i, Continuous ((x.1.rest (τ x.1)).V i) := fun i => (hVc i).comp (continuous_const.add continuous_id)
            have hyr : yRec (x.1.record a (τ x.1), restartPair a q b τ x) =
                fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0)) := by
              dsimp only [yRec, restartPair]; rw [decodeRadial_encode ⟨hW_rest, hV_rest⟩]; rfl
            have hWeq : EqOn (decodeAngle (fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0))).2.1.1)
                (x.1.rest (τ x.1)).W (Icc 0 (r : ℝ≥0)) := fun s hs => by
              change decodeAngle (InteractingSLE.Sec2.Assembly.enc (fun v => (x.1.rest (τ x.1)).W (min (r : ℝ≥0) v))) s = (x.1.rest (τ x.1)).W s
              rw [decodeAngle_enc (hW_rest.comp (continuous_const.min continuous_id)), min_eq_right hs.2]
            have hdeq : radialDomain (decodeAngle (fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0))).2.1.1) (r : ℝ≥0) =
                (x.1.rest (τ x.1)).dom (r : ℝ≥0) := by
              ext w; exact ⟨fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver fun s hs => hWeq ⟨bot_le, hs⟩).1 hγ⟩,
                fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver fun s hs => hWeq ⟨bot_le, hs⟩).2 hγ⟩⟩
            dsimp only [gL, gL0]; rw [hyr]; simp only [Edom_code, mem_setOf_eq, hdeq, restartPair]
            by_cases h1 : x.1.record a (τ x.1) ∈ U₁ <;>
              by_cases h2 : fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0)) ∈ C₂ ∧
                tsupport (φ : ℂ → ℝ) ⊆ (x.1.rest (τ x.1)).dom (r : ℝ≥0) <;>
              simp [indicator, h1, h2]
          have hJ_R : (fun x : DiskPair => gR (x.1.record a (τ x.1), restartPair a q b τ x)) =ᵐ[J]
              ({x : DiskPair | x.1.record a (τ x.1) ∈ U₁ ∧
                fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0)) ∈ C₂ ∧
                tsupport (φ : ℂ → ℝ) ⊆ (x.1.rest (τ x.1)).dom (r : ℝ≥0)} : Set DiskPair).indicator
                (fun x => charGaussian (against ((x.1.rest (τ x.1)).survivorMean (x.1.atCut a (τ x.1)) q b C (r : ℝ≥0)) φ)
                  (greenCov ((x.1.rest (τ x.1)).dom (r : ℝ≥0)) φ φ)) := by
            filter_upwards [hJ_reg] with x ⟨_, _, hWc, hVc⟩
            have hW_rest : Continuous (x.1.rest (τ x.1)).W := hWc.comp (continuous_const.add continuous_id)
            have hV_rest : ∀ i, Continuous ((x.1.rest (τ x.1)).V i) := fun i => (hVc i).comp (continuous_const.add continuous_id)
            have hyr : yRec (x.1.record a (τ x.1), restartPair a q b τ x) =
                fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0)) := by
              dsimp only [yRec, restartPair]; rw [decodeRadial_encode ⟨hW_rest, hV_rest⟩]; rfl
            have hWeq : EqOn (decodeAngle (fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0))).2.1.1)
                (x.1.rest (τ x.1)).W (Icc 0 (r : ℝ≥0)) := fun s hs => by
              change decodeAngle (InteractingSLE.Sec2.Assembly.enc (fun v => (x.1.rest (τ x.1)).W (min (r : ℝ≥0) v))) s = (x.1.rest (τ x.1)).W s
              rw [decodeAngle_enc (hW_rest.comp (continuous_const.min continuous_id)), min_eq_right hs.2]
            have hdeq : radialDomain (decodeAngle (fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0))).2.1.1) (r : ℝ≥0) =
                (x.1.rest (τ x.1)).dom (r : ℝ≥0) := by
              ext w; exact ⟨fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver fun s hs => hWeq ⟨bot_le, hs⟩).1 hγ⟩,
                fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver fun s hs => hWeq ⟨bot_le, hs⟩).2 hγ⟩⟩
            dsimp only [gR, gR0]; rw [hyr]; simp only [Edom_code, mem_setOf_eq, hdeq, restartPair]
            by_cases h1 : x.1.record a (τ x.1) ∈ U₁ <;>
              by_cases h2 : fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0)) ∈ C₂ ∧
                tsupport (φ : ℂ → ℝ) ⊆ (x.1.rest (τ x.1)).dom (r : ℝ≥0)
            · simp only [if_pos h1, if_pos h2, indicator_of_mem ⟨h1, h2.1, h2.2⟩]
              exact diskSurvivorCharCode_eq hW_rest h2.2
            · simp [indicator, h1, h2]
            · simp [indicator, h1, h2]
            · simp [indicator, h1, h2]
          have hmS_J : NullMeasurableSet {x : DiskPair | x.1.record a (τ x.1) ∈ U₁ ∧
              fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0)) ∈ C₂ ∧
              tsupport (φ : ℂ → ℝ) ⊆ (x.1.rest (τ x.1)).dom (r : ℝ≥0)} J := by
            have hpre := (hGiven.1.prodMk hGiven.2.1).nullMeasurable ((measurable_fst hU₁).inter hS0_m)
            refine hpre.congr ?_
            filter_upwards [hJ_reg] with x ⟨_, _, hWc, hVc⟩
            have hW_rest : Continuous (x.1.rest (τ x.1)).W := hWc.comp (continuous_const.add continuous_id)
            have hV_rest : ∀ i, Continuous ((x.1.rest (τ x.1)).V i) := fun i => (hVc i).comp (continuous_const.add continuous_id)
            have hyr : yRec (x.1.record a (τ x.1), restartPair a q b τ x) =
                fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0)) := by
              dsimp only [yRec, restartPair]; rw [decodeRadial_encode ⟨hW_rest, hV_rest⟩]; rfl
            have hWeq : EqOn (decodeAngle (fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0))).2.1.1)
                (x.1.rest (τ x.1)).W (Icc 0 (r : ℝ≥0)) := fun s hs => by
              change decodeAngle (InteractingSLE.Sec2.Assembly.enc (fun v => (x.1.rest (τ x.1)).W (min (r : ℝ≥0) v))) s = (x.1.rest (τ x.1)).W s
              rw [decodeAngle_enc (hW_rest.comp (continuous_const.min continuous_id)), min_eq_right hs.2]
            have hdeq : radialDomain (decodeAngle (fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0))).2.1.1) (r : ℝ≥0) =
                (x.1.rest (τ x.1)).dom (r : ℝ≥0) := by
              ext w; exact ⟨fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver fun s hs => hWeq ⟨bot_le, hs⟩).1 hγ⟩,
                fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver fun s hs => hWeq ⟨bot_le, hs⟩).2 hγ⟩⟩
            simp [mem_preimage, mem_inter_iff, Edom_code, hyr, hdeq]
          rw [integral_congr_ae hJ_L, integral_congr_ae hJ_R, integral_indicator₀ hmS_J, integral_indicator₀ hmS_J]
          exact hInt_J U₁ hU₁ C₂ hC₂
        have hf0_eq : fL0 =ᵐ[μ] fR0 := ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
          (fun s hs _ => (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top μ _)).mono'
            hfL0_sm.aestronglyMeasurable.restrict (ae_of_all _ fun z =>
              (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                (integrable_const (1 : ℝ)) (ae_of_all _ fun y => by dsimp only [gL0]; split_ifs <;> simp [cis])).trans (by simp))))
          (fun s hs _ => (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top μ _)).mono'
            hfR0_sm.aestronglyMeasurable.restrict (ae_of_all _ fun z =>
              (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                (integrable_const (1 : ℝ)) (ae_of_all _ fun y => by
                  dsimp only [gR0]; split_ifs
                  · exact norm_diskSurvivorCharCode_le_one _ _ _ _ _ _
                  · simp)).trans (by simp))))
          (fun s hs _ => hset0 s hs)
        exact hfL_ae.trans (hf0_eq.trans hfR_ae.symm)
      -- Countable intersection over ALL `C₂ ∈ 𝒞_code`!
      have hFiber_allC : ∀ᵐ z ∂μ, ∀ C₂ ∈ 𝒞_code,
          ∫ y in {y : DiskPair | fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) ∈ C₂ ∧ tsupport (φ : ℂ → ℝ) ⊆ y.1.dom (r : ℝ≥0)},
            cis (y.2 φ) ∂K z =
          ∫ y in {y : DiskPair | fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) ∈ C₂ ∧ tsupport (φ : ℂ → ℝ) ⊆ y.1.dom (r : ℝ≥0)},
            charGaussian (against (y.1.survivorMean z.2.2 q b C (r : ℝ≥0)) φ) (greenCov (y.1.dom (r : ℝ≥0)) φ φ) ∂K z := by
        have h1 := (ae_ball_iff h𝒞_count).2 hFiber_C2
        exact h1
      filter_upwards [hGiven.2.2.2.1, hLegal_ae, hFst_ae, hLife_ae, hFiber_allC] with z hKzP hzL hzF hzLife hzC
      haveI : IsProbabilityMeasure (K z) := hKzP
      let m_r := readSigma (K z) (fun u : DiskPair => u.1.record z.2.2 (r : ℝ≥0))
      have hm_r_le : m_r ≤ inferInstance := readSigma_le _ _
      have hr_rs : RecordStop ((K z).map Prod.fst) Radial.past (fun _ => (r : ℝ≥0)) :=
        ⟨aemeasurable_const, fun t => ⟨if (r : ℝ≥0) ≤ t then univ else ∅,
          ⟨if (r : ℝ≥0) ≤ t then univ else ∅, by split_ifs <;> simp, by split_ifs <;> rfl⟩,
          ae_of_all _ fun _ => by split_ifs <;> simp [*]⟩⟩
      obtain ⟨E_φ_z, hEφ_m, hEφ_ae⟩ := exists_readSigma_subset_dom_of_radial hq hzL.1 hzF hzLife hr_rs
        φ.hasCompactSupport.isCompact (by simpa [dWin, win, isOpen_ball.interior_eq] using φ.tsupport_subset)
      have hcont_Kz : ∀ᵐ y ∂K z, Continuous y.1.W ∧ ∀ i, Continuous (y.1.V i) := by
        obtain ⟨e, F, X', B', hSDE, hXm, hlaw⟩ := Classical.epsilon_spec ((n21_1 q b C hq).1 z.2.2 hzL.1).2.1.exists
        have h1 : ∀ᵐ u ∂radial q (b / Real.sqrt q) z.2.2, Continuous u.W ∧ ∀ i, Continuous (u.V i) := by
          rw [← hlaw, ae_map_iff hXm IGBlueprint.Lib.RadTransfer.measurableSet_cont]
          filter_upwards [hSDE.2.2.2.2] with ω hs; exact ⟨hs.1.1, hs.1.2.1⟩
        exact ae_of_ae_map measurable_fst.aemeasurable (hzF.symm ▸ h1)
      let recM (y : DiskPair) : FullRecCode := fullRecordCode ((decodeRadial (encodeRadial y.1)).record z.2.2 (r : ℝ≥0))
      have hrecM_m : Measurable recM :=
        measurable_fullRecordCode.comp ((measurable_record_eval z.2.2).comp ((measurable_encodeRadial.comp measurable_fst).prodMk measurable_const))
      have hrecM_ae : ∀ᵐ y ∂K z, recM y = fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) :=
        hcont_Kz.mono fun y hy => by dsimp only [recM]; rw [decodeRadial_encode hy]
      have hset_ae (T : Set FullRecCode) :
          (recM ⁻¹' T ∩ E_φ_z : Set DiskPair) =ᵐ[K z]
          {y : DiskPair | fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) ∈ T ∧ tsupport (φ : ℂ → ℝ) ⊆ y.1.dom (r : ℝ≥0)} := by
        filter_upwards [hrecM_ae, hEφ_ae] with y hy hEy
        simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, eq_iff_iff, hy, hEy]
      have hY_int : Integrable (fun u : DiskPair => cis (u.2 φ)) (K z) :=
        (integrable_const (1 : ℝ)).mono' ((Continuous.measurable (by unfold cis; fun_prop)).comp
          ((N25_2.measurable_eval φ).comp measurable_snd)).aestronglyMeasurable (ae_of_all _ fun _ => by simp [cis])
      -- `fR_z` is `AEStronglyMeasurable[m_r]` and bounded by `1` on `E_φ_z`:
      let fR_z (y : DiskPair) : ℂ :=
        charGaussian (against (y.1.survivorMean z.2.2 q b C (r : ℝ≥0)) φ) (greenCov (y.1.dom (r : ℝ≥0)) φ φ)
      -- `E_φ_z.indicator fR_z` agrees `(K z)`-a.e. with the `m_r`-measurable function `E_φ_z.indicator (diskSurvivorCharCode ... ∘ recM)`:
      let fR_code (y : DiskPair) : ℂ := diskSurvivorCharCode q b C φ z.2.2 (recM y)
      have hfR_code_mr : Measurable[m_r] (E_φ_z.indicator fR_code) := by
        have hrecM_mr : Measurable[m_r] recM := by
          intro S hS
          refine MeasurableSpace.measurableSet_generateFrom ⟨hrecM_m hS,
            ⟨(fun u : DiskPair => u.1.record z.2.2 (r : ℝ≥0)) ⁻¹' (fullRecordCode ⁻¹' S),
             ⟨fullRecordCode ⁻¹' S, measurable_fullRecordCode hS, rfl⟩, ?_⟩⟩
          filter_upwards [hrecM_ae] with y hy
          change recM y ∈ S ↔ fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) ∈ S; rw [hy]
        exact ((measurable_diskSurvivorCharCode q b C φ).comp (measurable_const.prodMk hrecM_mr)).indicator hEφ_m
      have hfR_ae_code : E_φ_z.indicator fR_z =ᵐ[K z] E_φ_z.indicator fR_code := by
        filter_upwards [hcont_Kz, hrecM_ae, hEφ_ae] with y ⟨hWc, _⟩ hry hEy
        by_cases hE : y ∈ E_φ_z
        · rw [indicator_of_mem hE, indicator_of_mem hE]; dsimp only [fR_z, fR_code]; rw [hry]
          exact (diskSurvivorCharCode_eq hWc (hEy.mp hE)).symm
        · rw [indicator_of_notMem hE, indicator_of_notMem hE]
      have hfR_int : Integrable (E_φ_z.indicator fR_z) (K z) := by
        refine (integrable_const (1 : ℝ)).mono'
          ((hfR_code_mr.mono hm_r_le le_rfl).stronglyMeasurable.aestronglyMeasurable.congr hfR_ae_code.symm) ?_
        filter_upwards [hfR_ae_code] with y hy
        rw [hy]; by_cases hE : y ∈ E_φ_z
        · rw [indicator_of_mem hE]; exact norm_diskSurvivorCharCode_le_one _ _ _ _ _ _
        · rw [indicator_of_notMem hE, norm_zero]; exact zero_le_one
      -- By Dynkin π-λ theorem (`MeasurableSpace.induction_on_inter h𝒞_gen.symm h𝒞_pi`), extend `hzC` to ALL measurable `C₂ ⊆ FullRecCode`!
      have hAllC : ∀ C₂ : Set FullRecCode, MeasurableSet C₂ →
          ∫ y in recM ⁻¹' C₂ ∩ E_φ_z, cis (y.2 φ) ∂K z =
          ∫ y in recM ⁻¹' C₂ ∩ E_φ_z, fR_z y ∂K z := by
        intro C₂ hC₂
        induction C₂, hC₂ using MeasurableSpace.induction_on_inter h𝒞_gen.symm h𝒞_pi with
        | empty => simp
        | basic C hC =>
          rw [setIntegral_congr_set (hset_ae C), setIntegral_congr_set (hset_ae C)]
          exact hzC C hC
        | compl C hCm ih =>
          have huniv : ∫ y in E_φ_z, cis (y.2 φ) ∂K z = ∫ y in E_φ_z, fR_z y ∂K z := by
            obtain ⟨en, hen⟩ := (Countable.exists_surjective I_pi)
            let gn (n : ℕ) : Set FullRecCode :=
              {p : FullRecCode | (p.1, p.2.1) ∈ (en n).1.1 ∧ p.2.2 ∈ paramWord (en n).2.1 '' (en n).2.2.1}
            have hgn_mem (n : ℕ) : gn n ∈ 𝒞_code := subset_generatePiSystem_self 𝒢_code ⟨en n, rfl⟩
            have hgn_m (n : ℕ) : MeasurableSet (gn n) := h𝒞_meas _ (hgn_mem n)
            have hgn_cov : (⋃ n : ℕ, gn n) = univ := by
              ext p; simp only [mem_iUnion, mem_univ, iff_true]
              obtain ⟨U, hUB, hpU, _⟩ := TopologicalSpace.isBasis_countableBasis.exists_subset_of_mem_open
                (mem_univ (p.1, p.2.1)) isOpen_univ
              let N := p.2.2.data.length
              obtain ⟨V, hVB, huV, _⟩ := (TopologicalSpace.isBasis_countableBasis (α := ParamWord N)).exists_subset_of_mem_open
                (mem_univ (readParamWord N p.2.2)) isOpen_univ
              obtain ⟨n, hn⟩ := hen ⟨⟨U, hUB⟩, ⟨N, ⟨V, hVB⟩⟩⟩
              exact ⟨n, by simp [gn, hn, hpU, readParamWord, paramWord_read N (a := p.2.2) rfl, huV]⟩
            have hfin_eq : ∀ n : ℕ,
                ∫ y in recM ⁻¹' (⋃ k ≤ n, gn k) ∩ E_φ_z, cis (y.2 φ) ∂K z =
                ∫ y in recM ⁻¹' (⋃ k ≤ n, gn k) ∩ E_φ_z, fR_z y ∂K z := by
              intro n
              let F := Finset.range (n + 1)
              have hF_eq : (⋃ k ≤ n, gn k) = ⋃ i ∈ F, gn i := by ext p; simp [F, Nat.lt_succ_iff]
              rw [hF_eq]
              have hzC_inter : ∀ S : Finset ℕ, S.Nonempty →
                  ∫ y in recM ⁻¹' (⋂ i ∈ S, gn i) ∩ E_φ_z, cis (y.2 φ) ∂K z =
                  ∫ y in recM ⁻¹' (⋂ i ∈ S, gn i) ∩ E_φ_z, fR_z y ∂K z := by
                intro S hS
                rw [setIntegral_congr_set (hset_ae _), setIntegral_congr_set (hset_ae _)]
                by_cases hne : (⋂ i ∈ S, gn i).Nonempty
                · refine hzC _ ?_
                  induction hS using Finset.Nonempty.cons_induction with
                  | singleton i => simpa using hgn_mem i
                  | cons i T hi hT ih =>
                    have hneT : (⋂ j ∈ T, gn j).Nonempty := hne.mono fun p hp => by simp_all
                    have heq : (⋂ j ∈ Finset.cons i T hi, gn j) = gn i ∩ ⋂ j ∈ T, gn j := by ext p; simp
                    rw [heq]; exact h𝒞_pi _ (hgn_mem i) _ (ih hneT) (heq ▸ hne)
                · rw [Set.not_nonempty_iff_eq_empty.1 hne]; simp
              have hIE (f : DiskPair → ℂ) (hf : IntegrableOn f E_φ_z (K z)) :
                  ∫ y in recM ⁻¹' (⋃ i ∈ F, gn i) ∩ E_φ_z, f y ∂K z =
                  ∑ S ∈ F.powerset.filter Finset.Nonempty, ((-1 : ℂ) ^ (S.card + 1)) *
                    ∫ y in recM ⁻¹' (⋂ i ∈ S, gn i) ∩ E_φ_z, f y ∂K z := by
                have hpt : ∀ p : FullRecCode,
                    ((⋃ i ∈ F, gn i).indicator (fun _ => (1 : ℂ)) p) =
                    ∑ S ∈ F.powerset.filter Finset.Nonempty, ((-1 : ℂ) ^ (S.card + 1)) *
                      (⋂ i ∈ S, gn i).indicator (fun _ => (1 : ℂ)) p := fun p => by
                  have hprod : ∏ i ∈ F, ((1 : ℂ) - (gn i).indicator (fun _ => (1 : ℂ)) p) =
                      1 - (⋃ i ∈ F, gn i).indicator (fun _ => (1 : ℂ)) p := by
                    by_cases h : p ∈ ⋃ i ∈ F, gn i
                    · rw [indicator_of_mem h, sub_self]
                      obtain ⟨i, hiF, hpi⟩ := mem_iUnion₂.1 h
                      exact Finset.prod_eq_zero hiF (by simp [hpi])
                    · rw [indicator_of_notMem h, sub_zero]
                      exact Finset.prod_eq_one fun i hiF => by
                        have hni : p ∉ gn i := fun hp => h (mem_iUnion₂.2 ⟨i, hiF, hp⟩)
                        simp [hni]
                  have hexp : ∏ i ∈ F, ((1 : ℂ) + (-(gn i).indicator (fun _ => (1 : ℂ)) p)) =
                      ∑ S ∈ F.powerset, ∏ i ∈ S, (-(gn i).indicator (fun _ => (1 : ℂ)) p) := by
                    simpa using Finset.prod_add (fun _ => (1 : ℂ)) (fun i => -(gn i).indicator (fun _ => (1 : ℂ)) p) F
                  have hsplit : ∑ S ∈ F.powerset, ∏ i ∈ S, (-(gn i).indicator (fun _ => (1 : ℂ)) p) =
                      1 + ∑ S ∈ F.powerset.filter Finset.Nonempty, ((-1 : ℂ) ^ S.card) *
                        (⋂ i ∈ S, gn i).indicator (fun _ => (1 : ℂ)) p := by
                    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset F), Finset.prod_empty]
                    congr 1
                    have hfilt : F.powerset.erase ∅ = F.powerset.filter Finset.Nonempty := by
                      ext S; simp [Finset.nonempty_iff_ne_empty, and_comm]
                    rw [hfilt]
                    refine Finset.sum_congr rfl fun S _ => ?_
                    rw [Finset.prod_neg]; congr 1
                    by_cases hp : p ∈ ⋂ i ∈ S, gn i
                    · rw [indicator_of_mem hp]
                      exact Finset.prod_eq_one fun i hiS => by rw [indicator_of_mem (mem_iInter₂.1 hp i hiS)]
                    · rw [indicator_of_notMem hp]; simp only [mem_iInter, not_forall] at hp
                      obtain ⟨i, hiS, hni⟩ := hp; exact Finset.prod_eq_zero hiS (by simp [hni])
                  have hsub : ∏ i ∈ F, ((1 : ℂ) - (gn i).indicator (fun _ => (1 : ℂ)) p) =
                      ∏ i ∈ F, ((1 : ℂ) + (-(gn i).indicator (fun _ => (1 : ℂ)) p)) :=
                    Finset.prod_congr rfl fun _ _ => sub_eq_add_neg _ _
                  have h1 : (⋃ i ∈ F, gn i).indicator (fun _ => (1 : ℂ)) p =
                      -(∑ S ∈ F.powerset.filter Finset.Nonempty, ((-1 : ℂ) ^ S.card) *
                        (⋂ i ∈ S, gn i).indicator (fun _ => (1 : ℂ)) p) := by
                    linear_combination -hprod + hsub + hexp + hsplit
                  rw [h1, ← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun S _ => by rw [pow_succ]; ring
                have heq_s (T : Set FullRecCode) (hTm : MeasurableSet T) :
                    ∫ y in recM ⁻¹' T ∩ E_φ_z, f y ∂K z =
                    ∫ y in E_φ_z, T.indicator (fun _ => (1 : ℂ)) (recM y) * f y ∂K z := by
                  rw [inter_comm, ← setIntegral_indicator (hrecM_m hTm)]
                  refine setIntegral_congr_fun (hm_r_le _ hEφ_m) fun y _ => ?_
                  by_cases hy : recM y ∈ T <;> simp [hy]
                have hUm : MeasurableSet (⋃ i ∈ F, gn i) := Finset.measurableSet_biUnion F fun i _ => hgn_m i
                have hIm (S : Finset ℕ) : MeasurableSet (⋂ i ∈ S, gn i) := Finset.measurableSet_biInter S fun i _ => hgn_m i
                rw [heq_s _ hUm]
                simp_rw [fun S => heq_s (⋂ i ∈ S, gn i) (hIm S), ← integral_const_mul]
                rw [← integral_finset_sum _ fun S _ => ?_]
                · refine setIntegral_congr_fun (hm_r_le _ hEφ_m) fun y _ => ?_
                  rw [hpt (recM y), Finset.sum_mul]
                  refine Finset.sum_congr rfl fun S _ => by ring
                · refine (hf.indicator (hrecM_m (hIm S))).const_mul _ |>.congr (ae_of_all _ fun y => ?_)
                  by_cases hy : recM y ∈ ⋂ i ∈ S, gn i <;> simp [hy]
              rw [hIE _ hY_int.integrableOn, hIE _ (integrable_indicator_iff (hm_r_le _ hEφ_m) |>.1 hfR_int)]
              exact Finset.sum_congr rfl fun S hS => by rw [hzC_inter S (Finset.mem_filter.1 hS).2]
            have hmono : Monotone fun n => recM ⁻¹' (⋃ k ≤ n, gn k) ∩ E_φ_z :=
              fun a b hab y ⟨hy1, hy2⟩ => ⟨let ⟨k, hka, hkg⟩ := mem_iUnion₂.1 hy1; mem_iUnion₂.2 ⟨k, hka.trans hab, hkg⟩, hy2⟩
            have hmeas_n (n : ℕ) : MeasurableSet (recM ⁻¹' (⋃ k ≤ n, gn k) ∩ E_φ_z) :=
              (hrecM_m (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hgn_m k)).inter (hm_r_le _ hEφ_m)
            have hun : (⋃ n, recM ⁻¹' (⋃ k ≤ n, gn k) ∩ E_φ_z) = E_φ_z := by
              ext y; simp only [mem_iUnion, mem_inter_iff, mem_preimage]
              constructor
              · rintro ⟨_, _, hy⟩; exact hy
              · intro hy; have := mem_univ (recM y); rw [← hgn_cov] at this
                obtain ⟨k, hk⟩ := mem_iUnion.1 this; exact ⟨k, mem_iUnion₂.2 ⟨k, le_rfl, hk⟩, hy⟩
            rw [← hun]
            exact tendsto_nhds_unique
              ((tendsto_setIntegral_of_monotone hmeas_n hmono (hun ▸ hY_int.integrableOn)).congr hfin_eq)
              (tendsto_setIntegral_of_monotone hmeas_n hmono (hun ▸ (integrable_indicator_iff (hm_r_le _ hEφ_m) |>.1 hfR_int)))
          have hdisj : Disjoint (recM ⁻¹' C ∩ E_φ_z) (recM ⁻¹' Cᶜ ∩ E_φ_z) :=
            Set.disjoint_left.2 fun _ h1 h2 => h2.1 h1.1
          have hun : (recM ⁻¹' C ∩ E_φ_z) ∪ (recM ⁻¹' Cᶜ ∩ E_φ_z) = E_φ_z := by
            ext y; by_cases h : recM y ∈ C <;> simp [h]
          have h1 := setIntegral_union hdisj ((hrecM_m hCm.compl).inter (hm_r_le _ hEφ_m))
            hY_int.integrableOn hY_int.integrableOn
          have h2 := setIntegral_union hdisj ((hrecM_m hCm.compl).inter (hm_r_le _ hEφ_m))
            ((integrable_indicator_iff (hm_r_le _ hEφ_m) |>.1 hfR_int).mono_set inter_subset_right)
            ((integrable_indicator_iff (hm_r_le _ hEφ_m) |>.1 hfR_int).mono_set inter_subset_right)
          rw [hun] at h1 h2; linear_combination huniv - ih + h1 - h2
        | iUnion f hfd hfm ih =>
          have hdisj : Pairwise (Disjoint on fun n => recM ⁻¹' f n ∩ E_φ_z) :=
            fun i j hij => Set.disjoint_left.2 fun y hi hj => Set.disjoint_left.1 (hfd hij) hi.1 hj.1
          have hun : recM ⁻¹' (⋃ n, f n) ∩ E_φ_z = ⋃ n, (recM ⁻¹' f n ∩ E_φ_z) := by ext y; simp
          rw [hun, integral_iUnion (fun n => (hrecM_m (hfm n)).inter (hm_r_le _ hEφ_m)) hdisj
              (hY_int.integrableOn),
            integral_iUnion (fun n => (hrecM_m (hfm n)).inter (hm_r_le _ hEφ_m)) hdisj
              ((integrable_indicator_iff (hm_r_le _ hEφ_m) |>.1 hfR_int).mono_set (iUnion_subset fun _ => inter_subset_right))]
          exact tsum_congr ih
      -- Every `B ∈ m_r` agrees `(K z)`-a.e. with `recM ⁻¹' C₂`, so `hAllC` gives `E_φ_z.indicator (condExp ...) =ᵐ[K z] E_φ_z.indicator fR_z`!
      have hB_code : ∀ B, MeasurableSet[m_r] B → ∃ C₂ : Set FullRecCode, MeasurableSet C₂ ∧ B =ᵐ[K z] recM ⁻¹' C₂ := by
        intro B hB
        induction hB with
        | basic S hSb =>
          obtain ⟨_, ⟨_, ⟨T, hTm, rfl⟩, hSae⟩⟩ := hSb
          refine ⟨decodeFullRecord ⁻¹' T, measurable_decodeFullRecord hTm, ?_⟩
          filter_upwards [hSae, hcont_Kz, hrecM_ae] with y hy hcy hry
          change (y ∈ S) = (decodeFullRecord (recM y) ∈ T)
          rw [hry, decodeFullRecord_fullRecordCode_cont hcy]; exact propext hy
        | empty => exact ⟨∅, MeasurableSet.empty, EventuallyEq.rfl⟩
        | compl S _ ih => obtain ⟨C, hCm, hCae⟩ := ih; exact ⟨Cᶜ, hCm.compl, hCae.mono fun y hy => by simp [hy]⟩
        | iUnion f _ ih =>
          choose C hCm hCae using ih
          refine ⟨⋃ n, C n, MeasurableSet.iUnion hCm, ?_⟩
          filter_upwards [ae_all_iff.2 hCae] with y hy; simp [hy]
      have hEq_ce : E_φ_z.indicator (condExp m_r (K z) (fun u => cis (u.2 φ))) =ᵐ[K z] E_φ_z.indicator fR_z := by
        refine (ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hm_r_le
          (fun _ _ _ => (integrable_condExp.indicator (hm_r_le _ hEφ_m)).integrableOn)
          (fun _ _ _ => (hfR_int.congr hfR_ae_code).integrableOn)
          (fun B hB _ => ?_) ((stronglyMeasurable_condExp (m := m_r) (μ := K z) (f := fun u => cis (u.2 φ))).indicator hEφ_m).aestronglyMeasurable
          hfR_code_mr.stronglyMeasurable.aestronglyMeasurable).trans hfR_ae_code.symm
        obtain ⟨C₂, hC₂m, hC₂ae⟩ := hB_code B hB
        have hEqB : (B ∩ E_φ_z : Set DiskPair) =ᵐ[K z] recM ⁻¹' C₂ ∩ E_φ_z := by
          filter_upwards [hC₂ae] with y hy; simp [mem_inter_iff, hy]
        rw [setIntegral_congr_ae (hm_r_le _ hB) (hfR_ae_code.symm.mono fun _ h _ => h),
          setIntegral_indicator (hm_r_le _ hEφ_m), setIntegral_indicator (hm_r_le _ hEφ_m),
          setIntegral_condExp hm_r_le hY_int (hB.inter hEφ_m),
          setIntegral_congr_set hEqB, setIntegral_congr_set hEqB]
        exact hAllC C₂ hC₂m
      filter_upwards [hEq_ce, hEφ_ae] with y hy hEy hsupp
      simpa [indicator_of_mem (hEy.mpr hsupp)] using hy
    -- Core per-tuple disintegration of `ProjectionTest`: for each countable `(r, sb, n, j, u, p)`
    -- with `GramSchmidtGood (hboxK_sub sb) f_j`, disintegrate `hJ.2.2.2 (τ + r).1` along `hcomp`
    -- for every `C₂ ∈ 𝒞_code`!
    have hPerPT : ∀ (r : ℚ≥0) (sb : RatBox) (n : ℕ) (j : Fin n → ℕ) (u : Fin n → ℚ)
        (p : N2_2Integrand.RatIdx),
        letI : PolishSpace 𝓓^{⊤}_{boxK sb}(ℂ, ℝ) := inferInstance
        let fj : Fin n → 𝓓^{⊤}_{boxK sb}(ℂ, ℝ) := fun i => TopologicalSpace.denseSeq 𝓓^{⊤}_{boxK sb}(ℂ, ℝ) (j i)
        GramSchmidtGood (hboxK_sub sb) fj →
        ∀ᵐ z ∂μ, ∀ C₂ ∈ 𝒞_code,
          let vj : Fin n → DiskTest := fun i => TestFunction.ofSupportedInCLM ℝ (hboxK_sub sb) (gramSchmidtBox (hboxK_sub sb) fj i)
          ∫ y in {y : DiskPair | fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) ∈ C₂ ∧ (boxK sb : Set ℂ) ⊆ y.1.dom (r : ℝ≥0)},
            cis (∑ i, (u i : ℝ) * coefficients vj (z.2.2.harmonic q C) y.2 i) *
              cis (remainder vj (z.2.2.harmonic q C) y.2 (diskRatTest p)) ∂K z =
          charGaussian 0 (∑ i, (u i : ℝ) ^ 2) *
          ∫ y in {y : DiskPair | fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) ∈ C₂ ∧ (boxK sb : Set ℂ) ⊆ y.1.dom (r : ℝ≥0)},
            cis (remainder vj (z.2.2.harmonic q C) y.2 (diskRatTest p)) ∂K z := by
      intro r sb n j u p hgj
      letI : PolishSpace 𝓓^{⊤}_{boxK sb}(ℂ, ℝ) := inferInstance
      let fj : Fin n → 𝓓^{⊤}_{boxK sb}(ℂ, ℝ) := fun i => TopologicalSpace.denseSeq 𝓓^{⊤}_{boxK sb}(ℂ, ℝ) (j i)
      let v : Fin n → DiskTest := fun i => TestFunction.ofSupportedInCLM ℝ (hboxK_sub sb) (gramSchmidtBox (hboxK_sub sb) fj i)
      have hv : OrthonormalTests v := orthonormalTests_gramSchmidtBox (hboxK_sub sb) fj hgj
      have hv_supp : ∀ i, tsupport (v i : ℂ → ℝ) ⊆ (boxK sb : Set ℂ) :=
        fun i => (gramSchmidtBox (hboxK_sub sb) fj i).tsupport_subset
      let uR : Fin n → ℝ := fun i => (u i : ℝ)
      let φp : DiskTest := diskRatTest p
      have hτr : RecordStop (J.map Prod.fst) Radial.past (fun w => τ w + (r : ℝ≥0)) :=
        recordStop_add_const hτ (r : ℝ≥0)
      have hJ_PT := (hJ.2.2.2 (fun w => τ w + (r : ℝ≥0)) hτr).1
      have hJ_reg : ∀ᵐ x ∂J, x.1.valid ∧ x.1.life = ⊤ ∧ Continuous x.1.W ∧ ∀ i, Continuous (x.1.V i) := by
        have hval := ((n21_1 q b C hq).1 a ha.1).2.2.2.2
        obtain ⟨e, F, X', B, hSDE, hXm, hlaw⟩ := Classical.epsilon_spec ((n21_1 q b C hq).1 a ha.1).2.1.exists
        have hcont : ∀ᵐ w ∂radial q (b / Real.sqrt q) a, Continuous w.W ∧ ∀ i, Continuous (w.V i) := by
          rw [← hlaw, ae_map_iff hXm IGBlueprint.Lib.RadTransfer.measurableSet_cont]
          filter_upwards [hSDE.2.2.2.2] with ω hs; exact ⟨hs.1.1, hs.1.2.1⟩
        filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (hJ.2.1.1.symm ▸ hval.and hcont), hJ.2.2.1]
          with x ⟨⟨hv0, -⟩, hc1, hc2⟩ hl; exact ⟨hv0, hl, hc1, hc2⟩
      have hm_a : Harmonic (points dWin) (a.harmonic q C) := by
        rw [points_diskWin]; exact N21_1.harmonic_harmonic a q C
      let Edom_sb_code : Set FullRecCode :=
        {rc : FullRecCode | (boxK sb : Set ℂ) ⊆ radialDomain (decodeAngle rc.2.1.1) (r : ℝ≥0)}
      have hEdom_sb_m : MeasurableSet Edom_sb_code :=
        (measurable_fst.comp (measurable_fst.comp measurable_snd))
          (measurableSet_subset_radialDomain (r : ℝ≥0) (boxK sb : Set ℂ) (boxK sb).isCompact)
      -- Integrated projection identity on `J` for every measurable `U₁ ⊆ RMk.Rec` and `C₂ ⊆ FullRecCode`:
      have hInt_PT_J : ∀ (U₁ : Set RMk.Rec), MeasurableSet U₁ → ∀ (C₂ : Set FullRecCode), MeasurableSet C₂ →
          ∫ x in {x : DiskPair | x.1.record a (τ x.1) ∈ U₁ ∧
              fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0)) ∈ C₂ ∧
              (boxK sb : Set ℂ) ⊆ (x.1.rest (τ x.1)).dom (r : ℝ≥0)},
            cis (∑ i, uR i * coefficients v ((x.1.atCut a (τ x.1)).harmonic q C)
              (x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2) i) *
            cis (remainder v ((x.1.atCut a (τ x.1)).harmonic q C)
              (x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2) φp) ∂J =
          charGaussian 0 (∑ i, uR i ^ 2) *
          ∫ x in {x : DiskPair | x.1.record a (τ x.1) ∈ U₁ ∧
              fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0)) ∈ C₂ ∧
              (boxK sb : Set ℂ) ⊆ (x.1.rest (τ x.1)).dom (r : ℝ≥0)},
            cis (remainder v ((x.1.atCut a (τ x.1)).harmonic q C)
              (x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2) φp) ∂J := by
        intro U₁ hU₁ C₂ hC₂
        let mτr := readSigma J (fun y : DiskPair => y.1.record a (τ y.1 + (r : ℝ≥0)))
        have hmτr_le : mτr ≤ inferInstance := readSigma_le _ _
        have hmono_τ : readSigma J (fun y : DiskPair => y.1.record a (τ y.1)) ≤ mτr :=
          readSigma_record_mono (fun _ => le_self_add) hτ (hJ_reg.mono fun _ h => ⟨h.2.2.1, h.2.2.2⟩)
        let enc_τ : DiskPair → FullRecCode := fun x =>
          fullRecordCode ((decodeRadial (encodeRadial x.1)).record a (hτ.1.mk τ x.1))
        have hEnc_m : Measurable enc_τ :=
          measurable_fullRecordCode.comp ((measurable_record_eval a).comp
            ((measurable_encodeRadial.comp measurable_fst).prodMk (hτ.1.measurable_mk.comp measurable_fst)))
        have hEnc_mτr : Measurable[mτr] enc_τ := by
          intro S hS
          refine hmono_τ _ (MeasurableSpace.measurableSet_generateFrom
            ⟨hEnc_m hS,
             ⟨(fun y : DiskPair => y.1.record a (τ y.1)) ⁻¹' (fullRecordCode ⁻¹' S),
              ⟨fullRecordCode ⁻¹' S, measurable_fullRecordCode hS, rfl⟩, ?_⟩⟩)
          filter_upwards [hJ_reg, ae_of_ae_map measurable_fst.aemeasurable hτ.1.ae_eq_mk] with x hx htx
          change enc_τ x ∈ S ↔ fullRecordCode (x.1.record a (τ x.1)) ∈ S
          dsimp only [enc_τ]; rw [decodeRadial_encode ⟨hx.2.2.1, hx.2.2.2⟩, ← htx]
        -- `Ebase' ∈ mτr` equals `{record a τ ∈ U₁ ∧ fullRecordCode (rest τ record r) ∈ C₂ ∩ Edom_sb_code}` a.e.!
        let C₂' : Set FullRecCode := C₂ ∩ Edom_sb_code
        have hC₂'m : MeasurableSet C₂' := hC₂.inter hEdom_sb_m
        have hEbase'_ex : ∃ Ebase' : Set DiskPair, MeasurableSet[mτr] Ebase' ∧
            Ebase' =ᵐ[J] {x : DiskPair | x.1.record a (τ x.1) ∈ U₁ ∧
              fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0)) ∈ C₂ ∧
              (boxK sb : Set ℂ) ⊆ (x.1.rest (τ x.1)).dom (r : ℝ≥0)} := by
          have hE1 : MeasurableSet[mτr] ((fun x : DiskPair => (decodeRadial (encodeRadial x.1)).record a (hτ.1.mk τ x.1)) ⁻¹' U₁) := by
            refine hmono_τ _ (MeasurableSpace.measurableSet_generateFrom
              ⟨((measurable_record_eval a).comp ((measurable_encodeRadial.comp measurable_fst).prodMk (hτ.1.measurable_mk.comp measurable_fst))) hU₁,
               ⟨(fun y : DiskPair => y.1.record a (τ y.1)) ⁻¹' U₁, ⟨U₁, hU₁, rfl⟩, ?_⟩⟩)
            filter_upwards [hJ_reg, ae_of_ae_map measurable_fst.aemeasurable hτ.1.ae_eq_mk] with x hx htx
            change (decodeRadial (encodeRadial x.1)).record a (hτ.1.mk τ x.1) ∈ U₁ ↔ x.1.record a (τ x.1) ∈ U₁
            rw [decodeRadial_encode ⟨hx.2.2.1, hx.2.2.2⟩, ← htx]
          let restCode (z : RMk.Rec) : FullRecCode :=
            let r0 := decodeRadial (fullRecordCode z).2.1
            let s0 := z.1 - (r : ℝ≥0)
            fullRecordCode ((r0.rest s0).record (r0.atCut a s0) (r : ℝ≥0))
          have hrestCode_m : Measurable restCode := by
            have hs0 : Measurable fun z : RMk.Rec => z.1 - (r : ℝ≥0) := measurable_fst.sub measurable_const
            have hr0 : Measurable fun z : RMk.Rec => (fullRecordCode z).2.1 := measurable_fst.comp (measurable_snd.comp measurable_fullRecordCode)
            have hrst : Measurable fun z : RMk.Rec => encodeRadial ((decodeRadial (fullRecordCode z).2.1).rest (z.1 - (r : ℝ≥0))) :=
              measurable_encodeRadial.comp (measurable_restRadial_eval.comp (hr0.prodMk hs0))
            exact measurable_fullRecordCode.comp ((measurable_const (a := (r : ℝ≥0))).prodMk
              ((measurable_fst.comp (measurable_snd.comp ((measurable_record_eval a).comp (hrst.prodMk measurable_const)))).prodMk
                ((measurable_snd.comp measurable_snd).comp ((measurable_record_eval a).comp (hr0.prodMk measurable_fst)))))
          have hrestCode_ae : ∀ᵐ x ∂J, restCode (x.1.record a (τ x.1 + (r : ℝ≥0))) =
              fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0)) := by
            filter_upwards [hJ_reg] with x ⟨_, _, hWc, hVc⟩
            have hsub : τ x.1 + (r : ℝ≥0) - (r : ℝ≥0) = τ x.1 := add_tsub_cancel_right _ _
            dsimp only [restCode]; rw [show (x.1.record a (τ x.1 + (r : ℝ≥0))).1 = τ x.1 + (r : ℝ≥0) from rfl, hsub]
            have hw : ∀ w ≤ τ x.1 + (r : ℝ≥0), (decodeRadial (fullRecordCode (x.1.record a (τ x.1 + (r : ℝ≥0)))).2.1).W w = x.1.W w := fun w hw => by
              change decodeAngle (InteractingSLE.Sec2.Assembly.enc (fun v0 => x.1.W (min (τ x.1 + (r : ℝ≥0)) v0))) w = x.1.W w
              rw [decodeAngle_enc (hWc.comp (continuous_const.min continuous_id)), min_eq_right hw]
            have hv0 : ∀ i w, w ≤ τ x.1 + (r : ℝ≥0) → (decodeRadial (fullRecordCode (x.1.record a (τ x.1 + (r : ℝ≥0)))).2.1).V i w = x.1.V i w := fun i w hw => by
              change decodeAngle (InteractingSLE.Sec2.Assembly.enc (fun v0 => x.1.V i (min (τ x.1 + (r : ℝ≥0)) v0))) w = x.1.V i w
              rw [decodeAngle_enc ((hVc i).comp (continuous_const.min continuous_id)), min_eq_right hw]
            congr 1; refine Prod.ext rfl (Prod.ext ?_ ?_)
            · refine Prod.ext (funext fun w => hw (τ x.1 + min (r : ℝ≥0) w) (add_le_add_left (min_le_left _ _) _))
                (Prod.ext (funext fun i => funext fun w => hv0 i (τ x.1 + min (r : ℝ≥0) w) (add_le_add_left (min_le_left _ _) _)) ?_)
              simp [Radial.rest, Radial.past, Radial.record]
            · unfold Radial.atCut Radial.rest; rw [hw (τ x.1 + (r : ℝ≥0)) le_rfl]
              congr 1; apply List.ext_getElem (by simp); intro i _ _; simp [hv0 i (τ x.1 + (r : ℝ≥0)) le_rfl]
          let E2 : Set DiskPair :=
            (fun x : DiskPair => restCode ((decodeRadial (encodeRadial x.1)).record a (hτ.1.mk τ x.1 + (r : ℝ≥0)))) ⁻¹' C₂'
          have hE2_m : MeasurableSet[mτr] E2 := by
            refine MeasurableSpace.measurableSet_generateFrom
              ⟨(hrestCode_m.comp ((measurable_record_eval a).comp
                ((measurable_encodeRadial.comp measurable_fst).prodMk ((hτ.1.measurable_mk.comp measurable_fst).add measurable_const)))) hC₂'m,
               ⟨(fun y : DiskPair => y.1.record a (τ y.1 + (r : ℝ≥0))) ⁻¹' (restCode ⁻¹' C₂'),
                ⟨restCode ⁻¹' C₂', hrestCode_m hC₂'m, rfl⟩, ?_⟩⟩
            filter_upwards [hJ_reg, ae_of_ae_map measurable_fst.aemeasurable hτ.1.ae_eq_mk] with x hx htx
            change restCode ((decodeRadial (encodeRadial x.1)).record a (hτ.1.mk τ x.1 + (r : ℝ≥0))) ∈ C₂' ↔
              restCode (x.1.record a (τ x.1 + (r : ℝ≥0))) ∈ C₂'
            rw [decodeRadial_encode ⟨hx.2.2.1, hx.2.2.2⟩, ← htx]
          refine ⟨((fun x : DiskPair => (decodeRadial (encodeRadial x.1)).record a (hτ.1.mk τ x.1)) ⁻¹' U₁) ∩ E2,
            hE1.inter hE2_m, ?_⟩
          filter_upwards [hJ_reg, ae_of_ae_map measurable_fst.aemeasurable hτ.1.ae_eq_mk, hrestCode_ae] with x ⟨_, _, hWc, hVc⟩ htx hrc
          have hW_rest : Continuous (x.1.rest (τ x.1)).W := hWc.comp (continuous_const.add continuous_id)
          have hWeq : EqOn (decodeAngle (fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0))).2.1.1)
              (x.1.rest (τ x.1)).W (Icc 0 (r : ℝ≥0)) := fun s hs => by
            change decodeAngle (InteractingSLE.Sec2.Assembly.enc (fun w => (x.1.rest (τ x.1)).W (min (r : ℝ≥0) w))) s = (x.1.rest (τ x.1)).W s
            rw [decodeAngle_enc (hW_rest.comp (continuous_const.min continuous_id)), min_eq_right hs.2]
          have hdeq : radialDomain (decodeAngle (fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0))).2.1.1) (r : ℝ≥0) =
              (x.1.rest (τ x.1)).dom (r : ℝ≥0) := by
            ext w; exact ⟨fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver fun s hs => hWeq ⟨bot_le, hs⟩).1 hγ⟩,
              fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver fun s hs => hWeq ⟨bot_le, hs⟩).2 hγ⟩⟩
          change ((decodeRadial (encodeRadial x.1)).record a (hτ.1.mk τ x.1) ∈ U₁ ∧
              restCode ((decodeRadial (encodeRadial x.1)).record a (hτ.1.mk τ x.1 + (r : ℝ≥0))) ∈ C₂') = _
          rw [decodeRadial_encode ⟨hWc, hVc⟩, ← htx, hrc]
          simp only [C₂', Edom_sb_code, mem_inter_iff, mem_setOf_eq, hdeq, and_assoc]
        obtain ⟨Ebase', hEbase'_m, hEbase'_ae⟩ := hEbase'_ex
        -- Measurable codes `Tbox_i sb' i` for `rechartPullTestCode (v i)` and `mτr`-measurable `GoodBoxV sb'`:
        choose Tbox_i hTbox_i_m hTbox_i_eq using fun (sb' : RatBox) (i : Fin n) =>
          IGBlueprint.Lib.N4_6TestCode.exists_supported_test_code (boxK sb')
            (fun z => (measurable_rechartPullTestCode (v i) z).comp
              ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk measurable_fst))
        choose Ebox hEbox_m hEbox_ae using fun sb' : RatBox =>
          exists_readSigma_subset_dom hq ha.1 hJ hτr (boxK sb').isCompact sb'.2
        let qd := TopologicalSpace.denseSeq ℂ
        let GoodBoxV (sb' : RatBox) : Set DiskPair :=
          Ebox sb' ∩ ⋂ (i : Fin n) (k : ℕ),
            {x : DiskPair | rechartPullTestCode (v i) ((enc_τ x).2.1.1, (enc_τ x).1) (qd k) = Tbox_i sb' i (enc_τ x) (qd k)}
        have hGoodBoxV_m (sb' : RatBox) : MeasurableSet[mτr] (GoodBoxV sb') := by
          refine (hEbox_m sb').inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun k => ?_)
          have hm1 : Measurable[mτr] fun x : DiskPair => rechartPullTestCode (v i) ((enc_τ x).2.1.1, (enc_τ x).1) (qd k) :=
            ((measurable_rechartPullTestCode (v i) (qd k)).comp
              ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk measurable_fst)).comp hEnc_mτr
          have hm2 : Measurable[mτr] fun x : DiskPair => Tbox_i sb' i (enc_τ x) (qd k) :=
            ((continuous_eval_const (qd k)).measurable.comp (hTbox_i_m sb' i)).comp hEnc_mτr
          exact measurableSet_eq_fun hm1 hm2
        -- On `Ebase'`, `⋃ sb', GoodBoxV sb'` covers `Ebase'` a.e.!
        have hCover_ae : ∀ᵐ x ∂J, x ∈ Ebase' → x ∈ ⋃ sb' : RatBox, GoodBoxV sb' := by
          filter_upwards [hJ_reg, ae_of_ae_map measurable_fst.aemeasurable hτ.1.ae_eq_mk,
            hEbase'_ae, ae_all_iff.2 hEbox_ae] with x ⟨_, _, hWc, hVc⟩ htx hEb hEbx hxE
          have hsb_dom : (boxK sb : Set ℂ) ⊆ (x.1.rest (τ x.1)).dom (r : ℝ≥0) := (hEb.mp hxE).2.2
          let Kall : Set ℂ := ⋃ i : Fin n, tsupport (rechartPullTest hWc (τ x.1) (v i) : ℂ → ℝ)
          have hKall_c : IsCompact Kall := isCompact_iUnion fun i => (rechartPullTest hWc (τ x.1) (v i)).hasCompactSupport.isCompact
          have hKall_sub : Kall ⊆ x.1.dom (τ x.1 + (r : ℝ≥0)) := iUnion_subset fun i =>
            (rechartPullTest_tsupport_subset_add_iff hWc (τ x.1) (r : ℝ≥0) (v i)).2 ((hv_supp i).trans hsb_dom)
          have hdom_open : IsOpen (x.1.dom (τ x.1 + (r : ℝ≥0))) := RadGen.isOpen_radialDomain (contW hWc (τ x.1 + (r : ℝ≥0)))
          have hcov : ∀ z ∈ Kall, ∃ q0 : (ℚ × ℚ) × ℚ,
              z ∈ Metric.ball ((q0.1.1 : ℝ) + (q0.1.2 : ℝ) * I) (q0.2 : ℝ) ∧
              Metric.closedBall ((q0.1.1 : ℝ) + (q0.1.2 : ℝ) * I) (q0.2 : ℝ) ⊆ x.1.dom (τ x.1 + (r : ℝ≥0)) := by
            intro z hz
            obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1 hdom_open z (hKall_sub hz)
            obtain ⟨qx, hqx1, hqx2⟩ := exists_rat_btwn (show z.re - δ / 4 < z.re by linarith)
            obtain ⟨qy, hqy1, hqy2⟩ := exists_rat_btwn (show z.im - δ / 4 < z.im by linarith)
            obtain ⟨rad, hr1, hr2⟩ := exists_rat_btwn (show δ / 2 < 3 * δ / 4 by linarith)
            refine ⟨((qx, qy), rad), ?_, ?_⟩
            · rw [Metric.mem_ball, dist_eq_norm]
              have h1 := Complex.norm_le_abs_re_add_abs_im (z - ((qx : ℝ) + (qy : ℝ) * I))
              simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
                Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
                Complex.sub_im, Complex.add_im, zero_add, Complex.mul_im] at h1
              have hre : |z.re - (qx : ℝ)| < δ / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
              have him : |z.im - (qy : ℝ)| < δ / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
              linarith
            · intro w hw; apply hδsub
              rw [Metric.mem_closedBall, dist_eq_norm] at hw; rw [Metric.mem_ball, dist_eq_norm]
              have h1 := Complex.norm_le_abs_re_add_abs_im (((qx : ℝ) + (qy : ℝ) * I) - z)
              simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
                Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
                Complex.sub_im, Complex.add_im, zero_add, Complex.mul_im] at h1
              have hre : |(qx : ℝ) - z.re| < δ / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
              have him : |(qy : ℝ) - z.im| < δ / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
              calc ‖w - z‖ = ‖(w - ((qx : ℝ) + (qy : ℝ) * I)) + (((qx : ℝ) + (qy : ℝ) * I) - z)‖ := by ring_nf
                _ ≤ ‖w - ((qx : ℝ) + (qy : ℝ) * I)‖ + ‖((qx : ℝ) + (qy : ℝ) * I) - z‖ := norm_add_le _ _
                _ < δ := by linarith
          choose pB hpB_in hpB_sub using hcov
          obtain ⟨F, hF⟩ := hKall_c.elim_finite_subcover
            (fun z : {z // z ∈ Kall} => Metric.ball (((pB z.1 z.2).1.1 : ℝ) + ((pB z.1 z.2).1.2 : ℝ) * I) ((pB z.1 z.2).2 : ℝ))
            (fun _ => isOpen_ball) (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hpB_in z hz⟩)
          let S : Finset ((ℚ × ℚ) × ℚ) := F.image fun z => pB z.1 z.2
          have hcl_dom : closure (ratU S) ⊆ x.1.dom (τ x.1 + (r : ℝ≥0)) := by
            have hcl_sub : closure (ratU S) ⊆ ⋃ q0 ∈ S, Metric.closedBall ((q0.1.1 : ℝ) + (q0.1.2 : ℝ) * I) (q0.2 : ℝ) :=
              closure_minimal (iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall)
                (S.isCompact_biUnion fun _ _ => isCompact_closedBall _ _).isClosed
            refine hcl_sub.trans ?_
            rintro w hw; simp only [mem_iUnion, S, Finset.mem_image] at hw
            obtain ⟨_, ⟨z, _, rfl⟩, hwb⟩ := hw; exact hpB_sub z.1 z.2 hwb
          let sb' : RatBox := ⟨S, hcl_dom.trans fun _ hw => RadSew.radialDomain_subset_D hw⟩
          have hKall_box : Kall ⊆ (boxK sb' : Set ℂ) := by
            refine hF.trans (subset_trans ?_ subset_closure)
            rintro w hw; simp only [mem_iUnion] at hw; obtain ⟨z, hzF, hwb⟩ := hw
            exact mem_iUnion₂.2 ⟨pB z.1 z.2, Finset.mem_image.2 ⟨z, hzF, rfl⟩, hwb⟩
          refine mem_iUnion.2 ⟨sb', (hEbx sb').mpr hcl_dom, mem_iInter.2 fun i => mem_iInter.2 fun k => ?_⟩
          have hts_i : tsupport (rechartPullTest hWc (τ x.1) (v i) : ℂ → ℝ) ⊆ (boxK sb' : Set ℂ) :=
            (subset_iUnion _ i).trans hKall_box
          let fwi : 𝓓^{⊤}_{boxK sb'}(ℂ, ℝ) :=
            ⟨rechartPullTest hWc (τ x.1) (v i), (rechartPullTest hWc (τ x.1) (v i)).contDiff,
              fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hts_i hm)⟩
          have heq_f : ∀ z, rechartPullTestCode (v i) ((enc_τ x).2.1.1, (enc_τ x).1) z = fwi z := fun z => by
            dsimp only [enc_τ, fwi]; rw [decodeRadial_encode ⟨hWc, hVc⟩, ← htx]
            exact rechartPullTestCode_eq_past hWc (τ x.1) (v i) z
          rw [hTbox_i_eq sb' i (enc_τ x) fwi heq_f, heq_f (qd k)]
        -- Disjointify over `sb' : RatBox`:
        obtain ⟨enum, henum⟩ := (Countable.exists_surjective RatBox)
        let Slice (idxS : ℕ) : Set DiskPair := (Ebase' ∩ GoodBoxV (enum idxS)) \ ⋃ k < idxS, GoodBoxV (enum k)
        have hSlice_m (idxS : ℕ) : MeasurableSet[mτr] (Slice idxS) :=
          (hEbase'_m.inter (hGoodBoxV_m (enum idxS))).diff
            (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hGoodBoxV_m (enum k))
        have hSlice_disj : Pairwise (Disjoint on Slice) := by
          intro i₁ i₂ hij; rw [Function.onFun, Set.disjoint_left]; intro x hx1 hx2
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact hx2.2 (mem_iUnion₂.2 ⟨i₁, hlt, hx1.1.2⟩)
          · exact hx1.2 (mem_iUnion₂.2 ⟨i₂, hgt, hx2.1.2⟩)
        have hSlice_ae : (⋃ idxS : ℕ, Slice idxS) =ᵐ[J]
            {x : DiskPair | x.1.record a (τ x.1) ∈ U₁ ∧
              fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0)) ∈ C₂ ∧
              (boxK sb : Set ℂ) ⊆ (x.1.rest (τ x.1)).dom (r : ℝ≥0)} := by
          have hun : (⋃ idxS : ℕ, Slice idxS) = Ebase' ∩ ⋃ sb' : RatBox, GoodBoxV sb' := by
            ext x; constructor
            · rintro ⟨_, ⟨idxS, rfl⟩, ⟨hxE, hxG⟩, _⟩; exact ⟨hxE, mem_iUnion.2 ⟨enum idxS, hxG⟩⟩
            · rintro ⟨hxE, hxU⟩
              obtain ⟨sb', hxsb⟩ := mem_iUnion.1 hxU
              have hex : ∃ idxS, x ∈ GoodBoxV (enum idxS) := let ⟨idxS, h⟩ := henum sb'; ⟨idxS, h ▸ hxsb⟩
              exact mem_iUnion.2 ⟨Nat.find hex, ⟨hxE, Nat.find_spec hex⟩, fun h => by
                obtain ⟨k, hkl, hxk⟩ := mem_iUnion₂.1 h; exact Nat.find_min hex hkl hxk⟩
          rw [hun]
          filter_upwards [hEbase'_ae, hCover_ae] with x hEb hCov
          simp only [mem_inter_iff, eq_iff_iff]
          exact ⟨fun ⟨h1, _⟩ => hEb.mp h1, fun h => ⟨hEb.mpr h, hCov (hEb.mpr h)⟩⟩
        -- Prove the integral identity on each fixed `Slice idxS` (`sb' := enum idxS`) via Gram-Schmidt approximation!
        have hSlice_eq (idxS : ℕ) :
            ∫ x in Slice idxS,
              cis (∑ i, uR i * coefficients v ((x.1.atCut a (τ x.1)).harmonic q C)
                (x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2) i) *
              cis (remainder v ((x.1.atCut a (τ x.1)).harmonic q C)
                (x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2) φp) ∂J =
            charGaussian 0 (∑ i, uR i ^ 2) *
            ∫ x in Slice idxS,
              cis (remainder v ((x.1.atCut a (τ x.1)).harmonic q C)
                (x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2) φp) ∂J := by
          let sb' := enum idxS
          let X' := 𝓓^{⊤}_{boxK sb'}(ℂ, ℝ)
          letI : PolishSpace X' := inferInstance
          letI : MetricSpace X' := TopologicalSpace.metrizableSpaceMetric X'
          have hp (i : Fin n) (k : ℕ) (rc : FullRecCode) :
              ∃ m : ℕ, dist (TopologicalSpace.denseSeq X' m) (Tbox_i sb' i rc) < ((k : ℝ) + 1)⁻¹ := by
            obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq X').exists_dist_lt (Tbox_i sb' i rc) (by positivity)
            exact ⟨m, by simpa [dist_comm] using hm⟩
          let idxI (i : Fin n) (k : ℕ) (rc : FullRecCode) : ℕ := Nat.find (hp i k rc)
          have hidxI_m (i : Fin n) (k : ℕ) : Measurable (idxI i k) :=
            Nat.measurable_find (hp i k) fun m => measurableSet_lt (measurable_const.dist (hTbox_i_m sb' i)) measurable_const
          let tup (k : ℕ) (rc : FullRecCode) : Fin n → ℕ := fun i => idxI i k rc
          have htup_m (k : ℕ) : Measurable (tup k) := measurable_pi_lambda _ fun i => hidxI_m i k
          let fj' (t : Fin n → ℕ) : Fin n → X' := fun i => TopologicalSpace.denseSeq X' (t i)
          let ej' (t : Fin n → ℕ) : Fin n → DiskTest :=
            fun i => TestFunction.ofSupportedInCLM ℝ (hboxK_sub sb') (gramSchmidtBox (hboxK_sub sb') (fj' t) i)
          let Piece (k : ℕ) (t : Fin n → ℕ) : Set DiskPair := Slice idxS ∩ {x : DiskPair | tup k (enc_τ x) = t}
          have hPiece_m (k : ℕ) (t : Fin n → ℕ) : MeasurableSet[mτr] (Piece k t) :=
            (hSlice_m idxS).inter (((htup_m k).comp hEnc_mτr) (measurableSet_singleton t))
          let GoodIdx := {t : Fin n → ℕ // GramSchmidtGood (hboxK_sub sb') (fj' t)}
          haveI : Countable GoodIdx := Subtype.countable
          let GoodK (k : ℕ) : Set DiskPair := ⋃ t : GoodIdx, Piece k t.1
          have hGoodK_m (k : ℕ) : MeasurableSet[mτr] (GoodK k) := MeasurableSet.iUnion fun t => hPiece_m k t.1
          -- On each nondegenerate `Piece k t.1` (`t : GoodIdx`), apply `hJ_PT n (ej' t.1) _ uR`!
          have hPiece_eq (k : ℕ) (t : GoodIdx) :
              ∫ x in Piece k t.1,
                cis (∑ i, uR i * coefficients (ej' t.1) (a.harmonic q C) x.2 i) *
                cis (rechartF (((enc_τ x).2.1.1, (enc_τ x).1), remainder (ej' t.1) (a.harmonic q C) x.2) φp) ∂J =
              charGaussian 0 (∑ i, uR i ^ 2) *
              ∫ x in Piece k t.1,
                cis (rechartF (((enc_τ x).2.1.1, (enc_τ x).1), remainder (ej' t.1) (a.harmonic q C) x.2) φp) ∂J := by
            have he_on : OrthonormalTests (ej' t.1) := orthonormalTests_gramSchmidtBox (hboxK_sub sb') (fj' t.1) t.2
            let Rt : DiskPair → DiskField := remainder (ej' t.1) (a.harmonic q C) ∘ Prod.snd
            have hRt_m : Measurable Rt := by
              refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
              have heq : (fun x : DiskPair => Rt x φ) = fun x =>
                  x.2 φ - ∑ i, x.2 (dirTest (ej' t.1 i)) * regular dWin (ej' t.1 i : ℂ → ℝ) φ := by
                funext x; simp [Rt, remainder, coefficients_disk_eq hm_a, ContinuousLinearMap.coe_sum', Finset.sum_apply]
              rw [heq]
              exact ((N25_2.measurable_eval φ).comp measurable_snd).sub
                (Finset.measurable_sum _ fun i _ => ((N25_2.measurable_eval (dirTest (ej' t.1 i))).comp measurable_snd).mul_const _)
            let Jt := mτr ⊔ observed Rt
            have hJt_le : Jt ≤ inferInstance := sup_le hmτr_le hRt_m.comap_le
            let gF : DiskPair → ℂ := (Piece k t.1).indicator fun y =>
              cis (rechartF (((enc_τ y).2.1.1, (enc_τ y).1), Rt y) φp)
            have hgF_Jt : AEStronglyMeasurable[Jt] gF J := by
              have hF1 : Measurable[Jt] fun y : DiskPair => ((enc_τ y).2.1.1, (enc_τ y).1) :=
                (((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk measurable_fst).comp hEnc_mτr).mono le_sup_left le_rfl
              have hF2 : Measurable[Jt] Rt := (comap_measurable Rt).mono le_sup_right le_rfl
              have hF_m : Measurable[Jt] fun y : DiskPair => cis (rechartF (((enc_τ y).2.1.1, (enc_τ y).1), Rt y) φp) :=
                (Continuous.measurable (by unfold cis; fun_prop)).comp
                  ((N25_2.measurable_eval φp).comp (hrechartM.comp (hF1.prodMk hF2)))
              exact (hF_m.indicator (le_sup_left _ (hPiece_m k t.1))).stronglyMeasurable.aestronglyMeasurable
            have hYt_m : Measurable fun y : DiskPair => cis (∑ i, uR i * coefficients (ej' t.1) (a.harmonic q C) y.2 i) := by
              simp_rw [coefficients_disk_eq hm_a]
              exact (Continuous.measurable (by unfold cis; fun_prop)).comp
                (Finset.measurable_sum _ fun i _ => ((N25_2.measurable_eval (dirTest (ej' t.1 i))).comp measurable_snd).const_mul _)
            have hYt_int : Integrable (fun y : DiskPair => cis (∑ i, uR i * coefficients (ej' t.1) (a.harmonic q C) y.2 i)) J :=
              (integrable_const (1 : ℝ)).mono' hYt_m.aestronglyMeasurable (ae_of_all _ fun _ => by simp [cis])
            have hProd_int : Integrable (fun y : DiskPair => gF y * cis (∑ i, uR i * coefficients (ej' t.1) (a.harmonic q C) y.2 i)) J :=
              (integrable_const (1 : ℝ)).mono' ((hgF_Jt.mono hJt_le).mul hYt_m.aestronglyMeasurable)
                (ae_of_all _ fun y => by dsimp only [gF]; by_cases hy : y ∈ Piece k t.1 <;> simp [hy, cis])
            have hLHS1 : ∫ x in Piece k t.1,
                cis (∑ i, uR i * coefficients (ej' t.1) (a.harmonic q C) x.2 i) *
                cis (rechartF (((enc_τ x).2.1.1, (enc_τ x).1), Rt x) φp) ∂J =
                ∫ x, gF x * cis (∑ i, uR i * coefficients (ej' t.1) (a.harmonic q C) x.2 i) ∂J := by
              rw [← integral_indicator (hmτr_le _ (hPiece_m k t.1))]
              refine integral_congr_ae (ae_of_all _ fun x => ?_)
              dsimp only [gF]; by_cases hx : x ∈ Piece k t.1 <;> simp [hx, mul_comm]
            rw [hLHS1, ← integral_condExp hJt_le,
              integral_congr_ae (condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hgF_Jt hProd_int hYt_int)]
            rw [← integral_const_mul, ← integral_indicator (hmτr_le _ (hPiece_m k t.1))]
            refine integral_congr_ae ?_
            filter_upwards [hJ_PT n (ej' t.1) he_on uR, hEbox_ae sb'] with x hpt hEbx
            by_cases hx : x ∈ Piece k t.1
            · have hsupp : ∀ i : Fin n, tsupport (ej' t.1 i : ℂ → ℝ) ⊆ x.1.dom (τ x.1 + (r : ℝ≥0)) :=
                fun i => (gramSchmidtBox (hboxK_sub sb') (fj' t.1) i).tsupport_subset.trans (hEbx.mp hx.1.1.2.1)
              rw [indicator_of_mem hx]; dsimp only [gF]; rw [indicator_of_mem hx, hpt hsupp, mul_comm]
            · dsimp only [gF]; simp [hx]
          -- Sum `hPiece_eq k t` over countable `t : GoodIdx` to get the level-`k` identity on `Slice idxS`!
          let fL_k (k : ℕ) (x : DiskPair) : ℂ :=
            (GoodK k).indicator (fun y =>
              cis (∑ i, uR i * coefficients (ej' (tup k (enc_τ y))) (a.harmonic q C) y.2 i) *
              cis (rechartF (((enc_τ y).2.1.1, (enc_τ y).1), remainder (ej' (tup k (enc_τ y))) (a.harmonic q C) y.2) φp)) x
          let fR_k (k : ℕ) (x : DiskPair) : ℂ :=
            (GoodK k).indicator (fun y =>
              cis (rechartF (((enc_τ y).2.1.1, (enc_τ y).1), remainder (ej' (tup k (enc_τ y))) (a.harmonic q C) y.2) φp)) x
          have hfL_m (k : ℕ) : Measurable (fL_k k) := by
            have h1 : Measurable fun x : DiskPair =>
                cis (∑ i, uR i * coefficients (ej' (tup k (enc_τ x))) (a.harmonic q C) x.2 i) :=
              (measurable_from_prod_countable_right fun t : Fin n → ℕ => by
                simp_rw [coefficients_disk_eq hm_a]
                exact (Continuous.measurable (by unfold cis; fun_prop)).comp
                  (Finset.measurable_sum _ fun i _ => ((N25_2.measurable_eval (dirTest (ej' t i))).comp measurable_snd).const_mul _)).comp
                (((htup_m k).comp hEnc_m).prodMk measurable_id)
            have h2 : Measurable fun x : DiskPair =>
                cis (rechartF (((enc_τ x).2.1.1, (enc_τ x).1), remainder (ej' (tup k (enc_τ x))) (a.harmonic q C) x.2) φp) :=
              (measurable_from_prod_countable_right fun t : Fin n → ℕ => by
                have hRt_m : Measurable (remainder (ej' t) (a.harmonic q C) ∘ Prod.snd) := by
                  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
                  have heq : (fun x : DiskPair => remainder (ej' t) (a.harmonic q C) x.2 φ) = fun x =>
                      x.2 φ - ∑ i, x.2 (dirTest (ej' t i)) * regular dWin (ej' t i : ℂ → ℝ) φ := by
                    funext x; simp [remainder, coefficients_disk_eq hm_a, ContinuousLinearMap.coe_sum', Finset.sum_apply]
                  rw [heq]
                  exact ((N25_2.measurable_eval φ).comp measurable_snd).sub
                    (Finset.measurable_sum _ fun i _ => ((N25_2.measurable_eval (dirTest (ej' t i))).comp measurable_snd).mul_const _)
                exact (Continuous.measurable (by unfold cis; fun_prop)).comp
                  ((N25_2.measurable_eval φp).comp (hrechartM.comp
                    ((((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk measurable_fst).comp hEnc_m).prodMk hRt_m)))).comp
                (((htup_m k).comp hEnc_m).prodMk measurable_id)
            exact (h1.mul h2).indicator (hmτr_le _ (hGoodK_m k))
          have hfR_m (k : ℕ) : Measurable (fR_k k) := by
            have h2 : Measurable fun x : DiskPair =>
                cis (rechartF (((enc_τ x).2.1.1, (enc_τ x).1), remainder (ej' (tup k (enc_τ x))) (a.harmonic q C) x.2) φp) :=
              (measurable_from_prod_countable_right fun t : Fin n → ℕ => by
                have hRt_m : Measurable (remainder (ej' t) (a.harmonic q C) ∘ Prod.snd) := by
                  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
                  have heq : (fun x : DiskPair => remainder (ej' t) (a.harmonic q C) x.2 φ) = fun x =>
                      x.2 φ - ∑ i, x.2 (dirTest (ej' t i)) * regular dWin (ej' t i : ℂ → ℝ) φ := by
                    funext x; simp [remainder, coefficients_disk_eq hm_a, ContinuousLinearMap.coe_sum', Finset.sum_apply]
                  rw [heq]
                  exact ((N25_2.measurable_eval φ).comp measurable_snd).sub
                    (Finset.measurable_sum _ fun i _ => ((N25_2.measurable_eval (dirTest (ej' t i))).comp measurable_snd).mul_const _)
                exact (Continuous.measurable (by unfold cis; fun_prop)).comp
                  ((N25_2.measurable_eval φp).comp (hrechartM.comp
                    ((((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk measurable_fst).comp hEnc_m).prodMk hRt_m)))).comp
                (((htup_m k).comp hEnc_m).prodMk measurable_id)
            exact h2.indicator (hmτr_le _ (hGoodK_m k))
          have hk_eq (k : ℕ) :
              ∫ x in Slice idxS, fL_k k x ∂J = charGaussian 0 (∑ i, uR i ^ 2) * ∫ x in Slice idxS, fR_k k x ∂J := by
            have hG_sub : GoodK k ⊆ Slice idxS := iUnion_subset fun _ => inter_subset_left
            have hdisj_G : Pairwise (Disjoint on fun t : GoodIdx => Piece k t.1) :=
              fun t₁ t₂ hne => Set.disjoint_left.2 fun x hx1 hx2 => hne (Subtype.ext (hx1.2.symm.trans hx2.2))
            rw [show ∫ x in Slice idxS, fL_k k x ∂J = ∫ x in GoodK k,
                cis (∑ i, uR i * coefficients (ej' (tup k (enc_τ x))) (a.harmonic q C) x.2 i) *
                cis (rechartF (((enc_τ x).2.1.1, (enc_τ x).1), remainder (ej' (tup k (enc_τ x))) (a.harmonic q C) x.2) φp) ∂J by
              rw [setIntegral_indicator (hmτr_le _ (hGoodK_m k)), inter_eq_right.2 hG_sub]]
            rw [show ∫ x in Slice idxS, fR_k k x ∂J = ∫ x in GoodK k,
                cis (rechartF (((enc_τ x).2.1.1, (enc_τ x).1), remainder (ej' (tup k (enc_τ x))) (a.harmonic q C) x.2) φp) ∂J by
              rw [setIntegral_indicator (hmτr_le _ (hGoodK_m k)), inter_eq_right.2 hG_sub]]
            have hiL : IntegrableOn (fun x : DiskPair =>
                cis (∑ i, uR i * coefficients (ej' (tup k (enc_τ x))) (a.harmonic q C) x.2 i) *
                cis (rechartF (((enc_τ x).2.1.1, (enc_τ x).1), remainder (ej' (tup k (enc_τ x))) (a.harmonic q C) x.2) φp)) (GoodK k) J :=
              (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top J _)).mono'
                ((hfL_m k).aestronglyMeasurable.restrict.congr (by
                  filter_upwards [ae_restrict_mem (hmτr_le _ (hGoodK_m k))] with x hx; exact indicator_of_mem hx _))
                (ae_of_all _ fun _ => by simp [cis])
            have hiR : IntegrableOn (fun x : DiskPair =>
                cis (rechartF (((enc_τ x).2.1.1, (enc_τ x).1), remainder (ej' (tup k (enc_τ x))) (a.harmonic q C) x.2) φp)) (GoodK k) J :=
              (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top J _)).mono'
                ((hfR_m k).aestronglyMeasurable.restrict.congr (by
                  filter_upwards [ae_restrict_mem (hmτr_le _ (hGoodK_m k))] with x hx; exact indicator_of_mem hx _))
                (ae_of_all _ fun _ => by simp [cis])
            rw [integral_iUnion (fun t => hmτr_le _ (hPiece_m k t.1)) hdisj_G hiL,
              integral_iUnion (fun t => hmτr_le _ (hPiece_m k t.1)) hdisj_G hiR, ← tsum_mul_left]
            refine tsum_congr fun t => ?_
            have h1 := setIntegral_congr_fun (hmτr_le _ (hPiece_m k t.1))
              (f := fun x : DiskPair =>
                cis (∑ i, uR i * coefficients (ej' (tup k (enc_τ x))) (a.harmonic q C) x.2 i) *
                cis (rechartF (((enc_τ x).2.1.1, (enc_τ x).1), remainder (ej' (tup k (enc_τ x))) (a.harmonic q C) x.2) φp))
              (g := fun x : DiskPair =>
                cis (∑ i, uR i * coefficients (ej' t.1) (a.harmonic q C) x.2 i) *
                cis (rechartF (((enc_τ x).2.1.1, (enc_τ x).1), remainder (ej' t.1) (a.harmonic q C) x.2) φp))
              (fun x hx => by rw [hx.2])
            have h2 := setIntegral_congr_fun (hmτr_le _ (hPiece_m k t.1))
              (f := fun x : DiskPair =>
                cis (rechartF (((enc_τ x).2.1.1, (enc_τ x).1), remainder (ej' (tup k (enc_τ x))) (a.harmonic q C) x.2) φp))
              (g := fun x : DiskPair =>
                cis (rechartF (((enc_τ x).2.1.1, (enc_τ x).1), remainder (ej' t.1) (a.harmonic q C) x.2) φp))
              (fun x hx => by rw [hx.2])
            rw [h1, h2, hPiece_eq k t]
          -- Pointwise convergence on `Slice idxS` as `k → ∞` via `tendsto_gramSchmidtBox` + `rechart_coefficients_eq` + `rechart_remainder_eq`!
          have hpt_both : ∀ᵐ x ∂J.restrict (Slice idxS),
              Tendsto (fun k => fL_k k x) atTop (𝓝 (
                cis (∑ i, uR i * coefficients v ((x.1.atCut a (τ x.1)).harmonic q C)
                  (x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2) i) *
                cis (remainder v ((x.1.atCut a (τ x.1)).harmonic q C)
                  (x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2) φp))) ∧
              Tendsto (fun k => fR_k k x) atTop (𝓝 (
                cis (remainder v ((x.1.atCut a (τ x.1)).harmonic q C)
                  (x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2) φp))) := by
            filter_upwards [ae_restrict_of_ae hJ_reg, ae_restrict_of_ae (ae_of_ae_map measurable_fst.aemeasurable hτ.1.ae_eq_mk),
              ae_restrict_mem (hmτr_le _ (hSlice_m idxS))] with x ⟨_, _, hWc, hVc⟩ htx hxS
            -- Identify `Tbox_i sb' i (enc_τ x)` with `rechartPullTest hWc (τ x.1) (v i)`!
            have hTi_eq (i : Fin n) :
                TestFunction.ofSupportedInCLM ℝ (hboxK_sub sb') (Tbox_i sb' i (enc_τ x)) = rechartPullTest hWc (τ x.1) (v i) := by
              ext z
              have hcl : closure (range qd) ⊆ {w | Tbox_i sb' i (enc_τ x) w = rechartPullTest hWc (τ x.1) (v i) w} :=
                closure_minimal (by
                  rintro _ ⟨k, rfl⟩
                  have h1 := mem_iInter.1 (mem_iInter.1 hxS.1.2.2 i) k
                  dsimp only [enc_τ] at h1 ⊢
                  rw [decodeRadial_encode ⟨hWc, hVc⟩, ← htx] at h1 ⊢
                  exact h1.symm.trans (rechartPullTestCode_eq_past hWc (τ x.1) (v i) (qd k)))
                  (isClosed_eq (Tbox_i sb' i (enc_τ x)).continuous (rechartPullTest hWc (τ x.1) (v i)).continuous)
              exact hcl (TopologicalSpace.denseRange_denseSeq ℂ z)
            have hT_on : OrthonormalTests (fun i => TestFunction.ofSupportedInCLM ℝ (hboxK_sub sb') (Tbox_i sb' i (enc_τ x))) := by
              simp_rw [hTi_eq]; exact orthonormalTests_rechartPullTest hWc (τ x.1) hv
            have hseq_i (i : Fin n) : Tendsto (fun k => fj' (tup k (enc_τ x)) i) atTop (𝓝 (Tbox_i sb' i (enc_τ x))) := by
              rw [tendsto_iff_dist_tendsto_zero]
              exact squeeze_zero (fun _ => dist_nonneg) (fun k => (Nat.find_spec (hp i k (enc_τ x))).le)
                (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
            obtain ⟨hev_good, hgs_lim⟩ := tendsto_gramSchmidtBox (hboxK_sub sb') hT_on hseq_i
            -- Identify `rechartF (((enc_τ x).2.1.1, (enc_τ x).1), H) = x.1.rechart ... H` for every `H : DiskField`!
            have hrech_eq (H : DiskField) :
                rechartF (((enc_τ x).2.1.1, (enc_τ x).1), H) = x.1.rechart (a.strength q) (chi q) b (τ x.1) H := by
              let r' : Radial := decodeRadial (fullRecordCode (x.1.record a (τ x.1))).2.1
              have hW'c : Continuous (x.1.record a (τ x.1)).2.1.1 := hWc.comp (continuous_const.min continuous_id)
              have hr'W_eq : r'.W = (x.1.record a (τ x.1)).2.1.1 := funext fun w => decodeAngle_enc hW'c w
              have hr'W : Continuous r'.W := hr'W_eq ▸ hW'c
              have hWeq : EqOn r'.W x.1.W (Iic (τ x.1)) := fun s hs => by
                rw [hr'W_eq]; show x.1.W (min (τ x.1) s) = x.1.W s; rw [min_eq_right hs]
              have henc_eq : (enc_τ x).2.1.1 = InteractingSLE.Sec2.Assembly.enc r'.W := by
                dsimp only [enc_τ]; rw [decodeRadial_encode ⟨hWc, hVc⟩, ← htx, hr'W_eq]; rfl
              have ht_eq : (enc_τ x).1 = τ x.1 := by
                dsimp only [enc_τ]; rw [decodeRadial_encode ⟨hWc, hVc⟩, ← htx]; rfl
              rw [henc_eq, ht_eq, hrechartEq r' hr'W (τ x.1) H]
              exact rechart_eq_of_eqOn_Iic hr'W hWc a q b C hWeq H
            obtain ⟨ψp, -, hψp_rech, -, -, -, -⟩ := exists_diskRechartTest_read hWc a q b C (τ x.1) φp
            have hlim_coeff : Tendsto (fun k => cis (∑ i, uR i * coefficients (ej' (tup k (enc_τ x))) (a.harmonic q C) x.2 i))
                atTop (𝓝 (cis (∑ i, uR i * coefficients v ((x.1.atCut a (τ x.1)).harmonic q C)
                  (x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2) i))) := by
              have hsum := tendsto_finset_sum (Finset.univ : Finset (Fin n)) fun i _ =>
                tendsto_const_nhds.mul (tendsto_coefficients_of_tendsto_box (hboxK_sub sb') hm_a hgs_lim x.2 i)
              have htarget : (∑ i, uR i * coefficients (fun j => TestFunction.ofSupportedInCLM ℝ (hboxK_sub sb') (Tbox_i sb' j (enc_τ x)))
                  (a.harmonic q C) x.2 i) =
                  ∑ i, uR i * coefficients v ((x.1.atCut a (τ x.1)).harmonic q C)
                    (x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2) i := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp_rw [hTi_eq, ← rechart_coefficients_eq hWc a q b C (τ x.1) v x.2]
              rw [htarget] at hsum
              exact (Continuous.tendsto (by unfold cis; fun_prop) _).comp hsum
            have hlim_rem : Tendsto (fun k => cis (rechartF (((enc_τ x).2.1.1, (enc_τ x).1),
                  remainder (ej' (tup k (enc_τ x))) (a.harmonic q C) x.2) φp))
                atTop (𝓝 (cis (remainder v ((x.1.atCut a (τ x.1)).harmonic q C)
                  (x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2) φp))) := by
              simp_rw [hrech_eq, hψp_rech]
              have hrem_t := (tendsto_remainder_apply_of_tendsto_box (hboxK_sub sb') hm_a hgs_lim x.2 ψp).add tendsto_const_nhds
              have htarget : remainder (fun j => TestFunction.ofSupportedInCLM ℝ (hboxK_sub sb') (Tbox_i sb' j (enc_τ x)))
                    (a.harmonic q C) x.2 ψp + against (diskRechartShift x.1 a q b (τ x.1)) φp =
                  remainder v ((x.1.atCut a (τ x.1)).harmonic q C) (x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2) φp := by
                simp_rw [hTi_eq]
                rw [← hψp_rech, ← rechart_remainder_eq hWc a q b C (τ x.1) v x.2]
              rw [htarget] at hrem_t
              exact (Continuous.tendsto (by unfold cis; fun_prop) _).comp hrem_t
            have hev_in : ∀ᶠ k in atTop, x ∈ GoodK k :=
              hev_good.mono fun k hk => mem_iUnion.2 ⟨⟨tup k (enc_τ x), hk⟩, hxS, rfl⟩
            exact ⟨(hlim_coeff.mul hlim_rem).congr' (hev_in.mono fun k hk => (indicator_of_mem hk _).symm),
              hlim_rem.congr' (hev_in.mono fun k hk => (indicator_of_mem hk _).symm)⟩
          have hL_lim := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
            (fun k => (hfL_m k).aestronglyMeasurable.restrict)
            (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top J _))
            (fun k => ae_of_all _ fun x => by dsimp only [fL_k]; by_cases hx : x ∈ GoodK k <;> simp [hx, cis])
            (hpt_both.mono fun _ h => h.1)
          have hR_lim := (tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
            (fun k => (hfR_m k).aestronglyMeasurable.restrict)
            (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top J _))
            (fun k => ae_of_all _ fun x => by dsimp only [fR_k]; by_cases hx : x ∈ GoodK k <;> simp [hx, cis])
            (hpt_both.mono fun _ h => h.2)).const_mul (charGaussian 0 (∑ i, uR i ^ 2))
          exact tendsto_nhds_unique (hL_lim.congr hk_eq) hR_lim
        -- Sum `hSlice_eq idxS` over `idxS : ℕ`!
        rw [← setIntegral_congr_set hSlice_ae, ← setIntegral_congr_set hSlice_ae]
        have hiL : IntegrableOn (fun x : DiskPair =>
            cis (∑ i, uR i * coefficients v ((x.1.atCut a (τ x.1)).harmonic q C)
              (x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2) i) *
            cis (remainder v ((x.1.atCut a (τ x.1)).harmonic q C)
              (x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2) φp)) (⋃ idxS, Slice idxS) J := by
          refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top J _)).mono' ?_ (ae_of_all _ fun _ => by simp [cis])
          have hm1 : AEMeasurable (fun x : DiskPair => cis (∑ i, uR i * (restartPair a q b τ x).2 (dirTest (v i)))) J :=
            ((Continuous.measurable (by unfold cis; fun_prop)).comp
              (Finset.measurable_sum _ fun i _ => ((N25_2.measurable_eval (dirTest (v i))).comp measurable_snd).const_mul _)).comp_aemeasurable hGiven.2.1
          have hm2 : AEMeasurable (fun x : DiskPair => cis ((restartPair a q b τ x).2 φp -
              ∑ i, (restartPair a q b τ x).2 (dirTest (v i)) * regular dWin (v i : ℂ → ℝ) φp)) J :=
            ((Continuous.measurable (by unfold cis; fun_prop)).comp
              (((N25_2.measurable_eval φp).comp measurable_snd).sub
                (Finset.measurable_sum _ fun i _ => ((N25_2.measurable_eval (dirTest (v i))).comp measurable_snd).mul_const _))).comp_aemeasurable hGiven.2.1
          refine (hm1.mul hm2).aestronglyMeasurable.restrict.congr (ae_of_all _ fun x => ?_)
          have hm_cut : Harmonic (points dWin) ((x.1.atCut a (τ x.1)).harmonic q C) := by
            rw [points_diskWin]; exact N21_1.harmonic_harmonic _ q C
          simp only [restartPair, coefficients_disk_eq hm_cut, remainder, ContinuousLinearMap.sub_apply,
            ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
        have hiR : IntegrableOn (fun x : DiskPair =>
            cis (remainder v ((x.1.atCut a (τ x.1)).harmonic q C)
              (x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2) φp)) (⋃ idxS, Slice idxS) J := by
          refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top J _)).mono' ?_ (ae_of_all _ fun _ => by simp [cis])
          have hm2 : AEMeasurable (fun x : DiskPair => cis ((restartPair a q b τ x).2 φp -
              ∑ i, (restartPair a q b τ x).2 (dirTest (v i)) * regular dWin (v i : ℂ → ℝ) φp)) J :=
            ((Continuous.measurable (by unfold cis; fun_prop)).comp
              (((N25_2.measurable_eval φp).comp measurable_snd).sub
                (Finset.measurable_sum _ fun i _ => ((N25_2.measurable_eval (dirTest (v i))).comp measurable_snd).mul_const _))).comp_aemeasurable hGiven.2.1
          refine hm2.aestronglyMeasurable.restrict.congr (ae_of_all _ fun x => ?_)
          have hm_cut : Harmonic (points dWin) ((x.1.atCut a (τ x.1)).harmonic q C) := by
            rw [points_diskWin]; exact N21_1.harmonic_harmonic _ q C
          simp only [restartPair, coefficients_disk_eq hm_cut, remainder, ContinuousLinearMap.sub_apply,
            ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
        rw [integral_iUnion (fun idxS => hmτr_le _ (hSlice_m idxS)) hSlice_disj hiL,
          integral_iUnion (fun idxS => hmτr_le _ (hSlice_m idxS)) hSlice_disj hiR, ← tsum_mul_left]
        exact tsum_congr hSlice_eq
      -- Disintegrate `hInt_PT_J` along `hcomp : J.map (record a τ, restartPair) = μ.compProd κ` for every `C₂ ∈ 𝒞_code`!
      have hFiber_PT : ∀ C₂ ∈ 𝒞_code, ∀ᵐ z ∂μ,
          ∫ y in {y : DiskPair | fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) ∈ C₂ ∧ (boxK sb : Set ℂ) ⊆ y.1.dom (r : ℝ≥0)},
            cis (∑ i, uR i * coefficients v (z.2.2.harmonic q C) y.2 i) *
              cis (remainder v (z.2.2.harmonic q C) y.2 φp) ∂K z =
          charGaussian 0 (∑ i, uR i ^ 2) *
          ∫ y in {y : DiskPair | fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) ∈ C₂ ∧ (boxK sb : Set ℂ) ⊆ y.1.dom (r : ℝ≥0)},
            cis (remainder v (z.2.2.harmonic q C) y.2 φp) ∂K z := by
        intro C₂ hC₂
        have hC₂m : MeasurableSet C₂ := h𝒞_meas C₂ hC₂
        let yRec (q0 : RMk.Rec × DiskPair) : FullRecCode :=
          fullRecordCode ((decodeRadial (encodeRadial q0.2.1)).record q0.1.2.2 (r : ℝ≥0))
        have hyRec_m : Measurable yRec := by
          have h1 : Measurable fun q0 : RMk.Rec × DiskPair => ((decodeRadial (encodeRadial q0.2.1)).past (r : ℝ≥0)) :=
            (measurable_fst.comp (measurable_snd.comp ((measurable_record_eval a).comp
              ((measurable_encodeRadial.comp (measurable_fst.comp measurable_snd)).prodMk measurable_const))))
          have h2 : Measurable fun q0 : RMk.Rec × DiskPair => (decodeRadial (encodeRadial q0.2.1)).atCut q0.1.2.2 (r : ℝ≥0) := by
            have hw := measurable_decodeRadial_W.comp ((measurable_encodeRadial.comp (measurable_fst.comp measurable_snd)).prodMk measurable_const)
            have hword_m : Measurable fun q0 : RMk.Rec × DiskPair => q0.1.2.2 := measurable_snd.comp (measurable_snd.comp measurable_fst)
            refine measurable_comap_iff.2 (hw.prodMk (measurable_comap_iff.2 (measurable_pi_lambda _ fun i => ?_)))
            have hgi := (IGBlueprint.Lib.RMk.measurable_getElem i).comp hword_m
            have hVi := (measurable_decodeRadial_V i).comp ((measurable_encodeRadial.comp (measurable_fst.comp measurable_snd)).prodMk measurable_const)
            have hmap_m : Measurable fun q1 : Option (ℝ × ℝ × ℤ) × ℝ =>
                q1.1.map fun t : ℝ × ℝ × ℤ => (q1.2, t.2.1, t.2.2) := by
              intro S hS
              have hpre : (fun q1 : Option (ℝ × ℝ × ℤ) × ℝ => q1.1.map fun t => (q1.2, t.2.1, t.2.2)) ⁻¹' S =
                  (if (none : Option (ℝ × ℝ × ℤ)) ∈ S then {q1 | q1.1 = none} else ∅) ∪
                  ({q1 | q1.1 ≠ none} ∩ (fun q1 : Option (ℝ × ℝ × ℤ) × ℝ =>
                    (q1.2, (q1.1.getD (0, 0, 0)).2.1, (q1.1.getD (0, 0, 0)).2.2)) ⁻¹' (some ⁻¹' S)) := by
                ext ⟨o, v0⟩; cases o with
                | none => by_cases hn : (none : Option (ℝ × ℝ × ℤ)) ∈ S <;> simp [hn]
                | some t => by_cases hn : (none : Option (ℝ × ℝ × ℤ)) ∈ S <;> simp [hn]
              rw [hpre]
              have hnone_m : MeasurableSet {q1 : Option (ℝ × ℝ × ℤ) × ℝ | q1.1 = none} :=
                measurable_fst (MeasurableSpace.measurableSet_generateFrom (mem_insert _ _))
              have hsome_m : MeasurableSet (some ⁻¹' S) := IGBlueprint.Lib.RMk.measurable_some' measurable_id hS
              have hget_m : Measurable fun q1 : Option (ℝ × ℝ × ℤ) × ℝ =>
                  (q1.2, (q1.1.getD (0, 0, 0)).2.1, (q1.1.getD (0, 0, 0)).2.2) :=
                measurable_snd.prodMk ((measurable_fst.comp (measurable_snd.comp ((measurable_option_getD (0, 0, 0)).comp measurable_fst))).prodMk
                  (measurable_snd.comp (measurable_snd.comp ((measurable_option_getD (0, 0, 0)).comp measurable_fst))))
              refine MeasurableSet.union (by split_ifs; exact hnone_m; exact MeasurableSet.empty)
                (hnone_m.compl.inter (hget_m hsome_m))
            refine (hmap_m.comp (hgi.prodMk hVi)).congr (funext fun q0 => ?_)
            simp only [Function.comp_apply, Radial.atCut, List.getElem?_mapIdx, Option.map_map]
            cases h : q0.1.2.2.data[i]? <;> rfl
          exact measurable_fullRecordCode.comp (measurable_const.prodMk (h1.prodMk h2))
        let hrem_raw (h : DiskField) : ℝ := h φp - ∑ i, h (dirTest (v i)) * regular dWin (v i : ℂ → ℝ) φp
        have hhrem_m : Measurable hrem_raw :=
          (N25_2.measurable_eval φp).sub (Finset.measurable_sum _ fun i _ => (N25_2.measurable_eval (dirTest (v i))).mul_const _)
        have hS0_m : MeasurableSet {q0 : RMk.Rec × DiskPair | yRec q0 ∈ C₂ ∧ yRec q0 ∈ Edom_sb_code} :=
          (hyRec_m hC₂m).inter (hyRec_m hEdom_sb_m)
        let gL0 (q0 : RMk.Rec × DiskPair) : ℂ :=
          if yRec q0 ∈ C₂ ∧ yRec q0 ∈ Edom_sb_code then
            cis (∑ i, uR i * q0.2.2 (dirTest (v i))) * cis (hrem_raw q0.2.2)
          else 0
        let gR0 (q0 : RMk.Rec × DiskPair) : ℂ :=
          if yRec q0 ∈ C₂ ∧ yRec q0 ∈ Edom_sb_code then
            charGaussian 0 (∑ i, uR i ^ 2) * cis (hrem_raw q0.2.2)
          else 0
        have hgL0_m : Measurable gL0 :=
          Measurable.ite hS0_m (((Continuous.measurable (by unfold cis; fun_prop)).comp
            (Finset.measurable_sum _ fun i _ => ((N25_2.measurable_eval (dirTest (v i))).comp (measurable_snd.comp measurable_snd)).const_mul _)).mul
            ((Continuous.measurable (by unfold cis; fun_prop)).comp (hhrem_m.comp (measurable_snd.comp measurable_snd)))) measurable_const
        have hgR0_m : Measurable gR0 :=
          Measurable.ite hS0_m (measurable_const.mul
            ((Continuous.measurable (by unfold cis; fun_prop)).comp (hhrem_m.comp (measurable_snd.comp measurable_snd)))) measurable_const
        have hcg_norm : ‖charGaussian 0 (∑ i, uR i ^ 2)‖ ≤ 1 := by
          unfold charGaussian; rw [Complex.norm_exp]; simp [Complex.sub_re, Complex.mul_re]
          exact Real.exp_le_one_iff.2 (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (uR i)])
        let fL0 (z : RMk.Rec) : ℂ := ∫ y, gL0 (z, y) ∂κ z
        let fR0 (z : RMk.Rec) : ℂ := ∫ y, gR0 (z, y) ∂κ z
        have hfL0_sm : StronglyMeasurable fL0 := hgL0_m.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)
        have hfR0_sm : StronglyMeasurable fR0 := hgR0_m.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)
        have hset0 (U₁ : Set RMk.Rec) (hU₁ : MeasurableSet U₁) : ∫ z in U₁, fL0 z ∂μ = ∫ z in U₁, fR0 z ∂μ := by
          let gL (q0 : RMk.Rec × DiskPair) : ℂ := if q0.1 ∈ U₁ then gL0 q0 else 0
          let gR (q0 : RMk.Rec × DiskPair) : ℂ := if q0.1 ∈ U₁ then gR0 q0 else 0
          have hgL_m : Measurable gL := Measurable.ite (measurable_fst hU₁) hgL0_m measurable_const
          have hgR_m : Measurable gR := Measurable.ite (measurable_fst hU₁) hgR0_m measurable_const
          have hgL_int : Integrable gL (μ.compProd κ) :=
            (integrable_const (1 : ℝ)).mono' hgL_m.aestronglyMeasurable
              (ae_of_all _ fun q0 => by dsimp only [gL, gL0]; split_ifs <;> simp [cis])
          have hgR_int : Integrable gR (μ.compProd κ) :=
            (integrable_const (1 : ℝ)).mono' hgR_m.aestronglyMeasurable
              (ae_of_all _ fun q0 => by
                dsimp only [gR, gR0]; split_ifs
                · rw [norm_mul]; simp only [cis, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hcg_norm
                · simp
                · simp)
          have h1 : ∫ z in U₁, fL0 z ∂μ = ∫ q0, gL q0 ∂(μ.compProd κ) := by
            rw [Measure.integral_compProd hgL_int, ← integral_indicator hU₁]
            refine integral_congr_ae (ae_of_all _ fun z => ?_)
            by_cases hz : z ∈ U₁ <;> simp [indicator, hz, gL, fL0]
          have h2 : ∫ z in U₁, fR0 z ∂μ = ∫ q0, gR q0 ∂(μ.compProd κ) := by
            rw [Measure.integral_compProd hgR_int, ← integral_indicator hU₁]
            refine integral_congr_ae (ae_of_all _ fun z => ?_)
            by_cases hz : z ∈ U₁ <;> simp [indicator, hz, gR, fR0]
          rw [h1, h2, ← hcomp, integral_map (hGiven.1.prodMk hGiven.2.1) hgL_m.aestronglyMeasurable,
            integral_map (hGiven.1.prodMk hGiven.2.1) hgR_m.aestronglyMeasurable]
          have hJ_L : (fun x : DiskPair => gL (x.1.record a (τ x.1), restartPair a q b τ x)) =ᵐ[J]
              ({x : DiskPair | x.1.record a (τ x.1) ∈ U₁ ∧
                fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0)) ∈ C₂ ∧
                (boxK sb : Set ℂ) ⊆ (x.1.rest (τ x.1)).dom (r : ℝ≥0)} : Set DiskPair).indicator
                (fun x => cis (∑ i, uR i * coefficients v ((x.1.atCut a (τ x.1)).harmonic q C)
                    (x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2) i) *
                  cis (remainder v ((x.1.atCut a (τ x.1)).harmonic q C)
                    (x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2) φp)) := by
            filter_upwards [hJ_reg] with x ⟨_, _, hWc, hVc⟩
            have hW_rest : Continuous (x.1.rest (τ x.1)).W := hWc.comp (continuous_const.add continuous_id)
            have hV_rest : ∀ i, Continuous ((x.1.rest (τ x.1)).V i) := fun i => (hVc i).comp (continuous_const.add continuous_id)
            have hyr : yRec (x.1.record a (τ x.1), restartPair a q b τ x) =
                fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0)) := by
              dsimp only [yRec, restartPair]; rw [decodeRadial_encode ⟨hW_rest, hV_rest⟩]; rfl
            have hWeq : EqOn (decodeAngle (fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0))).2.1.1)
                (x.1.rest (τ x.1)).W (Icc 0 (r : ℝ≥0)) := fun s hs => by
              change decodeAngle (InteractingSLE.Sec2.Assembly.enc (fun w => (x.1.rest (τ x.1)).W (min (r : ℝ≥0) w))) s = (x.1.rest (τ x.1)).W s
              rw [decodeAngle_enc (hW_rest.comp (continuous_const.min continuous_id)), min_eq_right hs.2]
            have hdeq : radialDomain (decodeAngle (fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0))).2.1.1) (r : ℝ≥0) =
                (x.1.rest (τ x.1)).dom (r : ℝ≥0) := by
              ext w; exact ⟨fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver fun s hs => hWeq ⟨bot_le, hs⟩).1 hγ⟩,
                fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver fun s hs => hWeq ⟨bot_le, hs⟩).2 hγ⟩⟩
            have hm_cut : Harmonic (points dWin) ((x.1.atCut a (τ x.1)).harmonic q C) := by
              rw [points_diskWin]; exact N21_1.harmonic_harmonic _ q C
            dsimp only [gL, gL0]; rw [hyr]; simp only [Edom_sb_code, mem_setOf_eq, hdeq, restartPair, hrem_raw,
              coefficients_disk_eq hm_cut, remainder, ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_sum',
              Finset.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
            by_cases h1 : x.1.record a (τ x.1) ∈ U₁ <;>
              by_cases h2 : fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0)) ∈ C₂ ∧
                (boxK sb : Set ℂ) ⊆ (x.1.rest (τ x.1)).dom (r : ℝ≥0) <;>
              simp [indicator, h1, h2]
          have hJ_R : (fun x : DiskPair => gR (x.1.record a (τ x.1), restartPair a q b τ x)) =ᵐ[J]
              ({x : DiskPair | x.1.record a (τ x.1) ∈ U₁ ∧
                fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0)) ∈ C₂ ∧
                (boxK sb : Set ℂ) ⊆ (x.1.rest (τ x.1)).dom (r : ℝ≥0)} : Set DiskPair).indicator
                (fun x => charGaussian 0 (∑ i, uR i ^ 2) *
                  cis (remainder v ((x.1.atCut a (τ x.1)).harmonic q C)
                    (x.1.rechart (a.strength q) (chi q) b (τ x.1) x.2) φp)) := by
            filter_upwards [hJ_reg] with x ⟨_, _, hWc, hVc⟩
            have hW_rest : Continuous (x.1.rest (τ x.1)).W := hWc.comp (continuous_const.add continuous_id)
            have hV_rest : ∀ i, Continuous ((x.1.rest (τ x.1)).V i) := fun i => (hVc i).comp (continuous_const.add continuous_id)
            have hyr : yRec (x.1.record a (τ x.1), restartPair a q b τ x) =
                fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0)) := by
              dsimp only [yRec, restartPair]; rw [decodeRadial_encode ⟨hW_rest, hV_rest⟩]; rfl
            have hWeq : EqOn (decodeAngle (fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0))).2.1.1)
                (x.1.rest (τ x.1)).W (Icc 0 (r : ℝ≥0)) := fun s hs => by
              change decodeAngle (InteractingSLE.Sec2.Assembly.enc (fun w => (x.1.rest (τ x.1)).W (min (r : ℝ≥0) w))) s = (x.1.rest (τ x.1)).W s
              rw [decodeAngle_enc (hW_rest.comp (continuous_const.min continuous_id)), min_eq_right hs.2]
            have hdeq : radialDomain (decodeAngle (fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0))).2.1.1) (r : ℝ≥0) =
                (x.1.rest (τ x.1)).dom (r : ℝ≥0) := by
              ext w; exact ⟨fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver fun s hs => hWeq ⟨bot_le, hs⟩).1 hγ⟩,
                fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver fun s hs => hWeq ⟨bot_le, hs⟩).2 hγ⟩⟩
            have hm_cut : Harmonic (points dWin) ((x.1.atCut a (τ x.1)).harmonic q C) := by
              rw [points_diskWin]; exact N21_1.harmonic_harmonic _ q C
            dsimp only [gR, gR0]; rw [hyr]; simp only [Edom_sb_code, mem_setOf_eq, hdeq, restartPair, hrem_raw,
              coefficients_disk_eq hm_cut, remainder, ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_sum',
              Finset.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
            by_cases h1 : x.1.record a (τ x.1) ∈ U₁ <;>
              by_cases h2 : fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0)) ∈ C₂ ∧
                (boxK sb : Set ℂ) ⊆ (x.1.rest (τ x.1)).dom (r : ℝ≥0) <;>
              simp [indicator, h1, h2]
          have hmS_J : NullMeasurableSet {x : DiskPair | x.1.record a (τ x.1) ∈ U₁ ∧
              fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0)) ∈ C₂ ∧
              (boxK sb : Set ℂ) ⊆ (x.1.rest (τ x.1)).dom (r : ℝ≥0)} J := by
            refine ((hGiven.1.prodMk hGiven.2.1).nullMeasurable ((measurable_fst hU₁).inter hS0_m)).congr ?_
            filter_upwards [hJ_reg] with x ⟨_, _, hWc, hVc⟩
            have hW_rest : Continuous (x.1.rest (τ x.1)).W := hWc.comp (continuous_const.add continuous_id)
            have hV_rest : ∀ i, Continuous ((x.1.rest (τ x.1)).V i) := fun i => (hVc i).comp (continuous_const.add continuous_id)
            have hyr : yRec (x.1.record a (τ x.1), restartPair a q b τ x) =
                fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0)) := by
              dsimp only [yRec, restartPair]; rw [decodeRadial_encode ⟨hW_rest, hV_rest⟩]; rfl
            have hWeq : EqOn (decodeAngle (fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0))).2.1.1)
                (x.1.rest (τ x.1)).W (Icc 0 (r : ℝ≥0)) := fun s hs => by
              change decodeAngle (InteractingSLE.Sec2.Assembly.enc (fun w => (x.1.rest (τ x.1)).W (min (r : ℝ≥0) w))) s = (x.1.rest (τ x.1)).W s
              rw [decodeAngle_enc (hW_rest.comp (continuous_const.min continuous_id)), min_eq_right hs.2]
            have hdeq : radialDomain (decodeAngle (fullRecordCode ((x.1.rest (τ x.1)).record (x.1.atCut a (τ x.1)) (r : ℝ≥0))).2.1.1) (r : ℝ≥0) =
                (x.1.rest (τ x.1)).dom (r : ℝ≥0) := by
              ext w; exact ⟨fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver fun s hs => hWeq ⟨bot_le, hs⟩).1 hγ⟩,
                fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver fun s hs => hWeq ⟨bot_le, hs⟩).2 hγ⟩⟩
            simp [mem_preimage, mem_inter_iff, Edom_sb_code, hyr, hdeq]
          rw [integral_congr_ae hJ_L, integral_congr_ae hJ_R, integral_indicator₀ hmS_J, integral_indicator₀ hmS_J,
            integral_const_mul]
          exact hInt_PT_J U₁ hU₁ C₂ hC₂
        have hf0_eq : fL0 =ᵐ[μ] fR0 := ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
          (fun s _ _ => (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top μ _)).mono'
            hfL0_sm.aestronglyMeasurable.restrict (ae_of_all _ fun z =>
              (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                (integrable_const (1 : ℝ)) (ae_of_all _ fun y => by dsimp only [gL0]; split_ifs <;> simp [cis])).trans (by simp))))
          (fun s _ _ => (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top μ _)).mono'
            hfR0_sm.aestronglyMeasurable.restrict (ae_of_all _ fun z =>
              (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                (integrable_const (1 : ℝ)) (ae_of_all _ fun y => by
                  dsimp only [gR0]; split_ifs
                  · rw [norm_mul]; simp only [cis, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hcg_norm
                  · simp)).trans (by simp))))
          (fun s hs _ => hset0 s hs)
        have hcont_K : ∀ᵐ z ∂μ, ∀ᵐ y ∂K z, Continuous y.1.W ∧ ∀ i, Continuous (y.1.V i) := by
          filter_upwards [hLegal_ae, hFst_ae] with z hzL hzF
          obtain ⟨e, F, X', B', hSDE, hXm, hlaw⟩ := Classical.epsilon_spec ((n21_1 q b C hq).1 z.2.2 hzL.1).2.1.exists
          have h1 : ∀ᵐ w ∂radial q (b / Real.sqrt q) z.2.2, Continuous w.W ∧ ∀ i, Continuous (w.V i) := by
            rw [← hlaw, ae_map_iff hXm IGBlueprint.Lib.RadTransfer.measurableSet_cont]
            filter_upwards [hSDE.2.2.2.2] with ω hs; exact ⟨hs.1.1, hs.1.2.1⟩
          exact ae_of_ae_map measurable_fst.aemeasurable (hzF.symm ▸ h1)
        filter_upwards [hf0_eq, hcont_K, hκK] with z hfz hcz hκz
        have hm_z : Harmonic (points dWin) (z.2.2.harmonic q C) := by
          rw [points_diskWin]; exact N21_1.harmonic_harmonic z.2.2 q C
        have hmS : NullMeasurableSet {y : DiskPair | fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) ∈ C₂ ∧ (boxK sb : Set ℂ) ⊆ y.1.dom (r : ℝ≥0)} (K z) := by
          refine ((hyRec_m.comp (measurable_const.prodMk measurable_id)) (hC₂m.inter hEdom_sb_m)).nullMeasurableSet.congr ?_
          filter_upwards [hcz] with y ⟨hWc, hVc⟩
          have hyr : yRec (z, y) = fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) := by
            dsimp only [yRec]; rw [decodeRadial_encode ⟨hWc, hVc⟩]
          have hWeq : EqOn (decodeAngle (fullRecordCode (y.1.record z.2.2 (r : ℝ≥0))).2.1.1) y.1.W (Icc 0 (r : ℝ≥0)) := fun s hs => by
            change decodeAngle (InteractingSLE.Sec2.Assembly.enc (fun w => y.1.W (min (r : ℝ≥0) w))) s = y.1.W s
            rw [decodeAngle_enc (hWc.comp (continuous_const.min continuous_id)), min_eq_right hs.2]
          have hdeq : radialDomain (decodeAngle (fullRecordCode (y.1.record z.2.2 (r : ℝ≥0))).2.1.1) (r : ℝ≥0) = y.1.dom (r : ℝ≥0) := by
            ext w; exact ⟨fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver fun s hs => hWeq ⟨bot_le, hs⟩).1 hγ⟩,
              fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver fun s hs => hWeq ⟨bot_le, hs⟩).2 hγ⟩⟩
          simp [mem_preimage, mem_inter_iff, Edom_sb_code, hyr, hdeq]
        have hL_eq : ∫ y in {y : DiskPair | fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) ∈ C₂ ∧ (boxK sb : Set ℂ) ⊆ y.1.dom (r : ℝ≥0)},
            cis (∑ i, uR i * coefficients v (z.2.2.harmonic q C) y.2 i) *
              cis (remainder v (z.2.2.harmonic q C) y.2 φp) ∂K z = fL0 z := by
          dsimp only [fL0]; rw [hκz, ← integral_indicator₀ hmS]
          refine integral_congr_ae ?_
          filter_upwards [hcz] with y ⟨hWc, hVc⟩
          have hyr : yRec (z, y) = fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) := by
            dsimp only [yRec]; rw [decodeRadial_encode ⟨hWc, hVc⟩]
          have hWeq : EqOn (decodeAngle (fullRecordCode (y.1.record z.2.2 (r : ℝ≥0))).2.1.1) y.1.W (Icc 0 (r : ℝ≥0)) := fun s hs => by
            change decodeAngle (InteractingSLE.Sec2.Assembly.enc (fun w => y.1.W (min (r : ℝ≥0) w))) s = y.1.W s
            rw [decodeAngle_enc (hWc.comp (continuous_const.min continuous_id)), min_eq_right hs.2]
          have hdeq : radialDomain (decodeAngle (fullRecordCode (y.1.record z.2.2 (r : ℝ≥0))).2.1.1) (r : ℝ≥0) = y.1.dom (r : ℝ≥0) := by
            ext w; exact ⟨fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver fun s hs => hWeq ⟨bot_le, hs⟩).1 hγ⟩,
              fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver fun s hs => hWeq ⟨bot_le, hs⟩).2 hγ⟩⟩
          dsimp only [gL0]; rw [hyr]; simp only [Edom_sb_code, mem_setOf_eq, hdeq, hrem_raw,
            coefficients_disk_eq hm_z, remainder, ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_sum',
            Finset.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
          by_cases h : fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) ∈ C₂ ∧ (boxK sb : Set ℂ) ⊆ y.1.dom (r : ℝ≥0) <;>
            simp [indicator, h]
        have hR_eq : charGaussian 0 (∑ i, uR i ^ 2) *
            ∫ y in {y : DiskPair | fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) ∈ C₂ ∧ (boxK sb : Set ℂ) ⊆ y.1.dom (r : ℝ≥0)},
              cis (remainder v (z.2.2.harmonic q C) y.2 φp) ∂K z = fR0 z := by
          dsimp only [fR0]; rw [hκz, ← integral_const_mul, ← integral_indicator₀ hmS]
          refine integral_congr_ae ?_
          filter_upwards [hcz] with y ⟨hWc, hVc⟩
          have hyr : yRec (z, y) = fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) := by
            dsimp only [yRec]; rw [decodeRadial_encode ⟨hWc, hVc⟩]
          have hWeq : EqOn (decodeAngle (fullRecordCode (y.1.record z.2.2 (r : ℝ≥0))).2.1.1) y.1.W (Icc 0 (r : ℝ≥0)) := fun s hs => by
            change decodeAngle (InteractingSLE.Sec2.Assembly.enc (fun w => y.1.W (min (r : ℝ≥0) w))) s = y.1.W s
            rw [decodeAngle_enc (hWc.comp (continuous_const.min continuous_id)), min_eq_right hs.2]
          have hdeq : radialDomain (decodeAngle (fullRecordCode (y.1.record z.2.2 (r : ℝ≥0))).2.1.1) (r : ℝ≥0) = y.1.dom (r : ℝ≥0) := by
            ext w; exact ⟨fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver fun s hs => hWeq ⟨bot_le, hs⟩).1 hγ⟩,
              fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver fun s hs => hWeq ⟨bot_le, hs⟩).2 hγ⟩⟩
          dsimp only [gR0]; rw [hyr]; simp only [Edom_sb_code, mem_setOf_eq, hdeq, hrem_raw,
            coefficients_disk_eq hm_z, remainder, ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_sum',
            Finset.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
          by_cases h : fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) ∈ C₂ ∧ (boxK sb : Set ℂ) ⊆ y.1.dom (r : ℝ≥0) <;>
            simp [indicator, h]
        rw [hL_eq, hR_eq, hfz]
      exact (ae_ball_iff h𝒞_count).2 hFiber_PT
    -- Countable intersection over ALL `(r, sb, m)` and ALL `(r, sb, n, j, u, p)`!
    have hall_rsm := ae_all_iff.2 fun r : ℚ≥0 => ae_all_iff.2 fun sb : RatBox => ae_all_iff.2 fun m : ℕ => hPerTest r sb m
    have hall_pt := ae_all_iff.2 fun r : ℚ≥0 => ae_all_iff.2 fun sb : RatBox => ae_all_iff.2 fun n : ℕ =>
      ae_all_iff.2 fun j : Fin n → ℕ => ae_all_iff.2 fun u : Fin n → ℚ => ae_all_iff.2 fun p : N2_2Integrand.RatIdx => by
        letI : PolishSpace 𝓓^{⊤}_{boxK sb}(ℂ, ℝ) := inferInstance
        by_cases hg : GramSchmidtGood (hboxK_sub sb) (fun i => TopologicalSpace.denseSeq 𝓓^{⊤}_{boxK sb}(ℂ, ℝ) (j i))
        · exact (hPerPT r sb n j u p hg).mono fun z hz _ => hz
        · exact ae_of_all _ fun _ h => absurd h hg
    filter_upwards [hGiven.2.2.2.1, hLegal_ae, hFst_ae, hLife_ae, hall_rsm, hall_pt] with z hKzP hzL hzF hzLife hzr hzpt
    haveI : IsProbabilityMeasure (K z) := hKzP
    have hreg_Kz : ∀ᵐ y ∂K z, y.1.valid ∧ y.1.life = ⊤ ∧ Continuous y.1.W ∧ ∀ i, Continuous (y.1.V i) := by
      have hval := ((n21_1 q b C hq).1 z.2.2 hzL.1).2.2.2.2
      obtain ⟨e, F, X', B', hSDE, hXm, hlaw⟩ := Classical.epsilon_spec ((n21_1 q b C hq).1 z.2.2 hzL.1).2.1.exists
      have hcont : ∀ᵐ u ∂radial q (b / Real.sqrt q) z.2.2, Continuous u.W ∧ ∀ i, Continuous (u.V i) := by
        rw [← hlaw, ae_map_iff hXm IGBlueprint.Lib.RadTransfer.measurableSet_cont]
        filter_upwards [hSDE.2.2.2.2] with ω hs; exact ⟨hs.1.1, hs.1.2.1⟩
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (hzF.symm ▸ hval.and hcont), hzLife]
        with y ⟨⟨hv, -⟩, hc1, hc2⟩ hl; exact ⟨hv, hl, hc1, hc2⟩
    -- Upgrade from countable `denseTest sb m` to ALL `φ : DiskTest` via `𝓓^{⊤}_{boxK sb}` density + dominated convergence!
    have hRat_all : ∀ (r : ℚ≥0) (φ : DiskTest), ∀ᵐ y ∂K z, tsupport (φ : ℂ → ℝ) ⊆ y.1.dom (r : ℝ≥0) →
        condExp (readSigma (K z) (fun u : DiskPair => u.1.record z.2.2 (r : ℝ≥0))) (K z) (fun u => cis (u.2 φ)) y =
          charGaussian (against (y.1.survivorMean z.2.2 q b C (r : ℝ≥0)) φ) (greenCov (y.1.dom (r : ℝ≥0)) φ φ) := by
      intro r φ
      let m_r := readSigma (K z) (fun u : DiskPair => u.1.record z.2.2 (r : ℝ≥0))
      have hm_r_le : m_r ≤ inferInstance := readSigma_le _ _
      -- For every `sb : RatBox` with `tsupport φ ⊆ boxK sb`, pick a deterministic sequence `m_k` with
      -- `denseTest sb (m_k) → φ` in `𝓓^{⊤}_{boxK sb}` (hence in `DiskTest`, all supported in `boxK sb`)!
      have hPerBox : ∀ sb : RatBox, tsupport (φ : ℂ → ℝ) ⊆ (boxK sb : Set ℂ) →
          ∀ᵐ y ∂K z, (boxK sb : Set ℂ) ⊆ y.1.dom (r : ℝ≥0) →
            condExp m_r (K z) (fun u => cis (u.2 φ)) y =
              charGaussian (against (y.1.survivorMean z.2.2 q b C (r : ℝ≥0)) φ) (greenCov (y.1.dom (r : ℝ≥0)) φ φ) := by
        intro sb hφ_box
        let X := 𝓓^{⊤}_{boxK sb}(ℂ, ℝ)
        letI : PolishSpace X := inferInstance
        letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
        let fφ : X := ⟨φ, φ.contDiff, fun w hw => image_eq_zero_of_notMem_tsupport fun hm => hw (hφ_box hm)⟩
        have hmk (k : ℕ) : ∃ m : ℕ, dist (TopologicalSpace.denseSeq X m) fφ < ((k : ℝ) + 1)⁻¹ := by
          obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt fφ (by positivity)
          exact ⟨m, by simpa [dist_comm] using hm⟩
        choose mk hmk_spec using hmk
        have hseqX : Tendsto (fun k => TopologicalSpace.denseSeq X (mk k)) atTop (𝓝 fφ) := by
          rw [tendsto_iff_dist_tendsto_zero]
          exact squeeze_zero (fun _ => dist_nonneg) (fun k => (hmk_spec k).le)
            (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
        have hseqD : Tendsto (fun k => denseTest sb (mk k)) atTop (𝓝 φ) := by
          have hf_eq : TestFunction.ofSupportedInCLM ℝ (hboxK_sub sb) fφ = φ := by ext w; rfl
          rw [← hf_eq]
          exact (TestFunction.ofSupportedInCLM ℝ (hboxK_sub sb)).continuous.continuousAt.tendsto.comp hseqX
        have hr_rs : RecordStop ((K z).map Prod.fst) Radial.past (fun _ => (r : ℝ≥0)) :=
          ⟨aemeasurable_const, fun t => ⟨if (r : ℝ≥0) ≤ t then univ else ∅,
            ⟨if (r : ℝ≥0) ≤ t then univ else ∅, by split_ifs <;> simp, by split_ifs <;> rfl⟩,
            ae_of_all _ fun _ => by split_ifs <;> simp [*]⟩⟩
        obtain ⟨E_sb, hEsb_m, hEsb_ae⟩ := exists_readSigma_subset_dom_of_radial hq hzL.1 hzF hzLife hr_rs
          (boxK sb).isCompact sb.2
        -- Pass `k → ∞` in set integrals over every `B ∈ m_r` with `B ⊆ E_sb`!
        have hY_int : Integrable (fun u : DiskPair => cis (u.2 φ)) (K z) :=
          (integrable_const (1 : ℝ)).mono' ((Continuous.measurable (by unfold cis; fun_prop)).comp
            ((N25_2.measurable_eval φ).comp measurable_snd)).aestronglyMeasurable (ae_of_all _ fun _ => by simp [cis])
        have hlim_sb : ∀ᵐ y ∂K z, y ∈ E_sb →
            Tendsto (fun k => charGaussian (against (y.1.survivorMean z.2.2 q b C (r : ℝ≥0)) (denseTest sb (mk k)))
                (greenCov (y.1.dom (r : ℝ≥0)) (denseTest sb (mk k)) (denseTest sb (mk k))))
              atTop (𝓝 (charGaussian (against (y.1.survivorMean z.2.2 q b C (r : ℝ≥0)) φ) (greenCov (y.1.dom (r : ℝ≥0)) φ φ))) := by
          filter_upwards [hreg_Kz, hEsb_ae] with y hy hEy hyE
          have hbox_sub : (boxK sb : Set ℂ) ⊆ y.1.dom (r : ℝ≥0) := hEy.mp hyE
          have hdom_open : IsOpen (y.1.dom (r : ℝ≥0)) := RadGen.isOpen_radialDomain (contW hy.2.2.1 (r : ℝ≥0))
          have hf_eq : TestFunction.ofSupportedInCLM ℝ (hboxK_sub sb) fφ = φ := by ext w; rfl
          have hlim_v := htendsto_greenCov_box hdom_open (fun _ hw => RadSew.radialDomain_subset_D hw) sb hbox_sub hseqX
          rw [hf_eq] at hlim_v
          have hlim_m : Tendsto (fun k => against (y.1.survivorMean z.2.2 q b C (r : ℝ≥0)) (denseTest sb (mk k)))
              atTop (𝓝 (against (y.1.survivorMean z.2.2 q b C (r : ℝ≥0)) φ)) := by
            have hcont_sm : ContinuousOn (y.1.survivorMean z.2.2 q b C (r : ℝ≥0)) (y.1.dom (r : ℝ≥0)) :=
              fun w hw => (survivorMean_harmonic y.1 hy.2.2.1 z.2.2 q b C (r : ℝ≥0) w hw).1.continuousAt.continuousWithinAt
            let W : Window := ⟨y.1.dom (r : ℝ≥0), hdom_open⟩
            let T_sm : X →L[ℝ] ℝ := (regular W (y.1.survivorMean z.2.2 q b C (r : ℝ≥0))).comp
              (TestFunction.ofSupportedInCLM ℝ hbox_sub)
            have hT_ap (g : X) : T_sm g = against (y.1.survivorMean z.2.2 q b C (r : ℝ≥0))
                (TestFunction.ofSupportedInCLM ℝ (hboxK_sub sb) g) := by
              change regular W (y.1.survivorMean z.2.2 q b C (r : ℝ≥0)) (TestFunction.ofSupportedInCLM ℝ hbox_sub g) = _
              rw [N25_2.regular_apply (hcont_sm.locallyIntegrableOn hdom_open.measurableSet)]; rfl
            simpa only [hT_ap, hf_eq] using (T_sm.continuous.tendsto fφ).comp hseqX
          unfold charGaussian
          exact Complex.continuous_exp.continuousAt.tendsto.comp
            ((tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_m)).sub
              ((Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_v).div_const 2))
        have hce_k_asm (k : ℕ) : AEStronglyMeasurable[m_r] (E_sb.indicator fun y =>
            charGaussian (against (y.1.survivorMean z.2.2 q b C (r : ℝ≥0)) (denseTest sb (mk k)))
              (greenCov (y.1.dom (r : ℝ≥0)) (denseTest sb (mk k)) (denseTest sb (mk k)))) (K z) := by
          refine (stronglyMeasurable_condExp (m := m_r) (μ := K z)
            (f := fun u : DiskPair => cis (u.2 (denseTest sb (mk k))))).indicator hEsb_m |>.aestronglyMeasurable.congr ?_
          filter_upwards [hzr r sb (mk k), hEsb_ae] with y hy hEy
          by_cases hyE : y ∈ E_sb
          · simp only [indicator_of_mem hyE]; exact hy ((hdense_supp sb (mk k)).trans (hEy.mp hyE))
          · simp [hyE]
        have hf_sb_asm : AEStronglyMeasurable[m_r] (E_sb.indicator fun y =>
            charGaussian (against (y.1.survivorMean z.2.2 q b C (r : ℝ≥0)) φ) (greenCov (y.1.dom (r : ℝ≥0)) φ φ)) (K z) :=
          aestronglyMeasurable_of_tendsto_ae atTop hce_k_asm (hlim_sb.mono fun y hy => by
            by_cases hyE : y ∈ E_sb
            · simp only [indicator_of_mem hyE]; exact hy hyE
            · simp only [indicator_of_notMem hyE]; exact tendsto_const_nhds)
        have hset_eq : ∀ B, MeasurableSet[m_r] B →
            ∫ y in B ∩ E_sb, cis (y.2 φ) ∂K z =
            ∫ y in B ∩ E_sb, charGaussian (against (y.1.survivorMean z.2.2 q b C (r : ℝ≥0)) φ)
              (greenCov (y.1.dom (r : ℝ≥0)) φ φ) ∂K z := by
          intro B hB
          let A_sb := B ∩ E_sb
          have hAsb_m : MeasurableSet[m_r] A_sb := hB.inter hEsb_m
          have hL : Tendsto (fun k => ∫ y in A_sb, cis (y.2 (denseTest sb (mk k))) ∂K z) atTop (𝓝 (∫ y in A_sb, cis (y.2 φ) ∂K z)) :=
            tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
              (fun k => ((Continuous.measurable (by unfold cis; fun_prop)).comp
                ((N25_2.measurable_eval _).comp measurable_snd)).aestronglyMeasurable.restrict)
              (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top _ _))
              (fun _ => ae_of_all _ fun _ => by simp [cis])
              (ae_of_all _ fun y => (Continuous.tendsto (by unfold cis; fun_prop) _).comp ((y.2.continuous.tendsto φ).comp hseqD))
          have hR : Tendsto (fun k => ∫ y in A_sb, charGaussian
                (against (y.1.survivorMean z.2.2 q b C (r : ℝ≥0)) (denseTest sb (mk k)))
                (greenCov (y.1.dom (r : ℝ≥0)) (denseTest sb (mk k)) (denseTest sb (mk k))) ∂K z)
              atTop (𝓝 (∫ y in A_sb, charGaussian (against (y.1.survivorMean z.2.2 q b C (r : ℝ≥0)) φ)
                (greenCov (y.1.dom (r : ℝ≥0)) φ φ) ∂K z)) := by
            refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
              (fun k => ((hce_k_asm k).mono hm_r_le).restrict.congr (by
                filter_upwards [ae_restrict_mem (hm_r_le _ hAsb_m)] with y hy; simp [indicator_of_mem hy.2]))
              (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top _ _))
              (fun k => by
                filter_upwards [ae_restrict_of_ae hreg_Kz] with y hy
                unfold charGaussian; rw [Complex.norm_exp]; simp [Complex.sub_re, Complex.mul_re]
                have h0 : 0 ≤ greenCov (y.1.dom (r : ℝ≥0)) (denseTest sb (mk k)) (denseTest sb (mk k)) :=
                  InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg
                    (RadGen.isOpen_radialDomain (contW hy.2.2.1 (r : ℝ≥0)))
                    (fun _ hw => RadSew.radialDomain_subset_D hw) _
                exact Real.exp_le_one_iff.2 (by linarith))
              (by filter_upwards [ae_restrict_of_ae hlim_sb, ae_restrict_mem (hm_r_le _ hAsb_m)] with y hy hyA; exact hy hyA.2)
          have hk_eq (k : ℕ) : ∫ y in A_sb, cis (y.2 (denseTest sb (mk k))) ∂K z =
              ∫ y in A_sb, charGaussian (against (y.1.survivorMean z.2.2 q b C (r : ℝ≥0)) (denseTest sb (mk k)))
                (greenCov (y.1.dom (r : ℝ≥0)) (denseTest sb (mk k)) (denseTest sb (mk k))) ∂K z := by
            have hYk : Integrable (fun u : DiskPair => cis (u.2 (denseTest sb (mk k)))) (K z) :=
              (integrable_const (1 : ℝ)).mono' ((Continuous.measurable (by unfold cis; fun_prop)).comp
                ((N25_2.measurable_eval _).comp measurable_snd)).aestronglyMeasurable (ae_of_all _ fun _ => by simp [cis])
            rw [← setIntegral_condExp hm_r_le hYk hAsb_m]
            refine setIntegral_congr_ae (hm_r_le _ hAsb_m) ?_
            filter_upwards [hzr r sb (mk k), hEsb_ae] with y hy hEy hyA
            exact hy ((hdense_supp sb (mk k)).trans (hEy.mp hyA.2))
          exact tendsto_nhds_unique (hL.congr hk_eq) hR
        have hEq_ind : E_sb.indicator (condExp m_r (K z) (fun u => cis (u.2 φ))) =ᵐ[K z]
            E_sb.indicator (fun y => charGaussian (against (y.1.survivorMean z.2.2 q b C (r : ℝ≥0)) φ) (greenCov (y.1.dom (r : ℝ≥0)) φ φ)) := by
          refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hm_r_le
            (fun _ _ _ => (integrable_condExp.indicator (hm_r_le _ hEsb_m)).integrableOn)
            (fun _ _ _ => ((integrable_const (1 : ℝ)).mono' (hf_sb_asm.mono hm_r_le) (by
              filter_upwards [hreg_Kz] with y hy
              by_cases hyE : y ∈ E_sb
              · rw [indicator_of_mem hyE]; unfold charGaussian; rw [Complex.norm_exp]; simp [Complex.sub_re, Complex.mul_re]
                have h0 : 0 ≤ greenCov (y.1.dom (r : ℝ≥0)) φ φ :=
                  InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg
                    (RadGen.isOpen_radialDomain (contW hy.2.2.1 (r : ℝ≥0)))
                    (fun _ hw => RadSew.radialDomain_subset_D hw) φ
                exact Real.exp_le_one_iff.2 (by linarith)
              · rw [indicator_of_notMem hyE, norm_zero]; exact zero_le_one)).integrableOn)
            (fun B hB _ => ?_) ((stronglyMeasurable_condExp (m := m_r) (μ := K z) (f := fun u => cis (u.2 φ))).indicator hEsb_m).aestronglyMeasurable hf_sb_asm
          rw [setIntegral_indicator (hm_r_le _ hEsb_m), setIntegral_indicator (hm_r_le _ hEsb_m),
            setIntegral_condExp hm_r_le hY_int (hB.inter hEsb_m)]
          exact hset_eq B hB
        filter_upwards [hEq_ind, hEsb_ae] with y hy hEy hbox
        simpa [indicator_of_mem (hEy.mpr hbox)] using hy
      have hall_box := ae_all_iff.2 fun sb : RatBox => by
        by_cases h : tsupport (φ : ℂ → ℝ) ⊆ (boxK sb : Set ℂ)
        · exact (hPerBox sb h).mono fun y hy _ hbox => hy hbox
        · exact ae_of_all _ fun _ h' => absurd h' h
      filter_upwards [hreg_Kz, hall_box] with y hy hbox hφ_dom
      -- Cover compact `tsupport φ ⊆ y.1.dom r` by a finite rational ball union `sb : RatBox` with `tsupport φ ⊆ boxK sb ⊆ y.1.dom r`!
      have hdom_open : IsOpen (y.1.dom (r : ℝ≥0)) := RadGen.isOpen_radialDomain (contW hy.2.2.1 (r : ℝ≥0))
      have hcov : ∀ w ∈ tsupport (φ : ℂ → ℝ), ∃ p : (ℚ × ℚ) × ℚ,
          w ∈ Metric.ball ((p.1.1 : ℝ) + (p.1.2 : ℝ) * I) (p.2 : ℝ) ∧
          Metric.closedBall ((p.1.1 : ℝ) + (p.1.2 : ℝ) * I) (p.2 : ℝ) ⊆ y.1.dom (r : ℝ≥0) := by
        intro w hw
        obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1 hdom_open w (hφ_dom hw)
        obtain ⟨qx, hqx1, hqx2⟩ := exists_rat_btwn (show w.re - δ / 4 < w.re by linarith)
        obtain ⟨qy, hqy1, hqy2⟩ := exists_rat_btwn (show w.im - δ / 4 < w.im by linarith)
        obtain ⟨rad, hr1, hr2⟩ := exists_rat_btwn (show δ / 2 < 3 * δ / 4 by linarith)
        refine ⟨((qx, qy), rad), ?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm]
          have h1 := Complex.norm_le_abs_re_add_abs_im (w - ((qx : ℝ) + (qy : ℝ) * I))
          simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
            Complex.sub_im, Complex.add_im, zero_add, Complex.mul_im] at h1
          have hre : |w.re - (qx : ℝ)| < δ / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
          have him : |w.im - (qy : ℝ)| < δ / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
          linarith
        · intro u hu; apply hδsub
          rw [Metric.mem_closedBall, dist_eq_norm] at hu; rw [Metric.mem_ball, dist_eq_norm]
          have h1 := Complex.norm_le_abs_re_add_abs_im (((qx : ℝ) + (qy : ℝ) * I) - w)
          simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
            Complex.sub_im, Complex.add_im, zero_add, Complex.mul_im] at h1
          have hre : |(qx : ℝ) - w.re| < δ / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
          have him : |(qy : ℝ) - w.im| < δ / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
          calc ‖u - w‖ = ‖(u - ((qx : ℝ) + (qy : ℝ) * I)) + (((qx : ℝ) + (qy : ℝ) * I) - w)‖ := by ring_nf
            _ ≤ ‖u - ((qx : ℝ) + (qy : ℝ) * I)‖ + ‖((qx : ℝ) + (qy : ℝ) * I) - w‖ := norm_add_le _ _
            _ < δ := by linarith
      choose pB hpB_in hpB_sub using hcov
      obtain ⟨F, hF⟩ := φ.hasCompactSupport.isCompact.elim_finite_subcover
        (fun w : {w // w ∈ tsupport (φ : ℂ → ℝ)} => Metric.ball (((pB w.1 w.2).1.1 : ℝ) + ((pB w.1 w.2).1.2 : ℝ) * I) ((pB w.1 w.2).2 : ℝ))
        (fun _ => isOpen_ball) (fun w hw => mem_iUnion.2 ⟨⟨w, hw⟩, hpB_in w hw⟩)
      let S : Finset ((ℚ × ℚ) × ℚ) := F.image fun w => pB w.1 w.2
      have hcl_dom : closure (ratU S) ⊆ y.1.dom (r : ℝ≥0) := by
        have hcl_sub : closure (ratU S) ⊆ ⋃ p ∈ S, Metric.closedBall ((p.1.1 : ℝ) + (p.1.2 : ℝ) * I) (p.2 : ℝ) :=
          closure_minimal (iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall)
            (S.isCompact_biUnion fun _ _ => isCompact_closedBall _ _).isClosed
        refine hcl_sub.trans ?_
        rintro u hu; simp only [mem_iUnion, S, Finset.mem_image] at hu
        obtain ⟨_, ⟨w, _, rfl⟩, hub⟩ := hu; exact hpB_sub w.1 w.2 hub
      let sb : RatBox := ⟨S, hcl_dom.trans fun _ hw => RadSew.radialDomain_subset_D hw⟩
      have hφ_sb : tsupport (φ : ℂ → ℝ) ⊆ (boxK sb : Set ℂ) := by
        refine hF.trans (subset_trans ?_ subset_closure)
        rintro u hu; simp only [mem_iUnion] at hu; obtain ⟨w, hwF, hub⟩ := hu
        exact mem_iUnion₂.2 ⟨pB w.1 w.2, Finset.mem_image.2 ⟨w, hwF, rfl⟩, hub⟩
      exact hbox sb hφ_sb hcl_dom
    -- Upgrade `hzpt` to `ProjectionTest (K z) (readSigma (K z) (record z.2.2 r)) Prod.snd (z.2.2.harmonic q C) (dom r)` for ALL `r : ℚ≥0`!
    have hPT_all : ∀ r : ℚ≥0,
        ProjectionTest (K z) (readSigma (K z) (fun u : DiskPair => u.1.record z.2.2 (r : ℝ≥0)))
          Prod.snd (z.2.2.harmonic q C) (fun y => y.1.dom (r : ℝ≥0)) := by
      intro r n v hv u
      let m_r := readSigma (K z) (fun u : DiskPair => u.1.record z.2.2 (r : ℝ≥0))
      have hm_r_le : m_r ≤ inferInstance := readSigma_le _ _
      have hm_z : Harmonic (points dWin) (z.2.2.harmonic q C) := by
        rw [points_diskWin]; exact N21_1.harmonic_harmonic z.2.2 q C
      have hr_rs : RecordStop ((K z).map Prod.fst) Radial.past (fun _ => (r : ℝ≥0)) :=
        ⟨aemeasurable_const, fun t => ⟨if (r : ℝ≥0) ≤ t then univ else ∅,
          ⟨if (r : ℝ≥0) ≤ t then univ else ∅, by split_ifs <;> simp, by split_ifs <;> rfl⟩,
          ae_of_all _ fun _ => by split_ifs <;> simp [*]⟩⟩
      let recM (y : DiskPair) : FullRecCode := fullRecordCode ((decodeRadial (encodeRadial y.1)).record z.2.2 (r : ℝ≥0))
      have hrecM_m : Measurable recM :=
        measurable_fullRecordCode.comp ((measurable_record_eval z.2.2).comp ((measurable_encodeRadial.comp measurable_fst).prodMk measurable_const))
      have hrecM_ae : ∀ᵐ y ∂K z, recM y = fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) :=
        hreg_Kz.mono fun y hy => by dsimp only [recM]; rw [decodeRadial_encode ⟨hy.2.2.1, hy.2.2.2⟩]
      have hB_code : ∀ B, MeasurableSet[m_r] B → ∃ C₂ : Set FullRecCode, MeasurableSet C₂ ∧ B =ᵐ[K z] recM ⁻¹' C₂ := by
        intro B hB
        induction hB with
        | basic S hSb =>
          obtain ⟨_, ⟨_, ⟨T, hTm, rfl⟩, hSae⟩⟩ := hSb
          refine ⟨decodeFullRecord ⁻¹' T, measurable_decodeFullRecord hTm, ?_⟩
          filter_upwards [hSae, hreg_Kz, hrecM_ae] with y hy hcy hry
          change (y ∈ S) = (decodeFullRecord (recM y) ∈ T)
          rw [hry, decodeFullRecord_fullRecordCode_cont ⟨hcy.2.2.1, hcy.2.2.2⟩]; exact propext hy
        | empty => exact ⟨∅, MeasurableSet.empty, EventuallyEq.rfl⟩
        | compl S _ ih => obtain ⟨C, hCm, hCae⟩ := ih; exact ⟨Cᶜ, hCm.compl, hCae.mono fun y hy => by simp [hy]⟩
        | iUnion f _ ih =>
          choose C hCm hCae using ih
          refine ⟨⋃ k, C k, MeasurableSet.iUnion hCm, ?_⟩
          filter_upwards [ae_all_iff.2 hCae] with y hy; simp [hy]
      -- For every `sb : RatBox` with `∀ i, tsupport (v i) ⊆ boxK sb`, prove the `ProjectionTest` formula on `{(boxK sb : Set ℂ) ⊆ y.1.dom r}`!
      have hPerBox_PT : ∀ sb : RatBox, (∀ i : Fin n, tsupport (v i : ℂ → ℝ) ⊆ (boxK sb : Set ℂ)) →
          ∀ᵐ y ∂K z, (boxK sb : Set ℂ) ⊆ y.1.dom (r : ℝ≥0) →
            condExp (m_r ⊔ observed (remainder v (z.2.2.harmonic q C) ∘ Prod.snd)) (K z)
              (fun w => cis (∑ i, u i * coefficients v (z.2.2.harmonic q C) w.2 i)) y =
            charGaussian 0 (∑ i, u i ^ 2) := by
        intro sb hv_sb
        obtain ⟨E_sb, hEsb_m, hEsb_ae⟩ := exists_readSigma_subset_dom_of_radial hq hzL.1 hzF hzLife hr_rs
          (boxK sb).isCompact sb.2
        let X := 𝓓^{⊤}_{boxK sb}(ℂ, ℝ)
        letI : PolishSpace X := inferInstance
        letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
        let fv : Fin n → X := fun i => ⟨v i, (v i).contDiff, fun w hw => image_eq_zero_of_notMem_tsupport fun hm => hw (hv_sb i hm)⟩
        have hfv_on : OrthonormalTests (fun i => TestFunction.ofSupportedInCLM ℝ (hboxK_sub sb) (fv i)) := by
          have heq (i : Fin n) : TestFunction.ofSupportedInCLM ℝ (hboxK_sub sb) (fv i) = v i := by ext w; rfl
          simpa only [heq] using hv
        have hjk (k : ℕ) (i : Fin n) : ∃ m : ℕ, dist (TopologicalSpace.denseSeq X m) (fv i) < ((k : ℝ) + 1)⁻¹ := by
          obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt (fv i) (by positivity)
          exact ⟨m, by simpa [dist_comm] using hm⟩
        choose jk hjk_spec using hjk
        have hseq_j (i : Fin n) : Tendsto (fun k => TopologicalSpace.denseSeq X (jk k i)) atTop (𝓝 (fv i)) := by
          rw [tendsto_iff_dist_tendsto_zero]
          exact squeeze_zero (fun _ => dist_nonneg) (fun k => (hjk_spec k i).le)
            (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
        obtain ⟨hev_gs, hgs_lim⟩ := tendsto_gramSchmidtBox (hboxK_sub sb) hfv_on hseq_j
        have huk (k : ℕ) (i : Fin n) : ∃ q0 : ℚ, u i < (q0 : ℝ) ∧ (q0 : ℝ) < u i + ((k : ℝ) + 1)⁻¹ :=
          exists_rat_btwn (show u i < u i + ((k : ℝ) + 1)⁻¹ by positivity)
        choose uk huk1 huk2 using huk
        have huk_lim (i : Fin n) : Tendsto (fun k => (uk k i : ℝ)) atTop (𝓝 (u i)) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
              (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)))
            (fun k => (huk1 k i).le) (fun k => (huk2 k i).le)
        -- Pass `k → ∞` on each `C₂ ∈ 𝒞_code`, `sgn : Bool`, `p : RatIdx`, then extend by Dynkin π-λ to ALL `B ∈ m_r`!
        have hAllC_PT : ∀ (sgn : Bool) (p : N2_2Integrand.RatIdx) (C₂ : Set FullRecCode), MeasurableSet C₂ →
            ∫ y in recM ⁻¹' C₂ ∩ E_sb,
              cis ((if sgn then (1 : ℝ) else -1) * (∑ i, u i * coefficients v (z.2.2.harmonic q C) y.2 i)) *
                cis (remainder v (z.2.2.harmonic q C) y.2 (diskRatTest p)) ∂K z =
            charGaussian 0 (∑ i, u i ^ 2) *
            ∫ y in recM ⁻¹' C₂ ∩ E_sb, cis (remainder v (z.2.2.harmonic q C) y.2 (diskRatTest p)) ∂K z := by
          intro sgn p C₂ hC₂
          let fL_v (y : DiskPair) : ℂ :=
            cis ((if sgn then (1 : ℝ) else -1) * (∑ i, u i * coefficients v (z.2.2.harmonic q C) y.2 i)) *
              cis (remainder v (z.2.2.harmonic q C) y.2 (diskRatTest p))
          let fR_v (y : DiskPair) : ℂ :=
            charGaussian 0 (∑ i, u i ^ 2) * cis (remainder v (z.2.2.harmonic q C) y.2 (diskRatTest p))
          have hfL_int : Integrable fL_v (K z) := by
            refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun _ => by simp [fL_v, cis])
            have h1 : Measurable fun y : DiskPair => cis ((if sgn then (1 : ℝ) else -1) * (∑ i, u i * y.2 (dirTest (v i)))) :=
              (Continuous.measurable (by unfold cis; fun_prop)).comp
                (measurable_const.mul (Finset.measurable_sum _ fun i _ => ((N25_2.measurable_eval (dirTest (v i))).comp measurable_snd).const_mul _))
            have h2 : Measurable fun y : DiskPair => cis (y.2 (diskRatTest p) - ∑ i, y.2 (dirTest (v i)) * regular dWin (v i : ℂ → ℝ) (diskRatTest p)) :=
              (Continuous.measurable (by unfold cis; fun_prop)).comp
                (((N25_2.measurable_eval (diskRatTest p)).comp measurable_snd).sub
                  (Finset.measurable_sum _ fun i _ => ((N25_2.measurable_eval (dirTest (v i))).comp measurable_snd).mul_const _))
            refine (h1.mul h2).aestronglyMeasurable.congr (ae_of_all _ fun y => ?_)
            simp only [fL_v, coefficients_disk_eq hm_z, remainder, ContinuousLinearMap.sub_apply,
              ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
          have hfR_int : Integrable fR_v (K z) := by
            have hcg_n : ‖charGaussian 0 (∑ i, u i ^ 2)‖ ≤ 1 := by
              unfold charGaussian; rw [Complex.norm_exp]; simp [Complex.sub_re, Complex.mul_re]
              exact Real.exp_le_one_iff.2 (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (u i)])
            refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun _ => by
              dsimp only [fR_v]; rw [norm_mul]; simp only [cis, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hcg_n)
            have h2 : Measurable fun y : DiskPair => cis (y.2 (diskRatTest p) - ∑ i, y.2 (dirTest (v i)) * regular dWin (v i : ℂ → ℝ) (diskRatTest p)) :=
              (Continuous.measurable (by unfold cis; fun_prop)).comp
                (((N25_2.measurable_eval (diskRatTest p)).comp measurable_snd).sub
                  (Finset.measurable_sum _ fun i _ => ((N25_2.measurable_eval (dirTest (v i))).comp measurable_snd).mul_const _))
            refine (measurable_const.mul h2).aestronglyMeasurable.congr (ae_of_all _ fun y => ?_)
            simp only [fR_v, coefficients_disk_eq hm_z, remainder, ContinuousLinearMap.sub_apply,
              ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
          have hset_ae (T : Set FullRecCode) :
              (recM ⁻¹' T ∩ E_sb : Set DiskPair) =ᵐ[K z]
              {y : DiskPair | fullRecordCode (y.1.record z.2.2 (r : ℝ≥0)) ∈ T ∧ (boxK sb : Set ℂ) ⊆ y.1.dom (r : ℝ≥0)} := by
            filter_upwards [hrecM_ae, hEsb_ae] with y hy hEy
            simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, eq_iff_iff, hy, hEy]
          have hBasic_PT : ∀ C ∈ 𝒞_code, ∫ y in recM ⁻¹' C ∩ E_sb, fL_v y ∂K z = ∫ y in recM ⁻¹' C ∩ E_sb, fR_v y ∂K z := by
            intro C hC
            let vk (k : ℕ) : Fin n → DiskTest :=
              fun i => TestFunction.ofSupportedInCLM ℝ (hboxK_sub sb) (gramSchmidtBox (hboxK_sub sb) (fun l => TopologicalSpace.denseSeq X (jk k l)) i)
            let ukS (k : ℕ) : Fin n → ℚ := fun i => if sgn then uk k i else -uk k i
            have hukS_lim (i : Fin n) : Tendsto (fun k => (ukS k i : ℝ)) atTop (𝓝 ((if sgn then (1 : ℝ) else -1) * u i)) := by
              cases sgn with
              | true => simpa [ukS] using huk_lim i
              | false => simpa [ukS] using (huk_lim i).neg
            have hukS_sq : Tendsto (fun k => charGaussian 0 (∑ i, (ukS k i : ℝ) ^ 2)) atTop (𝓝 (charGaussian 0 (∑ i, u i ^ 2))) := by
              have hs : Tendsto (fun k => ∑ i, (ukS k i : ℝ) ^ 2) atTop (𝓝 (∑ i, u i ^ 2)) := by
                refine tendsto_finset_sum _ fun i _ => ?_
                have h1 := (hukS_lim i).pow 2
                have h2 : ((if sgn then (1 : ℝ) else -1) * u i) ^ 2 = u i ^ 2 := by split_ifs <;> ring
                rwa [h2] at h1
              unfold charGaussian
              exact Complex.continuous_exp.continuousAt.tendsto.comp
                (tendsto_const_nhds.sub ((Complex.continuous_ofReal.continuousAt.tendsto.comp hs).div_const 2))
            have hk_id : ∀ᶠ k in atTop,
                ∫ y in recM ⁻¹' C ∩ E_sb,
                  cis (∑ i, (ukS k i : ℝ) * coefficients (vk k) (z.2.2.harmonic q C) y.2 i) *
                    cis (remainder (vk k) (z.2.2.harmonic q C) y.2 (diskRatTest p)) ∂K z =
                ∫ y in recM ⁻¹' C ∩ E_sb,
                  charGaussian 0 (∑ i, (ukS k i : ℝ) ^ 2) *
                    cis (remainder (vk k) (z.2.2.harmonic q C) y.2 (diskRatTest p)) ∂K z := by
              refine hev_gs.mono fun k hk => ?_
              rw [integral_const_mul, setIntegral_congr_set (hset_ae C), setIntegral_congr_set (hset_ae C)]
              exact hzpt r sb n (jk k) (ukS k) p hk C hC
            have hfv_eq (i : Fin n) : TestFunction.ofSupportedInCLM ℝ (hboxK_sub sb) (fv i) = v i := by ext w; rfl
            have hL_t : Tendsto (fun k => ∫ y in recM ⁻¹' C ∩ E_sb,
                  cis (∑ i, (ukS k i : ℝ) * coefficients (vk k) (z.2.2.harmonic q C) y.2 i) *
                    cis (remainder (vk k) (z.2.2.harmonic q C) y.2 (diskRatTest p)) ∂K z)
                atTop (𝓝 (∫ y in recM ⁻¹' C ∩ E_sb, fL_v y ∂K z)) := by
              refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
                (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top (K z) _)) (fun _ => ae_of_all _ fun _ => by simp [cis]) ?_
              · have h1 : Measurable fun y : DiskPair => cis (∑ i, (ukS k i : ℝ) * y.2 (dirTest (vk k i))) :=
                  (Continuous.measurable (by unfold cis; fun_prop)).comp
                    (Finset.measurable_sum _ fun i _ => ((N25_2.measurable_eval (dirTest (vk k i))).comp measurable_snd).const_mul _)
                have h2 : Measurable fun y : DiskPair => cis (y.2 (diskRatTest p) - ∑ i, y.2 (dirTest (vk k i)) * regular dWin (vk k i : ℂ → ℝ) (diskRatTest p)) :=
                  (Continuous.measurable (by unfold cis; fun_prop)).comp
                    (((N25_2.measurable_eval (diskRatTest p)).comp measurable_snd).sub
                      (Finset.measurable_sum _ fun i _ => ((N25_2.measurable_eval (dirTest (vk k i))).comp measurable_snd).mul_const _))
                refine (h1.mul h2).aestronglyMeasurable.restrict.congr (ae_of_all _ fun y => ?_)
                simp only [coefficients_disk_eq hm_z, remainder, ContinuousLinearMap.sub_apply,
                  ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
              · refine ae_of_all _ fun y => ?_
                have hc_t := tendsto_finset_sum (Finset.univ : Finset (Fin n)) fun i _ =>
                  (hukS_lim i).mul (tendsto_coefficients_of_tendsto_box (hboxK_sub sb) hm_z hgs_lim y.2 i)
                have hr_t := tendsto_remainder_apply_of_tendsto_box (hboxK_sub sb) hm_z hgs_lim y.2 (diskRatTest p)
                simp_rw [hfv_eq] at hc_t hr_t
                have hsum_eq : (∑ i, ((if sgn then (1 : ℝ) else -1) * u i) * coefficients v (z.2.2.harmonic q C) y.2 i) =
                    (if sgn then (1 : ℝ) else -1) * (∑ i, u i * coefficients v (z.2.2.harmonic q C) y.2 i) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
                rw [hsum_eq] at hc_t
                exact ((Continuous.tendsto (by unfold cis; fun_prop) _).comp hc_t).mul
                  ((Continuous.tendsto (by unfold cis; fun_prop) _).comp hr_t)
            have hR_t : Tendsto (fun k => ∫ y in recM ⁻¹' C ∩ E_sb,
                  charGaussian 0 (∑ i, (ukS k i : ℝ) ^ 2) *
                    cis (remainder (vk k) (z.2.2.harmonic q C) y.2 (diskRatTest p)) ∂K z)
                atTop (𝓝 (∫ y in recM ⁻¹' C ∩ E_sb, fR_v y ∂K z)) := by
              refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
                (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top (K z) _)) (fun k => ae_of_all _ fun _ => by
                  rw [norm_mul]; simp only [cis, Complex.norm_exp_ofReal_mul_I, mul_one]
                  unfold charGaussian; rw [Complex.norm_exp]; simp [Complex.sub_re, Complex.mul_re]
                  exact Real.exp_le_one_iff.2 (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (ukS k i : ℝ)])) ?_
              · have h2 : Measurable fun y : DiskPair => cis (y.2 (diskRatTest p) - ∑ i, y.2 (dirTest (vk k i)) * regular dWin (vk k i : ℂ → ℝ) (diskRatTest p)) :=
                  (Continuous.measurable (by unfold cis; fun_prop)).comp
                    (((N25_2.measurable_eval (diskRatTest p)).comp measurable_snd).sub
                      (Finset.measurable_sum _ fun i _ => ((N25_2.measurable_eval (dirTest (vk k i))).comp measurable_snd).mul_const _))
                refine (measurable_const.mul h2).aestronglyMeasurable.restrict.congr (ae_of_all _ fun y => ?_)
                simp only [coefficients_disk_eq hm_z, remainder, ContinuousLinearMap.sub_apply,
                  ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
              · refine ae_of_all _ fun y => ?_
                have hr_t := tendsto_remainder_apply_of_tendsto_box (hboxK_sub sb) hm_z hgs_lim y.2 (diskRatTest p)
                simp_rw [hfv_eq] at hr_t
                exact hukS_sq.mul ((Continuous.tendsto (by unfold cis; fun_prop) _).comp hr_t)
            exact tendsto_nhds_unique (hL_t.congr' hk_id) hR_t
          rw [← integral_const_mul]
          change ∫ y in recM ⁻¹' C₂ ∩ E_sb, fL_v y ∂K z = ∫ y in recM ⁻¹' C₂ ∩ E_sb, fR_v y ∂K z
          induction C₂, hC₂ using MeasurableSpace.induction_on_inter h𝒞_gen.symm h𝒞_pi with
          | empty => simp
          | basic C hC => exact hBasic_PT C hC
          | compl C hCm ih =>
            have huniv : ∫ y in E_sb, fL_v y ∂K z = ∫ y in E_sb, fR_v y ∂K z := by
              obtain ⟨en, hen⟩ := (Countable.exists_surjective I_pi)
              let gn (k : ℕ) : Set FullRecCode :=
                {p0 : FullRecCode | (p0.1, p0.2.1) ∈ (en k).1.1 ∧ p0.2.2 ∈ paramWord (en k).2.1 '' (en k).2.2.1}
              have hgn_mem (k : ℕ) : gn k ∈ 𝒞_code := subset_generatePiSystem_self 𝒢_code ⟨en k, rfl⟩
              have hgn_m (k : ℕ) : MeasurableSet (gn k) := h𝒞_meas _ (hgn_mem k)
              have hgn_cov : (⋃ k : ℕ, gn k) = univ := by
                ext p0; simp only [mem_iUnion, mem_univ, iff_true]
                obtain ⟨U, hUB, hpU, _⟩ := TopologicalSpace.isBasis_countableBasis.exists_subset_of_mem_open
                  (mem_univ (p0.1, p0.2.1)) isOpen_univ
                let N := p0.2.2.data.length
                obtain ⟨V, hVB, huV, _⟩ := (TopologicalSpace.isBasis_countableBasis (α := ParamWord N)).exists_subset_of_mem_open
                  (mem_univ (readParamWord N p0.2.2)) isOpen_univ
                obtain ⟨k, hk⟩ := hen ⟨⟨U, hUB⟩, ⟨N, ⟨V, hVB⟩⟩⟩
                exact ⟨k, by simp [gn, hk, hpU, readParamWord, paramWord_read N (a := p0.2.2) rfl, huV]⟩
              have hfin_eq (m : ℕ) :
                  ∫ y in recM ⁻¹' (⋃ k ≤ m, gn k) ∩ E_sb, fL_v y ∂K z =
                  ∫ y in recM ⁻¹' (⋃ k ≤ m, gn k) ∩ E_sb, fR_v y ∂K z := by
                let F := Finset.range (m + 1)
                have hF_eq : (⋃ k ≤ m, gn k) = ⋃ i ∈ F, gn i := by ext p0; simp [F, Nat.lt_succ_iff]
                rw [hF_eq]
                have hInter (S : Finset ℕ) (hS : S.Nonempty) :
                    ∫ y in recM ⁻¹' (⋂ i ∈ S, gn i) ∩ E_sb, fL_v y ∂K z =
                    ∫ y in recM ⁻¹' (⋂ i ∈ S, gn i) ∩ E_sb, fR_v y ∂K z := by
                  by_cases hne : (⋂ i ∈ S, gn i).Nonempty
                  · refine hBasic_PT _ ?_
                    induction hS using Finset.Nonempty.cons_induction with
                    | singleton i => simpa using hgn_mem i
                    | cons i T hi hT ih =>
                      have hneT : (⋂ j ∈ T, gn j).Nonempty := hne.mono fun p0 hp0 => by simp_all
                      have heq : (⋂ j ∈ Finset.cons i T hi, gn j) = gn i ∩ ⋂ j ∈ T, gn j := by ext p0; simp
                      rw [heq]; exact h𝒞_pi _ (hgn_mem i) _ (ih hneT) (heq ▸ hne)
                  · rw [Set.not_nonempty_iff_eq_empty.1 hne]; simp
                have hIE (f : DiskPair → ℂ) (hf : IntegrableOn f E_sb (K z)) :
                    ∫ y in recM ⁻¹' (⋃ i ∈ F, gn i) ∩ E_sb, f y ∂K z =
                    ∑ S ∈ F.powerset.filter Finset.Nonempty, ((-1 : ℂ) ^ (S.card + 1)) *
                      ∫ y in recM ⁻¹' (⋂ i ∈ S, gn i) ∩ E_sb, f y ∂K z := by
                  have hpt (p0 : FullRecCode) :
                      ((⋃ i ∈ F, gn i).indicator (fun _ => (1 : ℂ)) p0) =
                      ∑ S ∈ F.powerset.filter Finset.Nonempty, ((-1 : ℂ) ^ (S.card + 1)) *
                        (⋂ i ∈ S, gn i).indicator (fun _ => (1 : ℂ)) p0 := by
                    have hprod : ∏ i ∈ F, ((1 : ℂ) - (gn i).indicator (fun _ => (1 : ℂ)) p0) =
                        1 - (⋃ i ∈ F, gn i).indicator (fun _ => (1 : ℂ)) p0 := by
                      by_cases h : p0 ∈ ⋃ i ∈ F, gn i
                      · rw [indicator_of_mem h, sub_self]; obtain ⟨i, hiF, hpi⟩ := mem_iUnion₂.1 h
                        exact Finset.prod_eq_zero hiF (by simp [hpi])
                      · rw [indicator_of_notMem h, sub_zero]
                        exact Finset.prod_eq_one fun i hiF => by
                          have hni : p0 ∉ gn i := fun hp => h (mem_iUnion₂.2 ⟨i, hiF, hp⟩); simp [hni]
                    have hexp : ∏ i ∈ F, ((1 : ℂ) + (-(gn i).indicator (fun _ => (1 : ℂ)) p0)) =
                        ∑ S ∈ F.powerset, ∏ i ∈ S, (-(gn i).indicator (fun _ => (1 : ℂ)) p0) := by
                      simpa using Finset.prod_add (fun _ => (1 : ℂ)) (fun i => -(gn i).indicator (fun _ => (1 : ℂ)) p0) F
                    have hsplit : ∑ S ∈ F.powerset, ∏ i ∈ S, (-(gn i).indicator (fun _ => (1 : ℂ)) p0) =
                        1 + ∑ S ∈ F.powerset.filter Finset.Nonempty, ((-1 : ℂ) ^ S.card) *
                          (⋂ i ∈ S, gn i).indicator (fun _ => (1 : ℂ)) p0 := by
                      rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset F), Finset.prod_empty]; congr 1
                      have hfilt : F.powerset.erase ∅ = F.powerset.filter Finset.Nonempty := by
                        ext S; simp [Finset.nonempty_iff_ne_empty, and_comm]
                      rw [hfilt]; refine Finset.sum_congr rfl fun S _ => ?_; rw [Finset.prod_neg]; congr 1
                      by_cases hp : p0 ∈ ⋂ i ∈ S, gn i
                      · rw [indicator_of_mem hp]; exact Finset.prod_eq_one fun i hiS => by rw [indicator_of_mem (mem_iInter₂.1 hp i hiS)]
                      · rw [indicator_of_notMem hp]; simp only [mem_iInter, not_forall] at hp
                        obtain ⟨i, hiS, hni⟩ := hp; exact Finset.prod_eq_zero hiS (by simp [hni])
                    have hsub : ∏ i ∈ F, ((1 : ℂ) - (gn i).indicator (fun _ => (1 : ℂ)) p0) =
                        ∏ i ∈ F, ((1 : ℂ) + (-(gn i).indicator (fun _ => (1 : ℂ)) p0)) :=
                      Finset.prod_congr rfl fun _ _ => sub_eq_add_neg _ _
                    have h1 : (⋃ i ∈ F, gn i).indicator (fun _ => (1 : ℂ)) p0 =
                        -(∑ S ∈ F.powerset.filter Finset.Nonempty, ((-1 : ℂ) ^ S.card) *
                          (⋂ i ∈ S, gn i).indicator (fun _ => (1 : ℂ)) p0) := by
                      linear_combination -hprod + hsub + hexp + hsplit
                    rw [h1, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun S _ => by rw [pow_succ]; ring
                  have heq_s (T : Set FullRecCode) (hTm : MeasurableSet T) :
                      ∫ y in recM ⁻¹' T ∩ E_sb, f y ∂K z = ∫ y in E_sb, T.indicator (fun _ => (1 : ℂ)) (recM y) * f y ∂K z := by
                    rw [inter_comm, ← setIntegral_indicator (hrecM_m hTm)]
                    refine setIntegral_congr_fun (hm_r_le _ hEsb_m) fun y _ => ?_
                    by_cases hy : recM y ∈ T <;> simp [hy]
                  have hUm : MeasurableSet (⋃ i ∈ F, gn i) := Finset.measurableSet_biUnion F fun i _ => hgn_m i
                  have hIm (S : Finset ℕ) : MeasurableSet (⋂ i ∈ S, gn i) := Finset.measurableSet_biInter S fun i _ => hgn_m i
                  rw [heq_s _ hUm]
                  simp_rw [fun S => heq_s (⋂ i ∈ S, gn i) (hIm S), ← integral_const_mul]
                  rw [← integral_finset_sum _ fun S _ => ?_]
                  · refine setIntegral_congr_fun (hm_r_le _ hEsb_m) fun y _ => ?_
                    rw [hpt (recM y), Finset.sum_mul]; refine Finset.sum_congr rfl fun S _ => by ring
                  · refine (hf.indicator (hrecM_m (hIm S))).const_mul _ |>.congr (ae_of_all _ fun y => ?_)
                    by_cases hy : recM y ∈ ⋂ i ∈ S, gn i <;> simp [hy]
                rw [hIE _ hfL_int.integrableOn, hIE _ hfR_int.integrableOn]
                exact Finset.sum_congr rfl fun S hS => by rw [hInter S (Finset.mem_filter.1 hS).2]
              have hmono : Monotone fun m => recM ⁻¹' (⋃ k ≤ m, gn k) ∩ E_sb :=
                fun a b hab y ⟨hy1, hy2⟩ => ⟨let ⟨k, hka, hkg⟩ := mem_iUnion₂.1 hy1; mem_iUnion₂.2 ⟨k, hka.trans hab, hkg⟩, hy2⟩
              have hmeas_m (m : ℕ) : MeasurableSet (recM ⁻¹' (⋃ k ≤ m, gn k) ∩ E_sb) :=
                (hrecM_m (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hgn_m k)).inter (hm_r_le _ hEsb_m)
              have hun : (⋃ m, recM ⁻¹' (⋃ k ≤ m, gn k) ∩ E_sb) = E_sb := by
                ext y; simp only [mem_iUnion, mem_inter_iff, mem_preimage]
                constructor
                · rintro ⟨_, _, hy⟩; exact hy
                · intro hy; have := mem_univ (recM y); rw [← hgn_cov] at this
                  obtain ⟨k, hk⟩ := mem_iUnion.1 this; exact ⟨k, mem_iUnion₂.2 ⟨k, le_rfl, hk⟩, hy⟩
              rw [← hun]
              exact tendsto_nhds_unique
                ((tendsto_setIntegral_of_monotone hmeas_m hmono (hun ▸ hfL_int.integrableOn)).congr hfin_eq)
                (tendsto_setIntegral_of_monotone hmeas_m hmono (hun ▸ hfR_int.integrableOn))
            have hdisj : Disjoint (recM ⁻¹' C ∩ E_sb) (recM ⁻¹' Cᶜ ∩ E_sb) :=
              Set.disjoint_left.2 fun _ h1 h2 => h2.1 h1.1
            have hun : (recM ⁻¹' C ∩ E_sb) ∪ (recM ⁻¹' Cᶜ ∩ E_sb) = E_sb := by
              ext y; by_cases h : recM y ∈ C <;> simp [h]
            have h1 := setIntegral_union hdisj ((hrecM_m hCm.compl).inter (hm_r_le _ hEsb_m))
              hfL_int.integrableOn hfL_int.integrableOn
            have h2 := setIntegral_union hdisj ((hrecM_m hCm.compl).inter (hm_r_le _ hEsb_m))
              hfR_int.integrableOn hfR_int.integrableOn
            rw [hun] at h1 h2; linear_combination huniv - ih + h1 - h2
          | iUnion f hfd hfm ih =>
            have hdisj : Pairwise (Disjoint on fun k => recM ⁻¹' f k ∩ E_sb) :=
              fun i₁ i₂ hij => Set.disjoint_left.2 fun y hi hj => Set.disjoint_left.1 (hfd hij) hi.1 hj.1
            have hun : recM ⁻¹' (⋃ k, f k) ∩ E_sb = ⋃ k, (recM ⁻¹' f k ∩ E_sb) := by ext y; simp
            rw [hun, integral_iUnion (fun k => (hrecM_m (hfm k)).inter (hm_r_le _ hEsb_m)) hdisj hfL_int.integrableOn,
              integral_iUnion (fun k => (hrecM_m (hfm k)).inter (hm_r_le _ hEsb_m)) hdisj hfR_int.integrableOn]
            exact tsum_congr ih
        have hPT_Esb := condExp_projection_of_setIntegral_cis hm_r_le measurable_snd hm_z v u hEsb_m
          (fun B hB sgn p => by
            obtain ⟨C₂, hC₂m, hC₂ae⟩ := hB_code B hB
            have hEqB : (B ∩ E_sb : Set DiskPair) =ᵐ[K z] recM ⁻¹' C₂ ∩ E_sb := by
              filter_upwards [hC₂ae] with y hy; simp [mem_inter_iff, hy]
            rw [setIntegral_congr_set hEqB, setIntegral_congr_set hEqB]
            exact hAllC_PT sgn p C₂ hC₂m)
        filter_upwards [hPT_Esb, hEsb_ae] with y hy hEy hbox
        exact hy (hEy.mpr hbox)
      have hall_box_PT := ae_all_iff.2 fun sb : RatBox => by
        by_cases h : ∀ i : Fin n, tsupport (v i : ℂ → ℝ) ⊆ (boxK sb : Set ℂ)
        · exact (hPerBox_PT sb h).mono fun y hy _ hbox => hy hbox
        · exact ae_of_all _ fun _ h' => absurd h' h
      filter_upwards [hreg_Kz, hall_box_PT] with y hy hbox hv_dom
      have hdom_open : IsOpen (y.1.dom (r : ℝ≥0)) := RadGen.isOpen_radialDomain (contW hy.2.2.1 (r : ℝ≥0))
      let Kall : Set ℂ := ⋃ i : Fin n, tsupport (v i : ℂ → ℝ)
      have hKall_c : IsCompact Kall := isCompact_iUnion fun i => (v i).hasCompactSupport.isCompact
      have hKall_sub : Kall ⊆ y.1.dom (r : ℝ≥0) := iUnion_subset hv_dom
      have hcov : ∀ w ∈ Kall, ∃ q0 : (ℚ × ℚ) × ℚ,
          w ∈ Metric.ball ((q0.1.1 : ℝ) + (q0.1.2 : ℝ) * I) (q0.2 : ℝ) ∧
          Metric.closedBall ((q0.1.1 : ℝ) + (q0.1.2 : ℝ) * I) (q0.2 : ℝ) ⊆ y.1.dom (r : ℝ≥0) := by
        intro w hw
        obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1 hdom_open w (hKall_sub hw)
        obtain ⟨qx, hqx1, hqx2⟩ := exists_rat_btwn (show w.re - δ / 4 < w.re by linarith)
        obtain ⟨qy, hqy1, hqy2⟩ := exists_rat_btwn (show w.im - δ / 4 < w.im by linarith)
        obtain ⟨rad, hr1, hr2⟩ := exists_rat_btwn (show δ / 2 < 3 * δ / 4 by linarith)
        refine ⟨((qx, qy), rad), ?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm]
          have h1 := Complex.norm_le_abs_re_add_abs_im (w - ((qx : ℝ) + (qy : ℝ) * I))
          simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
            Complex.sub_im, Complex.add_im, zero_add, Complex.mul_im] at h1
          have hre : |w.re - (qx : ℝ)| < δ / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
          have him : |w.im - (qy : ℝ)| < δ / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
          linarith
        · intro w' hw'; apply hδsub
          rw [Metric.mem_closedBall, dist_eq_norm] at hw'; rw [Metric.mem_ball, dist_eq_norm]
          have h1 := Complex.norm_le_abs_re_add_abs_im (((qx : ℝ) + (qy : ℝ) * I) - w)
          simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
            Complex.sub_im, Complex.add_im, zero_add, Complex.mul_im] at h1
          have hre : |(qx : ℝ) - w.re| < δ / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
          have him : |(qy : ℝ) - w.im| < δ / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
          calc ‖w' - w‖ = ‖(w' - ((qx : ℝ) + (qy : ℝ) * I)) + (((qx : ℝ) + (qy : ℝ) * I) - w)‖ := by ring_nf
            _ ≤ ‖w' - ((qx : ℝ) + (qy : ℝ) * I)‖ + ‖((qx : ℝ) + (qy : ℝ) * I) - w‖ := norm_add_le _ _
            _ < δ := by linarith
      choose pB hpB_in hpB_sub using hcov
      obtain ⟨F, hF⟩ := hKall_c.elim_finite_subcover
        (fun w : {w // w ∈ Kall} => Metric.ball (((pB w.1 w.2).1.1 : ℝ) + ((pB w.1 w.2).1.2 : ℝ) * I) ((pB w.1 w.2).2 : ℝ))
        (fun _ => isOpen_ball) (fun w hw => mem_iUnion.2 ⟨⟨w, hw⟩, hpB_in w hw⟩)
      let S : Finset ((ℚ × ℚ) × ℚ) := F.image fun w => pB w.1 w.2
      have hcl_dom : closure (ratU S) ⊆ y.1.dom (r : ℝ≥0) := by
        have hcl_sub : closure (ratU S) ⊆ ⋃ q0 ∈ S, Metric.closedBall ((q0.1.1 : ℝ) + (q0.1.2 : ℝ) * I) (q0.2 : ℝ) :=
          closure_minimal (iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall)
            (S.isCompact_biUnion fun _ _ => isCompact_closedBall _ _).isClosed
        refine hcl_sub.trans ?_
        rintro w' hw'; simp only [mem_iUnion, S, Finset.mem_image] at hw'
        obtain ⟨_, ⟨w, _, rfl⟩, hwb⟩ := hw'; exact hpB_sub w.1 w.2 hwb
      let sb : RatBox := ⟨S, hcl_dom.trans fun _ hw => RadSew.radialDomain_subset_D hw⟩
      have hv_sb : ∀ i : Fin n, tsupport (v i : ℂ → ℝ) ⊆ (boxK sb : Set ℂ) := fun i =>
        (subset_iUnion _ i).trans (hF.trans (subset_trans (by
          rintro w' hw'; simp only [mem_iUnion] at hw'; obtain ⟨w, hwF, hwb⟩ := hw'
          exact mem_iUnion₂.2 ⟨pB w.1 w.2, Finset.mem_image.2 ⟨w, hwF, rfl⟩, hwb⟩) subset_closure))
      exact hbox sb hv_sb hcl_dom
    refine ⟨?_, hPT_all, hRat_all⟩
    -- At `r = 0`: `y.1.dom 0 = D`, `y.1.survivorMean z.2.2 q b C 0 = z.2.2.harmonic q C` `(K z)`-a.e.,
    -- so integrating `hRat_all 0 φ` over `univ` identifies the characteristic function of `(K z).map Prod.snd`
    -- with that of `gffLaw dWin (z.2.2.harmonic q C)`, and `diskField_map_eq_of_char` concludes!
    have hinit_Kz : ∀ᵐ y ∂K z, y.1.W 0 = z.2.2.w ∧ ∀ i : z.2.2.Idx, y.1.V i.val 0 = z.2.2.v i := by
      obtain ⟨e, F, X', B', hSDE, hXm, hlaw⟩ := Classical.epsilon_spec ((n21_1 q b C hq).1 z.2.2 hzL.1).2.1.exists
      have h1 : ∀ᵐ u ∂radial q (b / Real.sqrt q) z.2.2, u.W 0 = z.2.2.w ∧ ∀ i : z.2.2.Idx, u.V i.val 0 = z.2.2.v i := by
        have hm0 : MeasurableSet {u : Radial | u.W 0 = z.2.2.w ∧ ∀ i : z.2.2.Idx, u.V i.val 0 = z.2.2.v i} :=
          (measurableSet_eq_fun ((measurable_pi_apply 0).comp N20_1T.measurable_W) measurable_const).inter
            (MeasurableSet.iInter fun i => measurableSet_eq_fun
              ((measurable_pi_apply 0).comp ((measurable_pi_apply i.val).comp N20_1Z.measurable_V)) measurable_const)
        rw [← hlaw, ae_map_iff hXm hm0]
        filter_upwards [hSDE.2.2.2.2, hSDE.2.2.1.1.eval_zero_ae_eq_zero] with ω hs hb0
        exact radial_initial_state hs hb0
      exact ae_of_ae_map measurable_fst.aemeasurable (hzF.symm ▸ h1)
    have hm_loc : LocallyIntegrableOn (z.2.2.harmonic q C) (points dWin) :=
      (N21_1.harmonic_harmonic z.2.2 q C).continuousOn.locallyIntegrableOn dWin.isOpen.measurableSet
    haveI : IsProbabilityMeasure (gffLaw dWin (z.2.2.harmonic q C)) :=
      N25_2.isProbabilityMeasure_gffLaw diskWin_admissible hm_loc
    have hchar_eq : ∀ φ : DiskTest,
        ∫ y, cexp (I * ((y.2 φ : ℝ) : ℂ)) ∂K z =
        ∫ h, cexp (I * ((h φ : ℝ) : ℂ)) ∂gffLaw dWin (z.2.2.harmonic q C) := by
      intro φ
      -- LHS via `integral_condExp` on `hRat_all 0 φ`:
      have hLHS : ∫ y, cexp (I * ((y.2 φ : ℝ) : ℂ)) ∂K z =
          charGaussian (against (z.2.2.harmonic q C) φ) (greenCov D φ φ) := by
        have hcis : (fun y : DiskPair => cexp (I * ((y.2 φ : ℝ) : ℂ))) = fun y => cis (y.2 φ) :=
          funext fun y => by unfold cis; rw [mul_comm]
        rw [hcis, ← integral_condExp (readSigma_le (K z) (fun u : DiskPair => u.1.record z.2.2 0))]
        have hae0 : condExp (readSigma (K z) (fun u : DiskPair => u.1.record z.2.2 0)) (K z) (fun u => cis (u.2 φ)) =ᵐ[K z]
            fun _ => charGaussian (against (z.2.2.harmonic q C) φ) (greenCov D φ φ) := by
          filter_upwards [hRat_all 0 φ, hreg_Kz, hinit_Kz] with y hy ⟨_, _, hWc, _⟩ ⟨hW0, hV0⟩
          have hdom0 : y.1.dom 0 = D := by
            ext w; constructor
            · exact fun hw => RadSew.radialDomain_subset_D hw
            · intro hwD; exact ⟨fun _ => w, rfl, fun _ _ => hwD, fun u hu => by
                have hu0 : u = 0 := le_antisymm hu.2 hu.1; subst hu0
                simp only [NNReal.coe_zero, Icc_self]
                rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_self, nhdsWithin_empty]; exact tendsto_bot⟩
          have hsub0 : tsupport (φ : ℂ → ℝ) ⊆ y.1.dom 0 := by
            rw [hdom0]; simpa [dWin, win, isOpen_ball.interior_eq] using φ.tsupport_subset
          rw [hy hsub0, hdom0]
          have hsm0 : EqOn (y.1.survivorMean z.2.2 q b C 0) (z.2.2.harmonic q C) D := by
            intro w hwD
            have hW0c := contW hWc 0
            have hg0 : y.1.g 0 w = w := by
              have hsol : DiskSol y.1.W 0 w (fun _ => w) := ⟨rfl, fun _ _ => hwD, fun u hu => by
                have hu0 : u = 0 := le_antisymm hu.2 hu.1; subst hu0
                simp only [NNReal.coe_zero, Icc_self]
                rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_self, nhdsWithin_empty]; exact tendsto_bot⟩
              exact radialMap_eq hsol
            have hat0 : y.1.atCut z.2.2 0 = z.2.2 := by
              unfold Radial.atCut; rw [hW0]
              cases hzw : z.2.2 with | mk w0 data =>
              simp only [CircleWord.mk.injEq, true_and]
              apply List.ext_getElem (by simp)
              intro i hi1 hi2
              simp only [List.getElem_ofFn]
              have hv := hV0 ⟨i, by simpa [hzw] using hi2⟩
              simp [CircleWord.v, CircleWord.ρ, CircleWord.turns, hzw] at hv ⊢
              exact Prod.ext hv (Prod.ext rfl rfl)
            have hlr0 : logRatio (y.1.dom 0) (y.1.g 0) 0 w = 0 := by
              obtain ⟨hl, hl0, hle⟩ := radialMap_logRatio_spec hW0c
              exact eqOn_of_exp_eqOn_preconnected (hdom0.symm ▸ (convex_ball (0 : ℂ) 1).isPreconnected)
                (RadGen.zero_mem_radialDomain hW0c) hl.continuousOn continuousOn_const
                (fun u hu => by
                  rw [hle u hu, Complex.exp_zero]
                  have huD : u ∈ D := hdom0 ▸ hu
                  have hgu : y.1.g 0 u = u := radialMap_eq ⟨rfl, fun _ _ => huD, fun v hv => by
                    have hv0 : v = 0 := le_antisymm hv.2 hv.1; subst hv0
                    simp only [NNReal.coe_zero, Icc_self]
                    rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_self, nhdsWithin_empty]; exact tendsto_bot⟩
                  by_cases hu0 : u = 0
                  · subst hu0; simp [RadGen.deriv_radialMap_zero hW0c]
                  · simp [hu0, hgu, div_self hu0]) (by simpa using hl0) (hdom0.symm ▸ hwD)
            have hld0 : logDeriv (y.1.dom 0) (y.1.g 0) 0 w = 0 := by
              obtain ⟨hl, hl0, hle⟩ := radialMap_logDeriv_spec hW0c
              exact eqOn_of_exp_eqOn_preconnected (hdom0.symm ▸ (convex_ball (0 : ℂ) 1).isPreconnected)
                (RadGen.zero_mem_radialDomain hW0c) hl.continuousOn continuousOn_const
                (fun u hu => by
                  rw [hle u hu, Complex.exp_zero]
                  have hev : y.1.g 0 =ᶠ[𝓝 u] id := Filter.mem_of_superset (RadGen.isOpen_D.mem_nhds (hdom0 ▸ hu))
                    fun v hv => radialMap_eq ⟨rfl, fun _ _ => hv, fun s hs => by
                      have hs0 : s = 0 := le_antisymm hs.2 hs.1; subst hs0
                      simp only [NNReal.coe_zero, Icc_self]
                      rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_self, nhdsWithin_empty]; exact tendsto_bot⟩
                  rw [hev.deriv_eq, deriv_id'']) (by simpa using hl0) (hdom0.symm ▸ hwD)
            unfold Radial.survivorMean
            rw [hg0, hat0, hlr0, hld0]; simp
          congr 2
          exact integral_congr_ae (ae_of_all _ fun w => by
            by_cases hw0 : φ w = 0
            · simp [hw0]
            · rw [hsm0 (by simpa [dWin, win, isOpen_ball.interior_eq] using φ.tsupport_subset (subset_tsupport _ hw0))])
        rw [integral_congr_ae hae0, integral_const, probReal_univ, one_smul]
      -- RHS from `gff_gffLaw dWin (z.2.2.harmonic q C)`:
      have hRHS : ∫ h, cexp (I * ((h φ : ℝ) : ℂ)) ∂gffLaw dWin (z.2.2.harmonic q C) =
          charGaussian (against (z.2.2.harmonic q C) φ) (greenCov D φ φ) := by
        have hZ := N25_2.isZeroBoundaryGFF_gffLaw diskWin_admissible hm_loc
        have hcf0 := (hZ.process.gaussian.hasGaussianLaw_eval φ).charFun_map_real 1
        rw [charFun_apply_real, integral_map (hZ.process.measurable φ).aemeasurable
          (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable,
          hZ.process.centered φ, ← covariance_self (hZ.process.measurable φ).aemeasurable,
          hZ.process.covariance_eq φ φ] at hcf0
        have hsh : ∀ h : DiskField, cexp (I * ((h φ : ℝ) : ℂ)) =
            cexp (I * ((against (z.2.2.harmonic q C) φ : ℝ) : ℂ)) *
            cexp (1 * (((h - regular dWin (z.2.2.harmonic q C)) φ : ℝ) : ℂ) * I) := fun h => by
          rw [← Complex.exp_add]; congr 1
          change _ = _ + 1 * ((h φ - regular dWin (z.2.2.harmonic q C) φ : ℝ) : ℂ) * I
          rw [N25_2.regular_apply hm_loc]; unfold against; push_cast; ring
        simp_rw [hsh, integral_const_mul, hcf0]
        unfold charGaussian; rw [← Complex.exp_add]; congr 1
        have hcov_eq : zeroGFFTestCov dWin φ φ = greenCov D φ φ := by
          simp [greenCov, points, dWin, win, isOpen_ball.interior_eq]
        rw [hcov_eq]; push_cast; ring
      rw [hLHS, hRHS]
    -- Apply `diskField_map_eq_of_char` on `(K z).map Prod.snd` vs `gffLaw dWin (z.2.2.harmonic q C)`!
    have hmap_id : (gffLaw dWin (z.2.2.harmonic q C)).map id = gffLaw dWin (z.2.2.harmonic q C) := Measure.map_id
    -- Use `diskField_map_eq_of_char` on the product probability measure `(K z).prod (gffLaw dWin (z.2.2.harmonic q C))`!
    have hprod_eq := diskField_map_eq_of_char (γ := (K z).prod (gffLaw dWin (z.2.2.harmonic q C)))
      (F := fun p => p.1.2) (G := fun p => p.2) (measurable_snd.comp measurable_fst) measurable_snd
      fun φ => by
        rw [integral_prod _ ((integrable_const (1 : ℝ)).mono' ((Complex.measurable_exp.comp
          (measurable_const.mul (Complex.measurable_ofReal.comp ((N25_2.measurable_eval φ).comp (measurable_snd.comp measurable_fst))))).aestronglyMeasurable)
          (ae_of_all _ fun _ => by rw [IGBlueprint.Lib.N2_2Mix.norm_cexp_I_mul])),
          integral_prod _ ((integrable_const (1 : ℝ)).mono' ((Complex.measurable_exp.comp
          (measurable_const.mul (Complex.measurable_ofReal.comp ((N25_2.measurable_eval φ).comp measurable_snd)))).aestronglyMeasurable)
          (ae_of_all _ fun _ => by rw [IGBlueprint.Lib.N2_2Mix.norm_cexp_I_mul]))]
        simp only [integral_const, probReal_univ, one_smul]
        exact hchar_eq φ
    have h1 : ((K z).prod (gffLaw dWin (z.2.2.harmonic q C))).map (fun p : DiskPair × DiskField => p.1.2) = (K z).map Prod.snd := by
      rw [show (fun p : DiskPair × DiskField => p.1.2) = Prod.snd ∘ Prod.fst from rfl,
        ← Measure.map_map measurable_snd measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    have h2 : ((K z).prod (gffLaw dWin (z.2.2.harmonic q C))).map (fun p : DiskPair × DiskField => p.2) = gffLaw dWin (z.2.2.harmonic q C) := by
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    rwa [h1, h2] at hprod_eq
  filter_upwards [hGiven.2.2.2.1, hLegal_ae, hFst_ae, hLife_ae, hSnd_and_Rat] with z hKzP hzL hzF hzLife ⟨hzS, hzPT, hzRat⟩
  haveI : IsProbabilityMeasure (K z) := hKzP
  exact ⟨hzL, diskSurvival_of_rat hq hzL ⟨hzF, hzS⟩ hzLife hzPT hzRat⟩

end IGBlueprint.Lib.N24_2
