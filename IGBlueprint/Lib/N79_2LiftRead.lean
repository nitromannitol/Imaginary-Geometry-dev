import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.N21_1PartsDefs
import IGBlueprint.Lib.N21_1DiskKilled
import IGBlueprint.Lib.N21_1RestartCore
import IGBlueprint.Lib.N29_1BankPush
import IGBlueprint.Lib.N29_2FieldIndex
import IGBlueprint.Lib.N34_2_Reciprocal
import IGBlueprint.Lib.N34_2_Restart
import IGBlueprint.Lib.N21_3CenterChart
import IGBlueprint.Lib.N2_3Restrict
import LQGMetric.Field.StandardBorelRange
import SupercriticalConformalCovariance.TV.DiskCovariance

/-!
# The lift of the reduced field of the punctured disk (node 79.1, `LiftRead`)

The field of the disk is a measurable function of the word and of the field of the punctured disk
taken modulo constants.  Two facts give it.  A zero-boundary field on the disk is a measurable
function of its restriction to the punctured disk, since a test cut off near the origin has small
Green energy.  The additive constant is read from the word: the pushed bank tests have mass one and
small Green energy, so their pairing with the field minus the harmonic mean of the word tends to
zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_2LiftRead

open IGBlueprint IGBlueprint.Lib

/-- the zero-boundary field of the disk -/
abbrev zb : Measure DiskField := gffLaw dWin fun _ => 0

theorem zb_field : IsZeroBoundaryGFF dWin id zb :=
  N25_2.isZeroBoundaryGFF_gffLaw_zero N21_1Pair.diskWin_admissible

/-- tests of small energy pair to zero along a subsequence -/
theorem ae_subseq (χ : ℕ → Test dWin)
    (h : Tendsto (fun n => greenCov (points dWin) (χ n) (χ n)) atTop (𝓝 0)) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧
      ∀ᵐ T ∂zb, Tendsto (fun k => T (χ (n k))) atTop (𝓝 0) := by
  have hex : ∀ k : ℕ, ∃ n, greenCov (points dWin) (χ n) (χ n) < (1 / 2 : ℝ) ^ k ∧ k ≤ n := fun k =>
    ((h.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 2) ^ k))).and
      (eventually_ge_atTop k)).exists
  choose n hn hk using hex
  refine ⟨n, tendsto_atTop_mono hk tendsto_id, ?_⟩
  have hP : IsProbabilityMeasure zb :=
    N25_2.isProbabilityMeasure_gffLaw N21_1Pair.diskWin_admissible locallyIntegrableOn_zero
  have hX := zb_field.process
  have h2 : ∀ φ : Test dWin, ∫⁻ T, ENNReal.ofReal ((T φ) ^ 2) ∂zb =
      ENNReal.ofReal (greenCov (points dWin) φ φ) := by
    intro φ
    have hL : MemLp (fun T : DiskField => T φ) 2 zb := (hX.gaussian.hasGaussianLaw_eval φ).memLp_two
    have hv : Var[fun T : DiskField => T φ; zb] = greenCov (points dWin) φ φ := by
      rw [← covariance_self hL.aemeasurable]; exact hX.covariance_eq φ φ
    rw [← ofReal_integral_eq_lintegral_ofReal hL.integrable_sq
      (ae_of_all _ fun T => sq_nonneg _), ← hv,
      variance_of_integral_eq_zero hL.aemeasurable (hX.centered φ)]
  have hm : ∀ k, Measurable fun T : DiskField => ENNReal.ofReal ((T (χ (n k))) ^ 2) := fun k =>
    ((measurable_distOn_apply (χ (n k))).pow_const 2).ennreal_ofReal
  have hsum : ∫⁻ T, ∑' k, ENNReal.ofReal ((T (χ (n k))) ^ 2) ∂zb ≠ ∞ := by
    rw [lintegral_tsum fun k => (hm k).aemeasurable]
    refine ne_top_of_le_ne_top (b := ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) ?_
      (ENNReal.tsum_le_tsum fun k => ?_)
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) summable_geometric_two]
      exact ENNReal.ofReal_ne_top
    · rw [h2]
      exact ENNReal.ofReal_le_ofReal (hn k).le
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum hm) hsum] with T hT
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hT.ne
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
  have h3 : Tendsto (fun k => (T (χ (n k))) ^ 2) atTop (𝓝 0) := by
    simpa [Function.comp_def, ENNReal.toReal_ofReal, sq_nonneg] using h1
  have h4 := (Real.continuous_sqrt.tendsto _).comp h3
  simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h4
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 h4

/-! ### Cutting a test off near the origin -/

def bmp (n : ℕ) : ContDiffBump (0 : ℂ) :=
  ⟨1 / (n + 1) / 2, 1 / (n + 1), by positivity, half_lt_self (by positivity)⟩

def near (Φ : Test dWin) (n : ℕ) : Test dWin :=
  ⟨fun z => Φ z * bmp n z, Φ.contDiff.mul (bmp n).contDiff, Φ.hasCompactSupport.mul_right,
    (tsupport_mul_subset_left (f := (Φ : ℂ → ℝ)) (g := (bmp n : ℂ → ℝ))).trans Φ.tsupport_subset⟩

theorem points_punc : points punctured = D \ {0} :=
  (Metric.isOpen_ball.sdiff isClosed_singleton).interior_eq

theorem punc_le : punctured ≤ dWin := by
  show points punctured ⊆ points dWin
  rw [N21_1Pair.points_diskWin, points_punc]
  exact sdiff_subset

def far (Φ : Test dWin) (n : ℕ) : Test punctured :=
  ⟨fun z => Φ z - Φ z * bmp n z, Φ.contDiff.sub (Φ.contDiff.mul (bmp n).contDiff),
    Φ.hasCompactSupport.sub Φ.hasCompactSupport.mul_right, by
      intro z hz
      have h1 : z ∈ tsupport (Φ : ℂ → ℝ) := by
        refine closure_mono (show Function.support (fun w => Φ w - Φ w * bmp n w) ⊆
            Function.support (Φ : ℂ → ℝ) from fun w hw => ?_) hz
        exact Function.mem_support.2 fun h => Function.mem_support.1 hw (by simp [h])
      have h2 : z ≠ 0 := by
        rintro rfl
        refine notMem_tsupport_iff_eventuallyEq.2 ?_ hz
        filter_upwards [(bmp n).eventuallyEq_one] with w hw
        simp [hw]
      show z ∈ points punctured
      rw [points_punc, ← N21_1Pair.points_diskWin]
      exact ⟨Φ.tsupport_subset h1, h2⟩⟩

theorem restrict_far (Φ : Test dWin) (n : ℕ) (T : DiskField) :
    restrictField punctured T (far Φ n) = T Φ - T (near Φ n) := by
  have e : asTest dWin (far Φ n : ℂ → ℝ) = Φ - near Φ n := by
    rw [N2_3R.asTest_eq punc_le]
    ext z
    rw [show N2_3R.incl punctured dWin (far Φ n) z = far Φ n z by
      simp [N2_3R.incl, TestFunction.monoCLM_apply, punc_le]]
    rfl
  rw [N2_3R.restrictField_apply punc_le, e, map_sub]

theorem tendsto_near (Φ : Test dWin) :
    Tendsto (fun n => greenCov (points dWin) (near Φ n) (near Φ n)) atTop (𝓝 0) := by
  have hD : points dWin = Metric.ball (0 : ℂ) 1 := N21_1Pair.points_diskWin
  let B : TopologicalSpace.Opens ℂ := ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩
  let t (φ : Test dWin) : TestOn B :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hD.subset⟩
  have e : ∀ n, greenCov (points dWin) (near Φ n) (near Φ n) =
      ∫ p : ℂ × ℂ, near Φ n p.1 * near Φ n p.2 * QuantumZipper.K3.discG 0 1 p.1 p.2
        ∂((volume : Measure ℂ).prod volume) := by
    intro n
    rw [hD]
    exact SupercriticalConformalCovariance.TV.zeroGFFTestCov_disk_eq_discG one_pos
      (t (near Φ n)) (t (near Φ n))
  simp only [e]
  have hlim : Tendsto (fun n => ∫ p : ℂ × ℂ, near Φ n p.1 * near Φ n p.2 *
      QuantumZipper.K3.discG 0 1 p.1 p.2 ∂((volume : Measure ℂ).prod volume)) atTop
      (𝓝 (∫ _ : ℂ × ℂ, (0 : ℝ) ∂((volume : Measure ℂ).prod volume))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun p => ‖Φ p.1 * Φ p.2 * QuantumZipper.K3.discG 0 1 p.1 p.2‖) (fun n => ?_) ?_ (fun n => ?_) ?_
    · exact (SupercriticalConformalCovariance.TV.integrable_discG_test_mul one_pos
        (t (near Φ n)) (t (near Φ n))).aestronglyMeasurable
    · exact (SupercriticalConformalCovariance.TV.integrable_discG_test_mul one_pos (t Φ) (t Φ)).norm
    · refine ae_of_all _ fun p => ?_
      have hb : ∀ z : ℂ, ‖near Φ n z‖ ≤ ‖Φ z‖ := by
        intro z
        show ‖Φ z * bmp n z‖ ≤ ‖Φ z‖
        rw [norm_mul, Real.norm_of_nonneg (bmp n).nonneg]
        exact mul_le_of_le_one_right (norm_nonneg _) (bmp n).le_one
      rw [norm_mul, norm_mul, norm_mul, norm_mul]
      gcongr
      · exact hb _
      · exact hb _
    · have h0 : ∀ᵐ p : ℂ × ℂ ∂((volume : Measure ℂ).prod volume), p.1 ≠ 0 := by
        rw [ae_iff]
        have : {p : ℂ × ℂ | ¬p.1 ≠ 0} = ({0} : Set ℂ) ×ˢ univ := by
          ext p; simp
        rw [this, Measure.prod_prod, measure_singleton, zero_mul]
      filter_upwards [h0] with p hp
      refine tendsto_const_nhds.congr' ?_
      have hr : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [hr.eventually (gt_mem_nhds (norm_pos_iff.2 hp))] with n hn
      have hz : bmp n p.1 = 0 :=
        (bmp n).zero_of_le_dist (by rw [dist_zero_right]; exact hn.le)
      show (0 : ℝ) = Φ p.1 * bmp n p.1 * near Φ n p.2 * _
      simp [hz]
  simpa using hlim

/-- A zero-boundary field of the disk is a measurable function of its restriction to the punctured
disk. -/
theorem exists_recover : ∃ E : Fld punctured → DiskField, Measurable E ∧
    ∀ᵐ T ∂zb, E (restrictField punctured T) = T := by
  let Φ (j : ℕ × ℕ) : Test dWin := distGen dWin j
  let ι (T : DiskField) (j : ℕ × ℕ) : ℝ := T (Φ j)
  have hι : MeasurableEmbedding ι :=
    (Measurable.of_eval fun j => measurable_distOn_apply (Φ j) : Measurable ι).measurableEmbedding
      (injective_distOn_pairings dWin)
  obtain ⟨inv, hinvm, hinv⟩ :=
    hι.exists_measurable_extend (g := id) measurable_id fun _ => ⟨0⟩
  choose n _ hae using fun j => ae_subseq (near (Φ j)) (tendsto_near (Φ j))
  let g (K : Fld punctured) (j : ℕ × ℕ) : ℝ := limsup (fun k => K (far (Φ j) (n j k))) atTop
  have hg : Measurable g := Measurable.of_eval fun j =>
    Measurable.limsup fun k => measurable_distOn_apply _
  refine ⟨inv ∘ g, hinvm.comp hg, ?_⟩
  filter_upwards [ae_all_iff.2 hae] with T hT
  have e : g (restrictField punctured T) = ι T := by
    funext j
    refine Tendsto.limsup_eq ?_
    simp only [restrict_far]
    simpa using (hT j).const_sub (T (Φ j))
  show inv (g (restrictField punctured T)) = T
  rw [e]
  exact congrFun hinv T

/-! ### The constant -/

theorem shift_apply' {U : Window} (K : Fld U) (c : ℝ) (φ : Test U) :
    shift K c φ = K φ + c * mass φ := by
  show K φ + regular U (fun _ => c) φ = _
  rw [N25_2.regular_apply (locallyIntegrable_const c |>.locallyIntegrableOn _), integral_const_mul]
  rfl

/-- disk tests of mass one, supported off the origin, of small energy -/
theorem exists_bank : ∃ (f : ℕ → Test dWin) (g : ℕ → Test punctured),
    (∀ n, asTest dWin (g n : ℂ → ℝ) = f n) ∧ (∀ n, mass (g n) = mass (f n)) ∧
    (∀ᶠ n in atTop, mass (f n) = 1) ∧
    Tendsto (fun n => greenCov (points dWin) (f n) (f n)) atTop (𝓝 0) := by
  have hρ : (-2 : ℝ) < 0 := by norm_num
  have hw : (CircleWord.reciprocal 0 0 0).legal := by
    refine N34_2.legal_reciprocal hρ 0 0 ?_
    refine N34_2.reciprocal_ordered_of ?_
    rw [sub_zero]
    exact ⟨le_rfl, by unfold fullTurn; positivity⟩
  obtain ⟨hv, -, hI⟩ := N29_2.openingCodeIndex_spec hw
  let a := N29_2.code (N29_2.openingCodeIndex 0 0 0)
  refine ⟨N29_1.diskBankTest 0 0 0 a, N29_1.puncturedBankTest 0 0 0 a, fun n => ?_, fun n => rfl, ?_,
    N29_1.diskBankTest_variance hv hI⟩
  · rw [N2_3R.asTest_eq punc_le]
    ext z
    simp [N2_3R.incl, TestFunction.monoCLM_apply, punc_le]
    rfl
  · have h1 := BankTest.eventually_bankTest_eq_bankFun hv
    rw [hI] at h1
    obtain ⟨-, -, -, -, -, -, hint⟩ := BankTest.bump_spec hv
    rw [hI] at hint
    filter_upwards [h1] with n hn
    refine (N21_3.mass_confPushTest (U := hWin) (V := dWin) _ _).trans ?_
    show (∫ z, (N29_1.halfBankTest a n : ℂ → ℝ) z) = 1
    rw [← BankTest.integral_bankFun hint n]
    exact congrArg (fun F : ℂ → ℝ => ∫ z, F z) hn

/-- The disk field is a measurable function of the word and of the field of the punctured disk
modulo any real period. -/
theorem exists_lift (r q C : ℝ) :
    ∃ ℓ : CircleWord × ModField punctured r → DiskField, Measurable ℓ ∧
      ∀ a : CircleWord, ∀ μ : Measure DiskPair, μ.map Prod.snd = gffLaw dWin (a.harmonic q C) →
        ∀ᵐ y ∂μ, ℓ (a, reduceField r (restrictField punctured y.2)) = y.2 := by
  obtain ⟨E, hE, hrec⟩ := exists_recover
  obtain ⟨f, g, hfg, hmass, h1, hvar⟩ := exists_bank
  obtain ⟨m, hm, hbank⟩ := ae_subseq f hvar
  obtain ⟨N, hN⟩ := h1.exists
  have hres : ∀ (T : DiskField) (n : ℕ), restrictField punctured T (g n) = T (f n) := fun T n => by
    rw [N2_3R.restrictField_apply punc_le, hfg]
  -- the representative which vanishes on one test
  let s (K : Fld punctured) : Fld punctured := shift K (-(K (g N)))
  have hs : Measurable s := measurable_distOn_iff.2 fun φ => by
    simp only [s, shift_apply']
    exact (measurable_distOn_apply φ).add ((measurable_distOn_apply (g N)).neg.mul_const _)
  have hinv : ∀ (K : Fld punctured) (t : ℝ), s (shift K t) = s K := fun K t => by
    refine DFunLike.ext _ _ fun φ => ?_
    simp only [s, shift_apply', hmass, hN]
    ring
  let sb : ModField punctured r → Fld punctured := Quot.lift s (by
    rintro K _ ⟨j, rfl⟩
    exact (hinv K _).symm)
  have hsb : Measurable sb := fun B hB => hs hB
  let H (a : CircleWord) : DiskField := regular dWin (a.harmonic q C)
  have hH : Measurable H := N21_1RestartCore.measurable_harmonicFld q C
  let c (x : CircleWord × Fld punctured) : ℝ :=
    limsup (fun k => x.2 (g (m k)) - H x.1 (f (m k))) atTop
  have hc : Measurable c := Measurable.limsup fun k =>
    ((measurable_distOn_apply (g (m k))).comp measurable_snd).sub
      ((measurable_distOn_apply (f (m k))).comp (hH.comp measurable_fst))
  let F (x : CircleWord × Fld punctured) : DiskField :=
    E (shift x.2 (-(c x)) - restrictField punctured (H x.1)) + H x.1
  have hHx : Measurable fun x : CircleWord × Fld punctured => H x.1 := hH.comp measurable_fst
  have hR : Measurable fun x : CircleWord × Fld punctured => restrictField punctured (H x.1) :=
    (N2_3R.measurable_restrictField punc_le).comp hHx
  have hsub : Measurable fun x : CircleWord × Fld punctured =>
      shift x.2 (-(c x)) - restrictField punctured (H x.1) :=
    measurable_distOn_iff.2 fun φ => by
      have e : (fun x : CircleWord × Fld punctured =>
            (shift x.2 (-(c x)) - restrictField punctured (H x.1)) φ) =
          fun x => x.2 φ + -(c x) * mass φ - restrictField punctured (H x.1) φ := by
        funext x
        rw [← shift_apply']
        rfl
      rw [e]
      exact (((measurable_distOn_apply φ).comp measurable_snd).add (hc.neg.mul_const _)).sub
        ((measurable_distOn_apply φ).comp hR)
  have hF : Measurable F := N21_1RestartCore.measurable_add_fld₂.comp ((hE.comp hsub).prodMk hHx)
  refine ⟨fun x => F (x.1, sb x.2), hF.comp (measurable_fst.prodMk (hsb.comp measurable_snd)),
    fun a μ hμ => ?_⟩
  have hloc := N21_1Pair.locallyIntegrable_diskHarmonic a q C
  have h0 : μ.map (fun y : DiskPair => y.2 - H a) = zb := by
    have h := N25_2.map_eq_gffLaw_zero N21_1Pair.diskWin_admissible
      (N25_2.isZeroBoundaryGFF_gffLaw N21_1Pair.diskWin_admissible hloc)
    rw [← hμ, Measure.map_map (N25_2.measurable_sub_fld _) measurable_snd] at h
    exact h
  have hgood : ∀ᵐ T ∂μ.map (fun y : DiskPair => y.2 - H a),
      E (restrictField punctured T) = T ∧ Tendsto (fun k => T (f (m k))) atTop (𝓝 0) := by
    rw [h0]
    exact hrec.and hbank
  have hmeas : Measurable fun y : DiskPair => y.2 - H a :=
    (N25_2.measurable_sub_fld _).comp measurable_snd
  filter_upwards [ae_of_ae_map hmeas.aemeasurable hgood] with y hy
  set T : DiskField := y.2 - H a with hT
  have hy2 : y.2 = T + H a := by rw [hT, sub_add_cancel]
  set K : Fld punctured := restrictField punctured y.2 with hK
  set t : ℝ := -(K (g N)) with ht
  have hsK : sb (reduceField r K) = shift K t := rfl
  have hsplit : K = restrictField punctured T + restrictField punctured (H a) := by
    refine DFunLike.ext _ _ fun φ => ?_
    show K φ = restrictField punctured T φ + restrictField punctured (H a) φ
    rw [hK, N2_3R.restrictField_apply punc_le, N2_3R.restrictField_apply punc_le,
      N2_3R.restrictField_apply punc_le, hy2]
    rfl
  have hct : c (a, shift K t) = t := by
    refine Tendsto.limsup_eq ?_
    have h2 : Tendsto (fun k => T (f (m k)) + t) atTop (𝓝 t) := by
      simpa using hy.2.add_const t
    refine h2.congr' ?_
    filter_upwards [hm.eventually h1] with k hk
    show T (f (m k)) + t = shift K t (g (m k)) - H a (f (m k))
    rw [shift_apply', hmass, hk, hK, hres, hy2]
    show T (f (m k)) + t = T (f (m k)) + H a (f (m k)) + t * 1 - H a (f (m k))
    ring
  have hback : shift (shift K t) (-t) = K := by
    refine DFunLike.ext _ _ fun φ => ?_
    simp only [shift_apply']
    ring
  show E (shift (sb (reduceField r K)) (-(c (a, sb (reduceField r K)))) -
    restrictField punctured (H a)) + H a = y.2
  rw [hsK, hct, hback, hsplit, add_sub_cancel_right, hy.1, ← hy2]

/-- **`LiftRead`.** The words of `QLines.LiftRead p L ℓ`, for the period of the seed of `p`. -/
theorem lift_read (p : PairParameters) (_hp : p.good) (L : CircleWord → Measure DiskPair)
    (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (π * chi p.q / 2 - p.ρ * lam p.q / 2) L) :
    ∃ ℓ : CircleWord × ModField punctured (Seed.r ⟨p.q, p.ρ, 0⟩) → DiskField, Measurable ℓ ∧
      ∀ a : CircleWord, a.legal → ∀ᵐ y ∂L a,
        restrictField punctured (ℓ (a, reduceField (Seed.r ⟨p.q, p.ρ, 0⟩) (restrictField punctured y.2))) =
          restrictField punctured y.2 := by
  obtain ⟨ℓ, hℓ, h⟩ := exists_lift (Seed.r ⟨p.q, p.ρ, 0⟩) p.q (π * chi p.q / 2 - p.ρ * lam p.q / 2)
  refine ⟨ℓ, hℓ, fun a ha => ?_⟩
  have hc := (hL.2 a ha.1).1
  filter_upwards [h a (L a) hc.2] with y hy
  rw [hy]

end IGBlueprint.Lib.N79_2LiftRead

#print axioms IGBlueprint.Lib.N79_2LiftRead.lift_read
