import IGBlueprint.Lib.N31_1FinN2Tl
import IGBlueprint.Lib.N9_5FinField

/-!
# Node 31.1, piece N2: the lower bound in one window

`model`: if a reader `G` of the half-plane field with constant boundary value `c` has mean at least `p`, then `G` has mean
at least `p' = p'(p, q)` for the zero boundary field on the half disc of radius `Λ`, plus `c`, plus any harmonic
function `a` with `Qe a ≤ q`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Classical Filter
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib LQGMetric
open QuantumZipper (zeroGFFTestCov)

/-- The law of a remainder: the second summand of a Gaussian sum with independent summands. -/
theorem gauss_sub {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Z K : Ω → ℝ}
    (hZ : Measurable Z) (hK : Measurable K) (hi : IndepFun Z K P) (hs : ∀ ω, X ω = Z ω + K ω) {a b : ℝ≥0}
    (hX : P.map X = gaussianReal 0 a) (hZl : P.map Z = gaussianReal 0 b) :
    b ≤ a ∧ P.map K = gaussianReal 0 (a - b) := by
  have e : X = Z + K := funext hs
  have h := hi.charFun_map_add_eq_mul hZ.aemeasurable hK.aemeasurable
  rw [← e, hX, hZl] at h
  have h1 : ∀ t : ℝ, Complex.exp (-(a * t ^ 2 / 2 : ℝ)) = Complex.exp (-(b * t ^ 2 / 2 : ℝ)) * charFun (P.map K) t := by
    intro t
    have := congrFun h t
    rw [Pi.mul_apply, charFun_gaussianReal, charFun_gaussianReal] at this
    convert this using 2 <;> [skip; congr 1] <;> · push_cast; simp
  have hba : b ≤ a := by
    have h2 := congrArg norm (h1 1)
    rw [norm_mul, ← Complex.ofReal_neg, ← Complex.ofReal_neg, Complex.norm_exp_ofReal, Complex.norm_exp_ofReal] at h2
    have h3 : Real.exp (-((a : ℝ) * 1 ^ 2 / 2)) ≤ Real.exp (-((b : ℝ) * 1 ^ 2 / 2)) := by
      rw [h2]; exact mul_le_of_le_one_right (Real.exp_pos _).le (norm_charFun_le_one _)
    have h4 := Real.exp_le_exp.1 h3
    have : (b : ℝ) ≤ a := by linarith
    exact_mod_cast this
  refine ⟨hba, Measure.ext_of_charFun (funext fun t => ?_)⟩
  have h2 : charFun (P.map K) t = Complex.exp ((b * t ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (-(a * t ^ 2 / 2 : ℝ)) := by
    rw [h1 t, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [h2, ← Complex.exp_add, charFun_gaussianReal]
  congr 1
  rw [NNReal.coe_sub hba]
  push_cast
  ring

theorem zb_law {U : Window} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → Fld U} (hZ : IsZeroBoundaryGFF U Z P) (φ : Test U) :
    P.map (fun ω => Z ω φ) = gaussianReal 0 (zeroGFFTestCov U φ φ).toNNReal := by
  have hG := hZ.process.gaussian.hasGaussianLaw_eval φ
  rw [hG.map_eq_gaussianReal, hZ.process.centered φ, ← hZ.process.covariance_eq φ φ,
    covariance_self (hZ.process.measurable φ).aemeasurable]

/-- The variance of the remainder from two covariances. -/
theorem rem_law {U W : Window} (hU : ZBAdmissible U) (hW : ZBAdmissible W) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → Fld U} {Z K : Ω → Fld W} (hT : IsZeroBoundaryGFF U T P)
    (hZ : IsZeroBoundaryGFF W Z P) (hK : Measurable K) (hi : IndepFun Z K P) {φ : Test U} {ψ : Test W}
    (hs : ∀ ω, T ω φ = Z ω ψ + K ω ψ) {B : ℝ}
    (hB : zeroGFFTestCov U φ φ - zeroGFFTestCov W ψ ψ ≤ B) :
    ∃ v : ℝ≥0, (v : ℝ) ≤ B ∧ P.map (fun ω => K ω ψ) = gaussianReal 0 v := by
  obtain ⟨h1, h2⟩ := gauss_sub (hZ.process.measurable ψ) ((measurable_distOn_apply ψ).comp hK)
    (hi.comp (measurable_distOn_apply ψ) (measurable_distOn_apply ψ)) hs (zb_law hT φ) (zb_law hZ ψ)
  refine ⟨_, ?_, h2⟩
  rw [NNReal.coe_sub h1, Real.coe_toNNReal _ (zeroGFFTestCov_self_nonneg hU φ),
    Real.coe_toNNReal _ (zeroGFFTestCov_self_nonneg hW ψ)]
  exact hB

theorem hcap_adm (r : ℝ) : ZBAdmissible (hCap r) := zbAdmissible_of_subset_H fun _ hz => (mem_hcap.1 hz).1

/-- The field with a mean is the centred field plus the mean. -/
theorem law_add {U : Window} (hU : ZBAdmissible U) {m : ℂ → ℝ} (hm : ContinuousOn m (points U)) :
    (gffLaw U fun _ => 0).map (fun T => T + regular U m) = gffLaw U m := by
  have hl : LocallyIntegrableOn m (points U) := hm.locallyIntegrableOn U.isOpen.measurableSet
  have hZ := N25_2.isZeroBoundaryGFF_gffLaw_zero hU
  have := N25_2.isProbabilityMeasure_gffLaw hU (m := fun _ => 0) locallyIntegrableOn_zero
  refine N9_5Fin.gff_eq hU hl ((N25_2.gff_iff hl).2 ⟨inferInstance, N25_2.measurable_add_fld _, ?_⟩)
  have e : (fun T : Fld U => T + regular U m - regular U m) = id := funext fun T => add_sub_cancel_right _ _
  rw [e]; exact hZ

theorem restr_add {U V : Window} (h : V ≤ U) (S T : Fld U) :
    restrictField V (S + T) = restrictField V S + restrictField V T := N25_2.fld_ext fun φ => by
  rw [restr_apply h, _root_.add_apply, _root_.add_apply, restr_apply h, restr_apply h]

theorem restr_reg {U V : Window} (h : V ≤ U) {m : ℂ → ℝ} (hm : ContinuousOn m (points U)) :
    restrictField V (regular U m) = regular V m := N25_2.fld_ext fun φ => by
  rw [restr_apply h, N25_2.regular_apply (hm.locallyIntegrableOn U.isOpen.measurableSet),
    N25_2.regular_apply ((hm.mono h).locallyIntegrableOn V.isOpen.measurableSet), InteractingSLE.GFF.coe_testIncl h]

theorem reg_add {V : Window} {a b : ℂ → ℝ} (ha : ContinuousOn a (points V)) (hb : ContinuousOn b (points V)) :
    regular V (fun v => a v + b v) = regular V a + regular V b := N25_2.fld_ext fun φ => by
  have hab : ContinuousOn (fun v => a v + b v) (points V) := ha.add hb
  rw [_root_.add_apply, N25_2.regular_apply (hab.locallyIntegrableOn V.isOpen.measurableSet),
    N25_2.regular_apply (ha.locallyIntegrableOn V.isOpen.measurableSet),
    N25_2.regular_apply (hb.locallyIntegrableOn V.isOpen.measurableSet),
    ← integral_add (N25_2.integrable_mul_test ha φ) (N25_2.integrable_mul_test hb φ)]
  congr 1; funext z; ring

theorem Qe_add {a b : ℂ → ℝ} (ha : ContinuousOn a (halfDisk 4)) :
    Qe (fun z => a z + b z) ≤ 2 * Qe a + 2 * Qe b := by
  have hm : AEMeasurable (fun z => ENNReal.ofReal (a z ^ 2 / z.im ^ 2)) (volume.restrict (halfDisk 4)) :=
    (((ha.aemeasurable (isOpen_hd 4).measurableSet).pow_const 2).div
      (Complex.measurable_im.pow_const 2).aemeasurable).ennreal_ofReal
  unfold Qe
  rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp),
    ← lintegral_add_left' (hm.const_mul 2)]
  refine lintegral_mono fun z => ?_
  beta_reduce
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  gcongr
  nlinarith [sq_nonneg (a z - b z)]

theorem Qe_neg (a : ℂ → ℝ) : Qe (fun z => -a z) = Qe a := by unfold Qe; simp

theorem hcont {k : ℂ → ℝ} (hk : Harmonic (halfDisk 4) k) : ContinuousOn k (halfDisk 4) := fun x hx =>
  (hk x hx).1.continuousAt.continuousWithinAt

theorem two_sub {r : ℝ} (hr : 2 ≤ r) : points (hCap 2) ⊆ halfDisk r := fun x hx => by
  have hx' := mem_hcap.1 hx
  exact ⟨hx'.1, ball_subset_ball hr hx'.2⟩

theorem exists_large {r : ℝ} (hr : 0 < r) : ∃ Λ₀ : ℝ, 16 ≤ Λ₀ ∧ ∀ Λ, Λ₀ ≤ Λ →
    2 * Real.exp (-(1 / (480 * ar)) * Λ ^ 2) ≤ r := by
  have ha := ar_spec.1
  set c := 1 / (480 * ar) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨max 16 (2 / (r * c)), le_max_left _ _, fun Λ hΛ => ?_⟩
  have h1 : 16 ≤ Λ := (le_max_left _ _).trans hΛ
  have h2 : 2 / (r * c) ≤ Λ := (le_max_right _ _).trans hΛ
  rw [div_le_iff₀ (by positivity)] at h2
  have h3 : 0 < c * Λ ^ 2 := by positivity
  have h4 := Real.add_one_le_exp (c * Λ ^ 2)
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h5 : Λ * (r * c) ≤ r * (c * Λ ^ 2) := by nlinarith [mul_pos hr hc0]
  nlinarith [mul_le_mul_of_nonneg_left h4 hr.le]

/-- **The lower bound in one window.** -/
theorem model {p : ℝ≥0∞} (hp : 0 < p) {q : ℝ} (hq : 0 ≤ q) : ∃ p' Λ₀ : ℝ, 0 < p' ∧ p' ≤ 1 ∧ 16 ≤ Λ₀ ∧
    ∀ Λ, Λ₀ ≤ Λ → ∀ (c : ℝ) (G : Fld (hCap 2) → ℝ≥0∞), Measurable G → (∀ u, G u ≤ 1) →
      p ≤ ∫⁻ h, G (restrictField (hCap 2) h) ∂gffLaw hWin (fun _ => c) →
      ∀ a, Harmonic (halfDisk 4) a → Qe a ≤ ENNReal.ofReal q →
      ENNReal.ofReal p' ≤ ∫⁻ T, G (restrictField (hCap 2) T + regular (hCap 2) fun v => a v + c)
        ∂gffLaw (hCap Λ) fun _ => 0 := by
  have hm0 : min p 1 ≠ ⊤ := (min_le_right p 1).trans_lt ENNReal.one_lt_top |>.ne
  set r := (min p 1).toReal with hr
  have hr0 : 0 < r := ENNReal.toReal_pos (lt_min hp one_pos).ne' hm0
  have hrp : ENNReal.ofReal r ≤ p := by rw [hr, ENNReal.ofReal_toReal hm0]; exact min_le_left _ _
  obtain ⟨p', h1, h2, h3⟩ := cm_fun (r / 2) (2 * q + 2) (by positivity) (by positivity)
  obtain ⟨Λ₀, h4, h5⟩ := exists_large (r := r / 4) (by positivity)
  refine ⟨p', Λ₀, h1, h2, h4, fun Λ hΛ c G hG hG1 hpG a ha hQa => ?_⟩
  have hΛ16 : 16 ≤ Λ := h4.trans hΛ
  have hadm : ZBAdmissible hWin := N7_1F.hWin_adm
  have hW := hcap_adm Λ
  have hWU : hCap Λ ≤ hWin := fun z hz => (mem_hcap.1 hz).1
  have hl2 : hCap 2 ≤ hCap Λ := hcap_le (by linarith)
  have hl2U : hCap 2 ≤ hWin := hl2.trans hWU
  obtain ⟨Z, K, hZ, hK, hZB, hi, hKh, hs⟩ := N25_2.proper_markov hadm (m := fun _ => 0)
    (InnerProductSpace.harmonicOnNhd_const _) hWU
  have hTB := N25_2.isZeroBoundaryGFF_gffLaw_zero hadm
  have hP := N25_2.isProbabilityMeasure_gffLaw hadm (m := fun _ => 0) locallyIntegrableOn_zero
  have hPW := N25_2.isProbabilityMeasure_gffLaw hW (m := fun _ => 0) locallyIntegrableOn_zero
  have hZl := N25_2.map_eq_gffLaw_zero hW hZB
  have hadd := N25_2.measurableAdd₂_fld (U := hCap 2)
  set P := gffLaw hWin fun _ => 0
  -- the bad event
  have hbad : P {T | ¬ Good (K T)} ≤ ENNReal.ofReal (r / 4) := by
    refine (tail hΛ16 hK ?_ fun x hx => ?_).trans (ENNReal.ofReal_le_ofReal (h5 Λ hΛ))
    · filter_upwards [hKh] with T hT
      rwa [show points (hCap Λ) = halfDisk Λ from hcap_coe Λ] at hT
    · refine rem_law hadm hW hTB hZB hK hi (φ := InteractingSLE.GFF.testIncl (hCap Λ) hWin (bmp Λ x))
        (fun T => ?_) ?_
      · have := congrArg (fun S : Fld (hCap Λ) => S (bmp Λ x)) (hs T)
        rw [← _root_.add_apply, ← this]
        exact (restr_apply hWU T _).symm
      · rw [InteractingSLE.GFF.coe_testIncl hWU, hcap_coe]
        exact cov_half hΛ16 hx
  -- the reader with its constant
  have hcc : ∀ (V : Window) (c : ℝ), ContinuousOn (fun _ => c) (points V) := fun V c => continuousOn_const
  set R : Fld (hCap Λ) → Fld (hCap 2) := restrictField (hCap 2) with hR
  have hRm : Measurable R := N25_2.measurable_restrictField hl2
  let F : Fld (hCap Λ) → Fld (hCap Λ) → ℝ≥0∞ := fun z k => G (R z + R k + regular (hCap 2) fun _ => c)
  have hFm : Measurable (Function.uncurry F) :=
    hG.comp (((hRm.comp measurable_fst).add (hRm.comp measurable_snd)).add_const _)
  have hF : p ≤ ∫⁻ T, (∫⁻ z, F z (K T) ∂gffLaw (hCap Λ) fun _ => 0) ∂P := by
    have e1 : ∫⁻ h, G (restrictField (hCap 2) h) ∂gffLaw hWin (fun _ => c) = ∫⁻ T, F (Z T) (K T) ∂P := by
      have hGm : Measurable fun h : Fld hWin => G (restrictField (hCap 2) h) :=
        hG.comp (N25_2.measurable_restrictField hl2U)
      rw [← law_add hadm (hcc hWin c), lintegral_map hGm (N25_2.measurable_add_fld _)]
      refine lintegral_congr fun T => ?_
      rw [restr_add hl2U, restr_reg hl2U (hcc hWin c), ← restr_restr hWU hl2, hs T, restr_add hl2]
    have e2 : ∫⁻ T, F (Z T) (K T) ∂P = ∫⁻ q, Function.uncurry F q ∂((P.map Z).prod (P.map K)) := by
      rw [← hi.map_prod_eq_prod_map_map hZ.aemeasurable hK.aemeasurable, lintegral_map hFm (hZ.prodMk hK)]
      rfl
    rw [e1, e2, lintegral_prod_symm _ hFm.aemeasurable, lintegral_map hFm.lintegral_prod_left' hK, hZl] at hpG
    exact hpG
  -- one good remainder with a large mean
  obtain ⟨T₀, ⟨k, hk, hQk, hRk⟩, hT₀⟩ : ∃ T, Good (K T) ∧
      ENNReal.ofReal (r / 2) ≤ ∫⁻ z, F z (K T) ∂gffLaw (hCap Λ) fun _ => 0 := by
    by_contra hcon
    push Not at hcon
    have h6 : ∀ T, ∫⁻ z, F z (K T) ∂gffLaw (hCap Λ) (fun _ => 0) ≤
        ENNReal.ofReal (r / 2) + {T | ¬ Good (K T)}.indicator 1 T := fun T => by
      by_cases hT : Good (K T)
      · exact (hcon T hT).le.trans le_self_add
      · rw [indicator_of_mem (show T ∈ {T | ¬ Good (K T)} from hT)]
        refine le_trans ?_ le_add_self
        exact (lintegral_mono fun z => hG1 _).trans (by simp)
    have h7 := hF.trans (lintegral_mono h6)
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one] at h7
    have h8 := hrp.trans (h7.trans (add_le_add_right ((lintegral_indicator_one_le _).trans hbad) _))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h8
    linarith
  -- the shift
  have hd : Harmonic (halfDisk 4) fun v => a v + -k v := ha.add hk.neg
  have hQd : Qe (fun v => a v + -k v) ≤ ENNReal.ofReal (2 * q + 2) := by
    refine (Qe_add (hcont ha)).trans ?_
    rw [Qe_neg, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num)]
    simp only [ENNReal.ofReal_ofNat]
    gcongr
    exact mul_le_of_le_one_right zero_le hQk
  have hac := (hcont ha).mono (two_sub (r := 4) (by norm_num))
  have hkc := (hcont hk).mono (two_sub (r := 4) (by norm_num))
  have h9 := h3 Λ (by linarith) _ hd hQd (fun u => G (u + regular (hCap 2) k + regular (hCap 2) fun _ => c))
    (hG.comp ((measurable_id.add_const _).add_const _)) (fun u => hG1 _) (by
      refine hT₀.trans (le_of_eq (lintegral_congr fun z => ?_))
      show G (R z + R (K T₀) + _) = _
      rw [show R (K T₀) = _ from hRk])
  refine h9.trans (le_of_eq (lintegral_congr fun T => ?_))
  congr 1
  rw [reg_add hac (hcc _ c), add_assoc, add_assoc, ← add_assoc (regular (hCap 2) fun v => a v + -k v),
    ← reg_add (show ContinuousOn (fun v => a v + -k v) (points (hCap 2)) from hac.add hkc.neg) hkc]
  congr 3
  funext v; ring

end IGBlueprint.Lib.N31_1Fin
