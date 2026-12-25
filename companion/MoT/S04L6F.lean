import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N76_1FinTransport
import LQGMetric.Papers.CONF.S3D112M2
import QuantumZipper.Proofs.Zipper.FieldLawler3Refl
import MoT.S03A1BF
import MoT.S03F3G
import MoT.S10Ca

/-!
# 4.L6, part F: the approximations of the length near the insertion, lateral part

The test at `t ∈ ℝ`, scale `e^{-s} ≤ e^{-j}`, `|t| ≤ e^{-j}`, lives where `-j-3 ≤ log|z| ≤ -j+1`, if `|t| ≥ e^{-j-1}` or `s ≤ j+1`. There the lateral
field has variance at most `2 s - 2 j + C`, so the mean of its approximate length density is at most `C e^{-(k/4) j}`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S04L6

open MoT.Anc MoT.S03F1 MoT.S03F3 MoT.S10 MoT.S03A1B

variable {γ α : ℝ}

/-- The points `t` of the piece number `j`, for the scale `s`. -/
def Adm (s : ℝ) (j : ℕ) (t : ℝ) : Prop := |t| ≤ Real.exp (-j) ∧ (Real.exp (-(j + 1)) ≤ |t| ∨ s ≤ j + 1)

theorem exp_two_ge : (4 : ℝ) ≤ Real.exp 2 := by
  have h := Real.add_one_le_exp 1
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith

theorem log_edK {s t : ℝ} {j : ℕ} (hs : j ≤ s) (ht : Adm s j t) {z : ℂ} (hz : z ∈ edK s t) :
    Real.log ‖z‖ ∈ Icc (-(j : ℝ) - 3) (-j + 1) := by
  have he := Real.exp_pos (-s)
  have h1 := edK_im hz
  have h2 := edK_norm hz
  have h3 : z.im ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm z)
  have h4 : ‖(t : ℂ)‖ = |t| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have h5 : |t| ≤ ‖z‖ + 3 / 4 * Real.exp (-s) := by
    rw [← h4]
    have := norm_sub_norm_le (t : ℂ) z
    rw [norm_sub_rev] at this; linarith
  have h6 : ‖z‖ ≤ |t| + 3 / 4 * Real.exp (-s) := by
    rw [← h4]
    have := norm_sub_norm_le z (t : ℂ)
    linarith
  have hz0 : 0 < ‖z‖ := by linarith
  have hsj : Real.exp (-s) ≤ Real.exp (-j) := Real.exp_le_exp.2 (by linarith)
  have hj1 : Real.exp (-(j + 1)) ≤ 4 * ‖z‖ := by
    rcases ht.2 with h | h
    · linarith
    · have : Real.exp (-(j + 1)) ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith)
      linarith
  constructor
  · rw [Real.le_log_iff_exp_le hz0]
    have e : Real.exp (-(j + 1)) = Real.exp 2 * Real.exp (-(j : ℝ) - 3) := by rw [← Real.exp_add]; congr 1; ring
    rw [e] at hj1
    have := mul_le_mul_of_nonneg_right exp_two_ge (Real.exp_pos (-(j : ℝ) - 3)).le
    linarith
  · rw [Real.log_le_iff_le_exp hz0, Real.exp_add, mul_comm]
    have h7 := Real.add_one_le_exp 1
    have := mul_le_mul_of_nonneg_right h7 (Real.exp_pos (-(j : ℝ))).le
    linarith [ht.1, Real.exp_pos (-(j : ℝ))]

theorem dns_edge : Dns edgeBump := by
  refine ⟨edgeBump_smooth.continuous, edgeBump_nonneg, edgeBump_integral, fun z hz => ?_⟩
  by_contra h
  refine hz (edgeBump_zero ?_)
  have h1 := norm_sub_norm_le z (Complex.I / 2)
  have h2 : ‖Complex.I / 2‖ = 1 / 2 := by simp
  rw [h2] at h1
  linarith [not_le.1 h]

/-- The point `t + e^{-s} z` with `edgeBump z ≠ 0` is in the support of the test. -/
theorem mem_edK {s t : ℝ} {z : ℂ} (hz : edgeBump z ≠ 0) : (t : ℂ) + Real.exp (-s) • z ∈ edK s t := by
  by_contra h
  have h1 := atScale_off h
  unfold atScale at h1
  have e : (Real.exp s : ℂ) * ((t : ℂ) + Real.exp (-s) • z - t) = z := by
    rw [add_sub_cancel_left, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    simp
  rw [e] at h1
  exact (mul_ne_zero (by positivity) hz) h1

/-- The variance of the lateral field at the test. -/
theorem lat_var : ∃ C : ℝ, 0 ≤ C ∧ ∀ (s t : ℝ) (j : ℕ), j ≤ s → Adm s j t →
    ∫ z, ∫ w, latH z w * edT s t z * edT s t w ≤ 2 * (s - j) + C := by
  obtain ⟨B, hB, hP⟩ := dns_edge.prof
  have hD := hP.toDns
  refine ⟨2 * B + 6, by positivity, fun s t j hs ht => ?_⟩
  have hP' : Prof B fun z => edgeBump (star z) := by
    refine ⟨hD.star, fun x hx => ?_⟩
    have := hP.pot (star x) (by rwa [norm_star])
    rw [← integral_star fun w => |Real.log ‖star x - w‖| * edgeBump w] at this
    refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun w => ?_)) this
    simp only [norm_star_sub]
  have mf : Measurable fun p : ℂ × ℂ => 2 * Real.log (max ‖p.1‖ ‖p.2‖) :=
    (Real.measurable_log.comp (measurable_fst.norm.max measurable_snd.norm)).const_mul 2
  have key := pair_prof (σ := 1) hD hD (f := fun z w => 2 * Real.log (max ‖z‖ ‖w‖)) mf (t := (t : ℂ)) (u := (t : ℂ))
    (Or.inr (Complex.conj_ofReal t)) (s := s) (c := -2 * j) (e := 6) fun z w hz hw => by
      have a := log_edK hs ht (mem_edK (s := s) (t := t) hz)
      have b := log_edK hs ht (mem_edK (s := s) (t := t) hw)
      rcases max_choice ‖(t : ℂ) + Real.exp (-s) • z‖ ‖(t : ℂ) + Real.exp (-s) • w‖ with h | h <;> rw [h]
      · exact abs_le.2 ⟨by linarith [a.1], by linarith [a.2]⟩
      · exact abs_le.2 ⟨by linarith [b.1], by linarith [b.2]⟩
  have e0 : Real.exp s • ((t : ℂ) - t) = 0 := by rw [sub_self, smul_zero]
  rw [e0] at key
  have l1 := lam_near hD hP (v := 0) (by simp)
  have l2 := lam_near hD hP' (v := 0) (by simp)
  have e1 : ∫ z, ∫ w, latH z w * edT s t z * edT s t w =
      pair (lk 1 fun z w => 2 * Real.log (max ‖z‖ ‖w‖)) (atScale edgeBump t s) (atScale edgeBump t s) := by
    unfold pair
    refine integral_congr_ae (ae_of_all _ fun z => integral_congr_ae (ae_of_all _ fun w => ?_))
    simp only [edT_coe, latH, lk, one_mul]
  rw [e1]
  linarith [(abs_le.1 key).2, (abs_le.1 l1).1, (abs_le.1 l2).1]

theorem gauss_latH : IsGaussField hWin latH (gaussField hWin latH) := by
  have H := S03F3.latH_exists
  unfold gaussField; rw [dite_eq_left H]; exact H.choose_spec

/-- Exponential moment of a pairing. -/
theorem exp_pair {U : Window} {K : ℂ → ℂ → ℝ} {P : Measure (Fld U)} (H : IsGaussField U K P) (φ : Test U) (a : ℝ) :
    ∫⁻ h, ENNReal.ofReal (Real.exp (a * h φ)) ∂P = ENNReal.ofReal (Real.exp (a ^ 2 / 2 * ∫ z, ∫ w, K z w * φ z * φ w)) := by
  have := H.1
  have hm : Measurable fun h : Fld U => h φ := LQGMetric.measurable_distOn_apply φ
  obtain ⟨h0, h1⟩ := law_of_char (P := P) (X := fun h => h φ) hm.aemeasurable
    (V := ∫ z, ∫ w, K z w * φ z * φ w) fun t => by
      have h2 := H.2 (t • φ)
      have e : ∫ z, ∫ w, K z w * (t • φ) z * (t • φ) w = t ^ 2 * ∫ z, ∫ w, K z w * φ z * φ w := by
        simp_rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun z => integral_congr_ae (ae_of_all _ fun w => ?_))
        show K z w * (t * φ z) * (t * φ w) = _
        ring
      rw [e] at h2
      rw [← h2]
      refine integral_congr_ae (ae_of_all _ fun h => ?_)
      simp only [map_smul, smul_eq_mul]
  set V := ∫ z, ∫ w, K z w * φ z * φ w
  have hf : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (a * x)) := by fun_prop
  have hi : Integrable (fun x : ℝ => Real.exp (a * x)) (gaussianReal 0 V.toNNReal) := integrable_exp_mul_gaussianReal _
  have hq := congrFun (mgf_id_gaussianReal (μ := 0) (v := V.toNNReal)) a
  simp only [mgf, id] at hq
  rw [← lintegral_map hf hm, h1, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (Real.exp_pos _).le), hq]
  congr 2
  rw [Real.coe_toNNReal _ h0]; ring

/-- **The mean of the lateral density.** -/
theorem lat_mean (γ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (s t : ℝ) (j : ℕ), j ≤ s → Adm s j t →
    ∫⁻ Y, ENNReal.ofReal (lenDens γ Y s t) ∂gaussField hWin latH ≤ ENNReal.ofReal (C * Real.exp (-(γ ^ 2 / 4) * j)) := by
  obtain ⟨C, hC, h⟩ := lat_var
  set I := logEnergy (evenPart edgeBump) with hI
  refine ⟨Real.exp (γ ^ 2 / 4 * (C / 2 - I)), (Real.exp_pos _).le, fun s t j hs ht => ?_⟩
  have e : ∀ Y : HField, ENNReal.ofReal (lenDens γ Y s t) =
      ENNReal.ofReal (Real.exp (-(γ ^ 2 / 4) * (s + I))) * ENNReal.ofReal (Real.exp (γ / 2 * Y (edT s t))) := fun Y => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; rfl
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, exp_pair gauss_latH, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have := mul_le_mul_of_nonneg_left (h s t j hs ht) (show 0 ≤ (γ / 2) ^ 2 / 2 by positivity)
  nlinarith

theorem measurable_dens : Measurable fun q : HField × ℝ × ℝ => ENNReal.ofReal (lenDens γ q.1 q.2.1 q.2.2) := by
  have h : Measurable fun q : HField × ℝ × ℝ => q.1 (edT q.2.1 q.2.2) := measurable_ed.comp (measurable_snd.prodMk measurable_fst)
  have e : (fun q : HField × ℝ × ℝ => ENNReal.ofReal (lenDens γ q.1 q.2.1 q.2.2)) = fun q =>
      ENNReal.ofReal (Real.exp (-(γ ^ 2 / 4) * (q.2.1 + logEnergy (evenPart edgeBump))) * Real.exp (γ / 2 * q.1 (edT q.2.1 q.2.2))) := rfl
  rw [e]
  exact ((((measurable_snd.fst.add_const _).const_mul _).exp).mul ((h.const_mul _).exp)).ennreal_ofReal

/-- The approximate length of a set. -/
def apx (γ s : ℝ) (A : Set ℝ) (h : HField) : ℝ≥0∞ := ∫⁻ t in A, ENNReal.ofReal (lenDens γ h s t)

theorem measurable_apx (γ s : ℝ) (A : Set ℝ) : Measurable (apx γ s A) := by
  have h : Measurable fun q : HField × ℝ => ENNReal.ofReal (lenDens γ q.1 s q.2) :=
    measurable_dens.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  exact h.lintegral_prod_right' (ν := volume.restrict A)

/-- Jensen, order at most one. -/
theorem jensen_le {H : Type} [MeasurableSpace H] {P : Measure H} [IsProbabilityMeasure P] {f : H → ℝ≥0∞} (hf : AEMeasurable f P) {p : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) : ∫⁻ h, f h ^ p ∂P ≤ (∫⁻ h, f h ∂P) ^ p := by
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := P) hf (g := fun _ => 1) aemeasurable_const (p := p) (q := 1 - p) hp.le (by linarith) (by ring)
  simpa using h

/-- **Lateral moments of the approximations**, uniformly in the scale. -/
theorem lat_apx (γ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ) (j : ℕ) (A : Set ℝ) (p : ℝ), j ≤ s → MeasurableSet A → (∀ t ∈ A, Adm s j t) → 0 < p → p ≤ 1 →
    ∫⁻ Y, apx γ s A Y ^ p ∂gaussField hWin latH ≤ ENNReal.ofReal ((C * Real.exp (-(1 + γ ^ 2 / 4) * j)) ^ p) := by
  obtain ⟨C, hC, h⟩ := lat_mean γ
  refine ⟨C * 2, by positivity, fun s j A p hs mA hA hp hp' => ?_⟩
  refine (jensen_le (measurable_apx γ s A).aemeasurable hp hp').trans ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le]
  refine ENNReal.rpow_le_rpow ?_ hp.le
  have hm : Measurable fun q : HField × ℝ => ENNReal.ofReal (lenDens γ q.1 s q.2) :=
    measurable_dens.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  unfold apx
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine (setLIntegral_mono' mA fun t ht => h s t j hs (hA t ht)).trans ?_
  rw [setLIntegral_const]
  have hv : volume A ≤ ENNReal.ofReal (2 * Real.exp (-j)) := by
    refine (measure_mono (t := Icc (-Real.exp (-j)) (Real.exp (-j))) fun t ht => abs_le.1 (hA t ht).1).trans ?_
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine (mul_le_mul' le_rfl hv).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show C * Real.exp (-(γ ^ 2 / 4) * j) * (2 * Real.exp (-j)) = C * 2 * (Real.exp (-(γ ^ 2 / 4) * j) * Real.exp (-j)) by ring, ← Real.exp_add]
  congr 2; ring

end MoT.S04L6
