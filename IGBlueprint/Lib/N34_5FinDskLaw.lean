import IGBlueprint.Lib.N34_5FinDskId
import IGBlueprint.Lib.N9_5FinField
import IGBlueprint.Lib.N31_1FinN2Ch
import IGBlueprint.Lib.N7_1Field

/-!
# Node 34.5, `DiskStep`: the law of the field in the disk of a chain

`psi_law`: the coordinate change takes the free field with the plain heights in the half plane to the free field in the disk with the
mean of the word of the two marks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped Real

namespace IGBlueprint.Lib.N34_5FinDsk
open IGBlueprint LQGMetric
open SupercriticalConformalCovariance (IsConformalBijection)

/-! ### The word -/

theorem harm_rec (q C x v ρ : ℝ) (z : ℂ) : (CircleWord.reciprocal x v ρ).harmonic q C z =
    C - (x + ρ * v / 2) / Real.sqrt q - 2 / Real.sqrt q * (1 - z * cis (-x)).arg - ρ / Real.sqrt q * (1 - z * cis (-v)).arg := by
  have hs : (∑ i, (CircleWord.reciprocal x v ρ).ρ i * (CircleWord.reciprocal x v ρ).v i) = ρ * v :=
    Fin.sum_univ_one (fun i : Fin 1 => (CircleWord.reciprocal x v ρ).ρ i * (CircleWord.reciprocal x v ρ).v i)
  have hs0 : (∑ i, (CircleWord.reciprocal x v ρ).ρ i / Real.sqrt q * (1 - z * cis (-(CircleWord.reciprocal x v ρ).v i)).arg) =
      ρ / Real.sqrt q * (1 - z * cis (-v)).arg :=
    Fin.sum_univ_one (fun i : Fin 1 => (CircleWord.reciprocal x v ρ).ρ i / Real.sqrt q * (1 - z * cis (-(CircleWord.reciprocal x v ρ).v i)).arg)
  unfold CircleWord.harmonic
  rw [hs, hs0]
  rfl

variable {a : ℂ} {θ : ℝ}

theorem argOf_cis (y : ℝ) : ArgOf y (cis y) := ⟨norm_ne_zero_iff.1 (by rw [norm_cis]; exact one_ne_zero), by rw [norm_cis]; simp⟩

/-- The image of the origin. -/
theorem mob_zero (ha : a ∈ H) : mob a 0 = cis (2 * a.arg) := by
  have ha0 : a ≠ 0 := fun h => by rw [h] at ha; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from ha)
  have hc : (starRingEnd ℂ) a ≠ 0 := (map_ne_zero _).2 ha0
  have h1 := (N27_3Fin.argOf_arg ha0).2
  have hn : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 ha0
  have h2 : (starRingEnd ℂ) a = ‖a‖ * cis (-a.arg) := by
    conv_lhs => rw [h1]
    rw [map_mul, Complex.conj_ofReal]
    congr 1
    unfold cis
    rw [← Complex.exp_conj]
    simp
  have h3 : cis (2 * a.arg) * cis (-a.arg) = cis a.arg := by
    unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  unfold mob
  rw [zero_sub, zero_sub, neg_div_neg_eq, div_eq_iff hc, h2]
  conv_lhs => rw [h1]
  rw [mul_left_comm, h3]

/-- The two marks of the word. -/
theorem marks_eq (ha : a ∈ H) {x y : ℝ} (h : cis x = cis y * mob a 0) (hg : x - y ∈ Ioo 0 (2 * π)) : x = y + 2 * a.arg := by
  have ha' : 0 < a.arg ∧ a.arg < π := N9_5Fin.arg_pos ha
  rw [mob_zero ha] at h
  have h1 : cis x = cis (y + 2 * a.arg) := by
    rw [h]; unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  obtain ⟨j, hj⟩ := N27_3Fin.argOf_diff (argOf_cis x) (h1 ▸ argOf_cis (y + 2 * a.arg))
  have hj : x - (y + 2 * a.arg) = j * (2 * π) := hj
  have hp := Real.pi_pos
  have h2 : (-1 : ℝ) < j := by
    by_contra hc; push Not at hc
    nlinarith [hg.1, hg.2]
  have h3 : (j : ℝ) < 1 := by
    by_contra hc; push Not at hc
    nlinarith [hg.1, hg.2]
  have h4 : j = 0 := by
    have h5 : -1 < j := by exact_mod_cast h2
    have h6 : j < 1 := by exact_mod_cast h3
    omega
  rw [h4] at hj; push_cast at hj; linarith

/-! ### The arguments -/

theorem arg_one (ha : a ∈ H) {ζ : ℂ} (hζ : ζ ∈ H) : (1 - mob a ζ).arg = π / 2 - (ζ - (starRingEnd ℂ) a).arg := by
  have hs : 0 < (ζ - (starRingEnd ℂ) a).im := sub_mem ha hζ
  have h1 := N9_5Fin.arg_pos hs
  rw [one_sub_mob ha (le_of_lt hζ)]
  have h2 := N27_3Fin.argOf_arg (conj_ne ha)
  rw [arg_self ha] at h2
  have h3 := (N27_1Fin.argOf_div' h2 (N27_3Fin.argOf_arg (den_ne ha (le_of_lt hζ))))
  rw [h3.2]
  unfold cis
  rw [Complex.arg_real_mul _ (norm_pos_iff.2 h3.1), Complex.arg_exp_mul_I, toIocMod_eq_self]
  constructor <;> linarith [h1.1, h1.2]

theorem arg_two (ha : a ∈ H) {ζ : ℂ} (hζ : ζ ∈ H) :
    (1 - mob a ζ * cis (-(2 * a.arg))).arg = ζ.arg + π / 2 - a.arg - (ζ - (starRingEnd ℂ) a).arg := by
  have hz0 : ∀ {ζ : ℂ}, ζ ∈ H → ζ ≠ 0 := fun {ζ} h h0 => by rw [h0] at h; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from h)
  have ha0 := hz0 ha
  have hc : (starRingEnd ℂ) a ≠ 0 := (map_ne_zero _).2 ha0
  have hm0 : cis (-(2 * a.arg)) = (starRingEnd ℂ) a / a := by
    have h1 := cis_neg_mul (2 * a.arg)
    rw [← mob_zero ha] at h1
    have h2 : mob a 0 = a / (starRingEnd ℂ) a := by unfold mob; rw [zero_sub, zero_sub, neg_div_neg_eq]
    rw [h2] at h1
    field_simp at h1 ⊢
    linear_combination h1
  have he : ∀ ζ ∈ H, 1 - mob a ζ * cis (-(2 * a.arg)) = ζ * (a - (starRingEnd ℂ) a) / (a * (ζ - (starRingEnd ℂ) a)) := fun ζ hζ => by
    have h1 := den_ne ha (le_of_lt hζ)
    rw [hm0]; unfold mob
    field_simp
    ring
  have hre : ∀ ζ ∈ H, 0 < (1 - mob a ζ * cis (-(2 * a.arg))).re := fun ζ hζ => by
    have h1 : ‖mob a ζ * cis (-(2 * a.arg))‖ < 1 := by rw [norm_mul, norm_cis, mul_one]; exact norm_mob ha hζ
    have h2 := (Complex.re_le_norm (mob a ζ * cis (-(2 * a.arg)))).trans_lt h1
    rw [Complex.sub_re, Complex.one_re]; linarith
  have hmc : ContinuousOn (fun ζ => 1 - mob a ζ * cis (-(2 * a.arg))) H := fun ζ hζ =>
    (continuousAt_const.sub ((hasDeriv_mob ha (le_of_lt hζ)).continuousAt.mul continuousAt_const)).continuousWithinAt
  have hcz : ContinuousOn (fun ζ : ℂ => ζ.arg) H := fun ζ hζ =>
    (Complex.continuousAt_arg (Or.inr (ne_of_gt (show 0 < ζ.im from hζ)))).continuousWithinAt
  obtain ⟨j, hj⟩ := N29_7Fin.arg_const (S := H) (convex_halfSpace_im_gt 0).isPreconnected
    (x := fun ζ => (1 - mob a ζ * cis (-(2 * a.arg))).arg)
    (y := fun ζ => ζ.arg + π / 2 - a.arg - (ζ - (starRingEnd ℂ) a).arg)
    (z := fun ζ => 1 - mob a ζ * cis (-(2 * a.arg)))
    (fun ζ hζ => ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (Complex.continuousAt_arg (Or.inl (hre ζ hζ))) (hmc ζ hζ))
    (((hcz.add continuousOn_const).sub continuousOn_const).sub (cont_arg ha))
    (fun ζ hζ => N27_3Fin.argOf_arg fun h => by have := hre ζ hζ; rw [h] at this; exact lt_irrefl _ this)
    (fun ζ hζ => by
      have h2 := N27_3Fin.argOf_arg (conj_ne ha)
      rw [arg_self ha] at h2
      have h3 := N27_1Fin.argOf_div' (N27_2.arg_mul (N27_3Fin.argOf_arg (hz0 hζ)) h2)
        (N27_2.arg_mul (N27_3Fin.argOf_arg ha0) (N27_3Fin.argOf_arg (den_ne ha (le_of_lt hζ))))
      rw [← he ζ hζ] at h3
      convert h3 using 1
      ring)
  have hma : mob a a = 0 := by simp [mob]
  have h1 := hj a ha
  simp only [hma, zero_mul, sub_zero, Complex.arg_one, arg_self ha] at h1
  have h2 : (j : ℝ) * (2 * π) = 0 := by linarith
  have h3 : (1 - mob a ζ * cis (-(2 * a.arg))).arg = _ := hj ζ hζ
  rw [h3, h2, add_zero]

/-! ### The law -/

theorem neg_law {U : Window} {m : ℂ → ℝ} (hU : ZBAdmissible U) (hm : ContinuousOn m (points U)) :
    (gffLaw U m).map (fun T => -T) = gffLaw U fun x => -m x := by
  obtain ⟨hP, -, hZ⟩ := N25_2.gff_gffLaw hU (hm.locallyIntegrableOn U.isOpen.measurableSet)
  have hn : Measurable fun T : Fld U => -T := N25_2.measurable_fld_iff.2 fun φ => (N25_2.measurable_eval φ).neg
  refine N9_5Fin.gff_eq hU (hm.neg.locallyIntegrableOn U.isOpen.measurableSet) ⟨hP, hn, ?_⟩
  convert InteractingSLE.Sec7.StripSysField.isZBGFFProcess_neg hZ using 2 with φ
  funext T
  have h1 : (-T) φ = -(T φ) := rfl
  have h3 : ∫ z, -m z * φ z = -∫ z, m z * φ z := by rw [← integral_neg]; simp only [neg_mul]
  rw [h1, h3]
  simp only [id_eq]
  ring

theorem gff_congr {U : Window} {m m' : ℂ → ℝ} (hU : ZBAdmissible U) (hm : ContinuousOn m (points U)) (h : EqOn m m' (points U)) :
    gffLaw U m = gffLaw U m' := by
  have hm' : ContinuousOn m' (points U) := hm.congr h.symm
  obtain ⟨hP, hi, hZ⟩ := N25_2.gff_gffLaw hU (hm.locallyIntegrableOn U.isOpen.measurableSet)
  rw [← N9_5Fin.gff_eq hU (hm'.locallyIntegrableOn U.isOpen.measurableSet) ⟨hP, hi, ?_⟩, Measure.map_id]
  convert hZ using 2 with φ
  funext T
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ points U
  · simp only [h hx]
  · have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (φ.tsupport_subset h)
    simp only [this, mul_zero]

theorem plain_mean (K : ℝ) : EqOn (plainHeights K).mean (N9_5Fin.two (-lam K) (lam K)) H := by
  have h0 := N9_5Fin.two_ext (-lam K) (lam K)
  have h1 : InteractingSLE.IsBoundedHarmonicExtension (plainHeights K).value ((plainHeights K).changes : Set ℝ) (plainHeights K).mean := by
    refine Classical.epsilon_spec (p := InteractingSLE.IsBoundedHarmonicExtension _ _) ⟨N9_5Fin.two (-lam K) (lam K), ?_⟩
    simpa [plainHeights] using h0
  exact N9_5Fin.two_mean (Finset.finite_toSet _) h1 (fun x hx => ite_eq_right (not_lt.2 hx.le)) fun x hx => ite_eq_left hx

theorem cont_two (A B : ℝ) : ContinuousOn (N9_5Fin.two A B) H := by
  unfold N9_5Fin.two
  refine continuousOn_const.add (continuousOn_const.mul (ContinuousOn.div_const (fun ζ hζ => ?_) _))
  exact (Complex.continuousAt_arg (Or.inr (ne_of_gt (show 0 < ζ.im from hζ)))).continuousWithinAt

/-- **The law of the field in the disk.** -/
theorem psi_law {k : ℝ} (hk : 0 < k) (ha : a ∈ H) : (plainHeights (dual k)).law.map (Psi k a θ) =
    gffLaw dWin ((CircleWord.reciprocal (θ + 2 * a.arg) θ (ordinaryInversion k).ρ).harmonic (ordinaryInversion k).q
      ((ordinaryInversion k).C + (ordinaryInversion k).P)) := by
  have hdW : points dWin = D := N21_1Pair.points_diskWin
  have hU : ZBAdmissible hWin := N7_1F.hWin_adm
  have hV : ZBAdmissible dWin := N31_1Fin.dwin_adm
  have hB := bij_bb (θ := θ) ha
  have hm := (cont_two (-lam (dual k)) (lam (dual k)))
  have hcm : ContinuousOn (plainHeights (dual k)).mean (points hWin) := hm.congr (plain_mean _)
  have hgb : ContinuousOn (fun w => gg k a θ (bb a θ w)) (points dWin) := by
    rw [hdW]; exact (cont_gg k ha).comp hB.1.continuousOn hB.2.mapsTo
  have hB' : IsConformalBijection (bb a θ) (points dWin) (points hWin) := by rw [hdW]; exact hB
  have hn : Measurable fun T : HField => -T := N25_2.measurable_fld_iff.2 fun φ => (N25_2.measurable_eval φ).neg
  have e1 : (plainHeights (dual k)).law.map (Psi k a θ) = ((gffLaw hWin (plainHeights (dual k)).mean).map (fun T => -T)).map
      (pullAdd dWin (bb a θ) fun w => gg k a θ (bb a θ w)) := by
    rw [Measure.map_map (N9_5Fin.meas_pull hB' hgb) hn]; rfl
  rw [e1, neg_law hU hcm, N9_5Fin.pull_law (m := fun x => -(plainHeights (dual k)).mean x) hU hV hB' hcm.neg hgb]
  refine gff_congr hV ((hcm.neg.comp hB'.1.continuousOn hB'.2.mapsTo).add hgb) fun w hw => ?_
  rw [hdW] at hw
  have hζ := hB.2.mapsTo hw
  have hwe := bb_mob (θ := θ) ha hw
  set ζ := bb a θ w with hζd
  show -(plainHeights (dual k)).mean ζ + gg k a θ ζ = _
  rw [plain_mean _ hζ, harm_rec, ← hwe]
  have h1 : cis θ * mob a ζ * cis (-θ) = mob a ζ := by linear_combination (mob a ζ) * cis_mul_neg θ
  have h2 : cis θ * mob a ζ * cis (-(θ + 2 * a.arg)) = mob a ζ * cis (-(2 * a.arg)) := by
    have : cis (-(θ + 2 * a.arg)) = cis (-θ) * cis (-(2 * a.arg)) := by
      unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; linear_combination (mob a ζ * cis (-(2 * a.arg))) * cis_mul_neg θ
  rw [h1, h2, arg_one ha hζ, arg_two ha hζ]
  have hd : 0 < dual k := div_pos (by norm_num) hk
  have hdd : dual (dual k) = k := by unfold dual; field_simp
  have hchi : chi k = -chi (dual k) := by rw [N72_10Fin.chi_neg_dual hk, neg_neg]
  have hP : (ordinaryInversion k).P = -(2 * π * chi (dual k)) := by
    show 2 * π * chi (dual (dual k)) = _
    rw [hdd, hchi]; ring
  rw [hP]
  have h5 : Real.sqrt (dual k) * Real.sqrt (dual k) = dual k := Real.mul_self_sqrt hd.le
  have h6 := Real.sqrt_pos.2 hd
  have h7 := Real.pi_pos
  unfold gg N9_5Fin.two
  rw [hchi]
  show _ = π * chi (dual k) / 2 - (dual k - 6) * π / (2 * Real.sqrt (dual k)) + _ - (_ + (dual k - 6) * θ / 2) / Real.sqrt (dual k) -
    2 / Real.sqrt (dual k) * _ - (dual k - 6) / Real.sqrt (dual k) * _
  rw [show lam (dual k) = π / Real.sqrt (dual k) from rfl,
    show chi (dual k) = 2 / Real.sqrt (dual k) - Real.sqrt (dual k) / 2 from rfl]
  generalize (ζ - (starRingEnd ℂ) a).arg = β
  generalize ζ.arg = A
  generalize a.arg = α
  generalize Real.sqrt (dual k) = r at h5 h6 ⊢
  rw [← h5]
  have hr := h6.ne'
  have hp := h7.ne'
  field_simp
  ring

end IGBlueprint.Lib.N34_5FinDsk
