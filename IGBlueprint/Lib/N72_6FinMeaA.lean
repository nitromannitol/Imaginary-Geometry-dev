import IGBlueprint.Lib.N66_3FinCho
import IGBlueprint.Lib.N72_6FinFibGro

/-!
# Node 72.6, `MeanStep`: a chart with an added harmonic function

The field of a cell of the cone is the field in a chart, with the angle of the chart and one more harmonic function. `Ang ρ a`: what is used of the added function `a`.
`tgtA`, `cell_tested`, `bank_mean`, `bank_heights`, `char_chart`: as in 66.3, for `Ang` in place of a lift of the angle, and over any probability space.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_6Fin.Mea
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N66_3Fin (int_on Df Ta cov_chart)
open IGBlueprint.Lib.N29_4Fin (Kf Gf)
open IGBlueprint.Lib.N29_8Fin (Fi Fi_conf Fi_Gf Gf_Fi bR)
open IGBlueprint.Lib.N43_5Fin (word harm_hvalue)
open IGBlueprint.Lib.N44_2Fin (Tgt Sp)
open IGBlueprint.Lib.N42_1Fin (Conf)
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)

/-- An added function of a chart. -/
structure Ang (ρ : ℂ → ℂ) (a : ℂ → ℝ) : Prop where
  ne : ∀ z ∈ H, deriv ρ z ≠ 0
  harm : Harmonic H a

variable {ρ : ℂ → ℂ} {a : ℂ → ℝ} {K c W : ℝ} {X : HalfPath} {t : ℝ≥0} {v : Word} {A : Set ℂ} {M : HField}

theorem Ang.cont (h : Ang ρ a) : ContinuousOn a H := fun z hz => (h.harm z hz).1.continuousAt.continuousWithinAt

/-- **The change of coordinates by a chart.** -/
theorem tgtA (K : ℝ) (hρ : Conf ρ) (ha : Ang ρ a) : ∃ T : HTest → HTest, Tgt (coordField hWin ρ a (chi K)) T (fun φ => ∫ z, -chi K * a z * φ z) ρ := by
  have hd := hρ.hol
  have hi := hρ.inj
  have hd0 : ∀ z ∈ points hWin, deriv ρ z ≠ 0 := fun z hz => ha.ne z hz
  have hg : ContinuousOn (fun z => -chi K * a z) (points hWin) := continuousOn_const.mul ha.cont
  obtain ⟨T, h1, h2, h3, h4⟩ := N4_1.pullAdd_eq (V := hWin) (g := fun z => -chi K * a z) hd hi (fun z hz => hρ.maps hz) hd0 hg
  have hcb := N4_1.bij_imgWin (O := hWin) hd hi
  have hpush : ∀ φ : HTest, (T φ : ℂ → ℝ) = confPushTest hcb φ := fun φ => by
    funext y
    by_cases hy : y ∈ ρ '' points hWin
    · obtain ⟨z, hz, rfl⟩ := hy
      have k3 : ‖deriv ρ z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hd0 z hz))
      exact mul_right_cancel₀ k3 ((h4 φ z hz).trans (N4_1.confPush_apply_image hd hi hd0 φ hz).symm)
    · rw [image_eq_zero_of_notMem_tsupport fun h => hy (h1 φ h), image_eq_zero_of_notMem_tsupport fun h => hy ((confPushTest hcb φ).tsupport_subset h)]
  refine ⟨T, ⟨N4_1.measurable_pullAdd hd hi (fun z hz => hρ.maps hz) hd0 hg, fun h φ => h2 h φ, fun B hB hBH φ => ?_, fun φ => ?_, fun g φ => h3 g φ, fun A hA hAH M hM => ?_⟩⟩
  · have := N4_1Field.cov_push (f := ρ) (m := hWin) (R := ⟨B, hB⟩) hd hi hBH φ
    unfold greenCov
    rw [hpush φ]; exact this
  · rw [hpush φ]; exact InteractingSLE.WangWu.tsupport_confPushTest_subset hcb φ
  · obtain ⟨g, a1, a2⟩ := hM
    have hO : IsOpen (H ∩ ρ ⁻¹' A) := hd.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H hA
    have b1 : Harmonic (H ∩ ρ ⁻¹' A) (g ∘ ρ) := fun z hz =>
      N4_1.harmonicAt_comp (a1 _ hz.2) (hd.analyticAt (QuantumZipper.isOpen_H.mem_nhds hz.1))
    have b2 : Harmonic (H ∩ ρ ⁻¹' A) fun z => -chi K * a z := fun z hz =>
      InteractingSLE.Impl.harmonicOnNhd_const_mul (-chi K) ha.harm z hz.1
    refine ⟨fun z => g (ρ z) + -chi K * a z, b1.add b2, fun φ hφ => ?_⟩
    have c1 : ContinuousOn (fun z => g (ρ z)) (H ∩ ρ ⁻¹' A) := fun z hz => (b1 z hz).1.continuousAt.continuousWithinAt
    have c2 : ContinuousOn (fun z => -chi K * a z) (H ∩ ρ ⁻¹' A) := hg.mono inter_subset_left
    have hs : tsupport (T φ : ℂ → ℝ) ⊆ A := by
      rw [hpush φ]
      refine (InteractingSLE.WangWu.tsupport_confPushTest_subset hcb φ).trans ?_
      rintro _ ⟨z, hz, rfl⟩; exact (hφ hz).2
    show pullAdd hWin ρ (fun z => -chi K * a z) M φ = _
    rw [h2, a2 _ hs, h3, ← integral_add (int_on hO hφ c1) (int_on hO hφ c2)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show g (ρ z) * φ z + -chi K * a z * φ z = _
    ring

/-- **The mean of the cell, tested.** -/
theorem cell_tested (hK : 0 < K) (hρ : Conf ρ) (hl : Ang ρ a) (ha : X.valid) (hO : IsOpen A) (hAH : A ⊆ H) (hM : HarmonicDist M A) (hsub : ρ '' X.exterior t ⊆ A)
    (hid : ∀ y ∈ H, word (ρ ∘ Fi X t) (Ta X t a) (chi K) M y = Sp X K v (bR K v) t W y + c / π * Df (X.edge .left t) (X.edge .right t) y)
    {φ : HTest} (hφ : X.survives φ t) :
    coordField hWin ρ a (chi K) M φ = N48_3Fin.Fe X K v (bR K v) t W (-(c * Real.sqrt K / π)) φ := by
  obtain ⟨T, hT⟩ := tgtA K hρ hl
  have hs : tsupport (φ : ℂ → ℝ) ⊆ X.exterior t := hφ
  have hs2 : tsupport (T φ : ℂ → ℝ) ⊆ A := (hT.supp φ).trans ((image_mono hs).trans hsub)
  have hext : X.exterior t = H \ Kf X t := N29_4Fin.ext_eq ha t
  have hEo := N29_4Fin.isOpen_ext ha t
  obtain ⟨b1, b2⟩ := harm_hvalue hO hAH hM
  have hc1 : ContinuousOn (fun z => hvalue M (ρ z)) (X.exterior t) := by
    have h : ContinuousOn (hvalue M) A := fun w hw => (b1 w hw).1.continuousAt.continuousWithinAt
    exact h.comp (hρ.hol.continuousOn.mono (N29_4Fin.ext_sub ha t)) fun z hz => hsub (mem_image_of_mem _ hz)
  have hc2 : ContinuousOn (fun z => -chi K * a z) (X.exterior t) := continuousOn_const.mul (hl.cont.mono (N29_4Fin.ext_sub ha t))
  rw [hT.val, b2 _ hs2, hT.int, ← integral_add (int_on hEo hs hc1) (int_on hEo hs hc2)]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  show hvalue M (ρ q) * φ q + -chi K * a q * φ q = X.forceMean K v (bR K v) t _ _ q * φ q
  by_cases hq : q ∈ tsupport (φ : ℂ → ℝ)
  · have hqe := hs hq
    have hqe' := hqe
    rw [hext] at hqe'
    rw [N29_4Fin.forceMean_eq ha K v (bR K v) _ _ hqe]
    have hy : Gf X t q ∈ H := by
      obtain ⟨y, hy, he⟩ := (Fi_conf ha t).2.surjOn hqe'
      rw [← he, Gf_Fi ha hy]; exact hy
    have e1 : Fi X t (Gf X t q) = q := Fi_Gf ha hqe'
    have h1 := hid _ hy
    unfold word Ta at h1
    rw [Function.comp_apply, e1] at h1
    have e2 : N29_8Fin.al X t (Gf X t q) = (N29_4Fin.Lf X t q).im := by unfold N29_8Fin.al N29_8Fin.alc; rw [e1]
    rw [e2] at h1
    have e3 : N29_4Fin.Nz X K v (bR K v) t W (-(c * Real.sqrt K / π)) q =
        Sp X K v (bR K v) t W (Gf X t q) + c / π * Df (X.edge .left t) (X.edge .right t) (Gf X t q) - chi K * (N29_4Fin.Lf X t q).im := by
      unfold N29_4Fin.Nz N29_4Fin.NN Sp Df
      have h7 : N29_4Fin.cc K * Real.sqrt K = 1 := inv_mul_cancel₀ (Real.sqrt_pos.2 hK).ne'
      linear_combination (c / π * ((Gf X t q - X.edge .right t).arg - (Gf X t q - X.edge .left t).arg)) * h7
    rw [e3, ← h1]; ring
  · rw [image_eq_zero_of_notMem_tsupport hq]; ring

/-- The value of a field in the chart. -/
theorem coord_hvalue (hρ : Conf ρ) (ha : Ang ρ a) {B : Set ℂ} (hB : IsOpen B) (hBH : B ⊆ H) (hs : ρ '' H ⊆ B) {M : HField} (hM : HarmonicDist M B) :
    Harmonic H (word ρ a (chi K) M) ∧ Represents (coordField hWin ρ a (chi K) M) H (word ρ a (chi K) M) := by
  obtain ⟨T, hT⟩ := tgtA K hρ ha
  obtain ⟨b1, b2⟩ := harm_hvalue hB hBH hM
  have c1 : Harmonic H fun z => hvalue M (ρ z) := fun z hz => N4_1.harmonicAt_comp (b1 _ (hs ⟨z, hz, rfl⟩)) (hρ.hol.analyticAt (QuantumZipper.isOpen_H.mem_nhds hz))
  have c2 : Harmonic H fun z => -chi K * a z := fun z hz =>
    InteractingSLE.Impl.harmonicOnNhd_const_mul (-chi K) ha.harm z hz
  have e : word ρ a (chi K) M = (fun z => hvalue M (ρ z)) + fun z => -chi K * a z := funext fun z => by
    show hvalue M (ρ z) - chi K * a z = hvalue M (ρ z) + -chi K * a z; ring
  refine ⟨e ▸ c1.add c2, fun φ hφ => ?_⟩
  have d1 : ContinuousOn (fun z => hvalue M (ρ z)) H := fun z hz => (c1 z hz).1.continuousAt.continuousWithinAt
  have d2 : ContinuousOn (fun z => -chi K * a z) H := fun z hz => (c2 z hz).1.continuousAt.continuousWithinAt
  rw [hT.val, b2 _ (((hT.supp φ).trans (image_mono hφ)).trans hs), hT.int, ← integral_add (int_on QuantumZipper.isOpen_H hφ d1) (int_on QuantumZipper.isOpen_H hφ d2)]
  exact integral_congr_ae (ae_of_all _ fun z => by
    show hvalue M (ρ z) * φ z + -chi K * a z * φ z = (hvalue M (ρ z) - chi K * a z) * φ z; ring)

/-- **The limits of the mean at the boundary.** -/
theorem bank_heights (hρ : Conf ρ) (ha : Ang ρ a) {B : Set ℂ} (hB : IsOpen B) (hBH : B ⊆ H) (hs : ρ '' H ⊆ B) {M : HField} (hM : HarmonicDist M B)
    (h : coordField hWin ρ a (chi K) M = regular hWin (v.mean K)) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ x ∉ E, Tendsto (word ρ a (chi K) M) (𝓝[H] (x : ℂ)) (𝓝 (v.heights K x)) := by
  obtain ⟨h1, h2⟩ := coord_hvalue (K := K) hρ ha hB hBH hs hM
  obtain ⟨m1, m2, m3⟩ := N7_1F.mean_spec K v
  have h3 : Represents (coordField hWin ρ a (chi K) M) H (v.mean K) := fun φ _ => by rw [h, N25_2.regular_apply (N7_1F.locInt_mean K v)]
  refine ⟨v.marks, N7_1H.finite_marks v, fun x hx => (m3 x hx).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [← N26_2.hvalue_eq (U := hWin) QuantumZipper.isOpen_H Subset.rfl m1 h3 hy, N26_2.hvalue_eq (U := hWin) QuantumZipper.isOpen_H Subset.rfl h1 h2 hy]

end IGBlueprint.Lib.N72_6Fin.Mea
