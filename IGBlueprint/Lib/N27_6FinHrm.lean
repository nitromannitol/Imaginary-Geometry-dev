import IGBlueprint.Lib.N27_6FinKoe
import IGBlueprint.Lib.N37_2FinHar
import IGBlueprint.Lib.N27_6FinRem

/-!
# Node 27.6: the correction of the collar is harmonic

`holo_log`: a continuous logarithm of a holomorphic function is holomorphic. `correction_harm`: the correction of the collar is
harmonic. `koe_norm`: a univalent map of the half disk grows at most like a power of the height.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint
open QuantumZipper.CA.Koebe (koebeDistExp koebeDistExp_pos norm_sub_le_growth_global)

theorem holo_log {O : Set ℂ} (hO : IsOpen O) {F ℓ : ℂ → ℂ} (hd : DifferentiableOn ℂ F O) (hl : ContinuousOn ℓ O)
    (he : ∀ y ∈ O, cexp (ℓ y) = F y) : DifferentiableOn ℂ ℓ O := by
  intro y hy
  have h1 : DifferentiableAt ℂ F y := hd.differentiableAt (hO.mem_nhds hy)
  have h3 : HasStrictDerivAt cexp (cexp (ℓ y)) (ℓ y) := Complex.hasStrictDerivAt_exp _
  have h4 := h3.to_localInverse (Complex.exp_ne_zero _)
  have h5 : (h3.localInverse _ _ _ (Complex.exp_ne_zero _)) ∘ F =ᶠ[𝓝 y] ℓ := by
    have h6 := h3.eventually_left_inverse (Complex.exp_ne_zero _)
    have h7 := (hl.continuousAt (hO.mem_nhds hy)).eventually h6
    filter_upwards [h7, hO.mem_nhds hy] with v hv hvH
    show h3.localInverse _ _ _ _ (F v) = _
    rw [← he v hvH]; exact hv
  refine (DifferentiableAt.congr_of_eventuallyEq ?_ h5.symm).differentiableWithinAt
  refine DifferentiableAt.comp y ?_ h1
  rw [← he y hy]
  exact h4.hasDerivAt.differentiableAt

theorem arg_log {O : Set ℂ} (hO : IsOpen O) {F : ℂ → ℂ} {b : ℂ → ℝ} (hd : DifferentiableOn ℂ F O) (hb : ContinuousOn b O)
    (ha : ∀ y ∈ O, ArgOf (b y) (F y)) :
    ∃ ℓ : ℂ → ℂ, DifferentiableOn ℂ ℓ O ∧ ∀ y ∈ O, (ℓ y).im = b y ∧ (ℓ y).re = Real.log ‖F y‖ := by
  let ℓ : ℂ → ℂ := fun y => (Real.log ‖F y‖ : ℂ) + b y * I
  have hl : ContinuousOn ℓ O :=
    (Complex.continuous_ofReal.comp_continuousOn (hd.continuousOn.norm.log fun y hy =>
      (norm_pos_iff.2 (ha y hy).1).ne')).add ((Complex.continuous_ofReal.comp_continuousOn hb).mul continuousOn_const)
  refine ⟨ℓ, holo_log hO hd hl fun y hy => ?_, fun y _ => by simp [ℓ]⟩
  show cexp ((Real.log ‖F y‖ : ℂ) + b y * I) = _
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 (ha y hy).1)]
  exact (ha y hy).2.symm

theorem correction_harm {W : WallCollar} {p : Seed} {U : Window} {m : ℂ → ℝ} (hW : W.good p U m) :
    Harmonic (halfDisk W.r) (W.correction p) := by
  obtain ⟨⟨hr, hd, -⟩, hl, -, -, hbc, hba, -⟩ := hW
  have hO := (halfDisk_simply hr).1
  obtain ⟨ℓ, h1, h2⟩ := arg_log hO hd hbc hba
  obtain ⟨k, h3, h4⟩ := arg_log hO (hd.deriv hO) hl.1 hl.2
  refine N37_2Fin.harmonic_congr hO (fun z hz => ?_) (N37_2Fin.comb_harmonic hO h1 h3 (-p.A) (-p.b) (-p.σ) 0)
  show -p.A * W.branch z - p.b * Real.log ‖W.f z‖ - p.σ * W.arg z = _
  rw [(h2 z hz).1, (h2 z hz).2, (h4 z hz).1]; ring

/-- **Growth.** -/
theorem koe_norm {R : ℝ} (hR : 0 < R) {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (halfDisk R)) (hi : InjOn F (halfDisk R)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ halfDisk (R / 4), ‖F z‖ ≤ Real.exp (C * (1 + |Real.log z.im|)) := by
  have hO : IsOpen (halfDisk R) := (halfDisk_simply hR).1
  have hK : IsCompact (closedBall (0 : ℂ) (R / 2) ∩ {y | R / 4 ≤ y.im}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hKs : closedBall (0 : ℂ) (R / 2) ∩ {y | R / 4 ≤ y.im} ⊆ halfDisk R := fun y hy =>
    ⟨lt_of_lt_of_le (by linarith : 0 < R / 4) (show R / 4 ≤ y.im from hy.2),
      mem_ball_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 hy.1])⟩
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := F) (hd.continuousOn.mono hKs)
  obtain ⟨B', hB'⟩ := hK.exists_bound_of_continuousOn (f := deriv F) ((hd.deriv hO).continuousOn.mono hKs)
  have hC := koebeDistExp_pos
  set D := koebeDistExp with hD
  set A := |B| + 1 + (R + 1) * (|B'| + 1) with hA
  have hA1 : 1 ≤ A := by rw [hA]; nlinarith [abs_nonneg B, abs_nonneg B']
  refine ⟨Real.log A + D * (|Real.log (2 * R)| + 1) + 1, by have := Real.log_nonneg hA1; positivity, fun z hz => ?_⟩
  have him : 0 < z.im := hz.1
  have hn := mem_ball_zero_iff.1 hz.2
  have h0 : z.im ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm z)
  set c := z + ((R / 4 : ℝ) : ℂ) * I with hc
  have hck : c ∈ closedBall (0 : ℂ) (R / 2) ∩ {y | R / 4 ≤ y.im} := ⟨by
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith,
    by show R / 4 ≤ (z + ((R / 4 : ℝ) : ℂ) * I).im; simp; exact him.le⟩
  have hsub : ball c (z.im + R / 4) ⊆ halfDisk R := ball_half hz ⟨by linarith, le_rfl⟩
  have hdist : dist z c = R / 4 := by
    rw [dist_eq_norm, hc]
    have : z - (z + ((R / 4 : ℝ) : ℂ) * I) = -(((R / 4 : ℝ) : ℂ) * I) := by ring
    rw [this, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h1 := norm_sub_le_growth_global (hd.mono hsub) (hi.mono hsub) (w := z) (by rw [mem_ball, hdist]; linarith)
  have h2 : 1 - dist z c / (z.im + R / 4) = z.im / (z.im + R / 4) := by rw [hdist]; field_simp; ring
  rw [h2, hdist] at h1
  have h3 : (z.im / (z.im + R / 4)) ^ (-D) ≤ Real.exp (D * (|Real.log (2 * R)| + |Real.log z.im|)) := by
    rw [Real.rpow_def_of_pos (div_pos him (by linarith)), Real.exp_le_exp, Real.log_div him.ne' (by linarith)]
    have h4 : Real.log (z.im + R / 4) ≤ |Real.log (2 * R)| :=
      (Real.log_le_log (by linarith) (by linarith)).trans (le_abs_self _)
    nlinarith [neg_abs_le (Real.log z.im)]
  have h5 : ‖F z‖ ≤ A * Real.exp (D * (|Real.log (2 * R)| + |Real.log z.im|)) := by
    have h6 := hB c hck
    have h7 := hB' c hck
    have h8 : 1 ≤ Real.exp (D * (|Real.log (2 * R)| + |Real.log z.im|)) := Real.one_le_exp (by positivity)
    set E := Real.exp (D * (|Real.log (2 * R)| + |Real.log z.im|)) with hE
    have h9 : ‖F z‖ ≤ ‖F c‖ + ‖F z - F c‖ := by
      calc ‖F z‖ = ‖F c + (F z - F c)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    have h10 : R / 4 * (‖deriv F c‖ * (z.im / (z.im + R / 4)) ^ (-D)) ≤ (R + 1) * ((|B'| + 1) * E) := by
      gcongr
      · linarith
      · linarith [le_abs_self B']
    have h11 : |B| + 1 ≤ (|B| + 1) * E := le_mul_of_one_le_right (by positivity) h8
    have h12 := le_abs_self B
    rw [hA]
    nlinarith
  refine h5.trans ?_
  rw [show A = Real.exp (Real.log A) from (Real.exp_log (by linarith)).symm, ← Real.exp_add, Real.exp_le_exp, Real.log_exp]
  have h6 := Real.log_nonneg hA1
  have h7 := abs_nonneg (Real.log z.im)
  have h8 := abs_nonneg (Real.log (2 * R))
  nlinarith [mul_nonneg h6 h7, mul_nonneg (mul_nonneg hC.le h8) h7]

end IGBlueprint.Lib.N27_6Fin
