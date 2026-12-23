import IGBlueprint.Lib.N44_2FinIdn
import IGBlueprint.Lib.N44_2FinTre
import IGBlueprint.Lib.N44_2FinDrv
import IGBlueprint.Lib.N4_1FieldCov

/-!
# Node 44.2, step `EdgeStep`: the field in the frame of the target

`Tgt`: the change of coordinates to the frame of the target on fields, tests and covariances. `Frame.tested`: the mean behind the arms, read in
this frame, is the tested force mean of the moved word.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_4Fin (Kf Gf)
open IGBlueprint.Lib.N29_8Fin (Fi Fi_conf Fi_Gf Gf_Fi bR)
open IGBlueprint.Lib.N43_5Fin (word harm_hvalue isOpen_off2 off2)
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)

/-- **The change of coordinates.** -/
structure Tgt (E : HField → HField) (T : HTest → HTest) (c : HTest → ℝ) (ρ : ℂ → ℂ) : Prop where
  meas : Measurable E
  val : ∀ h φ, E h φ = h (T φ) + c φ
  cov : ∀ B : Set ℂ, IsOpen B → B ⊆ H → ∀ φ, greenCov (ρ '' B) (T φ) (T φ) = greenCov B φ φ
  supp : ∀ φ, tsupport (T φ : ℂ → ℝ) ⊆ ρ '' tsupport (φ : ℂ → ℝ)
  int : ∀ (g : ℂ → ℝ) (φ : HTest), ∫ y, g y * T φ y = ∫ z, g (ρ z) * φ z
  harm : ∀ A : Set ℂ, IsOpen A → A ⊆ H → ∀ M, HarmonicDist M A → HarmonicDist (E M) (H ∩ ρ ⁻¹' A)

theorem psi_diff (e : ℝ) : DifferentiableOn ℂ (psi e) H := fun _ hz => (psi_deriv (H_ne' hz)).differentiableAt.differentiableWithinAt

variable {e K : ℝ}

theorem psi_injOn (he : e ≠ 0) : InjOn (psi e) H := fun _ hz _ hv h => psi_inj he (H_ne' hz) (H_ne' hv) h

theorem targ_harm (he : e ≠ 0) : Harmonic H (targetArgument e) := N43_3Fin.Rst.lift_harm (psi_diff e) (targ_lift he)

/-- The target field is such a change of coordinates. -/
theorem tgt (K : ℝ) (he : e ≠ 0) : ∃ T : HTest → HTest, Tgt (targetField K e) T (fun φ => ∫ z, -chi K * targetArgument e z * φ z) (psi e) := by
  have hd := psi_diff e
  have hi := psi_injOn he
  have hd0 : ∀ z ∈ points hWin, deriv (psi e) z ≠ 0 := fun z hz => ((targ_lift he).2 z hz).1
  have hg : ContinuousOn (fun z => -chi K * targetArgument e z) (points hWin) := continuousOn_const.mul (targ_lift he).1
  obtain ⟨T, h1, h2, h3, h4⟩ := N4_1.pullAdd_eq (V := hWin) (g := fun z => -chi K * targetArgument e z) hd hi (fun z hz => psi_H he hz) hd0 hg
  have hcb := N4_1.bij_imgWin (O := hWin) hd hi
  have hpush : ∀ φ : HTest, (T φ : ℂ → ℝ) = confPushTest hcb φ := fun φ => by
    funext y
    by_cases hy : y ∈ psi e '' points hWin
    · obtain ⟨z, hz, rfl⟩ := hy
      have k1 := h4 φ z hz
      have k2 := N4_1.confPush_apply_image hd hi hd0 φ hz
      have k3 : ‖deriv (psi e) z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hd0 z hz))
      exact mul_right_cancel₀ k3 (k1.trans k2.symm)
    · rw [image_eq_zero_of_notMem_tsupport fun h => hy (h1 φ h), image_eq_zero_of_notMem_tsupport fun h => hy ((confPushTest hcb φ).tsupport_subset h)]
  refine ⟨T, ⟨N4_1.measurable_pullAdd hd hi (fun z hz => psi_H he hz) hd0 hg, fun h φ => h2 h φ, fun B hB hBH φ => ?_, fun φ => ?_, fun g φ => h3 g φ, fun A hA hAH M hM => ?_⟩⟩
  · have := N4_1Field.cov_push (f := psi e) (m := hWin) (R := ⟨B, hB⟩) hd hi hBH φ
    unfold greenCov
    rw [hpush φ]; exact this
  · rw [hpush φ]; exact InteractingSLE.WangWu.tsupport_confPushTest_subset hcb φ
  · obtain ⟨g, a1, a2⟩ := hM
    have hO : IsOpen (H ∩ psi e ⁻¹' A) := hd.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H hA
    have b1 : Harmonic (H ∩ psi e ⁻¹' A) (g ∘ psi e) := fun z hz =>
      N4_1.harmonicAt_comp (a1 _ hz.2) (hd.analyticAt (QuantumZipper.isOpen_H.mem_nhds hz.1))
    have b2 : Harmonic (H ∩ psi e ⁻¹' A) fun z => -chi K * targetArgument e z := fun z hz =>
      InteractingSLE.Impl.harmonicOnNhd_const_mul (-chi K) (targ_harm he) z hz.1
    refine ⟨fun z => g (psi e z) + -chi K * targetArgument e z, b1.add b2, fun φ hφ => ?_⟩
    have c1 : ContinuousOn (fun z => g (psi e z)) (H ∩ psi e ⁻¹' A) := fun z hz => (b1 z hz).1.continuousAt.continuousWithinAt
    have c2 : ContinuousOn (fun z => -chi K * targetArgument e z) (H ∩ psi e ⁻¹' A) := hg.mono inter_subset_left
    have hs : tsupport (T φ : ℂ → ℝ) ⊆ A := by
      rw [hpush φ]
      refine (InteractingSLE.WangWu.tsupport_confPushTest_subset hcb φ).trans ?_
      rintro _ ⟨z, hz, rfl⟩; exact (hφ hz).2
    have hint : ∀ u : ℂ → ℝ, ContinuousOn u (H ∩ psi e ⁻¹' A) → Integrable fun z => u z * φ z := fun u hu => by
      have h : Continuous fun z => u z * φ z := by
        refine continuous_iff_continuousAt.2 fun z => ?_
        by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
        · exact ((hu z (hφ hz)).continuousAt (hO.mem_nhds (hφ hz))).mul φ.contDiff.continuous.continuousAt
        · have h2 : ∀ᶠ y in 𝓝 z, u y * φ y = 0 := by
            filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with y hy
            rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
          exact (continuousAt_const (y := (0 : ℝ))).congr (h2.mono fun y hy => hy.symm)
      exact h.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
    show pullAdd hWin (psi e) (fun z => -chi K * targetArgument e z) M φ = _
    rw [h2, a2 _ hs, h3, ← integral_add (hint _ c1) (hint _ c2)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show g (psi e z) * φ z + -chi K * targetArgument e z * φ z = _
    ring

variable {z : ℂ} {L R : Curve} {X : HalfPath} {t : ℝ≥0} {p p' : ℝ} {w w' : Word} {M : HField}

namespace Frame

theorem ext_eq (G : Frame X t e z L R p p') : psi e '' X.exterior t = Ve X t e := by
  rw [N29_4Fin.ext_eq G.va]; rfl

/-- **The mean behind the arms, tested in the frame of the target.** -/
theorem tested (G : Frame X t e z L R p p') (hw : Moved K w w' e) (v : Vals K w X t e L R M) {φ : HTest} (hφ : X.survives φ t) :
    targetField K e M φ = Fm X K w' (bR K w') t (drv X t e L) φ := by
  obtain ⟨T, hT⟩ := tgt K G.ne
  have hs : tsupport (φ : ℂ → ℝ) ⊆ X.exterior t := hφ
  have hs2 : tsupport (T φ : ℂ → ℝ) ⊆ off2 L R := by
    refine (hT.supp φ).trans ((image_mono hs).trans ?_)
    rw [G.ext_eq]; exact G.sub
  have hext : X.exterior t = H \ Kf X t := N29_4Fin.ext_eq G.va t
  obtain ⟨b1, b2⟩ := harm_hvalue (isOpen_off2 L R) sdiff_subset v.harm
  have hc1 : ContinuousOn (fun z => hvalue M (psi e z)) (X.exterior t) := by
    have h : ContinuousOn (hvalue M) (off2 L R) := fun w hw => (b1 w hw).1.continuousAt.continuousWithinAt
    refine h.comp ((psi_diff e).continuousOn.mono (N29_4Fin.ext_sub G.va t)) fun z hz => G.sub ?_
    rw [← G.ext_eq]; exact mem_image_of_mem _ hz
  have hc2 : ContinuousOn (fun z => -chi K * targetArgument e z) (X.exterior t) :=
    continuousOn_const.mul ((targ_lift G.ne).1.mono (N29_4Fin.ext_sub G.va t))
  have hint : ∀ u : ℂ → ℝ, ContinuousOn u (X.exterior t) → Integrable fun z => u z * φ z := fun u hu => by
    have h : Continuous fun z => u z * φ z := by
      refine continuous_iff_continuousAt.2 fun z => ?_
      by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
      · exact ((hu z (hs hz)).continuousAt ((N29_4Fin.isOpen_ext G.va t).mem_nhds (hs hz))).mul φ.contDiff.continuous.continuousAt
      · have h2 : ∀ᶠ y in 𝓝 z, u y * φ y = 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with y hy
          rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
        exact (continuousAt_const (y := (0 : ℝ))).congr (h2.mono fun y hy => hy.symm)
    exact h.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  rw [hT.val, b2 _ hs2, hT.int, ← integral_add (hint _ hc1) (hint _ hc2)]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  by_cases hq : q ∈ tsupport (φ : ℂ → ℝ)
  · have hqe := hs hq
    have hqe' := hqe
    rw [hext] at hqe'
    show hvalue M (psi e q) * φ q + -chi K * targetArgument e q * φ q = X.forceMean K w' (bR K w') t _ 0 q * φ q
    rw [N29_4Fin.forceMean_eq G.va K w' (bR K w') _ 0 hqe]
    have hy : Gf X t q ∈ H := by
      obtain ⟨y, hy, he⟩ := (Fi_conf G.va t).2.surjOn hqe'
      rw [← he, Gf_Fi G.va hy]; exact hy
    have e1 : Fi X t (Gf X t q) = q := Fi_Gf G.va hqe'
    have h1 := G.mean_id hw v _ hy
    unfold word Th at h1
    rw [Fe_H G.va hy, e1] at h1
    have e2 : N29_8Fin.al X t (Gf X t q) = (N29_4Fin.Lf X t q).im := by unfold N29_8Fin.al N29_8Fin.alc; rw [e1]
    rw [e2] at h1
    have e3 : N29_4Fin.Nz X K w' (bR K w') t (drv X t e L) 0 q = Sp X K w' (bR K w') t (drv X t e L) (Gf X t q) - chi K * (N29_4Fin.Lf X t q).im := by
      unfold N29_4Fin.Nz N29_4Fin.NN Sp; ring
    rw [e3, ← h1]; ring
  · show hvalue M (psi e q) * φ q + -chi K * targetArgument e q * φ q = X.forceMean K w' (bR K w') t _ 0 q * φ q
    rw [image_eq_zero_of_notMem_tsupport hq]; ring

end Frame

end IGBlueprint.Lib.N44_2Fin
