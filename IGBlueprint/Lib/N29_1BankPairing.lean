import IGBlueprint.Lib.N29_1BankPush

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open SupercriticalConformalCovariance SupercriticalConformalCovariance.Reversal
open SmallGammaGeodesics.CC

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2

/-- The precise test and correction used by a finite opening give the following
pairing in the regular punctured disk field. The same test also has the full
area-substitution identity. -/
theorem bankPush_pairing (w v ρ q b : ℝ) (a : OpeningCode) (n : ℕ) :
    let o := PlaneTurn.before w v ρ (target a) (radius a) (anchor a)
    let φ := bankTest (hCap (2*radius a)) (bumpIn (unmarkedAnchorInterval (radius a) (anchor a))) n
    let ψ := puncturedBankTest w v ρ a n
    (∀ K : Fld punctured, pullAdd (hCap (2*radius a)) o.f (o.correction q b) K φ = K ψ + ∫ z, o.correction q b z*φ z) ∧
      (∀ m : ℂ → ℝ, ∫ z, m z*ψ z = ∫ u, m (o.f u)*φ u) ∧ mass ψ = mass φ := by
  intro o φ ψ
  let V := hCap (2*radius a)
  have hR := (opening_parameters a).1
  have hz := (opening_parameters a).2.1
  obtain ⟨hd,hi,hm⟩ := PlaneTurn.opening_chart w v ρ (target a) (radius a) (anchor a) hR hz
  have hc : ContinuousOn (o.correction q b) (points V) :=
    (PlaneTurn.continuousOn_correction w v ρ (target a) (radius a) (anchor a) hR hz q b).mono (fun z hz => by
      have hnorm := (PlaneTurn.mem_of_points_hCap hz).2
      exact mem_ball_zero_iff.2 (by linarith))
  obtain ⟨P,hPs,hPe,hPi,hPj⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hc
  have hbij : IsConformalBijection o.f hWin dWin := opening_full_disk w v ρ (target a) (radius a) (anchor a) (by linarith)
  have hψJ (z : ℂ) (hz : z ∈ points V) : ψ (o.f z)*‖deriv o.f z‖^2 = φ z := by
    have hH : z ∈ (hWin : Set ℂ) := (PlaneTurn.mem_of_points_hCap hz).1
    have hD : o.f z ∈ (dWin : Set ℂ) := hbij.2.mapsTo hH
    change confPullFun (Function.invFunOn o.f hWin) dWin (halfBankTest a n) (o.f z)*‖deriv o.f z‖^2 = _
    rw [confPullFun_of_mem hD,hbij.2.injOn.leftInvOn_invFunOn hH]
    have hinv := inverse_deriv_mul hbij hH
    have hnorm := congrArg norm hinv
    rw [norm_mul,norm_one] at hnorm
    have he : ‖deriv (Function.invFunOn o.f hWin) (o.f z)‖^2*‖deriv o.f z‖^2 = 1 := by rw [← mul_pow,hnorm,one_pow]
    change ‖deriv (Function.invFunOn o.f hWin) (o.f z)‖^2*φ z*‖deriv o.f z‖^2 = _
    rw [mul_right_comm,he,one_mul]
  have hEq : P φ = ψ := by
    ext y
    by_cases hy : y ∈ o.f '' points V
    · obtain ⟨z,hz,rfl⟩ := hy
      exact mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2
        (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz))) ((hPj φ z hz).trans (hψJ z hz).symm)
    · have hψs : tsupport (ψ : ℂ → ℝ) ⊆ o.f '' points V :=
        (diskBankTest_support w v ρ a n).trans (image_mono φ.tsupport_subset)
      rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hPs φ h)),
        image_eq_zero_of_notMem_tsupport (fun h => hy (hψs h))]
  have hI (m : ℂ → ℝ) := (hPi m φ : (∫ z, m z*P φ z) = _)
  refine ⟨fun K => by rw [hPe K φ,hEq],fun m => by rw [← hEq]; exact hI m,?_⟩
  rw [← hEq]
  simpa only [mass,one_mul] using hI (fun _ => 1)

end IGBlueprint.Lib.N29_1
