import IGBlueprint.Lib.N28_3BankMean
import IGBlueprint.Lib.N28_3BankAlmostSure

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open LQGMetric SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open SupercriticalConformalCovariance.Reversal SmallGammaGeodesics.CC

namespace IGBlueprint.Lib.N28_3
open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2

/-- The arbitrary reciprocal opening bank test, transported to the full
disk. Its exact Jacobian pairing and covariance use the full disk noise,
although the observed field is restricted to the punctured disk. -/
theorem exists_arbitrary_bank_disk_tests_push {p : Seed} (U X : ℝ) (z : ℂ) (R x : ℝ)
    (hv : (PlaneTurn.before (-U) (-(U+X)) p.ρ z R x).valid) :
    let o := PlaneTurn.before (-U) (-(U+X)) p.ρ z R x
    let φ := fun n => bankTest (hCap (2*o.R)) (bumpIn o.interval) n
    ∃ ψ : ℕ → DiskTest,
      (∀ n, ψ n = confPushTest (opening_full_disk (-U) (-(U+X)) p.ρ z R x (by linarith [hv.2.1,hv.2.2.1]))
        (⟨(φ n : ℂ → ℝ),(φ n).contDiff,(φ n).hasCompactSupport,
          (φ n).tsupport_subset.trans (fun _ hw => (PlaneTurn.mem_of_points_hCap hw).1)⟩ : HTest)) ∧
      (∀ (n : ℕ) (K : DiskField), pullAdd (hCap (2*o.R)) o.f (o.correction p.q p.b) (restrictField punctured K) (φ n) =
        K (ψ n)+∫ w, o.correction p.q p.b w*φ n w) ∧
      (∀ (n : ℕ) (m : ℂ → ℝ), ∫ w, m w*ψ n w = ∫ w, m (o.f w)*φ n w) ∧
      ∃ C ≥ 0, ∀ᶠ n in atTop, greenCov (points dWin) (ψ n) (ψ n) ≤ C*((1/2 : ℝ)^n) := by
  intro o φ
  let V := hCap (2*o.R)
  have hR : 0 < o.R := hv.2.1
  have hz : 8*o.R < o.z.im := hv.2.2.1
  have hz' : 0 < z.im := by change 8*R < z.im at hz; linarith
  have hsub : punctured ≤ dWin := interior_mono diff_subset
  obtain ⟨hd,hi,hm⟩ := PlaneTurn.opening_chart (-U) (-(U+X)) p.ρ z R x hR hz
  have hc : ContinuousOn (o.correction p.q p.b) (points V) :=
    (PlaneTurn.continuousOn_correction (-U) (-(U+X)) p.ρ z R x hR hz p.q p.b).mono (fun w hw => by
      have hnorm := (PlaneTurn.mem_of_points_hCap hw).2
      exact mem_ball_zero_iff.2 (by linarith))
  obtain ⟨P,hPs,hPe,hPi,hPj⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hc
  let Φ := fun n => (⟨(φ n : ℂ → ℝ),(φ n).contDiff,(φ n).hasCompactSupport,
    (φ n).tsupport_subset.trans (fun _ hw => (PlaneTurn.mem_of_points_hCap hw).1)⟩ : HTest)
  have hbij : IsConformalBijection o.f hWin dWin := opening_full_disk (-U) (-(U+X)) p.ρ z R x hz'
  let ψ := fun n => confPushTest hbij (Φ n)
  have hψsupport (n : ℕ) : tsupport (ψ n : ℂ → ℝ) ⊆ o.f '' points V :=
    (confPush_support_image hbij (Φ n)).trans (image_mono (φ n).tsupport_subset)
  let Ψ := fun n => (⟨(ψ n : ℂ → ℝ),(ψ n).contDiff,(ψ n).hasCompactSupport,
    (hψsupport n).trans (image_subset_iff.2 hm)⟩ : Test punctured)
  have hEq (n : ℕ) : P (φ n) = Ψ n := by
    ext y
    by_cases hy : y ∈ o.f '' points V
    · obtain ⟨w,hw,rfl⟩ := hy
      have hH : w ∈ (hWin : Set ℂ) := (PlaneTurn.mem_of_points_hCap hw).1
      have hD : o.f w ∈ (dWin : Set ℂ) := hbij.2.mapsTo hH
      have hψJ : Ψ n (o.f w)*‖deriv o.f w‖^2 = φ n w := by
        change confPullFun (Function.invFunOn o.f hWin) dWin (Φ n) (o.f w)*‖deriv o.f w‖^2 = _
        rw [confPullFun_of_mem hD,hbij.2.injOn.leftInvOn_invFunOn hH]
        have hinv := inverse_deriv_mul hbij hH
        have hnorm := congrArg norm hinv
        rw [norm_mul,norm_one] at hnorm
        have he : ‖deriv (Function.invFunOn o.f hWin) (o.f w)‖^2*‖deriv o.f w‖^2 = 1 := by
          rw [← mul_pow,hnorm,one_pow]
        change ‖deriv (Function.invFunOn o.f hWin) (o.f w)‖^2*φ n w*‖deriv o.f w‖^2 = _
        rw [mul_right_comm,he,one_mul]
      exact mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2
        (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hw))) ((hPj (φ n) w hw).trans hψJ.symm)
    · change P (φ n) y = ψ n y
      rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hPs (φ n) h)),
        image_eq_zero_of_notMem_tsupport (fun h => hy (hψsupport n h))]
  have heval (n : ℕ) (K : DiskField) : restrictField punctured K (Ψ n) = K (ψ n) := by
    rw [N25_2.restrictField_eq hsub,InteractingSLE.GFF.restrictDist_apply]
    have he : InteractingSLE.GFF.testIncl punctured dWin (Ψ n) = ψ n := by
      ext y
      exact congrFun (InteractingSLE.GFF.coe_testIncl hsub (Ψ n)) y
    rw [he]
  refine ⟨ψ,fun _ => rfl,fun n K => ?_,fun n m => ?_,?_⟩
  · rw [hPe (restrictField punctured K) (φ n),hEq,heval]
  · have hI := hPi m (φ n)
    rw [hEq] at hI
    exact hI
  · obtain ⟨C,hC,hV⟩ := bank_variance_geometric hv
    refine ⟨C,hC,?_⟩
    filter_upwards [hV] with n hn
    change QuantumZipper.zeroGFFTestCov dWin (confPushTest hbij (Φ n)) (confPushTest hbij (Φ n)) ≤ _
    rw [zeroGFFTestCov_conformal hbij]
    exact hn

/-- The arbitrary reciprocal opening bank test, transported to the full
disk. Its exact Jacobian pairing and covariance use the full disk noise,
although the observed field is restricted to the punctured disk. -/
theorem exists_arbitrary_bank_disk_tests {p : Seed} (U X : ℝ) (z : ℂ) (R x : ℝ)
    (hv : (PlaneTurn.before (-U) (-(U+X)) p.ρ z R x).valid) :
    let o := PlaneTurn.before (-U) (-(U+X)) p.ρ z R x
    let φ := fun n => bankTest (hCap (2*o.R)) (bumpIn o.interval) n
    ∃ ψ : ℕ → DiskTest,
      (∀ (n : ℕ) (K : DiskField), pullAdd (hCap (2*o.R)) o.f (o.correction p.q p.b) (restrictField punctured K) (φ n) =
        K (ψ n)+∫ w, o.correction p.q p.b w*φ n w) ∧
      (∀ (n : ℕ) (m : ℂ → ℝ), ∫ w, m w*ψ n w = ∫ w, m (o.f w)*φ n w) ∧
      ∃ C ≥ 0, ∀ᶠ n in atTop, greenCov (points dWin) (ψ n) (ψ n) ≤ C*((1/2 : ℝ)^n) := by
  obtain ⟨ψ,-,hp,hI,hvar⟩ := exists_arbitrary_bank_disk_tests_push U X z R x hv
  exact ⟨ψ,hp,hI,hvar⟩

/-- For the same full disk test the deterministic bank mean and a vanishing
centered reading give the actual anchored bank limit. -/
theorem arbitrary_disk_reads_of_centered_limit {p : Seed} (hp : p.good) (U X : ℝ) (hX : X ∈ Icc 0 fullTurn)
    (z : ℂ) (R x : ℝ)
    (hv : (PlaneTurn.before (-U) (-(U+X)) p.ρ z R x).valid)
    (hu : (PlaneTurn.before (-U) (-(U+X)) p.ρ z R x).unforced)
    (K : DiskField) (ψ : ℕ → DiskTest)
    (hψ : let o := PlaneTurn.before (-U) (-(U+X)) p.ρ z R x
      let φ := fun n => bankTest (hCap (2*o.R)) (bumpIn o.interval) n
      ∀ n, pullAdd (hCap (2*o.R)) o.f (o.correction p.q p.b) (restrictField punctured K) (φ n) =
        K (ψ n)+∫ w, o.correction p.q p.b w*φ n w)
    (hI : let o := PlaneTurn.before (-U) (-(U+X)) p.ρ z R x
      let φ := fun n => bankTest (hCap (2*o.R)) (bumpIn o.interval) n
      ∀ n (m : ℂ → ℝ), ∫ w, m w*ψ n w = ∫ w, m (o.f w)*φ n w)
    (hw : Tendsto (fun n => K (ψ n)-∫ w, (CircleWord.reciprocal (-U) (-(U+X)) p.ρ).harmonic p.q p.C w*ψ n w)
      atTop (𝓝 0)) :
    let o := PlaneTurn.before (-U) (-(U+X)) p.ρ z R x
    o.reads p.q (pullAdd (hCap (2*o.R)) o.f (o.correction p.q p.b) (restrictField punctured K)) := by
  intro o
  let φ := fun n => bankTest (hCap (2*o.R)) (bumpIn o.interval) n
  let m := o.a.harmonic p.q p.C
  let b := o.word.heights p.q o.x
  have hmean := arbitrary_opening_bank_mean hp U X hX z R x hv hu
  have hlimit : Tendsto (fun n => (K (ψ n)-∫ w, m w*ψ n w) +
    ∫ w, (m (o.f w)+o.correction p.q p.b w-b)*φ n w) atTop (𝓝 0) := by
    simpa only [add_zero] using hw.add hmean
  have hmass := BankTest.eventually_mass_bankTest hv
  change Tendsto (fun n => pullAdd (hCap (2*o.R)) o.f (o.correction p.q p.b) (restrictField punctured (K)) (φ n)) atTop (𝓝 b)
  have hl := hlimit.add_const b
  rw [zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [hmass] with n hn
  have hR : 0 < o.R := hv.2.1
  have hz : 8*o.R < o.z.im := hv.2.2.1
  obtain ⟨hd,hi,hm⟩ := PlaneTurn.opening_chart (-U) (-(U+X)) p.ρ z R x hR hz
  have hmc : ContinuousOn m (points punctured) := by
    rw [PlaneTurn.points_punctured]
    exact (IGBlueprint.Lib.N21_3.harmonicOnNhd_harmonic _ _ _).continuousOn.mono diff_subset
  have hMean : ContinuousOn (m ∘ o.f) (points (hCap (2*o.R))) := hmc.comp hd.continuousOn hm
  have hCorr : ContinuousOn (o.correction p.q p.b) (points (hCap (2*o.R))) :=
    (PlaneTurn.continuousOn_correction (-U) (-(U+X)) p.ρ z R x hR hz p.q p.b).mono (fun w hw =>
      mem_ball_zero_iff.2 (by linarith [(PlaneTurn.mem_of_points_hCap hw).2,hR]))
  have hiM : Integrable (fun w => m (o.f w)*φ n w) := N4_6FieldCompose.integrable_mul_test hMean (φ n)
  have hiC := N4_6FieldCompose.integrable_mul_test hCorr (φ n)
  have hib := N4_6FieldCompose.integrable_mul_test (continuousOn_const (c := b)) (φ n)
  have hEq : (fun w => (m (o.f w)+o.correction p.q p.b w-b)*φ n w) =
      fun w => (m (o.f w)*φ n w+o.correction p.q p.b w*φ n w)-b*φ n w := funext fun _ => by ring
  change (K (ψ n)-(∫ w, m w*ψ n w))+
    (∫ w, (m (o.f w)+o.correction p.q p.b w-b)*φ n w)+b = _
  have hI₁ : (∫ w, (m (o.f w)*φ n w+o.correction p.q p.b w*φ n w)-b*φ n w) =
      (∫ w, m (o.f w)*φ n w+o.correction p.q p.b w*φ n w)-(∫ w, b*φ n w) :=
    integral_sub (hiM.add hiC) hib
  have hI₂ : (∫ w, m (o.f w)*φ n w+o.correction p.q p.b w*φ n w) =
      (∫ w, m (o.f w)*φ n w)+(∫ w, o.correction p.q p.b w*φ n w) := integral_add hiM hiC
  rw [hEq,hI₁,hI₂,integral_const_mul,
    show (∫ w, φ n w) = 1 from hn,mul_one,hI n m,hψ n]
  ring


/-- The absolute disk sample has the calibrated bank reading at each fixed
valid unforced opening. The event of full measure may depend on the opening. -/
theorem ae_arbitrary_opening_disk_reads {p : Seed} (hp : p.good) (U X : ℝ) (hX : X ∈ Icc 0 fullTurn)
    (z : ℂ) (R x : ℝ)
    (hv : (PlaneTurn.before (-U) (-(U+X)) p.ρ z R x).valid)
    (hu : (PlaneTurn.before (-U) (-(U+X)) p.ρ z R x).unforced)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → DiskField}
    (hg : GFF P g ((CircleWord.reciprocal (-U) (-(U+X)) p.ρ).harmonic p.q p.C)) :
    let o := PlaneTurn.before (-U) (-(U+X)) p.ρ z R x
    ∀ᵐ ω ∂P, o.reads p.q (pullAdd (hCap (2*o.R)) o.f (o.correction p.q p.b) (restrictField punctured (g ω))) := by
  intro o
  obtain ⟨ψ,hψ,hI,C,hC,hV⟩ := exists_arbitrary_bank_disk_tests U X z R x hv
  have hnoise := ae_centered_gff_geometric hg ψ C hC hV
  filter_upwards [hnoise] with ω hw
  exact arbitrary_disk_reads_of_centered_limit hp U X hX z R x hv hu (g ω) ψ (fun n => hψ n (g ω)) hI hw

end IGBlueprint.Lib.N28_3
