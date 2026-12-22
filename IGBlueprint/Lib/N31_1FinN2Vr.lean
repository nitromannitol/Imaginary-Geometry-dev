import IGBlueprint.Lib.N31_1FinN2Gd
import IGBlueprint.Lib.N31_1FinN2Cm
import SupercriticalConformalCovariance.ZBConformal.Covariance

/-!
# Node 31.1, piece N2: variances at a point

`bmp Λ x` is the radial test of mass one at the point `x` of the half disc of radius `4`, with radius `Im x / 2`, as a
test on the half disc of radius `Λ`. Its variance in the half-plane (`cov_half`), or in the unit disc after the push by
`v ↦ exp (i (ρ + η v))` (`cov_disc`), exceeds the one in the half disc by at most `120 (Im x)² / Λ²`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Metric Classical
open scoped Real ENNReal

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint QuantumZipper QuantumZipper.K3 LQGMetric SupercriticalConformalCovariance

theorem ball_sub {Λ : ℝ} {x : ℂ} (hΛ : 16 ≤ Λ) (hx : x ∈ halfDisk 4) :
    closedBall x (x.im / 2) ⊆ halfDisk Λ := fun v hv => by
  obtain ⟨h0, h4⟩ := mem_hd.1 hx
  obtain ⟨h1, -, h2⟩ := near h4 hv
  exact mem_hd.2 ⟨by linarith, by linarith⟩

/-- The radial test of mass one at `x`. -/
def bmp (Λ : ℝ) (x : ℂ) : Test (hCap Λ) :=
  if h : 16 ≤ Λ ∧ x ∈ halfDisk 4 then
    ⟨HarmLoc.unitBump (x.im / 2) (by have := (mem_hd.1 h.2).1; linarith) x, TestFunction.contDiff _,
      TestFunction.hasCompactSupport _, by
        refine (HarmLoc.tsupport_unitBump _ _ x).trans ?_
        rw [hcap_coe]
        exact ball_sub h.1 h.2⟩
  else 0

variable {Λ : ℝ} {x : ℂ}

theorem bmp_apply (hΛ : 16 ≤ Λ) (hx : x ∈ halfDisk 4) (y : ℂ) :
    bmp Λ x y = (∫ y, GM.radProf (x.im / 2) y)⁻¹ * GM.radProf (x.im / 2) (y - x) := by
  unfold bmp
  rw [dite_eq_left ⟨hΛ, hx⟩]
  rfl

theorem bmp_nonneg (hΛ : 16 ≤ Λ) (hx : x ∈ halfDisk 4) (y : ℂ) : 0 ≤ bmp Λ x y := by
  rw [bmp_apply hΛ hx]
  exact mul_nonneg (inv_nonneg.2 (integral_nonneg fun _ => GM.radProf_nonneg _ _)) (GM.radProf_nonneg _ _)

theorem bmp_zero (hΛ : 16 ≤ Λ) (hx : x ∈ halfDisk 4) {y : ℂ} (hy : y ∉ closedBall x (x.im / 2)) :
    bmp Λ x y = 0 := by
  have := (mem_hd.1 hx).1
  rw [mem_closedBall, dist_eq_norm, not_le] at hy
  rw [bmp_apply hΛ hx, GM.radProf_eq_zero (by linarith) hy.le, mul_zero]

theorem bmp_mean (hΛ : 16 ≤ Λ) (hx : x ∈ halfDisk 4) {g : ℂ → ℝ} (hg : Harmonic (halfDisk Λ) g) :
    ∫ y, g y * bmp Λ x y = g x := by
  have h0 : 0 < x.im / 2 := by have := (mem_hd.1 hx).1; linarith
  have := HarmLoc.integral_mul_unitBump (isOpen_hd Λ) hg h0 (ball_sub hΛ hx)
  simp only [bmp_apply hΛ hx]
  exact this

theorem bmp_int (hΛ : 16 ≤ Λ) (hx : x ∈ halfDisk 4) : ∫ y, bmp Λ x y = 1 := by
  have h0 : 0 < x.im / 2 := by have := (mem_hd.1 hx).1; linarith
  simp only [bmp_apply hΛ hx]
  exact HarmLoc.integral_unitBump _ h0 x

/-- Comparison of a kernel with the Green function of the half disc. -/
theorem cov_gap (hΛ : 16 ≤ Λ) (hx : x ∈ halfDisk 4) {F : ℂ × ℂ → ℝ} {c : ℝ}
    (hi : Integrable (fun p : ℂ × ℂ => bmp Λ x p.1 * bmp Λ x p.2 * F p) ((volume : Measure ℂ).prod volume))
    (hF : ∀ v ∈ closedBall x (x.im / 2), ∀ w ∈ closedBall x (x.im / 2), v ≠ w →
      F (v, w) - greenH (jk Λ v) (jk Λ w) ≤ c) :
    (∫ p, bmp Λ x p.1 * bmp Λ x p.2 * F p ∂((volume : Measure ℂ).prod volume)) -
      zeroGFFTestCov (halfDisk Λ) (bmp Λ x) (bmp Λ x) ≤ c := by
  have hsub : ((hCap Λ : Window) : Set ℂ) ⊆ QuantumZipper.H := by rw [hcap_coe]; exact inter_subset_left
  have hj : IsConformalOnto (jk Λ) ((hCap Λ : Window) : Set ℂ) QuantumZipper.H := by
    rw [hcap_coe]; exact jk_conformal (by linarith)
  have e := zeroGFFTestCov_eq_green hsub hj (bmp Λ x) (bmp Λ x)
  have i := TV.integrable_green_test_prod hsub hj (bmp Λ x) (bmp Λ x)
  rw [hcap_coe] at e
  have hc : Integrable (fun p : ℂ × ℂ => bmp Λ x p.1 * bmp Λ x p.2 * c) ((volume : Measure ℂ).prod volume) :=
    (((bmp Λ x).continuous.integrable_of_hasCompactSupport (bmp Λ x).hasCompactSupport).mul_prod
      ((bmp Λ x).continuous.integrable_of_hasCompactSupport (bmp Λ x).hasCompactSupport)).mul_const c
  have h1 : ∫ p, bmp Λ x p.1 * bmp Λ x p.2 * c ∂((volume : Measure ℂ).prod volume) = c := by
    rw [integral_mul_const, integral_prod_mul (fun y => bmp Λ x y) (fun y => bmp Λ x y), bmp_int hΛ hx]
    ring
  rw [e, ← integral_sub hi i]
  conv_rhs => rw [← h1]
  refine integral_mono_ae (hi.sub i) hc ?_
  filter_upwards [LQGMetric.ae_ne_diag] with p hp
  by_cases h1 : p.1 ∈ closedBall x (x.im / 2)
  · by_cases h2 : p.2 ∈ closedBall x (x.im / 2)
    · have := mul_le_mul_of_nonneg_left (hF p.1 h1 p.2 h2 hp)
        (mul_nonneg (bmp_nonneg hΛ hx p.1) (bmp_nonneg hΛ hx p.2))
      linarith [mul_sub (bmp Λ x p.1 * bmp Λ x p.2) (F p) (greenH (jk Λ p.1) (jk Λ p.2))]
    · simp [bmp_zero hΛ hx h2]
  · simp [bmp_zero hΛ hx h1]

theorem cov_half (hΛ : 16 ≤ Λ) (hx : x ∈ halfDisk 4) :
    zeroGFFTestCov QuantumZipper.H (bmp Λ x) (bmp Λ x) -
      zeroGFFTestCov (halfDisk Λ) (bmp Λ x) (bmp Λ x) ≤ 120 * (x.im / Λ) ^ 2 := by
  obtain ⟨h0, h4⟩ := mem_hd.1 hx
  have hid : IsConformalOnto (fun z : ℂ => z) ((hWin : Window) : Set ℂ) QuantumZipper.H :=
    ⟨hWin.isOpen, differentiableOn_id, fun _ _ _ _ h => h, image_id _, fun z _ => by simp⟩
  have hle : hCap Λ ≤ hWin := fun z hz => (mem_hcap.1 hz).1
  set φ : Test hWin := InteractingSLE.GFF.testIncl (hCap Λ) hWin (bmp Λ x) with hφ
  have hφe : (φ : ℂ → ℝ) = bmp Λ x := InteractingSLE.GFF.coe_testIncl hle _
  have e := zeroGFFTestCov_eq_green (V := hWin) (subset_refl _) hid φ φ
  have i := TV.integrable_green_test_prod (V := hWin) (subset_refl _) hid φ φ
  rw [hφe] at e i
  have := cov_gap (F := fun p => greenH p.1 p.2) hΛ hx i fun v hv w hw hvw => ker_half hΛ h0 h4 hv hw hvw
  rw [← e] at this
  exact this

/-! ### The push into the disc -/

/-- A nonnegative test and its push define measures which are mapped to each other. -/
theorem push_meas {U V : Window} {f : ℂ → ℂ} (hF : IsConformalBijection f V U) (φ : Test V) :
    AEMeasurable f (testMeasPos φ) ∧ (testMeasPos φ).map f = testMeasPos (confPushTest hF φ) := by
  have hμ : IsFiniteMeasure (testMeasPos φ) :=
    (K3.isGoodMeas_withDensity φ.continuous φ.hasCompactSupport).1
  have hμ' : IsFiniteMeasure (testMeasPos (confPushTest hF φ)) :=
    (K3.isGoodMeas_withDensity (confPushTest hF φ).continuous (confPushTest hF φ).hasCompactSupport).1
  have hcarry : (testMeasPos φ) (V : Set ℂ)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 φ.tsupport_subset) (testMeasPos_compl_tsupport φ)
  have hres : (testMeasPos φ).restrict V = testMeasPos φ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.2 (by simpa [compl_def] using hcarry))
  refine ⟨by rw [← hres]; exact ContinuousOn.aemeasurable hF.1.continuousOn V.isOpen.measurableSet, ?_⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  have h := ZBConformal.integral_pos_transport_measure hF φ g g.continuous
  rw [hres] at h
  exact h.symm

theorem prod_dens {φ : ℂ → ℝ} (hφ : Continuous φ) (h0 : ∀ y, 0 ≤ φ y) :
    (testMeasPos φ).prod (testMeasPos φ) =
      ((volume : Measure ℂ).prod volume).withDensity fun p => ENNReal.ofReal (φ p.1 * φ p.2) := by
  unfold testMeasPos
  rw [prod_withDensity (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  rw [ENNReal.ofReal_mul (h0 _)]

theorem dens_iff {φ : ℂ → ℝ} (hφ : Continuous φ) (h0 : ∀ y, 0 ≤ φ y) (F : ℂ × ℂ → ℝ) :
    (Integrable F ((testMeasPos φ).prod (testMeasPos φ)) ↔
      Integrable (fun p : ℂ × ℂ => φ p.1 * φ p.2 * F p) ((volume : Measure ℂ).prod volume)) ∧
    ∫ p, F p ∂((testMeasPos φ).prod (testMeasPos φ)) =
      ∫ p, φ p.1 * φ p.2 * F p ∂((volume : Measure ℂ).prod volume) := by
  have hm : Measurable fun p : ℂ × ℂ => ENNReal.ofReal (φ p.1 * φ p.2) := by fun_prop
  have hlt : ∀ᵐ p ∂((volume : Measure ℂ).prod volume), ENNReal.ofReal (φ p.1 * φ p.2) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have e : ∀ p : ℂ × ℂ, (ENNReal.ofReal (φ p.1 * φ p.2)).toReal • F p = φ p.1 * φ p.2 * F p := fun p => by
    rw [ENNReal.toReal_ofReal (mul_nonneg (h0 _) (h0 _)), smul_eq_mul]
  rw [prod_dens hφ h0]
  constructor
  · rw [integrable_withDensity_iff_integrable_smul' hm hlt]
    simp only [e]
  · rw [integral_withDensity_eq_integral_toReal_smul hm hlt]
    simp only [e]

theorem measurable_discG : Measurable fun p : ℂ × ℂ => discG 0 1 p.1 p.2 := by
  unfold discG
  fun_prop

theorem cov_disc (hΛ : 16 ≤ Λ) (hx : x ∈ halfDisk 4) {ρ η : ℝ} (hη : 0 < η) (hηΛ : Λ * η ≤ 1) {U : Window}
    (hF : IsConformalBijection (ex ρ η) (hCap Λ) U) (hU : (U : Set ℂ) ⊆ ball 0 1) :
    zeroGFFTestCov (ball (0 : ℂ) 1) (confPushTest hF (bmp Λ x)) (confPushTest hF (bmp Λ x)) -
      zeroGFFTestCov (halfDisk Λ) (bmp Λ x) (bmp Λ x) ≤ 120 * (x.im / Λ) ^ 2 := by
  obtain ⟨h0, h4⟩ := mem_hd.1 hx
  set φ := bmp Λ x with hφ
  set ψ := confPushTest hF φ with hψ
  have hφ0 : ∀ y, 0 ≤ φ y := bmp_nonneg hΛ hx
  have hψ0 : ∀ y, 0 ≤ ψ y := by
    intro y
    show 0 ≤ (U : Set ℂ).indicator (fun y => ‖deriv (Function.invFunOn (ex ρ η) (hCap Λ)) y‖ ^ 2 *
      φ (Function.invFunOn (ex ρ η) (hCap Λ) y)) y
    refine indicator_nonneg (fun z _ => mul_nonneg (by positivity) (hφ0 _)) y
  let ψ' : TestOn ⟨ball (0 : ℂ) 1, isOpen_ball⟩ := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hU⟩
  have e := TV.zeroGFFTestCov_disk_eq_discG one_pos ψ' ψ'
  have i := TV.integrable_discG_test_mul one_pos ψ' ψ'
  change zeroGFFTestCov (ball (0 : ℂ) 1) ψ ψ = ∫ p : ℂ × ℂ, ψ p.1 * ψ p.2 * discG 0 1 p.1 p.2 ∂_ at e
  change Integrable (fun p : ℂ × ℂ => ψ p.1 * ψ p.2 * discG 0 1 p.1 p.2) _ at i
  obtain ⟨d1, d2⟩ := dens_iff ψ.continuous hψ0 fun p => discG 0 1 p.1 p.2
  obtain ⟨hfm, hmap⟩ := push_meas hF φ
  have hμ : IsFiniteMeasure (testMeasPos φ) :=
    (K3.isGoodMeas_withDensity φ.continuous φ.hasCompactSupport).1
  have hexm : Measurable (ex ρ η) := by unfold ex; fun_prop
  have hpm : ((testMeasPos φ).prod (testMeasPos φ)).map (Prod.map (ex ρ η) (ex ρ η)) =
      (testMeasPos ψ).prod (testMeasPos ψ) := by
    rw [← hmap]
    exact (Measure.map_prod_map _ _ hexm hexm).symm
  have hae : AEMeasurable (Prod.map (ex ρ η) (ex ρ η)) ((testMeasPos φ).prod (testMeasPos φ)) :=
    (hexm.prodMap hexm).aemeasurable
  have i2 := d1.2 i
  rw [← hpm, integrable_map_measure measurable_discG.aestronglyMeasurable hae] at i2
  rw [← hpm, integral_map hae measurable_discG.aestronglyMeasurable] at d2
  obtain ⟨c1, c2⟩ := dens_iff φ.continuous hφ0 ((fun p => discG 0 1 p.1 p.2) ∘ Prod.map (ex ρ η) (ex ρ η))
  have h := cov_gap hΛ hx (c1.1 i2) fun v hv w hw hvw => ker_disc (ρ := ρ) hΛ hη hηΛ h0 h4 hv hw hvw
  have c3 : ∫ p, ((fun p : ℂ × ℂ => discG 0 1 p.1 p.2) ∘ Prod.map (ex ρ η) (ex ρ η)) p
      ∂((testMeasPos φ).prod (testMeasPos φ)) =
      ∫ p, discG 0 1 (Prod.map (ex ρ η) (ex ρ η) p).1 (Prod.map (ex ρ η) (ex ρ η) p).2
        ∂((testMeasPos φ).prod (testMeasPos φ)) := rfl
  rw [← c2, c3, d2, ← e] at h
  exact h

end IGBlueprint.Lib.N31_1Fin
