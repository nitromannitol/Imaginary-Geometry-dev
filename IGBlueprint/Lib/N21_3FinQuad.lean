import IGBlueprint.Lib.N21_3FinFarVar
import IGBlueprint.Lib.N21_3Global
import IGBlueprint.Lib.N21_3CenterBr
import IGBlueprint.Lib.N21_1DiskCovPositive
import IGBlueprint.Lib.N21_1DiskCovLinear

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

/-! # Node 21.3: the Green covariance outside the trace on tests which may meet the trace

For tests supported away from `0` the covariance `gq e t f` of the complement of the trace at any
time is a quadratic form (`gq_quad`), by the disk chart at an early time. A test of mass one near
infinity (`exists_center`) reads the centre of the mean. -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_2Fin
  IGBlueprint.Lib.N21_1Pair

/-- The Green covariance of a test on the complement of the trace. -/
def gq (e : PlaneRay) (t : ℝ) (f : ℂ → ℝ) : ℝ := greenCov (e.outside t) f f

/-- The polarised form. -/
def hq (e : PlaneRay) (t : ℝ) (f g : ℂ → ℝ) : ℝ := (gq e t (f + g) - gq e t (f - g)) / 4

section Window

variable {e : PlaneRay} (he : e.generated) {W : Window} {s t : ℝ} (hW : points W ⊆ e.exterior s)
  (hst : s ≤ t)
include he hW hst

/-- One disk chart for all tests of the window. -/
theorem gq_push {φ : Test W} {ψ : Test dWin} (hp : IsPush (e.jCoord s) W φ ψ) :
    gq e t φ = greenCov ((e.inward s).residual (t - s).toNNReal) ψ ψ := by
  have h := green_step he s (t - s).toNNReal hW hp
  rwa [Real.coe_toNNReal _ (sub_nonneg.2 hst), add_sub_cancel] at h

omit hst hW in
theorem residual_open (u : ℝ≥0) : IsOpen ((e.inward s).residual u) := by
  have hv := inward_valid he s
  have hc : ContinuousOn (e.inward s).tip (Icc 0 u) := hv.1.mono fun v _ => ENNReal.coe_lt_top
  exact Metric.isOpen_ball.sdiff (isCompact_Icc.image_of_continuousOn hc).isClosed

theorem gq_quad (φ ψ : Test W) (a b : ℝ) :
    gq e t (a • (φ : ℂ → ℝ) + b • (ψ : ℂ → ℝ)) =
      a ^ 2 * gq e t φ + 2 * a * b * hq e t φ ψ + b ^ 2 * gq e t ψ := by
  obtain ⟨φ', hφ, -⟩ := exists_push (U := dWin) (jd he hW) (ji he hW) (jm he hW) φ
  obtain ⟨ψ', hψ, -⟩ := exists_push (U := dWin) (jd he hW) (ji he hW) (jm he hW) ψ
  have hlin : ∀ c d : ℝ, IsPush (e.jCoord s) W ⇑(c • φ + d • ψ) ⇑(c • φ' + d • ψ') := fun c d =>
    ⟨fun y hy => by
      show c * φ' y + d * ψ' y = 0
      rw [hφ.off y hy, hψ.off y hy]; ring, fun z hz => by
      show (c * φ' _ + d * ψ' _) * _ = c * φ z + d * ψ z
      rw [← hφ.val z hz, ← hψ.val z hz]; ring⟩
  set O := (e.inward s).residual (t - s).toNNReal with hO
  have hOo : IsOpen O := residual_open he _
  have hOD : O ⊆ D := sdiff_subset
  have hG : ∀ c d : ℝ, gq e t (c • (φ : ℂ → ℝ) + d • (ψ : ℂ → ℝ)) =
      c ^ 2 * greenCov O φ' φ' + 2 * c * d * greenCov O φ' ψ' + d ^ 2 * greenCov O ψ' ψ' :=
    fun c d => by
      have h := gq_push he hW hst (hlin c d)
      refine h.trans ?_
      rw [disk_greenCov_add_left hOo hOD, disk_greenCov_add_right hOo hOD,
        disk_greenCov_add_right hOo hOD, disk_greenCov_smul_left hOo hOD,
        disk_greenCov_smul_left hOo hOD, disk_greenCov_smul_left hOo hOD,
        disk_greenCov_smul_left hOo hOD, disk_greenCov_smul_right hOo hOD,
        disk_greenCov_smul_right hOo hOD, disk_greenCov_smul_right hOo hOD,
        disk_greenCov_smul_right hOo hOD, disk_greenCov_comm hOo hOD ψ' φ']
      ring
  have h1 := gq_push he hW hst hφ
  have h2 := gq_push he hW hst hψ
  have h3 := hG 1 1
  have h4 := hG 1 (-1)
  rw [show (1 : ℝ) • (φ : ℂ → ℝ) + (1 : ℝ) • (ψ : ℂ → ℝ) = φ + ψ by simp] at h3
  rw [show (1 : ℝ) • (φ : ℂ → ℝ) + (-1 : ℝ) • (ψ : ℂ → ℝ) = φ - ψ by
    simp [sub_eq_add_neg]] at h4
  have h5 : hq e t φ ψ = greenCov O φ' ψ' := by
    unfold hq; rw [h3, h4]; ring
  rw [hG a b, h1, h2, h5]

theorem gq_nonneg (φ : Test W) : 0 ≤ gq e t φ := by
  obtain ⟨φ', hφ, -⟩ := exists_push (U := dWin) (jd he hW) (ji he hW) (jm he hW) φ
  rw [gq_push he hW hst hφ]
  exact disk_greenCov_self_nonneg (residual_open he _) sdiff_subset φ'

theorem abs_hq_le (φ ψ : Test W) : |hq e t φ ψ| ≤ (gq e t φ + gq e t ψ) / 2 := by
  have h1 := gq_quad he hW hst φ ψ 1 1
  have h2 := gq_quad he hW hst φ ψ 1 (-1)
  have e1 : (1 : ℝ) • (φ : ℂ → ℝ) + (1 : ℝ) • (ψ : ℂ → ℝ) = ⇑(φ + ψ) := by simp
  have e2 : (1 : ℝ) • (φ : ℂ → ℝ) + (-1 : ℝ) • (ψ : ℂ → ℝ) = ⇑(φ - ψ) := by
    simp [sub_eq_add_neg]
  have h3 := gq_nonneg he hW hst (φ + ψ)
  have h4 := gq_nonneg he hW hst (φ - ψ)
  rw [e1] at h1
  rw [e2] at h2
  rw [abs_le]; constructor <;> linarith

end Window

/-- The window `{ρ < |z|}`. -/
def outWin (ρ : ℝ) : Window := ⟨{z | ρ < ‖z‖}, isOpen_lt continuous_const continuous_norm⟩

theorem outWin_subset {e : PlaneRay} (he : e.generated) {ρ s : ℝ} (hs : 4 * Real.exp s ≤ ρ) :
    points (outWin ρ) ⊆ e.exterior s := fun _ hz => norm_exterior he (hs.trans_lt hz)

/-- An early time, before `t`, at which the hull lies in `{|z| ≤ ρ}`. -/
def early (ρ t : ℝ) : ℝ := min t (Real.log (ρ / 4))

theorem early_le (ρ t : ℝ) : early ρ t ≤ t := min_le_left _ _

theorem early_exp {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) : 4 * Real.exp (early ρ t) ≤ ρ := by
  have h : Real.exp (early ρ t) ≤ ρ / 4 := by
    rw [← Real.exp_log (show 0 < ρ / 4 by positivity)]
    exact Real.exp_le_exp.2 (min_le_right _ _)
  linarith

/-- A test which vanishes near the disk `{|z| ≤ ρ}`. -/
def OffZero (ρ : ℝ) (f : ℂ → ℝ) : Prop := ∀ z ∈ tsupport f, ρ < ‖z‖

section Plane

variable {e : PlaneRay} (he : e.generated) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) {φ ψ : PlaneTest}
  (hφ : OffZero ρ φ) (hψ : OffZero ρ ψ)
include he hρ hφ

theorem gq_quad' (hψ : OffZero ρ ψ) (a b : ℝ) : gq e t ⇑(a • φ + b • ψ) =
    a ^ 2 * gq e t φ + 2 * a * b * hq e t φ ψ + b ^ 2 * gq e t ψ := by
  obtain ⟨φ', hφ'⟩ := exists_test_window (W := outWin ρ) φ hφ
  obtain ⟨ψ', hψ'⟩ := exists_test_window (W := outWin ρ) ψ hψ
  have h := gq_quad he (outWin_subset he (early_exp hρ t)) (early_le ρ t) φ' ψ' a b
  rw [hφ', hψ'] at h
  exact h

theorem gq_nonneg' : 0 ≤ gq e t φ := by
  obtain ⟨φ', hφ'⟩ := exists_test_window (W := outWin ρ) φ hφ
  have h := gq_nonneg he (outWin_subset he (early_exp hρ t)) (early_le ρ t) φ'
  rwa [hφ'] at h

theorem abs_hq_le' (hψ : OffZero ρ ψ) : |hq e t φ ψ| ≤ (gq e t φ + gq e t ψ) / 2 := by
  obtain ⟨φ', hφ'⟩ := exists_test_window (W := outWin ρ) φ hφ
  obtain ⟨ψ', hψ'⟩ := exists_test_window (W := outWin ρ) ψ hψ
  have h := abs_hq_le he (outWin_subset he (early_exp hρ t)) (early_le ρ t) φ' ψ'
  rwa [hφ', hψ'] at h

end Plane

/-- A test of mass one which reads the centre of the mean at all times up to `T`. -/
structure IsCenter (p : Seed) (T : ℝ) (ψ : PlaneTest) : Prop where
  mass_one : mass ψ = 1
  off : OffZero (160 * Real.exp T) ψ
  mean : ∀ e : PlaneRay, e.admissible → ∀ u ≤ T, ∀ (M : PlaneField) (n : ℤ),
    Represents M (e.outside u) (fun z => e.mean p u z + n * p.r) →
      M ψ = centerValue e p u + n * p.r
  var : ∀ e : PlaneRay, e.admissible → ∀ s t, s ≤ t → t ≤ T → gq e t ψ = gq e s ψ - (t - s)

theorem exists_center (p : Seed) (T : ℝ) : ∃ ψ : PlaneTest, IsCenter p T ψ := by
  obtain ⟨ψ, δ, hψ0, hψ1, hδ0, hδ, hsupp, hrad⟩ := exists_annulus_test (T + 6)
  have hk : QuantumZipper.CA.Koebe.koebeCovConst = 1 / 48 := rfl
  have hexp : Real.exp (-(T + 6)) * 64 ≤ Real.exp (-T) := by
    have h1 : (64 : ℝ) ≤ Real.exp 6 := by
      have := Real.add_one_le_exp (1 : ℝ)
      have h2 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]
      calc (64 : ℝ) = 2 ^ 6 := by norm_num
        _ ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith) 6
    calc Real.exp (-(T + 6)) * 64 ≤ Real.exp (-(T + 6)) * Real.exp 6 :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (-T) := by rw [← Real.exp_add]; congr 1; ring
  have hE := Real.exp_pos (-T)
  have hδ' : δ < QuantumZipper.CA.Koebe.koebeCovConst * Real.exp (-T) := by
    rw [hk] at hδ ⊢; linarith [Real.exp_pos (-(T + 6))]
  have hδs : δ < Real.exp (-T) / 3000 := by rw [hk] at hδ; linarith
  refine ⟨planeTest ψ, (mass_planeTest ψ).trans hψ1, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := tsupport_invPush ψ hz
    have hwB : ‖w‖ ≤ δ := by
      have := tsupport_subset_closedBall (z := 0) (fun x hx => hsupp x (by rwa [sub_zero] at hx)) hw
      rwa [mem_closedBall, dist_zero_right] at this
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (ψ.tsupport_subset hw)
    show 160 * Real.exp T < ‖w⁻¹‖
    rw [norm_inv, lt_inv_comm₀ (by positivity) hw0]
    refine (hwB.trans_lt hδs).trans_le ?_
    rw [Real.exp_neg, div_eq_mul_inv, ← mul_inv]
    exact inv_anti₀ (by positivity) (by linarith [Real.exp_pos T])
  · intro e he u hu M n hM
    have hB := closedBall_subset_of_le he hδ' hu
    rw [apply_fixed (reciprocalDisk_inv he u) p hB ψ hsupp hrad hM, hψ1, mul_one]
    rfl
  · intro e he s t hst htT
    exact planeVar_center_sub he hst hδ0 hδ' htT ψ hψ0 hψ1 hsupp hrad

end IGBlueprint.Lib.N21_3Fin
