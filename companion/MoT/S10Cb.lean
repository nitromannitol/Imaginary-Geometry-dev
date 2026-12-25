import MoT.S10Bridge

/-!
# S10, comparison, part b: energies

For a probability `μ` near the real point `t` (inside radius `r'`), its balayage `β = bal t r μ` onto the
half circle of radius `r > r'`, the half circle `φ = foldedCircle t r` and the pin `foldedCircle 0 R`: all
pairings under the Neumann kernel, and `0 ≤ K(β,β) + 2 log r ≤ 2 log 2 (r²/(r-r')² - 1)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (IsAdmissibleH Hbar neumannH kernelCov foldedCircle neumannH_symm)
open QuantumZipper.K3 (bal pBound halfDiscPoisson)
open QuantumZipper.CoordChange (kernelCov_comm_of_admissible)
open scoped NNReal ENNReal Real

namespace MoT.S10

theorem adm_fc (t : ℝ) {r : ℝ} (hr : 0 < r) : IsAdmissibleH (foldedCircle (t : ℂ) r) :=
  QuantumZipper.isAdmissibleH_foldedCircle (show (0 : ℝ) ≤ ((t : ℂ)).im by simp) hr

theorem fc_supp (t : ℝ) {r : ℝ} (hr : 0 < r) : foldedCircle (t : ℂ) r (sphere (t : ℂ) r)ᶜ = 0 := by
  rw [foldedCircle, Measure.map_apply QuantumZipper.measurable_foldH isClosed_sphere.measurableSet.compl]
  have h : {w : ℂ | w ∈ sphere (t : ℂ) r} ∈ ae (QuantumZipper.circleUnif (t : ℂ) r) :=
    QuantumZipper.K3.ae_mem_sphere_circleUnif_k3 (t : ℂ) hr
  exact measure_mono_null (show _ ⊆ {w : ℂ | w ∈ sphere (t : ℂ) r}ᶜ from fun w hw hw' =>
    hw (QuantumZipper.K3.foldH_mem_sphere_k3 hw')) (mem_ae_iff.1 h)

/-- The pairing with a half circle around a measure is constant. -/
theorem cov_big {t r : ℝ} (hr : 0 < r) {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (h : μ (closedBall (t : ℂ) r)ᶜ = 0) : kernelCov neumannH μ (foldedCircle (t : ℂ) r) = -2 * Real.log r := by
  unfold kernelCov
  have : ∀ᵐ x ∂μ, ∫ y, neumannH x y ∂foldedCircle (t : ℂ) r = -2 * Real.log r := by
    filter_upwards [mem_ae_iff.2 h] with x hx
    have hx := mem_closedBall_iff_norm.1 hx
    simp_rw [neumannH_symm x]
    rw [QuantumZipper.integral_neumannH_foldedCircle _ _ hr]
    have h1 : ‖(t : ℂ) - x‖ ≤ r := by rwa [norm_sub_rev]
    have h2 : ‖(t : ℂ) - (starRingEnd ℂ) x‖ ≤ r := by
      rw [norm_sub_rev, QuantumZipper.K3.norm_conj_sub_ofReal_k3]; exact hx
    rw [max_eq_left h1, max_eq_left h2]; ring
  rw [integral_congr_ae this]; simp

section
variable {t r r' : ℝ} {μ : Measure ℂ}

theorem bal_sphere (hr : 0 < r) : bal t r μ (sphere (t : ℂ) r)ᶜ = 0 :=
  QuantumZipper.K3.bal_null_of_forall isClosed_sphere.measurableSet.compl fun z =>
    measure_mono_null (compl_subset_compl.2 inter_subset_left)
      (QuantumZipper.K3.halfDiscPoisson_compl_eq_zero hr z)

theorem bal_prob [IsProbabilityMeasure μ] (hr : 0 < r) (hr'r : r' < r)
    (hμ : μ (closedBall (t : ℂ) r')ᶜ = 0) : IsProbabilityMeasure (bal t r μ) :=
  ⟨by rw [QuantumZipper.K3.bal_univ hr hr'r hμ]; exact measure_univ⟩

/-- Balayage does not change pairings with outside measures. -/
theorem bal_left (hμa : IsAdmissibleH μ) (hr : 0 < r) (hr'r : r' < r) (hμ : μ (closedBall (t : ℂ) r')ᶜ = 0)
    {ρ : Measure ℂ} (hρ : IsAdmissibleH ρ) (h0 : ρ (ball (t : ℂ) r) = 0) :
    kernelCov neumannH (bal t r μ) ρ = kernelCov neumannH μ ρ := by
  have := hμa.1; have := hρ.1
  obtain ⟨R, hR⟩ := QuantumZipper.K3.exists_ballH_of_admissible hρ
  obtain ⟨C, hC, hP⟩ := hρ.2.2
  exact QuantumZipper.K3.kernelCov_bal_left hr hr'r hμ (R := max R (|t| + r)) (le_max_right _ _)
    (QuantumZipper.K3.compl_ballH_null_mono (le_max_left _ _) hR) hC.ne hP h0

theorem bal_le [IsProbabilityMeasure μ] (hr : 0 < r) (hr'r : r' < r)
    (hμ : μ (closedBall (t : ℂ) r')ᶜ = 0) : bal t r μ ≤ pBound r r' • foldedCircle (t : ℂ) r := by
  refine Measure.le_iff.2 fun A hA => ?_
  rw [QuantumZipper.K3.bal_apply hA]
  calc ∫⁻ z, halfDiscPoisson t r z A ∂μ ≤ ∫⁻ _, (pBound r r' • foldedCircle (t : ℂ) r) A ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [mem_ae_iff.2 hμ] with z hz
        exact QuantumZipper.K3.halfDiscPoisson_le hr hr'r (mem_closedBall_iff_norm.1 hz) A
    _ = _ := by simp

theorem neu_lower {x y : ℂ} (hx : x ∈ closedBall (t : ℂ) r) (hy : y ∈ closedBall (t : ℂ) r)
    (h1 : x ≠ y) (h2 : x ≠ (starRingEnd ℂ) y) : 0 ≤ neumannH x y + 2 * Real.log (2 * r) := by
  have hx := mem_closedBall_iff_norm.1 hx
  have hy := mem_closedBall_iff_norm.1 hy
  have hy' : ‖(starRingEnd ℂ) y - t‖ ≤ r := by rwa [QuantumZipper.K3.norm_conj_sub_ofReal_k3]
  have key : ∀ z : ℂ, x ≠ z → ‖z - t‖ ≤ r → Real.log ‖x - z‖ ≤ Real.log (2 * r) := by
    intro z hn hz
    have h1 : ‖x - z‖ ≤ 2 * r := by
      calc ‖x - z‖ = ‖(x - t) - (z - t)‖ := by ring_nf
        _ ≤ ‖x - t‖ + ‖z - t‖ := norm_sub_le _ _
        _ ≤ 2 * r := by linarith
    exact Real.log_le_log (norm_pos_iff.2 (sub_ne_zero.2 hn)) h1
  unfold neumannH
  linarith [key y h1 hy, key _ h2 hy']

/-- **The balayage has nearly the energy of the half circle.** -/
theorem bal_energy_le [IsProbabilityMeasure μ] (hr : 0 < r) (hr'r : r' < r)
    (hμ : μ (closedBall (t : ℂ) r')ᶜ = 0) :
    kernelCov neumannH (bal t r μ) (bal t r μ) + 2 * Real.log r ≤
      2 * Real.log 2 * (r ^ 2 / (r - r') ^ 2 - 1) := by
  set β := bal t r μ with hβ
  set φ := foldedCircle (t : ℂ) r with hφ
  have hβp : IsProbabilityMeasure β := bal_prob hr hr'r hμ
  have aβ : IsAdmissibleH β := QuantumZipper.K3.isAdmissibleH_bal hr hr'r hμ
  have aφ : IsAdmissibleH φ := adm_fc t hr
  have hs : sphere (t : ℂ) r ⊆ closedBall (t : ℂ) r := sphere_subset_closedBall
  have sβ : β (closedBall (t : ℂ) r)ᶜ = 0 := measure_mono_null (compl_subset_compl.2 hs) (bal_sphere hr)
  have sφ : φ (closedBall (t : ℂ) r)ᶜ = 0 := measure_mono_null (compl_subset_compl.2 hs) (fc_supp t hr)
  have iβ := QuantumZipper.integrable_neumannH_prod aβ aβ
  have iφ := QuantumZipper.integrable_neumannH_prod aβ aφ
  have hQ0 : 0 ≤ r ^ 2 / (r - r') ^ 2 := by positivity
  set c := 2 * Real.log (2 * r) with hc
  have h1 : ∀ᵐ x ∂β, ∫ y, neumannH x y ∂β + c ≤ r ^ 2 / (r - r') ^ 2 * (∫ y, neumannH x y ∂φ + c) := by
    filter_upwards [mem_ae_iff.2 sβ, iβ.prod_right_ae, iφ.prod_right_ae] with x hx i1 i2
    have e1 : ∫ y, neumannH x y ∂β + c = ∫ y, (neumannH x y + c) ∂β := by
      rw [integral_add i1 (integrable_const _)]; simp
    have e2 : r ^ 2 / (r - r') ^ 2 * (∫ y, neumannH x y ∂φ + c) =
        ∫ y, (neumannH x y + c) ∂(pBound r r' • φ) := by
      rw [integral_smul_measure, integral_add i2 (integrable_const _), pBound, ENNReal.toReal_ofReal hQ0]
      simp
    rw [e1, e2]
    refine integral_mono_measure (bal_le hr hr'r hμ) ?_ ((i2.add (integrable_const _)).smul_measure
      ENNReal.ofReal_ne_top)
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [mem_ae_iff.2 sφ, compl_mem_ae_iff.2 (QuantumZipper.noAtoms_of_isAdmissibleH aφ x),
      compl_mem_ae_iff.2 (QuantumZipper.noAtoms_of_isAdmissibleH aφ ((starRingEnd ℂ) x))] with y hy n1 n2
    refine neu_lower hx hy (fun h => n1 h.symm) fun h => n2 ?_
    rw [mem_singleton_iff, h, Complex.conj_conj]
  have h2 := integral_mono_ae (iβ.integral_prod_left.add (integrable_const c))
    ((iφ.integral_prod_left.add (integrable_const c)).const_mul _) h1
  have e1 : ∫ x, (∫ y, neumannH x y ∂β + c) ∂β = kernelCov neumannH β β + c := by
    rw [integral_add iβ.integral_prod_left (integrable_const _)]; simp [kernelCov]
  have e2 : ∫ x, r ^ 2 / (r - r') ^ 2 * (∫ y, neumannH x y ∂φ + c) ∂β =
      r ^ 2 / (r - r') ^ 2 * (kernelCov neumannH β φ + c) := by
    rw [integral_const_mul, integral_add iφ.integral_prod_left (integrable_const _)]; simp [kernelCov]
  have h3 : kernelCov neumannH β β + c ≤ r ^ 2 / (r - r') ^ 2 * (kernelCov neumannH β φ + c) := by
    rw [← e1, ← e2]; exact h2
  rw [hφ, cov_big hr sβ, hc, Real.log_mul two_ne_zero hr.ne'] at h3
  linarith
end

/-! ## The four pairings -/

/-- `K(μ-ν, σ-ρ)`. -/
def kd (μ ν σ ρ : Measure ℂ) : ℝ :=
  kernelCov neumannH μ σ - kernelCov neumannH μ ρ - kernelCov neumannH ν σ + kernelCov neumannH ν ρ

theorem bK_diff (a b c d : AdM) : bK (pt1 a - pt1 b) (pt1 c - pt1 d) = kd a.1 b.1 c.1 d.1 := by
  simp only [map_sub, LinearMap.sub_apply, bK_pt1, kd]; ring

/-- Data at one point: `μ` a probability near `t`, inside radius `r' < r`, and `|t| + r ≤ R`. -/
structure Near (μ : Measure ℂ) (t r r' R : ℝ) : Prop where
  adm : IsAdmissibleH μ
  prob : IsProbabilityMeasure μ
  supp : μ (closedBall (t : ℂ) r')ᶜ = 0
  hr : 0 < r
  lt : r' < r
  hR : |t| + r ≤ R

namespace Near
variable {μ : Measure ℂ} {t r r' R : ℝ} (h : Near μ t r r' R)
include h

theorem R_pos : 0 < R := by have := abs_nonneg t; linarith [h.hR, h.hr]
theorem admB : IsAdmissibleH (bal t r μ) := by
  have := h.prob; exact QuantumZipper.K3.isAdmissibleH_bal h.hr h.lt h.supp
theorem probB : IsProbabilityMeasure (bal t r μ) := by have := h.prob; exact bal_prob h.hr h.lt h.supp
theorem admF : IsAdmissibleH (foldedCircle (t : ℂ) r) := adm_fc t h.hr
theorem admP : IsAdmissibleH (foldedCircle ((0 : ℝ) : ℂ) R) := adm_fc 0 h.R_pos

theorem sub_big : closedBall (t : ℂ) r ⊆ closedBall ((0 : ℝ) : ℂ) R := by
  refine closedBall_subset_closedBall' ?_
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, sub_zero, Real.norm_eq_abs]
  linarith [h.hR]

theorem ball_pin : foldedCircle ((0 : ℝ) : ℂ) R (ball (t : ℂ) r) = 0 := by
  refine measure_mono_null (show ball (t : ℂ) r ⊆ (sphere ((0 : ℝ) : ℂ) R)ᶜ from fun x hx hx' => ?_)
    (fc_supp 0 h.R_pos)
  have h1 := mem_ball_iff_norm.1 hx
  have h2 := mem_sphere_iff_norm.1 hx'
  rw [Complex.ofReal_zero, sub_zero] at h2
  have h3 : ‖x‖ ≤ ‖x - t‖ + |t| := by
    have := norm_add_le (x - (t : ℂ)) t
    rwa [sub_add_cancel, Complex.norm_real] at this
  linarith [h.hR]

theorem suppB : bal t r μ (closedBall (t : ℂ) r)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.2 sphere_subset_closedBall) (bal_sphere h.hr)
theorem suppF : foldedCircle (t : ℂ) r (closedBall (t : ℂ) r)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.2 sphere_subset_closedBall) (fc_supp t h.hr)
theorem suppM : μ (closedBall (t : ℂ) r)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.2 (closedBall_subset_closedBall h.lt.le)) h.supp

theorem out {ρ : Measure ℂ} (hρ : IsAdmissibleH ρ) (h0 : ρ (ball (t : ℂ) r) = 0) :
    kernelCov neumannH (bal t r μ) ρ = kernelCov neumannH μ ρ := bal_left h.adm h.hr h.lt h.supp hρ h0

/-- The increment does not see outside differences. -/
theorem kd_out {ρ σ : Measure ℂ} (hρ : IsAdmissibleH ρ) (h0 : ρ (ball (t : ℂ) r) = 0)
    (hσ : IsAdmissibleH σ) (h1 : σ (ball (t : ℂ) r) = 0) : kd μ (bal t r μ) ρ σ = 0 := by
  unfold kd; rw [h.out hρ h0, h.out hσ h1]; ring

theorem kd_self : kd μ (bal t r μ) μ (bal t r μ) =
    kernelCov neumannH μ μ - kernelCov neumannH (bal t r μ) (bal t r μ) := by
  have h0 := QuantumZipper.K3.bal_ball (μ := μ) (t := t) h.hr
  unfold kd
  rw [kernelCov_comm_of_admissible h.admB h.adm, h.out h.admB h0]; ring

theorem covP {ν : Measure ℂ} [IsProbabilityMeasure ν] (hν : ν (closedBall (t : ℂ) r)ᶜ = 0) :
    kernelCov neumannH ν (foldedCircle ((0 : ℝ) : ℂ) R) = -2 * Real.log R :=
  cov_big h.R_pos (measure_mono_null (compl_subset_compl.2 h.sub_big) hν)

theorem kd_pin {ν : Measure ℂ} (hνa : IsAdmissibleH ν) (hνp : IsProbabilityMeasure ν)
    (hν : ν (closedBall (t : ℂ) r)ᶜ = 0) :
    kd ν (foldedCircle ((0 : ℝ) : ℂ) R) ν (foldedCircle ((0 : ℝ) : ℂ) R) =
      kernelCov neumannH ν ν + 2 * Real.log R := by
  unfold kd
  rw [kernelCov_comm_of_admissible h.admP hνa, h.covP hν, cov_big h.R_pos
    (measure_mono_null (compl_subset_compl.2 sphere_subset_closedBall) (fc_supp 0 h.R_pos))]
  ring

theorem covF {ν : Measure ℂ} [IsProbabilityMeasure ν] (hν : ν (closedBall (t : ℂ) r)ᶜ = 0) :
    kernelCov neumannH ν (foldedCircle (t : ℂ) r) = -2 * Real.log r := cov_big h.hr hν

/-- The difference to the half circle is orthogonal to the half circle. -/
theorem kd_circ : kd (bal t r μ) (foldedCircle (t : ℂ) r) (foldedCircle (t : ℂ) r)
    (foldedCircle ((0 : ℝ) : ℂ) R) = 0 := by
  have := h.probB
  unfold kd
  rw [h.covF h.suppB, h.covF h.suppF, h.covP h.suppB, h.covP h.suppF]; ring

theorem kd_diff : kd (bal t r μ) (foldedCircle (t : ℂ) r) (bal t r μ) (foldedCircle (t : ℂ) r) =
    kernelCov neumannH (bal t r μ) (bal t r μ) + 2 * Real.log r := by
  have := h.probB
  unfold kd
  rw [kernelCov_comm_of_admissible h.admF h.admB, h.covF h.suppB, h.covF h.suppF]; ring

end Near

/-- Far points: the balayage increment at `t` and everything at `u`. -/
theorem ball_far {ν : Measure ℂ} {t u r : ℝ} (hu : ν (closedBall (u : ℂ) r)ᶜ = 0) (htu : 2 * r ≤ |t - u|) :
    ν (ball (t : ℂ) r) = 0 := by
  refine measure_mono_null (show ball (t : ℂ) r ⊆ (closedBall (u : ℂ) r)ᶜ from fun x hx hx' => ?_) hu
  have h1 := mem_ball_iff_norm.1 hx
  have h2 := mem_closedBall_iff_norm.1 hx'
  have h3 : |t - u| ≤ ‖x - u‖ + ‖x - t‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]
    calc ‖(t : ℂ) - u‖ = ‖(x - u) - (x - t)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  linarith

end MoT.S10
