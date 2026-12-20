import IGBlueprint.Restart
import InteractingSLE.GFF.Pushforward

/-! The active field and its exact transport through a Loewner chart. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (fwdMap fwdMapInv logDerivFwd)
open InteractingSLE (Chart)

namespace IGBlueprint.Lib.N37_3

variable {W : ℝ → ℝ} {t : ℝ}

/-- The Loewner chart of a driver at time `t`. -/
def lchart (W : ℝ → ℝ) (t : ℝ) : Chart := Chart.id.loewner W t

theorem isConformal_lchart (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) :
    (lchart W t).IsConformal :=
  Chart.isConformal_id.loewner hW hW0 ht

/-- The log-derivative term of the active field, in the coordinate of `H`. -/
def logTerm (W : ℝ → ℝ) (t : ℝ) (w : ℂ) : ℝ := (logDerivFwd W t (fwdMapInv W t w)).im

theorem lift_lchart (w : ℂ) : (lchart W t).2.2 ((lchart W t).2.1 w) = logTerm W t w := by
  show (logDerivFwd W t (fwdMapInv W t w)).im + 0 = _
  rw [add_zero]
  rfl

theorem continuousOn_logTerm (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) :
    ContinuousOn (logTerm W t) QuantumZipper.H := by
  have h := Chart.isConformal_id.continuousOn_loewner_lift Chart.continuousOn_id_lift hW hW0 ht
  exact h.congr fun w _ => (lift_lchart w).symm

/-- A function continuous on `H` times a test on `H` is integrable. -/
theorem integrable_mul_test {v : ℂ → ℝ} (hv : ContinuousOn v QuantumZipper.H) (φ : HTest) :
    Integrable fun w => v w * φ w := by
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
  have hsub : tsupport φ ⊆ QuantumZipper.H := φ.tsupport_subset
  have hon : IntegrableOn (fun w => v w * φ w) (tsupport φ) :=
    ((hv.mono hsub).mul φ.continuous.continuousOn).integrableOn_compact hK
  refine hon.integrable_of_forall_notMem_eq_zero fun w hw => ?_
  rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]

/-- `g_t'(unzip z) · unzip'(z) = 1` on `H`. -/
theorem deriv_mul_deriv_unzip (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) {z : ℂ}
    (hz : z ∈ QuantumZipper.H) :
    deriv (lchart W t).1 (fwdMapInv W t z) * deriv (fwdMapInv W t) z = 1 := by
  have hc := isConformal_lchart hW hW0 ht
  have hfz : fwdMapInv W t z ∈ (lchart W t).dom := hc.inv_mem_dom hz
  have hd1 : DifferentiableAt ℂ (lchart W t).1 (fwdMapInv W t z) :=
    hc.differentiableOn_fwd.differentiableAt ((lchart W t).dom.isOpen.mem_nhds hfz)
  have hd2 : DifferentiableAt ℂ (fwdMapInv W t) z :=
    (QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 ht).differentiableAt
      (QuantumZipper.isOpen_H.mem_nhds hz)
  have hcomp := hd1.hasDerivAt.comp z hd2.hasDerivAt
  have hid : HasDerivAt ((lchart W t).1 ∘ fwdMapInv W t) 1 z := by
    refine (hasDerivAt_id z).congr_of_eventuallyEq ?_
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with w hw
    exact hc.2.2 w hw
  exact hcomp.unique hid

/-- **The transport of `h` through the Loewner chart satisfies `PullAdd`.** -/
theorem pullAdd_lchart (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) (q : ℝ) (h : HField) :
    PullAdd (fwdMapInv W t) (fun z => chi q * logTerm W t z) h
      (Chart.chartTransport (isConformal_lchart hW hW0 ht) 1 0 (chi q) h) := by
  have hc := isConformal_lchart hW hW0 ht
  have hℓ : LocallyIntegrableOn (fun w => (lchart W t).2.2 ((lchart W t).2.1 w))
      QuantumZipper.H :=
    Chart.locallyIntegrableOn_of_continuousOn
      (Chart.isConformal_id.continuousOn_loewner_lift Chart.continuousOn_id_lift hW hW0 ht)
  intro φ
  refine ⟨Chart.pushTest hc φ, ?_, fun z hz => ?_, ?_⟩
  · have h1 := Chart.tsupport_pushTest_subset hc φ
    rw [hc.coe_dom] at h1
    exact h1
  · have hfz : fwdMapInv W t z ∈ (lchart W t).dom := hc.inv_mem_dom hz
    rw [Chart.pushTest_apply_of_mem hc φ hfz]
    have e1 : (lchart W t).1 (fwdMapInv W t z) = z := hc.2.2 z hz
    rw [e1, mul_comm _ (φ z), mul_assoc, ← mul_pow, ← norm_mul,
      deriv_mul_deriv_unzip hW hW0 ht hz, norm_one, one_pow, mul_one]
  · rw [Chart.chartTransport_apply hc hℓ, one_mul, zero_mul, add_zero, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    rw [lift_lchart]
    ring

/-- **The transported field is the only one satisfying `PullAdd`.** -/
theorem pullAdd_eq_chartTransport (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) (q : ℝ)
    (h : HField) :
    pullAdd hWin (fwdMapInv W t) (fun z => chi q * logTerm W t z) h =
      Chart.chartTransport (isConformal_lchart hW hW0 ht) 1 0 (chi q) h := by
  have hc := isConformal_lchart hW hW0 ht
  have hspec : PullAdd (fwdMapInv W t) (fun z => chi q * logTerm W t z) h
      (pullAdd hWin (fwdMapInv W t) (fun z => chi q * logTerm W t z) h) :=
    Classical.epsilon_spec ⟨_, pullAdd_lchart hW hW0 ht q h⟩
  have hT := pullAdd_lchart hW hW0 ht q h
  ext φ
  obtain ⟨ψ, hψs, hψ, hk⟩ := hspec φ
  obtain ⟨ψ', hψ's, hψ', hk'⟩ := hT φ
  have hunique : ∀ χ : HTest, tsupport χ ⊆ fwdMapInv W t '' points hWin →
      (∀ z ∈ points hWin, χ (fwdMapInv W t z) * ‖deriv (fwdMapInv W t) z‖ ^ 2 = φ z) →
      χ = Chart.pushTest hc φ := fun χ hχs hχ => by
    refine Chart.eq_pushTest hc hχs fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := hy
    have e1 : (lchart W t).1 (fwdMapInv W t z) = z := hc.2.2 z hz
    have hd := deriv_mul_deriv_unzip hW hW0 ht hz
    have hn : ‖deriv (lchart W t).1 (fwdMapInv W t z)‖ ^ 2 *
        ‖deriv (fwdMapInv W t) z‖ ^ 2 = 1 := by
      rw [← mul_pow, ← norm_mul, hd, norm_one, one_pow]
    show χ (fwdMapInv W t z) = φ ((lchart W t).1 (fwdMapInv W t z)) *
      ‖deriv (lchart W t).1 (fwdMapInv W t z)‖ ^ 2
    rw [e1, ← hχ z hz, mul_assoc, mul_comm (‖deriv (fwdMapInv W t) z‖ ^ 2), hn, mul_one]
  rw [hk, hk', hunique ψ hψs hψ, hunique ψ' hψ's hψ']

/-- **The active field is the transport through the Loewner chart of the real driver.** -/
theorem active_eq (a : Stage) (hW : Continuous a.toDrive.realDriver)
    (hW0 : a.toDrive.realDriver 0 = 0) (q : ℝ) (h : HField) (s : NNReal) :
    a.active q h s = Chart.chartTransport (isConformal_lchart hW hW0 s.2) 1 0 (chi q) h :=
  pullAdd_eq_chartTransport hW hW0 s.2 q h

theorem active_apply (a : Stage) (hW : Continuous a.toDrive.realDriver)
    (hW0 : a.toDrive.realDriver 0 = 0) (q : ℝ) (h : HField) (s : NNReal) (φ : HTest) :
    a.active q h s φ = h (Chart.pushTest (isConformal_lchart hW hW0 s.2) φ) +
      ∫ w, chi q * logTerm a.toDrive.realDriver s w * φ w := by
  have hc := isConformal_lchart hW hW0 s.2
  have hℓ : LocallyIntegrableOn (fun w => (lchart a.toDrive.realDriver s).2.2
      ((lchart a.toDrive.realDriver s).2.1 w)) QuantumZipper.H :=
    Chart.locallyIntegrableOn_of_continuousOn
      (Chart.isConformal_id.continuousOn_loewner_lift Chart.continuousOn_id_lift hW hW0 s.2)
  rw [active_eq a hW hW0 q h s, Chart.chartTransport_apply hc hℓ, one_mul, zero_mul, add_zero,
    ← integral_const_mul]
  congr 1
  all_goals first
    | rfl
    | exact integral_congr_ae (Eventually.of_forall fun w => by
        simp only [lift_lchart]
        first
          | exact (mul_assoc (chi q) _ _).symm
          | exact mul_right_comm (chi q) _ _
          | ring)

end IGBlueprint.Lib.N37_3
