import IGBlueprint.Lib.N37_3Green
import IGBlueprint.Lib.N4_6Unzip
import InteractingSLE.GFF.Pushforward

/-!
# Node 37.3, Core part 2, item 2: the active field and its mean

The active field `a.active q h t = pullAdd hWin (unzip a t) (χ_q Im log g_t' ∘ unzip) h` is the
transport of `h` through the Loewner chart `lchart W t = Chart.id.loewner W t` of Leo's
`GFF/Pushforward` (forward map `g_t = fwdMap W t`, inverse `unzip = fwdMapInv W t`):

* `pullAdd_lchart`: the transport `chartTransport hc 1 0 (χ q) h` satisfies `PullAdd`, with the
  transported test `pushTest hc φ = 1_{H \ K_t} |g_t'|² (φ ∘ g_t)`;
* `pullAdd_eq_chartTransport`: it is the only field doing so, hence equal to `pullAdd`
  (`eq_pushTest`: the transported test is unique);
* `active_eq`, `active_apply`: `active(h)(φ) = h(pushTest φ) + ∫ χ_q (Im log g_t' ∘ unzip) φ`;
* `integral_couplingMean_pushTest`: IG I's conditional mean of `⟨h, pushTest φ⟩` is
  `∫ (u − χ_κ Im log g_t' ∘ unzip) φ` (change of variables `integral_mul_pushTest`);
* **`mean_active`**: with `q = κ` the two log-derivative terms cancel, so the conditional mean of
  `active(h)(φ)` is `∫ u φ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (fwdMap fwdMapInv logDerivFwd)
open InteractingSLE (Chart)

namespace IGBlueprint.Lib.N37_3

variable {W : ℝ → ℝ} {t : ℝ}

/-- **IG I's conditional mean of the transported test** (change of variables). -/
theorem integral_couplingMean_pushTest (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t)
    (κ : ℝ) (u : ℂ → ℝ) (φ : HTest) :
    ∫ z, InteractingSLE.couplingMean κ W t u z * Chart.pushTest (isConformal_lchart hW hW0 ht) φ z =
      ∫ w, (u w - chi κ * logTerm W t w) * φ w := by
  have hc := isConformal_lchart hW hW0 ht
  rw [Chart.integral_mul_pushTest hc φ]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ QuantumZipper.H
  · show (u (fwdMap W t (fwdMapInv W t w)) - QuantumZipper.chiC κ *
        (logDerivFwd W t (fwdMapInv W t w)).im) * φ w = _
    rw [QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 ht hw]
    rfl
  · have : φ w = 0 := φ.zero_on_compl hw
    simp only [this, mul_zero]

/-- **The conditional mean of the active field.** With `q = κ`, IG I's mean of `⟨h, pushTest φ⟩`
plus the log-derivative term of the active field is `∫ u φ`. -/
theorem mean_active (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) (κ : ℝ) {u : ℂ → ℝ}
    (hu : ContinuousOn u QuantumZipper.H) (φ : HTest) :
    (∫ z, InteractingSLE.couplingMean κ W t u z *
        Chart.pushTest (isConformal_lchart hW hW0 ht) φ z) +
      ∫ w, chi κ * logTerm W t w * φ w = ∫ w, u w * φ w := by
  rw [integral_couplingMean_pushTest hW hW0 ht κ u φ]
  have hL := integrable_mul_test (continuousOn_logTerm hW hW0 ht) φ
  have hU := integrable_mul_test hu φ
  have e1 : (fun w => (u w - chi κ * logTerm W t w) * φ w) =
      fun w => u w * φ w - chi κ * (logTerm W t w * φ w) := funext fun w => by ring
  have e2 : (fun w => chi κ * logTerm W t w * φ w) = fun w => chi κ * (logTerm W t w * φ w) :=
    funext fun w => by ring
  rw [e1, e2, integral_sub hU (hL.const_mul _), integral_const_mul]
  ring

/-- The transported test vanishes off `unzip(H)` and transports back to `φ`. -/
theorem pushTest_spec (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) (φ : HTest) :
    (∀ y ∉ fwdMapInv W t '' QuantumZipper.H,
        Chart.pushTest (isConformal_lchart hW hW0 ht) φ y = 0) ∧
      ∀ z ∈ QuantumZipper.H, Chart.pushTest (isConformal_lchart hW hW0 ht) φ (fwdMapInv W t z) *
        ‖deriv (fwdMapInv W t) z‖ ^ 2 = φ z := by
  have hc := isConformal_lchart hW hW0 ht
  refine ⟨fun y hy => Chart.pushTest_apply_of_notMem hc φ fun h => hy ?_, fun z hz => ?_⟩
  · have h1 : y ∈ ((lchart W t).dom : Set ℂ) := h
    rw [hc.coe_dom] at h1
    exact h1
  · have hfz : fwdMapInv W t z ∈ (lchart W t).dom := hc.inv_mem_dom hz
    rw [Chart.pushTest_apply_of_mem hc φ hfz]
    have e1 : (lchart W t).1 (fwdMapInv W t z) = z := hc.2.2 z hz
    rw [e1, mul_comm _ (φ z), mul_assoc, ← mul_pow, ← norm_mul,
      deriv_mul_deriv_unzip hW hW0 ht hz, norm_one, one_pow, mul_one]

/-- **Items 1 and 2 together, for one sample.** IG I's conditional characteristic function at
the transported test `ψ = pushTest φ`, times the phase of the active field's log-derivative
term, is the characteristic function at `φ` of the GFF on `H` with mean `u`. -/
theorem charFun_active (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) (κ : ℝ) {u : ℂ → ℝ}
    (hu : ContinuousOn u QuantumZipper.H) (φ : HTest) :
    Complex.exp (Complex.I * ((∫ w, chi κ * logTerm W t w * φ w : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((∫ z, InteractingSLE.couplingMean κ W t u z *
            Chart.pushTest (isConformal_lchart hW hW0 ht) φ z : ℝ) : ℂ) -
          (((1 / 2 : ℝ) * InteractingSLE.loewnerGreenEnergy W t
            (Chart.pushTest (isConformal_lchart hW hW0 ht) φ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((∫ w, u w * φ w : ℝ) : ℂ) -
        (((1 / 2 : ℝ) * QuantumZipper.zeroGFFTestCov (hWin : Set ℂ) φ φ : ℝ) : ℂ)) := by
  obtain ⟨h0, h1⟩ := pushTest_spec hW hW0 ht φ
  rw [loewnerGreenEnergy_eq_cov hW hW0 ht φ h0 h1, ← Complex.exp_add, ← mean_active hW hW0 ht κ hu φ]
  congr 1
  push_cast
  ring

end IGBlueprint.Lib.N37_3
