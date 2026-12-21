import IGBlueprint.Lib.N27_1Limsup
import IGBlueprint.Lib.N20_1Z

/-! Node 27.1 (board draft, igc-c2), Part B, link step (L2) without a new premise. The paper's 0–1
argument ("the event is independent of each finite list of uniforms and compact smooth energy
coordinates") is used in the quantitative form of Lévy's 0–1 law already proved in Lib
(`N20_1Z.ae_mem_of_lower`). Suppose that, given any event of the finite-information σ-algebra `ℱ n`,
the late trials `m + n` still succeed with conditional mean at least `c`. Then the sum of the success
probabilities diverges almost surely. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- The bound of `half_le_measure_tsum_eq_top` only needs to hold for all large `n`, because divergence
of a series is a tail property. -/
theorem half_le_measure_tsum_eq_top_of_eventually {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ → Ω → ℝ≥0∞} (hpm : ∀ n, Measurable (p n))
    (hp1 : ∀ n ω, p n ω ≤ 1) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc : ∀ᶠ n in atTop, c ≤ ∫⁻ ω, p n ω ∂P) :
    c / 2 ≤ P {ω | ∑' n, p n ω = ∞} := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  have h := half_le_measure_tsum_eq_top (fun n => hpm (n + N)) (fun n => hp1 (n + N)) hc0
    (fun n => hN (n + N) (Nat.le_add_left N n))
  refine h.trans (measure_mono fun ω hω => ?_)
  have hω' : ∑' n, p (n + N) ω = ∞ := hω
  show ∑' n, p n ω = ∞
  exact top_unique (hω'.symm.le.trans
    (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective N) (fun m => p m ω)))

/-- **(L2) by Lévy's 0–1 law.** Let `p n ≤ 1` be measurable for the limit σ-algebra of a filtration `ℱ`.
Assume that for every `n` and every `ℱ n`-event `S`, the late trials eventually have mean at least
`c * P S` on `S`; the threshold may depend on `S`. Then almost surely `∑ p n = ∞`.
- `half_le_measure_tsum_eq_top_of_eventually` under the conditional measure `P[|S]` gives
  `P(S ∩ {∑ = ∞}) ≥ (c/2) P S`.
- Lévy's 0–1 law (`N20_1Z.ae_mem_of_lower`) upgrades this to probability one.
This is the quantitative form of the paper's 0–1 step: by Fatou, it follows from the asymptotic
positivity of late trials under any finite-information conditioning. -/
theorem ae_tsum_eq_top_of_lower {Ω : Type} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0) {p : ℕ → Ω → ℝ≥0∞}
    (hpm : ∀ n, Measurable[⨆ i, ℱ i] (p n)) (hp1 : ∀ n ω, p n ω ≤ 1) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc : ∀ n, ∀ S, MeasurableSet[ℱ n] S → ∀ᶠ m in atTop, c * P S ≤ ∫⁻ ω in S, p m ω ∂P) :
    ∀ᵐ ω ∂P, ∑' n, p n ω = ∞ := by
  have hle : (⨆ i, ℱ i) ≤ m0 := iSup_le ℱ.le
  have hpm0 : ∀ n, Measurable (p n) := fun n => (hpm n).mono hle le_rfl
  have hE : MeasurableSet[⨆ i, ℱ i] {ω | ∑' n, p n ω = ∞} := by
    letI : MeasurableSpace Ω := ⨆ i, ℱ i
    exact (Measurable.ennreal_tsum hpm) (measurableSet_singleton ∞)
  have hpos : (0 : ℝ≥0∞) < c / 2 := ENNReal.div_pos hc0 ENNReal.ofNat_ne_top
  refine N20_1Z.ae_mem_of_lower ℱ hE hpos (Eventually.of_forall fun n S hS => ?_)
  have hSm : MeasurableSet S := ℱ.le n S hS
  by_cases hS0 : P S = 0
  · rw [hS0, mul_zero]
    exact zero_le _
  haveI : IsProbabilityMeasure (P[|S]) := cond_isProbabilityMeasure hS0
  have hSt : P S ≠ ∞ := measure_ne_top P S
  have hμ : ∀ᶠ m in atTop, c ≤ ∫⁻ ω, p m ω ∂(P[|S]) := (hc n S hS).mono fun m hm => by
    rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    calc c = (P S)⁻¹ * (c * P S) := by
          rw [mul_comm c, ← mul_assoc, ENNReal.inv_mul_cancel hS0 hSt, one_mul]
      _ ≤ (P S)⁻¹ * ∫⁻ ω in S, p m ω ∂P := by gcongr
  have h2 : c / 2 ≤ (P[|S]) {ω | ∑' m, p m ω = ∞} :=
    half_le_measure_tsum_eq_top_of_eventually (P := P[|S]) hpm0 hp1 hc0 hμ
  rw [cond_apply hSm] at h2
  calc c / 2 * P S ≤ (P S)⁻¹ * P (S ∩ {ω | ∑' m, p m ω = ∞}) * P S := by gcongr
    _ = P (S ∩ {ω | ∑' m, p m ω = ∞}) := by
      rw [mul_comm ((P S)⁻¹) _, mul_assoc, ENNReal.inv_mul_cancel hS0 hSt, mul_one]

end IGBlueprint.Lib.N27_1
