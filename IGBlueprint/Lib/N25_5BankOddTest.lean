import IGBlueprint.Lib.N25_5BankWeyl
import IGBlueprint.Lib.N26_2Calc

/-! Pairing an odd extension against a full-disk test equals pairing the
upper function against the antisymmetrized test. The Laplacian commutes
with the reflection, so the weak equation reduces to upper-bank tests. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
open IGBlueprint QuantumZipper LQGMetric Laplacian

namespace IGBlueprint.Lib.N25_5BankOddTest

open N25_5BankWeyl

/-- Antisymmetrization on the upper bank commutes with the Laplacian. -/
theorem laplacian_antisym {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (z : ℂ) :
    Δ (fun w => φ w-φ (star w)) z = Δ φ z-Δ φ (star z) := by
  have hφs : ContDiff ℝ 2 (fun w => φ (star w)) := hφ.comp Complex.conjCLE.contDiff
  have h : Δ (fun w => φ (star w)) z = Δ φ (star z) := N26_2.laplacian_comp_conj' hφ z
  calc
    _ = Δ φ z - Δ (fun w => φ (star w)) z := hφ.contDiffAt.laplacian_sub hφs.contDiffAt
    _ = _ := congrArg (fun x => Δ φ z - x) h

/-- The odd extension is the difference of the zero extension of the
upper function and its conjugated copy. -/
theorem oddBank_eq_sub (g : ℂ → ℝ) (z : ℂ) :
    oddBank g z = H.indicator g z - H.indicator g (star z) := by
  have hs : (star z).im = -z.im := Complex.conj_im z
  rcases lt_trichotomy z.im 0 with h | h | h
  · have hz : z ∉ H := not_lt_of_ge h.le
    have hsz : star z ∈ H := by change 0 < (star z).im; rw [hs]; exact neg_pos.2 h
    rw [indicator_of_notMem hz,indicator_of_mem hsz]
    simp [oddBank,N26_2.oddExt,h,not_lt_of_ge h.le]
  · have hz : z ∉ H := by change ¬ 0 < z.im; simp [h]
    have hsz : star z ∉ H := by change ¬ 0 < (star z).im; simp [hs,h]
    rw [indicator_of_notMem hz,indicator_of_notMem hsz]
    simp [oddBank,N26_2.oddExt,h]
  · have hz : z ∈ H := h
    have hsz : star z ∉ H := by change ¬ 0 < (star z).im; rw [hs]; exact not_lt_of_ge (neg_nonpos.mpr h.le)
    rw [indicator_of_mem hz,indicator_of_notMem hsz]
    simp [oddBank,N26_2.oddExt,h]

/-- Pair a reflected odd function with a test by using the upper-bank
antisymmetric pairing. The hypotheses are met by compact tests in a
window on which the odd extension is locally integrable. -/
theorem integral_oddBank_mul {g φ : ℂ → ℝ}
    (h₁ : Integrable fun z => H.indicator g z * φ z)
    (h₂ : Integrable fun z => H.indicator g z * φ (star z)) :
    (∫ z, oddBank g z * φ z) = ∫ z in H, g z * (φ z-φ (star z)) := by
  have hmp : MeasurePreserving (fun z : ℂ => star z) := Complex.conjLIE.measurePreserving
  have h₂' : Integrable fun z => H.indicator g (star z) * φ z := by
    have h := (hmp.integrable_comp h₂.aestronglyMeasurable).2 h₂
    change Integrable (fun z => H.indicator g (star z) * φ (star (star z))) at h
    simpa only [star_star] using h
  have he (z : ℂ) : oddBank g z * φ z = H.indicator g z * φ z - H.indicator g (star z) * φ z := by
    rw [oddBank_eq_sub,sub_mul]
  simp_rw [he]
  rw [integral_sub h₁ h₂']
  have hflip : (∫ z, H.indicator g (star z) * φ z) = ∫ z, H.indicator g z * φ (star z) := by
    have h := hmp.integral_comp Complex.conjLIE.toHomeomorph.measurableEmbedding
      (fun z => H.indicator g z * φ (star z))
    simpa only [Function.comp_apply,star_star] using h
  rw [hflip,← integral_sub h₁ h₂]
  have heq : (∫ z, H.indicator (fun z => g z * (φ z-φ (star z))) z) =
      ∫ z in H, g z * (φ z-φ (star z)) := integral_indicator isOpen_H.measurableSet
  rw [← heq]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ H <;> simp [hz,mul_sub]

end IGBlueprint.Lib.N25_5BankOddTest
