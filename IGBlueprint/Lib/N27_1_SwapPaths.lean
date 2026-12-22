import IGBlueprint.Lib.N27_2Lift
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_3_RealWindow
import IGBlueprint.Lib.N27_1WallGap

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem SwapPaths {K : Set ℂ} (hv : Convex ℝ K) (hI : Complex.I ∈ K) {x y : ℝ} (hx : (x : ℂ) ∈ K)
    (hy : (y : ℂ) ∈ K) (hn : x ≠ y) :
    ∃ p q : unitInterval → ℂ, Continuous p ∧ Continuous q ∧ p 0 = x ∧ q 0 = y ∧
    p 1 = y ∧ q 1 = x ∧ ∀ t, p t ∈ K ∧ q t ∈ K ∧ p t ≠ q t ∧
      (p t).im = 0 ∧ (0 < (q t).im ∨ t = 0 ∨ t = 1) := by
  let p : unitInterval → ℂ := fun t => (1 - (t:ℝ)) • (x:ℂ) + (t:ℝ) • (y:ℂ)
  let r : unitInterval → ℂ := fun t => (1 - (t:ℝ)) • (y:ℂ) + (t:ℝ) • (x:ℂ)
  let d : unitInterval → ℝ := fun t => (t:ℝ) * (1 - (t:ℝ))
  let q : unitInterval → ℂ := fun t => (1 - d t) • r t + d t • Complex.I
  have cp : Continuous p := by
    change Continuous fun t : unitInterval => (1 - (t:ℝ)) • (x:ℂ) + (t:ℝ) • (y:ℂ)
    fun_prop
  have cq : Continuous q := by
    change Continuous fun t : unitInterval => (1 - (t:ℝ) * (1 - (t:ℝ))) •
      ((1 - (t:ℝ)) • (y:ℂ) + (t:ℝ) • (x:ℂ)) + ((t:ℝ) * (1 - (t:ℝ))) • Complex.I
    fun_prop
  refine ⟨p, q, cp, cq, by simp [p], by simp [q, r, d], by simp [p], by simp [q, r, d],
    fun t => ?_⟩
  have h0 : (0:ℝ) ≤ t := t.2.1
  have h1 : (t:ℝ) ≤ 1 := t.2.2
  have hd0 : 0 ≤ d t := mul_nonneg h0 (by linarith)
  have hd1 : d t ≤ 1 := by
    change (t:ℝ) * (1 - (t:ℝ)) ≤ 1
    nlinarith
  have hpK : p t ∈ K := hv hx hy (by linarith) h0 (by ring)
  have hrK : r t ∈ K := hv hy hx (by linarith) h0 (by ring)
  have hqK : q t ∈ K := hv hrK hI (by linarith) hd0 (by ring)
  have hpim : (p t).im = 0 := by simp [p]
  have hrim : (r t).im = 0 := by simp [r]
  have hqim : (q t).im = d t := by
    simp only [q, Complex.add_im, Complex.smul_im, hrim, Complex.I_im, smul_eq_mul]
    ring
  have hcases : d t = 0 → t = 0 ∨ t = 1 := by
    intro h
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl (Subtype.ext h)
    · refine Or.inr (Subtype.ext ?_)
      change (t:ℝ) = 1
      linarith
  have hne : p t ≠ q t := by
    intro h
    have hd : d t = 0 := by rw [← hqim, ← h, hpim]
    rcases hcases hd with rfl | rfl
    · have : (x:ℂ) = y := by simpa [p, q, r, d] using h
      exact hn (by exact_mod_cast this)
    · have : (y:ℂ) = x := by simpa [p, q, r, d] using h
      exact hn (by exact_mod_cast this.symm)
  refine ⟨hpK, hqK, hne, hpim, ?_⟩
  rcases hd0.lt_or_eq with h | h
  · exact Or.inl (hqim ▸ h)
  · exact Or.inr (hcases h.symm)

end IGBlueprint.Lib.N27_1
