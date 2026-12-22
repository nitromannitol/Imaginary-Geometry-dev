import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

open Set

namespace IGBlueprint.Lib.N27_4

/-- A continuous function on an interval taking values in `2πℤ` is constant. -/
theorem single_turn_on {a b : ℝ} (hab : a < b) {d : ℝ → ℝ}
    (hc : ContinuousOn d (Ioo a b))
    (hd : ∀ x ∈ Ioo a b, ∃ n : ℤ, d x = (n : ℝ) * (2 * Real.pi)) :
    ∃ n : ℤ, ∀ x ∈ Ioo a b, d x = (n : ℝ) * (2 * Real.pi) := by
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have hord : OrdConnected (d '' Ioo a b) := (isPreconnected_Ioo.image d hc).ordConnected
  have key : ∀ u ∈ Ioo a b, ∀ w ∈ Ioo a b, ∀ n m : ℤ, d u = (n : ℝ) * (2 * Real.pi) →
      d w = (m : ℝ) * (2 * Real.pi) → n < m → False := by
    intro u hu w hw n m hn hm hnm
    have hnm' : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hnm
    have hmid : ((n : ℝ) + 1 / 2) * (2 * Real.pi) ∈ Icc (d u) (d w) := by
      rw [hn, hm]
      exact ⟨mul_le_mul_of_nonneg_right (by linarith) h2π.le,
        mul_le_mul_of_nonneg_right (by linarith) h2π.le⟩
    obtain ⟨z, hz, hzd⟩ := hord.out (mem_image_of_mem d hu) (mem_image_of_mem d hw) hmid
    obtain ⟨k, hk⟩ := hd z hz
    have hkn : (k : ℝ) = (n : ℝ) + 1 / 2 :=
      mul_right_cancel₀ h2π.ne' (hk.symm.trans hzd)
    have h1 : n < k := by
      have : (n : ℝ) < (k : ℝ) := by rw [hkn]; linarith
      exact_mod_cast this
    have h2 : k < n + 1 := by
      have : (k : ℝ) < (n : ℝ) + 1 := by rw [hkn]; linarith
      exact_mod_cast this
    omega
  have hp : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨n, hn⟩ := hd _ hp
  refine ⟨n, fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := hd x hx
  rcases lt_trichotomy n m with hlt | heq | hgt
  · exact (key _ hp x hx n m hn hm hlt).elim
  · rw [heq]; exact hm
  · exact (key x hx _ hp m n hm hn hgt).elim

end IGBlueprint.Lib.N27_4
