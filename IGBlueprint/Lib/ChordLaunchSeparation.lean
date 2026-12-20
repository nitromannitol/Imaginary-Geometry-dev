import QuantumZipper.Proofs.Complex.TopoEilenberg
import QuantumZipper.Proofs.Thm18.JordanChord

set_option autoImplicit false
noncomputable section

open Set Metric
open scoped Real

namespace IGBlueprint.Lib.N15_1

/-! ### The separation in `ℂ` -/

/-- The doubled arc carries no logarithm of `z`. -/
theorem no_log {J₀ : Set ℂ} (hc : IsPreconnected J₀) (hH : ∀ z ∈ J₀, 0 ≤ z.im)
    (h0 : (0 : ℂ) ∉ J₀) {xL xR : ℝ} (hxL : xL < 0) (hxR : 0 < xR) (hL : (xL : ℂ) ∈ J₀)
    (hR : (xR : ℂ) ∈ J₀) :
    ¬ QuantumZipper.CA.Topo.HasLogOn (fun z => z) (J₀ ∪ (starRingEnd ℂ) '' J₀) := by
  rintro ⟨L, hLc, hLe⟩
  set ℓ : ℂ → ℂ := fun z => Complex.log (-Complex.I * z) + Complex.log Complex.I with hℓ
  set ℓ' : ℂ → ℂ := fun z => Complex.log (Complex.I * z) + Complex.log (-Complex.I) with hℓ'
  have hs1 : ∀ z ∈ J₀, -Complex.I * z ∈ Complex.slitPlane := fun z hz => by
    rw [Complex.mem_slitPlane_iff]
    have hz0 : z ≠ 0 := fun h => h0 (h ▸ hz)
    rcases (hH z hz).lt_or_eq with h | h
    · left
      simpa using h
    · right
      have hre : z.re ≠ 0 := fun hre => hz0 (Complex.ext hre h.symm)
      simpa using hre
  have hcJ : ∀ z ∈ (starRingEnd ℂ) '' J₀, Complex.I * z ∈ Complex.slitPlane := by
    rintro _ ⟨z, hz, rfl⟩
    rw [Complex.mem_slitPlane_iff]
    have hz0 : z ≠ 0 := fun h => h0 (h ▸ hz)
    rcases (hH z hz).lt_or_eq with h | h
    · left
      simpa using h
    · right
      have hre : z.re ≠ 0 := fun hre => hz0 (Complex.ext hre h.symm)
      simpa using hre
  have hℓc : ContinuousOn ℓ J₀ := fun z hz =>
    (((continuousAt_clog (hs1 z hz)).comp
      (continuous_const.mul continuous_id).continuousAt).add continuousAt_const).continuousWithinAt
  have hℓ'c : ContinuousOn ℓ' ((starRingEnd ℂ) '' J₀) := fun z hz =>
    (((continuousAt_clog (hcJ z hz)).comp
      (continuous_const.mul continuous_id).continuousAt).add continuousAt_const).continuousWithinAt
  have hℓe : ∀ z ∈ J₀, Complex.exp (L z) = Complex.exp (ℓ z) := fun z hz => by
    have hz0 : -Complex.I * z ≠ 0 := Complex.slitPlane_ne_zero (hs1 z hz)
    rw [hLe z (Or.inl hz), hℓ, Complex.exp_add, Complex.exp_log hz0,
      Complex.exp_log Complex.I_ne_zero]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hℓ'e : ∀ z ∈ (starRingEnd ℂ) '' J₀, Complex.exp (L z) = Complex.exp (ℓ' z) := fun z hz => by
    have hz0 : Complex.I * z ≠ 0 := Complex.slitPlane_ne_zero (hcJ z hz)
    rw [hLe z (Or.inr hz), hℓ', Complex.exp_add, Complex.exp_log hz0,
      Complex.exp_log (neg_ne_zero.2 Complex.I_ne_zero)]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hcR : (xR : ℂ) ∈ (starRingEnd ℂ) '' J₀ := ⟨_, hR, Complex.conj_ofReal xR⟩
  have hcL : (xL : ℂ) ∈ (starRingEnd ℂ) '' J₀ := ⟨_, hL, Complex.conj_ofReal xL⟩
  have e1 := QuantumZipper.JordanChord.log_sub_eq_of_isPreconnected hc
    (hLc.mono subset_union_left) hℓc hℓe hR hL
  have e2 := QuantumZipper.JordanChord.log_sub_eq_of_isPreconnected
    (hc.image _ Complex.continuous_conj.continuousOn) (hLc.mono subset_union_right) hℓ'c hℓ'e
    hcR hcL
  -- the two branches at the two ends
  have hr : (0 : ℝ) < -xL := by linarith
  have eR : ℓ xR = ℓ' xR := by
    simp only [hℓ, hℓ']
    rw [show -Complex.I * (xR : ℂ) = (xR : ℂ) * (-Complex.I) by ring,
      show Complex.I * (xR : ℂ) = (xR : ℂ) * Complex.I by ring,
      Complex.log_ofReal_mul hxR (neg_ne_zero.2 Complex.I_ne_zero),
      Complex.log_ofReal_mul hxR Complex.I_ne_zero]
    ring
  have eL : ℓ xL - ℓ' xL = 2 * Real.pi * Complex.I := by
    simp only [hℓ, hℓ']
    rw [show -Complex.I * (xL : ℂ) = ((-xL : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show Complex.I * (xL : ℂ) = ((-xL : ℝ) : ℂ) * (-Complex.I) by push_cast; ring,
      Complex.log_ofReal_mul hr (neg_ne_zero.2 Complex.I_ne_zero),
      Complex.log_ofReal_mul hr Complex.I_ne_zero, Complex.log_I, Complex.log_neg_I]
    ring
  have h2 : ℓ xL - ℓ' xL = 0 := by linear_combination e1 - e2 + eR
  rw [eL] at h2
  have := congrArg Complex.im h2
  simp [Real.pi_ne_zero] at this

/-- **The doubled arc separates `0` from every point beyond it.** -/
theorem separates {J₀ : Set ℂ} (hcpt : IsCompact J₀) (hc : IsPreconnected J₀)
    (hH : ∀ z ∈ J₀, 0 ≤ z.im) (h0 : (0 : ℂ) ∉ J₀) {xL xR : ℝ} (hxL : xL < 0) (hxR : 0 < xR)
    (hL : (xL : ℂ) ∈ J₀) (hR : (xR : ℂ) ∈ J₀) {b : ℂ} (hb : ∀ z ∈ J₀, ‖z‖ < ‖b‖) :
    b ∉ connectedComponentIn (J₀ ∪ (starRingEnd ℂ) '' J₀)ᶜ 0 := by
  intro hmem
  have hJc : IsCompact (J₀ ∪ (starRingEnd ℂ) '' J₀) :=
    hcpt.union (hcpt.image Complex.continuous_conj)
  obtain ⟨L₁, hL₁c, hL₁⟩ := QuantumZipper.CA.Topo.hasLogOn_of_not_separates hJc hmem
  have hbJ : ∀ z ∈ J₀ ∪ (starRingEnd ℂ) '' J₀, ‖z‖ < ‖b‖ := by
    rintro z (hz | ⟨w, hw, rfl⟩)
    · exact hb z hz
    · rw [Complex.norm_conj]
      exact hb w hw
  have hb0 : b ≠ 0 := fun h => by
    have := hbJ _ (Or.inl hR)
    rw [h, norm_zero] at this
    exact absurd this (not_lt.2 (norm_nonneg _))
  have hsl : ∀ z ∈ J₀ ∪ (starRingEnd ℂ) '' J₀, 1 - z / b ∈ Complex.slitPlane := fun z hz => by
    rw [Complex.mem_slitPlane_iff]
    left
    have h1 : ‖z / b‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 hb0)]
      exact hbJ z hz
    have h2 := Complex.re_le_norm (z / b)
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  refine no_log hc hH h0 hxL hxR hL hR
    ⟨fun z => L₁ z + (Complex.log (1 - z / b) + Complex.log (-b)), ?_, fun z hz => ?_⟩
  · refine hL₁c.add (ContinuousOn.add (fun z hz => ?_) continuousOn_const)
    have hc : Continuous fun z : ℂ => 1 - z / b := continuous_const.sub (continuous_id.div_const b)
    exact (ContinuousAt.comp (g := Complex.log) (f := fun z : ℂ => 1 - z / b)
      (continuousAt_clog (hsl z hz)) hc.continuousAt).continuousWithinAt
  · have hzb : z - b ≠ 0 := fun h => by
      have := hbJ z hz
      rw [sub_eq_zero.1 h] at this
      exact lt_irrefl _ this
    rw [Complex.exp_add, Complex.exp_add, hL₁ z hz,
      Complex.exp_log (Complex.slitPlane_ne_zero (hsl z hz)), Complex.exp_log (neg_ne_zero.2 hb0)]
    field_simp
    ring

end IGBlueprint.Lib.N15_1
