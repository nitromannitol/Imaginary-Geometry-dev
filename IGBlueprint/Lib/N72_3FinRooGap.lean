import IGBlueprint.Lib.N72_3FinRooDefs
import IGBlueprint.Lib.N56_4FinAsm

/-!
# Node 72.3: `GapStep`: the collisions of the reciprocal path

`gapStep`: a collision of the reciprocal path at which the gap decreases to zero is a time at which the gap of the ray is a full turn.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_3Fin.Roo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N45_1Fin (drv)

theorem cis_im (x : ℝ) : (cis x).im = Real.sin x := by unfold cis; rw [Complex.exp_ofReal_mul_I_im]
theorem cis_re (x : ℝ) : (cis x).re = Real.cos x := by unfold cis; rw [Complex.exp_ofReal_mul_I_re]

theorem gapStep : GapStep := by
  intro e j t hs ⟨h1, s, hst, h2⟩
  have hgap : ∀ u : ℝ, (-e.U u + j * fullTurn) - (-e.V u + j * fullTurn) = e.X u := fun u => by unfold PlaneRay.V; ring
  have hV : ∀ u : ℝ≥0, (e.inward 0).V 0 u - (e.inward 0).W u = -e.X u := fun u => by simp [PlaneRay.inward]
  have hXc : Continuous e.X := by
    have : e.X = fun u => (-e.U u + j * fullTurn) - (-e.V u + j * fullTurn) := funext fun u => (hgap u).symm
    rw [this]
    exact (continuousOn_univ.1 hs.1.1).sub (continuousOn_univ.1 hs.1.2.1)
  have hI : ∀ u, e.X u ∈ Icc 0 fullTurn := fun u => hgap u ▸ (hs.1.2.2 u (mem_univ u)).1
  have hft : fullTurn = 2 * π := rfl
  refine ⟨?_, ?_⟩
  · have h3 : cis (-e.X t) = 1 := by
      have h4 : (e.inward 0).V 0 t = -e.X t + (e.inward 0).W t := by linarith [hV t]
      have h5 : cis (-e.X t + (e.inward 0).W t) = cis (-e.X t) * cis ((e.inward 0).W t) := by
        unfold cis; rw [← Complex.exp_add]; push_cast; ring_nf
      rw [h4, h5] at h1
      exact mul_right_cancel₀ (N56_1Fin.cis_ne _) (h1.trans (one_mul _).symm)
    have h4 : Real.cos (e.X t) = 1 := by rw [← Real.cos_neg, ← cis_re, h3]; simp
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h4
    have h5 := hI t
    rw [← hn, hft] at h5
    have hp := Real.two_pi_pos
    have h6 : 0 ≤ n := by
      by_contra h; push Not at h
      have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      nlinarith [h5.1]
    have h7 : n ≤ 1 := by
      by_contra h; push Not at h
      have : (2 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith [h5.2]
    interval_cases n
    · exfalso
      have h8 : e.X t = 0 := by rw [← hn]; simp
      have h9 : ∀ᶠ u : ℝ≥0 in 𝓝[<] t, e.X u < π := by
        have : Tendsto (fun u : ℝ≥0 => e.X u) (𝓝 t) (𝓝 0) := by
          rw [← h8]; exact (hXc.comp NNReal.continuous_coe).tendsto t
        exact nhdsWithin_le_nhds (this.eventually (Iio_mem_nhds Real.pi_pos))
      have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, hst⟩
      obtain ⟨u, h10, h11⟩ := (h9.and (Ioo_mem_nhdsLT hst)).exists
      have h12 := h2 u h11
      rw [hV, cis_im, Real.sin_neg] at h12
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi (hI u).1 h10.le]
    · rw [← hn, hft]; simp
  · obtain ⟨n, hW⟩ := N56_4Fin.inward_drv e j
    refine ⟨n - j, ?_⟩
    funext u
    show (e.inward 0).W (t + u) = _
    rw [hW]
    show drv _ 0 (t + u) + fullTurn * ((n - j : ℤ) : ℝ) = drv _ t u + _
    unfold drv
    push_cast
    rw [zero_add]

end IGBlueprint.Lib.N72_3Fin.Roo
