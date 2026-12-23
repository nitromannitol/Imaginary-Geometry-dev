import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Order.Group

/-!
# Node 72.7, `CcpBank`: the time on the wall is increasing

A simple path `a` from `0` in the closed half-plane, and a time `φ` such that `φ` determines the value `G (a u)`. If inner points are alone, two points of the closed negative line
have different values, and the path does not run on the positive line, then `φ` is strictly increasing.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N72_7Fin.Ccb

/-- A function with the same value at the ends does not take two inner values above it only once. -/
theorem no_peak {f : ℝ → ℝ} {u₁ u₂ u₃ u₄ : ℝ} (hf : ContinuousOn f (Icc u₁ u₂)) (e : f u₁ = f u₂) (h1 : u₁ < u₄) (h2 : u₄ < u₃) (h3 : u₃ < u₂)
    (m3 : f u₁ < f u₃) (m4 : f u₁ < f u₄) (a3 : ∀ u ∈ Icc u₁ u₂, f u = f u₃ → u = u₃) (a4 : ∀ u ∈ Icc u₁ u₂, f u = f u₄ → u = u₄) : False := by
  rcases le_total (f u₄) (f u₃) with h | h
  · obtain ⟨u, hu, e1⟩ := intermediate_value_Icc' h3.le (hf.mono (Icc_subset_Icc_left (h1.trans h2).le)) (show f u₄ ∈ Icc (f u₂) (f u₃) from ⟨by rw [← e]; exact m4.le, h⟩)
    have := a4 u ⟨(h1.trans h2).le.trans hu.1, hu.2⟩ e1
    linarith [hu.1]
  · obtain ⟨u, hu, e1⟩ := intermediate_value_Icc h1.le (hf.mono (Icc_subset_Icc_right (h2.trans h3).le)) (show f u₃ ∈ Icc (f u₁) (f u₄) from ⟨m3.le, h⟩)
    have := a3 u ⟨hu.1, hu.2.trans (h2.trans h3).le⟩ e1
    linarith [hu.2]

theorem mono_time {a : ℝ → ℂ} {G : ℂ → ℂ} {φ : ℝ → ℝ} {d : ℝ} (hd : 0 < d) (ha : ContinuousOn a (Icc 0 d)) (hai : InjOn a (Icc 0 d))
    (him : ∀ u ∈ Icc 0 d, 0 ≤ (a u).im) (hφ : ContinuousOn φ (Icc 0 d)) (hφ0 : φ 0 = 0) (hφ1 : ∀ u ∈ Icc 0 d, 0 ≤ φ u)
    (hG : ∀ u ∈ Icc 0 d, ∀ u' ∈ Icc 0 d, φ u = φ u' → G (a u) = G (a u'))
    (hin : ∀ u ∈ Icc 0 d, 0 < (a u).im → ∀ u' ∈ Icc 0 d, G (a u) = G (a u') → a u' = a u)
    (hneg : ∀ u ∈ Icc 0 d, ∀ u' ∈ Icc 0 d, (a u).im = 0 → (a u').im = 0 → (a u).re ≤ 0 → (a u').re ≤ 0 → G (a u) = G (a u') → a u = a u')
    (hpos : ∀ u₁ ∈ Icc 0 d, ∀ u₂ ∈ Icc 0 d, u₁ < u₂ → ¬ ∀ u ∈ Icc u₁ u₂, (a u).im = 0 ∧ 0 < (a u).re) : StrictMonoOn φ (Icc 0 d) := by
  have key : ∀ u₁ ∈ Icc 0 d, ∀ u₂ ∈ Icc 0 d, u₁ < u₂ → φ u₁ ≠ φ u₂ := fun u₁ hu₁ u₂ hu₂ hlt e => by
    have hsub : Icc u₁ u₂ ⊆ Icc 0 d := Icc_subset_Icc hu₁.1 hu₂.2
    have alone : ∀ u ∈ Icc 0 d, 0 < (a u).im → ∀ u' ∈ Icc 0 d, φ u' = φ u → u' = u := fun u hu h0 u' hu' e1 =>
      hai hu' hu (hin u hu h0 u' hu' (hG u hu u' hu' e1.symm))
    have r1 : (a u₁).im = 0 := by
      by_contra h0
      exact hlt.ne' (alone u₁ hu₁ (lt_of_le_of_ne (him _ hu₁) (Ne.symm h0)) u₂ hu₂ e.symm)
    have r2 : (a u₂).im = 0 := by
      by_contra h0
      exact hlt.ne (alone u₂ hu₂ (lt_of_le_of_ne (him _ hu₂) (Ne.symm h0)) u₁ hu₁ e)
    -- a point of the piece in the open half-plane
    obtain ⟨u₃, hu₃, h3⟩ : ∃ u ∈ Icc u₁ u₂, 0 < (a u).im := by
      by_contra! hn
      have hr : ∀ u ∈ Icc u₁ u₂, (a u).im = 0 := fun u hu => le_antisymm (hn u hu) (him u (hsub hu))
      have hp : ∃ u ∈ Icc u₁ u₂, 0 < (a u).re := by
        by_contra! hn'
        have m1 : u₁ ∈ Icc u₁ u₂ := ⟨le_rfl, hlt.le⟩
        have m2 : u₂ ∈ Icc u₁ u₂ := ⟨hlt.le, le_rfl⟩
        exact hlt.ne (hai hu₁ hu₂ (hneg _ hu₁ _ hu₂ r1 r2 (hn' _ m1) (hn' _ m2) (hG _ hu₁ _ hu₂ e)))
      obtain ⟨u, hu, h0⟩ := hp
      have hc : ContinuousWithinAt (fun u => (a u).re) (Icc u₁ u₂) u := (Complex.continuous_re.comp_continuousOn (ha.mono hsub)) u hu
      obtain ⟨r, hr0, hr1⟩ := Metric.mem_nhdsWithin_iff.1 (hc.eventually_mem (isOpen_Ioi.mem_nhds h0))
      have hsm : ∀ s t, u₁ ≤ s → t ≤ u₂ → s < t → (∀ v ∈ Icc s t, |v - u| < r) → False := fun s t hs ht hst hv =>
        hpos s (hsub ⟨hs, hst.le.trans ht⟩) t (hsub ⟨hs.trans hst.le, ht⟩) hst fun v hv' =>
          have hv2 : v ∈ Icc u₁ u₂ := ⟨hs.trans hv'.1, hv'.2.trans ht⟩
          ⟨hr v hv2, hr1 ⟨by rw [Metric.mem_ball, Real.dist_eq]; exact hv v hv', hv2⟩⟩
      rcases hu.2.lt_or_eq with h4 | h4
      · refine hsm u (min u₂ (u + r / 2)) hu.1 (min_le_left _ _) (lt_min h4 (by linarith)) fun v hv => ?_
        rw [abs_of_nonneg (by linarith [hv.1])]; linarith [hv.2.trans (min_le_right _ _)]
      · refine hsm (max u₁ (u - r / 2)) u (le_max_left _ _) hu.2 (max_lt (h4 ▸ hlt) (by linarith)) fun v hv => ?_
        rw [abs_of_nonpos (by linarith [hv.2])]; linarith [(le_max_right _ _).trans hv.1]
    have h31 : u₁ < u₃ := hu₃.1.lt_of_ne fun h => by rw [← h, r1] at h3; exact lt_irrefl _ h3
    have h32 : u₃ < u₂ := hu₃.2.lt_of_ne fun h => by rw [h, r2] at h3; exact lt_irrefl _ h3
    have hφ' := hφ.mono hsub
    have hne : φ u₃ ≠ φ u₁ := fun h => h31.ne (alone u₃ (hsub hu₃) h3 u₁ hu₁ h.symm)
    have hnb : Icc u₁ u₂ ∈ 𝓝 u₃ := Icc_mem_nhds h31 h32
    have hac : ContinuousAt (fun u => (a u).im) u₃ := ((Complex.continuous_im.comp_continuousOn (ha.mono hsub)) u₃ hu₃).continuousAt hnb
    have hfc : ContinuousAt φ u₃ := (hφ' u₃ hu₃).continuousAt hnb
    have e4 : ∀ᶠ u in 𝓝[<] u₃, 0 < (a u).im := (hac.eventually_mem (isOpen_Ioi.mem_nhds h3)).filter_mono nhdsWithin_le_nhds
    have e5 : ∀ᶠ u in 𝓝[<] u₃, u ∈ Ioo u₁ u₃ := Ioo_mem_nhdsLT h31
    rcases hne.lt_or_gt with h | h
    · have e6 : ∀ᶠ u in 𝓝[<] u₃, φ u < φ u₁ := (hfc.eventually_mem (isOpen_Iio.mem_nhds h)).filter_mono nhdsWithin_le_nhds
      obtain ⟨u₄, h4, h5, h6⟩ := (e4.and (e5.and e6)).exists
      refine no_peak (f := fun u => -φ u) (u₁ := u₁) (u₂ := u₂) hφ'.neg (by rw [e]) h5.1 h5.2 h32 (neg_lt_neg h) (neg_lt_neg h6) (fun u hu e' => ?_) fun u hu e' => ?_
      · exact alone u₃ (hsub hu₃) h3 u (hsub hu) (neg_injective e')
      · exact alone u₄ (hsub ⟨h5.1.le, h5.2.le.trans h32.le⟩) h4 u (hsub hu) (neg_injective e')
    · have e6 : ∀ᶠ u in 𝓝[<] u₃, φ u₁ < φ u := (hfc.eventually_mem (isOpen_Ioi.mem_nhds h)).filter_mono nhdsWithin_le_nhds
      obtain ⟨u₄, h4, h5, h6⟩ := (e4.and (e5.and e6)).exists
      refine no_peak hφ' e h5.1 h5.2 h32 h h6 (fun u hu e' => ?_) fun u hu e' => ?_
      · exact alone u₃ (hsub hu₃) h3 u (hsub hu) e'
      · exact alone u₄ (hsub ⟨h5.1.le, h5.2.le.trans h32.le⟩) h4 u (hsub hu) e'
  have hinj : InjOn φ (Icc 0 d) := fun u hu u' hu' e => by
    rcases lt_trichotomy u u' with h | h | h
    · exact absurd e (key u hu u' hu' h)
    · exact h
    · exact absurd e.symm (key u' hu' u hu h)
  exact hφ.strictMonoOn_of_injOn_Icc hd.le (by rw [hφ0]; exact hφ1 d ⟨hd.le, le_rfl⟩) hinj

end IGBlueprint.Lib.N72_7Fin.Ccb
