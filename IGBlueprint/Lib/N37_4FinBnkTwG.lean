import IGBlueprint.Lib.N37_4FinBnkTwF
import IGBlueprint.Lib.N37_4FinBnkIdxA
import IGBlueprint.Lib.N37_4FinTipInl

/-!
# Node 37.4: `LensFit` is proved

The map `ψ` of `Cix.Fits.lens` is an edge map on `(-1, 1)` which fixes the origin, so it is a cap chart and an inlay of the nest of the index. Its
extension is the transition map, and the image of the closed outer cap is in the inner cap of a large nest.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_5Fin
open QuantumZipper (H)
open IGBlueprint.Lib.N27_1Fin (hat hat_up kcap kcap_region closure_kcap CapChart S0)
open IGBlueprint.Lib.N28_2P2 (Inlay launchOf mem_closure_points)

theorem hi_eq : Hi ⊆ S0 1 := by
  rintro z (h | ⟨h1, h2⟩)
  · exact Or.inl h
  · refine Or.inr ?_
    rw [mem_ball_zero_iff, show z = ((z.re : ℝ) : ℂ) from Complex.ext rfl (by simp [h1]), Complex.norm_real, Real.norm_eq_abs]; exact h2

/-- **A nest around the image of a closed cap.** -/
theorem nest_around {ψ k : ℂ → ℂ} (C : CapChart ψ 1 k) {S : Set ℂ} (hS : IsCompact S) (hSi : S ⊆ Hi) :
    ∃ N' : Nest, N'.valid ∧ ∀ z ∈ S, pt (hat ψ k z) ∈ onSphere N'.inner.inside ∪ realPt '' Ioo N'.inner.l N'.inner.r := by
  have h1 : ∀ z ∈ S, 0 ≤ (hat ψ k z).im := fun z hz => by
    rcases hSi hz with h | ⟨h, h2⟩
    · rw [hat_up h]; exact (show 0 < (ψ z).im from C.maps h).le
    · rw [show z = ((z.re : ℝ) : ℂ) from Complex.ext rfl (by simp [h]), C.hat_real (abs_lt.1 h2), Complex.ofReal_im]
  have hQ : IsCompact (hat ψ k '' S) := hS.image_of_continuousOn fun z hz => (C.analyticAt (hi_eq (hSi hz))).continuousAt.continuousWithinAt
  obtain ⟨R, hR, hb⟩ := hQ.isBounded.subset_ball_lt 0 0
  have h2 : ∀ w ∈ hat ψ k '' S, |w.re| < R := fun w hw => (Complex.abs_re_le_norm w).trans_lt (mem_ball_zero_iff.1 (hb hw))
  obtain ⟨m, hm, hK⟩ := N28_2P5.exists_height hQ (by rintro _ ⟨z, hz, rfl⟩; exact h1 z hz) hR fun w hw _ => h2 w hw
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨kn m (R + 1) (R + 2) (R + 3), kn_valid hm' (by linarith) (by linarith) (by linarith), fun z hz => ?_⟩
  have h3 := (hK _ (mem_image_of_mem _ hz)).1
  rw [closure_kcap hm' hR] at h3
  rcases (h1 z hz).eq_or_lt with h4 | h4
  · refine Or.inr ⟨(hat ψ k z).re, ?_, congrArg pt (Complex.ext rfl (by simp [← h4]))⟩
    have h5 := abs_lt.1 (h2 _ (mem_image_of_mem _ hz))
    exact ⟨show -(R + 1) < _ by linarith [h5.1], show _ < R + 1 by linarith [h5.2]⟩
  · refine Or.inl ?_
    rw [show onSphere (kn m (R + 1) (R + 2) (R + 3)).inner.inside = pt '' kcap m (R + 1) from (kcap_region hm' (by linarith)).onS]
    exact mem_image_of_mem _ ⟨h4, by nlinarith [h3.2]⟩

/-- **The lens which contains the outer cap.** -/
theorem lensFit : LensFit := by
  intro e hl p θ b hP i hk h w₁ w₂ hw s₀ t₀ La
  obtain ⟨l, ψ, h1, h3, hen, d1, d2, d3, hval, hreal, hz⟩ := h.lens hk hl La hP
  have E : Edge ψ (Ioo (-1) 1) := ⟨isOpen_Ioo, ordConnected_Ioo, d1, d2, d3, fun x hx => by
    obtain ⟨y, hy⟩ := hreal x hx
    have := (Complex.continuous_im.tendsto _).comp hy
    rwa [Complex.ofReal_im] at this⟩
  obtain ⟨k, C⟩ := edge_cap one_pos E hz
  have hN := hk.valid
  obtain ⟨β, I⟩ := cap_inlay C hN (hk.outer_hi.trans hi_eq)
  have hA := I.valid hN (image_subset_iff.2 d3) hw
  obtain ⟨N', hN', hm⟩ := nest_around C hk.outer_cpt hk.outer_hi
  refine ⟨l, N', atInfinity (hat ψ k), β, h1, h3, hen, hN', hA, I.flat, fun x hx => ?_, fun z hz => ?_⟩
  · obtain ⟨h4, h5⟩ := mem_closure_points hN.2.2.1 hx
    rw [← h4]; exact hm _ h5
  · show cexp (l.liftMap (value (pt (hat ψ k z)))) = i.phi e z
    have hzH := hk.outer_up hz
    rw [show value (pt (hat ψ k z)) = hat ψ k z from rfl, hat_up hzH, hval z hzH, Cix.exp_lg]

end IGBlueprint.Lib.N37_4Fin
