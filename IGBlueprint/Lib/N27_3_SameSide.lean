import IGBlueprint.Arrivals
import IGBlueprint.Lib.N27_3_TwoEnds

/-! 27.3/03: two straightenings of the same local arc have the same sides. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

theorem same_side {a : Passage} {s : ℝ} (h : a.localArc s)
    {F G : Flattening} (hf : F.straight a s) (hg : G.straight a s) :
    ∃ C : ℝ, (∀ᶠ u in 𝓝[>] s, G.L (a.pos s) (a.pos u) - F.L (a.pos s) (a.pos u) = C) ∧
      ∀ᶠ z in 𝓝 (a.pos s),
        ((F.F z).im < 0 ↔ (G.F z).im < 0) ∧ (0 < (F.F z).im ↔ 0 < (G.F z).im) ∧
        ((F.F z).im ≠ 0 → G.L z (a.pos s) - F.L z (a.pos s) =
          C + ((-G.F z).arg - (-F.F z).arg)) := by
  obtain ⟨l, r, hls, hsr, hac, him, C, hC, hz⟩ := two_ends h hf hg
  refine ⟨C, hC, ?_⟩
  have hfP := hf.1
  have hgP := hg.1
  have hf0 := hf.2.1
  have hg0 := hg.2.1
  filter_upwards [hz] with z ⟨h1, h2, h3⟩
  by_cases h0 : (F.F z).im = 0
  · have h0' := h3.1 h0
    exact ⟨by rw [h0, h0'], by rw [h0, h0'], fun hne => absurd h0 hne⟩
  have h0' : (G.F z).im ≠ 0 := fun e => h0 (h3.2 e)
  have hlm : l ∈ Icc l r := ⟨le_rfl, (hls.trans hsr).le⟩
  have hsm : s ∈ Icc l r := ⟨hls.le, hsr.le⟩
  have sl : ∀ H : Flattening, (H.F z).im ≠ 0 → ∀ p : ℂ, (H.F p).im = 0 →
      H.F p - H.F z ∈ Complex.slitPlane := fun H hz p hp =>
    Complex.mem_slitPlane_iff.2 (Or.inr (by rw [Complex.sub_im, hp, zero_sub]; simpa using hz))
  have move : ∀ t₀ t₁ : ℝ, t₀ ∈ Icc l r → t₁ ∈ Icc l r →
      G.L z (a.pos t₁) - F.L z (a.pos t₁) -
        ((G.F (a.pos t₁) - G.F z).arg - (F.F (a.pos t₁) - F.F z).arg) =
      G.L z (a.pos t₀) - F.L z (a.pos t₀) -
        ((G.F (a.pos t₀) - G.F z).arg - (F.F (a.pos t₀) - F.F z).arg) := by
    intro t₀ t₁ ht₀ ht₁
    have hm : ∀ θ : unitInterval, t₀ + (θ : ℝ) * (t₁ - t₀) ∈ Icc l r := fun θ =>
      (convex_Icc l r).add_smul_sub_mem ht₀ ht₁ θ.2
    have cy : Continuous fun θ : unitInterval => a.pos (t₀ + (θ : ℝ) * (t₁ - t₀)) :=
      hac.comp_continuous (by fun_prop) hm
    have m := move_pair hfP hgP (x := fun _ => z) continuous_const cy
      (fun θ => sl F h0 _ (him _ (hm θ)).1) (fun θ => sl G h0' _ (him _ (hm θ)).2)
    simpa only [Set.Icc.coe_one, Set.Icc.coe_zero, one_mul, zero_mul, add_zero,
      add_sub_cancel] using m
  have hr : r ∈ Icc l r := ⟨(hls.trans hsr).le, le_rfl⟩
  have es : G.L z (a.pos s) - F.L z (a.pos s) -
      ((G.F (a.pos s) - G.F z).arg - (F.F (a.pos s) - F.F z).arg) = C :=
    (move r s hr hsm).trans h2
  have el : G.L z (a.pos l) - F.L z (a.pos l) -
      ((G.F (a.pos l) - G.F z).arg - (F.F (a.pos l) - F.F z).arg) = C :=
    (move s l hsm hlm).trans es
  have hne : a.pos l ≠ z := fun e => h0 (by rw [← e]; exact (him l hlm).1)
  have sF := (hfP.2 (a.pos l) (mem_univ _) z (mem_univ _) hne).2
  have sG := (hgP.2 (a.pos l) (mem_univ _) z (mem_univ _) hne).2
  set W := F.F z - F.F (a.pos l) with hW
  set V := G.F z - G.F (a.pos l) with hV
  have hWi : W.im = (F.F z).im := by rw [hW, Complex.sub_im, (him l hlm).1, sub_zero]
  have hVi : V.im = (G.F z).im := by rw [hV, Complex.sub_im, (him l hlm).2, sub_zero]
  have eW : F.F (a.pos l) - F.F z = -W := by rw [hW, neg_sub]
  have eV : G.F (a.pos l) - G.F z = -V := by rw [hV, neg_sub]
  have key : (-V).arg - V.arg = (-W).arg - W.arg := by
    rw [eW, eV, ← sG, ← sF] at el
    linarith [h1]
  have sign : (0 < (F.F z).im → 0 < (G.F z).im) ∧ ((F.F z).im < 0 → (G.F z).im < 0) := by
    constructor
    · intro p
      refine lt_of_le_of_ne (not_lt.1 fun q => ?_) h0'.symm
      rw [← hWi] at p
      rw [← hVi] at q
      rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos p,
        Complex.arg_neg_eq_arg_add_pi_of_im_neg q] at key
      linarith [Real.pi_pos]
    · intro p
      refine lt_of_le_of_ne (not_lt.1 fun q => ?_) h0'
      rw [← hWi] at p
      rw [← hVi] at q
      rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg p,
        Complex.arg_neg_eq_arg_sub_pi_of_im_pos q] at key
      linarith [Real.pi_pos]
  refine ⟨⟨sign.2, fun q => ?_⟩, ⟨sign.1, fun q => ?_⟩, fun _ => ?_⟩
  · rcases lt_or_gt_of_ne h0 with p | p
    · exact p
    · exact absurd (sign.1 p) (not_lt.2 q.le)
  · rcases lt_or_gt_of_ne h0 with p | p
    · exact absurd (sign.2 p) (not_lt.2 q.le)
    · exact p
  · have hg0s : G.F (a.pos s) = 0 := hg0
    rw [hg0s, hf0, zero_sub, zero_sub] at es
    linarith

end IGBlueprint.Lib.N27_3
