import IGBlueprint.Lib.N79_1FedPtaFar

/-!
# Part O1a of `LateDoorS` (node 79.1): the root is on the tip side of the contact

`tip_side`: the path of a cap starts at `0`. If it runs, around its time at the real point `x₀`, along a line of a small half disc, then the root of this line is on the side of `x₀` on
which `0` is.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N79_1FedPta

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Fed.Cha (Good bk bk_left bk_spec real_mem)
open IGBlueprint.Lib.N79_1Clo (InHalf)

variable {γ : ℝ → ℂ} {τ R : ℝ} {Ψ : ℂ → ℂ} {x₁ δ c' ε' : ℝ} {L : Curve} {y x₀ ξ t₁ t₂ : ℝ}

/-- The path of a cap: a simple curve in the closed upper half-plane from `0` to the circle of radius `R`. -/
structure Path (γ : ℝ → ℂ) (R : ℝ) : Prop where
  cont : ContinuousOn γ (Icc 0 1)
  inj : InjOn γ (Icc 0 1)
  im : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ (γ t).im
  start : γ 0 = 0
  lt : ∀ t ∈ Ico (0:ℝ) 1, ‖γ t‖ < R
  fin : ‖γ 1‖ = R

/-- **The root is on the tip side.** -/
theorem tip_side (P : Path γ R) (h : Good Ψ x₁ δ) (hε : 0 < ε') (hcov : ∀ ζ : ℂ, ‖ζ + c'‖ < 2 * ε' → ζ ∈ Ψ '' ball (x₁ : ℂ) δ) (hL : InHalf c' ε' y L)
    (hend : ∀ z : ℂ, L.run 1 = pt z → ‖z + c'‖ = ε') (hx : γ τ = x₀) (hx0 : x₀ ≠ 0) (hx₁ : |x₀ - x₁| < δ) (hξ : Ψ x₀ = ξ)
    (l0 : 0 ≤ t₁) (l1 : t₁ < τ) (l2 : τ < t₂) (l3 : t₂ ≤ 1) (hin : ∀ s ∈ Icc t₁ t₂, γ s ∈ ball (x₁ : ℂ) δ)
    (hs : (Curve.ofFun fun u => pt (Ψ (γ (t₁ + (t₂ - t₁) * u)))).subarc L) : 0 < x₀ * (ξ + y) := by
  have hd : 0 < t₂ - t₁ := by linarith
  have hT : Icc t₁ t₂ ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc l0 l3
  have haff : MapsTo (fun u : ℝ => t₁ + (t₂ - t₁) * u) (Icc 0 1) (Icc t₁ t₂) := fun u hu => ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have mτ : τ ∈ Icc t₁ t₂ := ⟨l1.le, l2.le⟩
  have hτ : τ ∈ Ioo (0:ℝ) 1 := ⟨l0.trans_lt l1, l2.trans_le l3⟩
  -- the clock of the arc in the line
  obtain ⟨F, f1, f2, f3, f4⟩ := N79_1Fed.Taf.line_clock (OnePoint.continuous_coe.comp_continuousOn (h.cht.diff.continuousOn.comp
    ((P.cont.mono hT).comp (by fun_prop) haff) fun u hu => hin _ (haff hu))) (fun a ha b hb e => by
      have e1 := P.inj (hT (haff ha)) (hT (haff hb)) (h.cht.inj (hin _ (haff ha)) (hin _ (haff hb)) (OnePoint.coe_injective e))
      exact mul_left_cancel₀ hd.ne' (add_left_cancel e1)) hL.simple hs
  have hdiv : MapsTo (fun t => (t - t₁) / (t₂ - t₁)) (Icc t₁ t₂) (Icc 0 1) := fun t ht =>
    ⟨div_nonneg (by linarith [ht.1]) hd.le, (div_le_one hd).2 (by linarith [ht.2])⟩
  set φ : ℝ → ℝ := fun t => F ((t - t₁) / (t₂ - t₁)) with hφ
  have φc : ContinuousOn φ (Icc t₁ t₂) := f1.comp (by fun_prop) hdiv
  have φm : StrictMonoOn φ (Icc t₁ t₂) := fun a ha b hb hab => f2 (hdiv ha) (hdiv hb) (div_lt_div_of_pos_right (by linarith) hd)
  have φi : MapsTo φ (Icc t₁ t₂) (Icc 0 1) := fun t ht => f3 (hdiv ht)
  have φe : ∀ t ∈ Icc t₁ t₂, L.run (φ t) = pt (Ψ (γ t)) := fun t ht => by
    refine (f4 _ (hdiv ht)).trans ?_
    show pt (Ψ (γ (t₁ + (t₂ - t₁) * ((t - t₁) / (t₂ - t₁))))) = _
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  have hφτ : φ τ ∈ Ioo (0:ℝ) 1 := ⟨(φi ⟨le_rfl, (l1.trans l2).le⟩).1.trans_lt (φm ⟨le_rfl, (l1.trans l2).le⟩ mτ l1),
    (φm mτ ⟨(l1.trans l2).le, le_rfl⟩ l2).trans_le (φi ⟨(l1.trans l2).le, le_rfl⟩).2⟩
  obtain ⟨b, b1, b2, H'⟩ := line_way h hε hcov hL hend hφτ hx₁ (by rw [φe τ mτ, hx])
  have hR : 0 < R := by have := P.lt 0 ⟨le_rfl, one_pos⟩; rw [P.start, norm_zero] at this; exact this
  have hxR : |x₀| < R := by
    have := P.lt τ ⟨hτ.1.le, hτ.2⟩
    rwa [hx, norm_real, Real.norm_eq_abs] at this
  have H : Way γ τ 0 x₀ := ⟨P.cont, P.inj, P.im, hτ, by rw [P.start, ofReal_zero], hx,
    far_disc hR P.fin (fun t ht => P.lt t ⟨ht.1, ht.2.trans_lt hτ.2⟩) (by simpa using hR) hxR⟩
  have e : ∀ t ∈ Icc t₁ t₂, γ t = bk Ψ x₁ δ (value (L.run (φ t))) := fun t ht => by
    rw [φe t ht]; exact (bk_left h (hin t ht)).symm
  -- the root is not the contact
  have hne : b ≠ x₀ := fun e' => by
    have h1 := H'.inj (Ioo_subset_Icc_self hφτ) ⟨le_rfl, zero_le_one⟩ (H'.hit.trans (by rw [← e']; exact H'.start.symm))
    exact hφτ.1.ne' h1
  have hI : ∀ {t : ℝ}, |t - x₁| < δ → t ∈ Ioo (x₁ - δ) (x₁ + δ) := fun {t} ht => ⟨by linarith [(abs_lt.1 ht).1], by linarith [(abs_lt.1 ht).2]⟩
  have hm : ∀ {s t : ℝ}, |s - x₁| < δ → |t - x₁| < δ → s < t → (Ψ s).re < (Ψ t).re := fun hs ht hst => good_mono h (hI hs) (hI ht) hst
  have rb : (Ψ b).re = -y := by rw [b2, ofReal_re]
  have rx : (Ψ x₀).re = ξ := by rw [hξ, ofReal_re]
  rcases lt_or_gt_of_ne hx0 with h0 | h0
  · have hlt : x₀ < b := (lt_or_gt_of_ne hne).resolve_left fun hbx => no_between H H' l0 l1 l2 l3 φc φm φi rfl e (Or.inr ⟨hbx, h0⟩)
    have := hm hx₁ b1 hlt
    exact mul_pos_of_neg_of_neg h0 (by linarith)
  · have hlt : b < x₀ := (lt_or_gt_of_ne hne).resolve_right fun hbx => no_between H H' l0 l1 l2 l3 φc φm φi rfl e (Or.inl ⟨h0, hbx⟩)
    have := hm b1 hx₁ hlt
    exact mul_pos h0 (by linarith)

end IGBlueprint.Lib.N79_1FedPta
