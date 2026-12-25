import IGBlueprint.Lib.N19_4FinRim
import IGBlueprint.Lib.N47_2FinWalDet
import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76QuantumData

/-!
# Piece 28.C1, A: a simple curve is determined by the region on one of its sides

`range_sub_right`, `range_sub_left`: two proper simple curves from `0` in the closed half-plane with the same right (left) side have the
same points. Near an inner point of an interval of `ℝ_+` which the curve runs along, the half-plane is on its left.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace MoT.S28C1

open InteractingSLE (leftSideOf rightSideOf)
open InteractingSLE.Supp9B
open InteractingSLE.AuditFix.Frontier

local notation "QH" => QuantumZipper.H

variable {γ Γ : ℝ≥0 → ℂ}

theorem half_ball_left (hγ : IsProperCurve γ) (h0 : γ 0 = 0) {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hxγ : (x : ℂ) ∈ range γ)
    (hb : ∀ z ∈ Metric.ball (x : ℂ) δ, z ∈ range γ → z.im = 0) :
    Metric.ball (x : ℂ) (min δ x) ∩ QH ⊆ leftSideOf (range γ) := by
  have h0' : (γ 0).im = 0 := by rw [h0]; rfl
  have hr0 : (γ 0).re = 0 := by rw [h0]; rfl
  have hd : 0 < min δ x := lt_min hδ hx
  have hre : ∀ z ∈ Metric.ball (x : ℂ) (min δ x), 0 < z.re := fun z hz => by
    have h1 := (Complex.abs_re_le_norm (z - x)).trans_lt (mem_ball_iff_norm.1 hz)
    rw [Complex.sub_re, Complex.ofReal_re] at h1
    have := (abs_lt.1 h1).1; have := min_le_right δ x; linarith
  obtain ⟨y, hyb, hyL⟩ := mem_closure_iff.1 (seedRayClosure_subset_closure_leftSide hγ h0' (Or.inl hxγ)) _ Metric.isOpen_ball
    (Metric.mem_ball_self hd)
  have hdis := Set.disjoint_left.1 (disjoint_leftSide_rightSide hγ h0')
  have hys : y ∉ InteractingSLE.seedRayClosure γ := connectedComponentIn_subset _ _ hyL
  have hyH : 0 < y.im := by
    by_contra hn
    rcases (not_lt.1 hn).lt_or_eq with h | h
    · exact hdis hyL (lowerRight_subset_rightSide hγ.2.2.1 h0' ⟨by rw [hr0]; exact hre y hyb, h⟩)
    · have e := ofReal_re_of_im_eq_zero h
      refine hdis hyL (e ▸ InteractingSLE.RLC.ofReal_mem_rightSide hγ.2.2.1 h0' (by rw [hr0]; exact hre y hyb) (e.symm ▸ hys))
  have hsub : Metric.ball (x : ℂ) (min δ x) ∩ QH ⊆ (InteractingSLE.seedRayClosure γ)ᶜ := by
    rintro z ⟨hz, hzH⟩ (h | ⟨h, -⟩)
    · exact (ne_of_gt (show 0 < z.im from hzH)) (hb z (Metric.ball_subset_ball (min_le_left _ _) hz) h)
    · rw [hr0] at h; exact (hre z hz).ne' h
  have hy : y ∈ Metric.ball (x : ℂ) (min δ x) ∩ QH := ⟨hyb, hyH⟩
  have hcomp := (InteractingSLE.HalfPlaneSep.isPreconnected_ball_inter_H (x : ℂ) (min δ x)).subset_connectedComponentIn hy hsub
  have hL : leftSide γ = connectedComponentIn (InteractingSLE.seedRayClosure γ)ᶜ y := connectedComponentIn_eq hyL
  intro z hz
  exact InteractingSLE.Theorem14.SB.leftSide_inter_H_subset_leftSideOf hγ h0 ⟨hL ▸ hcomp hz, hz.2⟩

theorem half_ball_right (hγ : IsProperCurve γ) (h0 : γ 0 = 0) {x δ : ℝ} (hx : x < 0) (hδ : 0 < δ) (hxγ : (x : ℂ) ∈ range γ)
    (hb : ∀ z ∈ Metric.ball (x : ℂ) δ, z ∈ range γ → z.im = 0) :
    Metric.ball (x : ℂ) (min δ (-x)) ∩ QH ⊆ rightSideOf (range γ) := by
  have h0' : (γ 0).im = 0 := by rw [h0]; rfl
  have hr0 : (γ 0).re = 0 := by rw [h0]; rfl
  have hd : 0 < min δ (-x) := lt_min hδ (neg_pos.2 hx)
  have hre : ∀ z ∈ Metric.ball (x : ℂ) (min δ (-x)), z.re < 0 := fun z hz => by
    have h1 := (Complex.abs_re_le_norm (z - x)).trans_lt (mem_ball_iff_norm.1 hz)
    rw [Complex.sub_re, Complex.ofReal_re] at h1
    have := (abs_lt.1 h1).2; have := min_le_right δ (-x); linarith
  obtain ⟨y, hyb, hyL⟩ := mem_closure_iff.1 (seedRayClosure_subset_closure_rightSide hγ h0' (Or.inl hxγ)) _ Metric.isOpen_ball
    (Metric.mem_ball_self hd)
  have hdis := Set.disjoint_right.1 (disjoint_leftSide_rightSide hγ h0')
  have hys : y ∉ InteractingSLE.seedRayClosure γ := connectedComponentIn_subset _ _ hyL
  have hyH : 0 < y.im := by
    by_contra hn
    rcases (not_lt.1 hn).lt_or_eq with h | h
    · exact hdis hyL (lowerLeft_subset_leftSide hγ.2.2.1 h0' ⟨by rw [hr0]; exact hre y hyb, h⟩)
    · have e := ofReal_re_of_im_eq_zero h
      refine hdis hyL (e ▸ ofReal_mem_leftSide hγ.2.2.1 h0' (by rw [hr0]; exact hre y hyb) (e.symm ▸ hys))
  have hsub : Metric.ball (x : ℂ) (min δ (-x)) ∩ QH ⊆ (InteractingSLE.seedRayClosure γ)ᶜ := by
    rintro z ⟨hz, hzH⟩ (h | ⟨h, -⟩)
    · exact (ne_of_gt (show 0 < z.im from hzH)) (hb z (Metric.ball_subset_ball (min_le_left _ _) hz) h)
    · rw [hr0] at h; exact (hre z hz).ne h
  have hy : y ∈ Metric.ball (x : ℂ) (min δ (-x)) ∩ QH := ⟨hyb, hyH⟩
  have hcomp := (InteractingSLE.HalfPlaneSep.isPreconnected_ball_inter_H (x : ℂ) (min δ (-x))).subset_connectedComponentIn hy hsub
  have hL : rightSide γ = connectedComponentIn (InteractingSLE.seedRayClosure γ)ᶜ y := connectedComponentIn_eq hyL
  intro z hz
  exact InteractingSLE.Theorem14.SB.rightSide_inter_H_subset_rightSideOf hγ h0 ⟨hL ▸ hcomp hz, hz.2⟩

/-- A point of `γ` off `Γ` in a run of `γ` along the real line. -/
theorem real_run (hγ : IsProperCurve γ) (h0 : γ 0 = 0) (hΓ : IsProperCurve Γ) (hH : ∀ z ∈ range γ, z ∈ QH → z ∈ range Γ) {t₀ : ℝ≥0}
    (ht : γ t₀ ∉ range Γ) : ∃ (x δ : ℝ), 0 < δ ∧ x ≠ 0 ∧ (x : ℂ) ∈ range γ ∧ (x : ℂ) ∉ range Γ ∧
      (∀ z ∈ Metric.ball (x : ℂ) δ, z ∈ range γ → z.im = 0) ∧ Metric.ball (x : ℂ) δ ∩ range Γ = ∅ := by
  have hcΓ : IsClosed (range Γ) := by rw [← image_univ]; exact isClosed_image hΓ isClosed_univ
  have ho : IsOpen (γ ⁻¹' (range Γ)ᶜ) := hcΓ.isOpen_compl.preimage hγ.1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho t₀ ht
  have hreal : ∀ t ∈ Metric.ball t₀ ε, (γ t).im = 0 := fun t ht => by
    by_contra hn
    exact hball ht (hH _ ⟨t, rfl⟩ (lt_of_le_of_ne (hγ.2.2.1 t) (Ne.symm hn)))
  obtain ⟨t₁, h1, h2⟩ : ∃ t₁ ∈ Metric.ball t₀ ε, t₁ ≠ 0 := by
    refine ⟨t₀ + (ε / 2).toNNReal, ?_, ?_⟩
    · rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left, Real.coe_toNNReal _ (by linarith),
        abs_of_pos (by linarith)]; linarith
    · exact (lt_of_lt_of_le (Real.toNNReal_pos.2 (by linarith)) le_add_self).ne'
  have e := ofReal_re_of_im_eq_zero (hreal t₁ h1)
  have hfar : γ t₁ ∉ γ '' (Metric.ball t₀ ε)ᶜ := by
    rintro ⟨s, hs, hst⟩; exact hs (hγ.2.1 hst ▸ h1)
  obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 ((isClosed_image hγ Metric.isOpen_ball.isClosed_compl).union hcΓ).isOpen_compl (γ t₁)
    (fun h => h.elim hfar (hball h1))
  refine ⟨(γ t₁).re, δ, hδ, fun h => h2 (hγ.2.1 ?_), ⟨t₁, e.symm⟩, by rw [e]; exact hball h1, fun z hz => ?_, ?_⟩
  · rw [h0, ← e, h]; rfl
  · rintro ⟨t, rfl⟩
    rw [e] at hz
    by_contra hn
    exact hδs hz (Or.inl ⟨t, fun h => hn (hreal t h), rfl⟩)
  · rw [e]; exact eq_empty_of_forall_notMem fun z hz => hδs hz.1 (Or.inr hz.2)

theorem ball_point (x : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ w, w ∈ Metric.ball (x : ℂ) δ ∩ QH := by
  refine ⟨x + (δ / 2 : ℝ) * Complex.I, ?_, ?_⟩
  · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]; linarith
  · show 0 < (_ : ℂ).im
    simp; linarith

theorem off_of_right {A : Set ℂ} {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hb : Metric.ball (x : ℂ) δ ∩ A = ∅) :
    Metric.ball (x : ℂ) δ ∩ QH ⊆ rightSideOf A := fun _ hw =>
  mem_sideOf_of_mem_half_ball (I := Ioi 0) hx (fun h => (eq_empty_iff_forall_notMem.1 hb) _ ⟨Metric.mem_ball_self hδ, h⟩) hδ hb hw

theorem off_of_left {A : Set ℂ} {x δ : ℝ} (hx : x < 0) (hδ : 0 < δ) (hb : Metric.ball (x : ℂ) δ ∩ A = ∅) :
    Metric.ball (x : ℂ) δ ∩ QH ⊆ leftSideOf A := fun _ hw =>
  mem_sideOf_of_mem_half_ball (I := Iio 0) hx (fun h => (eq_empty_iff_forall_notMem.1 hb) _ ⟨Metric.mem_ball_self hδ, h⟩) hδ hb hw

theorem small {x δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') {A B : Set ℂ} (h1 : Metric.ball (x : ℂ) δ ∩ QH ⊆ A)
    (h2 : Metric.ball (x : ℂ) δ' ∩ QH ⊆ B) : ¬ Disjoint A B := fun h => by
  obtain ⟨w, hw, hwH⟩ := ball_point x (lt_min hδ hδ')
  exact Set.disjoint_left.1 h (h1 ⟨Metric.ball_subset_ball (min_le_left _ _) hw, hwH⟩)
    (h2 ⟨Metric.ball_subset_ball (min_le_right _ _) hw, hwH⟩)

/-- **The right side determines the curve.** -/
theorem range_sub_right (hγ : IsProperCurve γ) (h0 : γ 0 = 0) (hΓ : IsProperCurve Γ) (h0' : Γ 0 = 0)
    (h : rightSideOf (range γ) = rightSideOf (range Γ)) : range γ ⊆ range Γ := by
  have hc : ∀ {γ : ℝ≥0 → ℂ}, IsProperCurve γ → IsClosed (range γ) := fun hγ => by
    rw [← image_univ]; exact isClosed_image hγ isClosed_univ
  have hf : ∀ {γ : ℝ≥0 → ℂ}, IsProperCurve γ → γ 0 = 0 → frontier (rightSideOf (range γ)) ∩ QH = range γ ∩ QH := fun hγ h0 =>
    frontier_sideOf_inter_H (I := Ioi 0) (hc hγ) (range_inter_H_subset_closure_rightSideOf hγ h0)
  rintro _ ⟨t₀, rfl⟩
  by_contra hn
  obtain ⟨x, δ, hδ, hx, h1, h2, h3, h4⟩ := real_run hγ h0 hΓ (fun z hz hzH => by
    have h5 : z ∈ range γ ∩ QH := ⟨hz, hzH⟩
    rw [← hf hγ h0, h, hf hΓ h0'] at h5; exact h5.1) hn
  rcases lt_or_gt_of_ne hx with hx | hx
  · refine small (lt_min hδ (neg_pos.2 hx)) hδ (half_ball_right hγ h0 hx hδ h1 h3) (off_of_left hx hδ h4) ?_
    rw [h]; exact (disjoint_leftSideOf_rightSideOf_range hΓ h0').symm
  · refine small (lt_min hδ hx) hδ (half_ball_left hγ h0 hx hδ h1 h3) (off_of_right hx hδ h4) ?_
    rw [← h]; exact disjoint_leftSideOf_rightSideOf_range hγ h0

/-- **The left side determines the curve.** -/
theorem range_sub_left (hγ : IsProperCurve γ) (h0 : γ 0 = 0) (hΓ : IsProperCurve Γ) (h0' : Γ 0 = 0)
    (h : leftSideOf (range γ) = leftSideOf (range Γ)) : range γ ⊆ range Γ := by
  have hc : ∀ {γ : ℝ≥0 → ℂ}, IsProperCurve γ → IsClosed (range γ) := fun hγ => by
    rw [← image_univ]; exact isClosed_image hγ isClosed_univ
  have hf : ∀ {γ : ℝ≥0 → ℂ}, IsProperCurve γ → γ 0 = 0 → frontier (leftSideOf (range γ)) ∩ QH = range γ ∩ QH := fun hγ h0 =>
    frontier_sideOf_inter_H (I := Iio 0) (hc hγ) (range_inter_H_subset_closure_leftSideOf hγ h0)
  rintro _ ⟨t₀, rfl⟩
  by_contra hn
  obtain ⟨x, δ, hδ, hx, h1, h2, h3, h4⟩ := real_run hγ h0 hΓ (fun z hz hzH => by
    have h5 : z ∈ range γ ∩ QH := ⟨hz, hzH⟩
    rw [← hf hγ h0, h, hf hΓ h0'] at h5; exact h5.1) hn
  rcases lt_or_gt_of_ne hx with hx | hx
  · refine small (lt_min hδ (neg_pos.2 hx)) hδ (half_ball_right hγ h0 hx hδ h1 h3) (off_of_left hx hδ h4) ?_
    rw [← h]; exact (disjoint_leftSideOf_rightSideOf_range hγ h0).symm
  · refine small (lt_min hδ hx) hδ (half_ball_left hγ h0 hx hδ h1 h3) (off_of_right hx hδ h4) ?_
    rw [h]; exact disjoint_leftSideOf_rightSideOf_range hΓ h0'

end MoT.S28C1
