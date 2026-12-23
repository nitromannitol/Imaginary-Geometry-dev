import IGBlueprint.Lib.N63_3FinBTra
import IGBlueprint.Lib.N63_3FinStr
import IGBlueprint.Lib.N62_8FinDetGrm

/-!
# Node 63.3: the chart of a launch near its start

`start_inj`: near `0` the chart of a launch has no double points. `Gm.scale`: a germ on a smaller scale.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads)

variable {M₁ M₂ : SphereMap} {s : Side} {p₀ : ℝ}

theorem sg_sq (s : Side) (x : ℝ) : s.sign * (s.sign * x) = x := by cases s <;> simp [Side.sign]

/-- **Near `0` the chart of a launch has no double points.** -/
theorem start_inj (I₁ : N63_1Fin.Inc M₁) {Q : ℝ → Sph} {t₀ a : ℝ} (B : Bk Q t₀ M₁ s) (F : Fw M₁ s p₀) (ha : a < t₀) (hQ : ∀ r ∈ Ioo a t₀, Q r ∈ half)
    (hQi : InjOn Q (Ioo a t₀)) : ∃ ε > 0, InjOn (fun z : ℂ => M₁ (pt z)) {z | 0 ≤ z.im ∧ ‖z‖ < ε} := by
  obtain ⟨ε₁, hε₁, ρ, -, h2, h3, h4, h5⟩ := B.small ha
  obtain ⟨f0, ε₂, hε₂, f1⟩ := F
  have i0 : (0 : ℝ) ∈ Icc 0 ε₁ := ⟨le_rfl, hε₁.le⟩
  have hreal : ∀ z : ℂ, z.im = 0 → pt z = realPt z.re := fun z hz => congrArg pt (Complex.ext (by simp) (by simp [hz]))
  have hnot : ∀ y : ℝ, realPt y ∉ half := fun y ⟨w, hw, e⟩ => by
    have e2 : w = (y : ℂ) := OnePoint.coe_injective e
    rw [e2] at hw; exact absurd (show 0 < ((y : ℝ) : ℂ).im from hw) (by simp)
  have hback : ∀ x ∈ Ioc 0 ε₁, ρ x ∈ Ioo a t₀ := fun x hx =>
    ⟨(h4 x ⟨hx.1.le, hx.2⟩).1, by rw [← h3]; exact h2 i0 ⟨hx.1.le, hx.2⟩ hx.1⟩
  -- the three parts of the line
  have key : ∀ x : ℝ, |x| < min ε₁ ε₂ → (0 < s.sign * x ∧ s.sign * x ∈ Ioo 0 ε₂ ∧ ∃ y : ℝ, s.sign * p₀ < s.sign * y ∧ M₁ (realPt x) = realPt y) ∨
      (x = 0 ∧ M₁ (realPt x) = realPt p₀) ∨ (-(s.sign * x) ∈ Ioc 0 ε₁ ∧ M₁ (realPt x) = Q (ρ (-(s.sign * x)))) := fun x hx => by
    have hab : |s.sign * x| = |x| := by cases s <;> simp [Side.sign]
    rw [← hab, lt_min_iff] at hx
    rcases lt_trichotomy (s.sign * x) 0 with h | h | h
    · right; right
      rw [abs_of_neg h] at hx
      have h6 : -(s.sign * x) ∈ Ioc 0 ε₁ := ⟨by linarith, hx.1.le⟩
      refine ⟨h6, ?_⟩
      rw [← h5 _ ⟨h6.1.le, h6.2⟩, mul_neg, neg_neg, sg_sq]
    · right; left
      have h7 : x = 0 := by have := sg_sq s x; rw [h, mul_zero] at this; exact this.symm
      refine ⟨h7, ?_⟩
      rw [h7, ← f0]; exact congrArg M₁ (congrArg pt Complex.ofReal_zero)
    · left
      rw [abs_of_pos h] at hx
      obtain ⟨y, h6, h7⟩ := f1 _ ⟨h, hx.2⟩
      rw [sg_sq] at h7
      exact ⟨h, ⟨h, hx.2⟩, y, h6, h7⟩
  have hJ : StrictMonoOn (fun x : ℝ => (value (M₁ (realPt x))).re) {x | s.sign * x ∈ Ioo 0 ε₂} := by
    refine I₁.mono (isOpen_Ioo.preimage (by fun_prop)) ?_ fun x hx => ?_
    · cases s
      · exact (convex_Ioo (0 : ℝ) ε₂).is_linear_preimage (IsLinearMap.isLinearMap_smul (Side.left.sign)) |>.ordConnected
      · exact (convex_Ioo (0 : ℝ) ε₂).is_linear_preimage (IsLinearMap.isLinearMap_smul (Side.right.sign)) |>.ordConnected
    · obtain ⟨y, -, h7⟩ := f1 _ hx
      rw [sg_sq] at h7; exact ⟨y, h7.symm⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun z hz w hw e => ?_⟩
  have e : M₁ (pt z) = M₁ (pt w) := e
  have hz1 := hz.1; have hw1 := hw.1
  rcases hz1.eq_or_lt with h6 | h6 <;> rcases hw1.eq_or_lt with h7 | h7
  · rw [hreal z h6.symm, hreal w h7.symm] at e
    have a1 := key z.re ((Complex.abs_re_le_norm z).trans_lt hz.2)
    have a2 := key w.re ((Complex.abs_re_le_norm w).trans_lt hw.2)
    have hfin : z.re = w.re := by
      rcases a1 with ⟨-, a1, y, a3, a4⟩ | ⟨a1, a3⟩ | ⟨a1, a3⟩ <;> rcases a2 with ⟨-, b1, y', b3, b4⟩ | ⟨b1, b3⟩ | ⟨b1, b3⟩
      · exact hJ.injOn a1 b1 (congrArg (fun p => (value p).re) e)
      · rw [a4, b3] at e
        have : y = p₀ := by exact_mod_cast OnePoint.coe_injective e
        rw [this] at a3; exact absurd a3 (lt_irrefl _)
      · rw [a4, b3] at e; exact absurd (e ▸ hQ _ (hback _ b1)) (hnot y)
      · rw [a3, b4] at e
        have : p₀ = y' := by exact_mod_cast OnePoint.coe_injective e
        rw [← this] at b3; exact absurd b3 (lt_irrefl _)
      · rw [a1, b1]
      · rw [a3, b3] at e; exact absurd (e ▸ hQ _ (hback _ b1)) (hnot p₀)
      · rw [a3, b4] at e; exact absurd (e ▸ hQ _ (hback _ a1)) (hnot y')
      · rw [a3, b3] at e; exact absurd (e ▸ hQ _ (hback _ a1)) (hnot p₀)
      · rw [a3, b3] at e
        have h8 := h2.injOn ⟨a1.1.le, a1.2⟩ ⟨b1.1.le, b1.2⟩ (hQi (hback _ a1) (hback _ b1) e)
        have h9 : s.sign * z.re = s.sign * w.re := by linarith
        rw [← sg_sq s z.re, h9, sg_sq]
    exact Complex.ext hfin (by rw [← h6, ← h7])
  · rw [hreal z h6.symm] at e; exact absurd ⟨_, ⟨w, h7, rfl⟩, e.symm⟩ (inc_real I₁ z.re)
  · rw [hreal w h7.symm] at e; exact absurd ⟨_, ⟨z, h6, rfl⟩, e⟩ (inc_real I₁ w.re)
  · exact OnePoint.coe_injective (I₁.inj ⟨z, h6, rfl⟩ ⟨w, h7, rfl⟩ e)

/-- A germ on a smaller scale. -/
theorem Gm.scale {G : ℂ → ℂ} {R : ℝ} (h : Gm G R) {c : ℝ} (hc : 0 < c) : Gm (fun z => G (((c⁻¹ : ℝ) : ℂ) * z)) (c * R) := by
  have hc' : 0 < c⁻¹ := inv_pos.2 hc
  have hm : ∀ z ∈ ball (0 : ℂ) (c * R), ((c⁻¹ : ℝ) : ℂ) * z ∈ ball (0 : ℂ) R := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc', inv_mul_lt_iff₀ hc]; exact hz
  have him : ∀ z : ℂ, (((c⁻¹ : ℝ) : ℂ) * z).im = c⁻¹ * z.im := fun z => by simp
  refine ⟨mul_pos hc h.pos, h.diff.comp (by fun_prop) hm, fun z hz w hw e => ?_, by simp [h.zero], fun z hz => h.up ⟨?_, hm z hz.2⟩, fun x hx => ?_, fun z hz h0 => ?_⟩
  · exact mul_left_cancel₀ (by exact_mod_cast hc'.ne') (h.inj (hm z hz) (hm w hw) e)
  · show 0 < (((c⁻¹ : ℝ) : ℂ) * z).im
    rw [him]; exact mul_pos hc' hz.1
  · have hx' : |c⁻¹ * x| < R := by rw [abs_mul, abs_of_pos hc', inv_mul_lt_iff₀ hc]; exact hx
    obtain ⟨h1, h2, h3⟩ := h.real _ hx'
    have e : deriv (fun z => G (((c⁻¹ : ℝ) : ℂ) * z)) (x : ℂ) = ((c⁻¹ : ℝ) : ℂ) * deriv G ((c⁻¹ * x : ℝ) : ℂ) := by
      rw [deriv_comp_mul_left, Complex.ofReal_mul]; rfl
    rw [e]
    refine ⟨by rw [← Complex.ofReal_mul]; exact h1, by rw [Complex.im_ofReal_mul, h2, mul_zero], ?_⟩
    rw [Complex.re_ofReal_mul]; exact mul_pos hc' h3
  · refine h.low _ (hm z hz) ?_
    rw [him]; exact mul_neg_of_pos_of_neg hc' h0

end IGBlueprint.Lib.N63_3Fin
