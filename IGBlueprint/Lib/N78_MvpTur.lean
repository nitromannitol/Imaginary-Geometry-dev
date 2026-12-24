import IGBlueprint.Lib.N78_MvpTrn

/-!
# Node 78.1, `PathSidesStep`: the turn lemma for a conformal map of the half plane

`turn`: the integers of the argument of `μ'` at the real points `x₁ < x₂` agree if `μ` keeps their order, and the second is larger by one if not.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N78_Mvp

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.Sec5.Aux61TwoS (IsPosReflect)

variable {μ : ℂ → ℂ} {A : ℂ → ℝ}

/-- The difference quotient. -/
def slo (μ : ℂ → ℂ) (p : ℂ × ℂ) : ℂ := if p.1 = p.2 then deriv μ p.1 else (μ p.1 - μ p.2) / (p.1 - p.2)

theorem qu_of (hd : DifferentiableOn ℂ μ H) (hm : MapsTo μ H H) (hi : InjOn μ H) (hA : Lift H μ A) : Qu μ (slo μ) A := by
  have ho : IsOpen H := QuantumZipper.isOpen_H
  refine ⟨hd.continuousOn, hm, hi, fun p hp => ?_, fun p _ h => ite_eq_right h, hA.1, fun u hu => ?_⟩
  · by_cases e : p.1 = p.2
    · obtain ⟨a, b⟩ := p
      obtain rfl : a = b := e
      have h1 := IGBlueprint.Lib.N11_1FinCyc.slope_cont ho hd hp.1
      have h2 : slo μ (a, a) = deriv μ a := ite_eq_left rfl
      show Tendsto _ _ _
      rw [h2]
      exact h1.mono_left nhdsWithin_le_nhds
    · have h1 : (fun p : ℂ × ℂ => (μ p.1 - μ p.2) / (p.1 - p.2)) =ᶠ[𝓝 p] slo μ := by
        filter_upwards [(isOpen_ne_fun continuous_fst continuous_snd).mem_nhds e] with p' hp' using (ite_eq_right hp').symm
      have h2 : ContinuousAt (fun p : ℂ × ℂ => (μ p.1 - μ p.2) / (p.1 - p.2)) p :=
        (((hd.continuousOn.continuousAt (ho.mem_nhds hp.1)).comp continuousAt_fst).sub ((hd.continuousOn.continuousAt (ho.mem_nhds hp.2)).comp continuousAt_snd)).div
          (continuousAt_fst.sub continuousAt_snd) (sub_ne_zero.2 e)
      exact (h2.congr h1).continuousWithinAt
  · rw [show slo μ (u, u) = deriv μ u from ite_eq_left rfl]
    exact hA.2 u hu

theorem bd_of {G : ℂ → ℂ} {x r m : ℝ} {n : ℤ} (h : IsPosReflect μ G x r) (hG : G x = (m : ℂ))
    (hA : Tendsto A (𝓝[H] (x : ℂ)) (𝓝 (2 * π * n))) : Bd μ (slo μ) A x m n := by
  have hx : (x : ℂ) ∈ ball (x : ℂ) r := mem_ball_self h.pos
  have ho : IsOpen H := QuantumZipper.isOpen_H
  obtain ⟨h1, h2⟩ := h.deriv_pos hx
  refine ⟨hG ▸ h.tendsto hx, ⟨(deriv G x).re, h2, ?_⟩, hA⟩
  have h3 := (IGBlueprint.Lib.N11_1FinCyc.slope_cont isOpen_ball h.diff hx).mono_left (nhdsWithin_le_nhds (s := HH))
  rw [show deriv G x = ((deriv G x).re : ℂ) from Complex.ext (by simp) (by simp [h1])] at h3
  refine h3.congr' ?_
  filter_upwards [box_mem h.pos] with p hp
  have e : ∀ {z : ℂ}, z ∈ ball (x : ℂ) r ∩ H → G z = μ z := fun hz => h.eqOn ⟨hz.2, hz.1⟩
  unfold slo
  rw [e hp.1, e hp.2]
  split_ifs with h4
  · exact (Filter.eventuallyEq_of_mem ((ho.inter isOpen_ball).mem_nhds ⟨hp.1.2, hp.1.1⟩) h.eqOn).deriv_eq
  · rfl

theorem argOf_mul' {x y : ℝ} {z w : ℂ} (hz : ArgOf x z) (hw : ArgOf y w) : ArgOf (x + y) (z * w) := by
  refine ⟨mul_ne_zero hz.1 hw.1, ?_⟩
  have e : cis (x + y) = cis x * cis y := by
    rw [N78_Mva.cis_real, N78_Mva.cis_real, N78_Mva.cis_real, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [e, norm_mul]
  nth_rw 1 [hz.2, hw.2]
  push_cast; ring

theorem argOf_inv {z : ℂ} (hz : z ≠ 0) : ArgOf (-z.arg) z⁻¹ := by
  refine ⟨inv_ne_zero hz, ?_⟩
  have h1 : (‖z‖ : ℂ) * Complex.exp (z.arg * Complex.I) = z := Complex.norm_mul_exp_arg_mul_I z
  rw [N78_Mva.cis_real, norm_inv]
  push_cast
  rw [neg_mul, Complex.exp_neg, ← mul_inv, h1]

/-- A Moebius map which is infinite between the two images puts them in the other order. -/
theorem Qu.moeb {Q : ℂ × ℂ → ℂ} (h : Qu μ Q A) (c : ℝ) :
    Qu (fun u => -(μ u - c)⁻¹) (fun p => Q p * ((μ p.1 - c)⁻¹ * (μ p.2 - c)⁻¹)) fun u => A u + (-(μ u - c).arg + -(μ u - c).arg) := by
  have h1 : ∀ u ∈ H, 0 < (μ u - c).im := fun u hu => by
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact h.maps hu
  have h0 : ∀ u ∈ H, μ u - c ≠ 0 := fun u hu e => by have := h1 u hu; rw [e] at this; simp at this
  have hc : ContinuousOn (fun u => μ u - c) H := h.cont.sub continuousOn_const
  have hci := hc.inv₀ h0
  have hca : ContinuousOn (fun u => (μ u - c).arg) H := fun u hu =>
    ContinuousAt.comp_continuousWithinAt (f := fun u => μ u - c) (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inr (h1 u hu).ne'))) (hc u hu)
  refine ⟨hci.neg, fun u hu => ?_, fun u hu v hv e => ?_, ?_, fun p hp hne => ?_, h.ac.add (hca.neg.add hca.neg), fun u hu => ?_⟩
  · show 0 < (-(μ u - c)⁻¹).im
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos (h1 u hu) (Complex.normSq_pos.2 (h0 u hu))
  · exact h.inj hu hv (sub_left_injective (inv_injective (neg_injective e)))
  · exact h.qc.mul ((hci.comp continuousOn_fst fun p hp => hp.1).mul (hci.comp continuousOn_snd fun p hp => hp.2))
  · have a1 := h0 _ hp.1
    have a2 := h0 _ hp.2
    have a3 := sub_ne_zero.2 hne
    simp only [h.off p hp hne]
    field_simp
    ring
  · exact argOf_mul' (h.diag u hu) (argOf_mul' (argOf_inv (h0 u hu)) (argOf_inv (h0 u hu)))

theorem Bd.moeb {Q : ℂ × ℂ → ℂ} {x m c : ℝ} {n i : ℤ} (h : Bd μ Q A x m n) (hc : m - c ≠ 0)
    (hi : Tendsto (fun u => (μ u - c).arg) (𝓝[H] (x : ℂ)) (𝓝 (π * i))) :
    Bd (fun u => -(μ u - c)⁻¹) (fun p => Q p * ((μ p.1 - c)⁻¹ * (μ p.2 - c)⁻¹)) (fun u => A u + (-(μ u - c).arg + -(μ u - c).arg))
      x (-(m - c)⁻¹) (n - i) := by
  have h0 : (m : ℂ) - c ≠ 0 := by rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.2 hc
  have h1 : Tendsto (fun u => (μ u - c)⁻¹) (𝓝[H] (x : ℂ)) (𝓝 ((m : ℂ) - c)⁻¹) := (h.lim.sub_const _).inv₀ h0
  obtain ⟨d, hd, h2⟩ := h.slo
  refine ⟨by push_cast; exact h1.neg, ⟨d * ((m - c)⁻¹ * (m - c)⁻¹), mul_pos hd (mul_self_pos.2 (inv_ne_zero hc)), ?_⟩, ?_⟩
  · have e : 𝓝[HH] ((x : ℂ), (x : ℂ)) = 𝓝[H] (x : ℂ) ×ˢ 𝓝[H] (x : ℂ) := nhdsWithin_prod_eq _ _ _ _
    push_cast
    exact h2.mul (e ▸ (h1.comp tendsto_fst).mul (h1.comp tendsto_snd))
  · have h3 := h.arg.add (hi.neg.add hi.neg)
    refine h3.trans (le_of_eq (congrArg 𝓝 ?_))
    push_cast; ring

/-- **The turn.** -/
theorem turn (hd : DifferentiableOn ℂ μ H) (hm : MapsTo μ H H) (hi : InjOn μ H) (hA : Lift H μ A) {x₁ x₂ m₁ m₂ : ℝ} {n₁ n₂ : ℤ} (hx : x₁ < x₂)
    (h1 : (∃ G r, IsPosReflect μ G x₁ r ∧ G x₁ = (m₁ : ℂ)) ∧ Tendsto A (𝓝[H] (x₁ : ℂ)) (𝓝 (2 * π * n₁)))
    (h2 : (∃ G r, IsPosReflect μ G x₂ r ∧ G x₂ = (m₂ : ℂ)) ∧ Tendsto A (𝓝[H] (x₂ : ℂ)) (𝓝 (2 * π * n₂))) :
    (m₁ < m₂ → n₂ = n₁) ∧ (m₂ < m₁ → n₂ = n₁ + 1) := by
  have hq := qu_of hd hm hi hA
  obtain ⟨⟨G₁, r₁, g1, g1'⟩, a1⟩ := h1
  obtain ⟨⟨G₂, r₂, g2, g2'⟩, a2⟩ := h2
  have b1 := bd_of g1 g1' a1
  have b2 := bd_of g2 g2' a2
  refine ⟨fun h => (same hq hx.ne b1 b2 (div_pos_of_neg_of_neg (sub_neg.2 h) (sub_neg.2 hx))).symm, fun h => ?_⟩
  set c := (m₁ + m₂) / 2 with hc
  have d1 : 0 < m₁ - c := by rw [hc]; linarith
  have d2 : m₂ - c < 0 := by rw [hc]; linarith
  have c1 : Tendsto (fun u => (μ u - c).arg) (𝓝[H] (x₁ : ℂ)) (𝓝 (π * (0 : ℤ))) := by
    have h3 := (Complex.continuousAt_arg (x := ((m₁ - c : ℝ) : ℂ)) (Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using d1)))).tendsto
    rw [Complex.arg_ofReal_of_nonneg d1.le, Complex.ofReal_sub] at h3
    rw [Int.cast_zero, mul_zero]
    exact h3.comp (b1.lim.sub_const (c : ℂ))
  have c2 : Tendsto (fun u => (μ u - c).arg) (𝓝[H] (x₂ : ℂ)) (𝓝 (π * (1 : ℤ))) := by
    have h3 := Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := ((m₂ - c : ℝ) : ℂ)) (by simpa using d2) (by simp)
    rw [Int.cast_one, mul_one]
    refine h3.comp (tendsto_nhdsWithin_iff.2 ⟨by rw [Complex.ofReal_sub]; exact b2.lim.sub_const (c : ℂ), eventually_mem_nhdsWithin.mono fun u hu => ?_⟩)
    show 0 ≤ (μ u - c).im
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact (show 0 < (μ u).im from hm hu).le
  have h4 := same (hq.moeb c) hx.ne (b1.moeb d1.ne' c1) (b2.moeb d2.ne c2) (div_pos_of_neg_of_neg (by
    have e1 := inv_pos.2 d1
    have e2 := inv_lt_zero.2 d2
    linarith) (sub_neg.2 hx))
  omega

end IGBlueprint.Lib.N78_Mvp
