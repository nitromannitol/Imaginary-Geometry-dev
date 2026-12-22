import IGBlueprint.Lib.N1_1Aut
import InteractingSLE.Spec.Sec6.Aux36Jordan
import InteractingSLE.Spec.Sec7.PocketJordan
import InteractingSLE.Spec.Supplement.WalkWordsPocket
import IGBlueprint.Lib.N4_5

/-! # Automorphisms of the half-plane which keep the sides of the origin

A conformal automorphism of the half-plane whose real boundary values keep a ray and its
complement is a positive scaling (`aut_scale`). -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Complex Bornology
open scoped ComplexConjugate

namespace IGBlueprint.Lib.ExtWangWuLevel

open QuantumZipper (H Hbar)
open QuantumZipper.CA (cayley cayleyInv diskMobius)
open SupercriticalConformalCovariance (IsConformalBijection)
open InteractingSLE InteractingSLE.WangWu

/-- An automorphism of the half-plane has one boundary pole, read on the unit circle. -/
theorem aut_pole {φ : ℂ → ℂ} (hφ : IsConformalBijection φ H H) :
    ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ Tendsto φ (comap cayley (𝓝 ξ) ⊓ 𝓟 H) (cobounded ℂ) := by
  have hcay : IsConformalBijection cayley H (ball 0 1) :=
    ⟨QuantumZipper.CA.differentiableOn_cayley_Hbar.mono QuantumZipper.H_subset_Hbar,
      QuantumZipper.CA.bijOn_cayley_H⟩
  have hh := isConformalBijection_comp hcay
    (isConformalBijection_comp hφ isConformalBijection_cayleyInv)
  obtain ⟨u, a, hu, ha, hEq⟩ := exists_eqOn_mul_diskMobius_of_isConformalBijection hh
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
  have hna : ‖-a‖ < 1 := by rwa [norm_neg]
  have hcu : ‖conj u‖ = 1 := by rw [Complex.norm_conj, hu]
  set ξ := diskMobius (-a) (conj u) with hξ
  have hξs : ‖ξ‖ = 1 := InteractingSLE.Sec6.norm_diskMobius_eq_one hna hcu
  have hval : u * diskMobius a ξ = 1 := by
    rw [hξ, InteractingSLE.Sec6.diskMobius_diskMobius_neg ha' hcu.le, Complex.mul_conj', hu]
    norm_num
  have hcont : ContinuousOn (fun w => u * diskMobius a w) (closedBall 0 1) :=
    continuousOn_const.mul (QuantumZipper.CA.differentiableOn_diskMobius ha').continuousOn
  refine ⟨ξ, hξs, ?_⟩
  have h1 : Tendsto cayley (comap cayley (𝓝 ξ) ⊓ 𝓟 H) (𝓝[closedBall 0 1] ξ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_comap.mono_left inf_le_left, ?_⟩
    filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz
    exact ball_subset_closedBall (hcay.2.mapsTo hz)
  have h2 := (hcont ξ (mem_closedBall_zero_iff.2 hξs.le)).tendsto.comp h1
  simp only [hval] at h2
  have h3 : Tendsto (fun z => cayley (φ z)) (comap cayley (𝓝 ξ) ⊓ 𝓟 H) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h2.congr' ?_, ?_⟩
    · filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz
      have := hEq (hcay.2.mapsTo hz)
      simp only [Function.comp_apply] at this ⊢
      rw [← this, QuantumZipper.CA.cayleyInv_cayley
        (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt hz))]
    · filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz h
      have := hcay.2.mapsTo (hφ.2.mapsTo hz)
      rw [mem_singleton_iff.1 h] at this
      simp at this
  have h4 := InteractingSLE.Theorem14.WalkWords.tendsto_norm_cayleyInv.comp h3
  refine tendsto_norm_atTop_iff_cobounded.1 (h4.congr' ?_)
  filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz
  simp only [Function.comp_apply]
  rw [QuantumZipper.CA.cayleyInv_cayley
    (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt (hφ.2.mapsTo hz)))]

/-- An automorphism of the half-plane is affine or has a real pole. -/
theorem aut_cases {φ : ℂ → ℂ} (hφ : IsConformalBijection φ H H) :
    (∃ a b : ℝ, 0 < a ∧ ∀ z ∈ H, φ z = a * z + b) ∨
      ∃ x₀ a b : ℝ, 0 < a ∧ ∀ z ∈ H, φ z = a * negInv (z - x₀) + b := by
  obtain ⟨ξ, hξ, hlim⟩ := aut_pole hφ
  by_cases h1 : ξ = 1
  · left
    refine N1_1.affine_of_aut_H hφ (hlim.mono_left (inf_le_inf_right _ ?_))
    rw [h1]
    exact map_le_iff_le_comap.1 N4_5.tendsto_cayley_cobounded
  · right
    have hx := cayleyInv_eq_ofReal_of_mem_sphere (mem_sphere_zero_iff_norm.2 hξ)
    set x₀ := (cayleyInv ξ).re with hx₀
    have hcx : cayley (x₀ : ℂ) = ξ := by rw [← hx, QuantumZipper.CA.cayley_cayleyInv h1]
    have hadd : IsConformalBijection (fun z : ℂ => z + (x₀ : ℂ)) H H := by
      refine ⟨(differentiable_id.add_const _).differentiableOn, fun z hz => N4_5.add_mem_H hz x₀,
        fun z _ w _ h => add_right_cancel h, fun w hw => ⟨w + ((-x₀ : ℝ) : ℂ), N4_5.add_mem_H hw _, ?_⟩⟩
      push_cast; ring
    have hθ := isConformalBijection_comp hφ
      (isConformalBijection_comp hadd InteractingSLE.Sec7.PocketJordan.isConformalBijection_negInv_H)
    have hinf : Tendsto (φ ∘ (fun z : ℂ => z + (x₀ : ℂ)) ∘ negInv) (cobounded ℂ ⊓ 𝓟 H) (cobounded ℂ) := by
      refine hlim.comp (tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, ?_⟩)
      · have h2 : Tendsto (fun z : ℂ => negInv z + (x₀ : ℂ)) (cobounded ℂ ⊓ 𝓟 H) (𝓝 (x₀ : ℂ)) := by
          have h3 : Tendsto (fun z : ℂ => -z⁻¹ + (x₀ : ℂ)) (cobounded ℂ) (𝓝 (-0 + (x₀ : ℂ))) :=
            (tendsto_inv₀_cobounded.neg).add_const _
          simp only [neg_zero, zero_add] at h3
          exact h3.mono_left inf_le_left
        have hx₀b : (x₀ : ℂ) ∈ Hbar := show (0 : ℝ) ≤ ((x₀ : ℂ)).im by simp
        have h4 := (continuousAt_cayley_of_mem_Hbar hx₀b).tendsto.comp h2
        rw [hcx] at h4
        exact h4
      · refine tendsto_principal.2 ?_
        filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz
        exact hadd.2.mapsTo (negInv_mem_H hz)
    obtain ⟨a, b, ha, hab⟩ := N1_1.affine_of_aut_H hθ hinf
    refine ⟨x₀, a, b, ha, fun z hz => ?_⟩
    have hz' : z - (x₀ : ℂ) ∈ H := by
      have := N4_5.add_mem_H hz (-x₀)
      push_cast at this
      rwa [← sub_eq_add_neg] at this
    have := hab (negInv (z - x₀)) (negInv_mem_H hz')
    simp only [Function.comp_apply, negInv_negInv, sub_add_cancel] at this
    exact this

/-- **An automorphism of the half-plane whose finite real boundary values keep the side `σ` of the
origin is a positive scaling.** -/
theorem aut_scale {φ : ℂ → ℂ} (hφ : IsConformalBijection φ H H) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hb : ∀ x y : ℝ, x ≠ 0 → Tendsto φ (𝓝[H] (x : ℂ)) (𝓝 (y : ℂ)) → (0 < σ * x ↔ 0 < σ * y)) :
    ∃ a : ℝ, 0 < a ∧ ∀ z ∈ H, φ z = a * z := by
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  rcases aut_cases hφ with ⟨a, b, ha, hab⟩ | ⟨x₀, a, b, ha, hab⟩
  · refine ⟨a, ha, ?_⟩
    have hlim : ∀ x : ℝ, Tendsto φ (𝓝[H] (x : ℂ)) (𝓝 ((a * x + b : ℝ) : ℂ)) := fun x => by
      have hc : Continuous fun z : ℂ => (a : ℂ) * z + b := by fun_prop
      have := (hc.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := H))
      push_cast
      exact this.congr' (eventually_nhdsWithin_of_forall fun z hz => (hab z hz).symm)
    have hb0 : b = 0 := by
      by_contra hb0
      have hx0 : -b / (2 * a) ≠ 0 := div_ne_zero (neg_ne_zero.2 hb0) (by positivity)
      have h := hb (-b / (2 * a)) (a * (-b / (2 * a)) + b) hx0 (hlim _)
      have e1 : a * (-b / (2 * a)) + b = b / 2 := by field_simp; ring
      have e2 : σ * (-b / (2 * a)) = -(σ * b) / (2 * a) := by ring
      rw [e1, e2] at h
      have hσb : σ * b ≠ 0 := mul_ne_zero (by rintro rfl; simp at hσ2) hb0
      rcases lt_or_gt_of_ne hσb with h' | h'
      · have := h.1 (div_pos (by linarith) (by positivity))
        linarith [show σ * (b / 2) = σ * b / 2 by ring]
      · have := h.2 (by linarith [show σ * (b / 2) = σ * b / 2 by ring])
        have h3 : -(σ * b) / (2 * a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        linarith
    intro z hz
    rw [hab z hz, hb0]; simp
  · exfalso
    have hlim : ∀ x : ℝ, x ≠ x₀ → Tendsto φ (𝓝[H] (x : ℂ)) (𝓝 ((a * -(x - x₀)⁻¹ + b : ℝ) : ℂ)) := by
      intro x hx
      have hne : (x : ℂ) - x₀ ≠ 0 := by rw [← ofReal_sub]; exact_mod_cast sub_ne_zero.2 hx
      have hc : ContinuousAt (fun z : ℂ => (a : ℂ) * negInv (z - x₀) + b) x := by
        unfold negInv
        exact (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀ hne).neg).add
          continuousAt_const
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := H))
      have e : ((a * -(x - x₀)⁻¹ + b : ℝ) : ℂ) = (a : ℂ) * negInv ((x : ℂ) - x₀) + b := by
        unfold negInv; push_cast; ring
      rw [e]
      exact this.congr' (eventually_nhdsWithin_of_forall fun z hz => (hab z hz).symm)
    -- the boundary value `y = b + d` is attained at `x = x₀ - a / d`
    have key : ∀ d : ℝ, d ≠ 0 → x₀ - a / d ≠ 0 → (0 < σ * (x₀ - a / d) ↔ 0 < σ * (d + b)) := by
      intro d hd hx
      have hne : x₀ - a / d ≠ x₀ := by
        intro h
        have : a / d = 0 := by linarith
        exact (div_ne_zero ha.ne' hd) this
      have h := hb (x₀ - a / d) _ hx (hlim _ hne)
      have e : a * -(x₀ - a / d - x₀)⁻¹ + b = d + b := by
        have : x₀ - a / d - x₀ = -(a / d) := by ring
        rw [this]; field_simp
      rwa [e] at h
    set N : ℝ := |b| + 1 with hN
    have hN1 : 0 < N := by positivity
    have hσabs : |σ * b| = |b| := by
      rw [abs_mul]; rcases hσ with h | h <;> rw [h] <;> simp
    have hσb1 : -|b| ≤ σ * b := by rw [← hσabs]; exact neg_abs_le _
    have hσb2 : σ * b ≤ |b| := by rw [← hσabs]; exact le_abs_self _
    have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ2
    have hdiv : ∀ d : ℝ, d ≠ 0 → σ * (a / (σ * d)) = a / d := fun d hd => by
      have : σ * (a / (σ * d)) = (σ * σ) * (a / (σ * σ * d)) := by field_simp
      rw [this, hσ2]; simp
    have hpos : 0 < σ * x₀ := by
      by_cases h0 : x₀ - a / (σ * N) = 0
      · have : x₀ = a / (σ * N) := by linarith
        rw [this, hdiv N hN1.ne']; positivity
      · have h := (key (σ * N) (mul_ne_zero hσ0 hN1.ne') h0).2 (by
          rw [mul_add, ← mul_assoc, hσ2, one_mul]; linarith)
        rw [mul_sub, hdiv N hN1.ne'] at h
        have : 0 < a / N := by positivity
        linarith
    have hneg : σ * x₀ < 0 := by
      have hN' : -N ≠ 0 := neg_ne_zero.2 hN1.ne'
      have hp : 0 < a / N := by positivity
      by_cases h0 : x₀ - a / (σ * -N) = 0
      · have : x₀ = a / (σ * -N) := by linarith
        rw [this, hdiv (-N) hN', div_neg]; linarith
      · have h := (key (σ * -N) (mul_ne_zero hσ0 hN') h0).1
        rw [mul_sub, hdiv (-N) hN', div_neg] at h
        by_contra hc
        push Not at hc
        have h2 := h (by linarith)
        rw [mul_add, ← mul_assoc, hσ2, one_mul] at h2
        linarith
    linarith

end IGBlueprint.Lib.ExtWangWuLevel
