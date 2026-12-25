import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N73_1FinSym

/-!
# 15.A42, part F: maps of the half-plane onto the disk with given values at `0` and `∞`

`toDisc ζ₁ ζ₂` is one such map, an explicit function of the two values. Every conformal bijection of the half-plane onto the disk is, after a dilation,
this one, with its own limits at `0` and `∞` as `ζ₁`, `ζ₂`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint
open QuantumZipper.CA (cayley cayleyInv realMobius)
open scoped ComplexConjugate

namespace MoT.S15A4

open Complex (I)

def tau (ζ₁ ζ₂ : ℂ) : ℂ := I * (1 - ζ₂ * conj ζ₁)

def toDisc (ζ₁ ζ₂ w : ℂ) : ℂ := ζ₂ * ((w + conj (tau ζ₁ ζ₂)) / (w + tau ζ₁ ζ₂))

variable {ζ₁ ζ₂ w : ℂ}

theorem tau_im (h1 : ‖ζ₁‖ = 1) (h2 : ‖ζ₂‖ = 1) (h : ζ₁ ≠ ζ₂) : 0 < (tau ζ₁ ζ₂).im := by
  have e : (tau ζ₁ ζ₂).im = 1 - (ζ₂ * conj ζ₁).re := by simp [tau]
  rw [e, sub_pos]
  have hn : ‖ζ₂ * conj ζ₁‖ = 1 := by rw [norm_mul, Complex.norm_conj, h1, h2, one_mul]
  refine lt_of_le_of_ne (hn ▸ Complex.re_le_norm _) fun h3 => h ?_
  have h4 : ζ₂ * conj ζ₁ = 1 := by
    have h5 := Complex.sq_norm (ζ₂ * conj ζ₁)
    rw [hn, Complex.normSq_apply, h3] at h5
    refine Complex.ext h3 (by simpa using (show (ζ₂ * conj ζ₁).im = 0 by nlinarith))
  have h6 : conj ζ₁ * ζ₁ = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; simp
  calc ζ₁ = ζ₂ * conj ζ₁ * ζ₁ := by rw [h4, one_mul]
    _ = ζ₂ := by rw [mul_assoc, h6, mul_one]

theorem den_ne {t : ℂ} (ht : 0 < t.im) (hw : 0 < w.im) : w + t ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this; linarith

theorem toDisc_mem (h2 : ‖ζ₂‖ = 1) (ht : 0 < (tau ζ₁ ζ₂).im) (hw : 0 < w.im) : toDisc ζ₁ ζ₂ w ∈ Metric.ball (0 : ℂ) 1 := by
  have hd := den_ne ht hw
  rw [mem_ball_zero_iff, toDisc, norm_mul, h2, one_mul, norm_div, div_lt_one (norm_pos_iff.2 hd)]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_pos ht hw]

theorem toDisc_inj (h2 : ‖ζ₂‖ = 1) (ht : 0 < (tau ζ₁ ζ₂).im) : InjOn (toDisc ζ₁ ζ₂) H := by
  intro w hw w' hw' e
  have hd := den_ne ht (show 0 < w.im from hw)
  have hd' := den_ne ht (show 0 < w'.im from hw')
  have hz : ζ₂ ≠ 0 := fun h => by simp [h] at h2
  have e' := mul_left_cancel₀ hz e
  rw [div_eq_div_iff hd hd'] at e'
  have h3 : (w - w') * (tau ζ₁ ζ₂ - conj (tau ζ₁ ζ₂)) = 0 := by linear_combination e'
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact sub_eq_zero.1 h4
  · have := congrArg Complex.im h4
    simp at this; linarith

theorem toDisc_diff (ht : 0 < (tau ζ₁ ζ₂).im) : DifferentiableOn ℂ (toDisc ζ₁ ζ₂) H := by
  intro w hw
  have hd : w + tau ζ₁ ζ₂ ≠ 0 := den_ne ht hw
  have h1 : DifferentiableAt ℂ (fun w : ℂ => w + conj (tau ζ₁ ζ₂)) w := differentiableAt_id.add_const _
  have h2 : DifferentiableAt ℂ (fun w : ℂ => w + tau ζ₁ ζ₂) w := differentiableAt_id.add_const _
  have h3 : DifferentiableAt ℂ (fun w : ℂ => ζ₂ * ((w + conj (tau ζ₁ ζ₂)) / (w + tau ζ₁ ζ₂))) w := (h1.div h2 hd).const_mul ζ₂
  exact h3.differentiableWithinAt

/-- A conformal bijection of the half-plane onto the disk. -/
theorem disc_form {N : ℂ → ℂ} (hd : DifferentiableOn ℂ N H) (hb : BijOn N H (Metric.ball 0 1)) :
    ∃ a b c d : ℝ, 0 < a * d - b * c ∧ ∀ z ∈ H, (a + c * I) * z + (b + d * I) ≠ 0 ∧
      N z = ((a - c * I) * z + (b - d * I)) / ((a + c * I) * z + (b + d * I)) := by
  have h1 : BijOn cayleyInv (Metric.ball 0 1) H :=
    ⟨fun w hw => QuantumZipper.CA.cayleyInv_mem_H hw, fun w hw w' hw' e => by
      have hne : ∀ {w : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 → w ≠ 1 := fun hw h => by simp [h] at hw
      rw [← QuantumZipper.CA.cayley_cayleyInv (hne hw), e, QuantumZipper.CA.cayley_cayleyInv (hne hw')],
      fun z hz => ⟨cayley z, QuantumZipper.CA.cayley_mem_ball hz, QuantumZipper.CA.cayleyInv_cayley (den_ne (by simp) hz)⟩⟩
  have hne : ∀ {w : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 → w ≠ 1 := fun hw h => by simp [h] at hw
  obtain ⟨a, b, c, d, hD, he⟩ := QuantumZipper.CA.exists_realMobius_of_bijOn_H
    (f := cayleyInv ∘ N) (fun z hz => (QuantumZipper.CA.differentiableAt_cayleyInv (hne (hb.mapsTo hz))).comp_differentiableWithinAt z (hd z hz))
    (h1.comp hb)
  refine ⟨a, b, c, d, hD, fun z hz => ?_⟩
  have hz' : 0 < z.im := hz
  have h2 : (c : ℂ) * z + d ≠ 0 := fun h => by
    have h3 := congrArg Complex.im h
    have h4 := congrArg Complex.re h
    simp at h3 h4
    rcases h3 with h3 | h3
    · subst h3; simp at h4; subst h4; simp at hD
    · exact hz'.ne' h3
  have h3 : realMobius a b c d z ∈ H := he hz ▸ (h1.comp hb).mapsTo hz
  have h4 : realMobius a b c d z + I ≠ 0 := den_ne (by simp) h3
  have h5 : N z = cayley (realMobius a b c d z) := by
    rw [← he hz]; exact (QuantumZipper.CA.cayley_cayleyInv (hne (hb.mapsTo hz))).symm
  have h6 : (a + c * I) * z + (b + d * I) = (c * z + d) * (realMobius a b c d z + I) := by
    unfold realMobius; field_simp; ring
  have h7 : (a - c * I) * z + (b - d * I) = (c * z + d) * (realMobius a b c d z - I) := by
    unfold realMobius; field_simp; ring
  refine ⟨by rw [h6]; exact mul_ne_zero h2 h4, ?_⟩
  rw [h5, h6, h7, mul_div_mul_left _ _ h2]; rfl

/-- The value at `0` and the value at `∞`. -/
theorem ends_ne {a b c d : ℝ} (hD : 0 < a * d - b * c) : (a : ℂ) + c * I ≠ 0 ∧ (b : ℂ) + d * I ≠ 0 := by
  constructor
  · intro h
    have h3 := congrArg Complex.im h
    have h4 := congrArg Complex.re h
    simp at h3 h4
    rw [h3, h4] at hD; simp at hD
  · intro h
    have h3 := congrArg Complex.im h
    have h4 := congrArg Complex.re h
    simp at h3 h4
    rw [h3, h4] at hD; simp at hD

theorem disc_zero {a b c d : ℝ} (hD : 0 < a * d - b * c) {p : ℕ → ℂ} (hp : Tendsto p atTop (𝓝 0)) :
    Tendsto (fun n => ((a - c * I) * p n + (b - d * I)) / ((a + c * I) * p n + (b + d * I))) atTop (𝓝 ((b - d * I) / (b + d * I))) := by
  have h1 : Tendsto (fun n => (a - c * I) * p n + (b - d * I)) atTop (𝓝 ((a - c * I) * 0 + (b - d * I))) := (hp.const_mul _).add_const _
  have h2 : Tendsto (fun n => (a + c * I) * p n + (b + d * I)) atTop (𝓝 ((a + c * I) * 0 + (b + d * I))) := (hp.const_mul _).add_const _
  rw [mul_zero, zero_add] at h1 h2
  exact h1.div h2 (ends_ne hD).2

theorem disc_infty {a b c d : ℝ} (hD : 0 < a * d - b * c) {p : ℕ → ℂ} (hp : Tendsto (fun n => ‖p n‖) atTop atTop) :
    Tendsto (fun n => ((a - c * I) * p n + (b - d * I)) / ((a + c * I) * p n + (b + d * I))) atTop (𝓝 ((a - c * I) / (a + c * I))) := by
  have hq : Tendsto (fun n => (p n)⁻¹) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simp only [norm_inv]; exact tendsto_inv_atTop_zero.comp hp
  have h1 : Tendsto (fun n => (a - c * I) + (b - d * I) * (p n)⁻¹) atTop (𝓝 ((a - c * I) + (b - d * I) * 0)) := (hq.const_mul _).const_add _
  have h2 : Tendsto (fun n => (a + c * I) + (b + d * I) * (p n)⁻¹) atTop (𝓝 ((a + c * I) + (b + d * I) * 0)) := (hq.const_mul _).const_add _
  rw [mul_zero, add_zero] at h1 h2
  refine (h1.div h2 (ends_ne hD).1).congr' ?_
  filter_upwards [hp.eventually_gt_atTop 0] with n hn
  have hn' : p n ≠ 0 := norm_pos_iff.1 hn
  show (_ + _ * (p n)⁻¹) / (_ + _ * (p n)⁻¹) = _
  rw [← mul_div_mul_right _ _ hn']
  congr 1 <;> field_simp

/-- **After a dilation the map is `toDisc` of its end values.** -/
theorem disc_eq {a b c d : ℝ} (hD : 0 < a * d - b * c) :
    let ζ₁ : ℂ := (b - d * I) / (b + d * I)
    let ζ₂ : ℂ := (a - c * I) / (a + c * I)
    ‖ζ₁‖ = 1 ∧ ‖ζ₂‖ = 1 ∧ ζ₁ ≠ ζ₂ ∧ ∃ α : ℝ, 0 < α ∧ ∀ z : ℂ, (a + c * I) * z + (b + d * I) ≠ 0 →
      ((a - c * I) * z + (b - d * I)) / ((a + c * I) * z + (b + d * I)) = toDisc ζ₁ ζ₂ (α * z) := by
  intro ζ₁ ζ₂
  obtain ⟨hA, hB⟩ := ends_ne hD
  have cA : conj ((a : ℂ) + c * I) = a - c * I := by simp [sub_eq_add_neg]
  have cB : conj ((b : ℂ) + d * I) = b - d * I := by simp [sub_eq_add_neg]
  have cB' : conj ((b : ℂ) - d * I) = b + d * I := by rw [← cB, Complex.conj_conj]
  have cA' : conj ((a : ℂ) - c * I) = a + c * I := by rw [← cA, Complex.conj_conj]
  have hA' : (a : ℂ) - c * I ≠ 0 := by rw [← cA]; exact (map_ne_zero _).2 hA
  have hB' : (b : ℂ) - d * I ≠ 0 := by rw [← cB]; exact (map_ne_zero _).2 hB
  have n1 : ‖ζ₁‖ = 1 := by
    show ‖(b - d * I) / (b + d * I)‖ = 1
    rw [norm_div, ← cB, Complex.norm_conj, div_self (norm_ne_zero_iff.2 hB)]
  have n2 : ‖ζ₂‖ = 1 := by
    show ‖(a - c * I) / (a + c * I)‖ = 1
    rw [norm_div, ← cA, Complex.norm_conj, div_self (norm_ne_zero_iff.2 hA)]
  have hI : I * I = -1 := Complex.I_mul_I
  have hDc : ((a * d - b * c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD.ne'
  have hτ : tau ζ₁ ζ₂ = 2 * ((a * d - b * c : ℝ) : ℂ) / ((a + c * I) * (b - d * I)) := by
    have e1 : conj ζ₁ = (b + d * I) / (b - d * I) := by
      show conj ((b - d * I) / (b + d * I)) = _
      rw [map_div₀, cB, cB']
    unfold tau
    rw [e1, show ζ₂ = (a - c * I) / (a + c * I) from rfl, div_mul_div_comm, eq_div_iff (mul_ne_zero hA hB'), mul_assoc, sub_mul,
      div_mul_cancel₀ _ (mul_ne_zero hA hB'), one_mul]
    push_cast
    linear_combination (2 * (b : ℂ) * c - 2 * a * d) * hI
  have hτ' : conj (tau ζ₁ ζ₂) = 2 * ((a * d - b * c : ℝ) : ℂ) / ((a - c * I) * (b + d * I)) := by
    rw [hτ, map_div₀, map_mul, map_mul, Complex.conj_ofReal, cA, cB', map_ofNat]
  have hne : ζ₁ ≠ ζ₂ := fun h => by
    have h3 : tau ζ₁ ζ₂ = 0 := by
      unfold tau
      rw [← h, Complex.mul_conj, Complex.normSq_eq_norm_sq, n1]; simp
    rw [hτ] at h3
    exact div_ne_zero (mul_ne_zero two_ne_zero hDc) (mul_ne_zero hA hB') h3
  have hbd : 0 < b ^ 2 + d ^ 2 := by
    by_contra h
    have h1 : b = 0 := by nlinarith [sq_nonneg b, sq_nonneg d]
    have h2 : d = 0 := by nlinarith [sq_nonneg b, sq_nonneg d]
    simp [h1, h2] at hD
  refine ⟨n1, n2, hne, 2 * (a * d - b * c) / (b ^ 2 + d ^ 2), by positivity, fun z hz => ?_⟩
  have hs : ((b ^ 2 + d ^ 2 : ℝ) : ℂ) = (b - d * I) * (b + d * I) := by push_cast; linear_combination ((d : ℂ) ^ 2) * hI
  have hα : ((2 * (a * d - b * c) / (b ^ 2 + d ^ 2) : ℝ) : ℂ) = 2 * ((a * d - b * c : ℝ) : ℂ) / ((b - d * I) * (b + d * I)) := by
    rw [← hs]; push_cast; ring
  have k : (2 : ℂ) * ((a * d - b * c : ℝ) : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hDc
  unfold toDisc
  rw [hτ', hτ, hα, show ζ₂ = (a - c * I) / (a + c * I) from rfl]
  set K : ℂ := 2 * ((a * d - b * c : ℝ) : ℂ)
  set A : ℂ := a + c * I
  set A' : ℂ := a - c * I
  set B : ℂ := b + d * I
  set B' : ℂ := b - d * I
  have e1 : K / (B' * B) * z + K / (A' * B) = K * (A' * z + B') / (A' * B' * B) := by field_simp
  have e2 : K / (B' * B) * z + K / (A * B') = K * (A * z + B) / (A * B' * B) := by field_simp
  rw [e1, e2]
  field_simp

end MoT.S15A4
