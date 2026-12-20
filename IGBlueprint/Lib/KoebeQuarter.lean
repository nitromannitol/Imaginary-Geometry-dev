import QuantumZipper.Proofs.Complex.KoebeBasic

/-! The sharp covering estimate follows from the second-coefficient bound by applying it
both to a normalized univalent map and to its Möbius transform at an omitted value. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.KoebeQuarter

variable (secondCoeffBound : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) →
  InjOn f (ball 0 1) → f 0 = 0 → deriv f 0 = 1 → ‖deriv (deriv f) 0‖ ≤ 4)

include secondCoeffBound

/-- An omitted value of a normalized univalent map is at least (1/4) from the origin,
assuming the sharp second-coefficient estimate. -/
theorem quarter_le_norm_of_omitted {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hi : InjOn f (ball 0 1)) (h0 : f 0 = 0) (h1 : deriv f 0 = 1)
    {w : ℂ} (hw : w ∉ f '' ball 0 1) : 1 / 4 ≤ ‖w‖ := by
  have h0D : (0 : ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  have hw0 : w ≠ 0 := fun e => hw ⟨0, h0D, h0.trans e.symm⟩
  let d : ℂ → ℂ := fun z => 1 - f z / w
  let g : ℂ → ℂ := fun z => f z / d z
  have hd0 : ∀ z ∈ ball 0 1, d z ≠ 0 := by
    intro z hz e
    apply hw
    refine ⟨z, hz, ?_⟩
    exact (div_eq_iff hw0).mp ((sub_eq_zero.mp e).symm) |>.trans (one_mul w)
  have hdd : DifferentiableOn ℂ d (ball 0 1) := fun z hz => ((hd z hz).div_const w).const_sub 1
  have hgd : DifferentiableOn ℂ g (ball 0 1) := hd.div hdd hd0
  have hgi : InjOn g (ball 0 1) := by
    intro z hz u hu e
    apply hi hz hu
    have he : f z * d u = f u * d z := (div_eq_div_iff (hd0 z hz) (hd0 u hu)).mp e
    dsimp [d] at he
    linear_combination he
  have hd0val : d 0 = 1 := by simp [d, h0]
  have hg0 : g 0 = 0 := by simp [g, h0]
  have hder : ∀ z ∈ ball 0 1, deriv g z = deriv f z / d z ^ 2 := by
    intro z hz
    have hfz := (hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hdz : HasDerivAt d (0 - deriv f z / w) z :=
      (hasDerivAt_const z (1 : ℂ)).sub (hfz.div_const w)
    have hgz := hfz.fun_div hdz (hd0 z hz)
    refine hgz.deriv.trans ?_
    congr 1
    dsimp [d]
    ring
  have hg1 : deriv g 0 = 1 := by rw [hder 0 h0D, h1, hd0val]; norm_num
  have hnf := isOpen_ball.mem_nhds h0D
  have hdf := ((hd.deriv isOpen_ball).differentiableAt hnf).hasDerivAt
  have hdz : HasDerivAt d (-(1 : ℂ) / w) 0 := by
    have hf0 := (hd.differentiableAt hnf).hasDerivAt
    rw [h1] at hf0
    have h := HasDerivAt.const_sub 1 (hf0.div_const w)
    rw [neg_div] at *
    exact h
  have hq := hdf.fun_div (hdz.fun_pow 2) (pow_ne_zero 2 (hd0 0 h0D))
  have heq : deriv g =ᶠ[𝓝 0] fun z => deriv f z / d z ^ 2 := by
    filter_upwards [hnf] with z hz
    exact hder z hz
  have hsec : deriv (deriv g) 0 = deriv (deriv f) 0 + 2 / w := by
    rw [heq.deriv_eq, hq.deriv, h1, hd0val]
    norm_num
    ring
  have hdiff : (2 : ℂ) / w = deriv (deriv g) 0 - deriv (deriv f) 0 := by rw [hsec]; ring
  have hnorm : ‖(2 : ℂ) / w‖ ≤ 8 :=
    calc
      ‖(2 : ℂ) / w‖ = ‖deriv (deriv g) 0 - deriv (deriv f) 0‖ := congrArg norm hdiff
      _ ≤ ‖deriv (deriv g) 0‖ + ‖deriv (deriv f) 0‖ := norm_sub_le _ _
      _ ≤ 8 := by linarith [secondCoeffBound g hgd hgi hg0 hg1, secondCoeffBound f hd hi h0 h1]
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num] at hnorm
  have hmul := (div_le_iff₀ (norm_pos_iff.mpr hw0)).mp hnorm
  linarith

/-- Covering estimate on the unit disk, assuming the sharp second-coefficient estimate. -/
theorem ball_subset_image_of_secondCoeffBound {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (ball 0 1)) (hi : InjOn f (ball 0 1)) :
    ball (f 0) (‖deriv f 0‖ / 4) ⊆ f '' ball 0 1 := by
  have h0D : (0 : ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  have ha : deriv f 0 ≠ 0 := QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn isOpen_ball hd hi h0D
  let g : ℂ → ℂ := fun z => (f z - f 0) / deriv f 0
  have hgd : DifferentiableOn ℂ g (ball 0 1) := (hd.sub_const _).div_const _
  have hgi : InjOn g (ball 0 1) := by
    intro z hz u hu e
    apply hi hz hu
    have he : f z - f 0 = f u - f 0 := (div_left_inj' ha).mp e
    linear_combination he
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : deriv g 0 = 1 := by
    have hgf := ((hd.differentiableAt (isOpen_ball.mem_nhds h0D)).hasDerivAt.sub_const (f 0)).div_const
      (deriv f 0)
    simpa only [div_self ha] using hgf.deriv
  intro w hw
  by_contra hw'
  have hgw : (w - f 0) / deriv f 0 ∉ g '' ball 0 1 := by
    rintro ⟨z, hz, he⟩
    have he' : f z - f 0 = w - f 0 := (div_left_inj' ha).mp he
    exact hw' ⟨z, hz, by linear_combination he'⟩
  have hq := quarter_le_norm_of_omitted secondCoeffBound hgd hgi hg0 hg1 hgw
  rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr ha)] at hq
  rw [mem_ball, dist_eq_norm] at hw
  linarith

end IGBlueprint.Lib.KoebeQuarter
