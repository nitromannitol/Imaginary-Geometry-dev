import IGBlueprint.Lib.N80_3FinEdgUni

/-!
# Node 80.3, edge lemma, part 4: the logarithm of a univalent map of an annulus

`exists_uni`: a holomorphic function `h` on the strip which is periodic, takes a value twice only at points which differ by a multiple of the
period, has modulus in `(0,1)`, and modulus tending to 1 at the left edge, is `exp (-F)` with a map `F` as in the edge lemma.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace IGBlueprint.Lib.N80_3Fin.Edg

open N77_4Cht (openStrip Equiv')

local notation "per" => N77_4Cht.period

variable {m : ℝ}

theorem convex_strip (m : ℝ) : Convex ℝ (openStrip m) := (convex_Ioo 0 m).is_linear_preimage reCLM.isBoundedLinearMap.toIsLinearMap

theorem nonempty_strip (hm : 1 ≤ m) : (openStrip m).Nonempty := ⟨((1 / 2 : ℝ) : ℂ), by rw [mem_strip, ofReal_re]; constructor <;> linarith⟩

theorem exp_int (k : ℤ) : exp (k * per) = 1 := by rw [exp_int_mul, N77_4Cht.exp_period, one_zpow]

theorem exp_eq_one {z : ℂ} (h : exp z = 1) : ∃ k : ℤ, z = k * per := by
  obtain ⟨k, hk⟩ := exp_eq_one_iff.1 h
  exact ⟨k, by rw [hk, per_eq]; push_cast; ring⟩

/-- A holomorphic logarithm of 1 on the strip is constant. -/
theorem log_const (hm : 1 ≤ m) {c : ℂ → ℂ} (hc : DifferentiableOn ℂ c (openStrip m)) (h1 : ∀ w ∈ openStrip m, exp (c w) = 1) :
    ∃ k : ℤ, ∀ w ∈ openStrip m, c w = k * per := by
  have hz : EqOn (deriv c) 0 (openStrip m) := by
    intro w hw
    have hn := (isOpen_strip m).mem_nhds hw
    have h2 := ((hc.differentiableAt hn).hasDerivAt).cexp
    have h3 : HasDerivAt (fun w => exp (c w)) 0 w :=
      (hasDerivAt_const w (1 : ℂ)).congr_of_eventuallyEq (by filter_upwards [hn] with z hz using h1 z hz)
    have := h2.unique h3
    rw [h1 w hw, one_mul] at this
    exact this
  obtain ⟨a, ha⟩ := (isOpen_strip m).exists_is_const_of_deriv_eq_zero (convex_strip m).isPreconnected hc hz
  obtain ⟨w, hw⟩ := nonempty_strip hm
  obtain ⟨k, hk⟩ := exp_eq_one (h1 w hw)
  exact ⟨k, fun z hz => by rw [ha z hz, ← ha w hw, hk]⟩

theorem im_near {w : ℂ} {y ε : ℝ} (h : ‖w - y * I‖ < ε) : |w.im - y| < ε :=
  ball_im (by rw [mem_ball, dist_eq_norm]; exact h)

theorem exists_uni (hm : 1 ≤ m) {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (openStrip m)) (hp : ∀ w ∈ openStrip m, h (w + per) = h w)
    (hs : ∀ w ∈ openStrip m, ∀ w' ∈ openStrip m, h w = h w' → ∃ k : ℤ, w' = w + k * per)
    (h01 : ∀ w ∈ openStrip m, h w ≠ 0 ∧ ‖h w‖ < 1)
    (he : ∀ y : ℝ, Tendsto (fun w => ‖h w‖) (𝓝[openStrip m] (y * I)) (𝓝 1)) :
    ∃ F : ℂ → ℂ, Uni m F ∧ ∀ w ∈ openStrip m, exp (-F w) = h w := by
  have hsc : IsSimplyConnected (openStrip m) := by
    have := (convex_strip m).contractibleSpace (nonempty_strip hm)
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hLd, hL⟩ := InteractingSLE.exists_differentiableOn_exp_eq_of_isSimplyConnected (isOpen_strip m) hsc hd fun w hw => (h01 w hw).1
  set F : ℂ → ℂ := fun w => -L w with hF
  have hFe : ∀ w ∈ openStrip m, exp (-F w) = h w := fun w hw => by rw [hF]; simp only [neg_neg]; exact hL w hw
  have hre : ∀ w ∈ openStrip m, (F w).re = -Real.log ‖h w‖ := fun w hw => by
    rw [← hFe w hw, norm_exp, Real.log_exp, neg_re, neg_neg]
  have hpre : Pre m F := by
    refine ⟨hLd.neg, fun w hw w' hw' e => hs w hw w' hw' (by rw [← hFe w hw, ← hFe w' hw', e]), fun w hw => ?_, fun y => ?_⟩
    · rw [hre w hw]; have := Real.log_neg (norm_pos_iff.2 (h01 w hw).1) (h01 w hw).2; linarith
    · have := ((Real.continuousAt_log one_ne_zero).tendsto.comp (he y)).neg
      rw [Real.log_one, neg_zero] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using (hre w hw).symm
  -- the multiple of the period
  have hadd : ∀ w ∈ openStrip m, w + per ∈ openStrip m := fun w hw => by simpa using strip_add 1 hw
  obtain ⟨k, hk⟩ := log_const hm (c := fun w => F (w + per) - F w)
    ((hpre.dif.comp (by fun_prop) hadd).sub hpre.dif) fun w hw => by
      have h2 : exp (L (w + per)) = exp (L w) := by rw [hL _ (hadd w hw), hL w hw, hp w hw]
      show exp (-L (w + per) - -L w) = 1
      rw [neg_sub_neg, exp_sub, h2, div_self (exp_ne_zero _)]
  have hk' : ∀ w ∈ openStrip m, F (w + per) = F w + k * per := fun w hw => by rw [← hk w hw]; ring
  have hb := hpre.bdry_add hm hk'
  have hmono := hpre.strictMono hm
  have h2π := Real.two_pi_pos
  have hk0 : 0 < k := by
    have h1 := hmono (show (0 : ℝ) < 0 + 2 * π by linarith)
    rw [hb] at h1
    have : (0 : ℝ) < k := by
      by_contra hc
      nlinarith [not_lt.1 hc]
    exact_mod_cast this
  have hk1 : k ≤ 1 := by
    by_contra hc
    have hc' : (2 : ℝ) ≤ k := by exact_mod_cast (show (2 : ℤ) ≤ k by omega)
    have hmem : bdry m F 0 + 2 * π ∈ Ioo (bdry m F 0) (bdry m F (2 * π)) := by
      have := hb 0
      rw [zero_add] at this
      rw [this]; constructor <;> nlinarith
    obtain ⟨y, hy, hye⟩ := intermediate_value_Ioo h2π.le (hpre.differentiable hm).continuous.continuousOn hmem
    set ε := min y (2 * π - y) / 2 with hε
    have hε0 : 0 < ε := by rw [hε]; exact half_pos (lt_min hy.1 (by linarith [hy.2]))
    have hε1 : 2 * ε ≤ y := by rw [hε]; linarith [min_le_left y (2 * π - y)]
    have hε2 : 2 * ε ≤ 2 * π - y := by rw [hε]; linarith [min_le_right y (2 * π - y)]
    obtain ⟨δ, hδ, h1⟩ := hpre.local_surj hm 0 hε0
    obtain ⟨δ', hδ', h2⟩ := hpre.local_surj hm y hε0
    set t : ℝ := min δ δ' / 2 with ht
    have ht0 : 0 < t := half_pos (lt_min hδ hδ')
    have ht1 : t < δ := by rw [ht]; linarith [min_le_left δ δ', lt_min hδ hδ']
    have ht2 : t < δ' := by rw [ht]; linarith [min_le_right δ δ', lt_min hδ hδ']
    have hnt : ‖(t : ℂ)‖ = t := by rw [norm_real, Real.norm_of_nonneg ht0.le]
    obtain ⟨w, hw, hwn, hwe⟩ := h1 (bdry m F 0 * I + t) (by simpa using ht0) (by rw [add_sub_cancel_left, hnt]; exact ht1)
    obtain ⟨w', hw', hwn', hwe'⟩ := h2 (bdry m F y * I + t) (by simpa using ht0) (by rw [add_sub_cancel_left, hnt]; exact ht2)
    have e : F w' = F w + per := by rw [hwe, hwe', hye, per_eq]; push_cast; ring
    have e' : h w = h w' := by
      rw [← hFe w hw, ← hFe w' hw', e, neg_add, exp_add, exp_neg (per), N77_4Cht.exp_period, inv_one, mul_one]
    obtain ⟨j, hj⟩ := hs w hw w' hw' e'
    have hi : w'.im = w.im + j * (2 * π) := by rw [hj]; simp [N77_4Cht.period_im, N77_4Cht.period_re]
    have i1 := abs_lt.1 (im_near hwn)
    have i2 := abs_lt.1 (im_near hwn')
    have j0 : (0 : ℝ) < j := by
      by_contra hc
      nlinarith [not_lt.1 hc]
    have j1 : (j : ℝ) < 1 := by
      by_contra hc
      nlinarith [not_lt.1 hc]
    have a : (0 : ℤ) < j := by exact_mod_cast j0
    have b : j < (1 : ℤ) := by exact_mod_cast j1
    omega
  obtain rfl : k = 1 := by omega
  have hk2 : Equiv' F (openStrip m) := fun w hw => by rw [hk' w hw]; simp
  refine ⟨F, ⟨hpre.dif, hk2, ?_, hpre.pos, hpre.edge⟩, hFe⟩
  intro w hw w' hw' e
  obtain ⟨j, hj⟩ := hpre.sep w hw w' hw' e
  have h3 : ∀ y : ℝ, bdry m F (y + 2 * π) = bdry m F y + 2 * π := fun y => by simpa using hb y
  have h4 := N77_4Cht.equiv_int (N77_4Cht.col_strip m) hk2 hw j
  rw [← hj, e] at h4
  have h5 : (j : ℂ) * per = 0 := by simpa using h4
  rw [hj, h5, add_zero]

end IGBlueprint.Lib.N80_3Fin.Edg
