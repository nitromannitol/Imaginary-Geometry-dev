import IGBlueprint.Lib.N79_1FbiMrk
import IGBlueprint.Lib.N24_1SurvivorMean

/-!
# Node 79.1, second line: the free arc

On the free arc the survivor mean keeps the boundary values of the word. A prime end `θ` of the free arc flows back to a real angle `Θ 0` and stays between the marks.
At `θ` both logarithms of the radial chart have the imaginary part `θ - Θ 0`, and the words at the times `t` and `0` have the same floors there (`val`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Fbi

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1F IGBlueprint.Lib.N79_1Fob RadSew

theorem cis_ne {x y : ℝ} (n : ℤ) (h : x - y ∈ Ioo (2 * π * n) (2 * π * (n + 1))) : cis x ≠ cis y := by
  intro he
  unfold cis at he
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have h1 : (x : ℂ) = y + k * (2 * π) := by
    have : (x : ℂ) * Complex.I = (y + k * (2 * π)) * Complex.I := by rw [hk]; ring
    exact mul_right_cancel₀ Complex.I_ne_zero this
  have h2 : x = y + k * (2 * π) := by exact_mod_cast h1
  have hp := Real.two_pi_pos
  have h3 : (n : ℝ) < k := by
    have := h.1; rw [h2] at this
    by_contra hc
    nlinarith [not_lt.1 hc]
  have h4 : (k : ℝ) < n + 1 := by
    have := h.2; rw [h2] at this
    by_contra hc
    nlinarith [not_lt.1 hc]
  have h3' : n < k := by exact_mod_cast h3
  have h4' : k < n + 1 := by exact_mod_cast h4
  omega

theorem floor_of {x y : ℝ} (n : ℤ) (h : x - y ∈ Ioo (2 * π * n) (2 * π * (n + 1))) : ⌊(x - y) / (2 * π)⌋ = n := by
  have hp := Real.two_pi_pos
  rw [Int.floor_eq_iff, le_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith [h.1, h.2]

/-- Off the marks the mean of a word is continuous on the circle. -/
theorem harm_cont (a : CircleWord) (q C : ℝ) {x : ℝ} (hw : cis x ≠ cis a.w) (hv : ∀ i : a.Idx, cis x ≠ cis (a.v i)) :
    ContinuousAt (a.harmonic q C) (cis x) := by
  have key : ∀ c : ℝ, cis x ≠ cis c → ContinuousAt (fun z : ℂ => (1 - z * cis (-c)).arg) (cis x) := fun c hc => by
    refine ContinuousAt.comp (f := fun z : ℂ => 1 - z * cis (-c)) (Complex.continuousAt_arg ?_) (by fun_prop)
    have h1 : cis x * cis (-c) ≠ 1 := fun h => hc (by
      have h2 : cis (-c) * cis c = 1 := by rw [cis_mul_cis, neg_add_cancel]; simp [cis]
      calc cis x = cis x * (cis (-c) * cis c) := by rw [h2, mul_one]
        _ = cis c := by rw [← mul_assoc, h, one_mul])
    rw [cis_mul_cis] at h1 ⊢
    set ψ := x + -c
    have hre : (cis ψ).re = Real.cos ψ := Complex.exp_ofReal_mul_I_re ψ
    have him : (cis ψ).im = Real.sin ψ := Complex.exp_ofReal_mul_I_im ψ
    left
    rw [Complex.sub_re, Complex.one_re, hre]
    refine sub_pos.2 (lt_of_le_of_ne (Real.cos_le_one ψ) fun hc1 => h1 ?_)
    have hs : Real.sin ψ = 0 := by
      have := Real.sin_sq_add_cos_sq ψ
      rw [hc1] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    exact Complex.ext (by rw [hre, hc1, Complex.one_re]) (by rw [him, hs, Complex.one_im])
  unfold CircleWord.harmonic
  exact (continuousAt_const.sub (continuousAt_const.mul (key _ hw))).sub (tendsto_finsetSum _ fun i _ => (key _ (hv i)).const_mul _)

/-- The word with free places of its marks. -/
def wrd (a b c d α β : ℝ) : CircleWord := ⟨a, [(b, α, 0), (c, 2, 0), (d, β, 1)]⟩

theorem wrd_strength (q a b c d α β : ℝ) : (wrd a b c d α β).strength q = chi q + (2 + (α + 2 + β)) / (2 * Real.sqrt q) := by
  unfold CircleWord.strength
  rw [show (wrd a b c d α β).total = α + 2 + β from (Fin.sum_univ_three (fun i : Fin 3 => (wrd a b c d α β).ρ i)).trans rfl]

theorem wrd_ne {a b c d α β x : ℝ} (n : ℤ) (ha : x - a ∈ Ioo 0 (2 * π)) (hb : x - b ∈ Ioo 0 (2 * π)) (hc : x - c ∈ Ioo (2 * π * n) (2 * π * (n + 1)))
    (hd : x - d ∈ Ioo 0 (2 * π)) : cis x ≠ cis (wrd a b c d α β).w ∧ ∀ i : (wrd a b c d α β).Idx, cis x ≠ cis ((wrd a b c d α β).v i) := by
  have e : ∀ {y : ℝ}, y ∈ Ioo 0 (2 * π) → y ∈ Ioo (2 * π * ((0 : ℤ) : ℝ)) (2 * π * (((0 : ℤ) : ℝ) + 1)) := fun h => by simpa using h
  refine ⟨cis_ne 0 (e ha), fun i => ?_⟩
  change Fin 3 at i
  fin_cases i
  · exact cis_ne 0 (e hb)
  · exact cis_ne n hc
  · exact cis_ne 0 (e hd)

/-- The boundary value: it depends on the marks only through the side `n` of the middle one. -/
theorem val {q : ℝ} (hq : 0 < q) (C : ℝ) {a b c d α β x : ℝ} (n : ℤ) (ha : x - a ∈ Ioo 0 (2 * π)) (hb : x - b ∈ Ioo 0 (2 * π))
    (hc : x - c ∈ Ioo (2 * π * n) (2 * π * (n + 1))) (hd : x - d ∈ Ioo 0 (2 * π)) :
    (wrd a b c d α β).harmonic q C (cis x) + (2 + (α + 2 + β)) / (2 * Real.sqrt q) * x =
      C + lam q + (lam q * α * (1 / 2) + lam q * 2 * (1 / 2 + n) + lam q * β * (1 / 2)) := by
  have e : ∀ {y : ℝ}, y ∈ Ioo 0 (2 * π) → y ∈ Ioo (2 * π * ((0 : ℤ) : ℝ)) (2 * π * (((0 : ℤ) : ℝ) + 1)) := fun h => by simpa using h
  obtain ⟨h1, h2⟩ := wrd_ne (α := α) (β := β) n ha hb hc hd
  have h := N24_1.circleWord_harmonic_cis_eq (wrd a b c d α β) hq C x h1 h2
  rw [wrd_strength, add_sub_cancel_left] at h
  rw [h]
  have hs : ∑ i : (wrd a b c d α β).Idx, lam q * (wrd a b c d α β).ρ i * (1 / 2 + (⌊(x - (wrd a b c d α β).v i) / (2 * π)⌋ : ℝ)) =
      lam q * α * (1 / 2 + (⌊(x - b) / (2 * π)⌋ : ℝ)) + lam q * 2 * (1 / 2 + (⌊(x - c) / (2 * π)⌋ : ℝ)) + lam q * β * (1 / 2 + (⌊(x - d) / (2 * π)⌋ : ℝ)) :=
    (Fin.sum_univ_three (fun i : Fin 3 => lam q * (wrd a b c d α β).ρ i * (1 / 2 + (⌊(x - (wrd a b c d α β).v i) / (2 * π)⌋ : ℝ)))).trans rfl
  rw [hs, show (wrd a b c d α β).w = a from rfl, floor_of 0 (e ha), floor_of 0 (e hb), floor_of n hc, floor_of 0 (e hd)]
  push_cast
  ring

variable {r : Radial} {w v α β : ℝ}

theorem cut_wrd (r : Radial) (w v α β : ℝ) (t : ℝ≥0) : r.atCut (forceWord w v α β) t = wrd (r.W t) (r.V 0 t) (r.V 1 t) (r.V 2 t) α β := rfl

/-- The survivor mean at the image of a point of the disc. -/
theorem mean_inv (hW : Continuous r.W) (a : CircleWord) (q C : ℝ) (t : ℝ≥0) {x : ℂ} (hx : x ∈ D) :
    r.survivorMean a q 0 C t (r.inv t x) = (r.atCut a t).harmonic q C x + a.strength q * (trajInt r.W t x).im -
      chi q * (∫ u in (0 : ℝ)..t, N21_1Pair.radialDerivFactor (traj r.W t x u * cis (-r.W u.toNNReal))).im := by
  have hcW := contW hW t
  obtain ⟨hdom, hmap⟩ := radialInv_spec hcW hx
  obtain ⟨h1, h2⟩ := traj_spec hcW hx
  have hfac : ∀ u ∈ uIcc (0 : ℝ) t, N21_1Pair.radialImageFactor r.W u (radialInv r.W t x) = traj r.W t x u * cis (-r.W u.toNNReal) := fun u hu => by
    rw [uIcc_of_le t.coe_nonneg] at hu
    unfold N21_1Pair.radialImageFactor
    rw [radialInv_eq_of_solOn hcW hx h2 h1, N21_3.radialMap_toNNReal (diskSol_of_solOn h2) hu]
  unfold Radial.survivorMean Radial.inv Radial.dom Radial.g
  dsimp only
  rw [hmap, N21_1Pair.radialMap_logRatio_integral hcW hdom, N21_1Pair.radialMap_logDeriv_integral hcW hdom, zero_mul, add_zero]
  beta_reduce
  rw [intervalIntegral.integral_congr fun u hu => congrArg radQ (hfac u hu),
    intervalIntegral.integral_congr fun u hu => congrArg N21_1Pair.radialDerivFactor (hfac u hu)]
  rfl

/-- An access of the free arc flows back to the time 0. -/
theorem arc_back (h : Marked r (forceWord w v α β)) {t : ℝ≥0} {θ : ℝ} (hθ : θ ∈ Ioo (r.V 0 t) (r.V 2 t + 2 * π)) :
    ∃ Θ, Back r.W 0 t Θ ∧ Θ t = θ := by
  have hW : Continuous r.W := h.1.1
  have o := order h
  have ot := o t
  rcases birth_of hW (θ := θ) (t := t) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ with h1 | ⟨a, -, ha⟩
  · exact h1
  exfalso
  obtain ⟨s, -, -, Θ, hB, hΘ, h3⟩ := ha (min (θ - r.V 0 t) (r.V 2 t + 2 * π - θ)) (lt_min (by linarith [hθ.1]) (by linarith [hθ.2]))
  have m1 := min_le_left (θ - r.V 0 t) (r.V 2 t + 2 * π - θ)
  have m2 := min_le_right (θ - r.V 0 t) (r.V 2 t + 2 * π - θ)
  have k1 := keep_gt hW (force0 h).1 hB (by rw [hΘ]; linarith [hθ.1]) s ⟨le_rfl, hB.le⟩
  have k2 := keep_lt hW (force2 h).1 hB (by rw [hΘ]; linarith [hθ.2]) s ⟨le_rfl, hB.le⟩
  rw [hΘ] at k1 k2
  have os := o s
  rcases h3 with h3 | h3 <;> linarith

theorem arcStep : ArcStep := by
  intro q C w v α β r hq hwv hM _ t θ hθ hne
  have hW : Continuous r.W := hM.1.1
  have hcW := contW hW t
  obtain ⟨Θ, hB, hΘ⟩ := arc_back hM hθ
  obtain ⟨o1, o2, o3, o4⟩ := order hM t
  obtain ⟨hF0, v0⟩ := force0 hM
  obtain ⟨hF1, v1⟩ := force1 hM
  obtain ⟨hF2, v2⟩ := force2 hM
  have h00 : (0 : ℝ≥0) ∈ Icc 0 t := ⟨le_rfl, bot_le⟩
  have k0 := keep_gt hW hF0 hB (by rw [hΘ]; linarith [hθ.1]) 0 h00
  have k2 := keep_lt hW hF2 hB (by rw [hΘ]; linarith [hθ.2]) 0 h00
  rw [hΘ, v0, NNReal.coe_zero] at k0
  rw [hΘ, v2, NNReal.coe_zero] at k2
  have g0 : Θ 0 - v ∈ Ioo 0 (2 * π) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  obtain ⟨n, n1, n2⟩ : ∃ n : ℤ, θ - r.V 1 t ∈ Ioo (2 * π * n) (2 * π * (n + 1)) ∧ Θ 0 - w ∈ Ioo (2 * π * n) (2 * π * (n + 1)) := by
    rcases lt_or_gt_of_ne hne with hl | hl
    · have k1 := keep_lt hW hF1 hB (by rw [hΘ]; linarith) 0 h00
      rw [hΘ, v1, NNReal.coe_zero] at k1
      refine ⟨-1, ?_, ?_⟩ <;> push_cast <;> constructor <;> linarith [hθ.1, hwv.1, hwv.2, g0.1]
    · have k1 := keep_gt hW hF1 hB (by rw [hΘ]; linarith) 0 h00
      rw [hΘ, v1, NNReal.coe_zero] at k1
      refine ⟨0, ?_, ?_⟩ <;> push_cast <;> constructor <;> linarith [hθ.2, hwv.1, hwv.2, g0.2]
  have a1 : θ - r.W t ∈ Ioo 0 (2 * π) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have a2 : θ - r.V 0 t ∈ Ioo 0 (2 * π) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have a3 : θ - r.V 2 t ∈ Ioo 0 (2 * π) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have e1 := val hq C (α := α) (β := β) n a1 a2 n1 a3
  have e2 := val hq C (α := α) (β := β) n g0 g0 n2 g0
  obtain ⟨b1, b2⟩ := wrd_ne (α := α) (β := β) n a1 a2 n1 a3
  obtain ⟨c1, c2⟩ := wrd_ne (α := α) (β := β) n g0 g0 n2 g0
  have l1 := lim_int hB hcW
  have l2 := lim_der hB hcW
  have l3 := lim_start hB hcW
  rw [hΘ] at l1 l2 l3
  have L1 := ((harm_cont (wrd (r.W t) (r.V 0 t) (r.V 1 t) (r.V 2 t) α β) q C b1 b2).tendsto.mono_left (nhdsWithin_le_nhds (s := D)))
  have L2 := (harm_cont (wrd v v w v α β) q C c1 c2).tendsto.comp l3
  have L3 := (Complex.continuous_im.tendsto _).comp l1
  have L := (((L1.add (L3.const_mul ((wrd v v w v α β).strength q))).sub (l2.const_mul (chi q))).sub L2)
  unfold Same
  have e0 : (wrd (r.W t) (r.V 0 t) (r.V 1 t) (r.V 2 t) α β).harmonic q C (cis θ) +
      (wrd v v w v α β).strength q * (((θ - Θ 0 : ℝ) : ℂ) * Complex.I).im - chi q * (θ - Θ 0) - (wrd v v w v α β).harmonic q C (cis (Θ 0)) = 0 := by
    rw [wrd_strength, Complex.mul_I_im, Complex.ofReal_re]
    linear_combination e1 - e2
  rw [e0] at L
  refine L.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [mean_inv hW _ q C t hx, cut_wrd]
  rfl

end IGBlueprint.Lib.N79_1Fbi
