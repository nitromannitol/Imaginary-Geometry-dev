import IGBlueprint.Lib.N72_5FinHgt
import IGBlueprint.Lib.N72_7FinFsiFac
import IGBlueprint.Lib.N72_8FinSrtBan

/-!
# Node 72.7, `Flo.Cut`: the reading of the left walk on the free line

The profile `prz` has its whole force at the root, on the right. `left_val`: the data of a candidate on the line to the left of the root. `left_big`: there the left walk from
the tip has a reading at least `avoid k`, so it does not come back to this line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Kfd

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_5Fin
open IGBlueprint.Lib.N47_2Fin (dual_flowing consts)
open IGBlueprint.Lib.N72_7Fin.Fot (theta_chi)
open IGBlueprint.Lib.N72_8Fin.Srt (prz prz_c)

variable {p : ConeProfile} {e : ℝ} {l : List ℂ} {M c : ℝ} {n : ℕ} {d : Candidate}

/-- The force of the profile is at the root, on the right. -/
def Mono (p : ConeProfile) : Prop := ∀ a ∈ Ioo (0 : ℝ) fullTurn, p.clockwiseSum a = p.c

theorem prz_mono {K b ρ : ℝ} (hK : 4 < K) : Mono (prz K b ρ) := by
  intro a ha
  unfold ConeProfile.clockwiseSum
  rw [prz_c hK]
  split_ifs with h
  · exact N72_3Fin.Roo.cum_one ρ .right ha.1.le
  · have h1 : (prz K b ρ).word.cum .left (fullTurn - a) = 0 := 
      N72_3Fin.Roo.cum_one ρ .left (by linarith [ha.2])
    rw [h1, sub_zero]

theorem ee_neg (t : ℝ) : ee (-t) = -ee t := by unfold ee; rw [neg_sq, neg_div]

/-- The point of the diameter of a point of the line right of `2`. -/
theorem zt_right {x y : ℝ} (hy : 2 < y + x) : ∃ s ∈ Ioo (-1 : ℝ) 0, ee s = -(y + x)⁻¹ ∧ zt x y = s := by
  have h0 : 0 < y + x := by linarith
  have h1 : (y + x)⁻¹ < 1 / 2 := by rw [one_div]; exact inv_strictAnti₀ (by norm_num) hy
  obtain ⟨t, ht, e1⟩ := ee_surj (inv_pos.2 h0).le h1
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h => by
    rw [← h] at e1; unfold ee at e1; rw [zero_div] at e1; exact (inv_pos.2 h0).ne e1
  have e2 : ee (-t) = -(y + x)⁻¹ := by rw [ee_neg, e1]
  refine ⟨-t, ⟨by linarith [ht.2], by linarith⟩, e2, ?_⟩
  have hc : ((y : ℂ) + x) ≠ 0 := by exact_mod_cast h0.ne'
  have hm : (((-t : ℝ)) : ℂ) ∈ N6_3Nest.cdisk 1 := ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ht0]; exact ht.2.le⟩
  have h2 : kE ((-t : ℝ) : ℂ) = pt (-((y : ℂ) + x)⁻¹) := by
    unfold kE
    rw [ite_eq_right fun h6 => by have := congrArg Complex.im h6; simp at this, sE_eq]
    have h3 : ((ee (-t) : ℝ) : ℂ) = ((-t : ℝ) : ℂ) / (1 + ((-t : ℝ) : ℂ) ^ 2) := by unfold ee; push_cast; rfl
    rw [← h3, e2]; push_cast; rfl
  unfold zt
  rw [N59_2Fin.exchange_of_ne hc, ← h2, mE_kE hm]

/-- **The data on the line to the left of the root.** -/
theorem left_val (h : Frm p e l M c n) (hp : Mono p) (he : d.e = pole) {y : ℝ} (hy : 2 < y + d.x)
    (hc : y ∉ (bs d p.K (vw p e l M c n)).changes) : (bs d p.K (vw p e l M c n)).value y = (3 * dual p.K / 4 - 2) * lam (dual p.K) := by
  have hK : 4 < p.K := h.good.1
  obtain ⟨s, hs, -, hz⟩ := zt_right hy
  have hs1 : |s| < 1 := abs_lt.2 ⟨hs.1, by linarith [hs.2]⟩
  have hn := el_neg h hs1 hs.2
  have hre := (el_real h hs1).1
  have h1 : fc (el e l n) d.x (realPt y) = realPt (-1 / (el e l n s).im) := by
    have h2 := h.slt.fc_pt d.x (y := (y : ℂ)) (by simp) (by rw [hz, Complex.norm_real]; exact hs1)
    rw [hz] at h2
    refine h2.trans (congrArg pt ?_)
    have h3 : el e l n s = ((el e l n s).im : ℂ) * Complex.I := Complex.ext (by simp [hre]) (by simp)
    have h5 : ((el e l n s).im : ℂ) ≠ 0 := by exact_mod_cast hn.2.ne
    conv_lhs => rw [h3]
    push_cast; field_simp
  have hF : fullTurn = 2 * π := rfl
  have h4 := (h.hgt he h1).2 hc
  rw [h4.2, cover_val (j := -1) rfl (a := (el e l n s).im + fullTurn) ⟨by rw [hF]; linarith [hn.1], by linarith [hn.2]⟩ (by push_cast; ring) hn.2.ne,
    hp _ ⟨by rw [hF]; linarith [hn.1], by linarith [hn.2]⟩,
    Complex.arg_ofReal_of_nonneg (div_pos_of_neg_of_neg (by norm_num) hn.2).le]
  obtain ⟨c1, c2, -⟩ := consts hK
  have k3 : p.r = lam p.K * (p.c + 2) := by
    have := N17_1Fin.lam_pos (show 0 < p.K by linarith)
    unfold ConeProfile.c; field_simp; ring
  rw [k3]; push_cast
  linear_combination 2 * c1 - (1 / 2) * c2

/-- **The reading of the left walk there.** -/
theorem left_big (h : Frm p e l M c n) (hp : Mono p) (he : d.e = pole) (hd : d.valid p.K (vw p e l M c n)) :
    Fot.Mis.Big (dual p.K) (bs d p.K (vw p e l M c n)) Side.left.θ {y | 2 < y + d.x} := by
  have hK : 4 < p.K := h.good.1
  intro s' y hy hyJ hyc
  change 2 < y + d.x at hyJ
  obtain ⟨-, -, c3⟩ := consts hK
  have hk := dual_flowing hK
  have hv := left_val h hp he hyJ hyc
  have key : ∀ r : ℝ, s'.sign * ((3 * dual p.K / 4 - 2) * lam (dual p.K) + -Side.left.sign * ((1 - dual p.K / 4) * lam (dual p.K))) = r * lam (dual p.K) →
      dual p.K / 2 - 2 ≤ -1 + r → avoid (dual p.K) ≤ (bs d p.K (vw p e l M c n)).reading (dual p.K) Side.left.θ s' y := fun r h1 h2 => by
    show dual p.K / 2 - 2 ≤ -1 + s'.sign * ((bs d p.K (vw p e l M c n)).value y + Side.left.θ * chi (dual p.K)) / lam (dual p.K)
    rw [hv, theta_chi hK, h1, mul_div_assoc, div_self c3.ne', mul_one]; exact h2
  cases s' with
  | right => exact key (dual p.K / 2 - 1) (by simp only [Side.sign]; ring) (by linarith)
  | left =>
    have hy0 : y < 0 := by have : 0 < (-1 : ℝ) * y := hy; linarith
    refine key (1 - dual p.K / 2) (by simp only [Side.sign]; ring) ?_
    rcases hd.2.2.2 with h0 | ⟨s₃, h3, h4⟩
    · linarith
    have h3' : 0 < s₃.sign * d.x := h3
    cases s₃ with
    | left => simp only [Side.sign] at h3'; linarith
    | right =>
      have h5 := h4 (y + d.x) ⟨by linarith, by rw [abs_of_pos (by linarith)]; linarith⟩ (fun h6 => hyc (Finset.mem_image.2 ⟨y + d.x, by
        have e4 : Side.right.sign * (y + d.x) = y + d.x := by simp [Side.sign]
        rwa [e4] at h6, by ring⟩))
      have e4 : Side.right.sign * (y + d.x) = y + d.x := by simp [Side.sign]
      have e5 : -Side.right.sign * π / 2 = Side.right.θ := rfl
      have hv' : (d.profile p.K (vw p e l M c n)).value (y + d.x) = _ := hv
      unfold Steps.reading at h5
      rw [e4, e5, theta_chi hK, hv'] at h5
      have e6 : Side.right.sign * ((3 * dual p.K / 4 - 2) * lam (dual p.K) + -Side.right.sign * ((1 - dual p.K / 4) * lam (dual p.K))) = (dual p.K - 3) * lam (dual p.K) := by
        simp only [Side.sign]; ring
      rw [e6, mul_div_assoc, div_self c3.ne', mul_one] at h5
      linarith

end IGBlueprint.Lib.N72_7Fin.Kfd
