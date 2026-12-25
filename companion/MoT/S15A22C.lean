import IGBlueprint.Lib.N8_2FarSetup
import MoT.S15A22A

/-!
# 15.A22, part C: the words and the path of the word with the force `-4` at `x`, read on the path of the forward word

* `fw r`, `pw r x`: the words `(r at 0+)` and `(r at 0+, -4 at x)`; `dw r x c`: the same with a mark of weight `0` on the left.
* `path_of_gap`: as long as the gap of `x` is positive, the images along a path of `fw r` solve the equations of the word `pw r x`, driven by `btil`.
* `good_of_gap`: the word seen at such a time is not at its threshold.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A22

open InteractingSLE InteractingSLE.Sec2 InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow IGBlueprint.Lib.N6_1

/-- The forward word. -/
def fw (r : ℝ) : Word := .one .right 0 r

/-- The word with the force `-4` at `x`. -/
def pw (r x : ℝ) : Word := ⟨[], [(0, r), (x, -4)]⟩

variable {k r x : ℝ} {g : ℝ → ℝ}

theorem fw_ordered (r : ℝ) : (fw r).ordered := by
  refine ⟨fun i => i.elim0, fun i => i.elim0, fun (i j : Fin 1) _ => ?_, fun (i : Fin 1) => ?_⟩
  · rw [Subsingleton.elim i j]
  · rw [Fin.fin_one_eq_zero i]; exact le_refl (0 : ℝ)

theorem pw_ordered (r : ℝ) (hx : 0 < x) : (pw r x).ordered := by
  refine ⟨fun i => i.elim0, fun i => i.elim0, fun (i j : Fin 2) h => ?_, fun (i : Fin 2) => ?_⟩
  · fin_cases i <;> fin_cases j
    · exact le_refl (0 : ℝ)
    · exact hx.le
    · exact absurd h (Nat.not_succ_le_zero 0)
    · exact le_refl x
  · fin_cases i
    · exact le_refl (0 : ℝ)
    · exact hx.le

/-- The two words with a mark of weight `0` on the left (the form in which the library knows the density). -/
def dw (l : Marks) (r : ℝ) : Word := ⟨[(0, 0)], (0, r) :: l⟩

theorem dw_ordered (r : ℝ) : (dw [] r).ordered := by
  refine ⟨fun (i j : Fin 1) _ => ?_, fun (i : Fin 1) => ?_, fun (i j : Fin 1) _ => ?_, fun (i : Fin 1) => ?_⟩
  · rw [Subsingleton.elim i j]
  · rw [Fin.fin_one_eq_zero i]; exact le_refl (0 : ℝ)
  · rw [Subsingleton.elim i j]
  · rw [Fin.fin_one_eq_zero i]; exact le_refl (0 : ℝ)

/-! ## Thresholds -/

theorem sum0 (ρ v : Fin 0 → ℝ) (W : ℝ) : ∑ i ∈ Finset.univ.filter (fun i => v i = W), ρ i = 0 := Finset.sum_eq_zero fun i _ => i.elim0

theorem sum1 (ρ v : Fin 1 → ℝ) (W : ℝ) : ∑ i ∈ Finset.univ.filter (fun i => v i = W), ρ i = if v 0 = W then ρ 0 else 0 := by
  rw [Finset.sum_filter, Fin.sum_univ_one]

theorem sum2 (ρ v : Fin 2 → ℝ) (W : ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => v i = W), ρ i = (if v 0 = W then ρ 0 else 0) + if v 1 = W then ρ 1 else 0 := by
  rw [Finset.sum_filter, Fin.sum_univ_two]

theorem not_thr_fw (hr : -2 < r) (W : ℝ) (vL : Fin 0 → ℝ) (vR : Fin 1 → ℝ) :
    ¬ ForceWord.ThresholdCondition (fw r).ρL (fw r).ρR W vL vR := by
  rintro (h | h)
  · have h' : (0 : ℝ) ≤ -2 := (sum0 (fw r).ρL vL W).symm.le.trans h
    norm_num at h'
  · have h' : (if vR 0 = W then r else 0) ≤ -2 := (sum1 (fw r).ρR vR W).symm.le.trans h
    split_ifs at h' <;> linarith

theorem not_thr_dw (hr : -2 < r) (W : ℝ) (vL : Fin 1 → ℝ) (vR : Fin 1 → ℝ) :
    ¬ ForceWord.ThresholdCondition (dw [] r).ρL (dw [] r).ρR W vL vR := by
  rintro (h | h)
  · have h' : (if vL 0 = W then (0 : ℝ) else 0) ≤ -2 := (sum1 (dw [] r).ρL vL W).symm.le.trans h
    rw [ite_self] at h'; norm_num at h'
  · have h' : (if vR 0 = W then r else 0) ≤ -2 := (sum1 (dw [] r).ρR vR W).symm.le.trans h
    split_ifs at h' <;> linarith

theorem not_thr_pw (hr : -2 < r) (W : ℝ) (vL : Fin 0 → ℝ) (vR : Fin 2 → ℝ) (h1 : vR 1 ≠ W) :
    ¬ ForceWord.ThresholdCondition (pw r x).ρL (pw r x).ρR W vL vR := by
  rintro (h | h)
  · have h' : (0 : ℝ) ≤ -2 := (sum0 (pw r x).ρL vL W).symm.le.trans h
    norm_num at h'
  · have h' : (if vR 0 = W then r else 0) + (if vR 1 = W then (-4 : ℝ) else 0) ≤ -2 := (sum2 (pw r x).ρR vR W).symm.le.trans h
    rw [ite_eq_right h1] at h'
    split_ifs at h' <;> linarith

/-- If both force points are at the driver, the word `pw` is at its threshold. -/
theorem thr_pw (hr : r ≤ 2) (W : ℝ) (vL : Fin 0 → ℝ) (vR : Fin 2 → ℝ) (h0 : vR 0 = W) (h1 : vR 1 = W) :
    ForceWord.ThresholdCondition (pw r x).ρL (pw r x).ρR W vL vR := by
  right
  have h' : (if vR 0 = W then r else 0) + (if vR 1 = W then (-4 : ℝ) else 0) ≤ -2 := by
    rw [ite_eq_left h1, ite_eq_left h0]; linarith
  exact (sum2 (pw r x).ρR vR W).le.trans h'

/-! ## Drifts -/

theorem msum_nil (f : ℝ → ℝ) : msum [] f = 0 := Finset.sum_eq_zero fun i _ => i.elim0
theorem msum_one (a b : ℝ) (f : ℝ → ℝ) : msum [(a, b)] f = b * f a := by unfold msum; exact Fin.sum_univ_one _
theorem msum_two (a b c d : ℝ) (f : ℝ → ℝ) : msum [(a, b), (c, d)] f = b * f a + d * f c := by unfold msum; exact Fin.sum_univ_two _

theorem theta_fw_dw (k r : ℝ) (g : ℝ → ℝ) (s : ℝ) : thetaRaw k (fw r) (dw [] r) g s = 0 := by
  unfold thetaRaw wdrift
  rw [show (fw r).left = [] from rfl, show (fw r).right = [(0, r)] from rfl, show (dw [] r).left = [(0, 0)] from rfl,
    show (dw [] r).right = [(0, r)] from rfl, msum_nil, msum_one, msum_one, zero_mul, sub_self, zero_div]

theorem theta_fw_pw (k r x : ℝ) (g : ℝ → ℝ) (s : ℝ) : thetaRaw k (fw r) (pw r x) g s = 4 / √k * (g s - rightImg g x s)⁻¹ := by
  unfold thetaRaw wdrift
  rw [show (fw r).left = [] from rfl, show (fw r).right = [(0, r)] from rfl, show (pw r x).left = [] from rfl,
    show (pw r x).right = [(0, r), (x, -4)] from rfl, msum_nil, msum_one, msum_two]
  unfold gapInv; ring

theorem theta_dw_dw (k r x : ℝ) (g : ℝ → ℝ) (s : ℝ) : thetaRaw k (dw [] r) (dw [(x, -4)] r) g s = 4 / √k * (g s - rightImg g x s)⁻¹ := by
  unfold thetaRaw wdrift
  rw [show (dw [] r).left = [(0, 0)] from rfl, show (dw [] r).right = [(0, r)] from rfl, show (dw [(x, -4)] r).left = [(0, 0)] from rfl,
    show (dw [(x, -4)] r).right = [(0, r), (x, -4)] from rfl, msum_one, msum_one, msum_two]
  unfold gapInv; ring

/-! ## The images solve the equations of the changed words -/

section Paths

variable {a : Stage} {b : ℝ≥0 → ℝ}

/-- The path of the forward word with a mark of weight `0` on the left. -/
theorem path_dw (hk : 0 < k) (hr : -2 < r) (hW : Continuous a.W) (hW0 : a.W 0 = 0) {σ : ℝ≥0∞}
    (hp : IsSLEPathUpTo k (fw r).xL (fw r).xR (fw r).ρL (fw r).ρR a.W (imgL (fw r) a.realDriver) (imgR (fw r) a.realDriver) b σ)
    (hsR : ∀ t : ℝ≥0, (t : ℝ≥0∞) < σ → forceDefect (fun t : ℝ≥0 => a.realDriver t) (fun t : ℝ≥0 => rightImg a.realDriver 0 t) t = 0)
    (hsL : ∀ t : ℝ≥0, (t : ℝ≥0∞) < σ → forceDefect (fun t : ℝ≥0 => -a.realDriver t)
      (fun t : ℝ≥0 => rightImg (fun s => -a.realDriver s) 0 t) t = 0) :
    IsSLEPathUpTo k (dw [] r).xL (dw [] r).xR (dw [] r).ρL (dw [] r).ρR a.W (imgL (dw [] r) a.realDriver) (imgR (dw [] r) a.realDriver) b σ := by
  have h := Lib.N8_2FarPath.vpath_of_thr hk (dw_ordered r) hW hW0 hp hsR hsL fun t _ =>
    iff_of_false (not_thr_dw hr _ _ _) (not_thr_fw hr _ _ _)
  have e : btil k (fw r) (dw [] r) a.realDriver b = b := by
    funext t
    unfold btil
    simp only [theta_fw_dw, intervalIntegral.integral_zero, add_zero]
  rwa [e] at h

/-- **The path of the word with the force `-4` at `x`**, as long as the image of `x` is off the driver. -/
theorem path_pw (hk : 0 < k) (hr : -2 < r) (hx : 0 < x) (hW : Continuous a.W) (hW0 : a.W 0 = 0) {σ : ℝ≥0∞}
    (hp : IsSLEPathUpTo k (fw r).xL (fw r).xR (fw r).ρL (fw r).ρR a.W (imgL (fw r) a.realDriver) (imgR (fw r) a.realDriver) b σ)
    (hsR : ∀ t : ℝ≥0, (t : ℝ≥0∞) < σ → forceDefect (fun t : ℝ≥0 => a.realDriver t) (fun t : ℝ≥0 => rightImg a.realDriver 0 t) t = 0)
    (hsL : ∀ t : ℝ≥0, (t : ℝ≥0∞) < σ → forceDefect (fun t : ℝ≥0 => -a.realDriver t)
      (fun t : ℝ≥0 => rightImg (fun s => -a.realDriver s) 0 t) t = 0)
    (hσ : ∀ t : ℝ≥0, (t : ℝ≥0∞) < σ → rightImg a.realDriver x t ≠ a.realDriver t) :
    IsSLEPathUpTo k (pw r x).xL (pw r x).xR (pw r x).ρL (pw r x).ρR a.W (imgL (pw r x) a.realDriver) (imgR (pw r x) a.realDriver)
      (btil k (fw r) (pw r x) a.realDriver b) σ :=
  Lib.N8_2FarPath.vpath_of_thr hk (pw_ordered r hx) hW hW0 hp hsR hsL fun t ht =>
    iff_of_false (not_thr_pw hr _ _ _ (hσ t ht)) (not_thr_fw hr _ _ _)

/-- The word seen from the driver at a time at which the image of `x` is off the driver. -/
theorem good_pw (hr : -2 < r) (hx : 0 < x) (hg : Continuous g) {T : ℝ≥0} (hT : rightImg g x T ≠ g T) :
    Assembly2.GoodWord (pw r x).ρL (pw r x).ρR
      ((fun i => imgL (pw r x) g i T - g T), (fun j => imgR (pw r x) g j T - g T)) := by
  have hm : ∀ {y z : ℝ}, y ≤ z → rightImg g y T - g T ≤ rightImg g z T - g T := fun h =>
    sub_le_sub_right (rightImg_mono_index hg T.coe_nonneg h) _
  refine ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i j h => hm ((pw_ordered r hx).2.2.1 h), fun j => ?_⟩, ?_⟩
  · exact sub_nonneg.2 (le_rightImg hg _ T.coe_nonneg)
  · exact not_thr_pw hr 0 _ _ (sub_ne_zero.2 hT)

end Paths

/-! ## The density of the library is the martingale -/

open IGBlueprint.Lib.N7_2Algebra IGBlueprint.Lib.N7_2Pocket IGBlueprint.Lib.N7_2LoewnerLim

/-- The profile with one wall on the right. -/
def pr (r : ℝ) : Profile := oneWall .right ⟨r, []⟩ 0

def wa (r : ℝ) : Side → Wall := fun _ => ⟨r, []⟩
def wb (r x : ℝ) : Side → Wall := fun _ => ⟨r, [(x, -4)]⟩

theorem pr_left (r : ℝ) : ¬ (pr r).required .left := by simp [pr, oneWall, Profile.required]
theorem pr_right (r : ℝ) : (pr r).required .right := by simp [pr, oneWall, Profile.required]

theorem word_wa (r : ℝ) : wallWord (pr r) (wa r) = dw [] r := by
  unfold wallWord
  rw [ite_eq_right (pr_left r), ite_eq_left (pr_right r)]
  simp [pr, oneWall, wa, dw, Wall.marks]

theorem word_wb (r x : ℝ) : wallWord (pr r) (wb r x) = dw [(x, -4)] r := by
  unfold wallWord
  rw [ite_eq_right (pr_left r), ite_eq_left (pr_right r)]
  simp [pr, oneWall, wb, dw, Wall.marks, Side.sign]

theorem val_wa (k r : ℝ) (g : ℝ → ℝ) (t : ℝ) : martVal (pr r) k (wa r) g t = 1 := by
  unfold martVal
  rw [ite_eq_right (pr_left r), ite_eq_left (pr_right r), ite_eq_right fun h => pr_left r h.1]
  have e1 : ∀ F : (wa r .right).Idx → ℝ, ∏ i, F i = 1 := fun F => Finset.prod_eq_one fun i _ => (show Fin 0 from i).elim0
  unfold shoreMart
  simp only [e1, mul_one]

theorem val_wb (hk : 0 < k) (r x : ℝ) (g : ℝ → ℝ) (t : ℝ) : martVal (pr r) k (wb r x) g t =
    dflow g x t * |g t - rightImg g x t| ^ (-(4 / k)) * |rightImg g x t - rightImg g 0 t| ^ (-(2 * r / k)) := by
  unfold martVal
  rw [ite_eq_right (pr_left r), ite_eq_left (pr_right r), ite_eq_right fun h => pr_left r h.1]
  have ho : openWeight (pr r) (wb r x) .left = 0 := by
    unfold openWeight; rw [ite_eq_right (pr_left r)]; rfl
  have hh : hExponent k (-4) = 1 := by unfold hExponent; field_simp; ring
  unfold shoreMart
  rw [ho]
  have e1 : ∀ F : (wb r x .right).Idx → ℝ, ∏ i, F i = F ⟨0, Nat.one_pos⟩ := fun F => Fin.prod_univ_one F
  have e2 : (wb r x .right).pos ⟨0, Nat.one_pos⟩ = x := rfl
  have e3 : (wb r x .right).diff ⟨0, Nat.one_pos⟩ = -4 := rfl
  have e5 : (wb r x .right).bottom = r := rfl
  simp only [e1, e2, e3, e5, hh, lt_irrefl, ite_false, Side.sign, one_mul, mul_one, mul_zero, zero_div, Real.rpow_zero, Real.rpow_one,
    sImg, sDflow]
  have e4 : -4 * r / (2 * k) = -(2 * r / k) := by field_simp; ring
  rw [e4, neg_div]
  ring

theorem ratio_eq (hk : 0 < k) {w : Dr} (h0 : w 0 = 0) (hx : 0 < x) (t : ℝ≥0) :
    martRatio (pr r) k (wa r) (wb r x) (rl w) t = mart k r x w t / x ^ (-(4 / k) - 2 * r / k) := by
  have e : ∀ s : ℝ≥0, martVal (pr r) k (wb r x) (rl w) s = mart k r x w s := fun s => by
    rw [val_wb hk, mart, im_apply, gp_apply, im_apply, im_apply, abs_sub_comm, abs_of_nonneg, abs_of_nonneg, rl_coe]
    · exact sub_nonneg.2 (rightImg_mono_index (continuous_rl w) s.coe_nonneg hx.le)
    · exact sub_nonneg.2 (le_rightImg (continuous_rl w) x s.coe_nonneg)
  have e0 : mart k r x w 0 = x ^ (-(4 / k) - 2 * r / k) := by
    rw [mart, gp_zero h0 hx.le, im_zero h0 hx.le, h0, sub_zero, NNReal.coe_zero, dflow_zero, one_mul, ← Real.rpow_add hx, sub_eq_add_neg]
  have h1 := e 0
  rw [NNReal.coe_zero, e0] at h1
  unfold martRatio
  rw [val_wa, val_wa, div_one, div_one, e, h1]

end MoT.S15A22
