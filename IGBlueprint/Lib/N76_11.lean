import IGBlueprint.Geometry
import QuantumZipper.Proofs.Complex.KernelBasic
import Mathlib.Analysis.Calculus.Deriv.Star

noncomputable section

open Set Metric Filter Topology
open scoped ComplexConjugate Real

/-! Helpers for node 76.11: the straight slit map and its moved copies. -/

namespace IGBlueprint.Lib.N76

/-! ### Principal square root and the Cayley map -/

/-- The principal square root. -/
def csq (z : ℂ) : ℂ := z ^ (2⁻¹ : ℂ)

theorem csq_sq (z : ℂ) : csq z ^ 2 = z := by
  have := Complex.cpow_nat_inv_pow z (n := 2) two_ne_zero
  simpa [csq] using this

theorem csq_zero : csq 0 = 0 := by
  simp [csq]

theorem csq_eq_exp {z : ℂ} (hz : z ≠ 0) : csq z = Complex.exp (Complex.log z * 2⁻¹) :=
  Complex.cpow_def_of_ne_zero hz _

theorem im_log_half (z : ℂ) : (Complex.log z * 2⁻¹).im = Complex.arg z / 2 := by
  simp [Complex.log_im]
  ring

theorem csq_re_nonneg (z : ℂ) : 0 ≤ (csq z).re := by
  by_cases hz : z = 0
  · simp [hz, csq_zero]
  rw [csq_eq_exp hz, Complex.exp_re, im_log_half]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
  · linarith [Complex.neg_pi_lt_arg z]
  · linarith [Complex.arg_le_pi z]

theorem csq_re_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) : 0 < (csq z).re := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  rw [csq_eq_exp hz0, Complex.exp_re, im_log_half]
  have h1 := Complex.neg_pi_lt_arg z
  have h2 : Complex.arg z ≠ π := (Complex.mem_slitPlane_iff_arg.mp hz).1
  have h3 : Complex.arg z < π := lt_of_le_of_ne (Complex.arg_le_pi z) h2
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

theorem csq_mul_re_nonneg {a b : ℂ} (ha : 0 ≤ a.re) (hb : 0 ≤ b.re) :
    0 ≤ (csq a * csq b).re := by
  by_cases ha0 : a = 0
  · simp [ha0, csq_zero]
  by_cases hb0 : b = 0
  · simp [hb0, csq_zero]
  rw [csq_eq_exp ha0, csq_eq_exp hb0, ← Complex.exp_add, Complex.exp_re, Complex.add_im,
    im_log_half, im_log_half]
  have h1 := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr ha)
  have h2 := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hb)
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩) <;> linarith

theorem csq_mul_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    0 < (csq a * csq b).re := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  rw [csq_eq_exp ha0, csq_eq_exp hb0, ← Complex.exp_add, Complex.exp_re, Complex.add_im,
    im_log_half, im_log_half]
  have h1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha))
  have h2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb))
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) <;> linarith

/-- Two square roots with nonnegative and positive real parts agree. -/
theorem eq_of_sq_eq {x y : ℂ} (h : x ^ 2 = y ^ 2) (hx : 0 ≤ x.re) (hy : 0 < y.re) : x = y := by
  have h1 : (x - y) * (x + y) = 0 := by ring_nf; rw [h]; ring
  have h2 : x + y ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right h2)

/-- The Cayley map exchanging the unit disk and the right half-plane. -/
def cay (z : ℂ) : ℂ := (1 - z) / (1 + z)

theorem cay_ne_neg_one (z : ℂ) : cay z ≠ -1 := by
  intro h
  unfold cay at h
  by_cases hz : 1 + z = 0
  · rw [hz, div_zero] at h; norm_num at h
  · rw [div_eq_iff hz] at h
    have := congrArg Complex.re h
    simp at this
    linarith

theorem cay_cay {z : ℂ} (hz : z ≠ -1) : cay (cay z) = z := by
  have hz' : 1 + z ≠ 0 := fun h => hz (by linear_combination h)
  unfold cay
  field_simp
  ring

theorem cay_zero : cay 0 = 1 := by simp [cay]

theorem cay_one : cay 1 = 0 := by simp [cay]

theorem normSq_sub_normSq (ζ : ℂ) :
    Complex.normSq (1 - ζ) - Complex.normSq (1 + ζ) = -4 * ζ.re := by
  simp [Complex.normSq_apply]
  ring

/-- `‖cay ζ‖ ≤ 1` exactly on the closed right half-plane. -/
theorem norm_cay_le_one_iff {ζ : ℂ} (hζ : ζ ≠ -1) : ‖cay ζ‖ ≤ 1 ↔ 0 ≤ ζ.re := by
  have h1 : (1 : ℂ) + ζ ≠ 0 := fun h => hζ (by linear_combination h)
  have hpos : 0 < ‖(1 : ℂ) + ζ‖ := norm_pos_iff.mpr h1
  unfold cay
  rw [norm_div, div_le_one hpos]
  have e := normSq_sub_normSq ζ
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at e
  constructor
  · intro h
    have : ‖(1 : ℂ) - ζ‖ ^ 2 ≤ ‖(1 : ℂ) + ζ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    linarith
  · intro h
    have : ‖(1 : ℂ) - ζ‖ ^ 2 ≤ ‖(1 : ℂ) + ζ‖ ^ 2 := by linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

theorem norm_cay_lt_one_iff {ζ : ℂ} (hζ : ζ ≠ -1) : ‖cay ζ‖ < 1 ↔ 0 < ζ.re := by
  have h1 : (1 : ℂ) + ζ ≠ 0 := fun h => hζ (by linear_combination h)
  have hpos : 0 < ‖(1 : ℂ) + ζ‖ := norm_pos_iff.mpr h1
  unfold cay
  rw [norm_div, div_lt_one hpos]
  have e := normSq_sub_normSq ζ
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at e
  constructor
  · intro h
    have : ‖(1 : ℂ) - ζ‖ ^ 2 < ‖(1 : ℂ) + ζ‖ ^ 2 :=
      pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
    linarith
  · intro h
    have : ‖(1 : ℂ) - ζ‖ ^ 2 < ‖(1 : ℂ) + ζ‖ ^ 2 := by linarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

theorem re_cay_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (cay w).re := by
  have hw1 : w ≠ -1 := by rintro rfl; norm_num at hw
  rw [← norm_cay_lt_one_iff (cay_ne_neg_one w), cay_cay hw1]; exact hw

theorem re_cay_nonneg {w : ℂ} (hw : ‖w‖ ≤ 1) (hw1 : w ≠ -1) : 0 ≤ (cay w).re := by
  rw [← norm_cay_le_one_iff (cay_ne_neg_one w), cay_cay hw1]; exact hw

theorem cay_ofReal (x : ℝ) : cay (x : ℂ) = (((1 - x) / (1 + x) : ℝ) : ℂ) := by
  unfold cay; push_cast; rfl

/-! ### Constants of the straight slit `[d,1]` -/

/-- `b = (1+d)^2/(4d)`. -/
def bb (d : ℝ) : ℝ := (1+d)^2/(4*d)
def δ (d : ℝ) : ℝ := (1-d)/(1+d)
def γ (d : ℝ) : ℝ := Real.sqrt (bb d - 1)
def sb (d : ℝ) : ℝ := Real.sqrt (bb d)

section Consts
variable {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
include hd0 hd1

theorem bb_gt_one : 1 < bb d := by
  unfold bb
  rw [lt_div_iff₀ (by linarith)]
  nlinarith [sq_pos_of_pos (show 0 < 1 - d by linarith)]

theorem δ_pos : 0 < δ d := by unfold δ; exact div_pos (by linarith) (by linarith)

theorem δ_lt_one : δ d < 1 := by
  unfold δ; rw [div_lt_one (by linarith)]; linarith

theorem bb_δ_sq : bb d * δ d ^ 2 = bb d - 1 := by
  unfold bb δ
  field_simp
  ring

theorem γ_sq : γ d ^ 2 = bb d - 1 := by
  unfold γ; rw [Real.sq_sqrt]; linarith [bb_gt_one hd0 hd1]

theorem γ_pos : 0 < γ d := by
  unfold γ; exact Real.sqrt_pos.mpr (by linarith [bb_gt_one hd0 hd1])

theorem sb_pos : 0 < sb d := by
  unfold sb; exact Real.sqrt_pos.mpr (by linarith [bb_gt_one hd0 hd1])

theorem sb_sq : sb d ^ 2 = bb d := by
  unfold sb; rw [Real.sq_sqrt]; linarith [bb_gt_one hd0 hd1]

theorem sb_mul_δ : sb d * δ d = γ d := by
  have h1 : (sb d * δ d) ^ 2 = γ d ^ 2 := by
    rw [mul_pow, sb_sq hd0 hd1, bb_δ_sq hd0 hd1, γ_sq hd0 hd1]
  have h2 : 0 ≤ sb d * δ d := mul_nonneg (sb_pos hd0 hd1).le (δ_pos hd0 hd1).le
  exact (pow_left_inj₀ h2 (γ_pos hd0 hd1).le two_ne_zero).mp h1

theorem cay_d : cay (d : ℂ) = (δ d : ℂ) := by
  rw [cay_ofReal]; rfl

theorem cay_δ : cay (δ d : ℂ) = (d : ℂ) := by
  rw [← cay_d hd0 hd1, cay_cay]
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

end Consts

/-! ### The explicit slit maps -/

/-- The square root `√(ζ²+γ²)` continuous on the closed right half-plane. -/
def S (g : ℝ) (ζ : ℂ) : ℂ := csq (ζ - g * Complex.I) * csq (ζ + g * Complex.I)

theorem S_sq (g : ℝ) (ζ : ℂ) : S g ζ ^ 2 = ζ ^ 2 + (g : ℂ) ^ 2 := by
  unfold S
  rw [mul_pow, csq_sq, csq_sq]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem S_re_nonneg (g : ℝ) {ζ : ℂ} (hζ : 0 ≤ ζ.re) : 0 ≤ (S g ζ).re :=
  csq_mul_re_nonneg (by simpa using hζ) (by simpa using hζ)

theorem S_re_pos (g : ℝ) {ζ : ℂ} (hζ : 0 < ζ.re) : 0 < (S g ζ).re :=
  csq_mul_re_pos (by simpa using hζ) (by simpa using hζ)

/-- The disk map onto the slit domain `D \ [d,1]`. -/
def Fx (d : ℝ) (w : ℂ) : ℂ :=
  if w = -1 then -1 else cay (S (γ d) (cay w) / (sb d : ℂ))

/-- Its inverse, from the slit domain onto the disk. -/
def Gx (d : ℝ) (z : ℂ) : ℂ := cay ((sb d : ℂ) * csq (cay z ^ 2 - (δ d : ℂ) ^ 2))

/-- The straight slit. -/
def slit0 (d : ℝ) : Set ℂ := Complex.ofReal '' Icc d 1


theorem csq_contAt {z : ℂ} (hz : 0 ≤ z.re) : ContinuousAt csq z :=
  Complex.continuousAt_cpow_const_of_re_pos (Or.inl hz) (by norm_num)

theorem csq_diffAt {z : ℂ} (hz : z ∈ Complex.slitPlane) : DifferentiableAt ℂ csq z :=
  differentiableAt_id.cpow_const hz

theorem S_contAt (g : ℝ) {ζ : ℂ} (hζ : 0 ≤ ζ.re) : ContinuousAt (S g) ζ := by
  unfold S
  refine ContinuousAt.mul ?_ ?_
  · exact (csq_contAt (by simpa using hζ)).comp (by fun_prop)
  · exact (csq_contAt (by simpa using hζ)).comp (by fun_prop)

theorem S_diffAt (g : ℝ) {ζ : ℂ} (hζ : 0 < ζ.re) : DifferentiableAt ℂ (S g) ζ := by
  unfold S
  refine DifferentiableAt.mul ?_ ?_
  · exact (csq_diffAt (Or.inl (by simpa using hζ))).comp ζ (by fun_prop)
  · exact (csq_diffAt (Or.inl (by simpa using hζ))).comp ζ (by fun_prop)

theorem cay_contAt {z : ℂ} (hz : z ≠ -1) : ContinuousAt cay z := by
  have : (1 : ℂ) + z ≠ 0 := fun h => hz (by linear_combination h)
  unfold cay
  exact ContinuousAt.div (by fun_prop) (by fun_prop) this

theorem cay_diffAt {z : ℂ} (hz : z ≠ -1) : DifferentiableAt ℂ cay z := by
  have : (1 : ℂ) + z ≠ 0 := fun h => hz (by linear_combination h)
  unfold cay
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) this

theorem ne_neg_one_of_re_nonneg {T : ℂ} (hT : 0 ≤ T.re) : T ≠ -1 := by
  rintro rfl; norm_num at hT

section Maps
variable {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
include hd0 hd1

theorem Fx_of_ne {w : ℂ} (hw : w ≠ -1) :
    Fx d w = cay (S (γ d) (cay w) / (sb d : ℂ)) := by
  rw [Fx, if_neg hw]

theorem re_div_sb (z : ℂ) : (z / (sb d : ℂ)).re = z.re / sb d := by
  rw [Complex.div_ofReal_re]

/-- Real points `(1-t)/(1+t)` with `0 ≤ t ≤ δ` lie on the slit. -/
theorem cay_real_mem_slit {t : ℝ} (ht0 : 0 ≤ t) (htδ : t ≤ δ d) :
    cay (t : ℂ) ∈ slit0 d := by
  rw [cay_ofReal]
  refine ⟨(1 - t) / (1 + t), ⟨?_, ?_⟩, rfl⟩
  · rw [le_div_iff₀ (by linarith)]
    have : t * (1 + d) ≤ 1 - d := by
      have := htδ; unfold δ at this; rwa [le_div_iff₀ (by linarith)] at this
    nlinarith
  · rw [div_le_one (by linarith)]; linarith

theorem Fx_mem {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : Fx d w ∈ ball (0 : ℂ) 1 \ slit0 d := by
  have hw' := mem_ball_zero_iff.mp hw
  have hw1 : w ≠ -1 := by rintro rfl; norm_num at hw'
  rw [Fx_of_ne hd0 hd1 hw1]
  set ζ := cay w with hζdef
  have hζ : 0 < ζ.re := re_cay_pos hw'
  set T := S (γ d) ζ / (sb d : ℂ) with hTdef
  have hS := S_re_pos (γ d) hζ
  have hsb := sb_pos hd0 hd1
  have hT : 0 < T.re := by rw [hTdef, re_div_sb hd0 hd1]; exact div_pos hS hsb
  refine ⟨mem_ball_zero_iff.mpr ((norm_cay_lt_one_iff (ne_neg_one_of_re_nonneg hT.le)).mpr hT), ?_⟩
  rintro ⟨x, ⟨hx1, hx2⟩, hxe⟩
  have hTx : T = cay (x : ℂ) := by
    rw [hxe, cay_cay (ne_neg_one_of_re_nonneg hT.le)]
  rw [cay_ofReal] at hTx
  set t := (1 - x) / (1 + x) with htdef
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have htδ : t ≤ δ d := by
    unfold δ
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hSval : S (γ d) ζ = ((sb d * t : ℝ) : ℂ) := by
    have : S (γ d) ζ = T * (sb d : ℂ) := by
      rw [hTdef, div_mul_cancel₀]
      exact_mod_cast hsb.ne'
    rw [this, hTx]; push_cast; ring
  have hsq := S_sq (γ d) ζ
  rw [hSval] at hsq
  have hre := congrArg Complex.re hsq
  have him := congrArg Complex.im hsq
  simp [pow_two] at hre him
  have hγ := sb_mul_δ hd0 hd1
  have hst : sb d * t ≤ γ d := by rw [← hγ]; exact mul_le_mul_of_nonneg_left htδ hsb.le
  have hst0 : 0 ≤ sb d * t := mul_nonneg hsb.le ht0
  have him0 : ζ.im = 0 := by
    rcases mul_eq_zero.mp (show ζ.re * ζ.im = 0 by linarith) with h | h
    · linarith
    · exact h
  rw [him0] at hre
  nlinarith [γ_pos hd0 hd1]

theorem Fx_norm_le {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖Fx d w‖ ≤ 1 := by
  by_cases hw1 : w = -1
  · simp [Fx, hw1]
  rw [Fx_of_ne hd0 hd1 hw1]
  have hζ := re_cay_nonneg hw hw1
  have hT : 0 ≤ (S (γ d) (cay w) / (sb d : ℂ)).re := by
    rw [re_div_sb hd0 hd1]; exact div_nonneg (S_re_nonneg _ hζ) (sb_pos hd0 hd1).le
  exact (norm_cay_le_one_iff (ne_neg_one_of_re_nonneg hT)).mpr hT

theorem Fx_circle {w : ℂ} (hw : ‖w‖ = 1) : Fx d w ∉ ball (0 : ℂ) 1 \ slit0 d := by
  by_cases hw1 : w = -1
  · simp [Fx, hw1]
  rw [Fx_of_ne hd0 hd1 hw1]
  set ζ := cay w with hζdef
  have hζ0 : 0 ≤ ζ.re := re_cay_nonneg hw.le hw1
  have hζ1 : ¬ 0 < ζ.re := by
    intro h
    have := re_cay_pos (show ‖cay ζ‖ < 1 by
      rw [norm_cay_lt_one_iff (cay_ne_neg_one w)]; exact h)
    have h2 : ‖cay ζ‖ < 1 := (norm_cay_lt_one_iff (cay_ne_neg_one w)).mpr h
    rw [hζdef, cay_cay hw1, hw] at h2
    exact lt_irrefl _ h2
  have hζre : ζ.re = 0 := le_antisymm (not_lt.mp hζ1) hζ0
  set T := S (γ d) ζ / (sb d : ℂ) with hTdef
  have hsb := sb_pos hd0 hd1
  have hSnn := S_re_nonneg (γ d) hζ0
  have hT0 : 0 ≤ T.re := by rw [hTdef, re_div_sb hd0 hd1]; exact div_nonneg hSnn hsb.le
  rintro ⟨hball, hslit⟩
  have hTpos : 0 < T.re := (norm_cay_lt_one_iff (ne_neg_one_of_re_nonneg hT0)).mp
    (mem_ball_zero_iff.mp hball)
  have hSpos : 0 < (S (γ d) ζ).re := by
    rw [hTdef, re_div_sb hd0 hd1] at hTpos
    exact (div_pos_iff_of_pos_right hsb).mp hTpos
  have hsq := S_sq (γ d) ζ
  have him := congrArg Complex.im hsq
  have hre := congrArg Complex.re hsq
  simp [pow_two, hζre] at him hre
  have hSim : (S (γ d) ζ).im = 0 := by
    rcases mul_eq_zero.mp (show (S (γ d) ζ).re * (S (γ d) ζ).im = 0 by linarith) with h | h
    · linarith
    · exact h
  set s := (S (γ d) ζ).re
  have hTval : T = ((s / sb d : ℝ) : ℂ) := by
    rw [hTdef]
    have : S (γ d) ζ = (s : ℂ) := Complex.ext (by simp [s]) (by simp [hSim])
    rw [this]; push_cast; ring
  have hsγ : s ≤ γ d := by
    have h1 : s ^ 2 ≤ γ d ^ 2 := by rw [hSim] at hre; nlinarith
    exact (pow_le_pow_iff_left₀ hSpos.le (γ_pos hd0 hd1).le two_ne_zero).mp h1
  apply hslit
  rw [hTval]
  apply cay_real_mem_slit hd0 hd1 (div_nonneg hSpos.le hsb.le)
  have hsd := sb_mul_δ hd0 hd1
  rw [div_le_iff₀ hsb]
  linarith

end Maps


section Maps2
variable {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
include hd0 hd1

theorem sbC_ne : (sb d : ℂ) ≠ 0 := by exact_mod_cast (sb_pos hd0 hd1).ne'

theorem sbC_sq : (sb d : ℂ) ^ 2 = (bb d : ℂ) := by exact_mod_cast sb_sq hd0 hd1

theorem γC_sq : (γ d : ℂ) ^ 2 = (bb d : ℂ) - 1 := by
  have := γ_sq hd0 hd1
  exact_mod_cast this

theorem δC : (δ d : ℂ) = (γ d : ℂ) / (sb d : ℂ) := by
  rw [eq_div_iff (sbC_ne hd0 hd1)]
  have := sb_mul_δ hd0 hd1
  exact_mod_cast (by linarith : δ d * sb d = γ d)

theorem formula_contAt {w : ℂ} (hw : ‖w‖ ≤ 1) (hw1 : w ≠ -1) :
    ContinuousAt (fun w => cay (S (γ d) (cay w) / (sb d : ℂ))) w := by
  have hζ := re_cay_nonneg hw hw1
  have hT : 0 ≤ (S (γ d) (cay w) / (sb d : ℂ)).re := by
    rw [re_div_sb hd0 hd1]; exact div_nonneg (S_re_nonneg _ hζ) (sb_pos hd0 hd1).le
  have h1 : ContinuousAt (fun w => S (γ d) (cay w) / (sb d : ℂ)) w :=
    ((S_contAt _ hζ).comp (cay_contAt hw1)).div_const _
  exact ContinuousAt.comp (g := cay) (cay_contAt (ne_neg_one_of_re_nonneg hT)) h1

theorem Fx_eventually {w : ℂ} (hw1 : w ≠ -1) :
    Fx d =ᶠ[𝓝 w] fun w => cay (S (γ d) (cay w) / (sb d : ℂ)) := by
  filter_upwards [isOpen_ne.mem_nhds hw1] with x hx
  exact Fx_of_ne hd0 hd1 hx

theorem Fx_near (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ w : ℂ, ‖w‖ ≤ 1 → ‖w + 1‖ < η → ‖Fx d w + 1‖ < ε := by
  set M := 2 / ε + 1 with hM
  have hM1 : 1 < M := by have : 0 < 2 / ε := by positivity
                         linarith
  set K := bb d * M ^ 2 + γ d ^ 2 with hK
  have hb := bb_gt_one hd0 hd1
  have hK0 : 0 ≤ K := by positivity
  refine ⟨1 / (K + 1), by positivity, fun w hw hwη => ?_⟩
  by_cases hw1 : w = -1
  · simp [Fx, hw1, hε]
  rw [Fx_of_ne hd0 hd1 hw1]
  have hw1' : (1 : ℂ) + w ≠ 0 := fun h => hw1 (by linear_combination h)
  set x := ‖(1 : ℂ) + w‖ with hx
  have hxpos : 0 < x := norm_pos_iff.mpr hw1'
  have hxη : x < 1 / (K + 1) := by rw [hx, add_comm]; exact hwη
  have hx1 : x ≤ 1 := by
    have : 1 / (K + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hinvx : K + 1 < 1 / x := by
    rw [lt_div_iff₀ hxpos]
    rw [lt_div_iff₀ (by linarith)] at hxη
    linarith
  set ζ := cay w with hζdef
  have h2 : 2 - x ≤ ‖(1 : ℂ) - w‖ := by
    have : ‖((1 : ℂ) - w) + (1 + w)‖ ≤ ‖(1 : ℂ) - w‖ + ‖(1 : ℂ) + w‖ := norm_add_le _ _
    have e : ((1 : ℂ) - w) + (1 + w) = 2 := by ring
    rw [e] at this
    simp at this
    linarith
  have hζn : 1 / x ≤ ‖ζ‖ := by
    rw [hζdef, cay, norm_div, ← hx]
    rw [div_le_div_iff_of_pos_right hxpos]
    linarith
  have hζK : K < ‖ζ‖ ^ 2 := by
    have : (K + 1) ^ 2 ≥ K + 1 := by nlinarith
    have h3 : K + 1 < ‖ζ‖ := lt_of_lt_of_le hinvx hζn
    nlinarith
  have hγn : ‖((γ d : ℂ)) ^ 2‖ = γ d ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hSn : bb d * M ^ 2 < ‖S (γ d) ζ‖ ^ 2 := by
    have e : ‖S (γ d) ζ‖ ^ 2 = ‖ζ ^ 2 + (γ d : ℂ) ^ 2‖ := by rw [← norm_pow, S_sq]
    have t1 : ‖ζ ^ 2‖ - ‖((γ d : ℂ)) ^ 2‖ ≤ ‖ζ ^ 2 + (γ d : ℂ) ^ 2‖ := by
      have h' := norm_add_le (ζ ^ 2 + (γ d : ℂ) ^ 2) (-((γ d : ℂ) ^ 2))
      rw [add_neg_cancel_right, norm_neg] at h'
      linarith
    rw [norm_pow, hγn] at t1
    rw [e]
    linarith
  set T := S (γ d) ζ / (sb d : ℂ) with hTdef
  have hsb := sb_pos hd0 hd1
  have hTn : M < ‖T‖ := by
    have e : ‖T‖ ^ 2 = ‖S (γ d) ζ‖ ^ 2 / bb d := by
      rw [hTdef, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsb, div_pow,
        sb_sq hd0 hd1]
    have : M ^ 2 < ‖T‖ ^ 2 := by
      rw [e, lt_div_iff₀ (by linarith)]; linarith
    exact (pow_lt_pow_iff_left₀ (by linarith) (norm_nonneg _) two_ne_zero).mp this
  have hT1 : (1 : ℂ) + T ≠ 0 := by
    intro h
    have : T = -1 := by linear_combination h
    rw [this] at hTn; simp at hTn; linarith
  have hcay : cay T + 1 = 2 / (1 + T) := by
    unfold cay; field_simp; ring
  rw [hcay, norm_div]
  have hnT : ‖T‖ - 1 ≤ ‖(1 : ℂ) + T‖ := by
    have := norm_sub_norm_le T (-1)
    simp at this
    rw [add_comm]; linarith
  have hpos : 0 < ‖(1 : ℂ) + T‖ := norm_pos_iff.mpr hT1
  rw [div_lt_iff₀ hpos]
  have : (2 : ℝ) / ε * ε = 2 := by field_simp
  have h22 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h22]
  nlinarith

theorem Fx_contOn : ContinuousOn (Fx d) (closedBall (0 : ℂ) 1) := by
  intro w hw
  have hw' := mem_closedBall_zero_iff.mp hw
  by_cases hw1 : w = -1
  · subst hw1
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨η, hη, h⟩ := Fx_near hd0 hd1 ε hε
    refine ⟨η, hη, fun x hx hxd => ?_⟩
    have hFm : Fx d (-1) = -1 := by simp [Fx]
    rw [hFm, dist_eq_norm, sub_neg_eq_add]
    rw [dist_eq_norm, sub_neg_eq_add] at hxd
    exact h x (mem_closedBall_zero_iff.mp hx) hxd
  · exact ((formula_contAt hd0 hd1 hw' hw1).congr (Fx_eventually hd0 hd1 hw1).symm).continuousWithinAt

theorem Fx_diffAt {w : ℂ} (hw : ‖w‖ < 1) : DifferentiableAt ℂ (Fx d) w := by
  have hw1 : w ≠ -1 := by rintro rfl; norm_num at hw
  have hζ := re_cay_pos hw
  have hT : 0 < (S (γ d) (cay w) / (sb d : ℂ)).re := by
    rw [re_div_sb hd0 hd1]; exact div_pos (S_re_pos _ hζ) (sb_pos hd0 hd1)
  have h1 : DifferentiableAt ℂ (fun w => S (γ d) (cay w) / (sb d : ℂ)) w :=
    ((S_diffAt _ hζ).comp w (cay_diffAt hw1)).div_const _
  have h2 : DifferentiableAt ℂ (fun w => cay (S (γ d) (cay w) / (sb d : ℂ))) w :=
    DifferentiableAt.comp (g := cay) w (cay_diffAt (ne_neg_one_of_re_nonneg hT.le)) h1
  exact h2.congr_of_eventuallyEq (Fx_eventually hd0 hd1 hw1)

theorem Fx_diffOn : DifferentiableOn ℂ (Fx d) (ball (0 : ℂ) 1) := fun w hw =>
  (Fx_diffAt hd0 hd1 (mem_ball_zero_iff.mp hw)).differentiableWithinAt

theorem inner_slit {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ slit0 d) :
    cay z ^ 2 - (δ d : ℂ) ^ 2 ∈ Complex.slitPlane := by
  have hz' := mem_ball_zero_iff.mp hz.1
  have hz1 : z ≠ -1 := by rintro rfl; norm_num at hz'
  set ζ := cay z with hζdef
  have hζ : 0 < ζ.re := re_cay_pos hz'
  show 0 < (ζ ^ 2 - (δ d : ℂ) ^ 2).re ∨ (ζ ^ 2 - (δ d : ℂ) ^ 2).im ≠ 0
  by_cases him : ζ.im = 0
  · left
    simp [pow_two, him]
    by_contra hle
    push_neg at hle
    have hδ := δ_pos hd0 hd1
    have hr : ζ.re ≤ δ d := by nlinarith
    apply hz.2
    have : ζ = (ζ.re : ℂ) := Complex.ext (by simp) (by simp [him])
    have hzc : z = cay (ζ.re : ℂ) := by rw [← this, hζdef, cay_cay hz1]
    rw [hzc]
    exact cay_real_mem_slit hd0 hd1 hζ.le hr
  · right
    simp [pow_two]
    intro h
    have : ζ.re * ζ.im = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · exact him h'

theorem X_re_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ slit0 d) :
    0 < ((sb d : ℂ) * csq (cay z ^ 2 - (δ d : ℂ) ^ 2)).re := by
  rw [Complex.re_ofReal_mul]
  exact mul_pos (sb_pos hd0 hd1) (csq_re_pos (inner_slit hd0 hd1 hz))

theorem Gx_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ slit0 d) : Gx d z ∈ ball (0 : ℂ) 1 := by
  have h := X_re_pos hd0 hd1 hz
  exact mem_ball_zero_iff.mpr ((norm_cay_lt_one_iff (ne_neg_one_of_re_nonneg h.le)).mpr h)

theorem Gx_diffAt {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ slit0 d) : DifferentiableAt ℂ (Gx d) z := by
  have hz' := mem_ball_zero_iff.mp hz.1
  have hz1 : z ≠ -1 := by rintro rfl; norm_num at hz'
  have h := X_re_pos hd0 hd1 hz
  have h1 : DifferentiableAt ℂ (fun z => cay z ^ 2 - (δ d : ℂ) ^ 2) z :=
    ((cay_diffAt hz1).pow 2).sub_const _
  have h2 : DifferentiableAt ℂ (fun z => (sb d : ℂ) * csq (cay z ^ 2 - (δ d : ℂ) ^ 2)) z :=
    ((csq_diffAt (inner_slit hd0 hd1 hz)).comp z h1).const_mul _
  exact DifferentiableAt.comp (g := cay) z (cay_diffAt (ne_neg_one_of_re_nonneg h.le)) h2

theorem Gx_diffOn : DifferentiableOn ℂ (Gx d) (ball (0 : ℂ) 1 \ slit0 d) := fun z hz =>
  (Gx_diffAt hd0 hd1 hz).differentiableWithinAt

theorem Gx_Fx {w : ℂ} (hw : ‖w‖ < 1) : Gx d (Fx d w) = w := by
  have hw1 : w ≠ -1 := by rintro rfl; norm_num at hw
  rw [Fx_of_ne hd0 hd1 hw1]
  set ζ := cay w with hζdef
  have hζ : 0 < ζ.re := re_cay_pos hw
  set T := S (γ d) ζ / (sb d : ℂ) with hTdef
  have hT : 0 < T.re := by
    rw [hTdef, re_div_sb hd0 hd1]; exact div_pos (S_re_pos _ hζ) (sb_pos hd0 hd1)
  unfold Gx
  rw [cay_cay (ne_neg_one_of_re_nonneg hT.le)]
  have hne := sbC_ne hd0 hd1
  have key : T ^ 2 - (δ d : ℂ) ^ 2 = (ζ / (sb d : ℂ)) ^ 2 := by
    rw [hTdef, δC hd0 hd1, div_pow, div_pow, div_pow, S_sq]
    field_simp
    ring
  have hre : 0 < (ζ / (sb d : ℂ)).re := by
    rw [re_div_sb hd0 hd1]; exact div_pos hζ (sb_pos hd0 hd1)
  rw [key, eq_of_sq_eq (csq_sq _) (csq_re_nonneg _) hre]
  rw [mul_div_cancel₀ _ hne, hζdef, cay_cay hw1]

theorem Fx_Gx {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ slit0 d) : Fx d (Gx d z) = z := by
  have hz' := mem_ball_zero_iff.mp hz.1
  have hz1 : z ≠ -1 := by rintro rfl; norm_num at hz'
  set ζ := cay z with hζdef
  have hζ : 0 < ζ.re := re_cay_pos hz'
  set X := (sb d : ℂ) * csq (ζ ^ 2 - (δ d : ℂ) ^ 2) with hXdef
  have hX : 0 < X.re := X_re_pos hd0 hd1 hz
  have hG : Gx d z = cay X := rfl
  rw [hG, Fx_of_ne hd0 hd1 (cay_ne_neg_one X), cay_cay (ne_neg_one_of_re_nonneg hX.le)]
  have hne := sbC_ne hd0 hd1
  have hsq : S (γ d) X ^ 2 = ((sb d : ℂ) * ζ) ^ 2 := by
    rw [S_sq, hXdef, mul_pow, csq_sq, δC hd0 hd1]
    field_simp
    ring
  have hre : 0 < ((sb d : ℂ) * ζ).re := by
    rw [Complex.re_ofReal_mul]; exact mul_pos (sb_pos hd0 hd1) hζ
  rw [eq_of_sq_eq hsq (S_re_nonneg _ hX.le) hre, mul_div_cancel_left₀ _ hne, hζdef, cay_cay hz1]

theorem Fx_zero : Fx d 0 = 0 := by
  rw [Fx_of_ne hd0 hd1 (by norm_num), cay_zero]
  have hsq : S (γ d) 1 ^ 2 = (sb d : ℂ) ^ 2 := by
    rw [S_sq, γC_sq hd0 hd1, sbC_sq hd0 hd1]; ring
  have hre : 0 < ((sb d : ℂ)).re := by simp [sb_pos hd0 hd1]
  rw [eq_of_sq_eq hsq (S_re_nonneg _ (by norm_num)) hre, div_self (sbC_ne hd0 hd1), cay_one]

theorem Gx_zero : Gx d 0 = 0 := by
  unfold Gx
  rw [cay_zero]
  have hne := sbC_ne hd0 hd1
  have hsq : ((sb d : ℂ) * csq ((1 : ℂ) ^ 2 - (δ d : ℂ) ^ 2)) ^ 2 = 1 ^ 2 := by
    rw [mul_pow, csq_sq, δC hd0 hd1, div_pow, γC_sq hd0 hd1, sbC_sq hd0 hd1]
    have hb : (bb d : ℂ) ≠ 0 := by
      have := bb_gt_one hd0 hd1
      exact_mod_cast (by linarith : bb d ≠ 0)
    field_simp
    ring
  have h1 : (0 : ℝ) ≤ ((sb d : ℂ) * csq ((1 : ℂ) ^ 2 - (δ d : ℂ) ^ 2)).re := by
    rw [Complex.re_ofReal_mul]; exact mul_nonneg (sb_pos hd0 hd1).le (csq_re_nonneg _)
  rw [eq_of_sq_eq hsq h1 (by norm_num), cay_one]

theorem Fx_one : Fx d 1 = d := by
  rw [Fx_of_ne hd0 hd1 (by norm_num), cay_one]
  have hsq : S (γ d) 0 ^ 2 = (γ d : ℂ) ^ 2 := by rw [S_sq]; ring
  have hre : 0 < ((γ d : ℂ)).re := by simp [γ_pos hd0 hd1]
  rw [eq_of_sq_eq hsq (S_re_nonneg _ (by norm_num)) hre, ← δC hd0 hd1, cay_δ hd0 hd1]

theorem Fx_eq_d {w : ℂ} (hw : ‖w‖ ≤ 1) (h : Fx d w = d) : w = 1 := by
  have hw1 : w ≠ -1 := by
    rintro rfl
    simp [Fx] at h
    have := congrArg Complex.re h
    simp at this
    linarith
  rw [Fx_of_ne hd0 hd1 hw1] at h
  set ζ := cay w with hζdef
  have hζ := re_cay_nonneg hw hw1
  set T := S (γ d) ζ / (sb d : ℂ) with hTdef
  have hT : 0 ≤ T.re := by
    rw [hTdef, re_div_sb hd0 hd1]; exact div_nonneg (S_re_nonneg _ hζ) (sb_pos hd0 hd1).le
  have hTδ : T = (δ d : ℂ) := by
    rw [← cay_cay (ne_neg_one_of_re_nonneg hT), h, cay_d hd0 hd1]
  have hS : S (γ d) ζ = (γ d : ℂ) := by
    rw [δC hd0 hd1] at hTδ
    rw [hTdef] at hTδ
    exact (div_left_inj' (sbC_ne hd0 hd1)).mp hTδ
  have hsq := S_sq (γ d) ζ
  rw [hS] at hsq
  have : ζ ^ 2 = 0 := by linear_combination -hsq
  have hζ0 : ζ = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  rw [← cay_cay hw1, ← hζdef, hζ0, cay_zero]

/-- `y/(1+y)^2` through the Cayley coordinate. -/
theorem koebeCay_eq {y : ℂ} (hy : y ≠ -1) : y / (1 + y) ^ 2 = (1 - cay y ^ 2) / 4 := by
  have hy' : (1 : ℂ) + y ≠ 0 := fun h => hy (by linear_combination h)
  unfold cay
  field_simp
  ring

theorem Gx_koebe {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ slit0 d) :
    Gx d z / (1 + Gx d z) ^ 2 = (bb d : ℂ) * z / (1 + z) ^ 2 := by
  have hz' := mem_ball_zero_iff.mp hz.1
  have hz1 : z ≠ -1 := by rintro rfl; norm_num at hz'
  have hX := X_re_pos hd0 hd1 hz
  have hG : Gx d z = cay ((sb d : ℂ) * csq (cay z ^ 2 - (δ d : ℂ) ^ 2)) := rfl
  rw [koebeCay_eq hd0 hd1 (by rw [hG]; exact cay_ne_neg_one _), mul_div_assoc,
    koebeCay_eq hd0 hd1 hz1, hG,
    cay_cay (ne_neg_one_of_re_nonneg hX.le), mul_pow, csq_sq, δC hd0 hd1, div_pow,
    γC_sq hd0 hd1, sbC_sq hd0 hd1]
  have hb : (bb d : ℂ) ≠ 0 := by
    have := bb_gt_one hd0 hd1
    exact_mod_cast (by linarith : bb d ≠ 0)
  field_simp
  ring

end Maps2


/-! ### Disk automorphisms and conformal pairs -/

open QuantumZipper.CA in
/-- A self-map of the closed disk with an inverse, preserving the open disk. -/
structure Auto (A B : ℂ → ℂ) : Prop where
  cont : ContinuousOn A (closedBall (0 : ℂ) 1)
  diff : DifferentiableOn ℂ A (ball (0 : ℂ) 1)
  bcont : ContinuousOn B (closedBall (0 : ℂ) 1)
  bdiff : DifferentiableOn ℂ B (ball (0 : ℂ) 1)
  lt_iff : ∀ w : ℂ, ‖w‖ ≤ 1 → (‖A w‖ < 1 ↔ ‖w‖ < 1)
  le : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖A w‖ ≤ 1
  blt_iff : ∀ w : ℂ, ‖w‖ ≤ 1 → (‖B w‖ < 1 ↔ ‖w‖ < 1)
  ble : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖B w‖ ≤ 1
  left : ∀ w : ℂ, ‖w‖ ≤ 1 → B (A w) = w
  right : ∀ w : ℂ, ‖w‖ ≤ 1 → A (B w) = w

theorem Auto.symm {A B : ℂ → ℂ} (h : Auto A B) : Auto B A :=
  ⟨h.bcont, h.bdiff, h.cont, h.diff, h.blt_iff, h.ble, h.lt_iff, h.le, h.right, h.left⟩

theorem Auto.comp {A B A' B' : ℂ → ℂ} (h : Auto A B) (h' : Auto A' B') :
    Auto (A' ∘ A) (B ∘ B') where
  cont := h'.cont.comp h.cont (fun w hw => mem_closedBall_zero_iff.mpr
    (h.le w (mem_closedBall_zero_iff.mp hw)))
  diff := h'.diff.comp h.diff (fun w hw => by
    have hw' := mem_ball_zero_iff.mp hw
    exact mem_ball_zero_iff.mpr ((h.lt_iff w hw'.le).mpr hw'))
  bcont := h.bcont.comp h'.bcont (fun w hw => mem_closedBall_zero_iff.mpr
    (h'.ble w (mem_closedBall_zero_iff.mp hw)))
  bdiff := h.bdiff.comp h'.bdiff (fun w hw => by
    have hw' := mem_ball_zero_iff.mp hw
    exact mem_ball_zero_iff.mpr ((h'.blt_iff w hw'.le).mpr hw'))
  lt_iff w hw := by
    simp only [Function.comp_apply]
    rw [h'.lt_iff _ (h.le w hw), h.lt_iff w hw]
  le w hw := h'.le _ (h.le w hw)
  blt_iff w hw := by
    simp only [Function.comp_apply]
    rw [h.blt_iff _ (h'.ble w hw), h'.blt_iff w hw]
  ble w hw := h.ble _ (h'.ble w hw)
  left w hw := by
    simp only [Function.comp_apply]
    rw [h'.left _ (h.le w hw), h.left w hw]
  right w hw := by
    simp only [Function.comp_apply]
    rw [h.right _ (h'.ble w hw), h'.right w hw]

open QuantumZipper.CA in
theorem norm_diskMobius_lt_iff {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    ‖diskMobius a w‖ < 1 ↔ ‖w‖ < 1 := by
  have e := one_sub_sq_norm_diskMobius ha hw
  have hn : 0 < Complex.normSq (1 - conj a * w) :=
    Complex.normSq_pos.mpr (diskMobius_denom_ne_zero ha hw)
  have ha2 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  constructor
  · intro h
    by_contra hc
    have hw1 : ‖w‖ = 1 := le_antisymm hw (not_lt.mp hc)
    rw [hw1] at e
    simp at e
    nlinarith [norm_nonneg (diskMobius a w)]
  · intro h
    have h1 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have : 0 < 1 - ‖diskMobius a w‖ ^ 2 := by rw [e]; positivity
    nlinarith [norm_nonneg (diskMobius a w)]

open QuantumZipper.CA in
theorem norm_diskMobius_le {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    ‖diskMobius a w‖ ≤ 1 := by
  have e := one_sub_sq_norm_diskMobius ha hw
  have hn : 0 < Complex.normSq (1 - conj a * w) :=
    Complex.normSq_pos.mpr (diskMobius_denom_ne_zero ha hw)
  have ha2 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h1 : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have : 0 ≤ 1 - ‖diskMobius a w‖ ^ 2 := by rw [e]; positivity
  nlinarith [norm_nonneg (diskMobius a w)]

open QuantumZipper.CA in
theorem auto_diskMobius {a : ℂ} (ha : ‖a‖ < 1) : Auto (diskMobius a) (diskMobius (-a)) := by
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  refine ⟨(differentiableOn_diskMobius ha).continuousOn,
    (differentiableOn_diskMobius ha).mono ball_subset_closedBall,
    (differentiableOn_diskMobius ha').continuousOn,
    (differentiableOn_diskMobius ha').mono ball_subset_closedBall,
    fun w hw => norm_diskMobius_lt_iff ha hw, fun w hw => norm_diskMobius_le ha hw,
    fun w hw => norm_diskMobius_lt_iff ha' hw, fun w hw => norm_diskMobius_le ha' hw,
    fun w hw => diskMobius_neg_diskMobius ha hw, fun w hw => ?_⟩
  have := diskMobius_neg_diskMobius ha' hw
  rwa [neg_neg] at this

theorem auto_rot {ρ : ℂ} (hρ : ‖ρ‖ = 1) : Auto (fun z => ρ * z) (fun z => ρ⁻¹ * z) := by
  have hρ0 : ρ ≠ 0 := by rintro rfl; simp at hρ
  have hn : ∀ z : ℂ, ‖ρ * z‖ = ‖z‖ := fun z => by rw [norm_mul, hρ, one_mul]
  have hn' : ∀ z : ℂ, ‖ρ⁻¹ * z‖ = ‖z‖ := fun z => by rw [norm_mul, norm_inv, hρ, inv_one, one_mul]
  refine ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop, fun w _ => by rw [hn],
    fun w hw => by rwa [hn], fun w _ => by rw [hn'], fun w hw => by rwa [hn'],
    fun w _ => by field_simp, fun w _ => by field_simp⟩

/-- A conformal map of the disk onto `V`, extended continuously to the closed disk. -/
structure Pair (F G : ℂ → ℂ) (V : Set ℂ) : Prop where
  cont : ContinuousOn F (closedBall (0 : ℂ) 1)
  mapsC : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖F w‖ ≤ 1
  diff : DifferentiableOn ℂ F (ball (0 : ℂ) 1)
  maps : MapsTo F (ball (0 : ℂ) 1) V
  gdiff : DifferentiableOn ℂ G V
  gmaps : MapsTo G V (ball (0 : ℂ) 1)
  left : ∀ w ∈ ball (0 : ℂ) 1, G (F w) = w
  right : ∀ v ∈ V, F (G v) = v
  isOpen : IsOpen V
  sub : V ⊆ ball (0 : ℂ) 1
  bdry : ∀ w : ℂ, ‖w‖ = 1 → F w ∉ V

theorem slit0_isClosed (d : ℝ) : IsClosed (slit0 d) :=
  (isCompact_Icc.image Complex.continuous_ofReal).isClosed

theorem pair_slit {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    Pair (Fx d) (Gx d) (ball (0 : ℂ) 1 \ slit0 d) where
  cont := Fx_contOn hd0 hd1
  mapsC _ hw := Fx_norm_le hd0 hd1 hw
  diff := Fx_diffOn hd0 hd1
  maps _ hw := Fx_mem hd0 hd1 hw
  gdiff := Gx_diffOn hd0 hd1
  gmaps _ hz := Gx_mem hd0 hd1 hz
  left w hw := Gx_Fx hd0 hd1 (mem_ball_zero_iff.mp hw)
  right _ hz := Fx_Gx hd0 hd1 hz
  isOpen := isOpen_ball.sdiff (slit0_isClosed d)
  sub := diff_subset
  bdry _ hw := Fx_circle hd0 hd1 hw

theorem Pair.inner {F G A B : ℂ → ℂ} {V : Set ℂ} (P : Pair F G V) (h : Auto A B) :
    Pair (F ∘ A) (B ∘ G) V where
  cont := P.cont.comp h.cont (fun w hw => mem_closedBall_zero_iff.mpr
    (h.le w (mem_closedBall_zero_iff.mp hw)))
  mapsC w hw := P.mapsC _ (h.le w hw)
  diff := P.diff.comp h.diff (fun w hw => by
    have hw' := mem_ball_zero_iff.mp hw
    exact mem_ball_zero_iff.mpr ((h.lt_iff w hw'.le).mpr hw'))
  maps w hw := by
    have hw' := mem_ball_zero_iff.mp hw
    exact P.maps (mem_ball_zero_iff.mpr ((h.lt_iff w hw'.le).mpr hw'))
  gdiff := h.bdiff.comp P.gdiff P.gmaps
  gmaps v hv := by
    have hg := mem_ball_zero_iff.mp (P.gmaps hv)
    exact mem_ball_zero_iff.mpr ((h.blt_iff _ hg.le).mpr hg)
  left w hw := by
    have hw' := mem_ball_zero_iff.mp hw
    simp only [Function.comp_apply]
    rw [P.left _ (mem_ball_zero_iff.mpr ((h.lt_iff w hw'.le).mpr hw')), h.left w hw'.le]
  right v hv := by
    have hg := mem_ball_zero_iff.mp (P.gmaps hv)
    simp only [Function.comp_apply]
    rw [h.right _ hg.le, P.right v hv]
  isOpen := P.isOpen
  sub := P.sub
  bdry w hw := by
    have h1 := h.le w hw.le
    have h2 : ¬ ‖A w‖ < 1 := fun hc => by
      have := (h.lt_iff w hw.le).mp hc; rw [hw] at this; exact lt_irrefl _ this
    exact P.bdry _ (le_antisymm h1 (not_lt.mp h2))

theorem Auto.image_eq {A B : ℂ → ℂ} (h : Auto A B) {V : Set ℂ} (hV : V ⊆ ball (0 : ℂ) 1) :
    A '' V = ball (0 : ℂ) 1 ∩ B ⁻¹' V := by
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv' := mem_ball_zero_iff.mp (hV hv)
    exact ⟨mem_ball_zero_iff.mpr ((h.lt_iff v hv'.le).mpr hv'), by
      show B (A v) ∈ V
      rw [h.left v hv'.le]; exact hv⟩
  · rintro ⟨hy, hBy⟩
    exact ⟨B y, hBy, h.right y (mem_ball_zero_iff.mp hy).le⟩

theorem Pair.outer {F G A B : ℂ → ℂ} {V : Set ℂ} (P : Pair F G V) (h : Auto A B) :
    Pair (A ∘ F) (G ∘ B) (A '' V) where
  cont := h.cont.comp P.cont (fun w hw => mem_closedBall_zero_iff.mpr
    (P.mapsC w (mem_closedBall_zero_iff.mp hw)))
  mapsC w hw := h.le _ (P.mapsC w hw)
  diff := h.diff.comp P.diff (fun w hw => P.sub (P.maps hw))
  maps w hw := ⟨F w, P.maps hw, rfl⟩
  gdiff := by
    refine P.gdiff.comp (h.bdiff.mono ?_) ?_
    · rintro _ ⟨v, hv, rfl⟩
      have hv' := mem_ball_zero_iff.mp (P.sub hv)
      exact mem_ball_zero_iff.mpr ((h.lt_iff v hv'.le).mpr hv')
    · rintro _ ⟨v, hv, rfl⟩
      have hv' := mem_ball_zero_iff.mp (P.sub hv)
      show B (A v) ∈ V
      rw [h.left v hv'.le]; exact hv
  gmaps := by
    rintro _ ⟨v, hv, rfl⟩
    have hv' := mem_ball_zero_iff.mp (P.sub hv)
    show G (B (A v)) ∈ ball (0 : ℂ) 1
    rw [h.left v hv'.le]; exact P.gmaps hv
  left w hw := by
    simp only [Function.comp_apply]
    rw [h.left _ (P.mapsC w (mem_ball_zero_iff.mp hw).le), P.left w hw]
  right := by
    rintro _ ⟨v, hv, rfl⟩
    have hv' := mem_ball_zero_iff.mp (P.sub hv)
    simp only [Function.comp_apply]
    rw [h.left v hv'.le, P.right v hv]
  isOpen := by
    rw [h.image_eq P.sub]
    exact (h.bcont.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball P.isOpen
  sub := by
    rintro _ ⟨v, hv, rfl⟩
    have hv' := mem_ball_zero_iff.mp (P.sub hv)
    exact mem_ball_zero_iff.mpr ((h.lt_iff v hv'.le).mpr hv')
  bdry w hw := by
    rintro ⟨v, hv, hAv⟩
    have hv' := mem_ball_zero_iff.mp (P.sub hv)
    have hFw := P.mapsC w hw.le
    have : v = F w := by
      rw [← h.left v hv'.le, ← h.left (F w) hFw]
      exact congrArg B hAv
    exact P.bdry w hw (this ▸ hv)

/-- Points of `V` have exactly one preimage in the closed disk. -/
theorem Pair.unique {F G : ℂ → ℂ} {V : Set ℂ} (P : Pair F G V) {v : ℂ} (hv : v ∈ V)
    {w : ℂ} (hw : ‖w‖ ≤ 1) (h : F w = v) : w = G v := by
  have hw1 : ‖w‖ < 1 := by
    rcases lt_or_eq_of_le hw with h1 | h1
    · exact h1
    · exact absurd (h ▸ hv) (P.bdry w h1)
  rw [← h, P.left w (mem_ball_zero_iff.mpr hw1)]


/-! ### The sphere layer -/

open IGBlueprint

/-- Same body as `normalizedSlit`, for an arbitrary target domain. -/
def normMap (V : Set ℂ) : SphereMap :=
  Classical.epsilon fun f : SphereMap =>
    Extended f disc (pt '' V) ∧ f (pt 0) = pt 0 ∧
      (deriv (localCoord f) 0).re > 0 ∧ (deriv (localCoord f) 0).im = 0

/-- The sphere map induced by a map of the plane. -/
def lift (F : ℂ → ℂ) : SphereMap := fun p => pt (F (value p))

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem pt_injective : Function.Injective pt := OnePoint.coe_injective

theorem pt_ne_pole (z : ℂ) : pt z ≠ pole := OnePoint.coe_ne_infty z

theorem localCoord_lift (F : ℂ → ℂ) : localCoord (lift F) = F := rfl

theorem lift_pt (F : ℂ → ℂ) (z : ℂ) : lift F (pt z) = pt (F z) := rfl

theorem closure_disc : closure disc = pt '' closedBall (0 : ℂ) 1 := by
  apply Subset.antisymm
  · apply closure_minimal
    · exact image_mono ball_subset_closedBall
    · exact OnePoint.isClosed_image_coe.mpr ⟨isClosed_closedBall, isCompact_closedBall _ _⟩
  · rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact image_closure_subset_closure_image OnePoint.continuous_coe

theorem lift_contOn {F : ℂ → ℂ} {K : Set ℂ} (hF : ContinuousOn F K) :
    ContinuousOn (lift F) (pt '' K) := by
  rintro _ ⟨w, hw, rfl⟩
  have e : map pt (𝓝[K] w) = 𝓝[pt '' K] (pt w) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.map_nhdsWithin_eq _ _
  unfold ContinuousWithinAt
  rw [← e, tendsto_map'_iff]
  exact OnePoint.continuous_coe.continuousAt.tendsto.comp (hF w hw)

theorem mem_disc {z : ℂ} : pt z ∈ disc ↔ z ∈ ball (0 : ℂ) 1 := by
  constructor
  · rintro ⟨w, hw, hwz⟩
    rw [← pt_injective hwz]; exact hw
  · intro h; exact ⟨z, h, rfl⟩

theorem disc_isRegion : IsRegion disc := by
  refine ⟨OnePoint.isOpen_image_coe.mpr isOpen_ball, ?_⟩
  exact (isConnected_ball one_pos).image _ OnePoint.continuous_coe.continuousOn

open QuantumZipper.CA.Kernel in
open scoped ComplexOrder in
/-- The normalized map onto `V` is the lift of any normalized conformal pair. -/
theorem normMap_eqOn {F G : ℂ → ℂ} {V : Set ℂ} (P : Pair F G V) (h0 : F 0 = 0)
    {r : ℝ} (hr : 0 < r) (hG : HasDerivAt G (r : ℂ) 0) :
    EqOn (normMap V) (lift F) (closure disc) := by
  have hB0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hV0 : (0 : ℂ) ∈ V := h0 ▸ P.maps hB0
  -- derivative of `F` at `0`
  have hFd : HasDerivAt F (deriv F 0) 0 :=
    (P.diff.differentiableAt (isOpen_ball.mem_nhds hB0)).hasDerivAt
  have hcomp : HasDerivAt (G ∘ F) ((r : ℂ) * deriv F 0) 0 := by
    have hG' : HasDerivAt G (r : ℂ) (F 0) := by rw [h0]; exact hG
    exact hG'.comp 0 hFd
  have hid : HasDerivAt (G ∘ F) 1 0 := by
    refine (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hB0] with w hw
    exact P.left w hw
  have hmul : (r : ℂ) * deriv F 0 = 1 := hcomp.unique hid
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hF' : deriv F 0 = ((r⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv]; field_simp; rw [mul_comm]; exact hmul
  -- the lift is normalized
  have hlift : Extended (lift F) disc (pt '' V) ∧ lift F (pt 0) = pt 0 ∧
      (deriv (localCoord (lift F)) 0).re > 0 ∧ (deriv (localCoord (lift F)) 0).im = 0 := by
    rw [localCoord_lift, hF', lift_pt, h0]
    refine ⟨⟨⟨disc_isRegion, ⟨OnePoint.isOpen_image_coe.mpr P.isOpen, ?_⟩, ?_, ?_, ?_⟩, ?_⟩,
      rfl, by simp [hr], by simp⟩
    · have hV : V = F '' ball (0 : ℂ) 1 := by
        ext v; constructor
        · intro hv; exact ⟨G v, P.gmaps hv, P.right v hv⟩
        · rintro ⟨w, hw, rfl⟩; exact P.maps hw
      rw [hV, ← image_comp]
      exact (isConnected_ball one_pos).image _
        (OnePoint.continuous_coe.comp_continuousOn P.diff.continuousOn)
    · refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨w, hw, rfl⟩
        exact ⟨F w, P.maps hw, rfl⟩
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        have : F a = F b := pt_injective hab
        rw [← P.left a ha, ← P.left b hb, this]
      · rintro _ ⟨v, hv, rfl⟩
        exact ⟨pt (G v), ⟨G v, P.gmaps hv, rfl⟩, by rw [lift_pt, P.right v hv]⟩
    · exact (lift_contOn P.cont).mono (image_mono ball_subset_closedBall)
    · intro z hz _
      rw [localCoord_lift]
      exact P.diff.differentiableAt (isOpen_ball.mem_nhds (mem_disc.mp hz))
    · rw [closure_disc]; exact lift_contOn P.cont
  have hspec := Classical.epsilon_spec (p := fun f : SphereMap =>
    Extended f disc (pt '' V) ∧ f (pt 0) = pt 0 ∧
      (deriv (localCoord f) 0).re > 0 ∧ (deriv (localCoord f) 0).im = 0) ⟨lift F, hlift⟩
  set f := normMap V with hfdef
  change Extended f disc (pt '' V) ∧ f (pt 0) = pt 0 ∧
      (deriv (localCoord f) 0).re > 0 ∧ (deriv (localCoord f) 0).im = 0 at hspec
  obtain ⟨⟨⟨_, _, hbij, _, hdiff⟩, hcont⟩, hf0, hre, him⟩ := hspec
  set φ := localCoord f with hφ
  have hval : ∀ z ∈ ball (0 : ℂ) 1, f (pt z) = pt (φ z) ∧ φ z ∈ V := by
    intro z hz
    obtain ⟨v, hv, hfv⟩ := hbij.mapsTo (mem_disc.mpr hz)
    have : φ z = v := by
      show value (f (pt z)) = v
      rw [← hfv]; rfl
    rw [this]; exact ⟨hfv.symm, hv⟩
  have hφd : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := fun z hz =>
    (hdiff z (mem_disc.mpr hz) (by rw [(hval z hz).1]; exact pt_ne_pole _)).differentiableWithinAt
  have hφi : InjOn φ (ball (0 : ℂ) 1) := by
    intro a ha b hb hab
    have : f (pt a) = f (pt b) := by rw [(hval a ha).1, (hval b hb).1, hab]
    exact pt_injective (hbij.injOn (mem_disc.mpr ha) (mem_disc.mpr hb) this)
  have hFi : InjOn F (ball (0 : ℂ) 1) := by
    intro a ha b hb hab
    rw [← P.left a ha, ← P.left b hb, hab]
  have him_eq : φ '' ball (0 : ℂ) 1 = F '' ball (0 : ℂ) 1 := by
    ext v; constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨G (φ z), P.gmaps (hval z hz).2, P.right _ (hval z hz).2⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨x, hx, hfx⟩ := hbij.surjOn ⟨F w, P.maps hw, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hx
      refine ⟨z, hz, ?_⟩
      have := (hval z hz).1
      rw [hfx] at this
      exact (pt_injective this).symm
  have hφ0 : φ 0 = F 0 := by
    rw [h0]; show value (f (pt 0)) = 0; rw [hf0]; rfl
  have hφpos : 0 < deriv φ 0 := Complex.pos_iff.mpr ⟨hre, him.symm⟩
  have hFpos : 0 < deriv F 0 := by
    rw [hF']; exact_mod_cast inv_pos.mpr hr
  have heq := eqOn_of_image_eq_of_deriv_pos hφd hφi P.diff hFi him_eq hφ0 hφpos hFpos
  have hdisc : EqOn f (lift F) disc := by
    rintro _ ⟨z, hz, rfl⟩
    rw [(hval z hz).1, lift_pt, heq hz]
  refine hdisc.of_subset_closure hcont ?_ subset_closure subset_rfl
  rw [closure_disc]; exact lift_contOn P.cont

/-- Evaluating `InverseOn` at a point with a unique preimage in the closed disk. -/
theorem value_inverseOn {f : SphereMap} {F : ℂ → ℂ} (hf : EqOn f (lift F) (closure disc))
    {y w : ℂ} (hw : ‖w‖ ≤ 1) (hFw : F w = y)
    (huniq : ∀ w' : ℂ, ‖w'‖ ≤ 1 → F w' = y → w' = w) :
    value (InverseOn f (closure disc) (pt y)) = w := by
  have hmem : pt w ∈ closure disc := by
    rw [closure_disc]; exact ⟨w, mem_closedBall_zero_iff.mpr hw, rfl⟩
  have hex : ∃ x, x ∈ closure disc ∧ f x = pt y :=
    ⟨pt w, hmem, by rw [hf hmem, lift_pt, hFw]⟩
  have hspec := Classical.epsilon_spec hex
  change InverseOn f (closure disc) (pt y) ∈ closure disc ∧
    f (InverseOn f (closure disc) (pt y)) = pt y at hspec
  set x := InverseOn f (closure disc) (pt y) with hxdef
  obtain ⟨hx, hfx⟩ := hspec
  have hx' : x ∈ pt '' closedBall (0 : ℂ) 1 := closure_disc ▸ hx
  obtain ⟨w', hw', hw'e⟩ := hx'
  rw [hf hx, ← hw'e, lift_pt] at hfx
  rw [← hw'e]
  exact huniq w' (mem_closedBall_zero_iff.mp hw') (pt_injective hfx)


/-! ### The moved slit -/

open QuantumZipper.CA

/-- Same body as `movedSlit`. -/
def mv (u : ℝ) (z : ℂ) := (z+u*Complex.I)/(1-u*Complex.I*z)

theorem mv_eq (u : ℝ) : mv u = diskMobius (-((u : ℂ) * Complex.I)) := by
  funext z
  simp only [mv, diskMobius, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring_nf

theorem auto_mv {u : ℝ} (hu : |u| < 1) : Auto (mv u) (diskMobius ((u : ℂ) * Complex.I)) := by
  have ha : ‖-((u : ℂ) * Complex.I)‖ < 1 := by simpa using hu
  have := auto_diskMobius ha
  rwa [neg_neg, ← mv_eq] at this

/-- The Koebe-type function and its derivative. -/
def Kf (y : ℂ) : ℂ := y / (1 + y) ^ 2
def Kd (y : ℂ) : ℂ := (1 - y) / (1 + y) ^ 3

theorem one_add_ne {y : ℂ} (hy : y ≠ -1) : (1 : ℂ) + y ≠ 0 := fun h => hy (by linear_combination h)

theorem hasDerivAt_Kf {y : ℂ} (hy : y ≠ -1) : HasDerivAt Kf (Kd y) y := by
  have h1 := one_add_ne hy
  have := (hasDerivAt_id y).div (((hasDerivAt_id y).const_add 1).pow 2) (pow_ne_zero 2 h1)
  refine this.congr_deriv ?_
  simp only [Kd, id, Pi.pow_apply]
  field_simp
  ring

theorem Kd_ne {y : ℂ} (hy : ‖y‖ < 1) : Kd y ≠ 0 := by
  have h1 : y ≠ -1 := by rintro rfl; norm_num at hy
  have h2 : (1 : ℂ) - y ≠ 0 := by
    intro h; have : y = 1 := by linear_combination -h
    rw [this] at hy; norm_num at hy
  exact div_ne_zero h2 (pow_ne_zero 3 (one_add_ne h1))

section Moved
variable {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
include hd0 hd1

theorem Gx_hasDerivAt {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ slit0 d) :
    HasDerivAt (Gx d) (bb d * Kd z / Kd (Gx d z)) z := by
  have hz' := mem_ball_zero_iff.mp hz.1
  have hz1 : z ≠ -1 := by rintro rfl; norm_num at hz'
  have hG := (Gx_diffAt hd0 hd1 hz).hasDerivAt
  have hGz := mem_ball_zero_iff.mp (Gx_mem hd0 hd1 hz)
  have hGz1 : Gx d z ≠ -1 := by intro h; rw [h] at hGz; norm_num at hGz
  have h1 : HasDerivAt (Kf ∘ Gx d) (Kd (Gx d z) * deriv (Gx d) z) z :=
    (hasDerivAt_Kf hGz1).comp z hG
  have h2 : HasDerivAt (Kf ∘ Gx d) ((bb d : ℂ) * Kd z) z := by
    refine ((hasDerivAt_Kf hz1).const_mul (bb d : ℂ)).congr_of_eventuallyEq ?_
    have hV : IsOpen (ball (0 : ℂ) 1 \ slit0 d) := isOpen_ball.sdiff (slit0_isClosed d)
    filter_upwards [hV.mem_nhds hz] with x hx
    simp only [Function.comp_apply, Kf]
    rw [Gx_koebe hd0 hd1 hx, mul_div_assoc]
  have e := h1.unique h2
  have hK := Kd_ne hGz
  have : deriv (Gx d) z = bb d * Kd z / Kd (Gx d z) := by
    rw [eq_div_iff hK, mul_comm]; exact e
  rw [← this]; exact hG

def zu (u : ℝ) : ℂ := -((u : ℂ) * Complex.I)

omit hd0 hd1 in
theorem norm_zu (u : ℝ) : ‖zu u‖ = |u| := by simp [zu]

theorem zu_mem {u : ℝ} (hu : |u| < 1) : zu u ∈ ball (0 : ℂ) 1 \ slit0 d := by
  refine ⟨mem_ball_zero_iff.mpr (by rw [norm_zu]; exact hu), ?_⟩
  rintro ⟨x, ⟨hx, _⟩, hxe⟩
  have := congrArg Complex.re hxe
  simp [zu] at this
  linarith

end Moved

def hu (d u : ℝ) : ℂ := Gx d (zu u)
def gu (d u : ℝ) : ℂ := bb d * Kd (zu u) / Kd (hu d u)
def ρu (d u : ℝ) : ℂ := Complex.exp (-(Complex.arg (gu d u) : ℂ) * Complex.I)
def Nf (d u : ℝ) : ℂ → ℂ := (fun ζ => ρu d u * ζ) ∘ diskMobius (hu d u)
def Ni (d u : ℝ) : ℂ → ℂ := diskMobius (-(hu d u)) ∘ (fun ζ => (ρu d u)⁻¹ * ζ)
def Fm (d u : ℝ) : ℂ → ℂ := mv u ∘ (Fx d ∘ Ni d u)
def Gm (d u : ℝ) : ℂ → ℂ := (Nf d u ∘ Gx d) ∘ diskMobius ((u : ℂ) * Complex.I)

theorem norm_ρu (d u : ℝ) : ‖ρu d u‖ = 1 := by
  have : ρu d u = Complex.exp (((-Complex.arg (gu d u) : ℝ) : ℂ) * Complex.I) := by
    simp [ρu]
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem ρ_mul (g : ℂ) :
    Complex.exp (-(Complex.arg g : ℂ) * Complex.I) * g = (‖g‖ : ℂ) := by
  have e := Complex.norm_mul_exp_arg_mul_I g
  calc Complex.exp (-(Complex.arg g : ℂ) * Complex.I) * g
      = Complex.exp (-(Complex.arg g : ℂ) * Complex.I) *
          ((‖g‖ : ℂ) * Complex.exp (Complex.arg g * Complex.I)) := by rw [e]
    _ = (‖g‖ : ℂ) * Complex.exp (-(Complex.arg g : ℂ) * Complex.I + Complex.arg g * Complex.I) := by
        rw [Complex.exp_add]; ring
    _ = (‖g‖ : ℂ) := by ring_nf; simp

theorem hasDerivAt_diskMobius_zero (a : ℂ) :
    HasDerivAt (diskMobius a) (1 - conj a * a) 0 := by
  have h : (1 : ℂ) - conj a * 0 ≠ 0 := by simp
  have := ((hasDerivAt_id (0 : ℂ)).sub_const a).div
    (((hasDerivAt_id (0 : ℂ)).const_mul (conj a)).const_sub 1) h
  refine this.congr_deriv ?_
  simp; ring

section Moved2
variable {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
include hd0 hd1

theorem hu_norm {u : ℝ} (hu1 : |u| < 1) : ‖hu d u‖ < 1 :=
  mem_ball_zero_iff.mp (Gx_mem hd0 hd1 (zu_mem hd0 hd1 hu1))

theorem auto_N {u : ℝ} (hu1 : |u| < 1) : Auto (Nf d u) (Ni d u) :=
  (auto_diskMobius (hu_norm hd0 hd1 hu1)).comp (auto_rot (norm_ρu d u))

theorem pair_moved {u : ℝ} (hu1 : |u| < 1) :
    Pair (Fm d u) (Gm d u) (mv u '' (ball (0 : ℂ) 1 \ slit0 d)) :=
  ((pair_slit hd0 hd1).inner (auto_N hd0 hd1 hu1).symm).outer (auto_mv hu1)

theorem Fm_zero {u : ℝ} (hu1 : |u| < 1) : Fm d u 0 = 0 := by
  have hN : Ni d u 0 = hu d u := by simp [Ni, diskMobius]
  simp only [Fm, Function.comp_apply, hN, hu]
  rw [Fx_Gx hd0 hd1 (zu_mem hd0 hd1 hu1)]
  simp [mv, zu]

theorem gu_ne {u : ℝ} (hu1 : |u| < 1) : gu d u ≠ 0 := by
  have hb : (bb d : ℂ) ≠ 0 := by
    have := bb_gt_one hd0 hd1
    exact_mod_cast (by linarith : bb d ≠ 0)
  exact div_ne_zero (mul_ne_zero hb (Kd_ne (by rw [norm_zu]; exact hu1)))
    (Kd_ne (hu_norm hd0 hd1 hu1))

theorem Gm_hasDerivAt {u : ℝ} (hu1 : |u| < 1) :
    HasDerivAt (Gm d u)
      (((‖gu d u‖ * (1 / (1 - ‖hu d u‖ ^ 2)) * (1 - u ^ 2) : ℝ) : ℂ)) 0 := by
  have hA := hasDerivAt_diskMobius_zero ((u : ℂ) * Complex.I)
  have hA0 : diskMobius ((u : ℂ) * Complex.I) 0 = zu u := by simp [diskMobius, zu]
  have hB : HasDerivAt (Gx d) (gu d u) (diskMobius ((u : ℂ) * Complex.I) 0) := by
    rw [hA0]; exact Gx_hasDerivAt hd0 hd1 (zu_mem hd0 hd1 hu1)
  have hC : HasDerivAt (diskMobius (hu d u)) (1 / (1 - ((‖hu d u‖ ^ 2 : ℝ) : ℂ)))
      (Gx d (diskMobius ((u : ℂ) * Complex.I) 0)) := by
    rw [hA0]; exact Kernel.hasDerivAt_diskMobius_self (hu_norm hd0 hd1 hu1)
  have hD : HasDerivAt (fun x => ρu d u * x) (ρu d u * 1)
      (diskMobius (hu d u) (Gx d (diskMobius ((u : ℂ) * Complex.I) 0))) :=
    (hasDerivAt_id _).const_mul _
  have := hD.comp 0 (hC.comp 0 (hB.comp 0 hA))
  refine this.congr_deriv ?_
  have e1 : ρu d u * gu d u = (‖gu d u‖ : ℂ) := ρ_mul _
  have e2 : (1 : ℂ) - conj ((u : ℂ) * Complex.I) * ((u : ℂ) * Complex.I) = ((1 - u ^ 2 : ℝ) : ℂ) := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring_nf
    rw [Complex.I_sq]; ring
  rw [e2]
  push_cast
  linear_combination (1 / (1 - (‖hu d u‖ : ℂ) ^ 2)) * (1 - (u : ℂ) ^ 2) * e1

theorem Gm_deriv_pos {u : ℝ} (hu1 : |u| < 1) :
    0 < ‖gu d u‖ * (1 / (1 - ‖hu d u‖ ^ 2)) * (1 - u ^ 2) := by
  have h1 : 0 < ‖gu d u‖ := norm_pos_iff.mpr (gu_ne hd0 hd1 hu1)
  have h2 : 0 < 1 - ‖hu d u‖ ^ 2 := by
    have := hu_norm hd0 hd1 hu1
    nlinarith [norm_nonneg (hu d u)]
  have h3 : 0 < 1 - u ^ 2 := by
    have : u ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
    linarith
  positivity

theorem moved_eqOn {u : ℝ} (hu1 : |u| < 1) :
    EqOn (normMap (mv u '' (ball (0 : ℂ) 1 \ slit0 d))) (lift (Fm d u)) (closure disc) :=
  normMap_eqOn (pair_moved hd0 hd1 hu1) (Fm_zero hd0 hd1 hu1) (Gm_deriv_pos hd0 hd1 hu1)
    (Gm_hasDerivAt hd0 hd1 hu1)

theorem slit0_sub : slit0 d ⊆ closedBall (0 : ℂ) 1 := by
  rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
  rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem moved_set {u : ℝ} (hu1 : |u| < 1) :
    mv u '' (ball (0 : ℂ) 1 \ slit0 d) = ball (0 : ℂ) 1 \ mv u '' slit0 d := by
  have A := auto_mv hu1
  ext y; constructor
  · rintro ⟨v, ⟨hv, hvs⟩, rfl⟩
    have hv' := mem_ball_zero_iff.mp hv
    refine ⟨mem_ball_zero_iff.mpr ((A.lt_iff v hv'.le).mpr hv'), ?_⟩
    rintro ⟨s, hs, hse⟩
    have hs' := mem_closedBall_zero_iff.mp (slit0_sub hd0 hd1 hs)
    have : s = v := by rw [← A.left s hs', ← A.left v hv'.le, hse]
    exact hvs (this ▸ hs)
  · rintro ⟨hy, hys⟩
    have hy' := mem_ball_zero_iff.mp hy
    refine ⟨diskMobius ((u : ℂ) * Complex.I) y,
      ⟨mem_ball_zero_iff.mpr ((A.blt_iff y hy'.le).mpr hy'), fun hs => hys ⟨_, hs, A.right y hy'.le⟩⟩,
      A.right y hy'.le⟩

/-- The inverse at interior points. -/
theorem inverse_interior {u : ℝ} (hu1 : |u| < 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1 \ mv u '' slit0 d) :
    value (InverseOn (normMap (ball (0 : ℂ) 1 \ mv u '' slit0 d)) (closure disc) (pt z)) =
      Gm d u z := by
  have P := pair_moved hd0 hd1 hu1
  rw [moved_set hd0 hd1 hu1] at P
  have hE := moved_eqOn hd0 hd1 hu1
  rw [moved_set hd0 hd1 hu1] at hE
  exact value_inverseOn hE (mem_ball_zero_iff.mp (P.gmaps hz)).le (P.right z hz)
    (fun w' hw' h => P.unique hz hw' h)

/-- The inverse at the tip of the slit. -/
theorem inverse_tip {u : ℝ} (hu1 : |u| < 1) :
    value (InverseOn (normMap (ball (0 : ℂ) 1 \ mv u '' slit0 d)) (closure disc)
      (pt (mv u d))) = Nf d u 1 := by
  have hE := moved_eqOn hd0 hd1 hu1
  rw [moved_set hd0 hd1 hu1] at hE
  have N := auto_N hd0 hd1 hu1
  have M := auto_mv hu1
  have h1 : ‖(1 : ℂ)‖ ≤ 1 := by simp
  have hd : ‖(d : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  refine value_inverseOn hE (N.le 1 h1) ?_ ?_
  · simp only [Fm, Function.comp_apply]
    rw [N.left 1 h1, Fx_one hd0 hd1]
  · intro w' hw' h
    simp only [Fm, Function.comp_apply] at h
    have hNw := N.ble w' hw'
    have hF := Fx_norm_le hd0 hd1 hNw
    have : Fx d (Ni d u w') = d := by
      rw [← M.left _ hF, h, M.left _ hd]
    have := Fx_eq_d hd0 hd1 hNw this
    rw [← this, N.right w' hw']

end Moved2


/-! ### Asymptotics -/

theorem tendsto_arg_div {f : ℝ → ℂ} {f' : ℂ} {r : ℝ} (hr : 0 < r) (hf0 : f 0 = r)
    (hf : HasDerivAt f f' 0) :
    Tendsto (fun u => Complex.arg (f u) / u) (𝓝[>] 0) (𝓝 (f' / r).im) := by
  have hs : f 0 ∈ Complex.slitPlane := by rw [hf0]; exact Or.inl (by simpa using hr)
  have hl := (hf.clog_real hs).tendsto_slope_zero_right
  have := (Complex.continuous_im.tendsto _).comp hl
  rw [hf0] at this
  refine this.congr' (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply, zero_add, Complex.smul_im, Complex.sub_im, Complex.log_im,
    hf0, Complex.arg_ofReal_of_nonneg hr.le, sub_zero, smul_eq_mul]
  rw [div_eq_inv_mul]

theorem hasDerivAt_ofReal0 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 0 :=
  (hasDerivAt_id (0 : ℝ)).ofReal_comp

theorem hasDerivAt_v (d : ℝ) (hd : d ≠ 0) :
    HasDerivAt (fun u : ℝ => mv u d) (Complex.I * (1 + (d : ℂ) ^ 2)) 0 := by
  have h1 := hasDerivAt_ofReal0
  have hn := (h1.mul_const Complex.I).const_add (d : ℂ)
  have hdn := ((h1.mul_const Complex.I).mul_const (d : ℂ)).const_sub 1
  have hne : (1 : ℂ) - ((0 : ℝ) : ℂ) * Complex.I * (d : ℂ) ≠ 0 := by simp
  refine (hn.div hdn hne).congr_deriv ?_
  simp
  ring_nf

theorem arg_cis (θ : ℝ) (h1 : -π < θ) (h2 : θ ≤ π) : Complex.arg (IGBlueprint.cis θ) = θ := by
  unfold IGBlueprint.cis
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  exact Complex.arg_cos_add_sin_mul_I ⟨h1, h2⟩

theorem hasDerivAt_Kd0 : HasDerivAt Kd (-4) 0 := by
  have h : ((1 : ℂ) + id 0) ^ 3 ≠ 0 := by simp
  have := ((hasDerivAt_id (0 : ℂ)).const_sub 1).div (((hasDerivAt_id (0 : ℂ)).const_add 1).pow 3) h
  refine this.congr_deriv ?_
  simp; norm_num

theorem Kd_zero : Kd 0 = 1 := by simp [Kd]

/-- The quotient whose conjugate has the argument of the tip preimage. -/
def Qf (d u : ℝ) : ℂ := gu d u * (1 - conj (hu d u)) / (1 - hu d u)

section Asym
variable {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
include hd0 hd1

theorem hu_zero : hu d 0 = 0 := by
  simp only [hu, zu]; simp [Gx_zero hd0 hd1]

theorem hasDerivAt_hu : HasDerivAt (fun u : ℝ => hu d u) ((bb d : ℂ) * -(1 * Complex.I)) 0 := by
  have hz : HasDerivAt (fun u : ℝ => zu u) (-(1 * Complex.I)) 0 :=
    (hasDerivAt_ofReal0.mul_const Complex.I).neg
  have hG : HasDerivAt (Gx d) (bb d : ℂ) (zu 0) := by
    have := Gx_hasDerivAt hd0 hd1 (zu_mem (d := d) hd0 hd1 (by simp : |(0 : ℝ)| < 1))
    have e : zu 0 = 0 := by simp [zu]
    rw [e, Gx_zero hd0 hd1, Kd_zero] at this
    rw [e]; simpa using this
  exact hG.comp (0 : ℝ) hz

theorem Nf_one_eq {u : ℝ} (hu1 : |u| < 1) :
    Nf d u 1 = ((‖gu d u‖⁻¹ : ℝ) : ℂ) * conj (Qf d u) := by
  have hg := gu_ne hd0 hd1 hu1
  have hgn : (‖gu d u‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hg).ne'
  have hh := hu_norm hd0 hd1 hu1
  have h1 : (1 : ℂ) - hu d u ≠ 0 := by
    intro h; have : hu d u = 1 := by linear_combination -h
    rw [this] at hh; norm_num at hh
  have h2 : (1 : ℂ) - conj (hu d u) ≠ 0 := by
    intro h; have : conj (hu d u) = 1 := by linear_combination -h
    have := congrArg norm this; rw [Complex.norm_conj] at this
    rw [this] at hh; norm_num at hh
  have hρ : ρu d u = (‖gu d u‖ : ℂ) / gu d u := by
    rw [eq_div_iff hg]; exact ρ_mul _
  have hc : conj (gu d u) = (‖gu d u‖ : ℂ) ^ 2 / gu d u := by
    rw [eq_div_iff hg, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  simp only [Nf, Function.comp_apply, diskMobius, Qf, map_div₀, map_mul, map_sub, map_one,
    Complex.conj_conj, hρ, hc, mul_one]
  push_cast
  field_simp

theorem arg_Nf_one {u : ℝ} (hu1 : |u| < 1) :
    Complex.arg (Nf d u 1) = Complex.arg (conj (Qf d u)) := by
  rw [Nf_one_eq hd0 hd1 hu1]
  exact Complex.arg_real_mul _ (inv_pos.mpr (norm_pos_iff.mpr (gu_ne hd0 hd1 hu1)))

theorem Qf_zero : Qf d 0 = bb d := by
  have e : zu 0 = 0 := by simp [zu]
  simp [Qf, gu, hu_zero hd0 hd1, e, Kd_zero]

theorem hasDerivAt_Qf :
    HasDerivAt (fun u => conj (Qf d u))
      ((bb d : ℂ) * (-Complex.I * (4 - 6 * (bb d : ℂ)))) 0 := by
  have e : zu 0 = 0 := by simp [zu]
  have h0 := hu_zero hd0 hd1
  have hz : HasDerivAt (fun u : ℝ => zu u) (-(1 * Complex.I)) 0 :=
    (hasDerivAt_ofReal0.mul_const Complex.I).neg
  have hh := hasDerivAt_hu hd0 hd1
  have hK0 : HasDerivAt Kd (-4) (zu 0) := by rw [e]; exact hasDerivAt_Kd0
  have hK1 : HasDerivAt Kd (-4) (hu d 0) := by rw [h0]; exact hasDerivAt_Kd0
  have hKz := hK0.comp (0 : ℝ) hz
  have hKh := hK1.comp (0 : ℝ) hh
  have hch : HasDerivAt (fun u => conj (hu d u)) (star ((bb d : ℂ) * -(1 * Complex.I))) 0 :=
    HasDerivAt.star hh
  have hne1 : Kd (hu d 0) ≠ 0 := by rw [h0, Kd_zero]; norm_num
  have hne2 : (1 : ℂ) - hu d 0 ≠ 0 := by rw [h0]; norm_num
  have hQ := (((hKz.const_mul (bb d : ℂ)).div hKh hne1).mul (hch.const_sub 1)).div
    (hh.const_sub 1) hne2
  have hP := HasDerivAt.star hQ
  refine hP.congr_deriv ?_
  simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply, e, h0, Kd_zero]
  simp only [Complex.star_def, map_mul, map_div₀, map_sub, map_one, map_neg,
    Complex.conj_ofReal, Complex.conj_I, map_zero]
  ring_nf
  simp only [map_sub, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I, map_one, inv_one]
  have h4 : conj (4 : ℂ) = 4 := by simpa using Complex.conj_ofReal 4
  have h5 : conj (5 : ℂ) = 5 := by simpa using Complex.conj_ofReal 5
  rw [h4, h5]
  ring

theorem tendsto_arg_w :
    Tendsto (fun u => Complex.arg (Nf d u 1) / u) (𝓝[>] 0) (𝓝 (6 * bb d - 4)) := by
  have hb := bb_gt_one hd0 hd1
  have h0 : conj (Qf d 0) = (bb d : ℂ) := by rw [Qf_zero hd0 hd1, Complex.conj_ofReal]
  have := tendsto_arg_div (by linarith : 0 < bb d) h0 (hasDerivAt_Qf hd0 hd1)
  have hv : ((bb d : ℂ) * (-Complex.I * (4 - 6 * (bb d : ℂ))) / (bb d : ℂ)).im = 6 * bb d - 4 := by
    have hbC : (bb d : ℂ) ≠ 0 := by exact_mod_cast (by linarith : bb d ≠ 0)
    rw [mul_div_cancel_left₀ _ hbC]
    simp
  rw [hv] at this
  refine this.congr' ?_
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), |u| < 1 := by
    have : ∀ᶠ u in 𝓝 (0 : ℝ), |u| < 1 := by
      have := (continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds (by simp : |(0:ℝ)| < 1))
      exact this
    exact nhdsWithin_le_nhds this
  filter_upwards [hev] with u hu
  rw [arg_Nf_one hd0 hd1 hu]

theorem tendsto_arg_v :
    Tendsto (fun u => Complex.arg (mv u d) / u) (𝓝[>] 0) (𝓝 (4 * bb d - 2)) := by
  have h0 : mv 0 d = (d : ℂ) := by simp [mv]
  have := tendsto_arg_div hd0 h0 (hasDerivAt_v d hd0.ne')
  have hv : (Complex.I * (1 + (d : ℂ) ^ 2) / (d : ℂ)).im = 4 * bb d - 2 := by
    have : Complex.I * (1 + (d : ℂ) ^ 2) / (d : ℂ) = Complex.I * (((1 + d ^ 2) / d : ℝ) : ℂ) := by
      push_cast; ring
    rw [this]
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    unfold bb
    field_simp
    ring
  rwa [hv] at this

end Asym

theorem norm_sq_mv (u x : ℝ) :
    ‖mv u x‖ ^ 2 = (x ^ 2 + u ^ 2) / (1 + u ^ 2 * x ^ 2) := by
  rw [mv, norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring_nf

theorem strictMono_mv {u d : ℝ} (hd0 : 0 < d) (hu0 : 0 < u) (hu1 : u < 1) :
    StrictMonoOn (fun x : ℝ => ‖mv u x‖) (Icc d 1) := by
  intro x hx y hy hxy
  simp only
  have hx0 : 0 < x := lt_of_lt_of_le hd0 hx.1
  have hu4 : u ^ 4 < 1 := by
    have : u ^ 2 < 1 := by nlinarith
    nlinarith [sq_nonneg u]
  have hsq : ‖mv u x‖ ^ 2 < ‖mv u y‖ ^ 2 := by
    rw [norm_sq_mv, norm_sq_mv, div_lt_div_iff₀ (by positivity) (by positivity)]
    have : x ^ 2 < y ^ 2 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right this (by linarith : (0 : ℝ) < 1 - u ^ 4)]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq


/-! ### Assembly -/

theorem Gm_zero_eq {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (z : ℂ) : Gm d 0 z = Gx d z := by
  have e : zu 0 = 0 := by simp [zu]
  have hh : hu d 0 = 0 := hu_zero hd0 hd1
  have hg : gu d 0 = bb d := by simp [gu, hh, e, Kd_zero]
  have hρ : ρu d 0 = 1 := by
    simp [ρu, hg, Complex.arg_ofReal_of_nonneg (by linarith [bb_gt_one hd0 hd1] : 0 ≤ bb d)]
  simp [Gm, Nf, Function.comp_apply, diskMobius, hh, hρ]

theorem mv_zero (z : ℂ) : mv 0 z = z := by simp [mv]

theorem main (d : ℝ) (hd : d ∈ Ioo 0 (1/3)) :
    let b := bb d
    let g := localCoord (InverseOn (normMap (D \ mv 0 '' slit0 d)) (closure disc))
    (∀ z ∈ D \ mv 0 '' slit0 d, g z / (1+g z)^2 = b*z/(1+z)^2) ∧
    let w := fun u => value (InverseOn (normMap (D \ mv u '' slit0 d)) (closure disc)
      (pt (mv u d)))
    let v := fun u => mv u d
    Tendsto (fun u => (w u).arg/u) (𝓝[>] 0) (𝓝 (6*b-4)) ∧
    Tendsto (fun u => (v u).arg/u) (𝓝[>] 0) (𝓝 (4*b-2)) ∧
    ∀ᶠ u in 𝓝[>] (0 : ℝ), StrictMonoOn (fun x : ℝ => ‖mv u x‖) (Icc d 1) ∧
      ‖v u‖ < 1/2 ∧ w u ≠ cis (v u).arg := by
  obtain ⟨hd0, hd3⟩ := hd
  have hd1 : d < 1 := by linarith
  intro b g
  have hsmall : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u ∧ u < 1 := by
    have h1 : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
    have h2 : ∀ᶠ u in 𝓝[>] (0 : ℝ), u < 1 :=
      nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    exact h1.and h2
  have habs : ∀ {u : ℝ}, 0 < u → u < 1 → |u| < 1 := fun h0 h1 => by
    rw [abs_of_pos h0]; exact h1
  have hw : ∀ {u : ℝ}, 0 < u → u < 1 →
      value (InverseOn (normMap (D \ mv u '' slit0 d)) (closure disc) (pt (mv u d))) =
        Nf d u 1 := fun h0 h1 => inverse_tip hd0 hd1 (habs h0 h1)
  refine ⟨?_, ?_⟩
  · intro z hz
    have hz' : z ∈ ball (0 : ℂ) 1 \ mv 0 '' slit0 d := hz
    have e := inverse_interior hd0 hd1 (u := 0) (by simp) hz'
    have hgz : g z = Gx d z := by
      show value (InverseOn (normMap (D \ mv 0 '' slit0 d)) (closure disc) (pt z)) = Gx d z
      rw [← Gm_zero_eq hd0 hd1]; exact e
    have hz0 : z ∈ ball (0 : ℂ) 1 \ slit0 d := by
      refine ⟨hz'.1, fun hs => hz'.2 ⟨z, hs, mv_zero z⟩⟩
    rw [hgz]
    exact Gx_koebe hd0 hd1 hz0
  intro w v
  have hW : Tendsto (fun u => (w u).arg / u) (𝓝[>] 0) (𝓝 (6 * b - 4)) := by
    refine (tendsto_arg_w hd0 hd1).congr' ?_
    filter_upwards [hsmall] with u hu
    show Complex.arg (Nf d u 1) / u = Complex.arg (w u) / u
    rw [show w u = Nf d u 1 from hw hu.1 hu.2]
  have hV : Tendsto (fun u => (v u).arg / u) (𝓝[>] 0) (𝓝 (4 * b - 2)) := tendsto_arg_v hd0 hd1
  refine ⟨hW, hV, ?_⟩
  -- the eventual statements
  have hb := bb_gt_one hd0 hd1
  have hdiff : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < (w u).arg / u - (v u).arg / u := by
    have := hW.sub hV
    exact this.eventually (lt_mem_nhds (by show (0 : ℝ) < 6 * b - 4 - (4 * b - 2); linarith))
  have hvc : ContinuousAt (fun u : ℝ => mv u d) 0 := (hasDerivAt_v d hd0.ne').continuousAt
  have hvn : ∀ᶠ u in 𝓝[>] (0 : ℝ), ‖v u‖ < 1/2 := by
    have h0 : ‖mv 0 d‖ < 1/2 := by
      rw [mv_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd0]; linarith
    exact nhdsWithin_le_nhds ((hvc.norm).eventually (gt_mem_nhds h0))
  filter_upwards [hsmall, hdiff, hvn] with u hu hdu hvu
  refine ⟨strictMono_mv hd0 hu.1 hu.2, hvu, ?_⟩
  intro heq
  have h1 : (w u).arg = (v u).arg := by
    rw [heq]; exact arg_cis _ (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
  rw [h1, sub_self] at hdu
  exact lt_irrefl _ hdu

end IGBlueprint.Lib.N76
