import IGBlueprint.Lib.N68_1FinPri
import IGBlueprint.Lib.N68_1FinCut
import InteractingSLE.Foundations.OrientationWinding

/-!
# Node 68.1: the principal lift and the points which are not separated from the target

A path in the cover starts at the opening and ends over the shore point `y`. Its projection is closed by a curve of the lower half-plane. The loop winds about `u`
as often as the end is off the principal lift (`wind_target`). About a shore point it winds not at all, or once if the point is between `0` and `y`.
`princ`: so the end is the principal lift if `u` is joined, off the path, to a shore point which is not between `0` and `y`; `princ_not` is the other case.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.Orientation
open IGBlueprint.Lib.N57_2Fin (wp wp_wc cover_wp)
open IGBlueprint.Lib.N59_2Fin (wc pt_value)

local notation "I" => unitInterval

/-! ### The loop -/

/-- A curve of the lower half-plane from `y` to `0`. -/
def low (y s : ℝ) : ℂ := (y * (1 - s) : ℝ) - (s * (1 - s) : ℝ) * Complex.I

theorem low_im (y s : ℝ) : (low y s).im = -(s * (1 - s)) := by unfold low; simp

theorem low_re (y s : ℝ) : (low y s).re = y * (1 - s) := by unfold low; simp

theorem low_cont (y : ℝ) : Continuous (low y) := by unfold low; fun_prop

theorem low_zero (y : ℝ) : low y 0 = y := by unfold low; simp

theorem low_one (y : ℝ) : low y 1 = 0 := by unfold low; simp

/-- The loop. -/
def lp (w : ℝ → ℂ) (y t : ℝ) : ℂ := if t ≤ 1 / 2 then w (2 * t) else low y (2 * t - 1)

variable {w : ℝ → ℂ} {y : ℝ} {z : ℂ}

theorem glue_cont {A B : ℝ → ℂ} (hA : ContinuousOn A I) (hB : ContinuousOn B I) (h : A 1 = B 0) :
    ContinuousOn (fun t : ℝ => if t ≤ 1 / 2 then A (2 * t) else B (2 * t - 1)) I := by
  have h1 : ContinuousOn (fun t : ℝ => A (2 * t)) (Icc 0 (1 / 2)) := hA.comp (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2 : ContinuousOn (fun t : ℝ => B (2 * t - 1)) (Icc (1 / 2) 1) := hB.comp (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have e : I = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  rw [e]
  refine ContinuousOn.union_of_isClosed (h1.congr fun t ht => ite_eq_left ht.2) (h2.congr fun t ht => ?_) isClosed_Icc isClosed_Icc
  show (if t ≤ 1 / 2 then A (2 * t) else B (2 * t - 1)) = _
  split_ifs with h3
  · rw [le_antisymm h3 ht.1, show (2 * (1 / 2) : ℝ) = 1 by norm_num, h]
    show B 0 = B (2 * (1 / 2) - 1)
    rw [show (2 * (1 / 2) - 1 : ℝ) = 0 by norm_num]
  · rfl

theorem lp_cont (hw : ContinuousOn w I) (h1 : w 1 = y) : ContinuousOn (lp w y) I :=
  glue_cont hw (low_cont y).continuousOn (h1.trans (low_zero y).symm)

theorem lp_loop (h0 : w 0 = 0) : lp w y 0 = lp w y 1 := by
  unfold lp
  rw [ite_eq_left (by norm_num), ite_eq_right (by norm_num), mul_zero, h0, show (2 * 1 - 1 : ℝ) = 1 by norm_num, low_one]

/-- The winding from two logarithms. -/
theorem wind_two (hw : ContinuousOn w I) (h0 : w 0 = 0) (h1 : w 1 = y) {A B : ℝ → ℂ} (hA : ContinuousOn A I) (hB : ContinuousOn B I)
    (eA : ∀ t ∈ I, Complex.exp (A t) = w t - z) (eB : ∀ t ∈ I, Complex.exp (B t) = low y t - z) :
    A 1 - A 0 + (B 1 - B 0) = (windNum (lp w y) z : ℂ) * (2 * π * Complex.I) := by
  have m0 : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have m1 : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hL : ContinuousOn (fun t : ℝ => if t ≤ 1 / 2 then A (2 * t) else (fun s => B s + (A 1 - B 0)) (2 * t - 1)) I :=
    glue_cont hA (hB.add continuousOn_const) (by simp)
  have hk : Complex.exp (A 1 - B 0) = 1 := by
    have h2 := eB 0 m0
    rw [low_zero, ← h1, ← eA 1 m1] at h2
    rw [Complex.exp_sub, h2, div_self (Complex.exp_ne_zero _)]
  have he : ∀ t ∈ I, Complex.exp ((fun t : ℝ => if t ≤ 1 / 2 then A (2 * t) else (fun s => B s + (A 1 - B 0)) (2 * t - 1)) t) = lp w y t - z := fun t ht => by
    unfold lp
    simp only []
    split_ifs with h3
    · exact eA _ ⟨by linarith [ht.1], by linarith⟩
    · rw [Complex.exp_add, hk, mul_one]; exact eB _ ⟨by linarith [not_le.1 h3], by linarith [ht.2]⟩
  have h := windNum_spec (lp_cont hw h1) (fun t ht e => Complex.exp_ne_zero _ ((he t ht).trans (sub_eq_zero.2 e))) (lp_loop h0) hL he
  rw [← h]
  simp only []
  rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num), show (2 * 1 - 1 : ℝ) = 1 by norm_num, mul_zero]; ring

/-! ### The winding about a shore point -/

theorem log_gap {r : ℝ} (hr : r ≠ 0) : Complex.log (r * -Complex.I) - Complex.log (r * Complex.I) = if 0 < r then -(π * Complex.I) else π * Complex.I := by
  split_ifs with h
  · rw [Complex.log_ofReal_mul h (by simp), Complex.log_ofReal_mul h Complex.I_ne_zero, Complex.log_neg_I, Complex.log_I]; ring
  · have h' : 0 < -r := by rcases lt_trichotomy r 0 with h1 | h1 | h1 <;> [linarith; exact absurd h1 hr; exact absurd h1 h]
    rw [show (r : ℂ) * -Complex.I = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring, show (r : ℂ) * Complex.I = ((-r : ℝ) : ℂ) * -Complex.I by push_cast; ring,
      Complex.log_ofReal_mul h' Complex.I_ne_zero, Complex.log_ofReal_mul h' (neg_ne_zero.2 Complex.I_ne_zero), Complex.log_neg_I, Complex.log_I]; ring

theorem wind_shore (hw : ContinuousOn w I) (h0 : w 0 = 0) (h1 : w 1 = y) (hu : ∀ t ∈ I, 0 ≤ (w t).im) {e : ℝ} (he : ∀ t ∈ I, w t ≠ e) :
    (windNum (lp w y) e : ℂ) * (2 * π * Complex.I) = (if 0 < y - e then -(π * Complex.I) else π * Complex.I) - (if 0 < -e then -(π * Complex.I) else π * Complex.I) := by
  have m0 : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have m1 : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have e0 : (-e : ℝ) ≠ 0 := fun h => he 0 m0 (by rw [h0, neg_eq_zero.1 h]; simp)
  have e1 : y - e ≠ 0 := fun h => he 1 m1 (by rw [h1, sub_eq_zero.1 h])
  have sA : ∀ t ∈ I, (w t - e) * -Complex.I ∈ Complex.slitPlane := fun t ht => by
    rw [Complex.mem_slitPlane_iff]
    have h2 := hu t ht
    by_cases h3 : (w t).im = 0
    · right
      simp only [Complex.mul_im, Complex.sub_re, Complex.neg_im, Complex.I_im, Complex.sub_im, Complex.neg_re, Complex.I_re, Complex.ofReal_re, Complex.ofReal_im]
      intro h4
      exact he t ht (Complex.ext (by simp; linarith) (by simp [h3]))
    · left
      simp only [Complex.mul_re, Complex.sub_re, Complex.neg_im, Complex.I_im, Complex.sub_im, Complex.neg_re, Complex.I_re, Complex.ofReal_re, Complex.ofReal_im]
      have := lt_of_le_of_ne h2 (Ne.symm h3); linarith
  have sB : ∀ t ∈ I, (low y t - e) * Complex.I ∈ Complex.slitPlane := fun t ht => by
    rw [Complex.mem_slitPlane_iff]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.I_im, Complex.I_re, Complex.ofReal_re, Complex.ofReal_im, low_im, low_re]
    by_cases h3 : t * (1 - t) = 0
    · right
      rcases mul_eq_zero.1 h3 with h4 | h4
      · rw [h4]; intro h5; exact e1 (by linarith)
      · rw [h4]; intro h5; exact e0 (by linarith)
    · left
      have := lt_of_le_of_ne (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (Ne.symm h3); linarith
  have hIn : -Complex.I ≠ 0 := by simp
  have h := wind_two (z := (e : ℂ)) hw h0 h1 (A := fun t => Complex.log ((w t - e) * -Complex.I) - Complex.log (-Complex.I))
    (B := fun t => Complex.log ((low y t - e) * Complex.I) - Complex.log Complex.I)
    ((ContinuousOn.clog ((hw.sub continuousOn_const).mul continuousOn_const) sA).sub continuousOn_const)
    ((ContinuousOn.clog (((low_cont y).continuousOn.sub continuousOn_const).mul continuousOn_const) sB).sub continuousOn_const)
    (fun t ht => by
      rw [Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero (sA t ht)), Complex.exp_log hIn, mul_div_assoc, div_self hIn, mul_one])
    (fun t ht => by
      rw [Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero (sB t ht)), Complex.exp_log Complex.I_ne_zero, mul_div_assoc, div_self Complex.I_ne_zero, mul_one])
  rw [← h, ← log_gap e1, ← log_gap e0]
  simp only [h0, h1, low_zero, low_one]
  push_cast
  ring_nf

/-! ### The winding about the target -/

/-- A path in the cover of `u` from the opening to the place `β` over the shore point `y`, off the closing. -/
structure Pth (u : ℂ) (c : ℝ → Sph) (β y : ℝ) : Prop where
  hu : u ∈ H
  cont : ContinuousOn c I
  zero : c 0 = pole
  one : c 1 = wp β
  mem : ∀ t ∈ I, c t ∈ closure half
  ne : ∀ t ∈ I, c t ≠ pt 0
  fin : ∀ t ∈ I, coverIn u (c t) ≠ pole
  ovr : coverIn u (wp β) = realPt y

namespace Pth

variable {u : ℂ} {c : ℝ → Sph} {β : ℝ} (h : Pth u c β y)
include h

/-- The projection. -/
theorem pro_pt {t : ℝ} (ht : t ∈ I) : pt (value (coverIn u (c t))) = coverIn u (c t) := pt_value (h.fin t ht)

theorem pro_im {t : ℝ} (ht : t ∈ I) : 0 ≤ (value (coverIn u (c t))).im := by
  have h1 := cin_mem h.hu (h.mem t ht)
  rw [← h.pro_pt ht] at h1
  exact N47_2Fin.mem_chalf.1 h1

theorem pro_cont : ContinuousOn (fun t => value (coverIn u (c t))) I := fun t ht => by
  have h1 : ContinuousAt (coverIn u) (c t) := (N59_2Fin.continuous_diskToHalf u h.hu).continuousAt.comp (N57_2Fin.cov_cont u (h.ne t ht))
  have h2 : ContinuousWithinAt (fun t => coverIn u (c t)) I t := h1.comp_continuousWithinAt (h.cont t ht)
  exact ContinuousAt.comp_continuousWithinAt (g := value) (N59_2Fin.continuousAt_value' (h.fin t ht)) h2

theorem pro_zero : value (coverIn u (c 0)) = 0 := by rw [h.zero, N56_9Fin.coverIn_pole h.hu]; rfl

theorem pro_one : value (coverIn u (c 1)) = y := by rw [h.one, h.ovr]; rfl

/-- The point in the half-plane from the place in the cover. -/
theorem pro_log {t : ℝ} (ht : t ∈ I) : value (coverIn u (c t)) - u =
    (value (coverIn u (c t)) - star u) * (cis (2 * u.arg) * Complex.exp (Complex.I * wc (c t))) := by
  have h1 := disc_of h.hu (h.mem t ht)
  rw [← h.pro_pt ht, N47_2Fin.roundIn_pt h.hu (h.pro_im ht), cov_exp (h.ne t ht)] at h1
  have h2 := OnePoint.coe_injective h1
  have h3 : value (coverIn u (c t)) - star u ≠ 0 := fun e => by
    have h4 := h.pro_im ht
    rw [sub_eq_zero.1 e] at h4
    have h5 : 0 < u.im := h.hu
    have h6 : (star u).im = -u.im := rfl
    linarith
  rw [h2]; unfold N33_1Fin.hd
  rw [mul_div_cancel₀ _ h3]

/-- **The loop winds about the target as often as the end is off the principal lift.** -/
theorem wind_target : β = ps u y + windNum (lp (fun t => value (coverIn u (c t))) y) u * (2 * π) := by
  have hi : 0 < u.im := h.hu
  have hsi : (star u).im = -u.im := rfl
  have m0 : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have m1 : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have up : ∀ {z : ℂ}, 0 ≤ z.im → z - star u ∈ Complex.slitPlane := fun {z} hz =>
    Complex.mem_slitPlane_iff.2 (Or.inr (by rw [Complex.sub_im, hsi]; linarith))
  have dn : ∀ {z : ℂ}, z.im ≤ 0 → z - u ∈ Complex.slitPlane := fun {z} hz =>
    Complex.mem_slitPlane_iff.2 (Or.inr (by rw [Complex.sub_im]; linarith))
  have hcis : cis (2 * u.arg) = Complex.exp ((2 * u.arg : ℝ) * Complex.I) := rfl
  have hwc : ContinuousOn (fun t => wc (c t)) I := fun t ht =>
    ContinuousAt.comp_continuousWithinAt (g := wc) (N59_2Fin.continuousAt_wc (h.ne t ht)) (h.cont t ht)
  have hl : ∀ t ∈ I, (low y t).im ≤ 0 := fun t ht => by rw [low_im]; nlinarith [mul_nonneg ht.1 (sub_nonneg.2 ht.2)]
  have key := wind_two (z := u) h.pro_cont h.pro_zero h.pro_one
    (A := fun t => Complex.log (value (coverIn u (c t)) - star u) + ((2 * u.arg : ℝ) * Complex.I + Complex.I * wc (c t)))
    (B := fun t => Complex.log (low y t - u))
    ((ContinuousOn.clog (h.pro_cont.sub continuousOn_const) fun t ht => up (h.pro_im ht)).add (continuousOn_const.add (continuousOn_const.mul hwc)))
    (ContinuousOn.clog ((low_cont y).continuousOn.sub continuousOn_const) fun t ht => dn (hl t ht))
    (fun t ht => by
      rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (up (h.pro_im ht))), Complex.exp_add, ← hcis, ← h.pro_log ht])
    (fun t ht => Complex.exp_log (Complex.slitPlane_ne_zero (dn (hl t ht))))
  simp only [h.pro_zero, h.pro_one, low_zero, low_one] at key
  -- the same along the shore
  have hsh : ∀ r : ℝ, (r : ℂ) - u = (r - star u) * (cis (2 * u.arg) * Complex.exp (Complex.I * (ps u r : ℝ))) := fun r => by
    have h1 := disc_of h.hu (N57_2Fin.wp_closure (w := (ps u r : ℝ)) (by simp))
    rw [ps_cover h.hu r, show realPt r = pt (r : ℂ) from rfl, N47_2Fin.roundIn_pt h.hu (by simp), cover_wp] at h1
    have h2 := OnePoint.coe_injective h1
    have h3 : (r : ℂ) - star u ≠ 0 := Complex.slitPlane_ne_zero (up (by simp))
    rw [h2]; unfold N33_1Fin.hd
    rw [mul_div_cancel₀ _ h3]
  have hc := QuantumZipper.FieldLawler.flts_sub_const (S := univ) isPreconnected_univ
    (f := fun r : ℝ => Complex.log ((r : ℂ) - star u) + ((2 * u.arg : ℝ) * Complex.I + Complex.I * (ps u r : ℝ))) (g := fun r : ℝ => Complex.log ((r : ℂ) - u))
    ((ContinuousOn.clog (by fun_prop) fun r _ => up (by simp)).add (continuousOn_const.add (continuousOn_const.mul
      (Complex.continuous_ofReal.comp (ps_cont h.hu)).continuousOn)))
    (ContinuousOn.clog (by fun_prop) fun r _ => dn (by simp))
    (fun r _ => by
      show Complex.exp _ = Complex.exp _
      rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (up (by simp))), Complex.exp_add, ← hcis, ← hsh r,
        Complex.exp_log (Complex.slitPlane_ne_zero (dn (by simp)))]) (mem_univ y) (mem_univ 0)
  simp only [ps_zero h.hu, Complex.ofReal_zero] at hc
  have w1 : wc (c 1) = β := by rw [h.one, N57_2Fin.wc_wp]
  have w0 : wc (c 0) = 0 := by rw [h.zero, N59_2Fin.wc_pole]
  rw [w1, w0] at key
  have h5 : Complex.I * ((β : ℂ) - (ps u y : ℝ)) = Complex.I * ((windNum (lp (fun t => value (coverIn u (c t))) y) u : ℂ) * (2 * π)) := by
    linear_combination key - hc
  have h6 := mul_left_cancel₀ Complex.I_ne_zero h5
  have h7 : ((β - ps u y : ℝ) : ℂ) = ((windNum (lp (fun t => value (coverIn u (c t))) y) u * (2 * π) : ℝ) : ℂ) := by push_cast; exact h6
  have h8 := Complex.ofReal_injective h7
  linarith

/-- The winding, with value `0` at infinity. -/
def wn (γ : ℝ → ℂ) (x : Sph) : ℤ := if x = pole then 0 else windNum γ (value x)

omit h in
theorem wn_pt (γ : ℝ → ℂ) (z : ℂ) : wn γ (pt z) = windNum γ z := ite_eq_right (OnePoint.coe_ne_infty _)

omit h in
theorem wn_const {γ : ℝ → ℂ} (hγ : ContinuousOn γ I) (hl : γ 0 = γ 1) {Γ : Set Sph} (hΓ : IsPreconnected Γ) (hd : ∀ t ∈ I, pt (γ t) ∉ Γ) {p q : Sph} (hp : p ∈ Γ)
    (hq : q ∈ Γ) : wn γ p = wn γ q := by
  have hK := isCompact_image_Icc hγ
  have hf : ContinuousOn (wn γ) Γ := fun x hx => by
    refine ContinuousAt.continuousWithinAt ?_
    induction x using OnePoint.rec with
    | infty =>
      obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
      have h1 : (OnePoint.some '' closedBall (0:ℂ) M : Set Sph)ᶜ ∈ 𝓝 (pole : Sph) :=
        ((isCompact_closedBall (0:ℂ) M).image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds (by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty _ e)
      refine (continuousAt_const (y := (0:ℤ))).congr ?_
      filter_upwards [h1] with x hx
      unfold wn
      split_ifs with h2
      · rfl
      · refine (windNum_eq_zero_of_norm_lt hγ hl fun t ht => (hM _ ⟨t, ht, rfl⟩).trans_lt (not_le.1 fun h3 => hx ⟨value x, mem_closedBall_zero_iff.2 h3, ?_⟩)).symm
        exact pt_value h2
    | coe z =>
      obtain ⟨r, hr, hb⟩ := exists_ball_disjoint hK.isClosed (w := z) (by rintro ⟨t, ht, e⟩; exact hd t ht (e ▸ hx))
      have h1 : (OnePoint.some '' ball z r : Set Sph) ∈ 𝓝 (pt z) :=
        (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨z, mem_ball_self hr, rfl⟩
      refine (continuousAt_const (y := windNum γ z)).congr ?_
      filter_upwards [h1] with x hx
      obtain ⟨v, hv, rfl⟩ := hx
      rw [show wn γ ((v : ℂ) : Sph) = windNum γ v from wn_pt γ v]
      refine (windNum_eq_of_norm_sub_lt hγ hl fun t ht => ?_).symm
      have h2 := hb _ ⟨t, ht, rfl⟩
      rw [mem_ball, dist_comm, dist_eq_norm] at hv
      exact hv.trans_le h2
  exact hΓ.constant hf hp hq

/-- The loop is off a set of the closed half-plane which the path misses. -/
theorem off {Γ : Set Sph} (hh : Γ ⊆ closure half) (hd : ∀ t ∈ I, coverIn u (c t) ∉ Γ) : ∀ t ∈ I, pt (lp (fun t => value (coverIn u (c t))) y t) ∉ Γ := by
  have m0 : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have m1 : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  intro t ht
  unfold lp
  split_ifs with h3
  · have m : 2 * t ∈ I := ⟨by linarith [ht.1], by linarith⟩
    rw [h.pro_pt m]; exact hd _ m
  · intro h4
    have h5 := N47_2Fin.mem_chalf.1 (hh h4)
    rw [low_im] at h5
    have h6 : (2 * t - 1) * (1 - (2 * t - 1)) = 0 := le_antisymm (by linarith) (mul_nonneg (by linarith [not_le.1 h3]) (by linarith [ht.2]))
    rcases mul_eq_zero.1 h6 with h7 | h7
    · rw [h7, low_zero, ← h.pro_one, h.pro_pt m1] at h4; exact hd 1 m1 h4
    · rw [show 2 * t - 1 = 1 by linarith, low_one, ← h.pro_zero, h.pro_pt m0] at h4; exact hd 0 m0 h4

theorem same {Γ : Set Sph} (hΓ : IsPreconnected Γ) (hh : Γ ⊆ closure half) (hd : ∀ t ∈ I, coverIn u (c t) ∉ Γ) (hu : pt u ∈ Γ) {q : Sph} (hq : q ∈ Γ) :
    windNum (lp (fun t => value (coverIn u (c t))) y) u = wn (lp (fun t => value (coverIn u (c t))) y) q := by
  have h1 := wn_const (lp_cont h.pro_cont h.pro_one) (lp_loop h.pro_zero) hΓ (h.off hh hd) hu hq
  rw [← h1, wn_pt]

theorem shore_ne {Γ : Set Sph} (hd : ∀ t ∈ I, coverIn u (c t) ∉ Γ) {e : ℝ} (he : realPt e ∈ Γ) : ∀ t ∈ I, value (coverIn u (c t)) ≠ e := fun t ht h1 =>
  hd t ht (by rw [← h.pro_pt ht, h1]; exact he)

/-- **The principal lemma.** The target is joined, off the path, to a shore point which is not between `0` and `y`. -/
theorem princ {Γ : Set Sph} (hΓ : IsPreconnected Γ) (hh : Γ ⊆ closure half) (hd : ∀ t ∈ I, coverIn u (c t) ∉ Γ) (hu : pt u ∈ Γ) {q : Sph} (hq : q ∈ Γ)
    (hq' : q = pole ∨ ∃ e : ℝ, q = realPt e ∧ 0 < e * (e - y)) : β = ps u y := by
  have h1 : wn (lp (fun t => value (coverIn u (c t))) y) q = 0 := by
    rcases hq' with rfl | ⟨e, rfl, he⟩
    · exact ite_eq_left rfl
    · have h2 := wind_shore h.pro_cont h.pro_zero h.pro_one (fun t ht => h.pro_im ht) (h.shore_ne hd hq)
      have h3 : (0 < y - e) ↔ (0 < -e) := by constructor <;> intro h4 <;> nlinarith
      simp only [h3, sub_self] at h2
      rw [show realPt e = pt (e : ℂ) from rfl, wn_pt]
      have h5 : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      exact_mod_cast (mul_eq_zero.1 h2).resolve_right h5
  have h2 := h.wind_target
  rw [h.same hΓ hh hd hu hq, h1] at h2
  simpa using h2

/-- The target is joined, off the path, to a shore point between `0` and `y`. -/
theorem princ_not {Γ : Set Sph} (hΓ : IsPreconnected Γ) (hh : Γ ⊆ closure half) (hd : ∀ t ∈ I, coverIn u (c t) ∉ Γ) (hu : pt u ∈ Γ) {e : ℝ} (hq : realPt e ∈ Γ)
    (he : e * (e - y) < 0) : β ≠ ps u y := fun hβ => by
  have h2 := wind_shore h.pro_cont h.pro_zero h.pro_one (fun t ht => h.pro_im ht) (h.shore_ne hd hq)
  have h1 := h.wind_target
  rw [h.same hΓ hh hd hu hq, show realPt e = pt (e : ℂ) from rfl, wn_pt] at h1
  have h4 : windNum (lp (fun t => value (coverIn u (c t))) y) (e : ℂ) = 0 := by
    have h4 : (windNum (lp (fun t => value (coverIn u (c t))) y) (e : ℂ) : ℝ) * (2 * π) = 0 := by linarith
    exact_mod_cast (mul_eq_zero.1 h4).resolve_right (by positivity)
  rw [h4, Int.cast_zero, zero_mul] at h2
  have h5 : (π : ℂ) * Complex.I ≠ 0 := by simp [Real.pi_ne_zero]
  have h6 := congrArg Complex.im h2
  rcases lt_or_ge 0 (y - e) with h7 | h7
  · have h8 : ¬ 0 < -e := by intro h9; nlinarith
    rw [ite_eq_left h7, ite_eq_right h8] at h6
    simp at h6; linarith [Real.pi_pos]
  · have h8 : 0 < -e := by by_contra h9; nlinarith
    rw [ite_eq_right (not_lt.2 h7), ite_eq_left h8] at h6
    simp at h6; linarith [Real.pi_pos]

end Pth

end IGBlueprint.Lib.N68_1Fin
