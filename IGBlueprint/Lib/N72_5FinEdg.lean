import IGBlueprint.Lib.N72_5FinEll
import IGBlueprint.Lib.N72_5FinArg
import IGBlueprint.Lib.N27_3FinArg
import IGBlueprint.Lib.N27_1FinLaunch
import IGBlueprint.Lib.N53_3FinBaW

/-!
# Node 72.5, the walks: the angle of the chart

`el_neg`, `el_pos`: the logarithm on the real diameter. `turn_eq`: the continuous argument of the chart of a walk (normalised at the opening) is
the sum of the arguments of the charts between the walk, the chord, the slit domain and the disc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped ComplexConjugate Real Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N72_2Fin.Fo IGBlueprint.Lib.N6_3Nest
open IGBlueprint.Lib.N24_1Fin (poleLog)
open IGBlueprint.Lib.N27_3Fin (argOf_mul)

variable {p : ConeProfile} {e : ℝ} {l : List ℂ} {M c : ℝ} {n : ℕ}

/-- The other branch at the point of the slit domain. -/
def pl (e : ℝ) (l : List ℂ) (n : ℕ) (ζ : ℂ) : ℂ := poleLog (conj (ze e)) (Qm (ze e) l n ζ)

/-- On the diameter. -/
theorem el_real (h : Frm p e l M c n) {t : ℝ} (ht : |t| < 1) : (el e l n t).re = 0 ∧ (el e l n t).im = -2 * (pl e l n t).im := by
  have ht' : |t| < 1 / rn n := ht.trans (one_lt_rn n)
  have h1 := h.sym.real t ht'
  have e1 : conj (Qm (ze e) l n t) = Qm (ze e) l n t := Complex.conj_eq_iff_im.2 h1
  refine ⟨h.slt.real t ht', ?_⟩
  have h2 := conj_brL h.pw.z_pos h.pw.l_pos h1.ge
  unfold el pl
  rw [← h2, e1]
  simp; ring

theorem pl_im {w : ℝ} : (1 - (w : ℂ) / conj (ze e)).im = -(w * (ze e).im / Complex.normSq (ze e)) := by
  rw [Complex.sub_im, Complex.one_im, Complex.div_im]
  simp [Complex.normSq_conj]; ring

theorem val_real (h : Frm p e l M c n) {t : ℝ} (ht : |t| < 1) : Qm (ze e) l n t = ((qq (Qm (ze e) l n) t : ℝ) : ℂ) :=
  Complex.ext (by simp [qq]) (by simp [h.sym.real t (ht.trans (one_lt_rn n))])

theorem arg_up {z : ℂ} (h : 0 < z.im) : z.arg ∈ Ioo 0 π :=
  ⟨(Complex.arg_nonneg_iff.2 h.le).lt_of_ne fun e => h.ne' (Complex.arg_eq_zero_iff.1 e.symm).2,
    (Complex.arg_le_pi z).lt_of_ne fun e => h.ne' (Complex.arg_eq_pi_iff.1 e).2⟩

/-- **Left of the opening** the angle is in `(-2π, 0)`. -/
theorem el_neg (h : Frm p e l M c n) {t : ℝ} (ht : |t| < 1) (h0 : t < 0) : (el e l n t).im ∈ Ioo (-(2 * π)) 0 := by
  have hQ := h.sym.strictMono (ht.trans (one_lt_rn n)) (show |(0 : ℝ)| < 1 / rn n by rw [abs_zero]; exact h.sym.pos) h0
  have hz := h.pw.z_pos
  have h1 : qq (Qm (ze e) l n) t < 0 := by
    have : (Qm (ze e) l n ((0 : ℝ) : ℂ)).re = 0 := by rw [Complex.ofReal_zero, h.sym.zero]; rfl
    exact lt_of_lt_of_eq hQ this
  have h2 : 0 < (1 - Qm (ze e) l n t / conj (ze e)).im := by
    rw [val_real h ht, pl_im, neg_pos]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h1 hz) (Complex.normSq_pos.2 (ze_conj hz).1)
  have h3 : (pl e l n t).im = (1 - Qm (ze e) l n t / conj (ze e)).arg := Complex.log_im _
  have h4 := arg_up h2
  rw [(el_real h ht).2, h3]
  constructor <;> linarith [h4.1, h4.2]

/-- **Right of the opening** the angle is in `(0, 2π)`. -/
theorem el_pos (h : Frm p e l M c n) {t : ℝ} (ht : |t| < 1) (h0 : 0 < t) : (el e l n t).im ∈ Ioo 0 (2 * π) := by
  have hQ := h.sym.strictMono (show |(0 : ℝ)| < 1 / rn n by rw [abs_zero]; exact h.sym.pos) (ht.trans (one_lt_rn n)) h0
  have hz := h.pw.z_pos
  have h1 : 0 < qq (Qm (ze e) l n) t := by
    have : (Qm (ze e) l n ((0 : ℝ) : ℂ)).re = 0 := by rw [Complex.ofReal_zero, h.sym.zero]; rfl
    exact lt_of_eq_of_lt this.symm hQ
  have h2 : (1 - Qm (ze e) l n t / conj (ze e)).im < 0 := by
    rw [val_real h ht, pl_im, neg_lt_zero]
    exact div_pos (mul_pos h1 hz) (Complex.normSq_pos.2 (ze_conj hz).1)
  have h3 : (pl e l n t).im = (1 - Qm (ze e) l n t / conj (ze e)).arg := Complex.log_im _
  have h4 : _ ∈ Ioo (-π) 0 := ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.2 h2⟩
  rw [(el_real h ht).2, h3]
  constructor <;> linarith [h4.1, h4.2]

/-! ### A function with values in the multiples of a turn -/

theorem zero_of_int {s : Set ℂ} (hs : IsPreconnected s) {D : ℂ → ℝ} (hc : ContinuousOn D s) (hi : ∀ ζ ∈ s, ∃ n : ℤ, D ζ = n * (2 * π))
    {ζ₀ : ℂ} (h0 : ζ₀ ∈ s) (h1 : D ζ₀ = 0) {ζ : ℂ} (hζ : ζ ∈ s) : D ζ = 0 := by
  have hp := Real.pi_pos
  have him := (hs.image D hc).ordConnected
  have a0 : (0 : ℝ) ∈ D '' s := ⟨ζ₀, h0, h1⟩
  obtain ⟨n, hn⟩ := hi ζ hζ
  by_contra hne
  have key : ∀ y : ℝ, (y = π ∨ y = -π) → y ∉ D '' s := by
    rintro y hy ⟨ξ, hξ, e1⟩
    obtain ⟨m, hm⟩ := hi ξ hξ
    rcases hy with rfl | rfl
    · have : (2 * m : ℝ) = 1 := by have h3 := hm.symm.trans e1; nlinarith
      have : (2 * m : ℤ) = 1 := by exact_mod_cast this
      omega
    · have : (2 * m : ℝ) = -1 := by have h3 := hm.symm.trans e1; nlinarith
      have : (2 * m : ℤ) = -1 := by exact_mod_cast this
      omega
  have hn0 : n ≠ 0 := fun h => hne (by rw [hn, h]; simp)
  rcases lt_or_gt_of_ne hn0 with h | h
  · have h2 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    exact key (-π) (Or.inr rfl) (him.out ⟨ζ, hζ, rfl⟩ a0 ⟨by rw [hn]; nlinarith, by linarith⟩)
  · have h2 : (1 : ℝ) ≤ n := by exact_mod_cast h
    exact key π (Or.inl rfl) (him.out a0 ⟨ζ, hζ, rfl⟩ ⟨hp.le, by rw [hn]; nlinarith⟩)

/-! ### The argument of the logarithmic chart -/

/-- The derivative of the logarithm. -/
theorem el_deriv (h : Frm p e l M c n) {a : ℂ → ℝ} (ha : Lift (ball 0 1) (Qm (ze e) l n) a) {ζ : ℂ} (hζ : ζ ∈ cdisk 1) (hb : ζ ∈ ball (0 : ℂ) 1) :
    ArgOf (π / 2 - 2 * (pl e l n ζ).im - (el e l n ζ).im + a ζ) (deriv (el e l n) ζ) := by
  have hbR : ζ ∈ ball (0 : ℂ) (1 / rn n) := ball_subset_ball (one_lt_rn n).le hb
  have hz := h.pw.z_pos
  obtain ⟨z0, z1, -⟩ := ze_conj hz
  set w := Qm (ze e) l n ζ with hw
  have hw0 : 0 ≤ w.im := h.im_nonneg hζ
  have hden := den_ne h hbR
  rw [← hw] at hden
  have hP : Complex.exp (pl e l n ζ) = 1 - w / conj (ze e) := exp_poleLog' (slit_conj hz hw0)
  have dQ := h.sym.hasDerivAt hbR
  have dl := (h.slt.diff.differentiableAt (isOpen_ball.mem_nhds hbR)).hasDerivAt
  have dφ : HasDerivAt (fun ζ => (1 - Qm (ze e) l n ζ / ze e) / (1 - Qm (ze e) l n ζ / conj (ze e)))
      (((-(deriv (Qm (ze e) l n) ζ / ze e)) * (1 - w / conj (ze e)) - (1 - w / ze e) * (-(deriv (Qm (ze e) l n) ζ / conj (ze e)))) / (1 - w / conj (ze e)) ^ 2) ζ := by
    have d1 := ((dQ.div_const (ze e)).const_sub 1)
    have d2 := ((dQ.div_const (conj (ze e))).const_sub 1)
    exact d1.div d2 hden
  have d3 := dl.cexp
  have d4 : HasDerivAt (fun ζ => (1 - Qm (ze e) l n ζ / ze e) / (1 - Qm (ze e) l n ζ / conj (ze e))) (Complex.exp (el e l n ζ) * deriv (el e l n) ζ) ζ :=
    d3.congr_of_eventuallyEq (by filter_upwards [isOpen_ball.mem_nhds hbR] with v hv using (exp_el h hv).symm)
  have e1 := dφ.unique d4
  set c₀ : ℝ := 2 * (ze e).im / Complex.normSq (ze e) with hc₀
  have hc₀p : 0 < c₀ := div_pos (by linarith) (Complex.normSq_pos.2 z0)
  have e2 : (1 / conj (ze e) - 1 / ze e : ℂ) = c₀ * Complex.I := by
    have h1 : ((Complex.normSq (ze e) : ℝ) : ℂ) = ze e * conj (ze e) := (Complex.mul_conj _).symm
    have h2 : (ze e - conj (ze e) : ℂ) = 2 * ((ze e).im : ℂ) * Complex.I := by
      have := Complex.sub_conj (ze e); rw [this]; push_cast; ring
    have h3 : (1 / conj (ze e) - 1 / ze e : ℂ) = (ze e - conj (ze e)) / (ze e * conj (ze e)) := by field_simp
    rw [h3, h2, hc₀]
    push_cast
    rw [h1]; ring
  have e3 : deriv (el e l n) ζ = ((c₀ : ℂ) * Complex.exp (Complex.I * (π / 2 : ℝ) - 2 * pl e l n ζ - el e l n ζ)) * deriv (Qm (ze e) l n) ζ := by
    rw [Complex.exp_sub, Complex.exp_sub, mul_comm Complex.I, show ((π / 2 : ℝ) : ℂ) * Complex.I = π / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
    rw [show (2 : ℂ) * pl e l n ζ = pl e l n ζ + pl e l n ζ by ring, Complex.exp_add, hP]
    have h5 := Complex.exp_ne_zero (el e l n ζ)
    have h6 : (-(deriv (Qm (ze e) l n) ζ / ze e)) * (1 - w / conj (ze e)) - (1 - w / ze e) * (-(deriv (Qm (ze e) l n) ζ / conj (ze e))) =
        (1 / conj (ze e) - 1 / ze e) * deriv (Qm (ze e) l n) ζ := by field_simp; ring
    rw [h6, e2] at e1
    rw [← mul_right_inj' h5, ← e1]
    field_simp
  rw [e3]
  have h7 := argOf_exp hc₀p (Complex.I * (π / 2 : ℝ) - 2 * pl e l n ζ - el e l n ζ)
  have h8 := argOf_mul h7 (ha.2 ζ hb)
  convert h8 using 1
  simp

/-! ### The sum of the arguments -/

/-- The sides of the opening on which the two real coordinates are positive. -/
theorem half_pt (h : Frm p e l M c n) {t : ℝ} (ht : |t| < 1) (h0 : t < 0) :
    (∃ r : ℝ, 0 < r ∧ -Complex.I / el e l n t = r) ∧ ∃ r : ℝ, 0 < r ∧ -(sE t)⁻¹ = r := by
  have h1 := el_neg h ht h0
  have h2 : el e l n t = ((el e l n t).im : ℂ) * Complex.I := Complex.ext (by simp [(el_real h ht).1]) (by simp)
  constructor
  · refine ⟨-(el e l n t).im⁻¹, by rw [neg_pos]; exact inv_lt_zero.2 h1.2, ?_⟩
    rw [h2]
    have h3 : ((el e l n t).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1.2.ne
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero]
    push_cast
    field_simp
  · refine ⟨-(1 + t ^ 2) / t, div_pos_of_neg_of_neg (by nlinarith [sq_nonneg t]) h0, ?_⟩
    rw [sE_eq, inv_div]; push_cast; ring

/-- **The argument of the chart of a walk.** -/
theorem turn_eq (h : Frm p e l M c n) {a b : ℂ → ℝ} (ha : Lift (ball 0 1) (Qm (ze e) l n) a) (ha0 : ∀ t : ℝ, |t| < 1 → a t = 0)
    (hb : Lift (ball 0 1) sE b) (hb0 : ∀ t : ℝ, |t| < 1 → b t = 0) {A : ℂ × ℂ → ℝ} (hA : ContinuousOn A (ball 0 1 ×ˢ ball 0 1))
    (hA1 : ∀ ζ ∈ ball (0 : ℂ) 1, ∀ ζ' ∈ ball (0 : ℂ) 1, ζ ≠ 0 → ζ' ≠ 0 → ζ ≠ ζ' →
      ArgOf (A (ζ, ζ')) ((-Complex.I / el e l n ζ' - -Complex.I / el e l n ζ) / (-(sE ζ')⁻¹ - -(sE ζ)⁻¹)))
    (hA3 : ∀ t : ℝ, |t| < 1 → A (t, t) = 0) {ζ : ℂ} (hi : 0 < ζ.im) (h1 : ‖ζ‖ < 1) :
    A (ζ, ζ) = 2 * (-Complex.I / el e l n ζ).arg - (el e l n ζ).im + a ζ - b ζ - 2 * (pl e l n ζ).im - 2 * (-(sE ζ)⁻¹).arg := by
  have hs := h.slt
  set s : Set ℂ := {ζ | ‖ζ‖ < 1 ∧ (0 < ζ.im ∨ ζ = ((-(1/2) : ℝ) : ℂ))} with hsd
  have hsb : s ⊆ ball 0 1 := fun ζ hζ => mem_ball_zero_iff.2 hζ.1
  have hs0 : ∀ ζ ∈ s, ζ ≠ 0 := by
    rintro _ ⟨-, h2⟩ rfl
    rcases h2 with h2 | h2
    · simp at h2
    · have := congrArg Complex.re h2; norm_num at this
  have hsc : s ⊆ cdisk 1 := fun ζ hζ => ⟨by
    rcases hζ.2 with h2 | h2
    · exact h2.le
    · rw [h2]; simp, hζ.1.le⟩
  have hsp : ∀ ζ ∈ s, -Complex.I / el e l n ζ ∈ Complex.slitPlane ∧ -(sE ζ)⁻¹ ∈ Complex.slitPlane := by
    rintro ζ ⟨h2, h3 | rfl⟩
    · have hb1 : ζ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 h2
      have h4 := hs.up ζ (ball_subset_ball (one_lt_rn n).le hb1) h3
      have h5 : 0 < (sE ζ).im := sym_sE.up ζ hb1 h3
      refine ⟨Or.inr (ne_of_gt ?_), Or.inr (ne_of_gt ?_)⟩
      · have h6 : el e l n ζ ≠ 0 := fun e => by rw [e] at h4; simp at h4
        rw [Complex.div_im]; simp
        exact div_pos (neg_pos.2 h4) (Complex.normSq_pos.2 h6)
      · have h6 : sE ζ ≠ 0 := fun e => by rw [e] at h5; simp at h5
        rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
        exact div_pos h5 (Complex.normSq_pos.2 h6)
    · obtain ⟨⟨r, hr, e1⟩, r', hr', e2⟩ := half_pt h (t := -(1/2)) (by norm_num [abs_of_neg]) (by norm_num)
      rw [e1, e2]
      exact ⟨Or.inl (by simpa using hr), Or.inl (by simpa using hr')⟩
  have hel : ContinuousOn (el e l n) s := hs.diff.continuousOn.mono (hsb.trans (ball_subset_ball (one_lt_rn n).le))
  have hpl : ContinuousOn (pl e l n) s := fun ζ hζ => by
    have h2 : ContinuousAt (Qm (ze e) l n) ζ := (h.sym.hasDerivAt (ball_subset_ball (one_lt_rn n).le (hsb hζ))).continuousAt
    exact (ContinuousAt.comp (contAt_poleLog h.tie.geo (h.im_nonneg (hsc hζ))) h2).continuousWithinAt
  have hc : ContinuousOn (fun ζ => 2 * (-Complex.I / el e l n ζ).arg - (el e l n ζ).im + a ζ - b ζ - 2 * (pl e l n ζ).im - 2 * (-(sE ζ)⁻¹).arg - A (ζ, ζ)) s := by
    have c1 : ContinuousOn (fun ζ => (-Complex.I / el e l n ζ).arg) s := fun ζ hζ =>
      ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (Complex.continuousAt_arg (hsp ζ hζ).1) ((continuousOn_const.div hel fun ζ hζ => hs.ne_zero (hsb hζ) (hs0 ζ hζ)) ζ hζ)
    have c2 : ContinuousOn (fun ζ => (-(sE ζ)⁻¹).arg) s := fun ζ hζ =>
      ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (Complex.continuousAt_arg (hsp ζ hζ).2) (((sym_sE.diff.continuousOn.mono hsb).inv₀ fun ζ hζ => Slt.sE_ne (hsb hζ) (hs0 ζ hζ)).neg ζ hζ)
    have c3 : ContinuousOn (fun ζ => A (ζ, ζ)) s := hA.comp (continuousOn_id.prodMk continuousOn_id) fun ζ hζ => ⟨hsb hζ, hsb hζ⟩
    exact (((((c1.const_mul 2).sub (Complex.continuous_im.comp_continuousOn hel)).add (ha.1.mono hsb)).sub (hb.1.mono hsb)).sub ((Complex.continuous_im.comp_continuousOn hpl).const_mul 2)).sub (c2.const_mul 2) |>.sub c3
  have hU : Convex ℝ {ζ : ℂ | ‖ζ‖ < 1 ∧ 0 < ζ.im} := by
    have e1 : {ζ : ℂ | ‖ζ‖ < 1 ∧ 0 < ζ.im} = ball 0 1 ∩ {ζ | 0 < ζ.im} := by ext ζ; simp
    rw [e1]; exact (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  have hpre : IsPreconnected s := by
    refine hU.isPreconnected.subset_closure (fun ζ hζ => ⟨hζ.1, Or.inl hζ.2⟩) fun ζ hζ => ?_
    rcases hζ.2 with h2 | h2
    · exact subset_closure ⟨hζ.1, h2⟩
    · refine Metric.mem_closure_iff.2 fun ε hε => ⟨ζ + ((min (ε/2) (1/4) : ℝ) : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
      · have h3 : ‖((min (ε/2) (1/4) : ℝ) : ℂ) * Complex.I‖ ≤ 1/4 := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact min_le_right _ _
        have h4 : ‖ζ‖ = 1/2 := by rw [h2, Complex.norm_real]; norm_num
        linarith [norm_add_le ζ (((min (ε/2) (1/4) : ℝ) : ℂ) * Complex.I)]
      · rw [h2]; simp; exact hε
      · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith [min_le_left (ε/2) (1/4 : ℝ)]
  have h12 : (|(-(1/2) : ℝ)|) < 1 := by norm_num [abs_of_neg]
  have hm0 : ((-(1/2) : ℝ) : ℂ) ∈ s := ⟨by rw [Complex.norm_real]; exact h12, Or.inr rfl⟩
  have hz0 : (fun ζ => 2 * (-Complex.I / el e l n ζ).arg - (el e l n ζ).im + a ζ - b ζ - 2 * (pl e l n ζ).im - 2 * (-(sE ζ)⁻¹).arg - A (ζ, ζ)) ((-(1/2) : ℝ) : ℂ) = 0 := by
    obtain ⟨⟨r, hr, e1⟩, r', hr', e2⟩ := half_pt h h12 (by norm_num)
    show 2 * (-Complex.I / el e l n ((-(1/2) : ℝ) : ℂ)).arg - _ + _ - _ - _ - 2 * (-(sE ((-(1/2) : ℝ) : ℂ))⁻¹).arg - _ = 0
    rw [e1, e2, Complex.arg_ofReal_of_nonneg hr.le, Complex.arg_ofReal_of_nonneg hr'.le, ha0 _ h12, hb0 _ h12, hA3 _ h12, (el_real h h12).2]
    ring
  have hint : ∀ ζ ∈ s, ∃ m : ℤ, (fun ζ => 2 * (-Complex.I / el e l n ζ).arg - (el e l n ζ).im + a ζ - b ζ - 2 * (pl e l n ζ).im - 2 * (-(sE ζ)⁻¹).arg - A (ζ, ζ)) ζ = m * (2 * π) := by
    intro ζ hζ
    have hbz := hsb hζ
    have n1 := hs.ne_zero hbz (hs0 ζ hζ)
    have n2 := Slt.sE_ne hbz (hs0 ζ hζ)
    have dl := (hs.diff.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (one_lt_rn n).le hbz))).hasDerivAt
    have dE := sym_sE.hasDerivAt hbz
    have dF : HasDerivAt (fun v => -Complex.I / el e l n v) (Complex.I * deriv (el e l n) ζ / el e l n ζ ^ 2) ζ := by
      exact ((hasDerivAt_const ζ (-Complex.I)).div dl n1).congr_deriv (by ring)
    have dG : HasDerivAt (fun v => -(sE v)⁻¹) (deriv sE ζ / sE ζ ^ 2) ζ := by
      exact ((dE.inv n2).neg).congr_deriv (by ring)
    have nE := (hb.2 ζ hbz).1
    have nl := (el_deriv h ha (hsc hζ) hbz).1
    have hq : Tendsto (fun ζ' => (-Complex.I / el e l n ζ' - -Complex.I / el e l n ζ) / (-(sE ζ')⁻¹ - -(sE ζ)⁻¹)) (𝓝[≠] ζ)
        (𝓝 ((Complex.I * deriv (el e l n) ζ / el e l n ζ ^ 2) / (deriv sE ζ / sE ζ ^ 2))) := by
      have t1 := dF.tendsto_slope.div dG.tendsto_slope (div_ne_zero nE (pow_ne_zero 2 n2))
      refine t1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      have h9 : v - ζ ≠ 0 := sub_ne_zero.2 hv
      simp only [Pi.div_apply, slope_def_field]
      field_simp
    have hAt : Tendsto (fun ζ' => A (ζ, ζ')) (𝓝[≠] ζ) (𝓝 (A (ζ, ζ))) :=
      (ContinuousAt.comp (f := fun w : ℂ => (ζ, w)) (hA.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hbz, hbz⟩)) (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds
    have k1 : ArgOf (A (ζ, ζ)) ((Complex.I * deriv (el e l n) ζ / el e l n ζ ^ 2) / (deriv sE ζ / sE ζ ^ 2)) := by
      refine argOf_lim ?_ hAt hq (div_ne_zero (div_ne_zero (mul_ne_zero Complex.I_ne_zero nl) (pow_ne_zero 2 n1)) (div_ne_zero nE (pow_ne_zero 2 n2)))
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hbz), mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds (hs0 ζ hζ))] with v v1 v2 v3
      exact hA1 ζ hbz v v2 (hs0 ζ hζ) v3 (Ne.symm v1)
    have n3 : -Complex.I / el e l n ζ ≠ 0 := div_ne_zero (by simp) n1
    have n4 : -(sE ζ)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero n2)
    have a1 := N27_1Fin.argOf_arg n3
    have a2 := N27_1Fin.argOf_inv' (N27_1Fin.argOf_arg n4)
    have k2 := argOf_mul N53_3Fin.Ba.argOf_negI (argOf_mul (argOf_mul a1 a1) (argOf_mul (el_deriv h ha (hsc hζ) hbz) (argOf_mul (argOf_mul a2 a2) (N27_1Fin.argOf_inv' (hb.2 ζ hbz)))))
    have k3 : -Complex.I * ((-Complex.I / el e l n ζ * (-Complex.I / el e l n ζ)) * (deriv (el e l n) ζ * ((-(sE ζ)⁻¹)⁻¹ * (-(sE ζ)⁻¹)⁻¹ * (deriv sE ζ)⁻¹))) =
        (Complex.I * deriv (el e l n) ζ / el e l n ζ ^ 2) / (deriv sE ζ / sE ζ ^ 2) := by
      field_simp
      rw [Complex.I_sq]; ring
    rw [k3] at k2
    obtain ⟨m, hm⟩ := N27_3Fin.argOf_diff k2 k1
    exact ⟨m, by unfold fullTurn at hm; rw [← hm]; ring⟩
  have := zero_of_int hpre hc hint hm0 hz0 (show ζ ∈ s from ⟨h1, Or.inl hi⟩)
  linarith

end IGBlueprint.Lib.N72_5Fin
