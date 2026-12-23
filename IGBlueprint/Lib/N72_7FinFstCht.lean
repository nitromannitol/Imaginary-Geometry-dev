import IGBlueprint.Lib.N72_7FinFstTrn
import IGBlueprint.Lib.N72_7FinClr

/-!
# Node 72.7, `StartStep`: the chart of the start

`mm x R` takes the half-plane to the half disc (`mE`), then to a small half disc of radius `R`, then to the turns (`tT`). These are the clauses of `Start` on the chart alone.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped ComplexConjugate Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Fst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin IGBlueprint.Lib.N72_5Fin IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Nest
open IGBlueprint.Lib.N72_0Fin.Loj (op op_im)

variable {U : CircleWord} {x R : ℝ} {y : ℂ}

/-- **The chart of the start.** -/
def mm (x R : ℝ) : SphereMap := fun z => pt (tT x (R * mE z))

theorem scl_le (hR : 0 < R) {ζ : ℂ} (h : ‖ζ‖ ≤ 1) : ‖(R * ζ : ℂ)‖ ≤ R := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]; exact mul_le_of_le_one_right hR.le h

theorem scl_im (hR : 0 < R) {ζ : ℂ} (h : 0 ≤ ζ.im) : 0 ≤ (R * ζ : ℂ).im := by rw [Complex.im_ofReal_mul]; exact mul_nonneg hR.le h

section
variable (hR : 0 < R) (hR1 : 8 * R < 1)
include hR hR1

theorem mE_in {z : Sph} (hz : z ∈ closure half) : (R * mE z : ℂ) ∈ {y : ℂ | 0 ≤ y.im ∧ ‖y‖ < 1} :=
  ⟨scl_im hR (mE_mem hz).1, (scl_le hR (mE_mem hz).2).trans_lt (by linarith)⟩

theorem mm_cont : ContinuousOn (mm x R) (closure half) :=
  OnePoint.continuous_coe.comp_continuousOn ((tT_diff x).continuousOn.comp (continuousOn_const.mul mE_cont) fun _ hz =>
    mem_ball_zero_iff.2 (mE_in hR hR1 hz).2)

theorem mm_inj : InjOn (mm x R) (closure half) := fun z hz z' hz' h => by
  have h1 := tT_inj x (mE_in hR hR1 hz) (mE_in hR hR1 hz') (OnePoint.coe_injective h)
  exact mE_inj hz hz' (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hR.ne') h1)

theorem mm_sub : mm x R '' half ⊆ half := by
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  obtain ⟨h1, h2, -⟩ := mE_open (z := z) hz
  refine ⟨_, tT_up ?_ ?_, rfl⟩
  · rw [Complex.im_ofReal_mul]; exact mul_pos hR h1
  · exact (scl_le hR h2.le).trans_lt (by linarith)

theorem mm_diff {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ (localCoord (mm x R)) z := by
  have h1 : (R * mE (pt z) : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (mE_in hR hR1 (N4_5.pt_mem_closure_half hz.le)).2
  exact ((tT_diff x).differentiableAt (isOpen_ball.mem_nhds h1)).comp (f := fun v : ℂ => (R * mE (pt v) : ℂ)) z ((mE_diff hz).const_mul _)

theorem mm_ext : Extended (mm x R) half (mm x R '' half) := by
  have hc := mm_cont (x := x) hR hR1
  have ho : IsOpen (mm x R '' half) := N47_2Fin.open_image N1_1.isOpen_half N17_2Comp.pole_not_mem_half ((mm_inj hR hR1).mono subset_closure)
    fun _ hz => ⟨OnePoint.coe_ne_infty _, mm_diff hR hR1 (N59_2Fin.mem_half.1 hz)⟩
  exact ⟨⟨N1_2.isRegion_half, ⟨ho, N1_2.isRegion_half.2.image _ (hc.mono subset_closure)⟩, ((mm_inj hR hR1).mono subset_closure).bijOn_image,
    hc.mono subset_closure, fun z hz _ => mm_diff hR hR1 (N59_2Fin.mem_half.1 hz)⟩, hc⟩

theorem mm_small {δ : ℝ} (h : R < δ) : mm x R '' closure half ⊆ pt '' ball 0 δ := by
  rintro _ ⟨z, hz, rfl⟩
  have h1 := scl_le hR (mE_mem hz).2
  exact ⟨_, mem_ball_zero_iff.2 (((tT_le (x := x) (h1.trans (by linarith))).trans h1).trans_lt h), rfl⟩

omit hR hR1 in
theorem mE_sE' {ζ : ℂ} (h : ζ ∈ cdisk 1) (h1 : ‖ζ‖ < 1) : mm x R (pt (sE ζ)) = pt (tT x (R * ζ)) := by unfold mm; rw [mE_sE h h1]

omit hR hR1 in
theorem mm_zero : mm x R (pt 0) = pt 0 := by
  have h1 : sE 0 = 0 := by rw [sE_eq, zero_div]
  have h := mE_sE' (x := x) (R := R) (ζ := 0) ⟨by simp, by simp⟩ (by simp)
  rwa [h1, mul_zero, tT_zero] at h

omit hR hR1 in
/-- The real points near `0`. -/
theorem real_ee {v : ℝ} (hv : |v| ≤ 2 / 5) : ∃ t : ℝ, |t| ≤ 1 / 2 ∧ ee t = v ∧ mE (realPt v) = (t : ℂ) := by
  have h12 : ee (1 / 2) = 2 / 5 := by unfold ee; norm_num
  obtain ⟨t, ht, he⟩ := ee_surj (abs_nonneg v) (hv.trans_lt (by norm_num))
  have ht2 : t ≤ 1 / 2 := (ee_le ht.1 (by norm_num) ht.2 (by norm_num)).1 (by rw [he, h12]; exact hv)
  have key : ∀ s : ℝ, |s| ≤ 1 / 2 → mE (realPt (ee s)) = (s : ℂ) := fun s hs => by
    have h1 : sE (s : ℂ) = ((ee s : ℝ) : ℂ) := by rw [sE_eq]; unfold ee; push_cast; rfl
    have hn : ‖(s : ℂ)‖ < 1 := by rw [Complex.norm_real]; exact hs.trans_lt (by norm_num)
    show mE (pt _) = _
    rw [← h1]; exact mE_sE ⟨by simp, hn.le⟩ hn
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h] at he
    exact ⟨t, by rwa [abs_of_nonneg ht.1], he, by rw [← he]; exact key t (by rwa [abs_of_nonneg ht.1])⟩
  · rw [abs_of_nonpos h] at he
    have he' : ee (-t) = v := by unfold ee at he ⊢; rw [neg_sq, neg_div, he, neg_neg]
    exact ⟨-t, by rwa [abs_neg, abs_of_nonneg ht.1], he', by rw [← he']; exact key (-t) (by rwa [abs_neg, abs_of_nonneg ht.1])⟩

omit hR hR1 in
theorem tT_mono : StrictMonoOn (fun t : ℝ => (tT x t).re) {t | |t| < 1} := by
  have hS : Sym 1 (tT x) := ⟨one_pos, tT_diff x, fun y hy y' hy' h => ?_, fun t ht => tT_real ht, fun y hy h => tT_up h (mem_ball_zero_iff.1 hy), tT_zero x⟩
  · exact hS.strictMono
  · have h1 := tT_exp (U := U0) (x := x) (R := 1) rfl (mem_ball_zero_iff.1 hy)
    rw [h, tT_exp (U := U0) rfl (mem_ball_zero_iff.1 hy')] at h1
    have hd : ∀ {w : ℂ}, ‖w‖ < 1 → w - conj (zP x) ≠ 0 := fun hw e => by
      rw [sub_eq_zero.1 e] at hw; exact absurd hw (not_lt.2 (zP_conj_norm x))
    have h2 : (op U0 x 1).poleImage * (y' - zP x) / (y' - conj (zP x)) = (op U0 x 1).poleImage * (y - zP x) / (y - conj (zP x)) := h1
    rw [mul_div_assoc, mul_div_assoc] at h2
    have h3 := mul_left_cancel₀ (pole_ne_zero (z0 U0 x 1)) h2
    rw [div_eq_div_iff (hd (mem_ball_zero_iff.1 hy')) (hd (mem_ball_zero_iff.1 hy))] at h3
    have h4 : (y - y') * (zP x - conj (zP x)) = 0 := by linear_combination -h3
    have h5 : zP x - conj (zP x) ≠ 0 := by
      have : zP x - conj (zP x) = 2 * Complex.I := by unfold zP; apply Complex.ext <;> simp; norm_num
      rw [this]; simp
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right h5)

theorem mm_real : ∃ μ : ℝ → ℝ, StrictMonoOn μ (Icc (-(2 / 5)) (2 / 5)) ∧ ∀ v ∈ Icc (-(2 / 5) : ℝ) (2 / 5), mm x R (realPt v) = realPt (μ v) := by
  refine ⟨fun v => (tT x (R * mE (realPt v))).re, fun v hv v' hv' h => ?_, fun v hv => ?_⟩
  · obtain ⟨t, ht, e, h1⟩ := real_ee (abs_le.2 hv)
    obtain ⟨t', ht', e', h1'⟩ := real_ee (abs_le.2 hv')
    dsimp only
    have hs : ∀ {s : ℝ}, |s| ≤ 1 / 2 → |R * s| < 1 := fun hs => by rw [abs_mul, abs_of_pos hR]; nlinarith [abs_nonneg R]
    have htt : t < t' := by
      by_contra hc
      have h2 : qq sE t' ≤ qq sE t := (sym_sE.strictMono.le_iff_le (show |t'| < 1 by linarith) (show |t| < 1 by linarith)).2 (not_lt.1 hc)
      unfold qq at h2
      rw [sE_real, sE_real, e, e'] at h2
      linarith
    rw [h1, h1', ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    exact tT_mono (hs ht) (hs ht') (mul_lt_mul_of_pos_left htt hR)
  · obtain ⟨t, ht, e, h1⟩ := real_ee (abs_le.2 hv)
    unfold mm realPt
    refine congrArg pt (Complex.ext (by simp) ?_)
    rw [Complex.ofReal_im]
    show (tT x (R * mE (realPt v))).im = 0
    rw [h1, ← Complex.ofReal_mul]
    exact tT_real (by rw [abs_mul, abs_of_pos hR]; nlinarith [abs_nonneg t])

/-- What is near `0` in turns comes from near `0`. -/
theorem mm_pull (hx : x ∈ Icc (0 : ℝ) 1) {c : ℂ} (hc : ‖c‖ < R / 200) (hi : 0 ≤ c.im) :
    ∃ ζ ∈ cdisk 1, ‖ζ‖ < 1 / 4 ∧ (R * ζ : ℂ) = (op U0 x R).inv (Complex.exp (2 * π * Complex.I * c)) ∧ mm x R (pt (sE ζ)) = pt c := by
  obtain ⟨h1, h2, h3⟩ := tT_inv (U := U0) (x := x) rfl hx hR hR1 hc hi
  set v := (op U0 x R).inv (Complex.exp (2 * π * Complex.I * c)) with hv
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have e : (R * (((R⁻¹ : ℝ) : ℂ) * v) : ℂ) = v := by push_cast; field_simp
  have h4 : ‖(((R⁻¹ : ℝ) : ℂ) * v)‖ < 1 / 4 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hR).le, inv_mul_eq_div, div_lt_iff₀ hR]; linarith
  have h5 : ((R⁻¹ : ℝ) : ℂ) * v ∈ cdisk 1 := ⟨by rw [Complex.im_ofReal_mul]; exact mul_nonneg (inv_pos.2 hR).le h2, by linarith⟩
  exact ⟨_, h5, h4, e, by rw [mE_sE' h5 (by linarith), e, h3]⟩

theorem mm_onto (hx : x ∈ Icc (0 : ℝ) 1) (c : ℂ) (hi : 0 ≤ c.im) (hc : ‖c‖ < R / 200) : pt c ∈ mm x R '' closure half := by
  obtain ⟨ζ, h1, h2, -, h3⟩ := mm_pull hR hR1 hx hc hi
  refine ⟨_, ?_, h3⟩
  have h4 := kE_maps h1
  unfold kE at h4
  rwa [ite_eq_right fun e => by rw [e, Complex.norm_I] at h2; norm_num at h2] at h4

theorem mm_near (hx : x ∈ Icc (0 : ℝ) 1) (z : Sph) (hz : z ∈ closure half) (c : ℂ) (hc : ‖c‖ < R / 200) (h : mm x R z = pt c) : ∃ ζ : ℂ, z = pt ζ ∧ ‖ζ‖ < 2 / 5 := by
  have hi : 0 ≤ c.im := by
    have h1 : tT x (R * mE z) = c := OnePoint.coe_injective h
    have h2 := mE_in hR hR1 hz
    rw [← h1]
    rcases h2.1.eq_or_lt with h3 | h3
    · have e : (R * mE z : ℂ) = (((R * mE z : ℂ).re : ℝ) : ℂ) := Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact h3.symm)
      rw [e]; exact (tT_real ((Complex.abs_re_le_norm _).trans_lt h2.2)).ge
    · exact (tT_up h3 h2.2).le
  obtain ⟨ζ, h1, h2, -, h3⟩ := mm_pull hR hR1 hx hc hi
  have h4 := kE_maps h1
  unfold kE at h4
  rw [ite_eq_right fun e => by rw [e, Complex.norm_I] at h2; norm_num at h2] at h4
  refine ⟨sE ζ, mm_inj hR hR1 hz h4 (h.trans h3.symm), ?_⟩
  have h5 : 15 / 16 ≤ ‖1 + ζ ^ 2‖ := by
    have h6 := norm_sub_norm_le (1 : ℂ) (-ζ ^ 2)
    rw [norm_one, norm_neg, norm_pow, sub_neg_eq_add] at h6
    nlinarith [norm_nonneg ζ]
  rw [sE_eq, norm_div, div_lt_iff₀ (by linarith)]
  linarith

end

end IGBlueprint.Lib.N72_7Fin.Fst
