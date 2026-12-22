import IGBlueprint.Lib.N27_1FinCap

/-!
# Node 27.1: circle caps with a fixed base, and conformal images of caps

`kcap h d` is the part in `H` of the disk with centre `ih` through the real points `d` and `-d`.
As `h` grows these caps exhaust `H` while the base stays inside a fixed interval.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin

local notation "I" => unitInterval

def kcap (h d : ℝ) : Set ℂ := {z | 0 < z.im ∧ z.re ^ 2 + z.im ^ 2 - 2 * h * z.im < d ^ 2}

/-- angle at the base -/
def alp (h d : ℝ) : ℝ := Real.arctan (h / d)

/-- radius -/
def rad (h d : ℝ) : ℝ := Real.sqrt (h ^ 2 + d ^ 2)

/-- the angle along the arc -/
def phiA (h d t : ℝ) : ℝ := π + alp h d - t * (π + 2 * alp h d)

/-- the circular arc from `-d` to `d` -/
def karc (h d t : ℝ) : ℂ := (h : ℂ) * Complex.I + (rad h d : ℂ) * Complex.exp ((phiA h d t : ℂ) * Complex.I)

section Circle

variable {h d : ℝ} (hh : 0 < h) (hd : 0 < d)
include hh hd

theorem alp_mem : alp h d ∈ Ioo 0 (π / 2) :=
  ⟨Real.arctan_pos.2 (div_pos hh hd), Real.arctan_lt_pi_div_two _⟩

theorem rad_pos : 0 < rad h d := Real.sqrt_pos.2 (by positivity)

theorem rad_cos : rad h d * Real.cos (alp h d) = d ∧ rad h d * Real.sin (alp h d) = h := by
  have h1 : Real.sqrt (1 + (h / d) ^ 2) = rad h d / d := by
    unfold rad
    rw [show 1 + (h / d) ^ 2 = (h ^ 2 + d ^ 2) / d ^ 2 by field_simp; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq hd.le]
  have hr := rad_pos hh hd
  unfold alp
  rw [Real.cos_arctan, Real.sin_arctan, h1]
  constructor <;> field_simp

omit hh hd in
theorem karc_re (t : ℝ) : (karc h d t).re = rad h d * Real.cos (phiA h d t) := by
  unfold karc
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp

omit hh hd in
theorem karc_im (t : ℝ) : (karc h d t).im = h + rad h d * Real.sin (phiA h d t) := by
  unfold karc
  rw [Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  simp

theorem sin_gt {φ : ℝ} (h1 : -alp h d < φ) (h2 : φ < π + alp h d) :
    0 < Real.sin φ + Real.sin (alp h d) := by
  obtain ⟨a1, a2⟩ := alp_mem hh hd
  have e : Real.sin φ + Real.sin (alp h d) =
      2 * Real.sin ((φ + alp h d) / 2) * Real.cos ((φ - alp h d) / 2) := Real.sin_add_sin _ _
  rw [e]
  have h3 : 0 < Real.sin ((φ + alp h d) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h4 : 0 < Real.cos ((φ - alp h d) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  positivity

theorem karc_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < (karc h d t).im := by
  obtain ⟨a1, a2⟩ := alp_mem hh hd
  have hp := Real.pi_pos
  have h3 := sin_gt hh hd (φ := phiA h d t) (by unfold phiA; nlinarith [ht.1, ht.2])
    (by unfold phiA; nlinarith [ht.1, ht.2])
  rw [karc_im]
  have h4 := (rad_cos hh hd).2
  have h5 := mul_pos (rad_pos hh hd) h3
  rw [mul_add, h4] at h5
  linarith

theorem karc_zero : karc h d 0 = ((-d : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := rad_cos hh hd
  apply Complex.ext
  · rw [karc_re, show phiA h d 0 = alp h d + π by unfold phiA; ring, Real.cos_add_pi,
      Complex.ofReal_re]; linarith
  · rw [karc_im, show phiA h d 0 = alp h d + π by unfold phiA; ring, Real.sin_add_pi,
      Complex.ofReal_im]; linarith

theorem karc_one : karc h d 1 = (d : ℂ) := by
  obtain ⟨h1, h2⟩ := rad_cos hh hd
  apply Complex.ext
  · rw [karc_re, show phiA h d 1 = -alp h d by unfold phiA; ring, Real.cos_neg,
      Complex.ofReal_re]; linarith
  · rw [karc_im, show phiA h d 1 = -alp h d by unfold phiA; ring, Real.sin_neg,
      Complex.ofReal_im]; linarith

omit hh hd in
theorem hasDerivAt_karc (t : ℝ) : HasDerivAt (karc h d)
    ((karc h d t - h * Complex.I) * (-(π + 2 * alp h d : ℝ) * Complex.I)) t := by
  have h1 : HasDerivAt (phiA h d) (-(π + 2 * alp h d)) t := by
    unfold phiA
    simpa using ((hasDerivAt_id t).mul_const (π + 2 * alp h d)).const_sub (π + alp h d)
  have h4 := (((h1.ofReal_comp.mul_const Complex.I).cexp).const_mul (rad h d : ℂ)).const_add
    ((h : ℂ) * Complex.I)
  refine h4.congr_deriv ?_
  unfold karc
  push_cast
  ring

omit hh hd in
theorem contDiff_karc {n : WithTop ℕ∞} : ContDiff ℝ n (karc h d) := by
  have h1 : ContDiff ℝ n (fun x : ℝ => ((phiA h d x : ℝ) : ℂ) * Complex.I) := by
    have h2 : ContDiff ℝ n (phiA h d) := contDiff_const.sub (contDiff_id.mul contDiff_const)
    exact (Complex.ofRealCLM.contDiff.comp h2).mul contDiff_const
  exact contDiff_const.add (contDiff_const.mul (Complex.contDiff_exp.comp h1))

omit hh hd in
theorem karc_normSq (hh : 0 < h) (hd : 0 < d) (t : ℝ) :
    (karc h d t).re ^ 2 + (karc h d t).im ^ 2 - 2 * h * (karc h d t).im = d ^ 2 := by
  have h1 : rad h d ^ 2 = h ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
  have h2 := Real.sin_sq_add_cos_sq (phiA h d t)
  rw [karc_re, karc_im]
  linear_combination rad h d ^ 2 * h2 + h1

theorem karc_inj : InjOn (karc h d) I := by
  intro a ha b hb he
  obtain ⟨a1, a2⟩ := alp_mem hh hd
  have hp := Real.pi_pos
  have h1 : Complex.exp ((phiA h d a : ℂ) * Complex.I) = Complex.exp ((phiA h d b : ℂ) * Complex.I) := by
    have hr : (rad h d : ℂ) ≠ 0 := by exact_mod_cast (rad_pos hh hd).ne'
    exact mul_left_cancel₀ hr (add_left_cancel he)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have h2 : phiA h d a = phiA h d b + n * (2 * π) := by
    have h3 : (phiA h d a : ℂ) = phiA h d b + n * (2 * π) := by
      apply mul_right_cancel₀ Complex.I_ne_zero; rw [hn]; ring
    exact_mod_cast h3
  unfold phiA at h2
  have h4 : (b - a) * (π + 2 * alp h d) = n * (2 * π) := by linarith
  have h5 : |b - a| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have h6 : |(n : ℝ)| * (2 * π) < 2 * π := by
    have h7 : |(n : ℝ)| * (2 * π) = |b - a| * (π + 2 * alp h d) := by
      rw [← abs_of_pos (by positivity : 0 < 2 * π), ← abs_mul, ← h4, abs_mul,
        abs_of_pos (by linarith : 0 < π + 2 * alp h d)]
    rw [h7]
    calc |b - a| * (π + 2 * alp h d) ≤ 1 * (π + 2 * alp h d) :=
          mul_le_mul_of_nonneg_right h5 (by linarith)
      _ < 2 * π := by linarith
  have h7 : |(n : ℝ)| < 1 := by by_contra h8; nlinarith [not_lt.1 h8]
  have h8 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h7)
  rw [h8] at h4
  have h9 : (b - a) * (π + 2 * alp h d) = 0 := by rw [h4]; simp
  rcases mul_eq_zero.1 h9 with h10 | h10
  · linarith
  · linarith

theorem karc_smooth : SmoothArc (karc h d) (-d) d := by
  have hder : ∀ t ∈ I, derivWithin (karc h d) I t =
      (karc h d t - h * Complex.I) * (-(π + 2 * alp h d : ℝ) * Complex.I) := fun t ht =>
    (hasDerivAt_karc t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  obtain ⟨a1, a2⟩ := alp_mem hh hd
  have hp := Real.pi_pos
  refine ⟨contDiff_karc.contDiffOn, karc_inj hh hd, karc_zero hh hd, karc_one hh hd,
    fun t ht => karc_mem hh hd ht, ?_, ?_⟩
  · rw [hder 0 ⟨le_rfl, zero_le_one⟩, karc_zero hh hd]
    have : (((-d : ℝ) : ℂ) - h * Complex.I) * (-(π + 2 * alp h d : ℝ) * Complex.I) =
        ((-(h * (π + 2 * alp h d)) : ℝ) : ℂ) + ((d * (π + 2 * alp h d) : ℝ) : ℂ) * Complex.I := by
      push_cast; linear_combination (h : ℂ) * (π + 2 * alp h d) * Complex.I_sq
    rw [this]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    positivity
  · rw [hder 1 ⟨zero_le_one, le_rfl⟩, karc_one hh hd]
    have : ((d : ℂ) - h * Complex.I) * (-(π + 2 * alp h d : ℝ) * Complex.I) =
        ((-(h * (π + 2 * alp h d)) : ℝ) : ℂ) + ((-(d * (π + 2 * alp h d)) : ℝ) : ℂ) * Complex.I := by
      push_cast; linear_combination (h : ℂ) * (π + 2 * alp h d) * Complex.I_sq
    rw [this]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    exact neg_ne_zero.2 (by positivity)

theorem exists_karc {z : ℂ} (hz : 0 < z.im) (he : z.re ^ 2 + z.im ^ 2 - 2 * h * z.im = d ^ 2) :
    ∃ t ∈ I, karc h d t = z := by
  obtain ⟨a1, a2⟩ := alp_mem hh hd
  have hp := Real.pi_pos
  have hr := rad_pos hh hd
  set w := z - h * Complex.I with hw
  have hwn : ‖w‖ = rad h d := by
    have h1 : ‖w‖ ^ 2 = h ^ 2 + d ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hw]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero, Complex.sub_im,
        Complex.mul_im, add_zero]
      nlinarith
    rw [rad, ← h1, Real.sqrt_sq (norm_nonneg _)]
  have hwim : 0 < Real.sin w.arg + Real.sin (alp h d) := by
    have h1 : w.im = rad h d * Real.sin w.arg := by rw [← hwn]; exact (Complex.norm_mul_sin_arg w).symm
    have h2 : w.im = z.im - h := by rw [hw]; simp
    have h3 := (rad_cos hh hd).2
    have h4 : 0 < rad h d * (Real.sin w.arg + Real.sin (alp h d)) := by
      rw [mul_add, h3, ← h1, h2]; linarith
    exact (mul_pos_iff_of_pos_left hr).1 h4
  have key : ∃ ψ : ℝ, ψ ∈ Icc (-alp h d) (π + alp h d) ∧
      Complex.exp ((ψ : ℂ) * Complex.I) = Complex.exp ((w.arg : ℂ) * Complex.I) := by
    by_cases h1 : -alp h d ≤ w.arg
    · exact ⟨w.arg, ⟨h1, by linarith [Complex.arg_le_pi w]⟩, rfl⟩
    · have h1' := not_le.1 h1
      refine ⟨w.arg + 2 * π, ⟨by linarith [Complex.neg_pi_lt_arg w], ?_⟩, ?_⟩
      · by_contra h2
        have h2' := not_le.1 h2
        have e : Real.sin w.arg + Real.sin (alp h d) =
            2 * Real.sin ((w.arg + alp h d) / 2) * Real.cos ((w.arg - alp h d) / 2) :=
          Real.sin_add_sin _ _
        have h3 : Real.sin ((w.arg + alp h d) / 2) ≤ 0 :=
          Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
        have h4 : 0 ≤ Real.cos ((w.arg - alp h d) / 2) :=
          Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Complex.neg_pi_lt_arg w]) (by linarith)
        rw [e] at hwim
        nlinarith
      · push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  obtain ⟨ψ, ⟨hψ1, hψ2⟩, hψ⟩ := key
  have hs : 0 < π + 2 * alp h d := by linarith
  refine ⟨(π + alp h d - ψ) / (π + 2 * alp h d), ⟨div_nonneg (by linarith) hs.le,
    (div_le_one hs).2 (by linarith)⟩, ?_⟩
  have e : phiA h d ((π + alp h d - ψ) / (π + 2 * alp h d)) = ψ := by
    unfold phiA; field_simp; ring
  unfold karc
  rw [e, hψ, ← hwn, Complex.norm_mul_exp_arg_mul_I, hw]; ring

end Circle

theorem kcap_eq (h d : ℝ) : kcap h d = H ∩ Metric.ball ((h : ℂ) * Complex.I) (rad h d) := by
  ext z
  refine and_congr Iff.rfl ?_
  rw [Metric.mem_ball, dist_eq_norm, rad, Real.lt_sqrt (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero, Complex.sub_im,
    Complex.mul_im, add_zero]
  constructor <;> intro h1 <;> nlinarith

theorem isOpen_kcap (h d : ℝ) : IsOpen (kcap h d) := by
  rw [kcap_eq]; exact isOpen_H.inter Metric.isOpen_ball

theorem convex_kcap (h d : ℝ) : Convex ℝ (kcap h d) := by
  rw [kcap_eq]; exact convex_H.inter (convex_ball _ _)

theorem closure_kcap {h d : ℝ} (hh : 0 < h) (hd : 0 < d) :
    closure (kcap h d) = {z | 0 ≤ z.im ∧ z.re ^ 2 + z.im ^ 2 - 2 * h * z.im ≤ d ^ 2} := by
  refine Subset.antisymm (closure_minimal (fun z hz => ⟨le_of_lt hz.1, le_of_lt hz.2⟩) ?_) ?_
  · have h1 : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
    have h2 : IsClosed {z : ℂ | z.re ^ 2 + z.im ^ 2 - 2 * h * z.im ≤ d ^ 2} :=
      isClosed_le (by fun_prop) continuous_const
    exact h1.inter h2
  · intro z hz
    let p : ℂ := (min h d : ℝ) * Complex.I
    have hm : 0 < min h d := lt_min hh hd
    have hre : p.re = 0 := by simp [p]
    have him : p.im = min h d := by simp [p]
    have hp : openSegment ℝ z p ⊆ kcap h d := by
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      have e1 : (a • z + b • p).re = a * z.re := by simp [hre]
      have e2 : (a • z + b • p).im = a * z.im + b * min h d := by simp [him]
      have hb' : b = 1 - a := by linarith
      refine ⟨by rw [e2]; nlinarith [hz.1, mul_pos hb hm, mul_nonneg ha.le hz.1], ?_⟩
      rw [e1, e2, hb']
      have h1 := hz.2
      have h2 : min h d ≤ h := min_le_left _ _
      have h4 : (min h d) ^ 2 - 2 * h * min h d < d ^ 2 := by nlinarith
      have h5 : (a * z.re) ^ 2 ≤ a * z.re ^ 2 := by nlinarith [sq_nonneg z.re]
      have h6 : (a * z.im + (1 - a) * min h d) ^ 2 ≤ a * z.im ^ 2 + (1 - a) * (min h d) ^ 2 := by
        nlinarith [mul_nonneg ha.le (by linarith : 0 ≤ 1 - a), sq_nonneg (z.im - min h d),
          mul_nonneg (mul_nonneg ha.le (by linarith : 0 ≤ 1 - a)) (sq_nonneg (z.im - min h d))]
      nlinarith
    have : z ∈ closure (openSegment ℝ z p) := by
      rw [closure_openSegment]; exact left_mem_segment ℝ _ _
    exact closure_mono hp this

theorem kcap_region {h d : ℝ} (hh : 0 < h) (hd : 0 < d) : CapRegion (-d) d (karc h d) (kcap h d) := by
  have hcl := closure_kcap hh hd
  refine ⟨karc_smooth hh hd, neg_lt_zero.2 hd, hd, isOpen_kcap h d,
    ⟨⟨((min h d : ℝ) : ℂ) * Complex.I, ?_⟩, (convex_kcap h d).isPreconnected⟩, fun z hz => hz.1, ?_,
    ?_, ?_⟩
  · have hm : 0 < min h d := lt_min hh hd
    refine ⟨by simpa using hm, ?_⟩
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_self, Complex.mul_im, add_zero]
    nlinarith [min_le_left h d]
  · refine (Metric.isCompact_of_isClosed_isBounded isClosed_closure ?_)
    have h1 : Bornology.IsBounded (kcap h d) := by
      rw [kcap_eq]; exact Metric.isBounded_ball.subset inter_subset_right
    exact h1.closure
  · rw [hcl]
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with h3 | h3
      · refine Or.inr ⟨z.re, ?_, Complex.ext rfl (by simpa using h3)⟩
        rw [← h3] at h2
        have h4 : z.re ^ 2 ≤ d ^ 2 := by nlinarith
        exact abs_le.1 (abs_le_of_sq_le_sq h4 hd.le)
      · rcases eq_or_lt_of_le h2 with h4 | h4
        · obtain ⟨t, ht, he⟩ := exists_karc hh hd h3 h4
          exact Or.inl (Or.inr ⟨t, ht, he⟩)
        · exact Or.inl (Or.inl ⟨h3, h4⟩)
    · rintro ((hz | ⟨t, ht, rfl⟩) | ⟨x, hx, rfl⟩)
      · exact ⟨le_of_lt hz.1, le_of_lt hz.2⟩
      · refine ⟨?_, (karc_normSq hh hd t).le⟩
        rcases eq_or_lt_of_le ht.1 with h0 | h0
        · rw [← h0, karc_zero hh hd]; simp
        · rcases eq_or_lt_of_le ht.2 with h1 | h1
          · rw [h1, karc_one hh hd]; simp
          · exact (karc_mem hh hd ⟨h0, h1⟩).le
      · refine ⟨by simp, ?_⟩
        simp only [Complex.ofReal_re, Complex.ofReal_im]
        nlinarith [hx.1, hx.2]
  · rw [Set.disjoint_left]
    rintro _ hz ⟨t, -, rfl⟩
    exact absurd (karc_normSq hh hd t) hz.2.ne

theorem kcap_mono {h h' d d' : ℝ} (hh : 0 < h) (hhh : h ≤ h') (hd : 0 < d) (hdd : d < d') :
    closure (kcap h d) ⊆ kcap h' d' ∪ Complex.ofReal '' Ioo (-d') d' := by
  rw [closure_kcap hh hd]
  rintro z ⟨h1, h2⟩
  have h5 : d ^ 2 < d' ^ 2 := by nlinarith
  rcases eq_or_lt_of_le h1 with h3 | h3
  · refine Or.inr ⟨z.re, ?_, Complex.ext rfl (by simpa using h3)⟩
    rw [← h3] at h2
    have h4 : z.re ^ 2 < d' ^ 2 := by nlinarith
    exact abs_lt.1 (abs_lt_of_sq_lt_sq h4 (hd.trans hdd).le)
  · exact Or.inl ⟨h3, by nlinarith⟩

/-- The caps exhaust the half-plane. -/
theorem kcap_exhaust {z : ℂ} (hz : 0 < z.im) (d : ℝ) : ∃ n₀ : ℝ, ∀ h, n₀ ≤ h → z ∈ kcap h d := by
  refine ⟨(z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im), fun h hh => ⟨hz, ?_⟩⟩
  rw [div_le_iff₀ (by linarith)] at hh
  nlinarith [sq_nonneg d]

end IGBlueprint.Lib.N27_1Fin
