import IGBlueprint.Lib.N24_1OpeningGeom
import IGBlueprint.Lib.SchrammWilson
import InteractingSLE.Impl.ForceBoundaryData
import InteractingSLE.Frozen.Spec.existsUnique_isBoundedHarmonicExtension_forceBoundaryData
import LQGMetric.Complex.HarmonicComp

/-! # Node 24.1: Exact target difference `d_0` and Schramm–Wilson chart identity

1. `mob_eq_opening_inv`: `SW.mob o.z.im o.z.re o.poleImage v = o.inv v` for `v ≠ o.poleImage`,
   and `SW.mobInv o.z.im o.z.re o.poleImage w = o.f w` for `w ≠ star o.z`.
2. `targetDiff a_str b a_t w`: the exact target difference function (IG.tex eq. `(eq:targetdifference)`),
   using the vertical-ray branches `I * (w - a_t)` and `-I * (w - star a_t)` so that:
   - it vanishes identically on `ℝ` (`targetDiff_real`);
   - it is odd under complex conjugation (`targetDiff_star`);
   - it is harmonic on `ball 0 a_t.im`.
3. `initial_diff_eq_targetDiff`: for every valid opening `o` and `0 < q`, on `hCap (3 * o.R)`,
   `o.a.harmonic q C (o.f w) + o.correction q b w - o.calibration q b C - o.word.mean q w =
     targetDiff (o.a.strength q) b o.z w`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_1

open IGBlueprint IGBlueprint.Lib.SW

/-! ### Pointwise match between `SW.mob` and `Opening.inv` / `Opening.f` -/

theorem mob_eq_opening_inv (o : Opening) {v : ℂ} (hv : v ≠ o.poleImage) :
    SW.mob o.z.im o.z.re o.poleImage v = o.inv v := by
  have h1 : o.poleImage - v ≠ 0 := sub_ne_zero.2 hv.symm
  have h2 : v - o.poleImage ≠ 0 := sub_ne_zero.2 hv
  set xr : ℂ := (o.z.re : ℂ)
  set yi : ℂ := (o.z.im : ℂ)
  have hz : o.z = xr + yi * I := by apply Complex.ext <;> simp [xr, yi]
  have hzs : star o.z = xr - yi * I := by apply Complex.ext <;> simp [xr, yi]
  unfold SW.mob Opening.inv
  change yi * (I * (o.poleImage + v) / (o.poleImage - v)) + xr =
    (v * star o.z - o.poleImage * o.z) / (v - o.poleImage)
  rw [hzs, hz]
  field_simp [h1, h2]
  ring

theorem mobInv_eq_opening_f (o : Opening) (hz_im : o.z.im ≠ 0) {w : ℂ} (hw : w ≠ star o.z) :
    SW.mobInv o.z.im o.z.re o.poleImage w = o.f w := by
  set xr : ℂ := (o.z.re : ℂ)
  set yi : ℂ := (o.z.im : ℂ)
  have hyi : yi ≠ 0 := Complex.ofReal_ne_zero.2 hz_im
  have hz : o.z = xr + yi * I := by apply Complex.ext <;> simp [xr, yi]
  have hzs : star o.z = xr - yi * I := by apply Complex.ext <;> simp [xr, yi]
  have hden : w - star o.z ≠ 0 := sub_ne_zero.2 hw
  have hden' : w - xr + I * yi ≠ 0 := by
    convert hden using 1; rw [hzs]; ring
  unfold SW.mobInv Opening.f
  change o.poleImage * (((w - xr) / yi - I) / ((w - xr) / yi + I)) =
    o.poleImage * (w - o.z) / (w - star o.z)
  rw [hzs, hz]
  field_simp [hden, hden', hyi]
  ring

/-! ### The target difference function `targetDiff` -/

/-- The exact difference between radial and chordal means in the half-plane chart,
using the vertical upward ray from `a_t` as branch cut so it is smooth on `ball 0 a_t.im`
and vanishes identically on `ℝ`. -/
def targetDiff (a_str b : ℝ) (a_t w : ℂ) : ℝ :=
  a_str * (Complex.arg (I * (w - a_t)) + Complex.arg (-I * (w - star a_t))) +
    b * Real.log (‖w - a_t‖ / ‖w - star a_t‖)

theorem re_I_mul_sub_pos {a_t w : ℂ} (h : w.im < a_t.im) :
    0 < (I * (w - a_t)).re := by
  simp [Complex.mul_re]; linarith

theorem re_neg_I_mul_sub_star_pos {a_t w : ℂ} (h : -a_t.im < w.im) :
    0 < (-I * (w - star a_t)).re := by
  simp [Complex.mul_re]; linarith

theorem targetDiff_real (a_str b : ℝ) {a_t : ℂ} (ha : 0 < a_t.im) (x : ℝ) :
    targetDiff a_str b a_t (x : ℂ) = 0 := by
  have hstar : -I * ((x : ℂ) - star a_t) = star (I * ((x : ℂ) - a_t)) := by
    apply Complex.ext <;> simp
  have hre : 0 < (I * ((x : ℂ) - a_t)).re := re_I_mul_sub_pos (by simpa using ha)
  have hnotneg : ¬ (I * ((x : ℂ) - a_t)).re ≤ 0 := not_le.2 hre
  have harg_conj : Complex.arg (star (I * ((x : ℂ) - a_t))) = -Complex.arg (I * ((x : ℂ) - a_t)) := by
    rw [Complex.star_def, Complex.arg_conj]
    rw [if_neg]
    intro h
    have hre_neg : (I * ((x : ℂ) - a_t)).re ≤ 0 := by
      have := Complex.arg_eq_pi_iff.1 h
      exact this.1.le
    exact hnotneg hre_neg
  have hnorm_eq : ‖(x : ℂ) - star a_t‖ = ‖(x : ℂ) - a_t‖ := by
    have : (x : ℂ) - star a_t = star ((x : ℂ) - a_t) := by simp
    rw [this, norm_star]
  have hne : ‖(x : ℂ) - a_t‖ ≠ 0 := norm_ne_zero_iff.2 fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  unfold targetDiff
  rw [hstar, harg_conj, add_neg_cancel, mul_zero, zero_add, hnorm_eq, div_self hne, Real.log_one, mul_zero]

theorem targetDiff_star (a_str b : ℝ) {a_t : ℂ} (ha : 0 < a_t.im) {w : ℂ}
    (hw : |w.im| < a_t.im) :
    targetDiff a_str b a_t (star w) = -targetDiff a_str b a_t w := by
  have hw1 : w.im < a_t.im := (abs_lt.1 hw).2
  have hw2 : -a_t.im < w.im := (abs_lt.1 hw).1
  have h1 : I * (star w - a_t) = star (-I * (w - star a_t)) := by apply Complex.ext <;> simp
  have h2 : -I * (star w - star a_t) = star (I * (w - a_t)) := by apply Complex.ext <;> simp
  have hre1 : 0 < (I * (w - a_t)).re := re_I_mul_sub_pos hw1
  have hre2 : 0 < (-I * (w - star a_t)).re := re_neg_I_mul_sub_star_pos hw2
  have hconj {u : ℂ} (hu : 0 < u.re) : Complex.arg (star u) = -Complex.arg u := by
    rw [Complex.star_def, Complex.arg_conj, if_neg]
    intro h; linarith [(Complex.arg_eq_pi_iff.1 h).1]
  have hn1 : ‖star w - a_t‖ = ‖w - star a_t‖ := by
    have : star w - a_t = star (w - star a_t) := by simp
    rw [this, norm_star]
  have hn2 : ‖star w - star a_t‖ = ‖w - a_t‖ := by
    have : star w - star a_t = star (w - a_t) := by simp
    rw [this, norm_star]
  unfold targetDiff
  rw [h1, h2, hconj hre2, hconj hre1, hn1, hn2, ← inv_div, Real.log_inv]
  ring

theorem harmonicOnNhd_targetDiff (a_str b : ℝ) {a_t : ℂ} (ha : 0 < a_t.im) :
    Harmonic (Metric.ball (0 : ℂ) a_t.im) (targetDiff a_str b a_t) := by
  have h1 : DifferentiableOn ℂ (fun w => Complex.log (I * (w - a_t))) (Metric.ball (0 : ℂ) a_t.im) := by
    intro w hw
    have hwim : w.im < a_t.im := (Complex.im_le_norm w).trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw)
    have hslit : I * (w - a_t) ∈ slitPlane := Or.inl (re_I_mul_sub_pos hwim)
    exact ((Complex.differentiableAt_log hslit).comp w
      ((differentiableAt_id.sub (differentiableAt_const a_t)).const_mul I)).differentiableWithinAt
  have h2 : DifferentiableOn ℂ (fun w => Complex.log (-I * (w - star a_t))) (Metric.ball (0 : ℂ) a_t.im) := by
    intro w hw
    have hwim : -a_t.im < w.im := by
      have h := (Complex.abs_im_le_norm w).trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw)
      exact (abs_lt.1 h).1
    have hslit : -I * (w - star a_t) ∈ slitPlane := Or.inl (re_neg_I_mul_sub_star_pos hwim)
    exact ((Complex.differentiableAt_log hslit).comp w
      ((differentiableAt_id.sub (differentiableAt_const (star a_t))).const_mul (-I))).differentiableWithinAt
  have heq : EqOn (targetDiff a_str b a_t) (fun w =>
      a_str * ((Complex.log (I * (w - a_t))).im + (Complex.log (-I * (w - star a_t))).im) +
      b * ((Complex.log (I * (w - a_t))).re - (Complex.log (-I * (w - star a_t))).re))
      (Metric.ball (0 : ℂ) a_t.im) := by
    intro w hw
    have habs : |w.im| < a_t.im := (Complex.abs_im_le_norm w).trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw)
    have hn1 : ‖w - a_t‖ ≠ 0 := norm_ne_zero_iff.2 fun h => by
      have := congrArg Complex.im h; simp at this; linarith [(abs_lt.1 habs).2]
    have hn2 : ‖w - star a_t‖ ≠ 0 := norm_ne_zero_iff.2 fun h => by
      have := congrArg Complex.im h; simp at this; linarith [(abs_lt.1 habs).1]
    unfold targetDiff
    simp only [Complex.log_im, Complex.log_re, norm_mul, Complex.norm_I, norm_neg, one_mul]
    rw [Real.log_div hn1 hn2]
  intro w hw
  have hharm : InnerProductSpace.HarmonicAt (fun w =>
      a_str * ((Complex.log (I * (w - a_t))).im + (Complex.log (-I * (w - star a_t))).im) +
      b * ((Complex.log (I * (w - a_t))).re - (Complex.log (-I * (w - star a_t))).re)) w := by
    have ha1 := h1.analyticOnNhd isOpen_ball w hw
    have ha2 := h2.analyticOnNhd isOpen_ball w hw
    exact ((ha1.harmonicAt_im.add ha2.harmonicAt_im).const_smul (c := a_str)).add
      ((ha1.harmonicAt_re.sub ha2.harmonicAt_re).const_smul (c := b))
  exact (InnerProductSpace.harmonicAt_congr_nhds
    (Eventually.mono (isOpen_ball.mem_nhds hw) fun u hu => heq hu)).2 hharm

/-! ### Exact initial mean difference on `hCap (3 * o.R)` -/

/-- Exact formula for `o.lift` and `o.dlift` on `ball 0 (3 * o.R)` in terms of `Complex.log`. -/
theorem opening_lift_dlift_formula {o : Opening} (hR : 0 < o.R) (hz : 8 * o.R < o.z.im) :
    let B := Metric.ball (0 : ℂ) (3 * o.R)
    let g₁ := fun w : ℂ => Complex.log (I * (w - o.z)) - Complex.log (-I * (w - star o.z))
    let g₂ := fun w : ℂ => -2 * Complex.log (-I * (w - star o.z))
    EqOn o.lift (fun w => (o.a.w : ℂ) * I + g₁ w - g₁ 0) B ∧
    EqOn o.dlift (fun w => (Real.log ‖deriv o.f 0‖ : ℂ) + ((o.a.w : ℂ) + (π : ℂ) / 2) * I + g₂ w - g₂ 0) B := by
  intro B g₁ g₂
  have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz; linarith
  have hB_pre : IsPreconnected B := (convex_ball (0 : ℂ) (3 * o.R)).isPreconnected
  have h0B : (0 : ℂ) ∈ B := mem_ball_self (by positivity)
  have hslit1 : ∀ w ∈ B, I * (w - o.z) ∈ slitPlane := fun w hw => Or.inl (re_I_mul_sub_pos
    ((Complex.im_le_norm w).trans_lt (by have h1 : ‖w‖ < 3 * o.R := mem_ball_zero_iff.1 hw; linarith)))
  have hslit2 : ∀ w ∈ B, -I * (w - star o.z) ∈ slitPlane := fun w hw => Or.inl (re_neg_I_mul_sub_star_pos
    (by have h := (Complex.abs_im_le_norm w).trans_lt (mem_ball_zero_iff.1 hw); linarith [(abs_lt.1 h).1]))
  have hg1_diff : DifferentiableOn ℂ g₁ B := fun w hw => by
    have h1 : DifferentiableAt ℂ (fun u => Complex.log (I * (u - o.z))) w :=
      (Complex.differentiableAt_log (hslit1 w hw)).comp w
        ((differentiableAt_id.sub (differentiableAt_const o.z)).const_mul I)
    have h2 : DifferentiableAt ℂ (fun u => Complex.log (-I * (u - star o.z))) w :=
      (Complex.differentiableAt_log (hslit2 w hw)).comp w
        ((differentiableAt_id.sub (differentiableAt_const (star o.z))).const_mul (-I))
    exact (h1.sub h2).differentiableWithinAt
  have hg2_diff : DifferentiableOn ℂ g₂ B := fun w hw =>
    (((Complex.differentiableAt_log (hslit2 w hw)).comp w
      ((differentiableAt_id.sub (differentiableAt_const (star o.z))).const_mul (-I))).const_mul (-2)).differentiableWithinAt
  have hne1 : ∀ w ∈ B, I * (w - o.z) ≠ 0 := fun w hw => Complex.slitPlane_ne_zero (hslit1 w hw)
  have hne2 : ∀ w ∈ B, -I * (w - star o.z) ≠ 0 := fun w hw => Complex.slitPlane_ne_zero (hslit2 w hw)
  have hfz : ∀ w ∈ B, Complex.exp ((o.a.w : ℂ) * I + g₁ w - g₁ 0) = o.f w := by
    intro w hw
    rw [Complex.exp_sub, Complex.exp_add]
    have hws : w - star o.z ≠ 0 := fun h => hne2 w hw (by rw [h, mul_zero])
    have he1 : Complex.exp (g₁ w) = -(w - o.z) / (w - star o.z) := by
      dsimp only [g₁]
      rw [Complex.exp_sub, Complex.exp_log (hne1 w hw), Complex.exp_log (hne2 w hw),
        div_eq_div_iff (hne2 w hw) hws]
      ring
    have he0 : Complex.exp (g₁ 0) = -(o.z / star o.z) := by
      dsimp only [g₁]
      rw [Complex.exp_sub, Complex.exp_log (hne1 0 h0B), Complex.exp_log (hne2 0 h0B),
        ← neg_div, div_eq_div_iff (hne2 0 h0B) (star_ne_zero.2 hz0)]
      ring
    rw [he1, he0]
    unfold Opening.f Opening.poleImage cis
    have hne0 : -(o.z / star o.z) ≠ 0 := neg_ne_zero.2 (div_ne_zero hz0 (star_ne_zero.2 hz0))
    field_simp [hz0, star_ne_zero.2 hz0, hws, hne0]
  have hdf0_spec := (opening_log_specs o hR hz).2
  have hdf0 : Complex.exp ((Real.log ‖deriv o.f 0‖ : ℂ) + ((o.a.w : ℂ) + (π : ℂ) / 2) * I) = deriv o.f 0 := by
    rw [← hdf0_spec.2.1]
    exact hdf0_spec.2.2 0 h0B
  have hderiv_f : ∀ w ∈ B, deriv o.f w = o.poleImage * (o.z - star o.z) / (w - star o.z) ^ 2 := by
    intro w hw
    have hws : w - star o.z ≠ 0 := fun h => hne2 w hw (by rw [h, mul_zero])
    exact (hasDerivAt_f o hws).deriv
  have hdfz : ∀ w ∈ B, Complex.exp ((Real.log ‖deriv o.f 0‖ : ℂ) + ((o.a.w : ℂ) + (π : ℂ) / 2) * I + g₂ w - g₂ 0) = deriv o.f w := by
    intro w hw
    rw [Complex.exp_sub, Complex.exp_add, hdf0]
    have he2 : ∀ u ∈ B, Complex.exp (g₂ u) = -1 / (u - star o.z) ^ 2 := by
      intro u hu
      dsimp only [g₂]
      rw [show (-2 : ℂ) * Complex.log (-I * (u - star o.z)) = -(2 * Complex.log (-I * (u - star o.z))) by ring,
        Complex.exp_neg, show (2 : ℂ) * Complex.log (-I * (u - star o.z)) = ((2 : ℕ) : ℂ) * Complex.log (-I * (u - star o.z)) by norm_num,
        Complex.exp_nat_mul, Complex.exp_log (hne2 u hu)]
      have hus : u - star o.z ≠ 0 := fun h => hne2 u hu (by rw [h, mul_zero])
      rw [mul_pow, neg_sq, I_sq, neg_one_mul]
      have hsq : -((u - star o.z) ^ 2) ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2 hus)
      rw [inv_eq_one_div, div_eq_div_iff hsq (pow_ne_zero 2 hus)]; ring
    rw [he2 w hw, he2 0 h0B, hderiv_f w hw, hderiv_f 0 h0B]
    have hws : w - star o.z ≠ 0 := fun h => hne2 w hw (by rw [h, mul_zero])
    have hs0 : star o.z ≠ 0 := star_ne_zero.2 hz0
    simp only [zero_sub, neg_sq]
    field_simp [hs0, hws]
  constructor
  · exact logAt_unique hB_pre h0B ⟨(hg1_diff.const_add _).sub_const _, by ring, hfz⟩
  · exact logAt_unique hB_pre h0B ⟨(hg2_diff.const_add _).sub_const _, by ring, hdfz⟩

/-- A continuous real function whose derivative vanishes outside a finite set is constant. -/
private theorem const_of_continuous_hasDerivAt_zero_off_finset {f : ℝ → ℝ} (hf : Continuous f)
    {S : Finset ℝ} (hd : ∀ x ∉ S, HasDerivAt f 0 x) : ∀ x y : ℝ, f x = f y := by
  suffices hle : ∀ a b : ℝ, a ≤ b → f a = f b by
    intro x y
    rcases le_total x y with h | h
    · exact hle x y h
    · exact (hle y x h).symm
  have haux : ∀ n : ℕ, ∀ a b : ℝ, a ≤ b → (S.filter fun t => t ∈ Ioo a b).card = n → f a = f b := by
    intro n
    induction n with
    | zero =>
      intro a b hab hcard
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · have hno : ∀ t ∈ Ioo a b, t ∉ S := by
          intro t ht htS
          have hmem : t ∈ S.filter (fun u => u ∈ Ioo a b) := Finset.mem_filter.2 ⟨htS, ht⟩
          have hpos := Finset.card_pos.2 ⟨t, hmem⟩
          omega
        obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt hf.continuousOn
          (fun t ht => hd t (hno t ht))
        have hsub : b - a ≠ 0 := sub_ne_zero.2 hlt.ne'
        have hzero : f b - f a = 0 := by
          have := (div_eq_zero_iff.1 hc.symm).resolve_right hsub
          exact this
        linarith
    | succ n ih =>
      intro a b hab hcard
      let T := S.filter (fun t => t ∈ Ioo a b)
      have hTne : T.Nonempty := Finset.card_pos.1 (by have hTc : T.card = n + 1 := hcard; omega)
      let m := T.min' hTne
      have hmT : m ∈ T := Finset.min'_mem T hTne
      have hmIoo : m ∈ Ioo a b := (Finset.mem_filter.1 hmT).2
      have hleft : f a = f m := by
        have hno : ∀ t ∈ Ioo a m, t ∉ S := by
          intro t ht htS
          have htT : t ∈ T := Finset.mem_filter.2 ⟨htS, ⟨ht.1, ht.2.trans hmIoo.2⟩⟩
          exact not_le.2 ht.2 (Finset.min'_le T t htT)
        obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hmIoo.1 hf.continuousOn
          (fun t ht => hd t (hno t ht))
        have hsub : m - a ≠ 0 := sub_ne_zero.2 hmIoo.1.ne'
        have hzero : f m - f a = 0 := (div_eq_zero_iff.1 hc.symm).resolve_right hsub
        linarith
      have hsubT : S.filter (fun t => t ∈ Ioo m b) ⊂ T := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun t ht => ?_, fun heq => ?_⟩
        · have ht' := Finset.mem_filter.1 ht
          exact Finset.mem_filter.2 ⟨ht'.1, ⟨hmIoo.1.trans ht'.2.1, ht'.2.2⟩⟩
        · have := heq ▸ hmT
          exact lt_irrefl m (Finset.mem_filter.1 this).2.1
      have hlt_card : (S.filter fun t => t ∈ Ioo m b).card < n + 1 := by
        rw [← hcard]; exact Finset.card_lt_card hsubT
      have hright : f m = f b := by
        -- Strong induction? Actually `(S.filter (· ∈ Ioo m b)).card ≤ n`, let's just observe we only remove `m`!
        have hge : (S.filter fun t => t ∈ Ioo m b).card = n := by
          have heq_ins : insert m (S.filter fun t => t ∈ Ioo m b) = T := by
            ext t
            simp only [Finset.mem_insert, Finset.mem_filter, T, mem_Ioo]
            constructor
            · rintro (rfl | ⟨htS, htm, htb⟩)
              · exact Finset.mem_filter.1 hmT
              · exact ⟨htS, hmIoo.1.trans htm, htb⟩
            · rintro ⟨htS, hta, htb⟩
              have hle_m : m ≤ t := Finset.min'_le T t (Finset.mem_filter.2 ⟨htS, hta, htb⟩)
              rcases eq_or_lt_of_le hle_m with rfl | hgt
              · exact Or.inl rfl
              · exact Or.inr ⟨htS, hgt, htb⟩
          have hm_not : m ∉ S.filter (fun t => t ∈ Ioo m b) := by
            simp only [Finset.mem_filter, mem_Ioo, lt_irrefl, false_and, and_false, not_false_eq_true]
          have hcard' := congrArg Finset.card heq_ins
          rw [Finset.card_insert_of_notMem hm_not] at hcard'
          have hTcard : T.card = n + 1 := hcard
          omega
        exact ih m b hmIoo.2.le hge
      exact hleft.trans hright
  intro a b hab
  exact haux _ a b hab rfl

private theorem initial_diff_and_global_mean {q b C : ℝ} (hq : 0 < q) {o : Opening} (hv : o.valid)
    : (∀ w ∈ points (hCap (3 * o.R)),
      o.a.harmonic q C (o.f w) + o.correction q b w - o.calibration q b C - o.word.mean q w =
        targetDiff (o.a.strength q) b o.z w) ∧
      let g₁ := fun u : ℂ => Complex.log (I * (u - o.z)) - Complex.log (-I * (u - star o.z))
      let g₂ := fun u : ℂ => -2 * Complex.log (-I * (u - star o.z))
      let K₀ : ℝ := o.a.strength q * (o.a.w - (g₁ 0).im) - chi q * (o.a.w + π / 2 - (g₂ 0).im)
      ∀ w ∈ QuantumZipper.H, o.a.harmonic q C (o.f w) -
        ((2 + o.a.total) / Real.sqrt q) * Complex.arg (-I * (w - star o.z)) + K₀ -
        o.calibration q b C = o.word.mean q w := by
  have hR : 0 < o.R := hv.2.1
  have hz : 8 * o.R < o.z.im := hv.2.2.1
  have hz_pos : 0 < o.z.im := by linarith
  have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz_pos; exact lt_irrefl _ hz_pos
  have hord : o.a.ordered := hv.1.1
  have hword_ord : o.word.ordered := (opening_word_legal hv).1
  -- Express `o.correction q b - targetDiff (o.a.strength q) b o.z` on `ball 0 (3 * o.R)`
  -- as `-((2 + o.a.total) / √q) * arg(-I * (w - star o.z)) + K₀`.
  obtain ⟨hlift_eq, hdlift_eq⟩ := opening_lift_dlift_formula hR hz
  let g₁ := fun u : ℂ => Complex.log (I * (u - o.z)) - Complex.log (-I * (u - star o.z))
  let g₂ := fun u : ℂ => -2 * Complex.log (-I * (u - star o.z))
  let K₀ : ℝ := o.a.strength q * (o.a.w - (g₁ 0).im) - chi q * (o.a.w + π / 2 - (g₂ 0).im)
  have hcorr_sub : ∀ u ∈ Metric.ball (0 : ℂ) (3 * o.R),
      o.correction q b u - targetDiff (o.a.strength q) b o.z u =
        -((2 + o.a.total) / Real.sqrt q) * Complex.arg (-I * (u - star o.z)) + K₀ := by
    intro u hu
    have hu_abs : |u.im| < o.z.im := by
      have h1 : ‖u‖ < 3 * o.R := mem_ball_zero_iff.1 hu
      exact (Complex.abs_im_le_norm u).trans_lt (by linarith)
    have hn1 : ‖u - o.z‖ ≠ 0 := norm_ne_zero_iff.2 fun h => by
      have := congrArg Complex.im h; simp at this; linarith [(abs_lt.1 hu_abs).2]
    have hn2 : ‖u - star o.z‖ ≠ 0 := norm_ne_zero_iff.2 fun h => by
      have := congrArg Complex.im h; simp at this; linarith [(abs_lt.1 hu_abs).1]
    have hre : (o.lift u).re = Real.log (‖u - o.z‖ / ‖u - star o.z‖) := by
      rw [hlift_eq hu]
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, zero_add]
      simp only [Complex.log_re, norm_mul, Complex.norm_I, norm_neg, one_mul, zero_sub, norm_star,
        sub_self, sub_zero]
      rw [Real.log_div hn1 hn2]
    have him1 : (o.lift u).im = o.a.w + Complex.arg (I * (u - o.z)) -
        Complex.arg (-I * (u - star o.z)) - (g₁ 0).im := by
      rw [hlift_eq hu]
      simp [g₁, Complex.log_im]
      ring
    have him2 : (o.dlift u).im = o.a.w + π / 2 - 2 * Complex.arg (-I * (u - star o.z)) - (g₂ 0).im := by
      rw [hdlift_eq hu]
      simp [g₂, Complex.log_im]
      ring
    unfold Opening.correction targetDiff
    rw [hre, him1, him2]
    have hstr : 2 * (o.a.strength q - chi q) = (2 + o.a.total) / Real.sqrt q := by
      unfold CircleWord.strength
      rw [add_sub_cancel_left, div_mul_eq_div_div]
      ring
    dsimp only [K₀]
    linear_combination (-Complex.arg (-I * (u - star o.z))) * hstr
  -- Define the global bounded harmonic function `h_ext` on `H`
  let h_ext : ℂ → ℝ := fun u =>
    o.a.harmonic q C (o.f u) - ((2 + o.a.total) / Real.sqrt q) * Complex.arg (-I * (u - star o.z)) +
      K₀ - o.calibration q b C
  -- Show `h_ext = o.word.mean q` on `H` via `IsBoundedHarmonicExtension` uniqueness!
  have hh_harm : Harmonic QuantumZipper.H h_ext := by
    have hbij := opening_full_disk o hz_pos
    have hmaps : MapsTo o.f QuantumZipper.H D := fun w hw => by
      have hm := hbij.2.mapsTo (show w ∈ points hWin from hw)
      change o.f w ∈ interior D at hm
      rwa [RadGen.isOpen_D.interior_eq] at hm
    have h1 : Harmonic QuantumZipper.H (o.a.harmonic q C ∘ o.f) :=
      LQGMetric.harmonicOnNhd_comp_holo RadGen.isOpen_D QuantumZipper.isOpen_H
        (N21_1.harmonic_harmonic o.a q C) hbij.1 hmaps
    have hlog_diff : DifferentiableOn ℂ (fun u => Complex.log (-I * (u - star o.z))) QuantumZipper.H := by
      intro u hu
      have hslit : -I * (u - star o.z) ∈ slitPlane :=
        Or.inl (re_neg_I_mul_sub_star_pos (by linarith [show 0 < u.im from hu]))
      exact ((Complex.differentiableAt_log hslit).comp u
        ((differentiableAt_id.sub (differentiableAt_const (star o.z))).const_mul (-I))).differentiableWithinAt
    intro u hu
    have h2 : InnerProductSpace.HarmonicAt (fun v => Complex.arg (-I * (v - star o.z))) u := by
      have ha := (hlog_diff.analyticOnNhd QuantumZipper.isOpen_H u hu).harmonicAt_im
      exact (InnerProductSpace.harmonicAt_congr_nhds
        (Eventually.of_forall fun v => (Complex.log_im _).symm)).2 ha
    exact (((h1 u hu).sub (h2.const_smul (c := (2 + o.a.total) / Real.sqrt q))).add
      (InnerProductSpace.harmonicAt_const _)).sub (InnerProductSpace.harmonicAt_const _)
  have hh_bdd : ∃ M : ℝ, ∀ u ∈ QuantumZipper.H, |h_ext u| ≤ M := by
    refine ⟨|C| + |(o.a.w + (∑ i, o.a.ρ i * o.a.v i) / 2) / Real.sqrt q| +
      |2 / Real.sqrt q| * π + (∑ i : o.a.Idx, |o.a.ρ i / Real.sqrt q| * π) +
      |(2 + o.a.total) / Real.sqrt q| * π + |K₀| + |o.calibration q b C|, fun u _ => ?_⟩
    have hha : |o.a.harmonic q C (o.f u)| ≤
        |C| + |(o.a.w + (∑ i, o.a.ρ i * o.a.v i) / 2) / Real.sqrt q| +
        |2 / Real.sqrt q| * π + ∑ i : o.a.Idx, |o.a.ρ i / Real.sqrt q| * π := by
      unfold CircleWord.harmonic
      have harg_le (z : ℂ) : |Complex.arg z| ≤ π := Complex.abs_arg_le_pi z
      have hsum : |∑ i : o.a.Idx, o.a.ρ i / Real.sqrt q * Complex.arg (1 - o.f u * cis (-o.a.v i))| ≤
          ∑ i : o.a.Idx, |o.a.ρ i / Real.sqrt q| * π :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (harg_le _) (abs_nonneg _))
      calc |C - (o.a.w + (∑ i, o.a.ρ i * o.a.v i) / 2) / Real.sqrt q -
              2 / Real.sqrt q * Complex.arg (1 - o.f u * cis (-o.a.w)) -
              ∑ i : o.a.Idx, o.a.ρ i / Real.sqrt q * Complex.arg (1 - o.f u * cis (-o.a.v i))|
          ≤ |C - (o.a.w + (∑ i, o.a.ρ i * o.a.v i) / 2) / Real.sqrt q -
              2 / Real.sqrt q * Complex.arg (1 - o.f u * cis (-o.a.w))| +
            |∑ i : o.a.Idx, o.a.ρ i / Real.sqrt q * Complex.arg (1 - o.f u * cis (-o.a.v i))| := abs_sub _ _
        _ ≤ |C - (o.a.w + (∑ i, o.a.ρ i * o.a.v i) / 2) / Real.sqrt q| +
            |2 / Real.sqrt q * Complex.arg (1 - o.f u * cis (-o.a.w))| +
            ∑ i : o.a.Idx, |o.a.ρ i / Real.sqrt q| * π := by
              linarith [abs_sub (C - (o.a.w + (∑ i, o.a.ρ i * o.a.v i) / 2) / Real.sqrt q)
                (2 / Real.sqrt q * Complex.arg (1 - o.f u * cis (-o.a.w))), hsum]
        _ ≤ |C| + |(o.a.w + (∑ i, o.a.ρ i * o.a.v i) / 2) / Real.sqrt q| +
            |2 / Real.sqrt q| * π + ∑ i : o.a.Idx, |o.a.ρ i / Real.sqrt q| * π := by
              have h1 := abs_sub C ((o.a.w + (∑ i, o.a.ρ i * o.a.v i) / 2) / Real.sqrt q)
              have h2 : |2 / Real.sqrt q * Complex.arg (1 - o.f u * cis (-o.a.w))| ≤ |2 / Real.sqrt q| * π := by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left (harg_le _) (abs_nonneg _)
              linarith
    have harg2 : |((2 + o.a.total) / Real.sqrt q) * Complex.arg (-I * (u - star o.z))| ≤
        |(2 + o.a.total) / Real.sqrt q| * π := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)
    dsimp only [h_ext]
    calc |o.a.harmonic q C (o.f u) - (2 + o.a.total) / Real.sqrt q * Complex.arg (-I * (u - star o.z)) +
            K₀ - o.calibration q b C|
        ≤ |o.a.harmonic q C (o.f u) - (2 + o.a.total) / Real.sqrt q * Complex.arg (-I * (u - star o.z)) + K₀| +
          |o.calibration q b C| := abs_sub _ _
      _ ≤ |o.a.harmonic q C (o.f u) - (2 + o.a.total) / Real.sqrt q * Complex.arg (-I * (u - star o.z))| +
          |K₀| + |o.calibration q b C| := by
            have h := abs_add_le (o.a.harmonic q C (o.f u) -
              (2 + o.a.total) / Real.sqrt q * Complex.arg (-I * (u - star o.z))) K₀
            linarith
      _ ≤ |o.a.harmonic q C (o.f u)| + |(2 + o.a.total) / Real.sqrt q * Complex.arg (-I * (u - star o.z))| +
          |K₀| + |o.calibration q b C| := by
            have h := abs_sub (o.a.harmonic q C (o.f u))
              ((2 + o.a.total) / Real.sqrt q * Complex.arg (-I * (u - star o.z)))
            linarith
      _ ≤ _ := by linarith
  -- Real boundary parameterization: `ψ u = arg(-I * (u - star o.z)) = -arctan((u - o.z.re) / o.z.im)`
  -- and `θ u = o.a.w + o.pivot + π - 2 * ψ u`, so `o.f (u : ℂ) = cis (θ u)` for all `u : ℝ`!
  let ψ : ℝ → ℝ := fun u => Complex.arg (-I * ((u : ℂ) - star o.z))
  let θ : ℝ → ℝ := fun u => o.a.w + o.pivot + π - 2 * ψ u
  have hψ_eq : ∀ u : ℝ, ψ u = -Real.arctan ((u - o.z.re) / o.z.im) := by
    intro u
    have h1 : -I * ((u : ℂ) - star o.z) = (o.z.im : ℂ) + (-(u - o.z.re) : ℝ) * I := by
      apply Complex.ext <;> simp
    have hre : 0 < (-I * ((u : ℂ) - star o.z)).re := by rw [h1]; simp [hz_pos]
    dsimp only [ψ]
    have harg := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
    rw [← Real.arctan_tan harg.1 harg.2, Complex.tan_arg, h1]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
      Complex.I_re, mul_zero, add_zero, zero_add, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, sub_zero]
    rw [← Real.arctan_neg]; congr 1; ring
  have hψ_deriv : ∀ u : ℝ, HasDerivAt ψ (-(o.z.im / (o.z.im ^ 2 + (u - o.z.re) ^ 2))) u := by
    intro u
    have he : ψ = fun t => -Real.arctan ((t - o.z.re) / o.z.im) := funext hψ_eq
    rw [he]
    have h1 : HasDerivAt (fun t : ℝ => (t - o.z.re) / o.z.im) (1 / o.z.im) u :=
      ((hasDerivAt_id u).sub_const o.z.re).div_const o.z.im
    have h2 := ((Real.hasDerivAt_arctan _).comp u h1).neg
    refine h2.congr_deriv ?_
    field_simp [hz_pos.ne']
  have hθ_deriv : ∀ u : ℝ, HasDerivAt θ (2 * (o.z.im / (o.z.im ^ 2 + (u - o.z.re) ^ 2))) u := by
    intro u
    have h := (hψ_deriv u).const_mul 2
    have h' := (hasDerivAt_const u (o.a.w + o.pivot + π)).sub h
    refine h'.congr_deriv ?_; ring
  have hθ_strictMono : StrictMono θ := by
    refine strictMono_of_deriv_pos fun u => ?_
    rw [(hθ_deriv u).deriv]
    positivity
  have hθ_cont : Continuous θ := continuous_iff_continuousAt.2 fun u => (hθ_deriv u).continuousAt
  have hf_cis : ∀ u : ℝ, o.f (u : ℂ) = cis (θ u) := by
    intro u
    have hpiv := (opening_pivot_spec o hz_pos).2
    have hre : 0 < (-I * ((u : ℂ) - star o.z)).re := re_neg_I_mul_sub_star_pos (by simp [hz_pos])
    have hne : -I * ((u : ℂ) - star o.z) ≠ 0 := fun h => by rw [h, Complex.zero_re] at hre; exact lt_irrefl _ hre
    set r : ℂ := (‖(u : ℂ) - star o.z‖ : ℂ)
    have hpolar : -I * ((u : ℂ) - star o.z) = r * cis (ψ u) := by
      have h := Complex.norm_mul_exp_arg_mul_I (-I * ((u : ℂ) - star o.z))
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul] at h
      exact h.symm
    have hden : (u : ℂ) - star o.z = I * r * cis (ψ u) := by
      have h := congrArg (fun v : ℂ => I * v) hpolar
      simp only [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul] at h
      exact h
    have hnum : (u : ℂ) - o.z = -I * r * cis (-ψ u) := by
      have h := congrArg (starRingEnd ℂ) hden
      simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.star_def,
        starRingEnd_self_apply, r] at h
      have hcis_star : (starRingEnd ℂ) (cis (ψ u)) = cis (-ψ u) := by
        unfold cis
        rw [← Complex.exp_conj]
        simp
      rw [hcis_star] at h
      change (u : ℂ) - o.z = -I * r * cis (-ψ u)
      rw [h]; simp only [r, Complex.star_def]
    have hnorm_ne : r ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 fun h => by
      have := congrArg Complex.im h; simp at this; linarith)
    have hcis_ne : cis (ψ u) ≠ 0 := Complex.exp_ne_zero _
    unfold Opening.f
    rw [← hpiv, hnum, hden]
    have hcis_pi : cis π = -1 := by simp [cis, Complex.exp_mul_I]
    have hcis_eq : cis (θ u) = cis (o.a.w + o.pivot) * (-cis (-2 * ψ u)) := by
      dsimp only [θ]
      rw [show o.a.w + o.pivot + π - 2 * ψ u = (o.a.w + o.pivot) + (π + (-2 * ψ u)) by ring,
        N21_2.cis_add (o.a.w + o.pivot), N21_2.cis_add π, hcis_pi]
      ring
    rw [hcis_eq]
    have hdiv : cis (-ψ u) / cis (ψ u) = cis (-2 * ψ u) := by
      unfold cis; rw [← Complex.exp_sub]; congr 1; push_cast; ring
    rw [← hdiv]
    field_simp [I_ne_zero, hnorm_ne, hcis_ne]
  -- Boundary real function `f_real u := h_ext (u : ℂ)`
  let f_real : ℝ → ℝ := fun u => h_ext (u : ℂ)
  have hf_real_eq : ∀ u : ℝ, f_real u =
      (o.a.harmonic q C ∘ cis) (θ u) + (o.a.strength q - chi q) * θ u +
        (K₀ - o.calibration q b C - (o.a.strength q - chi q) * (o.a.w + o.pivot + π)) := by
    intro u
    dsimp only [f_real, h_ext, Function.comp_apply]
    rw [hf_cis u]
    have hstr : 2 * (o.a.strength q - chi q) = (2 + o.a.total) / Real.sqrt q := by
      unfold CircleWord.strength
      rw [add_sub_cancel_left, div_mul_eq_div_div]
      ring
    dsimp only [θ, ψ]
    linear_combination (Complex.arg (-I * ((u : ℂ) - star o.z))) * hstr
  -- Match `cis (θ u) = cis o.a.w ↔ u = 0` and `cis (θ u) = cis (o.a.v i) ↔ u = o.location i`
  have hcis_w_iff : ∀ u : ℝ, cis (θ u) = cis o.a.w ↔ u = 0 := by
    intro u
    rw [← hf_cis u]
    have hf0 : o.f 0 = cis o.a.w := by
      unfold Opening.f Opening.poleImage; field_simp [hz0, star_ne_zero.2 hz0]; ring
    constructor
    · intro h
      have h1 := (N29_1.opening_inv_f_real o hz_pos u).2
      have h0 := (N29_1.opening_inv_f_real o hz_pos 0).2
      rw [h, ← hf0] at h1
      exact Complex.ofReal_injective (h1.symm.trans (by simpa using h0))
    · rintro rfl; exact hf0
  have hcis_v_iff : ∀ (u : ℝ) (i : o.a.Idx), cis (θ u) = cis (o.a.v i) ↔ u = o.location i := by
    intro u i
    rw [← hf_cis u]
    constructor
    · intro h
      have h1 := (N29_1.opening_inv_f_real o hz_pos u).2
      rw [h] at h1
      unfold Opening.location
      rw [h1, Complex.ofReal_re]
    · rintro rfl
      -- `o.inv (cis (o.a.v i))` is real, so `o.f (o.location i) = cis (o.a.v i)`
      have hgap := location_eq_cot o hz_pos i (hord.2 i) (gap_ne_pivot_of_valid hv i)
      have hcis_i : cis (o.a.v i) = cis (o.a.w + o.a.gap i) := by
        unfold CircleWord.gap CircleWord.offset
        have e : o.a.w + (o.a.v i + 2 * π * (o.a.turns i : ℝ) - o.a.w) =
            o.a.v i + 2 * π * (o.a.turns i : ℝ) := by ring
        rw [e, N21_2.cis_add, N21_2.cis_int, mul_one]
      have hinv_real : o.inv (cis (o.a.v i)) = (o.location i : ℂ) := by
        rw [hcis_i, inv_cis_eq_cot o hz_pos (hord.2 i) (gap_ne_pivot_of_valid hv i), hgap]
      have hne_p : cis (o.a.v i) ≠ o.poleImage := hv.2.2.2.1 i
      have hne_z : (o.location i : ℂ) ≠ star o.z := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hpole_ne : o.poleImage ≠ 0 := by
        unfold Opening.poleImage
        exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.2 hz0)) hz0
      rw [← mobInv_eq_opening_f o hz_pos.ne' hne_z, ← hinv_real, ← mob_eq_opening_inv o hne_p]
      exact SW.mobInv_mob hz_pos.ne' hpole_ne (sub_ne_zero.2 hne_p.symm)
  -- `marks` of `o.word` equals `{0} ∪ range o.location`!
  have hmarks_eq : ∀ u : ℝ, u ∈ o.word.marks ↔ u = 0 ∨ ∃ i : o.a.Idx, u = o.location i := by
    intro u
    constructor
    · rintro (rfl | ⟨k, hk⟩ | ⟨k, hk⟩)
      · exact Or.inl rfl
      · have hm : (o.word.left.get k) ∈ o.word.left := List.get_mem _ _
        simp only [Opening.word, List.mem_map, List.mem_filter, List.mem_reverse, List.mem_ofFn] at hm
        obtain ⟨i, -, hi⟩ := hm
        exact Or.inr ⟨i, hk.symm.trans (congrArg Prod.fst hi).symm⟩
      · have hm : (o.word.right.get k) ∈ o.word.right := List.get_mem _ _
        simp only [Opening.word, List.mem_map, List.mem_filter, List.mem_ofFn] at hm
        obtain ⟨i, -, hi⟩ := hm
        exact Or.inr ⟨i, hk.symm.trans (congrArg Prod.fst hi).symm⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact Or.inl rfl
      · have hne_p := gap_ne_pivot_of_valid hv i
        have hi_mem : i ∈ List.ofFn (fun j : o.a.Idx => j) := List.mem_ofFn.2 ⟨i, rfl⟩
        rcases lt_or_gt_of_ne hne_p with hl | hr
        · have hm : (o.location i, o.a.ρ i) ∈ o.word.right :=
            List.mem_map.2 ⟨i, List.mem_filter.2 ⟨hi_mem, decide_eq_true hl⟩, rfl⟩
          obtain ⟨k, hk⟩ := List.mem_iff_get.1 hm
          exact Or.inr (Or.inr ⟨k, congrArg Prod.fst hk⟩)
        · have hm : (o.location i, o.a.ρ i) ∈ o.word.left :=
            List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_reverse.2 hi_mem, decide_eq_true hr⟩, rfl⟩
          obtain ⟨k, hk⟩ := List.mem_iff_get.1 hm
          exact Or.inr (Or.inl ⟨k, congrArg Prod.fst hk⟩)
  -- Jumps of `o.word.heights q` match `o.a.jumps q (θ u)` at every `u : ℝ`!
  have hjumps_match : ∀ y : ℝ,
      ∃ L : ℝ, Tendsto (o.word.heights q) (𝓝[<] y) (𝓝 L) ∧
        Tendsto (o.word.heights q) (𝓝[>] y) (𝓝 (L + o.a.jumps q (θ y))) := by
    intro y
    -- Compute left/right limits of `o.word.heights q` at `y` directly from its definition!
    let sumL_lt : ℝ := ∑ k : Fin o.word.left.length, if y ≤ o.word.xL k then o.word.ρL k else 0
    let sumL_gt : ℝ := ∑ k : Fin o.word.left.length, if y < o.word.xL k then o.word.ρL k else 0
    let sumR_lt : ℝ := ∑ k : Fin o.word.right.length, if o.word.xR k < y then o.word.ρR k else 0
    let sumR_gt : ℝ := ∑ k : Fin o.word.right.length, if o.word.xR k ≤ y then o.word.ρR k else 0
    let Lval : ℝ := if y ≤ 0 then -(lam q) * (1 + sumL_lt) else (lam q) * (1 + sumR_lt)
    let Rval : ℝ := if y < 0 then -(lam q) * (1 + sumL_gt) else (lam q) * (1 + sumR_gt)
    have hL_ev : ∀ᶠ x in 𝓝[<] y, o.word.heights q x = Lval := by
      -- Choose `δ > 0` separating `y` from all marks `≠ y`
      let S : Finset ℝ := ({0} ∪ Finset.univ.image o.word.xL ∪ Finset.univ.image o.word.xR).filter (· < y)
      have hδ : ∃ a < y, ∀ s ∈ S, s < a := by
        by_cases hSne : S.Nonempty
        · refine ⟨(S.max' hSne + y) / 2, ?_, fun s hs => ?_⟩
          · have hm := (Finset.mem_filter.1 (Finset.max'_mem S hSne)).2; linarith
          · have hle := Finset.le_max' S s hs
            have hm := (Finset.mem_filter.1 (Finset.max'_mem S hSne)).2; linarith
        · refine ⟨y - 1, by linarith, fun s hs => (hSne ⟨s, hs⟩).elim⟩
      obtain ⟨a, hay, haS⟩ := hδ
      filter_upwards [Ioo_mem_nhdsLT hay] with x hx
      have hx_not_0 : x < 0 ↔ y ≤ 0 := by
        constructor
        · intro hx0; by_contra! hy0
          have h0S : (0 : ℝ) ∈ S := Finset.mem_filter.2 ⟨by simp, hy0⟩
          linarith [haS 0 h0S, hx.1]
        · intro hy0; exact hx.2.trans_le hy0
      have hL_iff (k : Fin o.word.left.length) : x < o.word.xL k ↔ y ≤ o.word.xL k := by
        constructor
        · intro hxk; by_contra! hyk
          have hkS : o.word.xL k ∈ S := Finset.mem_filter.2 ⟨by simp, hyk⟩
          linarith [haS _ hkS, hx.1]
        · intro hyk; exact hx.2.trans_le hyk
      have hR_iff (k : Fin o.word.right.length) : o.word.xR k ≤ x ↔ o.word.xR k < y := by
        constructor
        · intro hkx; exact hkx.trans_lt hx.2
        · intro hky
          have hkS : o.word.xR k ∈ S := Finset.mem_filter.2 ⟨by simp, hky⟩
          exact (haS _ hkS).le.trans hx.1.le
      change InteractingSLE.forceBoundaryData q o.word.ρL o.word.ρR o.word.xL o.word.xR x = Lval
      unfold InteractingSLE.forceBoundaryData
      change (if x < 0 then -(lam q) * (1 + ∑ i ∈ Finset.univ.filter (fun i => x < o.word.xL i), o.word.ρL i)
        else lam q * (1 + ∑ i ∈ Finset.univ.filter (fun i => o.word.xR i ≤ x), o.word.ρR i)) = Lval
      simp only [Finset.sum_filter, hx_not_0, hL_iff, hR_iff, Lval, sumL_lt, sumR_lt]
    have hR_ev : ∀ᶠ x in 𝓝[>] y, o.word.heights q x = Rval := by
      let S : Finset ℝ := ({0} ∪ Finset.univ.image o.word.xL ∪ Finset.univ.image o.word.xR).filter (y < ·)
      have hδ : ∃ b > y, ∀ s ∈ S, b < s := by
        by_cases hSne : S.Nonempty
        · refine ⟨(y + S.min' hSne) / 2, ?_, fun s hs => ?_⟩
          · have hm := (Finset.mem_filter.1 (Finset.min'_mem S hSne)).2; linarith
          · have hge := Finset.min'_le S s hs
            have hm := (Finset.mem_filter.1 (Finset.min'_mem S hSne)).2; linarith
        · refine ⟨y + 1, by linarith, fun s hs => (hSne ⟨s, hs⟩).elim⟩
      obtain ⟨b, hby, hbS⟩ := hδ
      filter_upwards [Ioo_mem_nhdsGT hby] with x hx
      have hx_not_0 : x < 0 ↔ y < 0 := by
        constructor
        · intro hx0; exact hx.1.trans hx0
        · intro hy0
          have h0S : (0 : ℝ) ∈ S := Finset.mem_filter.2 ⟨by simp, hy0⟩
          exact hx.2.trans (hbS 0 h0S)
      have hL_iff (k : Fin o.word.left.length) : x < o.word.xL k ↔ y < o.word.xL k := by
        constructor
        · intro hxk; exact hx.1.trans hxk
        · intro hyk
          have hkS : o.word.xL k ∈ S := Finset.mem_filter.2 ⟨by simp, hyk⟩
          exact hx.2.trans (hbS _ hkS)
      have hR_iff (k : Fin o.word.right.length) : o.word.xR k ≤ x ↔ o.word.xR k ≤ y := by
        constructor
        · intro hkx; by_contra! hyk
          have hkS : o.word.xR k ∈ S := Finset.mem_filter.2 ⟨by simp, hyk⟩
          linarith [hbS _ hkS, hx.2]
        · intro hyk; exact hyk.trans hx.1.le
      change InteractingSLE.forceBoundaryData q o.word.ρL o.word.ρR o.word.xL o.word.xR x = Rval
      unfold InteractingSLE.forceBoundaryData
      change (if x < 0 then -(lam q) * (1 + ∑ i ∈ Finset.univ.filter (fun i => x < o.word.xL i), o.word.ρL i)
        else lam q * (1 + ∑ i ∈ Finset.univ.filter (fun i => o.word.xR i ≤ x), o.word.ρR i)) = Rval
      simp only [Finset.sum_filter, hx_not_0, hL_iff, hR_iff, Rval, sumL_gt, sumR_gt]
    -- Show `Rval - Lval = o.a.jumps q (θ y)`!
    have hdiff : Rval - Lval = o.a.jumps q (θ y) := by
      -- Identify sums over `o.word.left` and `o.word.right` with sums over `o.a.Idx`
      let idxL : List o.a.Idx := (List.ofFn fun i : o.a.Idx => i).reverse.filter fun i => o.pivot < o.a.gap i
      let idxR : List o.a.Idx := (List.ofFn fun i : o.a.Idx => i).filter fun i => o.a.gap i < o.pivot
      have hnodupL : idxL.Nodup := by
        apply List.Nodup.filter
        rw [List.nodup_reverse]
        exact List.nodup_ofFn.2 Function.injective_id
      have hnodupR : idxR.Nodup := (List.nodup_ofFn.2 Function.injective_id).filter _
      have hsum_wordL (P : ℝ → Prop) [DecidablePred P] :
          (∑ k : Fin o.word.left.length, if P (o.word.xL k) then o.word.ρL k else 0) =
          ∑ i : o.a.Idx, if o.pivot < o.a.gap i ∧ P (o.location i) then o.a.ρ i else 0 := by
        have h1 : (∑ k : Fin o.word.left.length, if P (o.word.xL k) then o.word.ρL k else 0) =
            (idxL.map fun i => if P (o.location i) then o.a.ρ i else 0).sum := by
          have h0 : (∑ k : Fin o.word.left.length, if P (o.word.xL k) then o.word.ρL k else 0) =
              (o.word.left.map fun p => if P p.1 then p.2 else 0).sum :=
            sum_get_eq_list_sum o.word.left (fun p => if P p.1 then p.2 else 0)
          rw [h0]
          change ((idxL.map fun i => (o.location i, o.a.ρ i)).map fun p => if P p.1 then p.2 else 0).sum = _
          rw [List.map_map]; rfl
        rw [h1, ← List.sum_toFinset _ hnodupL, ← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, idxL,
          List.mem_filter, List.mem_reverse, List.mem_ofFn, decide_eq_true_eq]
        exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨⟨i, rfl⟩, h.1⟩, h.2⟩⟩
      have hsum_wordR (P : ℝ → Prop) [DecidablePred P] :
          (∑ k : Fin o.word.right.length, if P (o.word.xR k) then o.word.ρR k else 0) =
          ∑ i : o.a.Idx, if o.a.gap i < o.pivot ∧ P (o.location i) then o.a.ρ i else 0 := by
        have h1 : (∑ k : Fin o.word.right.length, if P (o.word.xR k) then o.word.ρR k else 0) =
            (idxR.map fun i => if P (o.location i) then o.a.ρ i else 0).sum := by
          have h0 : (∑ k : Fin o.word.right.length, if P (o.word.xR k) then o.word.ρR k else 0) =
              (o.word.right.map fun p => if P p.1 then p.2 else 0).sum :=
            sum_get_eq_list_sum o.word.right (fun p => if P p.1 then p.2 else 0)
          rw [h0]
          change ((idxR.map fun i => (o.location i, o.a.ρ i)).map fun p => if P p.1 then p.2 else 0).sum = _
          rw [List.map_map]; rfl
        rw [h1, ← List.sum_toFinset _ hnodupR, ← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, idxR,
          List.mem_filter, List.mem_ofFn, decide_eq_true_eq]
        exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨⟨i, rfl⟩, h.1⟩, h.2⟩⟩
      have hloc_sign : ∀ i : o.a.Idx, (o.pivot < o.a.gap i → o.location i ≤ 0) ∧
          (o.a.gap i < o.pivot → 0 ≤ o.location i) := by
        intro i
        have hpiv := (opening_pivot_spec o hz_pos).1
        obtain ⟨hmonoR, hmonoL⟩ := strictMonoOn_cot_neg o hz_pos
        have hzero := location_zero_val o hz_pos
        have hzero2 : o.z.re + o.z.im * Real.cot ((o.pivot - fullTurn) / 2) = 0 := by
          have e : (o.pivot - fullTurn) / 2 = o.pivot / 2 - π := by unfold fullTurn; ring
          rw [e, cot_sub_pi_local]; exact hzero
        have hloc := location_eq_cot o hz_pos i (hord.2 i) (gap_ne_pivot_of_valid hv i)
        constructor
        · intro hi
          rw [hloc]
          rcases eq_or_lt_of_le (hord.2 i).2 with h2 | hlt
          · rw [h2]; exact hzero2.le
          · exact ((hmonoL ⟨hi, (hord.2 i).2⟩ ⟨hpiv.2, le_rfl⟩ hlt).trans_eq hzero2).le
        · intro hi
          rw [hloc]
          rcases eq_or_lt_of_le (hord.2 i).1 with h0 | hpos
          · rw [← h0, sub_zero]; exact hzero.ge
          · have := hmonoR ⟨le_rfl, hpiv.1⟩ ⟨(hord.2 i).1, hi⟩ hpos
            simp only [sub_zero, hzero] at this; exact this.le
      unfold CircleWord.jumps
      simp_rw [hcis_w_iff, hcis_v_iff]
      rcases lt_trichotomy y 0 with hneg | rfl | hpos
      · -- `y < 0`
        have h1 : Rval - Lval = lam q * (sumL_lt - sumL_gt) := by
          dsimp only [Rval, Lval]; rw [if_pos hneg, if_pos hneg.le]; ring
        rw [h1, if_neg hneg.ne, zero_add]
        congr 1
        dsimp only [sumL_lt, sumL_gt]
        rw [hsum_wordL (fun t => y ≤ t), hsum_wordL (fun t => y < t), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hgi : o.pivot < o.a.gap i
        · by_cases hyi : y = o.location i
          · subst hyi; simp [hgi]
          · rcases lt_or_gt_of_ne hyi with hlt | hgt
            · simp [hgi, hlt, hlt.le, hyi]
            · simp [hgi, not_le.2 hgt, not_lt.2 hgt.le, hyi]
        · have hgi' : o.a.gap i < o.pivot := lt_of_le_of_ne (not_lt.1 hgi) (gap_ne_pivot_of_valid hv i)
          have hge0 : 0 ≤ o.location i := (hloc_sign i).2 hgi'
          have hne : y ≠ o.location i := by linarith
          simp [hgi, hne]
      · -- `y = 0`
        have h1 : Rval - Lval = lam q * (2 + sumR_gt + sumL_lt) := by
          dsimp only [Rval, Lval]; simp; ring
        rw [h1, if_pos rfl]
        congr 1
        dsimp only [sumR_gt, sumL_lt]
        rw [hsum_wordR (fun t => t ≤ 0), hsum_wordL (fun t => 0 ≤ t), add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases lt_or_gt_of_ne (gap_ne_pivot_of_valid hv i) with hlt | hgt
        · have hge0 := (hloc_sign i).2 hlt
          have hiff : o.location i ≤ 0 ↔ 0 = o.location i := ⟨fun h => (le_antisymm h hge0).symm, fun h => h ▸ le_rfl⟩
          simp [hlt, not_lt.2 hlt.le, hiff]
        · have hle0 := (hloc_sign i).1 hgt
          have hiff : 0 ≤ o.location i ↔ 0 = o.location i := ⟨fun h => le_antisymm h hle0, fun h => h ▸ le_rfl⟩
          simp [hgt, not_lt.2 hgt.le, hiff]
      · -- `0 < y`
        have h1 : Rval - Lval = lam q * (sumR_gt - sumR_lt) := by
          dsimp only [Rval, Lval]; rw [if_neg (not_lt.2 hpos.le), if_neg (not_le.2 hpos)]; ring
        rw [h1, if_neg hpos.ne', zero_add]
        congr 1
        dsimp only [sumR_gt, sumR_lt]
        rw [hsum_wordR (fun t => t ≤ y), hsum_wordR (fun t => t < y), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hgi : o.a.gap i < o.pivot
        · by_cases hyi : y = o.location i
          · subst hyi; simp [hgi]
          · rcases lt_or_gt_of_ne hyi with hlt | hgt
            · simp [hgi, not_le.2 hlt, not_lt.2 hlt.le, hyi]
            · simp [hgi, hgt, hgt.le, hyi]
        · have hgi' : o.pivot < o.a.gap i := lt_of_le_of_ne (not_lt.1 hgi) (gap_ne_pivot_of_valid hv i).symm
          have hle0 : o.location i ≤ 0 := (hloc_sign i).1 hgi'
          have hne : y ≠ o.location i := by linarith
          simp [hgi, hne]
    refine ⟨Lval, tendsto_const_nhds.congr' (hL_ev.mono fun _ h => h.symm), ?_⟩
    rw [← hdiff, add_sub_cancel]
    exact tendsto_const_nhds.congr' (hR_ev.mono fun _ h => h.symm)
  -- Now compare `f_real` and `o.word.heights q`: their difference `Δ := f_real - o.word.heights q`
  -- has equal left and right limits everywhere and derivative `0` off the finite set `o.word.marks`.
  let Δ : ℝ → ℝ := fun u => f_real u - o.word.heights q u
  let Mfin : Finset ℝ := {0} ∪ Finset.univ.image o.word.xL ∪ Finset.univ.image o.word.xR
  have hMfin_mem : ∀ u : ℝ, u ∈ Mfin ↔ u ∈ o.word.marks := by
    intro u
    simp only [Mfin, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and, Word.marks, InteractingSLE.forceJumpSet, mem_insert_iff, mem_union, mem_range]
    tauto
  have hΔ_lims : ∀ y : ℝ, ∃ L : ℝ, Tendsto Δ (𝓝[<] y) (𝓝 L) ∧ Tendsto Δ (𝓝[>] y) (𝓝 L) := by
    intro y
    obtain ⟨L₁, hL₁, hR₁⟩ := ((N21_1.boundary o.a q C).2 (θ y)).2
    obtain ⟨L₂, hL₂, hR₂⟩ := hjumps_match y
    have hθ_lt : Tendsto θ (𝓝[<] y) (𝓝[<] (θ y)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hθ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Eventually.mono self_mem_nhdsWithin fun u hu => hθ_strictMono hu)
    have hθ_gt : Tendsto θ (𝓝[>] y) (𝓝[>] (θ y)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hθ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Eventually.mono self_mem_nhdsWithin fun u hu => hθ_strictMono hu)
    let c₀ := (o.a.strength q - chi q) * θ y +
      (K₀ - o.calibration q b C - (o.a.strength q - chi q) * (o.a.w + o.pivot + π))
    have hf_lt : Tendsto f_real (𝓝[<] y) (𝓝 (L₁ + c₀)) := by
      have h1 : Tendsto (fun u => (o.a.harmonic q C ∘ cis) (θ u) +
          ((o.a.strength q - chi q) * θ u +
            (K₀ - o.calibration q b C - (o.a.strength q - chi q) * (o.a.w + o.pivot + π))))
          (𝓝[<] y) (𝓝 (L₁ + c₀)) :=
        (hL₁.comp hθ_lt).add
          (((hθ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul (o.a.strength q - chi q)).add
            (tendsto_const_nhds (x := K₀ - o.calibration q b C - (o.a.strength q - chi q) * (o.a.w + o.pivot + π))))
      exact h1.congr fun u => ((hf_real_eq u).trans (add_assoc _ _ _)).symm
    have hf_gt : Tendsto f_real (𝓝[>] y) (𝓝 (L₁ + o.a.jumps q (θ y) + c₀)) := by
      have h1 : Tendsto (fun u => (o.a.harmonic q C ∘ cis) (θ u) +
          ((o.a.strength q - chi q) * θ u +
            (K₀ - o.calibration q b C - (o.a.strength q - chi q) * (o.a.w + o.pivot + π))))
          (𝓝[>] y) (𝓝 (L₁ + o.a.jumps q (θ y) + c₀)) :=
        (hR₁.comp hθ_gt).add
          (((hθ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul (o.a.strength q - chi q)).add
            (tendsto_const_nhds (x := K₀ - o.calibration q b C - (o.a.strength q - chi q) * (o.a.w + o.pivot + π))))
      exact h1.congr fun u => ((hf_real_eq u).trans (add_assoc _ _ _)).symm
    refine ⟨L₁ + c₀ - L₂, hf_lt.sub hL₂, ?_⟩
    have h := hf_gt.sub hR₂
    convert h using 2; ring
  have hΔ_deriv : ∀ u ∉ o.word.marks, HasDerivAt Δ 0 u := by
    intro u hu
    have hu0 : u ≠ 0 := fun h => hu (h ▸ Or.inl rfl)
    have hui : ∀ i : o.a.Idx, u ≠ o.location i := fun i h => hu ((hmarks_eq u).2 (Or.inr ⟨i, h⟩))
    have hcw : cis (θ u) ≠ cis o.a.w := fun h => hu0 ((hcis_w_iff u).1 h)
    have hcv : ∀ i : o.a.Idx, cis (θ u) ≠ cis (o.a.v i) := fun i h => hui i ((hcis_v_iff u i).1 h)
    have hdh : HasDerivAt (o.a.harmonic q C ∘ cis) (chi q - o.a.strength q) (θ u) :=
      ((N21_1.boundary o.a q C).2 (θ u)).1 hcw hcv
    have hdf : HasDerivAt f_real 0 u := by
      have h1 := (hdh.comp u (hθ_deriv u)).add (((hθ_deriv u).const_mul (o.a.strength q - chi q)).add
        (hasDerivAt_const u (K₀ - o.calibration q b C - (o.a.strength q - chi q) * (o.a.w + o.pivot + π))))
      have h1' : HasDerivAt f_real _ u := h1.congr_of_eventuallyEq (Eventually.of_forall fun t => (hf_real_eq t).trans (add_assoc _ _ _))
      refine h1'.congr_deriv ?_; ring
    -- `o.word.heights q` is locally constant near `u ∉ o.word.marks`
    have hht_lc : o.word.heights q =ᶠ[𝓝 u] fun _ => o.word.heights q u := by
      have hopen : IsOpen (o.word.marksᶜ) := by
        have : o.word.marks = (Mfin : Set ℝ) := Set.ext fun t => (hMfin_mem t).symm
        rw [this]; exact Mfin.finite_toSet.isClosed.isOpen_compl
      obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.1 hopen u hu
      filter_upwards [Metric.ball_mem_nhds u hδpos] with t ht
      have hno : ∀ s ∈ Mfin, ¬ (min u t ≤ s ∧ s ≤ max u t) := by
        intro s hs hbt
        have hs_ball : s ∈ Metric.ball u δ := by
          rw [Metric.mem_ball, Real.dist_eq] at ht ⊢
          rcases le_total u t with hut | htu
          · rw [min_eq_left hut, max_eq_right hut] at hbt
            rw [abs_lt] at ht ⊢; constructor <;> linarith
          · rw [min_eq_right htu, max_eq_left htu] at hbt
            rw [abs_lt] at ht ⊢; constructor <;> linarith
        exact hball hs_ball ((hMfin_mem s).1 hs)
      have hsign : t < 0 ↔ u < 0 := by
        have h0 := hno 0 (by simp [Mfin])
        rcases le_total u t with hut | htu
        · rw [min_eq_left hut, max_eq_right hut] at h0; constructor <;> intro h <;> by_contra! h' <;> exact h0 ⟨by linarith, by linarith⟩
        · rw [min_eq_right htu, max_eq_left htu] at h0; constructor <;> intro h <;> by_contra! h' <;> exact h0 ⟨by linarith, by linarith⟩
      have hL_eq (k : Fin o.word.left.length) : t < o.word.xL k ↔ u < o.word.xL k := by
        have hk := hno (o.word.xL k) (by simp [Mfin])
        rcases le_total u t with hut | htu
        · rw [min_eq_left hut, max_eq_right hut] at hk; constructor <;> intro h <;> by_contra! h' <;> exact hk ⟨by linarith, by linarith⟩
        · rw [min_eq_right htu, max_eq_left htu] at hk; constructor <;> intro h <;> by_contra! h' <;> exact hk ⟨by linarith, by linarith⟩
      have hR_eq (k : Fin o.word.right.length) : o.word.xR k ≤ t ↔ o.word.xR k ≤ u := by
        have hk := hno (o.word.xR k) (by simp [Mfin])
        rcases le_total u t with hut | htu
        · rw [min_eq_left hut, max_eq_right hut] at hk; constructor <;> intro h <;> by_contra! h' <;> exact hk ⟨by linarith, by linarith⟩
        · rw [min_eq_right htu, max_eq_left htu] at hk; constructor <;> intro h <;> by_contra! h' <;> exact hk ⟨by linarith, by linarith⟩
      change InteractingSLE.forceBoundaryData q o.word.ρL o.word.ρR o.word.xL o.word.xR t =
        InteractingSLE.forceBoundaryData q o.word.ρL o.word.ρR o.word.xL o.word.xR u
      unfold InteractingSLE.forceBoundaryData
      simp only [Finset.sum_filter, hsign, hL_eq, hR_eq]
    have hdh2 : HasDerivAt (o.word.heights q) 0 u :=
      (hasDerivAt_const u (o.word.heights q u)).congr_of_eventuallyEq hht_lc
    have hsub : HasDerivAt (fun t => f_real t - o.word.heights q t) (0 - 0) u := hdf.sub hdh2
    simpa only [Δ, sub_self] using hsub
  -- Define `Δ' u := limUnder (𝓝[>] u) Δ`, which agrees with `Δ` off `o.word.marks` and is continuous on `ℝ`.
  let Δ' : ℝ → ℝ := fun u => limUnder (𝓝[>] u) Δ
  have hΔ'_eq_off : ∀ u ∉ o.word.marks, Δ' u = Δ u := by
    intro u hu
    have hcont : ContinuousAt Δ u := (hΔ_deriv u hu).continuousAt
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  have hΔ'_cont : Continuous Δ' := by
    rw [continuous_iff_continuousAt]
    intro y
    obtain ⟨L, hLlt, hLgt⟩ := hΔ_lims y
    have hLy : Δ' y = L := hLgt.limUnder_eq
    have hopen : IsOpen (o.word.marksᶜ) := by
      have : o.word.marks = (Mfin : Set ℝ) := Set.ext fun t => (hMfin_mem t).symm
      rw [this]; exact Mfin.finite_toSet.isClosed.isOpen_compl
    have hev_punct : ∀ᶠ u in 𝓝[≠] y, Δ' u = Δ u := by
      have hopen' : IsOpen ((o.word.marks \ {y})ᶜ) := by
        have : o.word.marks \ {y} = ((Mfin.erase y : Finset ℝ) : Set ℝ) := by
          ext t; simp [hMfin_mem]
        rw [this]; exact (Mfin.erase y).finite_toSet.isClosed.isOpen_compl
      have hy_mem : y ∈ (o.word.marks \ {y})ᶜ := by simp
      filter_upwards [nhdsWithin_le_nhds (hopen'.mem_nhds hy_mem), self_mem_nhdsWithin] with u hu hune
      exact hΔ'_eq_off u fun hm => hu ⟨hm, hune⟩
    have hlt' : Tendsto Δ' (𝓝[<] y) (𝓝 (Δ' y)) := by
      rw [hLy]
      exact hLlt.congr' ((hev_punct.filter_mono (nhdsWithin_mono y fun u hu => ne_of_lt hu)).mono fun _ h => h.symm)
    have hgt' : Tendsto Δ' (𝓝[>] y) (𝓝 (Δ' y)) := by
      rw [hLy]
      exact hLgt.congr' ((hev_punct.filter_mono (nhdsWithin_mono y fun u hu => ne_of_gt hu)).mono fun _ h => h.symm)
    exact continuousAt_iff_continuous_left'_right'.2 ⟨hlt', hgt'⟩
  have hΔ'_deriv : ∀ u ∉ Mfin, HasDerivAt Δ' 0 u := by
    intro u hu
    have hu' : u ∉ o.word.marks := fun hm => hu ((hMfin_mem u).2 hm)
    have hopen : IsOpen (o.word.marksᶜ) := by
      have : o.word.marks = (Mfin : Set ℝ) := Set.ext fun t => (hMfin_mem t).symm
      rw [this]; exact Mfin.finite_toSet.isClosed.isOpen_compl
    have hev : Δ' =ᶠ[𝓝 u] Δ := Eventually.mono (hopen.mem_nhds hu') fun t ht => hΔ'_eq_off t ht
    exact (hΔ_deriv u hu').congr_of_eventuallyEq hev
  have hΔ'_const : ∀ u : ℝ, Δ' u = Δ' o.x := fun u =>
    const_of_continuous_hasDerivAt_zero_off_finset hΔ'_cont hΔ'_deriv u o.x
  -- At the anchor `o.x`, `Δ o.x = 0` by `Opening.calibration` and `targetDiff_real`!
  have hox_ball : (o.x : ℂ) ∈ Metric.ball (0 : ℂ) (3 * o.R) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hv.2.2.2.2.1.2
    linarith
  have hΔ_ox : Δ o.x = 0 := by
    have h1 := hcorr_sub (o.x : ℂ) hox_ball
    have htd0 := targetDiff_real (o.a.strength q) b hz_pos o.x
    rw [htd0, sub_zero] at h1
    dsimp only [Δ, f_real, h_ext]
    unfold Opening.calibration
    linarith
  have hf_eq_heights : ∀ u ∉ o.word.marks, f_real u = o.word.heights q u := by
    intro u hu
    have h1 : Δ u = Δ' u := (hΔ'_eq_off u hu).symm
    have h2 : Δ' o.x = Δ o.x := hΔ'_eq_off o.x hv.2.2.2.2.2
    have h3 : Δ u = 0 := by rw [h1, hΔ'_const u, h2, hΔ_ox]
    exact sub_eq_zero.1 h3
  -- Boundary limit of `h_ext` at every `u ∉ o.word.marks`
  have hh_lim : ∀ u ∉ o.word.marks, Tendsto h_ext (𝓝[QuantumZipper.H] (u : ℂ)) (𝓝 (o.word.heights q u)) := by
    intro u hu
    rw [← hf_eq_heights u hu]
    have hu0 : u ≠ 0 := fun h => hu (h ▸ Or.inl rfl)
    have hui : ∀ i : o.a.Idx, u ≠ o.location i := fun i h => hu ((hmarks_eq u).2 (Or.inr ⟨i, h⟩))
    have hcw : cis (θ u) ≠ cis o.a.w := fun h => hu0 ((hcis_w_iff u).1 h)
    have hcv : ∀ i : o.a.Idx, cis (θ u) ≠ cis (o.a.v i) := fun i h => hui i ((hcis_v_iff u i).1 h)
    have hf_cont : ContinuousAt o.f (u : ℂ) := by
      have hne : (u : ℂ) - star o.z ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      unfold Opening.f
      exact (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
        (continuousAt_id.sub continuousAt_const) hne
    have harg_cont : ∀ c : ℝ, cis (θ u) ≠ cis c →
        ContinuousAt (fun z : ℂ => Complex.arg (1 - z * cis (-c))) (cis (θ u)) := by
      intro c hne
      have hslit : 1 - cis (θ u) * cis (-c) ∈ slitPlane := by
        left
        have hprod : cis (θ u) * cis (-c) ≠ 1 := by
          intro h
          apply hne
          calc cis (θ u) = cis (θ u) * cis (-c) * cis c := by
                rw [mul_assoc, ← N21_2.cis_add, neg_add_cancel]; simp [cis]
            _ = cis c := by rw [h, one_mul]
        have hnorm : ‖cis (θ u) * cis (-c)‖ = 1 := by
          unfold cis
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one]
        have hre_le : (cis (θ u) * cis (-c)).re ≤ 1 := (Complex.re_le_norm _).trans_eq hnorm
        have hre_ne : (cis (θ u) * cis (-c)).re ≠ 1 := by
          intro hre1
          have hnsq : (cis (θ u) * cis (-c)).re ^ 2 + (cis (θ u) * cis (-c)).im ^ 2 = 1 := by
            have := Complex.normSq_apply (cis (θ u) * cis (-c))
            rw [Complex.normSq_eq_norm_sq, hnorm, one_pow] at this
            linarith [sq (cis (θ u) * cis (-c)).re, sq (cis (θ u) * cis (-c)).im]
          rw [hre1, one_pow] at hnsq
          have him0 : (cis (θ u) * cis (-c)).im = 0 := by nlinarith
          exact hprod (Complex.ext hre1 him0)
        simp only [Complex.sub_re, Complex.one_re]
        exact sub_pos.2 (lt_of_le_of_ne hre_le hre_ne)
      exact (Complex.continuousAt_arg hslit).comp (f := fun z : ℂ => 1 - z * cis (-c))
        (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))
    have hha_cont : ContinuousAt (o.a.harmonic q C) (o.f (u : ℂ)) := by
      rw [hf_cis u]
      unfold CircleWord.harmonic
      refine (continuousAt_const.sub (continuousAt_const.mul (harg_cont o.a.w hcw))).sub ?_
      exact tendsto_finset_sum _ fun i _ => (continuousAt_const.mul (harg_cont (o.a.v i) (hcv i))).tendsto
    have harg2_cont : ContinuousAt (fun v : ℂ => Complex.arg (-I * (v - star o.z))) (u : ℂ) :=
      (Complex.continuousAt_arg (Or.inl (re_neg_I_mul_sub_star_pos (by simp [hz_pos])))).comp
        (f := fun v : ℂ => -I * (v - star o.z))
        (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
    have hh_cont : ContinuousAt h_ext (u : ℂ) :=
      (((hha_cont.comp hf_cont).sub (continuousAt_const.mul harg2_cont)).add continuousAt_const).sub
        continuousAt_const
    exact hh_cont.tendsto.mono_left nhdsWithin_le_nhds
  -- Apply uniqueness of bounded harmonic extensions on `H`!
  have hh_ext : InteractingSLE.IsBoundedHarmonicExtension (o.word.heights q) o.word.marks h_ext :=
    ⟨hh_harm, hh_bdd, hh_lim⟩
  obtain ⟨u₀, hu₀, huniq⟩ := InteractingSLE.existsUnique_isBoundedHarmonicExtension_forceBoundaryData
    q o.word.ρL o.word.ρR o.word.xL o.word.xR
  have hmean_spec : InteractingSLE.IsBoundedHarmonicExtension (o.word.heights q) o.word.marks (o.word.mean q) :=
    Classical.epsilon_spec (p := InteractingSLE.IsBoundedHarmonicExtension (o.word.heights q) o.word.marks) ⟨u₀, hu₀⟩
  have hH_eq (w : ℂ) (hwH : w ∈ QuantumZipper.H) : h_ext w = o.word.mean q w :=
    (huniq h_ext hh_ext hwH).trans (huniq (o.word.mean q) hmean_spec hwH).symm
  refine ⟨?_,hH_eq⟩
  intro w hw
  have hopen : IsOpen (halfDisk (3 * o.R)) := QuantumZipper.isOpen_H.inter isOpen_ball
  have hw' : w ∈ halfDisk (3 * o.R) := by simpa [points, hCap, win, hopen.interior_eq] using hw
  have hEq := hH_eq w hw'.1
  have hsub := hcorr_sub w hw'.2
  dsimp only [h_ext] at hEq
  linarith

/-- Exact initial mean difference on `hCap (3 * o.R)` for every valid opening. -/
theorem initial_diff_eq_targetDiff {q b C : ℝ} (hq : 0 < q) {o : Opening} (hv : o.valid)
    {w : ℂ} (hw : w ∈ points (hCap (3 * o.R))) :
    o.a.harmonic q C (o.f w) + o.correction q b w - o.calibration q b C - o.word.mean q w =
      targetDiff (o.a.strength q) b o.z w := (initial_diff_and_global_mean hq hv).1 w hw

/-- The global bounded harmonic expression in the initial chart equals the force-word mean. -/
theorem opening_global_mean_eq {q b C : ℝ} (hq : 0 < q) {o : Opening} (hv : o.valid) :
      let g₁ := fun u : ℂ => Complex.log (I * (u - o.z)) - Complex.log (-I * (u - star o.z))
      let g₂ := fun u : ℂ => -2 * Complex.log (-I * (u - star o.z))
      let K₀ : ℝ := o.a.strength q * (o.a.w - (g₁ 0).im) - chi q * (o.a.w + π / 2 - (g₂ 0).im)
      ∀ w ∈ QuantumZipper.H, o.a.harmonic q C (o.f w) -
        ((2 + o.a.total) / Real.sqrt q) * Complex.arg (-I * (w - star o.z)) + K₀ -
        o.calibration q b C = o.word.mean q w := (initial_diff_and_global_mean (b := b) (C := C) hq hv).2

end IGBlueprint.Lib.N24_1
