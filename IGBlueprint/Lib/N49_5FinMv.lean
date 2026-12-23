import IGBlueprint.Lib.N49_5FinDefs
import IGBlueprint.Lib.N60_2FinCov

/-!
# Node 49.5: the comparison of two covers

`mv u v` on the part `Reg η` of the cover, for targets with `Near u v η`: it lies over the identity (`cover_mv`), it is an embedding
(`mv_inj`, `mv_cont`), conformal inside (`mv_diff`), with inverse `mv v u` (`mv_inv`), and changes the size by a factor at most two (`siz_mv`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (up bb bb_pt bb_pole bb_inj bb_cont bb_norm_lt bb_norm_real bb_ne_one bb_seed bb_eq_zero up_ne up_inj up_cont ex_up up_half cover_up dual_seed sub_star_ne star_sub_ne)
open IGBlueprint.Lib.N59_2Fin (ex wc ex_pt ex_pole wc_pole continuousAt_ex continuousAt_wc coverOut_of_ne coverOut_of_eq kap mob ec norm_ec_le closure_half_im)
open IGBlueprint.Lib.N60_2Fin (up_wc up_zero up_closure)

variable {u v : ℂ} {x y : Sph} {η : ℝ}

theorem pt_cl {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half := by
  have h1 : z ∈ closure H := by
    rw [show H = {w : ℂ | 0 < w.im} from rfl, Complex.closure_setOfPred_lt_im]; exact hz
  exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, h1, rfl⟩

theorem up_lg (hx : x ≠ pt 0) : up (lg x) = x := up_wc hx

theorem lg_up (T : ℂ) : lg (up T) = T := up_inj (up_lg (up_ne T))

theorem exp_lg (x : Sph) : Complex.exp (lg x) = ex x := rfl

theorem ex_ne (x : Sph) : ex x ≠ 0 := Complex.exp_ne_zero _

theorem norm_ex_le (hx : x ∈ closure half) (h0 : x ≠ pt 0) : ‖ex x‖ ≤ 1 := by
  induction x using OnePoint.rec with
  | infty => show ‖ex pole‖ ≤ 1; rw [ex_pole]; simp
  | coe w =>
    have hw : w ≠ 0 := fun h => h0 (congrArg pt h)
    show ‖ex (pt w)‖ ≤ 1
    rw [ex_pt hw]; exact norm_ec_le (closure_half_im hx)

theorem dual_im (hu : u ∈ H) : 0 < (-u⁻¹).im := (dual_seed hu).1

theorem dual_dual (hu : u ∈ H) : -(-u⁻¹)⁻¹ = u := (dual_seed hu).2

theorem star_im (a : ℂ) : a - star a = 2 * a.im * Complex.I := by
  refine Complex.ext ?_ ?_
  · simp
  · simp; ring

theorem kap_eq (u : ℂ) : (kap u : ℂ) * Complex.I = -u⁻¹ - star (-u⁻¹) := by
  rw [star_im]
  have : kap u = 2 * (-u⁻¹).im := by unfold kap; rw [Complex.neg_im, Complex.inv_im]; ring
  rw [this]; push_cast; ring

/-- The coordinate of the cover is the Möbius coordinate of the projection. -/
theorem ex_bb (hu : u ∈ H) (h0 : x ≠ pt 0) : ex x = bb (-u⁻¹) (coverOut u x) := by
  by_cases h1 : ex x = 1
  · rw [coverOut_of_eq hu h0 h1, h1, bb_pole]
  · rw [coverOut_of_ne hu h0 h1, bb_pt]
    unfold mob
    rw [kap_eq]
    have h2 : (1 : ℂ) - ex x ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    have h3 : -u⁻¹ - star (-u⁻¹) ≠ 0 := fun h => star_sub_ne (dual_seed hu).1 (by linear_combination -h)
    have e1 : -u⁻¹ + (-u⁻¹ - star (-u⁻¹)) * (ex x / (1 - ex x)) - -u⁻¹ = (-u⁻¹ - star (-u⁻¹)) * (ex x / (1 - ex x)) := by ring
    have e2 : -u⁻¹ + (-u⁻¹ - star (-u⁻¹)) * (ex x / (1 - ex x)) - star (-u⁻¹) = (-u⁻¹ - star (-u⁻¹)) * (1 / (1 - ex x)) := by
      field_simp; ring
    rw [e1, e2, mul_div_mul_left _ _ h3, div_div_div_cancel_right₀ h2, div_one]

theorem cover_mem (hu : u ∈ H) (hx : x ∈ closure half) (h0 : x ≠ pt 0) : coverOut u x ∈ closure half := by
  by_cases h1 : ex x = 1
  · rw [coverOut_of_eq hu h0 h1]; exact N17_2Chart.pole_mem
  · rw [coverOut_of_ne hu h0 h1]
    refine pt_cl ?_
    unfold mob
    have h2 := norm_ex_le hx h0
    have h3 : (1 : ℂ) - ex x ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    have h4 : 0 < kap u := N59_2Fin.kap_pos hu
    have h5 : (-u⁻¹).im = kap u / 2 := by unfold kap; rw [Complex.neg_im, Complex.inv_im]; ring
    have h6 : ((kap u : ℂ) * Complex.I * (ex x / (1 - ex x))).im = kap u * (ex x / (1 - ex x)).re := by
      rw [mul_assoc, Complex.im_ofReal_mul]; simp
    have h7 : -(1 / 2 : ℝ) ≤ (ex x / (1 - ex x)).re := by
      have h8 : 0 < Complex.normSq (1 - ex x) := Complex.normSq_pos.2 h3
      have h9 : (ex x).re ^ 2 + (ex x).im ^ 2 ≤ 1 := by
        have := Complex.sq_norm (ex x)
        rw [Complex.normSq_apply] at this
        nlinarith [norm_nonneg (ex x)]
      rw [Complex.div_re, ← add_div, le_div_iff₀ h8, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      nlinarith
    rw [Complex.add_im, h5, h6]
    nlinarith

/-- The quotient of the two coordinates. -/
theorem rat_mul (hu : u ∈ H) (hv : v ∈ H) {q : Sph} (hq : q ∈ closure half) (h : bb (-u⁻¹) q ≠ 0) :
    rat u v (bb (-u⁻¹) q) * bb (-u⁻¹) q = bb (-v⁻¹) q := by
  have ha := (dual_seed hu).1
  have hb := (dual_seed hv).1
  have h3 : -u⁻¹ - star (-u⁻¹) ≠ 0 := fun h => star_sub_ne ha (by linear_combination -h)
  unfold rat
  generalize -u⁻¹ = a at *
  generalize -v⁻¹ = b at *
  induction q using OnePoint.rec with
  | infty =>
    show _ * bb a pole = bb b pole
    show ((b - star a) + (a - b) / bb a pole) / ((a - star b) - (star a - star b) * bb a pole) * bb a pole = bb b pole
    rw [bb_pole, bb_pole]
    have e1 : b - star a + (a - b) / 1 = a - star a := by ring
    have e2 : a - star b - (star a - star b) * 1 = a - star a := by ring
    rw [e1, e2, div_self h3, one_mul]
  | coe w =>
    have hw := closure_half_im hq
    have h1 := sub_star_ne ha hw
    have h2 := sub_star_ne hb hw
    show ((b - star a) + (a - b) / bb a (pt w)) / ((a - star b) - (star a - star b) * bb a (pt w)) * bb a (pt w) = bb b (pt w)
    have h : bb a (pt w) ≠ 0 := h
    rw [bb_pt] at h ⊢
    rw [bb_pt]
    have h4 : w - a ≠ 0 := fun e => h (by rw [e, zero_div])
    have e1 : (b - star a) + (a - b) / ((w - a) / (w - star a)) = (a - star a) * (w - b) / (w - a) := by field_simp; ring
    have e2 : (a - star b) - (star a - star b) * ((w - a) / (w - star a)) = (a - star a) * (w - star b) / (w - star a) := by field_simp; ring
    rw [e1, e2]
    field_simp

theorem Near.symm_norm (h : Near u v η) : ‖(-v⁻¹) - (-u⁻¹)‖ ≤ η * (-u⁻¹).im / 8 := by rw [norm_sub_rev]; exact h.2.2

/-- The quotient is near to one. -/
theorem rat_near (hu : u ∈ H) {E : ℂ} (hE : η ≤ ‖E‖) (hE1 : ‖E‖ ≤ 1) (h : Near u v η) :
    ‖rat u v E - 1‖ ≤ 3 * ‖(-u⁻¹) - (-v⁻¹)‖ / (η * (-u⁻¹).im) ∧ ‖rat u v E - 1‖ ≤ 3 / 8 := by
  obtain ⟨h0, h1, h2⟩ := h
  have ha := (dual_seed hu).1
  have h3 : -u⁻¹ - star (-u⁻¹) ≠ 0 := fun h => star_sub_ne ha (by linear_combination -h)
  have hn : ‖-u⁻¹ - star (-u⁻¹)‖ = 2 * (-u⁻¹).im := by
    rw [star_im, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ha)]; simp
  have hm : 0 < (-u⁻¹).im := ha
  have hE0 : E ≠ 0 := fun h => by rw [h, norm_zero] at hE; linarith
  unfold rat
  generalize -u⁻¹ = a at *
  generalize -v⁻¹ = b at *
  set m := a.im
  set d := ‖a - b‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  set p : ℂ := (a - b) * (E⁻¹ - 1) / (a - star a) with hp
  set q : ℂ := (star a - star b) * (1 - E) / (a - star a) with hq
  have e : (b - star a + (a - b) / E) / (a - star b - (star a - star b) * E) - 1 = (p - q) / (1 + q) ↔ True := by
    refine iff_true_intro ?_
    have e1 : b - star a + (a - b) / E = (a - star a) * (1 + p) := by rw [hp]; field_simp; ring
    have e2 : a - star b - (star a - star b) * E = (a - star a) * (1 + q) := by rw [hq]; field_simp; ring
    have hq' : ‖q‖ ≤ 1 / 8 := by
      rw [hq, norm_div, norm_mul, hn, ← star_sub, norm_star, ← hd, div_le_iff₀ (by linarith)]
      have : ‖1 - E‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
      nlinarith [norm_nonneg (1 - E)]
    have h1q : 1 + q ≠ 0 := fun h => by
      have : ‖q‖ = 1 := by rw [show q = -1 by linear_combination h, norm_neg, norm_one]
      linarith
    rw [e1, e2, mul_div_mul_left _ _ h3]
    field_simp; ring
  rw [e.2 trivial]
  have hinv : ‖E⁻¹ - 1‖ ≤ 2 / η := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_inv, norm_one]
    have h5 : ‖E‖⁻¹ ≤ η⁻¹ := inv_anti₀ h0 hE
    have h6 : 1 ≤ η⁻¹ := (one_le_inv₀ h0).2 h1
    rw [div_eq_mul_inv]; linarith
  have hp' : ‖p‖ ≤ d / (η * m) := by
    rw [hp, norm_div, norm_mul, hn, ← hd, div_le_div_iff₀ (by positivity) (by positivity)]
    calc d * ‖E⁻¹ - 1‖ * (η * m) ≤ d * (2 / η) * (η * m) := by gcongr
      _ = d * (2 * m) := by field_simp
  have hq' : ‖q‖ ≤ d / m := by
    rw [hq, norm_div, norm_mul, hn, ← star_sub, norm_star, ← hd, div_le_div_iff₀ (by positivity) hm]
    have : ‖1 - E‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    calc d * ‖1 - E‖ * m ≤ d * 2 * m := by gcongr
      _ = d * (2 * m) := by ring
  have hq2 : d / m ≤ d / (η * m) := by
    refine div_le_div_of_nonneg_left hd0 (by positivity) ?_
    nlinarith
  have hq3 : d / (η * m) ≤ 1 / 8 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hq8 : ‖q‖ ≤ 1 / 8 := hq'.trans (hq2.trans hq3)
  have hden : 7 / 8 ≤ ‖1 + q‖ := by
    have := norm_sub_le (1 + q) q
    rw [add_sub_cancel_right, norm_one] at this
    linarith
  have key : ‖(p - q) / (1 + q)‖ ≤ 3 * (d / (η * m)) := by
    rw [norm_div, div_le_iff₀ (by linarith)]
    have := norm_sub_le p q
    have h9 : 0 ≤ d / (η * m) := by positivity
    nlinarith
  exact ⟨by rw [mul_div_assoc]; exact key, by linarith⟩

theorem rat_slit (hu : u ∈ H) {E : ℂ} (hE : η ≤ ‖E‖) (hE1 : ‖E‖ ≤ 1) (h : Near u v η) :
    rat u v E ∈ Complex.slitPlane ∧ 5 / 8 ≤ ‖rat u v E‖ ∧ ‖rat u v E‖ ≤ 11 / 8 := by
  have h1 := (rat_near hu hE hE1 h).2
  refine ⟨Or.inl ?_, ?_, ?_⟩
  · have h2 := (abs_le.1 (Complex.abs_re_le_norm (rat u v E - 1))).1
    rw [Complex.sub_re, Complex.one_re] at h2; linarith
  · have := norm_sub_norm_le (1 : ℂ) (1 - rat u v E)
    rw [norm_one, norm_sub_rev, sub_sub_cancel] at this; linarith
  · have := norm_le_norm_add_norm_sub (1 : ℂ) (rat u v E)
    rw [norm_one, norm_sub_rev] at this; linarith

end IGBlueprint.Lib.N49_5Fin
