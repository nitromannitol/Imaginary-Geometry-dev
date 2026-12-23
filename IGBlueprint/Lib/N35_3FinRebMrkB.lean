import IGBlueprint.Lib.N35_3FinRebRate

/-!
# Node 35.3: every mark follows the lift of the moving automorphism
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

namespace Reb

variable {W W' : Angle} {a : ℂ} {θ : ℝ} {p : ℝ≥0}

/-- The speed of the lifted mark at a time without collision. -/
theorem hasDerivAt_liftmark (h : Chain W W' a θ p) {V : ℝ → ℝ} {u : ℝ} (hu : u ∈ Ioo 0 (p:ℝ))
    (hg : V u - W u.toNNReal ∈ Ioo 0 (2*π))
    (hV : HasDerivAt V (Real.cot ((V u - W u.toNNReal)/2)) u) :
    HasDerivAt (fun x => lift35 (ang W a θ x) (cen W a θ x) (V x))
      (rate (radialImageFactor W u a)^2 * Real.cot ((lift35 (ang W a θ u) (cen W a θ u) (V u) -
        lift35 (ang W a θ u) (cen W a θ u) (W u.toNNReal))/2)) u := by
  have hu' := Ioo_subset_Icc_self hu
  have hp : pos W a u ∈ D := pos_mem h.ha hu.2.le
  have hC : cen W a θ u ∈ D := cen_mem h.ha θ hu.2.le
  have hq : radialImageFactor W u a ∈ D := img_mem h.ha hu'
  have hn : ∀ x : ℝ, ‖cis x‖ ≤ 1 := fun x => (IGBlueprint.Lib.norm_cis x).le
  have hst : HasDerivAt (fun x => star (pos W a x)) (star (pos W a u * radQ (radialImageFactor W u a))) u :=
    (hasDerivAt_pos h.ha hu).star
  have hz := (hst.mul (hasDerivAt_cis hV)).const_sub 1
  have ha' := hasDerivAt_arg hz (sub_slit hp (hn _))
  have hd := (hV.sub (hasDerivAt_ang h.cW h.ha θ hu)).sub (ha'.const_mul 2)
  simp only [lift_pos W a θ]
  refine hd.congr_deriv ?_
  simp only [← lift_pos W a θ]
  have hG := lift_gap (θ := ang W a θ u) hC hg
  obtain ⟨c1, c2⟩ := cot_cis hG
  obtain ⟨c3, c4⟩ := cot_cis hg
  have he0 := cne (W u.toNNReal)
  have hf0 := cne (V u)
  have hdiv : ∀ x y : ℝ, cis (x - y) = cis x/cis y := fun x y => by
    rw [sub_eq_add_neg, cadd, cneg, div_eq_mul_inv]
  have hef : cis (V u) - cis (W u.toNNReal) ≠ 0 := by
    rw [hdiv, div_sub_one he0] at c4
    exact fun h0 => c4 (by rw [h0, zero_div])
  have h1 : 1 - star (pos W a u) * cis (V u) ≠ 0 := sub_pos hp (hn _)
  have h3 : 1 - star (pos W a u) * cis (W u.toNNReal) ≠ 0 := sub_pos hp (hn _)
  have hcs : ∀ x : ℝ, cis x - pos W a u ≠ 0 := fun x h0 => by
    have h5 := mem_D.1 hp
    rw [← sub_eq_zero.1 h0, IGBlueprint.Lib.norm_cis] at h5
    exact lt_irrefl _ h5
  have h5 : 1 - pos W a u * star (pos W a u) ≠ 0 := by
    rw [mul_comm]
    exact one_sub_star_ne hp
  have hqe : radialImageFactor W u a = pos W a u/cis (W u.toNNReal) := by
    rw [img_eq, cneg, div_eq_mul_inv]
  have hqs : star (radialImageFactor W u a) = star (pos W a u) * cis (W u.toNNReal) := by
    rw [img_eq, star_mul, cstar, cneg, inv_inv, mul_comm]
  have hrs : ∀ q : ℂ, star (radQ q) = (1 + star q)/(1 - star q) := fun q => by
    unfold radQ
    simp only [Complex.star_def, map_div₀, map_add, map_sub, map_one]
  have hlift : ∀ x : ℝ, cis (lift35 (ang W a θ u) (cen W a θ u) x) =
      cis (-ang W a θ u) * (cis x * (1 - pos W a u/cis x)/(1 - star (pos W a u) * cis x)) := fun x => by
    have h7 := sub_pos hp (hn x)
    have h8 := hcs x
    have h9 := cne x
    rw [lift_pos, sub_eq_add_neg (x - ang W a θ u), cadd, cneg (2*_), ctwo_arg h7, sub_eq_add_neg x, cadd,
      star_sub, star_one, star_mul, star_star, cstar, inv_div]
    rw [mul_comm (cis x)⁻¹, ← div_eq_mul_inv]
    ring
  apply Complex.ofReal_injective
  have key := mark_alg (e := cis (W u.toNNReal)) (f := cis (V u)) (a := pos W a u) (A := star (pos W a u))
    (J := Complex.I) he0 hf0 hef h1 (hcs _) h3 (hcs _) h5 Complex.I_ne_zero Complex.I_sq
    (V := ((Real.cot ((V u - W u.toNNReal)/2) : ℝ) : ℂ))
    (F := radialDerivFactor (radialImageFactor W u a)) (F' := star (radialDerivFactor (radialImageFactor W u a)))
    (X := -(star (pos W a u * radQ (radialImageFactor W u a)) * cis (V u) +
      star (pos W a u) * (Complex.I * ((Real.cot ((V u - W u.toNNReal)/2) : ℝ) : ℂ) * cis (V u)))/
        (1 - star (pos W a u) * cis (V u)))
    (X' := star (-(star (pos W a u * radQ (radialImageFactor W u a)) * cis (V u) +
      star (pos W a u) * (Complex.I * ((Real.cot ((V u - W u.toNNReal)/2) : ℝ) : ℂ) * cis (V u)))/
        (1 - star (pos W a u) * cis (V u))))
    (R := cis (lift35 (ang W a θ u) (cen W a θ u) (V u) - lift35 (ang W a θ u) (cen W a θ u) (W u.toNNReal)))
    (by rw [c3, hdiv]) (by rw [hqe]; rfl)
    (by
      unfold radialDerivFactor
      rw [← hqs]
      simp only [Complex.star_def, map_div₀, map_sub, map_one, map_pow, Complex.conj_ofNat])
    (by rw [star_mul, hrs, hqs]; ring)
    (by
      rw [star_div₀, star_neg, star_add, star_mul, star_star, star_mul, star_star, star_mul, star_mul, cstar,
        star_sub, star_one, star_mul, star_star, cstar, Complex.star_def, Complex.conj_ofReal, Complex.conj_I, hqe]
      unfold radQ
      ring)
    (by
      rw [hdiv, hlift, hlift, mul_div_mul_left _ _ (cne _)])
  have hrate : ((rate (radialImageFactor W u a) : ℝ) : ℂ) = (1 - pos W a u * star (pos W a u))/
      ((1 - pos W a u/cis (W u.toNNReal))*(1 - star (pos W a u) * cis (W u.toNNReal))) := by
    unfold rate
    rw [← hqe, ← hqs]
    push_cast
    rw [← Complex.mul_conj, map_sub, map_one, ← Complex.star_def, norm_img, ← Complex.ofReal_pow,
      ← star_mul_self, mul_comm (star (pos W a u))]
  rw [Complex.ofReal_mul, Complex.ofReal_pow, hrate, c1, ← key]
  push_cast
  rw [im_eq, im_eq]
  rfl

/-- A function on a compact interval with a continuous derivative inside is absolutely continuous. -/
theorem ac_of_deriv {f f' : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    (hd : ∀ u ∈ Ioo 0 T, HasDerivAt f (f' u) u) (hc : ContinuousOn f' (Icc 0 T)) :
    AbsolutelyContinuousOnInterval f 0 T := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have h1 : LipschitzOnWith M.toNNReal f (Ioo 0 T) := by
    refine (convex_Ioo 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (f' := f')
      (fun u hu => (hd u hu).hasDerivWithinAt) fun u hu => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact (hM u (Ioo_subset_Icc_self hu)).trans (Real.le_coe_toNNReal M)
  rcases eq_or_lt_of_le hT with h0 | h0
  · subst h0
    have : LipschitzOnWith 0 f (uIcc 0 0) := by
      rw [uIcc_self]
      exact LipschitzOnWith.of_dist_le_mul fun x hx y hy => by rw [hx, hy]; simp
    exact this.absolutelyContinuousOnInterval
  · have h2 : LipschitzOnWith M.toNNReal f (closure (Ioo 0 T)) := by
      refine h1.closure ?_
      rwa [closure_Ioo h0.ne]
    rw [closure_Ioo h0.ne, ← uIcc_of_le hT] at h2
    exact h2.absolutelyContinuousOnInterval

/-- The lifted mark is absolutely continuous. -/
theorem ac_liftmark (h : Chain W W' a θ p) {V : ℝ → ℝ} (hV : AbsolutelyContinuousOnInterval V 0 p) :
    AbsolutelyContinuousOnInterval (fun x => lift35 (ang W a θ x) (cen W a θ x) (V x)) 0 p := by
  have hp0 : (0:ℝ) ≤ p := p.2
  have hu : uIcc 0 (p:ℝ) = Icc 0 (p:ℝ) := uIcc_of_le hp0
  -- the position and the angle
  have hR : ContinuousOn (fun u => pos W a u * radQ (radialImageFactor W u a)) (Icc 0 (p:ℝ)) :=
    (contOn_pos h.ha).mul (continuousOn_radialQ.comp (contOn_img h.cW h.ha) fun _ hx => img_mem h.ha hx)
  have h1 : AbsolutelyContinuousOnInterval (pos W a) 0 p :=
    ac_of_deriv hp0 (contOn_pos h.ha) (fun u hu => hasDerivAt_pos h.ha hu) hR
  have h2 : AbsolutelyContinuousOnInterval (ldr W a) 0 p :=
    ac_of_deriv hp0 (contOn_ldr h.cW h.ha) (fun u hu => hasDerivAt_ldr h.cW h.ha hu) (contOn_dfac h.cW h.ha)
  have h3 : AbsolutelyContinuousOnInterval (ang W a θ) 0 p := by
    have h4 : LipschitzWith 1 Complex.im := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Complex.dist_eq, ← Complex.sub_im]
      exact Complex.abs_im_le_norm _
    have h5 := h4.comp_absolutelyContinuousOnInterval h2
    have h6 : AbsolutelyContinuousOnInterval (fun _ : ℝ => θ) 0 p :=
      (LipschitzWith.const θ).lipschitzOnWith.absolutelyContinuousOnInterval
    exact h6.add h5
  have h4 : AbsolutelyContinuousOnInterval (fun x => star (pos W a x)) 0 p :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y : ℂ => by
      rw [NNReal.coe_one, one_mul, dist_star_star]).comp_absolutelyContinuousOnInterval h1
  have h5 : AbsolutelyContinuousOnInterval (fun x => cis (V x)) 0 p := by
    have hl : LipschitzWith 1 cis := by
      refine lipschitzWith_of_nnnorm_deriv_le (fun x => (hasDerivAt_cis (hasDerivAt_id x)).differentiableAt)
        fun x => ?_
      have := (hasDerivAt_cis (hasDerivAt_id x)).deriv
      rw [← NNReal.coe_le_coe, coe_nnnorm, show (fun u : ℝ => cis (id u)) = cis from rfl] at *
      rw [this, norm_mul, IGBlueprint.Lib.norm_cis]
      simp
    exact hl.comp_absolutelyContinuousOnInterval hV
  have h6 : AbsolutelyContinuousOnInterval (fun x => star (pos W a x) * cis (V x)) 0 p := h4.smul h5
  -- the argument is Lipschitz away from the circle
  obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 hp0⟩ (contOn_pos h.ha).norm
  set ρ := ‖pos W a u₀‖ with hρ
  have hρ1 : ρ < 1 := mem_D.1 (pos_mem h.ha hu₀.2)
  have h7 : LipschitzOnWith (Real.toNNReal (1/(1-ρ))) (fun z : ℂ => (1 - z).arg) (closedBall 0 ρ) := by
    have hs : ∀ z ∈ closedBall (0:ℂ) ρ, 1 - ρ ≤ ‖1 - z‖ := fun z hz => by
      have h8 := norm_sub_norm_le (1:ℂ) z
      rw [norm_one] at h8
      linarith [mem_closedBall_zero_iff.1 hz]
    have h8 : LipschitzOnWith (Real.toNNReal (1/(1-ρ))) (fun z : ℂ => Complex.log (1 - z)) (closedBall 0 ρ) := by
      refine (convex_closedBall (0:ℂ) ρ).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (f' := fun z => -1/(1 - z)) (fun z hz => ?_) fun z hz => ?_
      · have h9 : z ∈ D := mem_D.2 ((mem_closedBall_zero_iff.1 hz).trans_lt hρ1)
        have h10 := sub_slit (d := 1) (c := star z) (by rw [mem_D, norm_star]; exact mem_D.1 h9) norm_one.le
        rw [star_star, mul_one] at h10
        exact (((hasDerivAt_id z).const_sub 1).clog h10).hasDerivWithinAt
      · rw [← NNReal.coe_le_coe, coe_nnnorm, norm_div, norm_neg, norm_one]
        refine le_trans ?_ (Real.le_coe_toNNReal _)
        exact one_div_le_one_div_of_le (by linarith) (hs z hz)
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    refine le_trans ?_ (h8.dist_le_mul x hx y hy)
    rw [Real.dist_eq, Complex.dist_eq, ← Complex.log_im, ← Complex.log_im, ← Complex.sub_im]
    exact Complex.abs_im_le_norm _
  have h8 := h7.comp_absolutelyContinuousOnInterval (g := fun x => star (pos W a x) * cis (V x)) (fun x hx => by
    rw [hu] at hx
    rw [mem_closedBall_zero_iff, norm_mul, norm_star, IGBlueprint.Lib.norm_cis, mul_one]
    exact hmax hx) h6
  have h9 := (hV.sub h3).sub (h8.const_mul 2)
  simp only [lift_pos W a θ]
  exact h9

end Reb

end IGBlueprint.Lib.N35_3
