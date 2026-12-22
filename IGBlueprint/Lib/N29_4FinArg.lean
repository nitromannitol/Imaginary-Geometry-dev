import IGBlueprint.Lib.MathlibAll

/-! # Node 29.4: elementary estimates for sums of arguments

`N = b - c (2 arg(y - W) + Σ r_i arg(y - V_i) + e (arg(y - R) - arg(y - L))) - χ D` against
`A = W + ½ Σ r_i V_i + ½ e (R - L)`, for `y` high in the half-plane and real `W, V_i, L, R`. -/

set_option autoImplicit false
noncomputable section

open Complex Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_4Fin

/-- The Poisson factor `-Im (y - u)⁻¹`. -/
def Pk (y : ℂ) (u : ℝ) : ℝ := -((y - u)⁻¹).im

theorem ne_of_im {y : ℂ} (hy : 0 < y.im) (u : ℝ) : y - u ≠ 0 := fun h => by
  have := congrArg Complex.im h; simp at this; linarith

theorem im_le_norm_sub {y : ℂ} (u : ℝ) : y.im ≤ ‖y - u‖ := by
  have := (le_abs_self _).trans (abs_im_le_norm (y - u)); simpa using this

theorem hasDerivAt_arg {y : ℂ} (hy : 0 < y.im) (u : ℝ) :
    HasDerivAt (fun v : ℝ => arg (y - v)) (Pk y u) u := by
  have h1 : HasDerivAt (fun v : ℝ => y - (v : ℂ)) (-1) u := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_sub y
  have h2 := h1.clog_real (Or.inr (by simpa using hy.ne'))
  have h3 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt u h2
  have e : (Complex.imCLM (-1 / (y - (u : ℂ)))) = Pk y u := by
    simp [Pk, div_eq_mul_inv]
  rw [e] at h3
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
  simp [Complex.log_im]

theorem abs_Pk_le {y : ℂ} {m : ℝ} (hm : 0 < m) (hy : m ≤ y.im) (u : ℝ) : |Pk y u| ≤ 1 / m := by
  have h1 : m ≤ ‖y - u‖ := hy.trans (im_le_norm_sub u)
  rw [Pk, abs_neg]
  refine (abs_im_le_norm _).trans ?_
  rw [norm_inv, one_div]
  exact inv_anti₀ hm h1

theorem inv_sub_inv_le {x y : ℂ} {m : ℝ} (hm : 0 < m) (hx : m ≤ ‖x‖) (hy : m ≤ ‖y‖) :
    ‖x⁻¹ - y⁻¹‖ ≤ ‖x - y‖ / m ^ 2 := by
  have hx0 : x ≠ 0 := norm_pos_iff.1 (hm.trans_le hx)
  have hy0 : y ≠ 0 := norm_pos_iff.1 (hm.trans_le hy)
  rw [inv_sub_inv hx0 hy0, norm_div, norm_mul, norm_sub_rev]
  refine div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) ?_
  rw [sq]; gcongr

theorem Pk_sub_y {y y' : ℂ} {m : ℝ} (hm : 0 < m) (hy : m ≤ y.im) (hy' : m ≤ y'.im) (u : ℝ) :
    |Pk y' u - Pk y u| ≤ ‖y' - y‖ / m ^ 2 := by
  have h := inv_sub_inv_le hm (hy.trans (im_le_norm_sub u)) (hy'.trans (im_le_norm_sub u))
  have e : Pk y' u - Pk y u = ((y - u)⁻¹ - (y' - u)⁻¹).im := by simp [Pk]; ring
  rw [e]
  refine (abs_im_le_norm _).trans (h.trans (le_of_eq ?_))
  rw [norm_sub_rev]; congr 2; ring

theorem Pk_sub_u {y : ℂ} {m : ℝ} (hm : 0 < m) (hy : m ≤ y.im) (u v : ℝ) :
    |Pk y v - Pk y u| ≤ |v - u| / m ^ 2 := by
  have h := inv_sub_inv_le hm (hy.trans (im_le_norm_sub u)) (hy.trans (im_le_norm_sub v))
  have e : Pk y v - Pk y u = ((y - u)⁻¹ - (y - v)⁻¹).im := by simp [Pk]; ring
  rw [e]
  refine (abs_im_le_norm _).trans (h.trans (le_of_eq ?_))
  congr 1
  rw [show y - (u : ℂ) - (y - v) = ((v - u : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs]

/-- Mean value theorem in the real argument. -/
theorem arg_mvt {y : ℂ} (hy : 0 < y.im) {u v : ℝ} (h : u ≤ v) :
    ∃ x ∈ Icc u v, arg (y - v) - arg (y - u) = Pk y x * (v - u) := by
  rcases h.eq_or_lt with rfl | h
  · exact ⟨u, ⟨le_rfl, le_rfl⟩, by simp⟩
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope (fun v : ℝ => arg (y - v)) (Pk y) h
    (fun x _ => (hasDerivAt_arg hy x).continuousAt.continuousWithinAt)
    fun x _ => hasDerivAt_arg hy x
  refine ⟨x, Ioo_subset_Icc_self hx, ?_⟩
  rw [he]; field_simp [sub_ne_zero.2 h.ne']

theorem arg_lip_y {y y' : ℂ} {m : ℝ} (hm : 0 < m) (hy : m ≤ y.im) (hy' : m ≤ y'.im) (u : ℝ) :
    |arg (y' - u) - arg (y - u)| ≤ ‖y' - y‖ / m := by
  have hconv : Convex ℝ {z : ℂ | m ≤ z.im} :=
    convex_halfSpace_ge (f := fun z : ℂ => z.im) Complex.imLm.isLinear m
  have hd : ∀ z ∈ {z : ℂ | m ≤ z.im}, HasDerivWithinAt (fun z : ℂ => log (z - u)) (z - u)⁻¹
      {z : ℂ | m ≤ z.im} z := fun z hz => by
    have h1 : 0 < z.im := hm.trans_le hz
    have := ((hasDerivAt_id z).sub_const (u : ℂ)).clog (Or.inr (by simpa using h1.ne'))
    simpa using this.hasDerivWithinAt
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1 / m) hd (fun z hz => by
    rw [norm_inv, one_div]
    exact inv_anti₀ hm (le_trans hz (im_le_norm_sub u))) hy hy'
  rw [← log_im, ← log_im, ← sub_im]
  exact (abs_im_le_norm _).trans (h.trans (le_of_eq (by ring)))

theorem arg_lip_u {y : ℂ} {m : ℝ} (hm : 0 < m) (hy : m ≤ y.im) (u v : ℝ) :
    |arg (y - v) - arg (y - u)| ≤ |v - u| / m := by
  wlog h : u ≤ v generalizing u v
  · rw [abs_sub_comm, abs_sub_comm v u]; exact this v u (le_of_not_ge h)
  obtain ⟨x, -, he⟩ := arg_mvt (hm.trans_le hy) h
  rw [he, abs_mul]
  calc _ ≤ 1 / m * |v - u| := by gcongr; exact abs_Pk_le hm hy x
    _ = _ := by ring

theorem arg_second {y : ℂ} {m : ℝ} (hm : 0 < m) (hy : m ≤ y.im) (u v : ℝ) :
    |arg (y - v) - arg (y - u) - Pk y u * (v - u)| ≤ (v - u) ^ 2 / m ^ 2 := by
  have hyi := hm.trans_le hy
  have key : ∃ x, |x - u| ≤ |v - u| ∧ arg (y - v) - arg (y - u) = Pk y x * (v - u) := by
    rcases le_total u v with h | h
    · obtain ⟨x, hx, he⟩ := arg_mvt hyi h
      exact ⟨x, by rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith)]; linarith [hx.2], he⟩
    · obtain ⟨x, hx, he⟩ := arg_mvt hyi h
      exact ⟨x, by rw [abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith)]; linarith [hx.1],
        by linear_combination -he⟩
  obtain ⟨x, hx, he⟩ := key
  rw [he, ← sub_mul, abs_mul]
  calc _ ≤ |x - u| / m ^ 2 * |v - u| := by gcongr; exact Pk_sub_u hm hy u x
    _ ≤ |v - u| / m ^ 2 * |v - u| := by gcongr
    _ = _ := by rw [← sq_abs (v - u)]; ring

theorem arg_cross {y y' : ℂ} {m : ℝ} (hm : 0 < m) (hy : m ≤ y.im) (hy' : m ≤ y'.im) {u v : ℝ}
    (h : u ≤ v) : |(arg (y' - v) - arg (y' - u)) - (arg (y - v) - arg (y - u))| ≤
      (v - u) * ‖y' - y‖ / m ^ 2 := by
  rcases h.eq_or_lt with rfl | h
  · simp
  obtain ⟨x, -, he⟩ := exists_hasDerivAt_eq_slope (fun v : ℝ => arg (y' - v) - arg (y - v))
    (fun u => Pk y' u - Pk y u) h
    (fun x _ => ((hasDerivAt_arg (hm.trans_le hy') x).sub
      (hasDerivAt_arg (hm.trans_le hy) x)).continuousAt.continuousWithinAt)
    fun x _ => (hasDerivAt_arg (hm.trans_le hy') x).sub (hasDerivAt_arg (hm.trans_le hy) x)
  have h0 : v - u ≠ 0 := sub_ne_zero.2 h.ne'
  have e : (arg (y' - v) - arg (y' - u)) - (arg (y - v) - arg (y - u)) =
      (Pk y' x - Pk y x) * (v - u) := by rw [he]; field_simp; ring
  rw [e, abs_mul, abs_of_pos (by linarith : 0 < v - u)]
  calc _ ≤ ‖y' - y‖ / m ^ 2 * (v - u) :=
        mul_le_mul_of_nonneg_right (Pk_sub_y hm hy hy' x) (by linarith)
    _ = _ := by ring

/-! ### The sums -/

variable {ι : Type*} [Fintype ι]

/-- The force mean as a function of the data. -/
def NN (b c χ : ℝ) (r : ι → ℝ) (y : ℂ) (W : ℝ) (V : ι → ℝ) (e L R D : ℝ) : ℝ :=
  b - c * (2 * arg (y - W) + ∑ i, r i * arg (y - V i) + e * (arg (y - R) - arg (y - L))) - χ * D

/-- The first coefficient. -/
def AA (r : ι → ℝ) (W : ℝ) (V : ι → ℝ) (e L R : ℝ) : ℝ :=
  W + (∑ i, r i * V i) / 2 + e * (R - L) / 2

variable {b c χ : ℝ} {r : ι → ℝ} {y y' : ℂ} {W W' e L L' R R' D D' E B : ℝ} {V V' : ι → ℝ}

/-- **Increments.** -/
theorem NN_inc (hc : 0 ≤ c) (hy : 1 ≤ y.im) (hy' : 1 ≤ y'.im) (hLR' : L' ≤ R')
    (hL : L' ≤ L) (hR : R ≤ R') (hE : |e| * (R' - L') ≤ E)
    (hB : ∑ i, |r i| * |V' i - V i| + |e| * ((R' - L') - (R - L)) ≤ B) :
    |NN b c χ r y' W' V' e L' R' D' - NN b c χ r y W V e L R D -
        (-(2 * c * Pk y W)) * (AA r W' V' e L' R' - AA r W V e L R)| ≤
      c * (4 * (AA r W' V' e L' R' - AA r W V e L R) ^ 2 + (2 + ∑ i, |r i| + E) * ‖y' - y‖ +
        (2 + B) * (∑ i, |r i| * |V' i - V i| + |e| * ((R' - L') - (R - L)))) + |χ| * |D' - D| := by
  set v := ∑ i, |r i| * |V' i - V i| with hv
  set ee := |e| * ((R' - L') - (R - L)) with hee
  set dy := ‖y' - y‖ with hdy
  set dA := AA r W' V' e L' R' - AA r W V e L R with hdA
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun i _ => by positivity
  have hee0 : 0 ≤ ee := mul_nonneg (abs_nonneg _) (by linarith)
  have hdy0 : 0 ≤ dy := norm_nonneg _
  have one : (0:ℝ) < 1 := one_pos
  -- the increments of the driver
  set q := (∑ i, r i * (V' i - V i)) / 2 + e * ((R' - L') - (R - L)) / 2 with hq
  have hqle : |q| ≤ (v + ee) / 2 := by
    rw [hq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_div, abs_two, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (R' - L') - (R - L))]
    have : |∑ i, r i * (V' i - V i)| ≤ v := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => (abs_mul _ _).le)
    rw [hee]; linarith
  have hW : W' - W = dA - q := by
    rw [hdA, hq]; unfold AA
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  -- first term
  set T1 := arg (y' - W') - arg (y - W) - Pk y W * (W' - W) with hT1
  have h1 : |T1| ≤ dy + (W' - W) ^ 2 := by
    have a1 := arg_lip_y one hy hy' W'
    have a2 := arg_second one hy W W'
    rw [div_one] at a1
    rw [one_pow, div_one] at a2
    calc |T1| = |(arg (y' - W') - arg (y - W')) + (arg (y - W') - arg (y - W) - Pk y W * (W' - W))| := by
          rw [hT1]; ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add a1 a2)
  have hsq : (W' - W) ^ 2 ≤ 2 * dA ^ 2 + B * (v + ee) / 2 := by
    rw [hW]
    have : q ^ 2 ≤ ((v + ee) / 2) ^ 2 := by rw [← sq_abs q]; gcongr
    nlinarith [sq_nonneg (dA + q), mul_nonneg (by linarith : 0 ≤ v + ee) (by linarith : 0 ≤ B - (v + ee))]
  -- second term
  set T2 := ∑ i, r i * (arg (y' - V' i) - arg (y - V i)) with hT2
  have h2 : |T2| ≤ (∑ i, |r i|) * dy + v := by
    rw [Finset.sum_mul, hv, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, ← mul_add]
    gcongr
    have a1 := arg_lip_y one hy hy' (V' i)
    have a2 := arg_lip_u one hy (V i) (V' i)
    rw [div_one] at a1 a2
    calc _ = |(arg (y' - V' i) - arg (y - V' i)) + (arg (y - V' i) - arg (y - V i))| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add a1 a2)
  -- third term
  set T3 := e * ((arg (y' - R') - arg (y' - L')) - (arg (y - R) - arg (y - L))) with hT3
  have h3 : |T3| ≤ E * dy + ee := by
    have a1 := arg_cross one hy hy' hLR'
    have a2 := arg_lip_u one hy R R'
    have a3 := arg_lip_u one hy L' L
    rw [one_pow, div_one] at a1
    rw [div_one, abs_of_nonneg (sub_nonneg.2 hR)] at a2
    rw [div_one, abs_of_nonneg (sub_nonneg.2 hL)] at a3
    rw [hT3, abs_mul]
    calc |e| * |(arg (y' - R') - arg (y' - L')) - (arg (y - R) - arg (y - L))|
        = |e| * |((arg (y' - R') - arg (y' - L')) - (arg (y - R') - arg (y - L'))) +
          (arg (y - R') - arg (y - R)) + (arg (y - L) - arg (y - L'))| := by ring_nf
      _ ≤ |e| * ((R' - L') * dy + (R' - R) + (L - L')) := by
          gcongr
          exact (abs_add_three _ _ _).trans (by gcongr)
      _ = |e| * (R' - L') * dy + ee := by rw [hee]; ring
      _ ≤ _ := by gcongr
  have hsplit : NN b c χ r y' W' V' e L' R' D' - NN b c χ r y W V e L R D - (-(2 * c * Pk y W)) * dA =
      -c * (2 * T1 + T2 + T3 - 2 * (Pk y W * q)) - χ * (D' - D) := by
    have hT1' : T1 = arg (y' - W') - arg (y - W) - Pk y W * (dA - q) := by rw [hT1, hW]
    rw [hT1', hT2, hT3]; unfold NN
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [hsplit]
  have h4 : |2 * (Pk y W * q)| ≤ v + ee := by
    rw [abs_mul, abs_two, abs_mul]
    have := abs_Pk_le one hy W
    rw [div_one] at this
    nlinarith [abs_nonneg q, abs_nonneg (Pk y W)]
  have h5 : |2 * T1 + T2 + T3 - 2 * (Pk y W * q)| ≤
      4 * dA ^ 2 + (2 + ∑ i, |r i| + E) * dy + (2 + B) * (v + ee) := by
    have hB0 : 0 ≤ B := by linarith
    calc _ ≤ 2 * |T1| + |T2| + |T3| + |2 * (Pk y W * q)| := by
          refine (abs_sub _ _).trans ?_
          gcongr
          refine (abs_add_three _ _ _).trans ?_
          rw [abs_mul, abs_two]
      _ ≤ 2 * (dy + (2 * dA ^ 2 + B * (v + ee) / 2)) + ((∑ i, |r i|) * dy + v) + (E * dy + ee) +
          (v + ee) := by gcongr; exact h1.trans (by gcongr)
      _ = _ := by ring
  calc _ ≤ |-c * (2 * T1 + T2 + T3 - 2 * (Pk y W * q))| + |χ * (D' - D)| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hc]
      gcongr

/-- **The read-out** at `y` close to `i ρ`. -/
theorem NN_read {ρ m U : ℝ} (hc : 0 ≤ c) (hρ : 1 ≤ ρ) (hm : 0 ≤ m) (hU : 0 ≤ U)
    (hyρ : ‖y - ρ * I‖ ≤ m / ρ)
    (hyi : ρ / 2 ≤ y.im) (hW : |W| ≤ U) (hV : ∀ i, |V i| ≤ U) (hL : |L| ≤ U) (hR : |R| ≤ U)
    (hLR : L ≤ R) (hE : |e| * (R - L) ≤ E) (hD : |D| ≤ m / ρ ^ 2) :
    |ρ * (NN b c χ r y W V e L R D - (b - c * (2 + ∑ i, r i) * (π / 2))) + 2 * c * AA r W V e L R| ≤
      (c * ((2 + ∑ i, |r i|) * (2 * m + U ^ 2) + E * (4 * m + U)) + |χ| * m) / ρ := by
  have hρ0 : 0 < ρ := by linarith
  have hIi : ((ρ : ℂ) * I).im = ρ := by simp
  have hhalf : ρ / 2 ≤ ((ρ : ℂ) * I).im := by rw [hIi]; linarith
  have hP : Pk (ρ * I) 0 = 1 / ρ := by
    simp [Pk, mul_inv, one_div]
  have harg : arg ((ρ : ℂ) * I) = π / 2 := by
    rw [Complex.arg_real_mul _ hρ0, Complex.arg_I]
  have key : ∀ u : ℝ, |u| ≤ U → |ρ * (arg (y - u) - π / 2) - u| ≤ (2 * m + U ^ 2) / ρ := by
    intro u hu
    have h1 := arg_lip_y (half_pos hρ0) hhalf hyi u
    have h2 := arg_second hρ0 hIi.ge 0 u
    rw [hP] at h2
    simp only [ofReal_zero, sub_zero, harg] at h2
    have h3 : ‖y - ρ * I‖ / (ρ / 2) ≤ 2 * m / ρ ^ 2 := by
      calc _ ≤ m / ρ / (ρ / 2) := by gcongr
        _ = _ := by field_simp
    have h4 : u ^ 2 / ρ ^ 2 ≤ U ^ 2 / ρ ^ 2 := by rw [← sq_abs u]; gcongr
    calc |ρ * (arg (y - u) - π / 2) - u|
        = ρ * |(arg (y - u) - arg (ρ * I - u)) + (arg (ρ * I - u) - π / 2 - 1 / ρ * u)| := by
          rw [← abs_of_pos hρ0, ← abs_mul, abs_of_pos hρ0]; congr 1; field_simp; ring
      _ ≤ ρ * (2 * m / ρ ^ 2 + U ^ 2 / ρ ^ 2) := by
          gcongr
          exact (abs_add_le _ _).trans (add_le_add (h1.trans h3) (h2.trans h4))
      _ = _ := by field_simp
  have keye : |ρ * (arg (y - R) - arg (y - L)) - (R - L)| ≤ (R - L) * (4 * m + U) / ρ := by
    have h1 := arg_cross (half_pos hρ0) hhalf hyi hLR
    obtain ⟨x, hx, he⟩ := arg_mvt (y := ρ * I) (by rw [hIi]; exact hρ0) hLR
    have hxU : |x| ≤ U := abs_le.2 ⟨(abs_le.1 hL).1.trans hx.1, hx.2.trans (abs_le.1 hR).2⟩
    have h2 := Pk_sub_u hρ0 hIi.ge 0 x
    rw [hP, sub_zero] at h2
    have hRL : 0 ≤ R - L := by linarith
    have h3 : (R - L) * ‖y - ρ * I‖ / (ρ / 2) ^ 2 ≤ (R - L) * (4 * m) / ρ ^ 2 := by
      calc _ ≤ (R - L) * (m / ρ) / (ρ / 2) ^ 2 := by gcongr
        _ = (R - L) * (4 * m) / ρ ^ 2 * (1 / ρ) := by field_simp; ring
        _ ≤ (R - L) * (4 * m) / ρ ^ 2 * 1 := by
            gcongr; rw [div_le_one hρ0]; exact hρ
        _ = _ := by ring
    calc _ = ρ * |((arg (y - R) - arg (y - L)) - (arg (ρ * I - R) - arg (ρ * I - L))) +
          (Pk (ρ * I) x - 1 / ρ) * (R - L)| := by
          rw [← abs_of_pos hρ0, ← abs_mul, abs_of_pos hρ0]; congr 1
          rw [sub_mul, ← he]; field_simp; ring
      _ ≤ ρ * ((R - L) * (4 * m) / ρ ^ 2 + U / ρ ^ 2 * (R - L)) := by
          gcongr
          refine (abs_add_le _ _).trans (add_le_add (h1.trans h3) ?_)
          rw [abs_mul, abs_of_nonneg hRL]
          gcongr
          exact h2.trans (by gcongr)
      _ = _ := by field_simp
  have hsplit : ρ * (NN b c χ r y W V e L R D - (b - c * (2 + ∑ i, r i) * (π / 2))) +
      2 * c * AA r W V e L R =
      -c * (2 * (ρ * (arg (y - W) - π / 2) - W) +
        ∑ i, r i * (ρ * (arg (y - V i) - π / 2) - V i) +
        e * (ρ * (arg (y - R) - arg (y - L)) - (R - L))) - χ * (ρ * D) := by
    unfold NN AA
    have e1 : ∑ i, r i * (ρ * (arg (y - V i) - π / 2) - V i) =
        ρ * ∑ i, r i * arg (y - V i) - ρ * (π / 2) * ∑ i, r i - ∑ i, r i * V i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1]; ring
  rw [hsplit]
  have hs : |∑ i, r i * (ρ * (arg (y - V i) - π / 2) - V i)| ≤
      (∑ i, |r i|) * ((2 * m + U ^ 2) / ρ) := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]; gcongr; exact key _ (hV i)
  have he : |e * (ρ * (arg (y - R) - arg (y - L)) - (R - L))| ≤ E * ((4 * m + U) / ρ) := by
    rw [abs_mul]
    calc _ ≤ |e| * ((R - L) * (4 * m + U) / ρ) := by gcongr
      _ = |e| * (R - L) * ((4 * m + U) / ρ) := by ring
      _ ≤ _ := by gcongr
  have hDρ : |ρ * D| ≤ m / ρ := by
    rw [abs_mul, abs_of_pos hρ0]
    calc _ ≤ ρ * (m / ρ ^ 2) := by gcongr
      _ = _ := by field_simp
  calc _ ≤ c * (2 * ((2 * m + U ^ 2) / ρ) + (∑ i, |r i|) * ((2 * m + U ^ 2) / ρ) +
        E * ((4 * m + U) / ρ)) + |χ| * (m / ρ) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hc]
        gcongr
        refine (abs_add_three _ _ _).trans ?_
        rw [abs_mul, abs_two]
        gcongr
        exact key _ hW
    _ = _ := by ring

theorem NN_abs_le (hc : 0 ≤ c) (hy : 1 ≤ y.im) (hLR : L ≤ R) (hE : |e| * (R - L) ≤ E)
    (hD : |D| ≤ 1) :
    |NN b c χ r y W V e L R D| ≤ |b| + c * ((2 + ∑ i, |r i|) * π + E) + |χ| := by
  have hp : ∀ u : ℝ, |arg (y - u)| ≤ π := fun u => abs_arg_le_pi _
  have h3 := arg_lip_u one_pos hy L R
  rw [div_one, abs_of_nonneg (sub_nonneg.2 hLR)] at h3
  have hs : |∑ i, r i * arg (y - V i)| ≤ (∑ i, |r i|) * π := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]; gcongr; exact hp _
  unfold NN
  calc _ ≤ |b| + c * (2 * π + (∑ i, |r i|) * π + E) + |χ| * 1 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul χ]
        gcongr
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hc]
        gcongr
        refine (abs_add_three _ _ _).trans ?_
        rw [abs_mul, abs_two, abs_mul e]
        gcongr
        · exact hp _
        · exact (mul_le_mul_of_nonneg_left h3 (abs_nonneg e)).trans hE
    _ = _ := by ring

end IGBlueprint.Lib.N29_4Fin
