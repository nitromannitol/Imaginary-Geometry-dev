import IGBlueprint.Lib.N11_1FinArg

/-! # Node 11.1: closeness of the derivative arguments -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Filter Topology Set Function Metric
open QuantumZipper.CA.Koebe (koebeCovConst koebeCovConst_pos koebeDistExp koebeDistExp_pos)
open IGBlueprint.Lib.N11_1FinCov (box isOpen_box box_mono)

namespace IGBlueprint.Lib.N11_1FinRail

variable {P P' : ℂ → ℂ} {a a' : ℂ → ℝ}

/-- The rail map is increasing on the bottom rail. -/
theorem Rail.mono (h : Rail P) {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) (hxy : x < y) :
    (P x).re < (P y).re := by
  have hO := isOpen_box isOpen_J (-1) 1
  have hd : ∀ t ∈ J, HasDerivAt (fun s : ℝ => (rf P (s : ℂ)).re) (deriv (rf P) t).re t := fun t ht => by
    have h1 : HasDerivAt (rf P) (deriv (rf P) t) (t : ℂ) :=
      (h.rdiff.differentiableAt (hO.mem_nhds (real_box ht))).hasDerivAt
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1.comp_ofReal
  have h1 : StrictMonoOn (fun s : ℝ => (rf P (s : ℂ)).re) J := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    have ht' : t ∈ J := interior_subset ht
    rw [(hd t ht').deriv]
    exact (h.dpos ht').1
  have h2 : (rf P (x : ℂ)).re < (rf P (y : ℂ)).re := h1 hx hy hxy
  rwa [show rf P (x : ℂ) = P x from rf_up (by simp), show rf P (y : ℂ) = P y from rf_up (by simp)]
    at h2

/-- A lift of the argument of the derivative, vanishing at the bottom rail. -/
structure Lft (P : ℂ → ℂ) (a : ℂ → ℝ) : Prop where
  cont : ContinuousOn a (box J 0 1)
  arg : ∀ z ∈ box J 0 1, IsArg (a z) (deriv P z)
  rail : ∀ x ∈ J, Tendsto a (𝓝[box J 0 1] (x : ℂ)) (𝓝 0)

theorem convex_box {A : Set ℝ} (hA : Convex ℝ A) (p r : ℝ) : Convex ℝ (box A p r) :=
  (hA.linear_preimage Complex.reLm).inter ((convex_Ioo p r).linear_preimage Complex.imLm)

theorem box_J_ne : (0 : ℝ) ∈ J := by simp [J]

theorem rail_ne {A : Set ℝ} {x : ℝ} (_hA : IsOpen A) (hx : x ∈ A) : (𝓝[box A 0 1] (x : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have h1 : box A 0 1 = A ×ℂ Ioo 0 1 := by
    ext w
    rw [Complex.mem_reProdIm]
    rfl
  rw [h1, Complex.closure_reProdIm]
  refine ⟨subset_closure (by simpa using hx), ?_⟩
  rw [closure_Ioo (by norm_num)]
  simp

theorem seg_in {S : Set ℂ} (hS : Convex ℝ S) {c z : ℂ} (hc : c ∈ S) (hz : z ∈ S) :
    ∀ t ∈ Icc (0 : ℝ) 1, c + t * (z - c) ∈ S := fun t ht => by
  have := hS.add_smul_sub_mem hc hz ht
  simpa using this

theorem Lft.low (hP : Rail P) (h : Lft P a) {c z : ℂ} (hc : c ∈ box J 0 1) (hz : z ∈ box J 0 1)
    (hcx : |c.re| ≤ 18 / 5) (hcy : c.im ≤ 1 / 2) (hx : |z.re| ≤ 18 / 5) (hy : z.im ≤ 1 / 2) :
    |a z - a c| ≤ KR / 2 := by
  have hs := seg_in (convex_box (convex_Ioo _ _) 0 1) hc hz
  have e1 : |c.im| ≤ 1 / 2 := by rwa [abs_of_pos hc.2.1]
  have e2 : |z.im| ≤ 1 / 2 := by rwa [abs_of_pos hz.2.1]
  have h1 := lift_seg (c := c) (v := z - c) (a := a) (isOpen_box isOpen_J (-1) 1) hP.rdiff hP.rinj
    (by norm_num : (0 : ℝ) < 2 / 5) (seg_low hcx e1 hx e2)
    (h.cont.comp (by fun_prop) hs) fun t ht => by
      rw [Rail.deriv_up (hs t ht).2.1]
      exact h.arg _ (hs t ht)
  rw [add_sub_cancel] at h1
  exact h1.trans (norm_seg hcx e1 hx e2)

/-- **The lift is bounded.** -/
theorem Lft.le (hP : Rail P) (h : Lft P a) {z : ℂ} (hz : z ∈ box J 0 1) (hx : |z.re| ≤ 18 / 5) :
    |a z| ≤ KR := by
  have hK := KR_pos
  -- the lower half
  have hlow : ∀ w ∈ box J 0 1, |w.re| ≤ 18 / 5 → w.im ≤ 1 / 2 → |a w| ≤ KR / 2 := fun w hw hwx hwy => by
    have := rail_ne isOpen_J box_J_ne
    have h1 : Tendsto (fun c => |a w - a c|) (𝓝[box J 0 1] ((0 : ℝ) : ℂ)) (𝓝 |a w - 0|) :=
      (tendsto_const_nhds.sub (h.rail 0 box_J_ne)).abs
    rw [sub_zero] at h1
    refine le_of_tendsto h1 ?_
    have h2 : ball (((0 : ℝ) : ℂ)) (1 / 2) ∈ 𝓝[box J 0 1] ((0 : ℝ) : ℂ) :=
      nhdsWithin_le_nhds (ball_mem_nhds _ (by norm_num))
    filter_upwards [h2, self_mem_nhdsWithin] with c hc hcb
    rw [mem_ball, dist_eq_norm, Complex.ofReal_zero, sub_zero] at hc
    refine h.low hP hcb hw ?_ ?_ hwx hwy
    · linarith [Complex.abs_re_le_norm c]
    · linarith [Complex.abs_im_le_norm c, le_abs_self c.im]
  rcases le_or_gt z.im (1 / 2) with hy | hy
  · exact (hlow z hz hx hy).trans (by linarith)
  · set m : ℂ := ⟨z.re, 1 / 2⟩ with hm
    have hmb : m ∈ box J 0 1 := ⟨hz.1, by simp only [hm]; norm_num, by simp only [hm]; norm_num⟩
    have hs := seg_in (convex_box (convex_Ioo _ _) 0 1) (turn_box hmb) (turn_box hz)
    have e1 : |(turn m).re| ≤ 18 / 5 := by rw [turn_re, abs_neg]; exact hx
    have e2 : (turn m).im = 1 / 2 := by rw [turn_im]; simp only [hm]; norm_num
    have e3 : |(turn z).re| ≤ 18 / 5 := by rw [turn_re, abs_neg]; exact hx
    have e4 : (turn z).im = 1 - z.im := turn_im z
    have e5 : |(turn m).im| ≤ 1 / 2 := by rw [e2, abs_of_pos (by norm_num)]
    have e6 : |(turn z).im| ≤ 1 / 2 := by
      rw [e4, abs_of_pos (by linarith [hz.2.2])]
      linarith
    have h1 := lift_seg (c := turn m) (v := turn z - turn m) (a := fun w => a (turn w) + Real.pi)
      (isOpen_box isOpen_J (-1) 1) hP.flip.rdiff hP.flip.rinj
      (by norm_num : (0 : ℝ) < 2 / 5) (seg_low e1 e5 e3 e6)
      ((h.cont.comp (turn_diff.continuous.comp (by fun_prop)).continuousOn
        fun t ht => turn_box (hs t ht)).add continuousOn_const) fun t ht => by
        rw [Rail.deriv_up (hs t ht).2.1, deriv_turn, neg_eq_neg_one_mul, mul_comm (-1 : ℂ)]
        refine (h.arg _ (turn_box (hs t ht))).mul (w := (-1 : ℂ)) (y := Real.pi) ⟨by norm_num, ?_⟩
        rw [Complex.exp_pi_mul_I]
        norm_num
    rw [add_sub_cancel] at h1
    have h2 := h1.trans (norm_seg e1 e5 e3 e6)
    rw [turn_turn, turn_turn, add_sub_add_right_eq_sub] at h2
    have h3 := hlow m hmb hx (by simp [hm])
    have := abs_sub_abs_le_abs_sub (a z) (a m)
    linarith

/-- The size of the rail map. -/
theorem Rail.size (h : Rail P) {z : ℂ} (hz : z ∈ box J 0 1) (hx : |z.re| < 18 / 5) :
    ‖P z - P q‖ ≤ 9 * Real.exp KR * ‖cf P‖ := by
  set A : Set ℝ := Ioo (-(18 / 5)) (18 / 5) with hA
  have hAJ : A ⊆ J := Ioo_subset_Ioo (by norm_num) (by norm_num)
  have hzA : z ∈ box A 0 1 := ⟨abs_lt.1 hx, hz.2⟩
  have h1 : ∀ w ∈ box A 0 1, ‖P z - P w‖ ≤ 9 * Real.exp KR * ‖cf P‖ := fun w hw => by
    have h2 := (convex_box (convex_Ioo _ _) 0 1).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := P)
      (C := ‖cf P‖ * Real.exp KR)
      (fun v hv => h.diff.differentiableAt ((isOpen_box isOpen_J 0 1).mem_nhds (box_mono hAJ 0 1 hv)))
      (fun v hv => by
        obtain ⟨l, h3, h4⟩ := h.deriv_log (box_mono hAJ 0 1 hv) (abs_lt.2 hv.1).le
        rw [h3, norm_mul, Complex.norm_exp]
        gcongr
        exact (Complex.re_le_norm l).trans h4) hw hzA
    refine h2.trans ?_
    have h3 : ‖z - w‖ ≤ 9 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.sub_re, Complex.sub_im]
      have e1 := abs_sub z.re w.re
      have e2 : |z.im - w.im| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hz.2.1, hz.2.2, hw.2.1, hw.2.2]
      have e3 := abs_lt.2 hw.1
      linarith
    calc _ ≤ ‖cf P‖ * Real.exp KR * 9 := by gcongr
      _ = _ := by ring
  have hqA : (7 / 2 : ℝ) ∈ A := by constructor <;> norm_num
  have := rail_ne isOpen_Ioo hqA
  have h2 : Tendsto (fun w => ‖P z - P w‖) (𝓝[box A 0 1] ((7 / 2 : ℝ) : ℂ)) (𝓝 ‖P z - P q‖) :=
    (tendsto_const_nhds.sub ((h.cont q q_low).mono ((box_mono hAJ 0 1).trans box_tall))).norm
  exact le_of_tendsto h2 (Filter.mem_of_superset self_mem_nhdsWithin h1)

theorem up_mem (h : Rail P) {z : ℂ} (hz : z ∈ box J 0 1) : 0 < (P z - P q).im := by
  rw [Complex.sub_im, h.real0 q (by simpa [q] using q_mem) (by simp [q]), sub_zero]
  exact h.up z hz

/-- The derivative of the map with the moved pole. -/
theorem Rail.mv_deriv (h : Rail P) {z : ℂ} (hz : z ∈ box J 0 1) :
    HasDerivAt (fun w => mv P (P w)) (cf P * deriv P z * ((P z - P q)⁻¹ * (P z - P q)⁻¹)) z := by
  have hne : P z - P q ≠ 0 := fun h0 => by
    have := up_mem h hz
    rw [h0] at this
    exact lt_irrefl _ this
  have h1 : HasDerivAt P (deriv P z) z :=
    (h.diff.differentiableAt ((isOpen_box isOpen_J 0 1).mem_nhds hz)).hasDerivAt
  have h2 := ((h1.sub_const (P q)).inv hne).const_mul (-(cf P))
  have h3 : (fun w => mv P (P w)) = fun w => -(cf P) * (P w - P q)⁻¹ := by
    funext w
    rw [mv, div_eq_mul_inv]
  have h4 : -(cf P) * (-deriv P z / (P z - P q) ^ 2) =
      cf P * deriv P z * ((P z - P q)⁻¹ * (P z - P q)⁻¹) := by
    rw [div_eq_mul_inv, sq, mul_inv]
    ring
  rw [h3, ← h4]
  exact h2

theorem IsArg.inv {x : ℝ} {z : ℂ} (h : IsArg x z) : IsArg (-x) z⁻¹ := by
  refine ⟨inv_ne_zero h.1, ?_⟩
  conv_lhs => rw [h.2]
  rw [mul_inv, ← Complex.exp_neg, norm_inv]
  push_cast
  rw [neg_mul]

theorem Lft.mv_arg (h : Rail P) (ha : Lft P a) {z : ℂ} (hz : z ∈ box J 0 1) :
    IsArg (a z - 2 * (P z - P q).arg) (deriv (fun w => mv P (P w)) z) := by
  rw [(h.mv_deriv hz).deriv]
  have hne : P z - P q ≠ 0 := fun h0 => by
    have := up_mem h hz
    rw [h0] at this
    exact lt_irrefl _ this
  have h1 : IsArg 0 (cf P) := by
    refine ⟨h.cf_ne, ?_⟩
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    conv_rhs => rw [h.cf_real]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.cf_pos]
    exact h.cf_real
  have h2 := (isArg_arg hne).inv
  have h3 := (h1.mul (ha.arg z hz)).mul (h2.mul h2)
  convert h3 using 1
  ring

/-- The lower bound for the derivative of the map with the moved pole. -/
def ka : ℝ := Real.exp (-3 * KR) / 81

theorem ka_pos : 0 < ka := by unfold ka; positivity

theorem Rail.mv_low (h : Rail P) {z : ℂ} (hz : z ∈ box J 0 1) (hx : |z.re| < 18 / 5) :
    ka ≤ ‖deriv (fun w => mv P (P w)) z‖ := by
  obtain ⟨l, h1, h2⟩ := h.deriv_log hz hx.le
  have h3 := h.size hz hx
  have h4 : 0 < ‖cf P‖ := norm_pos_iff.2 h.cf_ne
  have h5 : 0 < ‖P z - P q‖ := norm_pos_iff.2 fun h0 => by
    have := up_mem h hz
    rw [h0] at this
    exact lt_irrefl _ this
  have h6 : Real.exp (-KR) ≤ Real.exp l.re :=
    Real.exp_le_exp.2 (abs_le.1 ((Complex.abs_re_le_norm l).trans h2)).1
  rw [(h.mv_deriv hz).deriv, h1, norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_exp,
    ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h7 : ‖P z - P q‖ * ‖P z - P q‖ ≤
      (9 * Real.exp KR * ‖cf P‖) * (9 * Real.exp KR * ‖cf P‖) := by gcongr
  have h8 : ka * ((9 * Real.exp KR * ‖cf P‖) * (9 * Real.exp KR * ‖cf P‖)) =
      ‖cf P‖ * (‖cf P‖ * Real.exp (-KR)) := by
    have h9 : Real.exp (-3 * KR) * (Real.exp KR * Real.exp KR) = Real.exp (-KR) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [ka, ← h9]
    ring
  refine (mul_le_mul_of_nonneg_left h7 ka_pos.le).trans ?_
  rw [h8]
  gcongr

theorem arg_pi (h : Rail P) :
    Tendsto (fun z => (P z - P q).arg) (𝓝[box J 0 1] ((0 : ℝ) : ℂ)) (𝓝 Real.pi) := by
  have h0 : ((0 : ℝ) : ℂ) ∈ tall := by simp [tall, J]
  have h1 : Tendsto (fun z => P z - P q) (𝓝[box J 0 1] ((0 : ℝ) : ℂ))
      (𝓝[{z : ℂ | 0 ≤ z.im}] (P ((0 : ℝ) : ℂ) - P q)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((h.cont _ h0).mono box_tall).sub_const _, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (up_mem h hz).le
  have h2 : (P ((0 : ℝ) : ℂ) - P q).im = 0 := by
    rw [Complex.sub_im, h.real0 _ h0.1 (by simp), h.real0 q (by simpa [q] using q_mem) (by simp [q]),
      sub_zero]
  have h3 : (P ((0 : ℝ) : ℂ) - P q).re < 0 := by
    rw [Complex.sub_re, sub_neg]
    exact h.mono box_J_ne q_mem (by norm_num)
  have h4 := (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero h3 h2).tendsto.comp h1
  rwa [Complex.arg_eq_pi_iff.2 ⟨h3, h2⟩] at h4

/-- **Closeness of the lifts, after moving the pole.** -/
theorem lift_close (h : Rail P) (h' : Rail P') (ha : Lft P a) (ha' : Lft P' a') {ε : ℝ} (hε : 0 < ε)
    (hεk : 160 * ε ≤ ka)
    (hin : ∀ z ∈ box J 0 1, |z.re| < 18 / 5 → |(mv P (P z) - mv P' (P' z)).im| ≤ ε)
    {z : ℂ} (hz : z ∈ box J 0 1) (hx : |z.re| < 7 / 2) :
    |(a z - 2 * (P z - P q).arg) - (a' z - 2 * (P' z - P' q).arg)| ≤ 120 * ε / ka := by
  have hk := ka_pos
  set A : Set ℝ := Ioo (-(7 / 2)) (7 / 2) with hA
  have hAJ : A ⊆ J := Ioo_subset_Ioo (by norm_num) (by norm_num)
  have hSJ : box A 0 1 ⊆ box J 0 1 := box_mono hAJ 0 1
  set T := fun w => mv P (P w)
  set T' := fun w => mv P' (P' w)
  have hTd : DifferentiableOn ℂ T (box J 0 1) := fun w hw =>
    (h.mv_deriv hw).differentiableAt.differentiableWithinAt
  have hTd' : DifferentiableOn ℂ T' (box J 0 1) := fun w hw =>
    (h'.mv_deriv hw).differentiableAt.differentiableWithinAt
  have hO := isOpen_box isOpen_J 0 1
  set ρ : ℂ → ℂ := fun w => (deriv T' w - deriv T w) / deriv T w with hρ
  have hne : ∀ w ∈ box J 0 1, deriv T w ≠ 0 := fun w hw => (ha.mv_arg h hw).1
  have hsmall : ∀ w ∈ box A 0 1, ‖ρ w‖ ≤ 80 * ε / ka := fun w hw => by
    have hwJ := hSJ hw
    have hwx : |w.re| < 7 / 2 := abs_lt.2 hw.1
    have h1 := th_deriv h h' hε hin hwJ hwx.le
    have h2 : deriv (fun w => mv P (P w) - mv P' (P' w)) w = deriv T w - deriv T' w :=
      deriv_fun_sub (hTd.differentiableAt (hO.mem_nhds hwJ)) (hTd'.differentiableAt (hO.mem_nhds hwJ))
    rw [h2, norm_sub_rev] at h1
    have h3 := h.mv_low hwJ (hwx.trans (by norm_num))
    rw [hρ]
    simp only
    rw [norm_div]
    exact div_le_div₀ (by positivity) h1 hk h3
  have hhalf : 80 * ε / ka ≤ 1 / 2 := by
    rw [div_le_iff₀ hk]
    linarith
  have hlog : ∀ w ∈ box A 0 1, |(1 + ρ w).arg| ≤ 120 * ε / ka := fun w hw => by
    have h1 := Complex.norm_log_one_add_half_le_self ((hsmall w hw).trans hhalf)
    have h2 := (Complex.abs_im_le_norm (Complex.log (1 + ρ w))).trans h1
    rw [Complex.log_im] at h2
    refine h2.trans ((mul_le_mul_of_nonneg_left (hsmall w hw) (by norm_num)).trans_eq ?_)
    ring
  have hslit : ∀ w ∈ box A 0 1, 1 + ρ w ∈ Complex.slitPlane := fun w hw =>
    Complex.mem_slitPlane_of_norm_lt_one (((hsmall w hw).trans hhalf).trans_lt (by norm_num))
  have hargc : ∀ {Q : ℂ → ℂ}, Rail Q → ContinuousOn (fun w => (Q w - Q q).arg) (box J 0 1) :=
    fun {Q} hQ => ContinuousOn.comp (g := Complex.arg) (t := Complex.slitPlane)
      (fun v hv => (Complex.continuousAt_arg hv).continuousWithinAt)
      (hQ.diff.continuousOn.sub continuousOn_const)
      fun w hw => Complex.mem_slitPlane_iff.2 (Or.inr (up_mem hQ hw).ne')
  set u : ℂ → ℝ := fun w => (a' w - 2 * (P' w - P' q).arg) - (a w - 2 * (P w - P q).arg) -
    (1 + ρ w).arg with hu
  have hB : ContinuousOn (fun w => (a' w - 2 * (P' w - P' q).arg) - (a w - 2 * (P w - P q).arg))
      (box J 0 1) :=
    (ha'.cont.sub (continuousOn_const.mul (hargc h'))).sub
      (ha.cont.sub (continuousOn_const.mul (hargc h)))
  have hρc : ContinuousOn ρ (box A 0 1) :=
    ((((hTd'.deriv hO).continuousOn.sub (hTd.deriv hO).continuousOn).div
      (hTd.deriv hO).continuousOn hne)).mono hSJ
  have huc : ContinuousOn u (box A 0 1) := (hB.mono hSJ).sub
    (ContinuousOn.comp (g := Complex.arg) (t := Complex.slitPlane)
      (fun v hv => (Complex.continuousAt_arg hv).continuousWithinAt)
      (continuousOn_const.add hρc) hslit)
  have hint : ∀ w ∈ box A 0 1, ∃ n : ℤ, u w = n * (2 * Real.pi) := fun w hw => by
    have hwJ := hSJ hw
    have h1 := (ha.mv_arg h hwJ).mul (isArg_arg (Complex.slitPlane_ne_zero (hslit w hw)))
    have h2 : deriv (fun w => mv P (P w)) w * (1 + ρ w) = deriv (fun w => mv P' (P' w)) w := by
      rw [hρ]
      have := hne w hwJ
      simp only
      field_simp
      ring
    rw [h2] at h1
    obtain ⟨n, hn⟩ := (ha'.mv_arg h' hwJ).int h1
    refine ⟨n, ?_⟩
    rw [← hn, hu]
    ring
  have hconn : IsPreconnected (box A 0 1) := (convex_box (convex_Ioo _ _) 0 1).isPreconnected
  have hzA : z ∈ box A 0 1 := ⟨abs_lt.1 hx, hz.2⟩
  -- the integer is zero
  have h0A : (0 : ℝ) ∈ A := by constructor <;> norm_num
  have hlim : Tendsto (fun w => (a' w - 2 * (P' w - P' q).arg) - (a w - 2 * (P w - P q).arg))
      (𝓝[box A 0 1] ((0 : ℝ) : ℂ)) (𝓝 0) := by
    have h1 := ((ha'.rail 0 box_J_ne).sub ((arg_pi h').const_mul 2)).sub
      ((ha.rail 0 box_J_ne).sub ((arg_pi h).const_mul 2))
    rw [sub_self] at h1
    exact h1.mono_left (nhdsWithin_mono _ hSJ)
  have hu0 : u z = 0 := by
    have := rail_ne isOpen_Ioo h0A
    obtain ⟨n, hn⟩ := hint z hzA
    have h1 : |u z| ≤ 120 * ε / ka := by
      have h2 : Tendsto (fun w => |((a' w - 2 * (P' w - P' q).arg) - (a w - 2 * (P w - P q).arg)) -
          u z|) (𝓝[box A 0 1] ((0 : ℝ) : ℂ)) (𝓝 |0 - u z|) := (hlim.sub_const _).abs
      rw [zero_sub, abs_neg] at h2
      refine le_of_tendsto h2 ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [int_const hconn huc hint hzA hw, hu]
      simp only [sub_sub_cancel]
      exact hlog w hw
    have h2 : 120 * ε / ka ≤ 1 := by
      rw [div_le_one hk]
      linarith
    rw [hn, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h1
    have h3 : |(n : ℝ)| < 1 := by
      by_contra hcon
      push Not at hcon
      nlinarith [Real.pi_gt_three]
    have h4 : n = 0 := by
      have : |n| < 1 := by exact_mod_cast h3
      exact Int.abs_lt_one_iff.1 this
    rw [hn, h4]
    simp
  have h1 := hlog z hzA
  rw [abs_sub_comm]
  have h2 : (a' z - 2 * (P' z - P' q).arg) - (a z - 2 * (P z - P q).arg) = (1 + ρ z).arg := by
    rw [hu] at hu0
    simp only at hu0
    linarith
  rw [h2]
  exact h1

end IGBlueprint.Lib.N11_1FinRail
