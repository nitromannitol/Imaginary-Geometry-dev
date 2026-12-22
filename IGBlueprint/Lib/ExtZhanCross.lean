import IGBlueprint.Lib.ExtZhanMain

/-! # Cross ratios of the flow and the two-point invariants

`Γ_t(u,v) = exp (-L2 W u v t)`. The cross ratios of the flow are explicit functions of `Γ_t`. In the
limit this expresses the inverse chart of the right side by the two-point invariants at infinity. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.ExtZhan

variable {W : ℝ → ℝ} {a b c d t : ℝ}

/-- The cross ratio. -/
def cr (a b c d : ℝ) : ℝ := (b - a) * (d - c) / ((c - a) * (d - b))

/-- The exponent of the cross ratio. -/
def cI (W : ℝ → ℝ) (a b c d t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, 2 * (1 / X W a s - 1 / X W d s) * (1 / X W b s - 1 / X W c s)

/-- The integral of a product of reciprocals. -/
def Pn2 (W : ℝ → ℝ) (u v t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, 2 * (1 / X W u s * (1 / X W v s))

theorem Alive.ii_pp (h : Alive W) (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => 2 * (1 / X W a s * (1 / X W b s))) volume 0 t :=
  intervalIntegrable_of_Ici (continuousOn_const.mul ((h.contOn_q ha).mul (h.contOn_q hb))) le_rfl ht

theorem sub_Pn2 (h : Alive W) (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    X W b t - X W a t = (b - a) * Real.exp (-Pn2 W a b t) := by
  rw [h.X_sub ha hb ht, Pn2]
  congr 3
  exact intervalIntegral.integral_congr fun s _ => by ring

theorem cI_eq (h : Alive W) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (ht : 0 ≤ t) :
    cI W a b c d t = Pn2 W a b t + Pn2 W c d t - Pn2 W a c t - Pn2 W b d t := by
  unfold cI Pn2
  rw [← intervalIntegral.integral_add (h.ii_pp ha hb ht) (h.ii_pp hc hd ht),
    ← intervalIntegral.integral_sub ((h.ii_pp ha hb ht).add (h.ii_pp hc hd ht)) (h.ii_pp ha hc ht),
    ← intervalIntegral.integral_sub (((h.ii_pp ha hb ht).add (h.ii_pp hc hd ht)).sub
      (h.ii_pp ha hc ht)) (h.ii_pp hb hd ht)]
  exact intervalIntegral.integral_congr fun s _ => by ring

theorem L2_eq (h : Alive W) (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    L2 W a b t = Pn2 W a a t + Pn2 W b b t - 2 * Pn2 W a b t := by
  unfold L2 Pn2
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (h.ii_pp ha ha ht) (h.ii_pp hb hb ht),
    ← intervalIntegral.integral_sub ((h.ii_pp ha ha ht).add (h.ii_pp hb hb ht))
      ((h.ii_pp ha hb ht).const_mul 2)]
  exact intervalIntegral.integral_congr fun s _ => by ring

/-- The cross ratio of the flow. -/
theorem cr_flow (h : Alive W) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (ht : 0 ≤ t) :
    cr (X W a t) (X W b t) (X W c t) (X W d t) = cr a b c d * Real.exp (-cI W a b c d t) := by
  rw [cr, sub_Pn2 h ha hb ht, sub_Pn2 h hc hd ht, sub_Pn2 h ha hc ht, sub_Pn2 h hb hd ht,
    cI_eq h ha hb hc hd ht, cr]
  have e : Real.exp (-(Pn2 W a b t + Pn2 W c d t - Pn2 W a c t - Pn2 W b d t)) =
      Real.exp (-Pn2 W a b t) * Real.exp (-Pn2 W c d t) /
        (Real.exp (-Pn2 W a c t) * Real.exp (-Pn2 W b d t)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]; congr 1; ring
  rw [e, mul_mul_mul_comm, mul_mul_mul_comm (c - a), mul_div_mul_comm]

theorem two_cI (h : Alive W) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (ht : 0 ≤ t) :
    2 * cI W a b c d t = L2 W a c t + L2 W b d t - L2 W a b t - L2 W c d t := by
  rw [cI_eq h ha hb hc hd ht, L2_eq h ha hb ht, L2_eq h ha hc ht, L2_eq h hc hd ht, L2_eq h hb hd ht]
  ring

/-- For ordered points the exponent controls the middle pair. -/
theorem L2_le_cI (h : Alive W) (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (ht : 0 ≤ t) :
    L2 W b c t ≤ cI W a b c d t := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hd := hc.trans hcd
  unfold L2 cI
  refine intervalIntegral.integral_mono_on ht (intervalIntegrable_of_Ici (h.contOn_l2 hb hc) le_rfl ht)
    (intervalIntegrable_of_Ici ((continuousOn_const.mul ((h.contOn_q ha).sub (h.contOn_q hd))).mul
      ((h.contOn_q hb).sub (h.contOn_q hc))) le_rfl ht) fun s hs => ?_
  have h1 := one_div_le_one_div_of_le (h.X_pos ha hs.1) (h.X_lt ha hab hs.1).le
  have h2 := one_div_le_one_div_of_le (h.X_pos hb hs.1) (h.X_lt hb hbc hs.1).le
  have h3 := one_div_le_one_div_of_le (h.X_pos hc hs.1) (h.X_lt hc hcd hs.1).le
  have h4 : 1 / X W b s - 1 / X W c s ≤ 1 / X W a s - 1 / X W d s := by linarith
  have h5 : 0 ≤ 1 / X W b s - 1 / X W c s := by linarith
  have := mul_le_mul_of_nonneg_right h4 h5
  show 2 * (1 / X W b s - 1 / X W c s) ^ 2 ≤
    2 * (1 / X W a s - 1 / X W d s) * (1 / X W b s - 1 / X W c s)
  nlinarith

/-- One pair. -/
def m01 : Fin 2 → Fin 2 → ℝ := fun i j => if i = 0 ∧ j = 1 then 1 else 0

theorem m01_nonneg (i j : Fin 2) : 0 ≤ m01 i j := by unfold m01; split_ifs <;> norm_num

/-- The two-point invariant at infinity. -/
def Gp (W : ℝ → ℝ) (u v : ℝ) : ℝ := Ai W m01 ![u, v]

theorem acc_m01 (u v t : ℝ) : acc W ![u, v] (lamR m01) t = L2 W u v t := by
  unfold acc L2
  exact intervalIntegral.integral_congr fun s _ => by simp [lamR, m01, Xv, Fin.sum_univ_two]

theorem pp_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (i : Fin 2) : 0 < (![u, v] : Fin 2 → ℝ) i := by
  fin_cases i <;> simpa

theorem tendsto_Gp (h : Alive W) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℕ => Real.exp (-L2 W a b n)) atTop (𝓝 (Gp W a b)) := by
  have h1 := tendsto_Ai h m01_nonneg (pp_pos ha hb)
  simp only [acc_m01] at h1
  exact h1

theorem Gp_mem (h : Alive W) (ha : 0 < a) (hb : 0 < b) : Gp W a b ∈ Icc (0 : ℝ) 1 := by
  refine isClosed_Icc.mem_of_tendsto (tendsto_Gp h ha hb) (Eventually.of_forall fun n => ?_)
  have := expacc_mem h m01_nonneg ![a, b] n.cast_nonneg (t := n)
  rwa [acc_m01] at this

/-- The chart coordinate as a limit of the normalised flow. -/
structure JLim (W : ℝ → ℝ) (J : ℝ → ℝ) : Prop where
  alive : Alive W
  mono : StrictMonoOn J (Ioi 0)
  one : J 1 = 1
  lim : ∃ U : ℕ → ℝ, (∀ n : ℕ, U n < X W 1 (n + 1)) ∧ ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ =>
    (X W y (n + 1) - U n) / (X W 1 (n + 1) - U n)) atTop (𝓝 (J y))

theorem cr_affine {u r : ℝ} (hr : r ≠ 0) (a b c d : ℝ) :
    cr ((a - u) / r) ((b - u) / r) ((c - u) / r) ((d - u) / r) = cr a b c d := by
  have h : ∀ x y : ℝ, (x - u) / r - (y - u) / r = (x - y) / r := fun x y => by ring
  rw [cr, h, h, h, h, cr, div_mul_div_comm, div_mul_div_comm, div_div_div_cancel_right₀]
  exact mul_ne_zero hr hr

variable {J : ℝ → ℝ}

theorem JLim.ne (hJ : JLim W J) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) : J a ≠ J b :=
  hJ.mono.injOn.ne ha hb hab

theorem JLim.tendsto_cr (hJ : JLim W J) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hac : a ≠ c) (hbd : b ≠ d) :
    Tendsto (fun n : ℕ => cr a b c d * Real.exp (-cI W a b c d (n + 1))) atTop
      (𝓝 (cr (J a) (J b) (J c) (J d))) := by
  obtain ⟨U, hU, hl⟩ := hJ.lim
  have h1 := (((hl b hb).sub (hl a ha)).mul ((hl d hd).sub (hl c hc))).div
    (((hl c hc).sub (hl a ha)).mul ((hl d hd).sub (hl b hb)))
    (mul_ne_zero (sub_ne_zero.2 (hJ.ne hc ha hac.symm)) (sub_ne_zero.2 (hJ.ne hd hb hbd.symm)))
  refine h1.congr fun n => ?_
  rw [← cr_flow hJ.alive ha hb hc hd (by positivity)]
  exact cr_affine (sub_ne_zero.2 (hU n).ne') _ _ _ _

theorem JLim.Gp_pos_lt (hJ : JLim W J) (hb : 0 < b) (hbc : b < c) : 0 < Gp W b c := by
  have ha : 0 < b / 2 := by linarith
  have hab : b / 2 < b := by linarith
  have hcd : c < c + 1 := by linarith
  have hc := hb.trans hbc
  have hd := hc.trans hcd
  have h1 := hJ.tendsto_cr ha hb hc hd (hab.trans hbc).ne (hbc.trans hcd).ne
  have h2 := ((tendsto_Gp hJ.alive hb hc).comp (tendsto_add_atTop_nat 1)).const_mul (cr (b/2) b c (c+1))
  have hcr : ∀ {p q r s : ℝ}, p < q → q < r → r < s → 0 < cr p q r s := fun h1 h2 h3 =>
    div_pos (mul_pos (sub_pos.2 h1) (sub_pos.2 h3)) (mul_pos (sub_pos.2 (h1.trans h2))
      (sub_pos.2 (h2.trans h3)))
  have h3 := le_of_tendsto_of_tendsto' h1 h2 fun n => by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (hcr hab hbc hcd).le
    push_cast
    exact L2_le_cI hJ.alive ha hab hbc hcd (by positivity)
  have h4 := hcr (hJ.mono ha hb hab) (hJ.mono hb hc hbc) (hJ.mono hc hd hcd)
  exact (mul_pos_iff_of_pos_left (hcr hab hbc hcd)).1 (h4.trans_le h3)

theorem L2_symm (a b t : ℝ) : L2 W a b t = L2 W b a t :=
  intervalIntegral.integral_congr fun s _ => by ring

theorem JLim.Gp_pos (hJ : JLim W J) (hb : 0 < b) (hc : 0 < c) (hbc : b ≠ c) : 0 < Gp W b c := by
  rcases lt_or_gt_of_ne hbc with h | h
  · exact hJ.Gp_pos_lt hb h
  · have h1 := tendsto_Gp hJ.alive hb hc
    simp only [L2_symm b c] at h1
    rw [tendsto_nhds_unique h1 (tendsto_Gp hJ.alive hc hb)]
    exact hJ.Gp_pos_lt hc h

/-- **The cross ratios of the chart coordinate.** -/
theorem JLim.cross (hJ : JLim W J) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : a ≠ b) (hac : a ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    cr (J a) (J b) (J c) (J d) =
      cr a b c d * √(Gp W a c * Gp W b d / (Gp W a b * Gp W c d)) := by
  have hT := fun {u v : ℝ} (hu : 0 < u) (hv : 0 < v) =>
    (tendsto_Gp hJ.alive hu hv).comp (tendsto_add_atTop_nat 1)
  have h1 := (((hT ha hc).mul (hT hb hd)).div ((hT ha hb).mul (hT hc hd))
    (mul_pos (hJ.Gp_pos ha hb hab) (hJ.Gp_pos hc hd hcd)).ne').sqrt.const_mul (cr a b c d)
  refine tendsto_nhds_unique (hJ.tendsto_cr ha hb hc hd hac hbd) (h1.congr fun n => ?_)
  congr 1
  simp only [Function.comp_apply, Pi.div_apply]
  push_cast
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub, ← Real.exp_half]
  congr 1
  linarith [two_cI hJ.alive ha hb hc hd (t := (n : ℝ) + 1) (by positivity)]

end IGBlueprint.Lib.ExtZhan
