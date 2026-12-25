import MoT.S15A22A

/-!
# 15.A22, part B: Borel measurability of the functionals of the driver

`measurable_im`, `measurable_gp`: jointly in the point, the driver and the time. `dE x w t`: the derivative of the image of `x`, as an upper limit of
difference quotients (`dE_eq`: it is `dflow` if `x` is not swallowed). `martE`: the martingale with values in `[0,∞]`, zero after the swallowing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A22

open InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow

variable {w w' : Dr} {x y k r β : ℝ} {t s : ℝ≥0}

theorem measurable_ev (t : ℝ≥0) : Measurable fun w : Dr => w t := S08I.measurable_eval' t

theorem measurable_im_fix (x : ℝ) (t : ℝ≥0) : Measurable fun w : Dr => im x w t := by
  have h := measurable_rightImg_realPath (Ω := Dr) (𝓕 := Filtration.const ℝ≥0 inferInstance le_rfl) (W := fun t w => w t)
    (fun t => measurable_ev t) (fun w => w.continuous) x t
  exact h

theorem measurable_imD (x : ℝ) : Measurable (im x) := ContinuousMap.measurable_iff_eval.2 fun t => measurable_im_fix x t

theorem measurable_gpD (x : ℝ) : Measurable (gp x) :=
  ContinuousMap.measurable_iff_eval.2 fun t => (measurable_im_fix x t).sub (measurable_im_fix 0 t)

theorem measurable_gap0D : Measurable gap0 :=
  ContinuousMap.measurable_iff_eval.2 fun t => (measurable_im_fix 0 t).sub (measurable_ev t)

/-- A point of the grid of mesh `1/(n+1)` to the right of `x`. -/
def up (n : ℕ) (x : ℝ) : ℝ := ((⌊((n : ℝ) + 1) * x⌋ : ℝ) + 1) / ((n : ℝ) + 1)

theorem lt_up (n : ℕ) (x : ℝ) : x < up n x := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [up, lt_div_iff₀ hn, mul_comm]; exact Int.lt_floor_add_one _

theorem up_le (n : ℕ) (x : ℝ) : up n x ≤ x + 1 / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 := Int.floor_le (((n : ℝ) + 1) * x)
  have h2 : x + 1 / ((n : ℝ) + 1) = (((n : ℝ) + 1) * x + 1) / ((n : ℝ) + 1) := by field_simp
  rw [up, h2]
  exact div_le_div_of_nonneg_right (by linarith) hn.le

/-- The image is right continuous in the point. -/
theorem tendsto_im_up (x : ℝ) (w : Dr) (t : ℝ≥0) : Tendsto (fun n => im (up n x) w t) atTop (𝓝 (im x w t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨z, h1, h2, h3⟩ := exists_lt_of_rightImg_lt (continuous_rl w) (x := x) (c := im x w t + ε) t.coe_nonneg
    (by rw [← im_apply]; linarith)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.2 h1)
  refine ⟨N, fun n hn => ?_⟩
  have h4 : up n x < z := by
    have h5 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    linarith [up_le n x]
  have h6 : im (up n x) w t ≤ gImg (rl w) z t := rightImg_le_gImg (continuous_rl w) t.coe_nonneg h4 h2
  have h7 := im_mono (lt_up n x).le w t
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith

/-- A function which on each level set of a measurable integer function is measurable. -/
theorem measurable_of_levels {Z E : Type*} [MeasurableSpace Z] [MeasurableSpace E] {f : Z → ℤ} (hf : Measurable f) {F : ℤ → Z → E}
    (hF : ∀ j, Measurable (F j)) : Measurable fun z => F (f z) z :=
  (measurable_from_prod_countable_right (f := fun p : ℤ × Z => F p.1 p.2) hF).comp (hf.prodMk measurable_id)

section Joint

variable {Z : Type*} [MeasurableSpace Z] {X : Z → ℝ} {Y : Z → Dr} {T : Z → ℝ≥0}

theorem measurable_atT (hY : Measurable Y) (hT : Measurable T) : Measurable fun z => Y z (T z) :=
  S08F.measurable_at (p := Y) (fun s => (measurable_ev s).comp hY) hT

theorem measurable_im (hX : Measurable X) (hY : Measurable Y) (hT : Measurable T) : Measurable fun z => im (X z) (Y z) (T z) := by
  have hc : ∀ c : ℝ, Measurable fun z => im c (Y z) (T z) := fun c =>
    measurable_atT (Y := fun z => im c (Y z)) ((measurable_imD c).comp hY) hT
  have hn : ∀ n : ℕ, Measurable fun z => im (up n (X z)) (Y z) (T z) := fun n => by
    have hf : Measurable fun z => ⌊((n : ℝ) + 1) * X z⌋ := Int.measurable_floor.comp (hX.const_mul _)
    exact measurable_of_levels hf (F := fun j z => im (((j : ℝ) + 1) / ((n : ℝ) + 1)) (Y z) (T z)) fun j => hc _
  exact measurable_of_tendsto_metrizable hn (tendsto_pi_nhds.2 fun z => tendsto_im_up _ _ _)

theorem measurable_gp (hX : Measurable X) (hY : Measurable Y) (hT : Measurable T) : Measurable fun z => gp (X z) (Y z) (T z) :=
  (measurable_im hX hY hT).sub (measurable_im measurable_const hY hT)

end Joint

theorem measurable_sw (q : ℝ) : Measurable (sw q) := S08F.measurable_hit.comp (measurable_gpD q)

theorem measurable_capT (n : ℕ) (x : ℝ) : Measurable (capT n x) := by
  refine S08F.measurable_hit.comp (ContinuousMap.measurable_iff_eval.2 fun t => ?_)
  exact measurable_const.min (((((measurable_ev t).comp (measurable_gpD x)).sub_const _)).max measurable_const)

theorem measurable_lcl (β : ℝ) (t : ℝ≥0) : Measurable fun w : Dr => lcl β w t := (S08I.measurable_clk β t).comp measurable_gap0D

theorem measurable_gridT (β : ℝ) (n : ℕ) (v : ℝ≥0) : Measurable (gridT β n v) := by
  have h : Measurable fun w : Dr => Nat.find (exists_grid β n v w) := by
    refine measurable_find _ fun m => ?_
    exact (measurableSet_lt measurable_const (measurable_lcl β _)).union (MeasurableSet.const _)
  exact (measurable_from_nat (f := gr n)).comp h

theorem measurable_stp (β : ℝ) (n : ℕ) (v : ℝ≥0) (x : ℝ) : Measurable (stp β n v x) := (measurable_gridT β n v).min (measurable_capT n x)

/-! ## The derivative -/

/-- The derivative of the image of `x` at the time `t`. -/
def dE (x : ℝ) (w : Dr) (t : ℝ≥0) : ℝ≥0∞ :=
  limsup (fun n : ℕ => ENNReal.ofReal (((n : ℝ) + 1) * (im (x + 1 / ((n : ℝ) + 1)) w t - im x w t))) atTop

/-- The derivative of the flow in the starting point. -/
theorem hasDerivAt_im (hx : 0 < x) (ha : Alive (rl w) x t) :
    HasDerivAt (fun y => im y w t) (Lib.N6_1.dflow (rl w) x t) x := by
  have hc := continuous_rl w
  have h1 := Lib.N7_2LoewnerLim.hasDerivAt_fwdMap_real_side (s := .right) hc t.coe_nonneg ha
  have h2 : HasDerivAt (fun y : ℝ => (QuantumZipper.fwdMap (rl w) t (y : ℂ)).re) (Lib.N6_1.dflow (rl w) x t) x := by
    have := h1.real_of_complex
    simpa [Lib.N7_2LoewnerLim.sDflow] using this
  obtain ⟨z, hz1, hz2, hz3⟩ := InteractingSLE.Sec7.ColCov.exists_alive_lt hc t.coe_nonneg ha hx
  refine ((h2.add_const (rl w t)).congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds hz2] with y hy
  have hay : Alive (rl w) y t := hz3.of_le hc hy.le t.coe_nonneg
  rw [im_apply]
  have h3 := Lib.N7_2LoewnerLim.fwdMap_real_side (s := .right) hc t.coe_nonneg hay
  rw [h3]
  simp [Lib.N7_2LoewnerLim.sImg]

theorem dE_eq (hx : 0 < x) (ha : Alive (rl w) x t) : dE x w t = ENNReal.ofReal (Lib.N6_1.dflow (rl w) x t) := by
  refine Tendsto.limsup_eq (ENNReal.tendsto_ofReal ?_)
  have h1 := (hasDerivAt_im hx ha).tendsto_slope_zero_right
  have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => by show (0 : ℝ) < _; positivity⟩
  refine (h1.comp h2).congr fun n => ?_
  simp [smul_eq_mul]

theorem measurable_dE {Z : Type*} [MeasurableSpace Z] {X : Z → ℝ} {Y : Z → Dr} {T : Z → ℝ≥0} (hX : Measurable X) (hY : Measurable Y)
    (hT : Measurable T) : Measurable fun z => dE (X z) (Y z) (T z) :=
  Measurable.limsup fun n => (((measurable_im (hX.add_const _) hY hT).sub (measurable_im hX hY hT)).const_mul _).ennreal_ofReal

/-- The martingale with values in `[0,∞]`; zero after the swallowing of `x`. -/
def martE (k r x : ℝ) (w : Dr) (t : ℝ≥0) : ℝ≥0∞ :=
  if gp x w t = 0 then 0 else dE x w t * ENNReal.ofReal ((im x w t - w t) ^ (-(4 / k)) * gp x w t ^ (-(2 * r / k)))

theorem measurable_martE {Z : Type*} [MeasurableSpace Z] {X : Z → ℝ} {Y : Z → Dr} {T : Z → ℝ≥0} (hX : Measurable X) (hY : Measurable Y)
    (hT : Measurable T) : Measurable fun z => martE k r (X z) (Y z) (T z) := by
  have hg := measurable_gp hX hY hT
  exact Measurable.ite (hg (measurableSet_singleton 0)) measurable_const ((measurable_dE hX hY hT).mul
    ((((measurable_im hX hY hT).sub (measurable_atT hY hT)).pow_const _).mul (hg.pow_const _)).ennreal_ofReal)

theorem martE_eq (hx : 0 < x) (h : gp x w t ≠ 0) : martE k r x w t = ENNReal.ofReal (mart k r x w t) := by
  have hd : 0 ≤ Lib.N6_1.dflow (rl w) x t := (Lib.N6_1.dflow_pos _ _).le
  rw [martE, ite_eq_right h, dE_eq hx (alive_of_gp hx h), ← ENNReal.ofReal_mul hd, mart, mul_assoc]

theorem martE_zero (h : gp x w t = 0) : martE k r x w t = 0 := ite_eq_left h

/-- The martingale is continuous in time as long as `x` is not swallowed. -/
theorem continuousWithinAt_mart (hx : 0 < x) (h : gp x w t ≠ 0) (hts : t < s) (h' : gp x w s ≠ 0) :
    ContinuousAt (fun u : ℝ≥0 => mart k r x w u) t ∨ t = 0 := by
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with e | ht
  · exact Or.inr e.symm
  left
  have hg : gp x w t ≠ 0 := h
  have h1 : 0 < im x w t - w t := (lt_of_le_of_ne (gp_nonneg hx.le w t) hg.symm).trans_le (gp_le x w t)
  have hd := Lib.N6_1.continuousOn_dflow (continuous_rl w) (alive_of_gp hx h') s.coe_nonneg
  have hd' : ContinuousAt (fun u : ℝ≥0 => Lib.N6_1.dflow (rl w) x u) t :=
    (hd.continuousAt (Icc_mem_nhds (by exact_mod_cast ht) (by exact_mod_cast hts))).comp NNReal.continuous_coe.continuousAt
  exact (hd'.mul ((((im x w).continuous.sub w.continuous).continuousAt).rpow_const (Or.inl h1.ne'))).mul
    ((gp x w).continuous.continuousAt.rpow_const (Or.inl hg))

end MoT.S15A22
