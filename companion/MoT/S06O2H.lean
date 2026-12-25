import MoT.S06O2B

/-!
# O2, part H: the growth bound with real numbers, uniqueness, the harmonic extension
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O2

/-! ## Growth -/

theorem real_sup_le {f : ℝ → ℝ} {j : ℤ} (h : bandSup f j ≠ ∞) :
    (⨆ x : Icc (j : ℝ) (j + 1), |f x|) ≤ (bandSup f j).toReal := by
  have : Nonempty (Icc (j : ℝ) (j + 1)) := ⟨⟨j, le_rfl, by linarith⟩⟩
  refine ciSup_le fun x => ?_
  have h1 : ‖f x‖ₑ ≤ bandSup f j := le_iSup₂ (f := fun x (_ : x ∈ Icc (j : ℝ) (j + 1)) => ‖f x‖ₑ) (x : ℝ) x.2
  have h2 := ENNReal.toReal_mono h h1
  rwa [toReal_enorm, Real.norm_eq_abs] at h2

theorem real_sup_nonneg (f : ℝ → ℝ) (j : ℤ) : 0 ≤ ⨆ x : Icc (j : ℝ) (j + 1), |f x| :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem growth_aux {h : Fld quantumStrip} {j : ℤ} {B : ℝ} (hB : 0 ≤ B) (hs : bandSize h j ≤ ENNReal.ofReal B) :
    Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹ * ⨆ x : Icc (j : ℝ) (j + 1), |mode (n + 1) h x|) ∧
    (⨆ x : Icc (j : ℝ) (j + 1), |mode 0 h x|) +
      ∑' n : ℕ, (((n : ℝ) + 1) ^ 2)⁻¹ * ⨆ x : Icc (j : ℝ) (j + 1), |mode (n + 1) h x| ≤ B := by
  have hne : bandSize h j ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs
  obtain ⟨h0, h1⟩ := ENNReal.add_ne_top.1 hne
  have h2 : ∀ n : ℕ, bandSup (mode (n + 1) h) j ≠ ∞ := fun n hn => by
    have h3 := ENNReal.ne_top_of_tsum_ne_top h1 n
    refine h3 ?_
    show _ * bandSup (mode (n + 1) h) j = ∞
    rw [hn, ENNReal.mul_top]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h4 : ∀ n : ℕ, (((n : ℝ) + 1) ^ 2)⁻¹ * (⨆ x : Icc (j : ℝ) (j + 1), |mode (n + 1) h x|) ≤
      (ENNReal.ofReal (((n : ℝ) + 1) ^ 2)⁻¹ * bandSup (mode (n + 1) h) j).toReal := fun n => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    exact mul_le_mul_of_nonneg_left (real_sup_le (h2 n)) (by positivity)
  have h5 := ENNReal.summable_toReal h1
  have h6 : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹ * ⨆ x : Icc (j : ℝ) (j + 1), |mode (n + 1) h x|) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (real_sup_nonneg _ _)) h4 h5
  refine ⟨h6, ?_⟩
  calc _ ≤ (bandSup (mode 0 h) j).toReal + ∑' n : ℕ, (ENNReal.ofReal (((n : ℝ) + 1) ^ 2)⁻¹ * bandSup (mode (n + 1) h) j).toReal :=
        add_le_add (real_sup_le h0) (h6.tsum_le_tsum h4 h5)
    _ = (bandSize h j).toReal := by
        rw [bandSize, ENNReal.toReal_add h0 h1, ENNReal.tsum_toReal_eq fun n => ENNReal.ne_top_of_tsum_ne_top h1 n]
    _ ≤ B := ENNReal.toReal_le_of_le_ofReal hB hs

theorem ModeGood.growth' {h : Fld quantumStrip} (hh : ModeGood h) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ j : ℤ,
    Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹ * ⨆ x : Icc (j : ℝ) (j + 1), |mode (n + 1) h x|) ∧
    (⨆ x : Icc (j : ℝ) (j + 1), |mode 0 h x|) +
      ∑' n : ℕ, (((n : ℝ) + 1) ^ 2)⁻¹ * ⨆ x : Icc (j : ℝ) (j + 1), |mode (n + 1) h x| ≤
        C₀ * (1 + |(j : ℝ)|) ^ 3 := by
  obtain ⟨C, hC⟩ := hh.size
  refine ⟨C, Nat.cast_nonneg C, fun j => growth_aux (by positivity) ((hC j).trans (le_of_eq ?_))⟩
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg C), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_add zero_le_one (abs_nonneg _), ENNReal.ofReal_one]
  congr 3
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, ENNReal.ofReal_natCast]

/-- The bound for one coefficient. -/
theorem ModeGood.coef {h : Fld quantumStrip} (hh : ModeGood h) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (n : ℕ) (u : ℝ),
    |mode (n + 1) h u| ≤ C₀ * (2 + |u|) ^ 3 * ((n : ℝ) + 1) ^ 2 := by
  obtain ⟨C₀, h0, hC⟩ := hh.growth'
  refine ⟨C₀, h0, fun n u => ?_⟩
  set j := ⌊u⌋
  have hu : u ∈ Icc (j : ℝ) (j + 1) := ⟨Int.floor_le u, (Int.lt_floor_add_one u).le⟩
  obtain ⟨h1, h2⟩ := hC j
  have hcont := (tame_continuous (hh.tame (n + 1))).abs
  have hbdd : BddAbove (range fun x : Icc (j : ℝ) (j + 1) => |mode (n + 1) h x|) := by
    have := (isCompact_Icc (a := (j : ℝ)) (b := j + 1)).bddAbove_image hcont.continuousOn
    rwa [image_eq_range] at this
  have h3 : |mode (n + 1) h u| ≤ ⨆ x : Icc (j : ℝ) (j + 1), |mode (n + 1) h x| := le_ciSup hbdd ⟨u, hu⟩
  have h4 := h1.le_tsum n fun i _ => mul_nonneg (by positivity) (real_sup_nonneg (mode (i + 1) h) j)
  have h5 : (((n : ℝ) + 1) ^ 2)⁻¹ * |mode (n + 1) h u| ≤ C₀ * (1 + |(j : ℝ)|) ^ 3 := by
    have h6 : (((n : ℝ) + 1) ^ 2)⁻¹ * |mode (n + 1) h u| ≤
        (((n : ℝ) + 1) ^ 2)⁻¹ * ⨆ x : Icc (j : ℝ) (j + 1), |mode (n + 1) h x| := by gcongr
    linarith [real_sup_nonneg (mode 0 h) j]
  have h7 : |(j : ℝ)| ≤ 1 + |u| := by
    rw [abs_le]; constructor <;> linarith [hu.1, hu.2, neg_abs_le u, le_abs_self u]
  rw [inv_mul_le_iff₀ (by positivity)] at h5
  calc |mode (n + 1) h u| ≤ ((n : ℝ) + 1) ^ 2 * (C₀ * (1 + |(j : ℝ)|) ^ 3) := h5
    _ ≤ ((n : ℝ) + 1) ^ 2 * (C₀ * (2 + |u|) ^ 3) := by gcongr ?_ * (?_ * ?_ ^ 3); linarith
    _ = _ := by ring

/-! ## Uniqueness -/

theorem ModeGood.unique' {h : Fld quantumStrip} (hh : ModeGood h) (n : ℕ) {a : ℝ → ℝ} (ha : Continuous a)
    (hl : ∀ ψ : ℝ → ℝ, Hor ψ → Tendsto (fun l => h (bandTest n l ψ)) atTop (𝓝 (∫ x, a x * ψ x))) : a = mode n h := by
  have hc := tame_continuous (hh.tame n)
  refine (Continuous.ae_eq_iff_eq volume ha hc).1 ?_
  refine ae_eq_of_integral_contDiff_smul_eq ha.locallyIntegrable hc.locallyIntegrable fun ψ h1 h2 => ?_
  have h3 := tendsto_nhds_unique (hl ψ ⟨h1, h2⟩) (tame_pairing (hh.tame n) ⟨h1, h2⟩)
  simp only [smul_eq_mul]
  simpa only [mul_comm] using h3

/-! ## The harmonic extension -/

/-- `∑ a_n e^{-n(z-u)}`. -/
def holExt (a : ℕ → ℝ) (u : ℝ) (z : ℂ) : ℂ := ∑' n : ℕ, (a (n + 1) : ℂ) * Complex.exp (-((n : ℂ) + 1) * (z - u))

theorem norm_term (a : ℕ → ℝ) (u : ℝ) (z : ℂ) (n : ℕ) :
    ‖(a (n + 1) : ℂ) * Complex.exp (-((n : ℂ) + 1) * (z - u))‖ = |a (n + 1)| * Real.exp (-((n : ℝ) + 1) * (z.re - u)) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  congr 2
  simp [Complex.mul_re]

/-- The sum of the majorants. -/
def msum (s : ℝ) : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * Real.exp (-s) ^ n

theorem summable_maj {s : ℝ} (hs : 0 < s) : Summable fun n : ℕ => ((n : ℝ) + 1) ^ 2 * Real.exp (-s) ^ n := by
  have hr : ‖Real.exp (-s)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; linarith
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hr
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h0 := summable_pow_mul_geometric_of_norm_lt_one 0 hr
  refine (h2.add ((h1.mul_left 2).add h0)).congr fun n => ?_
  ring

theorem term_le {a : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (ha : ∀ n : ℕ, |a (n + 1)| ≤ B * ((n : ℝ) + 1) ^ 2) {u s : ℝ} (_hs : 0 < s)
    {z : ℂ} (hz : u + s ≤ z.re) (n : ℕ) :
    ‖(a (n + 1) : ℂ) * Complex.exp (-((n : ℂ) + 1) * (z - u))‖ ≤
      B * Real.exp (-s) * (((n : ℝ) + 1) ^ 2 * Real.exp (-s) ^ n) := by
  rw [norm_term]
  have h1 : Real.exp (-((n : ℝ) + 1) * (z.re - u)) ≤ Real.exp (-s) * Real.exp (-s) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  calc |a (n + 1)| * Real.exp (-((n : ℝ) + 1) * (z.re - u)) ≤ B * ((n : ℝ) + 1) ^ 2 * (Real.exp (-s) * Real.exp (-s) ^ n) := by
        gcongr; exact ha n
    _ = _ := by ring

section
variable {a : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (ha : ∀ n : ℕ, |a (n + 1)| ≤ B * ((n : ℝ) + 1) ^ 2) {u : ℝ}
include hB ha

theorem holExt_diff : DifferentiableOn ℂ (holExt a u) {z | u < z.re} := fun z hz => by
  set s := (z.re - u) / 2
  have hz' : u < z.re := hz
  have hs : 0 < s := by simp only [s]; linarith
  have hU : IsOpen {w : ℂ | u + s < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have h : DifferentiableOn ℂ (holExt a u) {w : ℂ | u + s < w.re} :=
    Complex.differentiableOn_tsum_of_summable_norm ((summable_maj hs).mul_left (B * Real.exp (-s)))
      (fun n => by fun_prop) hU fun n w hw => term_le hB ha hs (le_of_lt hw) n
  have hzU : z ∈ {w : ℂ | u + s < w.re} := by show u + s < z.re; simp only [s]; linarith
  exact (h.differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

theorem holExt_le {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : u + s ≤ z.re) : ‖holExt a u z‖ ≤ B * Real.exp (-s) * msum s := by
  unfold holExt msum
  rw [← tsum_mul_left]
  exact tsum_of_norm_bounded ((summable_maj hs).mul_left (B * Real.exp (-s))).hasSum fun n => term_le hB ha hs hz n

theorem holExt_re {z : ℂ} (hz : u < z.re) : (holExt a u z).re =
    ∑' n : ℕ, a (n + 1) * Real.exp (-((n + 1 : ℕ) : ℝ) * (z.re - u)) * Real.cos (((n + 1 : ℕ) : ℝ) * z.im) := by
  have hs : 0 < z.re - u := by linarith
  have h1 : Summable fun n : ℕ => (a (n + 1) : ℂ) * Complex.exp (-((n : ℂ) + 1) * (z - u)) :=
    Summable.of_norm_bounded ((summable_maj hs).mul_left (B * Real.exp (-(z.re - u)))) fun n =>
      term_le hB ha hs (by linarith) n
  unfold holExt
  rw [Complex.re_tsum h1]
  refine tsum_congr fun n => ?_
  rw [Complex.re_ofReal_mul, Complex.exp_re, mul_assoc]
  have e1 : (-((n : ℂ) + 1) * (z - u)).re = -((n + 1 : ℕ) : ℝ) * (z.re - u) := by simp [Complex.mul_re]
  have e2 : (-((n : ℂ) + 1) * (z - u)).im = -(((n + 1 : ℕ) : ℝ) * z.im) := by simp [Complex.mul_im]; ring
  rw [e1, e2, Real.cos_neg]

/-- Cauchy estimate for all derivatives. -/
theorem deriv_ext_le {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : u + s + 1 ≤ z.re) (N : ℕ) :
    ‖iteratedFDeriv ℝ N (fun z => (holExt a u z).re) z‖ ≤ N.factorial * (B * Real.exp (-s) * msum s) := by
  have hd := holExt_diff hB ha (u := u)
  have hU : IsOpen {w : ℂ | u < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hball : ∀ w ∈ Metric.closedBall z 1, u + s ≤ w.re := fun w hw => by
    have h1 := (Complex.abs_re_le_norm (w - z)).trans (by simpa [dist_eq_norm] using hw)
    rw [Complex.sub_re, abs_le] at h1
    linarith [h1.1]
  have hcl : Metric.closedBall z 1 ⊆ {w : ℂ | u < w.re} := fun w hw => by
    have := hball w hw
    show u < w.re; linarith
  have han : AnalyticAt ℂ (holExt a u) z := hd.analyticAt (hU.mem_nhds (hcl (Metric.mem_closedBall_self zero_le_one)))
  have hcd : ContDiffAt ℂ (N : ℕ∞) (holExt a u) z := han.contDiffAt
  have h1 : ‖iteratedDeriv N (holExt a u) z‖ ≤ N.factorial * (B * Real.exp (-s) * msum s) / 1 ^ N :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le N one_pos
      ((hd.mono hcl).diffContOnCl_ball subset_rfl) fun w hw =>
        holExt_le hB ha hs (hball w (Metric.sphere_subset_closedBall hw))
  rw [one_pow, div_one] at h1
  have h2 : ‖iteratedFDeriv ℝ N (holExt a u) z‖ = ‖iteratedDeriv N (holExt a u) z‖ := by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← ContDiffAt.restrictScalars_iteratedFDeriv (𝕜 := ℝ) hcd]
    exact ContinuousMultilinearMap.norm_restrictScalars (𝕜' := ℝ) (f := iteratedFDeriv ℂ N (holExt a u) z)
  have h3 := Complex.reCLM.norm_iteratedFDeriv_comp_left (N := (N : ℕ∞)) (n := N) (hcd.restrict_scalars ℝ) le_rfl
  rw [Complex.reCLM_norm, one_mul, h2] at h3
  exact h3.trans h1

end

theorem harmExt_eq {h : Fld quantumStrip} (hh : ModeGood h) (u : ℝ) :
    EqOn (harmExt (fun n => mode n h) u) (fun z => (holExt (fun n => mode n h u) u z).re) {z | u < z.re} := fun z hz => by
  obtain ⟨C, hC, h1⟩ := hh.coef
  exact (holExt_re (a := fun n => mode n h u) (B := C * (2 + |u|) ^ 3) (by positivity) (fun n => h1 n u) hz).symm

theorem ModeGood.harmonic' {h : Fld quantumStrip} (hh : ModeGood h) (u : ℝ) :
    Harmonic {z | u < z.re} (harmExt (fun n => mode n h) u) := fun z hz => by
  obtain ⟨C, hC, h1⟩ := hh.coef
  have hU : IsOpen {w : ℂ | u < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd := holExt_diff (a := fun n => mode n h u) (B := C * (2 + |u|) ^ 3) (u := u) (by positivity) (fun n => h1 n u)
  have h2 := (hd.analyticAt (hU.mem_nhds hz)).harmonicAt_re
  exact (InnerProductSpace.harmonicAt_congr_nhds ((harmExt_eq hh u).eventuallyEq_of_mem (hU.mem_nhds hz))).2 h2

theorem tendsto_bound (C b : ℝ) (N : ℕ) :
    Tendsto (fun u : ℝ => N.factorial * (C * (2 + |u|) ^ 3 * Real.exp (-(b - 1 - u)) * msum 1)) atBot (𝓝 0) := by
  have h1 : Tendsto (fun v : ℝ => v ^ 3 * Real.exp (-v)) atTop (𝓝 0) := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3
  have h2 : Tendsto (fun u : ℝ => 2 + -u) atBot atTop := tendsto_atTop_add_const_left _ _ tendsto_neg_atBot_atTop
  have h3 := (h1.comp h2).const_mul (N.factorial * C * Real.exp (3 - b) * msum 1)
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_le_atBot 0] with u hu
  simp only [Function.comp]
  have e : Real.exp (-(b - 1 - u)) = Real.exp (3 - b) * Real.exp (-(2 + -u)) := by rw [← Real.exp_add]; congr 1; ring
  rw [e, abs_of_nonpos hu]; ring

theorem msum_anti {s : ℝ} (hs : 1 ≤ s) : msum s ≤ msum 1 := by
  refine (summable_maj (by linarith)).tsum_le_tsum (fun n => ?_) (summable_maj one_pos)
  gcongr

theorem ModeGood.harmExt_tendsto' {h : Fld quantumStrip} (hh : ModeGood h) (N : ℕ) (b₁ b₂ : ℝ) :
    TendstoUniformlyOn (fun u z => iteratedFDeriv ℝ N (harmExt (fun n => mode n h) u) z) (fun _ => 0) atBot
      {z | b₁ ≤ z.re ∧ z.re ≤ b₂} := by
  obtain ⟨C, hC, h1⟩ := hh.coef
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_bound C b₁ N).eventually_lt_const hε, eventually_le_atBot (b₁ - 2)] with u hu hu2 z hz
  have hU : IsOpen {w : ℂ | u < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hzu : u < z.re := by linarith [hz.1]
  have he := ((harmExt_eq hh u).eventuallyEq_of_mem (hU.mem_nhds hzu)).iteratedFDeriv ℝ N
  rw [dist_zero_left, he.eq_of_nhds]
  have hs : 1 ≤ b₁ - 1 - u := by linarith
  refine lt_of_le_of_lt ?_ hu
  refine (deriv_ext_le (a := fun n => mode n h u) (B := C * (2 + |u|) ^ 3) (by positivity) (fun n => h1 n u)
    (s := b₁ - 1 - u) (by linarith) (by linarith [hz.1]) N).trans ?_
  have := msum_anti hs
  gcongr

end MoT.S06O2
