import IGBlueprint.S27Order
import IGBlueprint.Lib.N7_1Heights
import IGBlueprint.Lib.N4_6TipClass
import IGBlueprint.Lib.N27_4GateReady
import InteractingSLE.Spec.Supplement.R6RefPhase

/-!
# Node 27.4, part 29: exact single-slit tip boundary limit (including at the tip `t = x`)

Proves the exact exposed-bank boundary limit of a single-slit reworded mean pulled back through
a real-boundary-conformal transition `τ` with `τ x = 0` and `τ'(x) > 0` (`R16.IsRealBoundaryConformal`):
* `reword_marks_ne_zero_of_mem_H`: at any interior tip `a.η t ∈ H` before lifetime,
  `0 ∉ (a.reword w t).marks` (direct from `N4_6TipClass.collision_bounds`).
* `exists_free_collar_reword`: hence `∃ r > 0, ∀ u ∈ Ioo (-r) r, u ≠ 0 →
  (a.reword w t).heights k u = if u < 0 then -lam k else lam k`.
* `tendsto_arg_sub_arg_of_realBoundaryConformal`: for any `τ` satisfying `R16.IsRealBoundaryConformal τ x δ`
  with `τ x = 0`, we have `Tendsto (fun z => Complex.arg (τ z) - Complex.arg (z - (x : ℂ))) (𝓝[H] (t : ℂ)) (𝓝 0)`
  for EVERY `t ∈ Ioo (x - δ) (x + δ)` — INCLUDING at the jump point `t = x` (where
  `τ z / (z - x) → deriv (schwarzReflect τ) x > 0` by `R16.IsRealBoundaryConformal.deriv_schwarzReflect_pos`)!
* `tendsto_mean_sub_jump_zero`: for any word `w` with `∀ u ∈ Ioo (x - r) (x + r), u ≠ x →
  w.heights k u = (if u < x then -lam k else lam k) + c`, the difference
  `w.mean k z - (lam k * (1 - 2 * Complex.arg (z - x) / π) + c)` tends to `0` at EVERY
  `t ∈ Ioo (x - r) (x + r)` (INCLUDING `t = x`!), proved via `PiecewiseConstant.existsUnique_isBoundedHarmonicExtension`.
* `tendsto_singleTip_matched`: combining the two cancels the singular `arg` jumps at `t = x`,
  proving `Tendsto (fun z => (w_tip.mean k (τ z) - θ * chi k) - w_gate.mean k z) (𝓝[H] (t : ℂ)) (𝓝 0)`
  for EVERY `t ∈ Ioo (x - δ') (x + δ')` (including `t = x`)!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper.CA

/-! ### No force point at `0` when `a.η t ∈ H` (`N4_6TipClass.collision_bounds`) -/

theorem reword_marks_ne_zero_of_mem_H {k : ℝ} {w : Word} {a : Stage} {B : ℝ≥0 → ℝ}
    (hg : a.generated)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) B a.life)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (hH : a.η t ∈ QuantumZipper.H) :
    (0 : ℝ) ∉ (a.reword w t).marks := by
  have him_ne : (a.η t).im ≠ 0 := ne_of_gt hH
  obtain ⟨hL, hR⟩ := N4_6TipClass.collision_bounds hg hp ht
  intro hmem
  unfold Word.marks at hmem
  simp only [Stage.reword, mem_union, mem_setOf_eq, List.mem_ofFn] at hmem
  rcases hmem with ⟨b, i, hi⟩ | ⟨b, j, hj⟩
  · have h0 : a.toDrive.left w i t - a.W t = 0 := congrArg Prod.fst hi
    exact him_ne (hL i (sub_eq_zero.1 h0)).1
  · have h0 : a.toDrive.right w j t - a.W t = 0 := congrArg Prod.fst hj
    exact him_ne (hR j (sub_eq_zero.1 h0)).1

theorem exists_free_collar_reword {k : ℝ} {w : Word} {a : Stage} {B : ℝ≥0 → ℝ}
    (hg : a.generated)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) B a.life)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (hH : a.η t ∈ QuantumZipper.H) :
    ∃ r > 0, ∀ u ∈ Ioo (-r) r, u ≠ 0 →
      (a.reword w t).heights k u = if u < 0 then -lam k else lam k := by
  have h0_not : (0 : ℝ) ∉ (a.reword w t).marks := reword_marks_ne_zero_of_mem_H hg hp ht hH
  have hfin : (a.reword w t).marks.Finite := N7_1H.finite_marks (a.reword w t)
  have hopen : IsOpen ((a.reword w t).marks)ᶜ := hfin.isClosed.isOpen_compl
  obtain ⟨r, hr, hrball⟩ := Metric.isOpen_iff.1 hopen 0 h0_not
  refine ⟨r, hr, fun u hu hu0 => ?_⟩
  -- Since `(a.reword w t).marks` is disjoint from `Ioo (-r) r`, every mark has `|m.1| ≥ r > |u|`,
  -- so `(a.reword w t).cum s |u| = 0` for both sides `s`!
  have hcum0 : ∀ s : Side, (a.reword w t).cum s |u| = 0 := fun s => by
    unfold Word.cum
    refine Finset.sum_eq_zero fun i _ => ?_
    have hm_in : ((a.reword w t).atSide s)[i].1 ∈ (a.reword w t).marks := by
      cases s
      · exact Or.inl ⟨_, List.getElem_mem _⟩
      · exact Or.inr ⟨_, List.getElem_mem _⟩
    have hm_ge : r ≤ |((a.reword w t).atSide s)[i].1| := by
      by_contra hlt
      have hmem : ((a.reword w t).atSide s)[i].1 ∈ Metric.ball (0 : ℝ) r := by
        simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using not_le.1 hlt
      exact hrball hmem hm_in
    have hu_lt : |u| < r := abs_lt.2 hu
    have hnot_le : ¬ |((a.reword w t).atSide s)[i].1| ≤ |u| := by linarith
    simp [hnot_le]
  unfold Word.heights
  split_ifs with hlt
  · rw [hcum0 .left]; ring
  · rw [hcum0 .right]; ring

/-! ### Exact cancellation of `Complex.arg (τ z) - Complex.arg (z - x)` on `Ioo (x - δ) (x + δ)` -/

/-- For any `τ` satisfying `R16.IsRealBoundaryConformal τ x δ` with `τ x = 0`,
`Complex.arg (τ z) - Complex.arg (z - x) → 0` as `z → t` in `H` for EVERY `t ∈ Ioo (x - δ) (x + δ)`,
INCLUDING at the jump point `t = x`! -/
theorem tendsto_arg_sub_arg_of_realBoundaryConformal {τ : ℂ → ℂ} {x δ : ℝ} (hδ : 0 < δ)
    (hτ : R16.IsRealBoundaryConformal τ x δ) (hτx : τ (x : ℂ) = 0)
    {t : ℝ} (ht : t ∈ Ioo (x - δ) (x + δ)) :
    Tendsto (fun z => Complex.arg (τ z) - Complex.arg (z - (x : ℂ))) (𝓝[H] (t : ℂ)) (𝓝 0) := by
  let S := schwarzReflect τ
  have hS_diff : DifferentiableOn ℂ S (Metric.ball (x : ℂ) δ) := hτ.differentiableOn_schwarzReflect
  have hS_eq : EqOn S τ (QuantumZipper.Hbar ∩ Metric.ball (x : ℂ) δ) := fun z hz => by
    simp [S, schwarzReflect, hz.1]
  have ht_ball : (t : ℂ) ∈ Metric.ball (x : ℂ) δ := by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hx_ball : (x : ℂ) ∈ Metric.ball (x : ℂ) δ := Metric.mem_ball_self hδ
  -- `S` has strictly positive real derivative on `Ioo (x - δ) (x + δ)` (`deriv_schwarzReflect_pos`),
  -- hence `fun y : ℝ => (S y).re` is strictly increasing on `Ioo (x - δ) (x + δ)` with value `0` at `x`!
  have hS_real_deriv_pos : ∀ y ∈ Ioo (x - δ) (x + δ),
      0 < (deriv S (y : ℂ)).re ∧ (deriv S (y : ℂ)).im = 0 := fun y hy => by
    have hy_ball : (y : ℂ) ∈ Metric.ball (x : ℂ) δ := by
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    have hpos := hτ.deriv_schwarzReflect_pos hy_ball
    exact ⟨hpos.1, hpos.2⟩
  have hS_real_im0 : ∀ y ∈ Ioo (x - δ) (x + δ), (S (y : ℂ)).im = 0 := fun y hy => by
    have hy_ball : (y : ℂ) ∈ Metric.ball (x : ℂ) δ := by
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    exact (hτ.im_schwarzReflect hy_ball).2.1 (by simp)
  have hS_mono : StrictMonoOn (fun y : ℝ => (S (y : ℂ)).re) (Ioo (x - δ) (x + δ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
    · refine (Complex.continuous_re.comp_continuousOn
        (hS_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun y hy => ?_))
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    · intro y hy
      rw [interior_Ioo] at hy
      have hy_ball : (y : ℂ) ∈ Metric.ball (x : ℂ) δ := by
        rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith [hy.1, hy.2]
      have hdC : HasDerivAt S (deriv S (y : ℂ)) (y : ℂ) :=
        (hS_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hy_ball)).hasDerivAt
      have hdR : HasDerivAt (fun r : ℝ => (S (r : ℂ)).re) (deriv S (y : ℂ)).re y := by
        have hcomp := hdC.comp_ofReal
        exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hcomp
      rw [hdR.deriv]
      exact (hS_real_deriv_pos y hy).1
  have hSx : S (x : ℂ) = 0 := (hS_eq ⟨by simp [QuantumZipper.Hbar], hx_ball⟩).trans hτx
  rcases lt_trichotomy t x with hlt | rfl | hgt
  · -- Case `t < x`: `(S t).re < 0`, `(S t).im = 0`, and `t - x < 0`, so BOTH `arg (τ z)` and `arg (z - x)` tend to `π`!
    have hSt_neg : (S (t : ℂ)).re < 0 := by
      have h1 := hS_mono ht ⟨by linarith, by linarith⟩ hlt
      rwa [hSx, Complex.zero_re] at h1
    have hSt_im : (S (t : ℂ)).im = 0 := hS_real_im0 t ht
    have hlim_τ : Tendsto τ (𝓝[H] (t : ℂ)) (𝓝 (S (t : ℂ))) := by
      have h1 : Tendsto S (𝓝[H] (t : ℂ)) (𝓝 (S (t : ℂ))) :=
        (hS_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds ht_ball)).tendsto.mono_left nhdsWithin_le_nhds
      refine h1.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht_ball), self_mem_nhdsWithin]
        with z hzb hzH
      exact hS_eq ⟨le_of_lt hzH, hzb⟩
    -- For any `w → c` with `c.re < 0, c.im = 0` and `w.im > 0`, `Complex.arg w → π`!
    have harg_neg : ∀ {f : ℂ → ℂ} {c : ℂ}, c.re < 0 → c.im = 0 →
        Tendsto f (𝓝[H] (t : ℂ)) (𝓝 c) → (∀ᶠ z in 𝓝[H] (t : ℂ), 0 < (f z).im) →
        Tendsto (fun z => Complex.arg (f z)) (𝓝[H] (t : ℂ)) (𝓝 Real.pi) := by
      intro f c hcre hcim hlim hpos
      -- `-f z → -c` where `(-c).re > 0, (-c).im = 0`, so `arg (-f z) → 0`, and for `Im(f z) > 0`, `arg (f z) = arg (-f z) + π`!
      have hneg_lim : Tendsto (fun z => -f z) (𝓝[H] (t : ℂ)) (𝓝 (-c)) := hlim.neg
      have harg_cont : ContinuousAt Complex.arg (-c) :=
        Complex.continuousAt_arg (Or.inl (by simp [hcre]))
      have harg_0 : Complex.arg (-c) = 0 :=
        Complex.arg_eq_zero_iff.2 ⟨by simp [hcre.le], by simp [hcim]⟩
      have h1 := (harg_cont.tendsto.comp hneg_lim).add_const Real.pi
      rw [harg_0, zero_add] at h1
      refine h1.congr' ?_
      filter_upwards [hpos] with z hz
      have h2 := Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz
      linarith
    have hpos_τ : ∀ᶠ z in 𝓝[H] (t : ℂ), 0 < (τ z).im := by
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht_ball), self_mem_nhdsWithin]
        with z hzb hzH
      exact hτ.2.2.2.1 ⟨hzH, hzb⟩
    have hpos_sub : ∀ᶠ z in 𝓝[H] (t : ℂ), 0 < (z - (x : ℂ)).im := by
      filter_upwards [self_mem_nhdsWithin] with z hzH; simpa using hzH
    have h1 := harg_neg hSt_neg hSt_im hlim_τ hpos_τ
    have h2 := harg_neg (c := (t : ℂ) - (x : ℂ)) (by simp [hlt]) (by simp)
      ((continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hpos_sub
    simpa only [sub_self] using h1.sub h2
  · -- Case `t = x`: `τ z / (z - x) → deriv S x > 0` (real positive!), so `arg(τ z) - arg(z - x) = arg(τ z / (z - x)) → 0`!
    have hd : HasDerivAt S (deriv S (x : ℂ)) (x : ℂ) :=
      (hS_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hx_ball)).hasDerivAt
    have hslope : Tendsto (fun z => (S z - S (x : ℂ)) / (z - (x : ℂ))) (𝓝[≠] (x : ℂ)) (𝓝 (deriv S (x : ℂ))) := by
      simpa [slope_def_field] using hasDerivAt_iff_tendsto_slope.1 hd
    have hle_ne : 𝓝[H] (x : ℂ) ≤ 𝓝[≠] (x : ℂ) :=
      nhdsWithin_mono _ fun z hz heq => by
        change 0 < z.im at hz; rw [heq, Complex.ofReal_im] at hz; exact lt_irrefl 0 hz
    have hquot : Tendsto (fun z => τ z / (z - (x : ℂ))) (𝓝[H] (x : ℂ)) (𝓝 (deriv S (x : ℂ))) := by
      refine (hslope.mono_left hle_ne).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hx_ball), self_mem_nhdsWithin]
        with z hzb hzH
      rw [hS_eq ⟨le_of_lt hzH, hzb⟩, hSx, sub_zero]
    have hd_pos := hS_real_deriv_pos x ht
    have harg_cont : ContinuousAt Complex.arg (deriv S (x : ℂ)) :=
      Complex.continuousAt_arg (Or.inl hd_pos.1)
    have harg_0 : Complex.arg (deriv S (x : ℂ)) = 0 :=
      Complex.arg_eq_zero_iff.2 ⟨hd_pos.1.le, hd_pos.2⟩
    have hlim_arg : Tendsto (fun z => Complex.arg (τ z / (z - (x : ℂ)))) (𝓝[H] (x : ℂ)) (𝓝 0) := by
      simpa only [harg_0] using harg_cont.tendsto.comp hquot
    refine hlim_arg.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hx_ball), self_mem_nhdsWithin]
      with z hzb hzH
    have hτz_pos : 0 < (τ z).im := hτ.2.2.2.1 ⟨hzH, hzb⟩
    have hzx_pos : 0 < (z - (x : ℂ)).im := by simpa using hzH
    have harg_τ : Complex.arg (τ z) ∈ Ioo 0 Real.pi := Complex.arg_pos_iff.2 (Or.inr hτz_pos) |> fun h =>
      ⟨h, lt_of_le_of_ne (Complex.arg_le_pi _) fun heq => by
        have := (Complex.arg_eq_pi_iff.1 heq).2; linarith⟩
    have harg_zx : Complex.arg (z - (x : ℂ)) ∈ Ioo 0 Real.pi := Complex.arg_pos_iff.2 (Or.inr hzx_pos) |> fun h =>
      ⟨h, lt_of_le_of_ne (Complex.arg_le_pi _) fun heq => by
        have := (Complex.arg_eq_pi_iff.1 heq).2; linarith⟩
    have hdiff_mem : Complex.arg (τ z) - Complex.arg (z - (x : ℂ)) ∈ Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [harg_τ.1, harg_zx.2], by linarith [harg_τ.2, harg_zx.1]⟩
    have hτne : τ z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hτz_pos; exact lt_irrefl 0 hτz_pos
    have hzxne : z - (x : ℂ) ≠ 0 := fun h => by rw [h, Complex.zero_im] at hzx_pos; exact lt_irrefl 0 hzx_pos
    -- `arg (a / b) = arg a - arg b` whenever `arg a - arg b ∈ Ioc (-π) π`!
    rw [div_eq_mul_inv]
    have h1 := Complex.arg_mul_coe_angle hτne (inv_ne_zero hzxne)
    rw [Complex.arg_inv_coe_angle] at h1
    have h2 : (Complex.arg (τ z * (z - (x : ℂ))⁻¹) : Real.Angle) =
        ((Complex.arg (τ z) - Complex.arg (z - (x : ℂ)) : ℝ) : Real.Angle) := by
      rw [h1, Real.Angle.coe_sub]
    exact Real.Angle.coe_inj_of_mem_Ioc (Complex.arg_mem_Ioc _) hdiff_mem h2
  · -- Case `x < t`: `(S t).re > 0`, `(S t).im = 0`, and `t - x > 0`, so BOTH `arg (τ z)` and `arg (z - x)` tend to `0`!
    have hSt_pos : 0 < (S (t : ℂ)).re := by
      have h1 := hS_mono ⟨by linarith, by linarith⟩ ht hgt
      rwa [hSx, Complex.zero_re] at h1
    have hSt_im : (S (t : ℂ)).im = 0 := hS_real_im0 t ht
    have hlim_τ : Tendsto τ (𝓝[H] (t : ℂ)) (𝓝 (S (t : ℂ))) := by
      have h1 : Tendsto S (𝓝[H] (t : ℂ)) (𝓝 (S (t : ℂ))) :=
        (hS_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds ht_ball)).tendsto.mono_left nhdsWithin_le_nhds
      refine h1.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht_ball), self_mem_nhdsWithin]
        with z hzb hzH
      exact hS_eq ⟨le_of_lt hzH, hzb⟩
    have h1 : Tendsto (fun z => Complex.arg (τ z)) (𝓝[H] (t : ℂ)) (𝓝 0) := by
      have hc := Complex.continuousAt_arg (Or.inl hSt_pos)
      have h0 := Complex.arg_eq_zero_iff.2 ⟨hSt_pos.le, hSt_im⟩
      simpa only [h0] using hc.tendsto.comp hlim_τ
    have h2 : Tendsto (fun z => Complex.arg (z - (x : ℂ))) (𝓝[H] (t : ℂ)) (𝓝 0) := by
      have hc := Complex.continuousAt_arg (z := (t : ℂ) - (x : ℂ)) (Or.inl (by simp [hgt]))
      have h0 := Complex.arg_eq_zero_iff.2 ⟨by simp [hgt.le], by simp⟩
      simpa only [h0] using hc.tendsto.comp
        ((continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    simpa only [sub_self] using h1.sub h2

/-! ### Exact cancellation of the single-step jump in `Word.mean` -/

/-- Canonical bounded harmonic step function on `H` jumping from `-lam k` on `(-∞, x)` to `+lam k` on `(x, ∞)`. -/
def stepHarmonic (k x : ℝ) (z : ℂ) : ℝ :=
  lam k * (1 - 2 * Complex.arg (z - (x : ℂ)) / Real.pi)

/-- `stepHarmonic k x` is the bounded harmonic extension of `if u < x then -lam k else lam k` off `{x}`. -/
theorem isBoundedHarmonicExtension_stepHarmonic (k x : ℝ) :
    IsBoundedHarmonicExtension (fun u => if u < x then -lam k else lam k) {x} (stepHarmonic k x) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Harmonic on `H`: `Complex.arg (z - x) = (Complex.log (z - x)).im`, and `Complex.log (z - x)` is holomorphic on `H`!
    intro z hz
    have hpos : 0 < (z - (x : ℂ)).im := by simpa using hz
    have hslit : z - (x : ℂ) ∈ Complex.slitPlane := Or.inr (ne_of_gt hpos)
    have hlog_hol : DifferentiableAt ℂ (fun w => Complex.log (w - (x : ℂ))) z :=
      (Complex.differentiableAt_log hslit).comp z (differentiableAt_id.sub (differentiableAt_const _))
    have harg_harm : InnerProductSpace.HarmonicAt (fun w => Complex.arg (w - (x : ℂ))) z := by
      have h1 := hlog_hol.harmonicAt_im
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [N1_1.isOpen_H.mem_nhds hz] with w _
      exact (Complex.log_im (w - (x : ℂ))).symm
    have hfun : stepHarmonic k x = fun w => lam k + (-2 * lam k / Real.pi) * Complex.arg (w - (x : ℂ)) := by
      funext w; unfold stepHarmonic; ring
    rw [hfun]
    exact (InnerProductSpace.harmonicAt_const (lam k)).add (harg_harm.const_mul _)
  · -- Bounded on `H` by `|lam k|` (since `arg (z - x) ∈ (0, π)` on `H`).
    refine ⟨|lam k|, fun z hz => ?_⟩
    have hpos : 0 < (z - (x : ℂ)).im := by simpa using hz
    have ha0 : 0 ≤ Complex.arg (z - (x : ℂ)) := (Complex.arg_pos_iff.2 (Or.inr hpos)).le
    have haπ : Complex.arg (z - (x : ℂ)) ≤ Real.pi := Complex.arg_le_pi _
    unfold stepHarmonic
    rw [abs_mul]
    have h1 : |1 - 2 * Complex.arg (z - (x : ℂ)) / Real.pi| ≤ 1 := by
      rw [abs_le]
      have hdiv0 : 0 ≤ Complex.arg (z - (x : ℂ)) / Real.pi := div_nonneg ha0 Real.pi_pos.le
      have hdiv1 : Complex.arg (z - (x : ℂ)) / Real.pi ≤ 1 := (div_le_one Real.pi_pos).2 haπ
      constructor <;> linarith
    nlinarith [abs_nonneg (lam k)]
  · -- Boundary limit at `u ≠ x`: `arg (z - x) → 0` for `u > x` and `arg (z - x) → π` for `u < x`!
    intro u hu
    have hux : u ≠ x := by simpa using hu
    rcases lt_or_gt_of_ne hux with hlt | hgt
    · rw [if_pos hlt]
      have hlim_sub : Tendsto (fun z : ℂ => -(z - (x : ℂ))) (𝓝[H] (u : ℂ)) (𝓝 (-((u : ℂ) - (x : ℂ)))) :=
        ((continuous_id.sub continuous_const).neg.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      have harg_cont : ContinuousAt Complex.arg (-((u : ℂ) - (x : ℂ))) :=
        Complex.continuousAt_arg (Or.inl (by simp [hlt]))
      have harg_0 : Complex.arg (-((u : ℂ) - (x : ℂ))) = 0 :=
        Complex.arg_eq_zero_iff.2 ⟨by simp [hlt.le], by simp⟩
      have harg_π : Tendsto (fun z : ℂ => Complex.arg (z - (x : ℂ))) (𝓝[H] (u : ℂ)) (𝓝 Real.pi) := by
        have h1 := (harg_cont.tendsto.comp hlim_sub).add_const Real.pi
        rw [harg_0, zero_add] at h1
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hzpos : 0 < (z - (x : ℂ)).im := by simpa using hz
        linarith [Complex.arg_neg_eq_arg_sub_pi_of_im_pos hzpos]
      have h2 := tendsto_const_nhds.mul (tendsto_const_nhds.sub ((tendsto_const_nhds.mul harg_π).div_const Real.pi))
      have hval : lam k * (1 - 2 * Real.pi / Real.pi) = -lam k := by
        rw [mul_div_cancel_right₀ _ Real.pi_pos.ne']; ring
      simpa only [stepHarmonic, hval] using h2
    · rw [if_neg (not_lt.2 hgt.le)]
      have hlim_sub : Tendsto (fun z : ℂ => z - (x : ℂ)) (𝓝[H] (u : ℂ)) (𝓝 ((u : ℂ) - (x : ℂ))) :=
        ((continuous_id.sub continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      have harg_cont : ContinuousAt Complex.arg ((u : ℂ) - (x : ℂ)) :=
        Complex.continuousAt_arg (Or.inl (by simp [hgt]))
      have harg_0 : Complex.arg ((u : ℂ) - (x : ℂ)) = 0 :=
        Complex.arg_eq_zero_iff.2 ⟨by simp [hgt.le], by simp⟩
      have harg_lim : Tendsto (fun z : ℂ => Complex.arg (z - (x : ℂ))) (𝓝[H] (u : ℂ)) (𝓝 0) := by
        simpa only [harg_0] using harg_cont.tendsto.comp hlim_sub
      have h2 := tendsto_const_nhds.mul (tendsto_const_nhds.sub ((tendsto_const_nhds.mul harg_lim).div_const Real.pi))
      have hval : lam k * (1 - 2 * 0 / Real.pi) = lam k := by ring
      simpa only [stepHarmonic, hval] using h2

/-- If `w : Word` has boundary height `(if u < x then -lam k else lam k) + c` on `Ioo (x - r) (x + r) \ {x}`,
then `w.mean k z - (stepHarmonic k x z + c)` tends to `0` at EVERY `t ∈ Ioo (x - r) (x + r)`
(INCLUDING `t = x`!)! -/
theorem tendsto_wordMean_sub_stepHarmonic_zero {k x c r : ℝ} (hr : 0 < r) {w : Word}
    (hfree : ∀ u ∈ Ioo (x - r) (x + r), u ≠ x →
      w.heights k u = (if u < x then -lam k else lam k) + c)
    {t : ℝ} (ht : t ∈ Ioo (x - r) (x + r)) :
    Tendsto (fun z => w.mean k z - (stepHarmonic k x z + c)) (𝓝[H] (t : ℂ)) (𝓝 0) := by
  let g_rem : ℝ → ℝ := fun u =>
    if u ∈ Ioo (x - r) (x + r) then 0 else w.heights k u - ((if u < x then -lam k else lam k) + c)
  let S : Set ℝ := (w.marks \ Ioo (x - r) (x + r)) ∪ {x - r, x + r}
  have hS_fin : S.Finite := ((N7_1H.finite_marks w).subset diff_subset).union (Set.toFinite _)
  have hpc_S : PiecewiseConstant g_rem S := by
    refine ⟨hS_fin, fun u hu => ?_⟩
    by_cases huI : u ∈ Ioo (x - r) (x + r)
    · exact ⟨Ioo (x - r) (x + r), isOpen_Ioo.mem_nhds huI, fun v hv => by simp [g_rem, hv, huI]⟩
    · have hu_not_m : u ∉ w.marks := fun hm => hu (Or.inl ⟨hm, huI⟩)
      have hu_ne_l : u ≠ x - r := fun h => hu (Or.inr (Or.inl h))
      have hu_ne_r : u ≠ x + r := fun h => hu (Or.inr (Or.inr h))
      have hu_out : u ∉ Icc (x - r) (x + r) := fun h => by
        rcases eq_or_lt_of_le h.1 with h1 | h1
        · exact hu_ne_l h1.symm
        · rcases eq_or_lt_of_le h.2 with h2 | h2
          · exact hu_ne_r h2
          · exact huI ⟨h1, h2⟩
      -- Locally constant on `ℝ \ w.marks`: pick `δ_u > 0` smaller than `min |u - m|` over finite `m ∈ w.marks`!
      have hU_exists : ∃ U : Set ℝ, IsOpen U ∧ u ∈ U ∧ ∀ v ∈ U, w.heights k v = w.heights k u := by
        have hfin_m := N7_1H.finite_marks w
        have hopen_c : IsOpen w.marksᶜ := hfin_m.isClosed.isOpen_compl
        obtain ⟨δ_u, hδ_u, hball_u⟩ := Metric.isOpen_iff.1 hopen_c u hu_not_m
        refine ⟨Metric.ball u δ_u, Metric.isOpen_ball, Metric.mem_ball_self hδ_u, fun v hv => ?_⟩
        have h0_mem : (0 : ℝ) ∈ w.marks := by simp [Word.marks, InteractingSLE.forceJumpSet]
        have hu0 : u ≠ 0 := fun h => hu_not_m (h ▸ h0_mem)
        have hv0 : v ≠ 0 := fun h => hball_u hv (h ▸ h0_mem)
        have hsame_sign : (v < 0) ↔ (u < 0) := by
          have hdist0 : δ_u ≤ |u| := by
            by_contra hlt; push_neg at hlt
            have : (0 : ℝ) ∈ Metric.ball u δ_u := by simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hlt
            exact hball_u this h0_mem
          have hduv : |v - u| < δ_u := by simpa [Metric.mem_ball, Real.dist_eq] using hv
          rcases lt_or_gt_of_ne hu0 with hneg | hpos
          · rw [abs_of_neg hneg] at hdist0
            have hvneg : v < 0 := by linarith [(abs_lt.1 hduv).2]
            simp [hneg, hvneg]
          · rw [abs_of_pos hpos] at hdist0
            have hvpos : 0 < v := by linarith [(abs_lt.1 hduv).1]
            simp [hpos.not_lt, hvpos.not_lt]
        have hcum_eq : ∀ s : Side, w.cum s |v| = w.cum s |u| := fun s => by
          rw [N14_1.cum_list', N14_1.cum_list']
          congr 1
          refine List.map_congr_left fun m hm => ?_
          have hm_mark : m.1 ∈ w.marks := by
            cases s with
            | left =>
              rw [Word.marks, InteractingSLE.forceJumpSet]; right; left
              obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm; exact ⟨i, congrArg Prod.fst hi⟩
            | right =>
              rw [Word.marks, InteractingSLE.forceJumpSet]; right; right
              obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm; exact ⟨i, congrArg Prod.fst hi⟩
          have hm_not : m.1 ∉ Metric.ball u δ_u := fun h => hball_u h hm_mark
          have hm_ge : δ_u ≤ |m.1 - u| := by simpa [Metric.mem_ball, Real.dist_eq] using hm_not
          have hduv : |v - u| < δ_u := by simpa [Metric.mem_ball, Real.dist_eq] using hv
          have hiff : |m.1| ≤ |v| ↔ |m.1| ≤ |u| := by
            rcases lt_or_gt_of_ne hu0 with hneg | hpos
            · have hvneg : v < 0 := hsame_sign.2 hneg
              rw [abs_of_neg hneg, abs_of_neg hvneg]
              have h0m : δ_u ≤ |u| := by
                by_contra hlt; push_neg at hlt
                exact hball_u (by simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hlt) h0_mem
              rw [abs_of_neg hneg] at h0m
              constructor <;> intro hle
              · by_contra hgt; push_neg at hgt
                rcases le_total 0 m.1 with hm0 | hm0
                · rw [abs_of_nonneg hm0] at hle hgt; linarith [(abs_lt.1 hduv).1]
                · rw [abs_of_nonpos hm0] at hle hgt
                  have : |m.1 - u| < δ_u := abs_lt.2 ⟨by linarith [(abs_lt.1 hduv).1], by linarith [(abs_lt.1 hduv).2]⟩
                  linarith
              · by_contra hgt; push_neg at hgt
                rcases le_total 0 m.1 with hm0 | hm0
                · rw [abs_of_nonneg hm0] at hle hgt; linarith [(abs_lt.1 hduv).2]
                · rw [abs_of_nonpos hm0] at hle hgt
                  have : |m.1 - u| < δ_u := abs_lt.2 ⟨by linarith [(abs_lt.1 hduv).1], by linarith [(abs_lt.1 hduv).2]⟩
                  linarith
            · have hvpos : 0 < v := lt_of_le_of_ne (not_lt.1 (fun h => hpos.not_lt (hsame_sign.1 h))) hv0.symm
              rw [abs_of_pos hpos, abs_of_pos hvpos]
              have h0m : δ_u ≤ |u| := by
                by_contra hlt; push_neg at hlt
                exact hball_u (by simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hlt) h0_mem
              rw [abs_of_pos hpos] at h0m
              constructor <;> intro hle
              · by_contra hgt; push_neg at hgt
                rcases le_total 0 m.1 with hm0 | hm0
                · rw [abs_of_nonneg hm0] at hle hgt
                  have : |m.1 - u| < δ_u := abs_lt.2 ⟨by linarith [(abs_lt.1 hduv).1], by linarith [(abs_lt.1 hduv).2]⟩
                  linarith
                · rw [abs_of_nonpos hm0] at hle hgt; linarith [(abs_lt.1 hduv).2]
              · by_contra hgt; push_neg at hgt
                rcases le_total 0 m.1 with hm0 | hm0
                · rw [abs_of_nonneg hm0] at hle hgt
                  have : |m.1 - u| < δ_u := abs_lt.2 ⟨by linarith [(abs_lt.1 hduv).1], by linarith [(abs_lt.1 hduv).2]⟩
                  linarith
                · rw [abs_of_nonpos hm0] at hle hgt; linarith [(abs_lt.1 hduv).1]
          simp [hiff]
        unfold Word.heights
        by_cases hlt : u < 0
        · simp only [if_pos hlt, if_pos (hsame_sign.2 hlt), hcum_eq .left]
        · simp only [if_neg hlt, if_neg (fun h => hlt (hsame_sign.1 h)), if_neg hu0, if_neg hv0, hcum_eq .right]
      obtain ⟨U, hUo, huU, hU_const⟩ := hU_exists
      have hne_x : u ≠ x := fun h => huI (h ▸ ⟨by linarith, by linarith⟩)
      rcases lt_or_gt_of_ne hne_x with hlt | hgt
      · refine ⟨U ∩ Iio (x - r), (hUo.inter isOpen_Iio).mem_nhds ⟨huU, ?_⟩, ?_⟩
        · by_contra hge
          have h1 : x - r ≤ u := not_lt.1 hge
          exact hu_out ⟨h1, hlt.le.trans (by linarith)⟩
        · intro v ⟨hvU, hvl⟩
          have hvnot : v ∉ Ioo (x - r) (x + r) := fun h => hvl.not_ge h.1.le
          have hvx : v < x := hvl.trans (by linarith)
          simp only [g_rem, hvnot, huI, ↓reduceIte, hvx, hlt, hU_const v hvU]
      · refine ⟨U ∩ Ioi (x + r), (hUo.inter isOpen_Ioi).mem_nhds ⟨huU, ?_⟩, ?_⟩
        · by_contra hle
          have h1 : u ≤ x + r := not_lt.1 hle
          exact hu_out ⟨(by linarith : x - r ≤ x).trans hgt.le, h1⟩
        · intro v ⟨hvU, hvr⟩
          have hvnot : v ∉ Ioo (x - r) (x + r) := fun h => hvr.not_ge h.2.le
          have hvx : ¬ v < x := not_lt.2 (by linarith)
          have hux : ¬ u < x := not_lt.2 hgt.le
          simp only [g_rem, hvnot, huI, ↓reduceIte, hvx, hux, hU_const v hvU]
  obtain ⟨u_rem, hu_rem_ext, _⟩ := PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hpc_S
  -- Compare `u_rem` with `fun z => w.mean k z - (stepHarmonic k x z + c)` on the enlarged finite set `S ∪ w.marks ∪ {x}`!
  let S_big : Set ℝ := S ∪ w.marks ∪ {x}
  have hSbig_fin : S_big.Finite := (hS_fin.union (N7_1H.finite_marks w)).union (Set.finite_singleton x)
  have hpc_big : PiecewiseConstant g_rem S_big :=
    ⟨hSbig_fin, fun u hu => hpc_S.2 u (fun h => hu (Or.inl (Or.inl h)))⟩
  have hstep := isBoundedHarmonicExtension_stepHarmonic k x
  have hmean := N4_1.mean_spec' k w
  have hdiff_ext : IsBoundedHarmonicExtension g_rem S_big (fun z => w.mean k z - (stepHarmonic k x z + c)) := by
    refine ⟨hmean.1.sub (hstep.1.add (InnerProductSpace.harmonicOnNhd_const c)), ?_, fun u hu => ?_⟩
    · obtain ⟨C1, hC1⟩ := hmean.2.1
      obtain ⟨C2, hC2⟩ := hstep.2.1
      refine ⟨C1 + C2 + |c|, fun z hz => ?_⟩
      calc |w.mean k z - (stepHarmonic k x z + c)| ≤ |w.mean k z| + |stepHarmonic k x z + c| := abs_sub _ _
        _ ≤ C1 + (|stepHarmonic k x z| + |c|) := add_le_add (hC1 z hz) (abs_add_le _ _)
        _ ≤ C1 + (C2 + |c|) := add_le_add_left (add_le_add_right (hC2 z hz) _) _
        _ = C1 + C2 + |c| := by ring
    · have hum : u ∉ w.marks := fun h => hu (Or.inl (Or.inr h))
      have hux : u ∉ ({x} : Set ℝ) := fun h => hu (Or.inr h)
      have hlim := (hmean.2.2 u hum).sub ((hstep.2.2 u hux).add tendsto_const_nhds)
      have hval : w.heights k u - ((if u < x then -lam k else lam k) + c) = g_rem u := by
        dsimp only [g_rem]
        split_ifs with huI
        · rw [hfree u huI (by simpa using hux), sub_self]
        · rfl
      rwa [hval] at hlim
  have hu_rem_big : IsBoundedHarmonicExtension g_rem S_big u_rem :=
    ⟨hu_rem_ext.1, hu_rem_ext.2.1, fun u hu => hu_rem_ext.2.2 u (fun h => hu (Or.inl (Or.inl h)))⟩
  obtain ⟨_, _, huniq⟩ := PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hpc_big
  have heq_H : ∀ z ∈ H, w.mean k z - (stepHarmonic k x z + c) = u_rem z := fun z hz =>
    (huniq _ hdiff_ext z hz).trans (huniq _ hu_rem_big z hz).symm
  have ht_notS : t ∉ S := by
    rintro (⟨_, hnot⟩ | (rfl | rfl))
    · exact hnot ht
    · exact lt_irrefl _ ht.1
    · exact lt_irrefl _ ht.2
  have hlim_u := hu_rem_ext.2.2 t ht_notS
  have hg_t : g_rem t = 0 := if_pos ht
  rw [hg_t] at hlim_u
  exact hlim_u.congr' (eventually_mem_nhdsWithin.mono fun z hz => (heq_H z hz).symm)

/-- **Combined single-tip exposed-bank matching** (including at `t = x`!):
given `w_tip` free at `0`, `w_gate` free at `x` with shift `c_gate`, and a real-boundary-conformal
transition `τ` with `τ x = 0`, we have
`Tendsto (fun z => (w_tip.mean k (τ z) + c_gate) - w_gate.mean k z) (𝓝[H] (t : ℂ)) (𝓝 0)`
for EVERY `t ∈ Ioo (x - δ') (x + δ')`! -/
theorem tendsto_singleTip_mean_matched {k x c_gate r_tip r_gate δ : ℝ}
    (hr_tip : 0 < r_tip) (hr_gate : 0 < r_gate) (hδ : 0 < δ)
    {w_tip w_gate : Word}
    (hfree_tip : ∀ u ∈ Ioo (-r_tip) r_tip, u ≠ 0 →
      w_tip.heights k u = if u < 0 then -lam k else lam k)
    (hfree_gate : ∀ u ∈ Ioo (x - r_gate) (x + r_gate), u ≠ x →
      w_gate.heights k u = (if u < x then -lam k else lam k) + c_gate)
    {τ : ℂ → ℂ} (hτ : R16.IsRealBoundaryConformal τ x δ) (hτx : τ (x : ℂ) = 0)
    {t : ℝ} (ht : t ∈ Ioo (x - min δ r_gate) (x + min δ r_gate))
    (hτt_in : (τ (t : ℂ)).re ∈ Ioo (-r_tip) r_tip) :
    Tendsto (fun z => (w_tip.mean k (τ z) + c_gate) - w_gate.mean k z) (𝓝[H] (t : ℂ)) (𝓝 0) := by
  have ht_δ : t ∈ Ioo (x - δ) (x + δ) :=
    ⟨by linarith [ht.1, min_le_left δ r_gate], by linarith [ht.2, min_le_left δ r_gate]⟩
  have ht_gate : t ∈ Ioo (x - r_gate) (x + r_gate) :=
    ⟨by linarith [ht.1, min_le_right δ r_gate], by linarith [ht.2, min_le_right δ r_gate]⟩
  have ht_ball : (t : ℂ) ∈ Metric.ball (x : ℂ) δ := by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [ht_δ.1, ht_δ.2]
  have hτt_im : (τ (t : ℂ)).im = 0 := hτ.2.2.1 (t : ℂ) ht_ball (by simp)
  have hτt_real : τ (t : ℂ) = ((τ (t : ℂ)).re : ℂ) := Complex.ext rfl (by simp [hτt_im])
  have hτ_tend : Tendsto τ (𝓝[H] (t : ℂ)) (𝓝[H] ((τ (t : ℂ)).re : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← hτt_real]
      have hS := (hτ.differentiableOn_schwarzReflect.continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds ht_ball)).tendsto.mono_left nhdsWithin_le_nhds
      have hSt : schwarzReflect τ (t : ℂ) = τ (t : ℂ) := by simp [schwarzReflect]
      rw [hSt] at hS
      refine hS.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht_ball), self_mem_nhdsWithin]
        with z hzb hzH
      simp [schwarzReflect, le_of_lt hzH]
    · filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht_ball), self_mem_nhdsWithin]
        with z hzb hzH
      exact hτ.2.2.2.1 ⟨hzH, hzb⟩
  have hrem_tip := (tendsto_wordMean_sub_stepHarmonic_zero (x := 0) (c := 0) hr_tip
    (fun u hu hu0 => by simpa [sub_zero, add_zero] using hfree_tip u (by simpa using hu) hu0)
    (by simpa [sub_zero, add_zero] using hτt_in)).comp hτ_tend
  have hrem_gate := tendsto_wordMean_sub_stepHarmonic_zero hr_gate hfree_gate ht_gate
  have harg := tendsto_arg_sub_arg_of_realBoundaryConformal hδ hτ hτx ht_δ
  have hstep_diff : Tendsto (fun z => stepHarmonic k 0 (τ z) - stepHarmonic k x z) (𝓝[H] (t : ℂ)) (𝓝 0) := by
    have hmul := (tendsto_const_nhds (x := -2 * lam k / Real.pi)).mul harg
    rw [mul_zero] at hmul
    refine hmul.congr fun z => ?_
    unfold stepHarmonic
    simp only [Complex.ofReal_zero, sub_zero]
    ring
  have hcomb := (hrem_tip.add hstep_diff).sub hrem_gate
  rw [add_zero, sub_zero] at hcomb
  refine hcomb.congr fun z => ?_
  simp only [Function.comp_apply, add_zero]
  ring

end IGBlueprint.Lib.N27_4
