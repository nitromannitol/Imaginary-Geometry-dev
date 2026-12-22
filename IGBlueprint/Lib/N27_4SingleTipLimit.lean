import IGBlueprint.S27OrderData
import IGBlueprint.Lib.N7_1Heights
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N15_1Markov
import IGBlueprint.Lib.N5_4ReferenceHeights
import IGBlueprint.Lib.N6_4InteriorPiece
import IGBlueprint.Lib.N26_2R
import InteractingSLE.Foundations.Harmonic.StepData
import InteractingSLE.Impl.ForceBoundaryData
import InteractingSLE.Spec.Supplement.HullDetGenMean
import InteractingSLE.Spec.Supplement.R6RefPhase
import QuantumZipper.Proofs.Zipper.FieldLawlerSubExcGeo

/-!
# Node 27.4: boundary limit at the tip of a single slit

Let `τ` be conformal near a real point `x`, with real boundary values and `τ x = 0`.

* `exists_free_collar_reword`: after a cut at an interior tip, the restarted word has the heights
  `-lam k` and `lam k` on the two sides of `0`, on a short interval.
* `tendsto_arg_sub_arg_of_realBoundaryConformal`: `arg (τ z) - arg (z - x) → 0` at every real point
  near `x`, including `x`.
* `tendsto_zero_of_finite_exception`: a bounded harmonic function on `H` that tends to `0` at all but
  finitely many points of a real open set tends to `0` at every point of it (node 26.2).
* `tendsto_wordMean_sub_stepHarmonic_zero`: a word mean with one jump near `x` differs from the
  one-step function by a function that tends to `0` near `x`.
* `tendsto_singleTip_mean_matched`: the two word means match across `τ` near `x`, including at `x`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper.CA

/-! ### Heights after a cut at an interior tip -/

theorem exists_free_collar_reword {k : ℝ} {w : Word} {a : Stage} {B : ℝ≥0 → ℝ}
    (hg : a.generated)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun j => a.toDrive.right w j) B a.life)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (hH : a.η t ∈ QuantumZipper.H) :
    ∃ r > 0, ∀ u ∈ Ioo (-r) r, u ≠ 0 →
      (a.reword w t).heights k u = if u < 0 then -lam k else lam k := by
  obtain ⟨r, hr, h⟩ := N5_4.unforced_heights_near_zero (N15_1M.ready_reword_of_path hp ht).1
    (fun e => N6_4.interior_cum_zero hg hp ht hH e) k
  exact ⟨r, hr, fun u hu hu0 => (h u hu hu0).2⟩

/-! ### Arguments near the real line -/

theorem im_sub_ofReal_pos {z : ℂ} {x : ℝ} (hz : z ∈ QuantumZipper.H) : 0 < (z - (x : ℂ)).im := by
  have h : 0 < z.im := hz
  simpa using h

theorem tendsto_sub_ofReal (x t : ℝ) :
    Tendsto (fun z : ℂ => z - (x : ℂ)) (𝓝[H] (t : ℂ)) (𝓝 ((t : ℂ) - (x : ℂ))) := by
  have hc : Continuous fun z : ℂ => z - (x : ℂ) := by fun_prop
  exact (hc.tendsto (t : ℂ)).mono_left nhdsWithin_le_nhds

/-- Arguments of points of the upper half-plane converging to a negative real number tend to `π`. -/
theorem tendsto_arg_pi {l : Filter ℂ} {f : ℂ → ℂ} {c : ℂ} (hre : c.re < 0) (him : c.im = 0)
    (hf : Tendsto f l (𝓝 c)) (hpos : ∀ᶠ z in l, 0 < (f z).im) :
    Tendsto (fun z => Complex.arg (f z)) l (𝓝 Real.pi) := by
  have h : Tendsto f l (𝓝[{z : ℂ | 0 ≤ z.im}] c) :=
    tendsto_nhdsWithin_iff.2 ⟨hf, hpos.mono fun z hz => hz.le⟩
  exact (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre him).comp h

/-- Arguments of points converging to a positive real number tend to `0`. -/
theorem tendsto_arg_zero {l : Filter ℂ} {f : ℂ → ℂ} {c : ℂ} (hre : 0 < c.re) (him : c.im = 0)
    (hf : Tendsto f l (𝓝 c)) : Tendsto (fun z => Complex.arg (f z)) l (𝓝 0) := by
  have h := (Complex.continuousAt_arg (x := c) (Or.inl hre)).tendsto.comp hf
  rw [Complex.arg_eq_zero_iff.2 ⟨hre.le, him⟩] at h
  exact h

/-- `arg (τ z) - arg (z - x)` tends to `0` at every real point of the disc, including `x`. -/
theorem tendsto_arg_sub_arg_of_realBoundaryConformal {τ : ℂ → ℂ} {x δ : ℝ} (hδ : 0 < δ)
    (hτ : R16.IsRealBoundaryConformal τ x δ) (hτx : τ (x : ℂ) = 0)
    {t : ℝ} (ht : t ∈ Ioo (x - δ) (x + δ)) :
    Tendsto (fun z => Complex.arg (τ z) - Complex.arg (z - (x : ℂ))) (𝓝[H] (t : ℂ)) (𝓝 0) := by
  let S := schwarzReflect τ
  have hS_diff : DifferentiableOn ℂ S (Metric.ball (x : ℂ) δ) := hτ.differentiableOn_schwarzReflect
  have hS_eq : ∀ z : ℂ, 0 ≤ z.im → S z = τ z := fun z hz => by
    simp only [S, schwarzReflect, hz, ↓reduceIte]
  have hball : ∀ y ∈ Ioo (x - δ) (x + δ), (y : ℂ) ∈ Metric.ball (x : ℂ) δ := fun y hy => by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  have hd : ∀ y ∈ Ioo (x - δ) (x + δ), HasDerivAt S (deriv S (y : ℂ)) (y : ℂ) := fun y hy =>
    (hS_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hball y hy))).hasDerivAt
  have hpos : ∀ y ∈ Ioo (x - δ) (x + δ), 0 < (deriv S (y : ℂ)).re ∧ (deriv S (y : ℂ)).im = 0 :=
    fun y hy => (hτ.deriv_schwarzReflect_pos (hball y hy)).symm
  have hdR : ∀ y ∈ Ioo (x - δ) (x + δ),
      HasDerivAt (fun r : ℝ => (S (r : ℂ)).re) (deriv S (y : ℂ)).re y := fun y hy =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hd y hy).comp_ofReal
  have hS_mono : StrictMonoOn (fun y : ℝ => (S (y : ℂ)).re) (Ioo (x - δ) (x + δ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun y hy => (hdR y hy).continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Ioo] at hy
    rw [(hdR y hy).deriv]
    exact (hpos y hy).1
  have hxI : x ∈ Ioo (x - δ) (x + δ) := ⟨by linarith, by linarith⟩
  have hSx : S (x : ℂ) = 0 := (hS_eq _ (by simp)).trans hτx
  have hS_im : (S (t : ℂ)).im = 0 := (hτ.im_schwarzReflect (hball t ht)).2.1 (by simp)
  have hnear : ∀ᶠ z in 𝓝[H] (t : ℂ), 0 < z.im ∧ z ∈ Metric.ball (x : ℂ) δ := by
    filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (hball t ht)),
      self_mem_nhdsWithin] with z hzb hzH
    exact ⟨hzH, hzb⟩
  have hτpos : ∀ᶠ z in 𝓝[H] (t : ℂ), 0 < (τ z).im :=
    hnear.mono fun z hz => hτ.2.2.2.1 ⟨hz.1, hz.2⟩
  have hsub : ∀ᶠ z in 𝓝[H] (t : ℂ), 0 < (z - (x : ℂ)).im :=
    hnear.mono fun z hz => im_sub_ofReal_pos hz.1
  have hlim : Tendsto τ (𝓝[H] (t : ℂ)) (𝓝 (S (t : ℂ))) := by
    have h1 : Tendsto S (𝓝[H] (t : ℂ)) (𝓝 (S (t : ℂ))) :=
      (hd t ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact h1.congr' (hnear.mono fun z hz => hS_eq z hz.1.le)
  rcases lt_trichotomy t x with hlt | heq | hgt
  · have hneg : (S (t : ℂ)).re < 0 := by
      have h1 : (S (t : ℂ)).re < (S (x : ℂ)).re := hS_mono ht hxI hlt
      rwa [hSx, Complex.zero_re] at h1
    have h := (tendsto_arg_pi hneg hS_im hlim hτpos).sub
      (tendsto_arg_pi (c := (t : ℂ) - (x : ℂ)) (by simpa using hlt) (by simp)
        (tendsto_sub_ofReal x t) hsub)
    rw [sub_self] at h
    exact h
  · obtain rfl : x = t := heq.symm
    have hslope : Tendsto (fun z => S z / (z - (x : ℂ))) (𝓝[≠] (x : ℂ)) (𝓝 (deriv S (x : ℂ))) := by
      refine (hasDerivAt_iff_tendsto_slope.1 (hd x hxI)).congr fun z => ?_
      rw [slope_def_field, hSx, sub_zero]
    have hle : 𝓝[H] (x : ℂ) ≤ 𝓝[≠] (x : ℂ) := nhdsWithin_mono _ fun z hz heq => by
      have h0 : 0 < z.im := hz
      have h1 : z = (x : ℂ) := heq
      rw [h1, Complex.ofReal_im] at h0
      exact lt_irrefl 0 h0
    have hquot : Tendsto (fun z => τ z / (z - (x : ℂ))) (𝓝[H] (x : ℂ)) (𝓝 (deriv S (x : ℂ))) :=
      (hslope.mono_left hle).congr' (hnear.mono fun z hz => by
        show S z / (z - (x : ℂ)) = τ z / (z - (x : ℂ))
        rw [hS_eq z hz.1.le])
    refine (tendsto_arg_zero (hpos x hxI).1 (hpos x hxI).2 hquot).congr' ?_
    filter_upwards [hτpos, hsub] with z h1 h2
    have a1 : Complex.arg (τ z) ∈ Ioo 0 Real.pi := InteractingSLE.arg_mem_Ioo_of_mem_H h1
    have a2 : Complex.arg (z - (x : ℂ)) ∈ Ioo 0 Real.pi := InteractingSLE.arg_mem_Ioo_of_mem_H h2
    have hmem : Complex.arg (τ z) - Complex.arg (z - (x : ℂ)) ∈ Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩
    have n1 : τ z ≠ 0 := fun h => by rw [h, Complex.zero_im] at h1; exact lt_irrefl 0 h1
    have n2 : z - (x : ℂ) ≠ 0 := fun h => by rw [h, Complex.zero_im] at h2; exact lt_irrefl 0 h2
    have h3 : (Complex.arg (τ z / (z - (x : ℂ))) : Real.Angle) =
        ((Complex.arg (τ z) - Complex.arg (z - (x : ℂ)) : ℝ) : Real.Angle) := by
      rw [div_eq_mul_inv, Complex.arg_mul_coe_angle n1 (inv_ne_zero n2), Complex.arg_inv_coe_angle,
        Real.Angle.coe_sub]
      exact (sub_eq_add_neg _ _).symm
    have h4 := congrArg Real.Angle.toReal h3
    rwa [Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.2 (Complex.arg_mem_Ioc _),
      Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.2 hmem] at h4
  · have hp : 0 < (S (t : ℂ)).re := by
      have h1 : (S (x : ℂ)).re < (S (t : ℂ)).re := hS_mono hxI ht hgt
      rwa [hSx, Complex.zero_re] at h1
    have h := (tendsto_arg_zero hp hS_im hlim).sub
      (tendsto_arg_zero (c := (t : ℂ) - (x : ℂ)) (by simpa using hgt) (by simp)
        (tendsto_sub_ofReal x t))
    rw [sub_self] at h
    exact h

/-! ### The one-step harmonic function -/

/-- The bounded harmonic function on `H` with boundary values `-lam k` left of `x` and `lam k`
right of `x`. -/
def stepHarmonic (k x : ℝ) (z : ℂ) : ℝ :=
  lam k * (1 - 2 * Complex.arg (z - (x : ℂ)) / Real.pi)

theorem isBoundedHarmonicExtension_stepHarmonic (k x : ℝ) :
    IsBoundedHarmonicExtension (fun u => if u < x then -lam k else lam k) {x} (stepHarmonic k x) := by
  refine ⟨?_, ⟨|lam k|, fun z hz => ?_⟩, fun u hu => ?_⟩
  · have hfun : stepHarmonic k x =
        fun w => lam k + (-2 * lam k / Real.pi) * Complex.arg (w - (x : ℂ)) := by
      funext w; unfold stepHarmonic; ring
    rw [hfun]
    have h := (InnerProductSpace.harmonicOnNhd_const (s := QuantumZipper.H) (lam k)).add
      (InteractingSLE.Impl.harmonicOnNhd_const_mul (-2 * lam k / Real.pi)
        (InteractingSLE.Supp8.HullDetGen.harmonicOnNhd_arg_sub x))
    exact h
  · have ha : Complex.arg (z - (x : ℂ)) ∈ Ioo 0 Real.pi :=
      InteractingSLE.arg_mem_Ioo_of_mem_H (im_sub_ofReal_pos hz)
    have d0 : 0 ≤ Complex.arg (z - (x : ℂ)) / Real.pi := div_nonneg ha.1.le Real.pi_pos.le
    have d1 : Complex.arg (z - (x : ℂ)) / Real.pi ≤ 1 := (div_le_one Real.pi_pos).2 ha.2.le
    have h1 : |1 - 2 * Complex.arg (z - (x : ℂ)) / Real.pi| ≤ 1 := by
      rw [mul_div_assoc, abs_le]
      constructor <;> linarith
    unfold stepHarmonic
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  · have hux : u ≠ x := fun h => hu h
    have key : ∀ θ : ℝ, Tendsto (fun z : ℂ => Complex.arg (z - (x : ℂ))) (𝓝[H] (u : ℂ)) (𝓝 θ) →
        Tendsto (stepHarmonic k x) (𝓝[H] (u : ℂ)) (𝓝 (lam k * (1 - 2 * θ / Real.pi))) := fun θ h =>
      tendsto_const_nhds.mul (tendsto_const_nhds.sub ((tendsto_const_nhds.mul h).div_const _))
    show Tendsto (stepHarmonic k x) (𝓝[H] (u : ℂ)) (𝓝 (if u < x then -lam k else lam k))
    rcases lt_or_gt_of_ne hux with hlt | hgt
    · have h := key Real.pi (tendsto_arg_pi (c := (u : ℂ) - (x : ℂ)) (by simpa using hlt) (by simp)
        (tendsto_sub_ofReal x u) (eventually_mem_nhdsWithin.mono fun z hz => im_sub_ofReal_pos hz))
      have hval : lam k * (1 - 2 * Real.pi / Real.pi) = -lam k := by
        rw [mul_div_cancel_right₀ _ Real.pi_pos.ne']; ring
      rw [hval] at h
      rw [if_pos hlt]
      exact h
    · have h := key 0 (tendsto_arg_zero (c := (u : ℂ) - (x : ℂ)) (by simpa using hgt) (by simp)
        (tendsto_sub_ofReal x u))
      have hval : lam k * (1 - 2 * 0 / Real.pi) = lam k := by simp
      rw [hval] at h
      rw [if_neg (not_lt.2 hgt.le)]
      exact h

/-! ### Removing finitely many exceptional boundary points -/

/-- A bounded harmonic function on `H` with limit `0` at all but finitely many points of a real open
set has limit `0` at every point of that set. -/
theorem tendsto_zero_of_finite_exception {D : ℂ → ℝ}
    (hD : InnerProductSpace.HarmonicOnNhd D QuantumZipper.H) {C : ℝ}
    (hC : ∀ z ∈ QuantumZipper.H, |D z| ≤ C) {S : Set ℝ} (hS : S.Finite) {I : Set ℝ} (hI : IsOpen I)
    (h0 : ∀ u ∈ I, u ∉ S → Tendsto D (𝓝[H] (u : ℂ)) (𝓝 0)) {t : ℝ} (ht : t ∈ I) :
    Tendsto D (𝓝[H] (t : ℂ)) (𝓝 0) := by
  have hO : IsOpen (I ∩ (S \ {t})ᶜ) :=
    hI.inter (hS.subset fun _ h => h.1).isClosed.isOpen_compl
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hO t ⟨ht, fun h => h.2 rfl⟩
  let f : ℂ → ℝ := fun z => D (z + (t : ℂ))
  have hmem : ∀ z ∈ QuantumZipper.H, z + (t : ℂ) ∈ QuantumZipper.H := fun z hz => by
    have h : 0 < z.im := hz
    show 0 < (z + (t : ℂ)).im
    simpa using h
  have hc : Continuous fun z : ℂ => z + (t : ℂ) := by fun_prop
  have hshift : ∀ v : ℝ,
      Tendsto (fun z : ℂ => z + (t : ℂ)) (𝓝[H] (v : ℂ)) (𝓝[H] ((v + t : ℝ) : ℂ)) := fun v => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun z hz => hmem z hz⟩
    rw [Complex.ofReal_add]
    exact (hc.tendsto (v : ℂ)).mono_left nhdsWithin_le_nhds
  have hf : Harmonic (halfDisk r) f := fun z hz => by
    have ha : AnalyticAt ℂ (fun z : ℂ => z + (t : ℂ)) z := analyticAt_id.add analyticAt_const
    exact QuantumZipper.FieldLawler.fl_harmonicAt_comp ha (hD _ (hmem z hz.1))
  have hfb : N26_2.chartBound f r := fun u _ => ⟨|C| + 1, by positivity, fun z hz => by
    have h1 : |f z| ≤ C := hC _ (hmem z hz.1)
    have h2 : 0 ≤ max 0 (-Real.log z.im) := le_max_left _ _
    have h3 : 0 ≤ (|C| + 1) * max 0 (-Real.log z.im) := mul_nonneg (by positivity) h2
    rw [mul_add, mul_one]
    linarith [le_abs_self C]⟩
  have hoff : ∀ v ∈ Ioo (-r) r, v ≠ 0 → Tendsto f (𝓝[H] (v : ℂ)) (𝓝 0) := fun v hv hv0 => by
    have hb := hsub (show v + t ∈ Metric.ball t r by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_right, abs_lt]; exact hv)
    refine (h0 (v + t) hb.1 fun hvS => hb.2 ⟨hvS, fun h => hv0 ?_⟩).comp (hshift v)
    have h' : v + t = t := h
    linarith
  have hlim := (N26_2.removable_access r hr f hf hfb 0 ⟨neg_lt_zero.2 hr, hr⟩ hoff).1
  have hback : Tendsto (fun z : ℂ => z - (t : ℂ)) (𝓝[H] (t : ℂ)) (𝓝[H] ((0 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨?_, eventually_mem_nhdsWithin.mono fun z hz => im_sub_ofReal_pos hz⟩
    have h := tendsto_sub_ofReal t t
    rw [sub_self] at h
    rw [Complex.ofReal_zero]
    exact h
  refine (hlim.comp hback).congr fun z => ?_
  show D (z - (t : ℂ) + (t : ℂ)) = D z
  rw [sub_add_cancel]

/-- If the heights of `w` near `x` are `-lam k + c` left of `x` and `lam k + c` right of `x`, then
its mean differs from the one-step function plus `c` by a function tending to `0` near `x`. -/
theorem tendsto_wordMean_sub_stepHarmonic_zero {k x c r : ℝ} (_hr : 0 < r) {w : Word}
    (hfree : ∀ u ∈ Ioo (x - r) (x + r), u ≠ x →
      w.heights k u = (if u < x then -lam k else lam k) + c)
    {t : ℝ} (ht : t ∈ Ioo (x - r) (x + r)) :
    Tendsto (fun z => w.mean k z - (stepHarmonic k x z + c)) (𝓝[H] (t : ℂ)) (𝓝 0) := by
  have hmean := N4_1.mean_spec' k w
  have hstep := isBoundedHarmonicExtension_stepHarmonic k x
  obtain ⟨C1, hC1⟩ := hmean.2.1
  obtain ⟨C2, hC2⟩ := hstep.2.1
  have hH : InnerProductSpace.HarmonicOnNhd (fun z => w.mean k z - (stepHarmonic k x z + c))
      QuantumZipper.H := by
    have h := hmean.1.sub (hstep.1.add (InnerProductSpace.harmonicOnNhd_const c))
    exact h
  refine tendsto_zero_of_finite_exception hH (C := C1 + (C2 + |c|)) (fun z hz => ?_)
    ((N7_1H.finite_marks w).union (Set.finite_singleton x)) isOpen_Ioo (fun u hu hns => ?_) ht
  · have a1 := abs_le.1 (hC1 z hz)
    have a2 := abs_le.1 (hC2 z hz)
    have a3 := abs_le.1 (le_refl |c|)
    exact abs_le.2 ⟨by linarith [a1.1, a2.2, a3.2], by linarith [a1.2, a2.1, a3.1]⟩
  · have hum : u ∉ w.marks := fun h => hns (Or.inl h)
    have hux : u ≠ x := fun h => hns (Or.inr h)
    have hlim : Tendsto (fun z => w.mean k z - (stepHarmonic k x z + c)) (𝓝[H] (u : ℂ))
        (𝓝 (w.heights k u - ((if u < x then -lam k else lam k) + c))) :=
      (hmean.2.2 u hum).sub ((hstep.2.2 u fun h => hux h).add tendsto_const_nhds)
    rwa [hfree u hu hux, sub_self] at hlim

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
      have hS : Tendsto (schwarzReflect τ) (𝓝[H] (t : ℂ)) (𝓝 (schwarzReflect τ (t : ℂ))) :=
        (hτ.differentiableOn_schwarzReflect.continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds ht_ball)).tendsto.mono_left nhdsWithin_le_nhds
      have hSt : schwarzReflect τ (t : ℂ) = τ (t : ℂ) := by simp [schwarzReflect]
      rw [hSt] at hS
      refine hS.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht_ball), self_mem_nhdsWithin]
        with z hzb hzH
      have h0 : 0 ≤ z.im := (show 0 < z.im from hzH).le
      simp [schwarzReflect, h0]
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
