import IGBlueprint.Lib.ChartGen
import IGBlueprint.Lib.ChartPath

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

/-! # The Lyapunov observable of the `q = 2`, `ρ = 0` gap

For the gap `X = a + √2 b` (the finite-variation part `a`, the Brownian motion `b`) and a time
coordinate `τ`, the observable `Φ = -log sin(X/2) - K τ` has Itô generator
`-(1/2) cot(X/2) a' - K τ' + 1/(4 sin²(X/2))`. With the gap drift `a' = cot(X/2) - 2μ`, `τ' = 1` and
`K = μ² + 1/4` it is `-(cot(X/2) - 2μ)²/4 ≤ 0`. -/

namespace IGBlueprint.Lib.NmGen

open InteractingSLE IGBlueprint.Lib.ChartGen

/-- The Lyapunov observable on `((a, τ), b)`. -/
def nmΦ (K : ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ :=
  -Real.log (Real.sin ((p.1.1 + Real.sqrt 2 * p.2) / 2)) - K * p.1.2

/-- Where the gap is inside `(0, 2π)` modulo `4π`. -/
def nmRegion : Set ((ℝ × ℝ) × ℝ) := {p | 0 < Real.sin ((p.1.1 + Real.sqrt 2 * p.2) / 2)}

theorem isOpen_nmRegion : IsOpen nmRegion :=
  isOpen_lt continuous_const (Real.continuous_sin.comp (by fun_prop))

theorem contDiffAt_nmΦ (K : ℝ) {n : WithTop ℕ∞} {p : (ℝ × ℝ) × ℝ} (hp : p ∈ nmRegion) :
    ContDiffAt ℝ n (nmΦ K) p := by
  have hY : ContDiffAt ℝ n (fun p : (ℝ × ℝ) × ℝ => (p.1.1 + Real.sqrt 2 * p.2) / 2) p := by
    fun_prop
  have hs := Real.contDiff_sin.contDiffAt.comp p hY
  have hl := (Real.contDiffAt_log.2 (ne_of_gt hp)).comp p hs
  have hτ : ContDiffAt ℝ n (fun p : (ℝ × ℝ) × ℝ => p.1.2) p := by fun_prop
  exact hl.neg.sub (contDiffAt_const.mul hτ)

theorem contDiffOn_nmΦ (K : ℝ) {n : WithTop ℕ∞} : ContDiffOn ℝ n (nmΦ K) nmRegion :=
  fun _ hp => (contDiffAt_nmΦ K hp).contDiffWithinAt

theorem hasDerivAt_log_sin_half {v : ℝ} (hs : 0 < Real.sin (v / 2)) :
    HasDerivAt (fun v => -Real.log (Real.sin (v / 2))) (-(Real.cot (v / 2) / 2)) v := by
  have h2 : HasDerivAt (fun v : ℝ => v / 2) (1 / 2) v := (hasDerivAt_id v).div_const 2
  have hsn := (Real.hasDerivAt_sin (v / 2)).comp v h2
  have hl := (hsn.log (ne_of_gt hs)).neg
  refine hl.congr_deriv ?_
  rw [Real.cot_eq_cos_div_sin]
  simp only [Function.comp_apply]
  field_simp

/-- **The generator of the Lyapunov observable.** -/
theorem itoGen_nmΦ (K : ℝ) {a τ b : ℝ} (hs : 0 < Real.sin ((a + Real.sqrt 2 * b) / 2))
    (va vτ : ℝ) :
    Ito.itoGen (nmΦ K) ((a, τ), b) (va, vτ) =
      -(Real.cot ((a + Real.sqrt 2 * b) / 2) / 2) * va - K * vτ +
        1 / (4 * Real.sin ((a + Real.sqrt 2 * b) / 2) ^ 2) := by
  have hp : (((a, τ), b) : (ℝ × ℝ) × ℝ) ∈ nmRegion := hs
  have hH2 : ContDiffAt ℝ 2 (nmΦ K) ((a, τ), b) := contDiffAt_nmΦ K hp
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  -- the first partial along the state
  have hfst : Ito.partialFst (nmΦ K) ((a, τ), b) (va, vτ) =
      -(Real.cot ((a + Real.sqrt 2 * b) / 2) / 2) * va - K * vτ := by
    refine Ito.partialFst_eq_of_hasDerivAt (hH2.differentiableAt (by norm_num)) ?_
    have hg : HasDerivAt (fun t : ℝ => a + t * va + Real.sqrt 2 * b) va 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const va).const_add a).add_const (Real.sqrt 2 * b)
      simpa using this
    have hl : HasDerivAt (fun t : ℝ => -Real.log (Real.sin ((a + t * va + Real.sqrt 2 * b) / 2)))
        (-(Real.cot ((a + Real.sqrt 2 * b) / 2) / 2) * va) 0 :=
      (hasDerivAt_log_sin_half (v := a + Real.sqrt 2 * b) hs).comp_of_eq 0 hg (by ring)
    have hτ' : HasDerivAt (fun t : ℝ => τ + t * vτ) vτ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const vτ).const_add τ
    have h := hl.sub (hτ'.const_mul K)
    have e : (fun t : ℝ => nmΦ K ((((a, τ), b) : (ℝ × ℝ) × ℝ).1 + t • (va, vτ),
        (((a, τ), b) : (ℝ × ℝ) × ℝ).2)) =
        fun t => -Real.log (Real.sin ((a + t * va + Real.sqrt 2 * b) / 2)) - K * (τ + t * vτ) := by
      funext t
      simp only [nmΦ, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    rw [e]
    exact h
  -- the partial in `b` near `b`
  have hsnd : ∀ᶠ y in 𝓝 b, Ito.partialSnd (nmΦ K) ((a, τ), y) =
      -(Real.sqrt 2 * Real.cot ((a + Real.sqrt 2 * y) / 2) / 2) := by
    have hopen : ∀ᶠ y in 𝓝 b, 0 < Real.sin ((a + Real.sqrt 2 * y) / 2) :=
      (isOpen_lt continuous_const (Real.continuous_sin.comp (by fun_prop))).mem_nhds hs
    filter_upwards [hopen] with y hy
    have hpy : (((a, τ), y) : (ℝ × ℝ) × ℝ) ∈ nmRegion := hy
    refine Ito.partialSnd_eq_of_hasDerivAt
      ((contDiffAt_nmΦ K (n := 1) hpy).differentiableAt (by norm_num)) ?_
    have hg : HasDerivAt (fun y' : ℝ => a + Real.sqrt 2 * y') (Real.sqrt 2 * 1) y :=
      ((hasDerivAt_id y).const_mul (Real.sqrt 2)).const_add a
    have hl := (hasDerivAt_log_sin_half hy).comp y hg
    have h := hl.sub_const (K * τ)
    refine h.congr_deriv ?_
    ring
  -- the second partial in `b`
  have hss : Ito.partialSndSnd (nmΦ K) ((a, τ), b) =
      1 / (2 * Real.sin ((a + Real.sqrt 2 * b) / 2) ^ 2) := by
    refine Ito.partialSndSnd_eq_of_hasDerivAt hH2 hsnd ?_
    have hg : HasDerivAt (fun y : ℝ => a + Real.sqrt 2 * y) (Real.sqrt 2 * 1) b :=
      ((hasDerivAt_id b).const_mul (Real.sqrt 2)).const_add a
    have hc := (hasDerivAt_cot_half (ne_of_gt hs)).comp b hg
    have h := (hc.const_mul (Real.sqrt 2)).div_const 2 |>.neg
    refine h.congr_deriv ?_
    have hs0 := ne_of_gt hs
    calc _ = (Real.sqrt 2 * Real.sqrt 2) / (4 * Real.sin ((a + Real.sqrt 2 * b) / 2) ^ 2) := by
          field_simp; ring
      _ = _ := by rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; field_simp; ring
  rw [Ito.itoGen, hfst, hss]
  ring

/-- **The Lyapunov observable is a supersolution along the gap drift.** -/
theorem itoGen_nmΦ_le (μ : ℝ) {a τ b : ℝ} (hs : 0 < Real.sin ((a + Real.sqrt 2 * b) / 2)) :
    Ito.itoGen (nmΦ (μ ^ 2 + 1 / 4)) ((a, τ), b)
      (Real.cot ((a + Real.sqrt 2 * b) / 2) - 2 * μ, 1) ≤ 0 := by
  rw [itoGen_nmΦ _ hs]
  have hc := ChartPath.cot_sq_add_one (ne_of_gt hs)
  set c := Real.cot ((a + Real.sqrt 2 * b) / 2)
  set s := Real.sin ((a + Real.sqrt 2 * b) / 2)
  have hs2 : 0 < s ^ 2 := by positivity
  have e : 1 / (4 * s ^ 2) = (c ^ 2 + 1) / 4 := by
    rw [hc]; field_simp
  rw [e]
  nlinarith [sq_nonneg (c - 2 * μ)]

end IGBlueprint.Lib.NmGen
