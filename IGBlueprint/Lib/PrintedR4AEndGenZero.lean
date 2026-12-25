import IGBlueprint.Lib.PrintedR4AEndGen

/-!
# The generator of the angle exponential

The exponential of `PrintedR4AEndGen` is annihilated by the generator along the drive equation.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open InteractingSLE.Ito

namespace IGBlueprint.PrintedIV.EndGen

variable {ι : Type*} [Fintype ι]

/-! ### The generator -/

theorem hasDerivAt_arg_line {w v : ℂ} {r : ℝ} (h : w + r • v ∈ Complex.slitPlane) :
    HasDerivAt (fun r : ℝ => (w + r • v).arg) (v / (w + r • v)).im r := by
  have h1 : HasDerivAt (fun r : ℝ => w + r • v) v r := by
    simpa using ((hasDerivAt_id r).smul_const v).const_add w
  have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (h1.clog_real h)
  have e : (fun r : ℝ => (w + r • v).arg)
      = Complex.imCLM ∘ fun r : ℝ => Complex.log (w + r • v) := by
    funext r
    exact (Complex.log_im _).symm
  rw [e]
  exact h2

/-- The increment of the state along the drive equation. -/
def lamF (k α β c : ℝ) (ρ : ι → ℝ) (ξ : ℂ) (u : ι → ℝ) : St ι :=
  (2 / ξ + ((∑ i, ρ i / u i - 2 * Real.sqrt k * (β * (ξ⁻¹).im - α * (ξ⁻¹).re) : ℝ) : ℂ),
    fun i => 2 / ξ - 2 / (u i : ℂ),
    -(4 * c * (ξ⁻¹).re * (ξ⁻¹).im) + 4 * Real.sqrt k * β * (ξ⁻¹).im ^ 2,
    4 * (ξ⁻¹).im ^ 2)

/-- **The generator vanishes** along the drive equation, off the collisions. -/
theorem itoGen_eq_zero (a k α β c Φ₀ : ℝ) (ρ : ι → ℝ) (hk : 0 < k)
    (hc : 4 * c = 8 - 2 * k + 4 * α * Real.sqrt k) {F : St ι × ℝ → ℝ} (hF : ContDiff ℝ 3 F)
    {p : St ι × ℝ} (hev : F =ᶠ[𝓝 p] fun q => Real.exp (expo a k Φ₀ ρ q)) {ξ : ℂ} (hξ : xi k p = ξ)
    (hξ0 : 0 < ξ.im) {u : ι → ℝ} (hu : ∀ i, u i ≠ 0) (hG : ∀ i, p.1.2.1 i = ξ - (u i : ℂ)) :
    itoGen F p (lamF k α β c ρ ξ u) = 0 := by
  set v := lamF k α β c ρ ξ u with hv
  set X := (ξ⁻¹).re with hX
  set Y := (ξ⁻¹).im with hY
  set r2 := Real.sqrt k with hr2
  have hr20 : r2 ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  have hr22 : r2 ^ 2 = k := Real.sq_sqrt hk.le
  have hξne : ξ ≠ 0 := fun h => by simp [h] at hξ0
  have hξs : ξ ∈ Complex.slitPlane := Or.inr hξ0.ne'
  have hGim : ∀ i, (p.1.2.1 i).im = ξ.im := fun i => by simp [hG i]
  have hGne : ∀ i, p.1.2.1 i ≠ 0 := fun i h => by
    have := hGim i
    rw [h, Complex.zero_im] at this
    exact hξ0.ne this
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hF2 : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hline : ∀ (q e : St ι × ℝ) (r : ℝ), HasDerivAt (fun r : ℝ => q + r • e) e r := by
    intro q e r
    simpa using ((hasDerivAt_id r).smul_const e).const_add q
  -- the space direction
  have hfst : partialFst F p v = Real.exp (expo a k Φ₀ ρ p)
      * (a * (2 * (v.1 / ξ).im + ∑ i, ρ i * (v.2.1 i / p.1.2.1 i).im + v.2.2.1) / r2
        - a ^ 2 * v.2.2.2 / 2) := by
    set e : St ι × ℝ := (v, 0) with he
    have h1 : HasDerivAt (fun r : ℝ => F (p + r • e)) (partialFst F p v) 0 := by
      have h := (hFd (p + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hline p e 0)
      simp only [zero_smul, add_zero] at h
      exact h
    have eg : (fun r : ℝ => expo a k Φ₀ ρ (p + r • e)) = fun r : ℝ =>
        a * (2 * (ξ + r • v.1).arg + ∑ i, ρ i * (p.1.2.1 i + r • v.2.1 i).arg - Φ₀
          + (p.1.2.2.1 + r * v.2.2.1)) / r2 - a ^ 2 * (p.1.2.2.2 + r * v.2.2.2) / 2 := by
      funext r
      have e1 : xi k (p + r • e) = ξ + r • v.1 := by
        rw [← hξ]
        simp only [xi, he, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_zero,
          add_zero]
        ring
      simp only [expo, e1]
      rfl
    have h2 : HasDerivAt (fun r : ℝ => expo a k Φ₀ ρ (p + r • e))
        (a * (2 * (v.1 / ξ).im + ∑ i, ρ i * (v.2.1 i / p.1.2.1 i).im + v.2.2.1) / r2
          - a ^ 2 * v.2.2.2 / 2) 0 := by
      rw [eg]
      have hA : HasDerivAt (fun r : ℝ => (ξ + r • v.1).arg) (v.1 / ξ).im 0 := by
        have := hasDerivAt_arg_line (w := ξ) (v := v.1) (r := 0) (by simpa using hξs)
        simpa using this
      have hB : ∀ i, HasDerivAt (fun r : ℝ => (p.1.2.1 i + r • v.2.1 i).arg)
          (v.2.1 i / p.1.2.1 i).im 0 := by
        intro i
        have := hasDerivAt_arg_line (w := p.1.2.1 i) (v := v.2.1 i) (r := 0)
          (by simpa using Complex.mem_slitPlane_iff.2 (Or.inr (by rw [hGim i]; exact hξ0.ne')))
        simpa using this
      have hI : ∀ x y : ℝ, HasDerivAt (fun r : ℝ => x + r * y) y 0 := fun x y => by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x
      exact ((((((hA.const_mul 2).add (HasDerivAt.fun_sum fun i _ => (hB i).const_mul (ρ i))).sub_const
        Φ₀).add (hI _ _)).const_mul a).div_const r2).sub (((hI _ _).const_mul (a ^ 2)).div_const 2)
    have h3 := h2.exp
    simp only [zero_smul, add_zero] at h3
    refine h1.unique (h3.congr_of_eventuallyEq ?_)
    have hc0 : Tendsto (fun r : ℝ => p + r • e) (𝓝 0) (𝓝 p) := by
      simpa using (hline p e 0).continuousAt.tendsto
    exact hc0.eventually hev
  -- the Brownian direction
  have hsnd : partialSndSnd F p = Real.exp (expo a k Φ₀ ρ p)
      * ((-(2 * a * Y)) ^ 2 - 4 * a * r2 * X * Y) := by
    set e : St ι × ℝ := (0, 1) with he
    have eg : (fun r : ℝ => expo a k Φ₀ ρ (p + r • e)) = fun r : ℝ =>
        a * (2 * (ξ + r • (-(r2 : ℂ))).arg + ∑ i, ρ i * (p.1.2.1 i).arg - Φ₀ + p.1.2.2.1) / r2
          - a ^ 2 * p.1.2.2.2 / 2 := by
      funext r
      have e1 : xi k (p + r • e) = ξ + r • (-(r2 : ℂ)) := by
        rw [← hξ]
        simp only [xi, he, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_zero,
          add_zero, smul_eq_mul, mul_one, Complex.real_smul, ← hr2]
        push_cast
        ring
      simp only [expo, e1]
      simp [he, ← hr2]
    set g' : ℝ → ℝ := fun r => a * (2 * ((-(r2 : ℂ)) / (ξ + r • (-(r2 : ℂ)))).im) / r2 with hg'
    have him : ∀ r : ℝ, (ξ + r • (-(r2 : ℂ))).im = ξ.im := fun r => by simp
    have h2 : ∀ r : ℝ, HasDerivAt (fun r : ℝ => expo a k Φ₀ ρ (p + r • e)) (g' r) r := by
      intro r
      rw [eg]
      have hA := hasDerivAt_arg_line (w := ξ) (v := -(r2 : ℂ)) (r := r)
        (Or.inr (by rw [him]; exact hξ0.ne'))
      exact ((((((hA.const_mul 2).add_const _).sub_const Φ₀).add_const _).const_mul a).div_const
        r2).sub_const _
    have hc0 : Tendsto (fun r : ℝ => p + r • e) (𝓝 0) (𝓝 p) := by
      simpa using (hline p e 0).continuousAt.tendsto
    have h4 : (fun r : ℝ => fderiv ℝ F (p + r • e) e)
        =ᶠ[𝓝 0] fun r => Real.exp (expo a k Φ₀ ρ (p + r • e)) * g' r := by
      filter_upwards [hc0.eventually hev.eventuallyEq_nhds] with r hr
      have h5 := (hFd (p + r • e)).hasFDerivAt.comp_hasDerivAt r (hline p e r)
      refine h5.unique ((h2 r).exp.congr_of_eventuallyEq ?_)
      exact (hline p e r).continuousAt.tendsto.eventually hr
    have h6 : HasDerivAt (fun r : ℝ => fderiv ℝ F (p + r • e) e) (partialSndSnd F p) 0 := by
      have h := (hF2 (p + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hline p e 0)
      simp only [zero_smul, add_zero] at h
      exact (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
    have hg'd : HasDerivAt g' (a * (2 * (-(-(r2 : ℂ) * -(r2 : ℂ)) / ξ ^ 2).im) / r2) 0 := by
      have h1 : HasDerivAt (fun r : ℝ => ξ + r • (-(r2 : ℂ))) (-(r2 : ℂ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-(r2 : ℂ))).const_add ξ
      have h7 := (h1.inv (by simpa using hξne)).const_mul (-(r2 : ℂ))
      simp only [zero_smul, add_zero] at h7
      have h8 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h7
      have h9 := (((h8.const_mul 2).const_mul a).div_const r2)
      have e2 : -(r2 : ℂ) * (- -(r2 : ℂ) / ξ ^ 2) = -(-(r2 : ℂ) * -(r2 : ℂ)) / ξ ^ 2 := by ring
      have e3 : g' = fun r : ℝ => a * (2 * Complex.imCLM (-(r2 : ℂ)
          * (ξ + r • (-(r2 : ℂ)))⁻¹)) / r2 := by
        funext r
        simp only [hg', div_eq_mul_inv, Complex.imCLM_apply]
      rw [e3]
      refine h9.congr_deriv ?_
      rw [Complex.imCLM_apply, ← e2]
    have h10 := (h2 0).exp.fun_mul hg'd
    rw [h6.unique (h10.congr_of_eventuallyEq h4)]
    have eg0 : g' 0 = -(2 * a * Y) := by
      have : ((-(r2 : ℂ)) / ξ).im = -(r2 * Y) := by
        rw [div_eq_mul_inv, neg_mul, Complex.neg_im, Complex.im_ofReal_mul, ← hY]
      simp only [hg', zero_smul, add_zero, this]
      field_simp
    have eg1 : a * (2 * (-(-(r2 : ℂ) * -(r2 : ℂ)) / ξ ^ 2).im) / r2 = -(4 * a * r2 * X * Y) := by
      have : (-(-(r2 : ℂ) * -(r2 : ℂ)) / ξ ^ 2).im = -(r2 ^ 2 * (2 * X * Y)) := by
        have e4 : -(-(r2 : ℂ) * -(r2 : ℂ)) / ξ ^ 2 = -(((r2 ^ 2 : ℝ) : ℂ) * (ξ⁻¹) ^ 2) := by
          push_cast
          ring
        rw [e4, Complex.neg_im, Complex.im_ofReal_mul, sq (ξ⁻¹), Complex.mul_im, ← hX, ← hY]
        ring
      rw [this]
      field_simp
      ring
    simp only [zero_smul, add_zero]
    rw [eg0, eg1]
    ring
  -- the sum
  have hv1 : (v.1 / ξ).im = 4 * X * Y
      + (∑ i, ρ i / u i - 2 * r2 * (β * Y - α * X)) * Y := by
    have e : v.1 / ξ = 2 * (ξ⁻¹) ^ 2
        + ((∑ i, ρ i / u i - 2 * r2 * (β * Y - α * X) : ℝ) : ℂ) * ξ⁻¹ := by
      simp only [hv, lamF, ← hr2, ← hX, ← hY]
      ring
    rw [e, Complex.add_im, Complex.im_ofReal_mul, ← hY]
    have : (2 * (ξ⁻¹) ^ 2 : ℂ).im = 4 * X * Y := by
      rw [sq]
      simp only [Complex.mul_im, Complex.mul_re, ← hX, ← hY]
      norm_num
      ring
    rw [this]
  have hv2 : ∀ i, (v.2.1 i / p.1.2.1 i).im = -(2 * Y) / u i := by
    intro i
    have huc : (u i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hu i)
    have hsub : ξ - (u i : ℂ) ≠ 0 := hG i ▸ hGne i
    have e : v.2.1 i / p.1.2.1 i = ((-2 / u i : ℝ) : ℂ) * ξ⁻¹ := by
      rw [hG i]
      simp only [hv, lamF]
      push_cast
      field_simp
      ring
    rw [e, Complex.im_ofReal_mul, ← hY]
    ring
  have hsum : ∑ i, ρ i * (v.2.1 i / p.1.2.1 i).im = -(2 * Y) * ∑ i, ρ i / u i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hv2]; ring
  have hv3 : v.2.2.1 = -(4 * c * X * Y) + 4 * r2 * β * Y ^ 2 := by
    simp only [hv, lamF, ← hr2, ← hX, ← hY]
  have hv4 : v.2.2.2 = 4 * Y ^ 2 := by
    simp only [hv, lamF, ← hY]
  unfold itoGen
  rw [hfst, hsnd, hv1, hsum, hv3, hv4]
  have key : a * (2 * (4 * X * Y + (∑ i, ρ i / u i - 2 * r2 * (β * Y - α * X)) * Y)
      + -(2 * Y) * ∑ i, ρ i / u i + (-(4 * c * X * Y) + 4 * r2 * β * Y ^ 2)) / r2
      = 2 * a * r2 * X * Y := by
    rw [div_eq_iff hr20]
    have : 4 * c = 8 - 2 * r2 ^ 2 + 4 * α * r2 := by rw [hr22]; exact hc
    linear_combination (-(a * X * Y)) * this
  rw [key]
  ring

end IGBlueprint.PrintedIV.EndGen
