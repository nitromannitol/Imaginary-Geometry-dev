import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # Node 4.1, driver comparison: the deterministic identities

For the comparison map `φ = φ_t` (holomorphic on a disk around the driver `W`, reflected across
the real interval, with `a = φ'(W) ≠ 0`), IG.tex lines 1359-1397 use three facts.

* **Residue.** `∮ (α/(φ z - φ W) - β φ'(z)/(z - W)) dz = 2πi (α/a - β a)` on a circle around `W`
  on which `φ` is injective (`circleIntegral_comparison`). With `α = 2ṡ`, `β = 2ṫ` and the circle
  integral of `∂_t φ_t` equal to zero this is the time identity `ṡ = a² ṫ` (`time_identity`).
* **Value at the driver.** Then `2ṡ/(φ z - φ W) - 2ṫ φ'(z)/(z - W) → -3 ṫ φ''(W)` as `z → W`
  (`tendsto_comparison`, `tendsto_time_derivative`): this is the extra drift `-3 φ''(W)` in old
  time.
* **Force drift.** With `H(w) = log((φ w - φ V)/(w - V))` each shared force `(V, v)` adds
  `v (a/(W - V) - a²/(φ W - φ V)) = -v a ∂₁H(W, V)` (`force_drift`). -/

open Complex Metric Filter Topology Set
open scoped Real

namespace IGBlueprint.Lib.N4_1

variable {φ : ℂ → ℂ} {W z : ℂ} {r : ℝ}

/-- `φ z = φ W + (z - W) ψ(z)` with `ψ = dslope φ W`. -/
theorem eq_add_mul_dslope (φ : ℂ → ℂ) (W z : ℂ) : φ z = φ W + (z - W) * dslope φ W z := by
  have h := sub_smul_dslope φ W z
  rw [smul_eq_mul] at h
  linear_combination -h

theorem differentiableOn_dslope_ball (hφ : DifferentiableOn ℂ φ (ball W r)) (hr : 0 < r) :
    DifferentiableOn ℂ (dslope φ W) (ball W r) :=
  (Complex.differentiableOn_dslope (ball_mem_nhds W hr)).2 hφ

/-- `φ' = ψ + (z - W) ψ'` on the disk. -/
theorem hasDerivAt_decomp (hφ : DifferentiableOn ℂ φ (ball W r)) (hz : z ∈ ball W r) :
    HasDerivAt φ (dslope φ W z + (z - W) * deriv (dslope φ W) z) z := by
  have hr : 0 < r := pos_of_mem_ball hz
  have hψ : DifferentiableAt ℂ (dslope φ W) z :=
    (differentiableOn_dslope_ball hφ hr).differentiableAt (isOpen_ball.mem_nhds hz)
  have h1 : HasDerivAt (fun x => φ W + (x - W) * dslope φ W x)
      (1 * dslope φ W z + (z - W) * deriv (dslope φ W) z) z :=
    (((hasDerivAt_id z).sub_const W).mul hψ.hasDerivAt).const_add (φ W)
  have he : (fun x => φ W + (x - W) * dslope φ W x) = φ := by
    funext x; exact (eq_add_mul_dslope φ W x).symm
  rw [he, one_mul] at h1
  exact h1

theorem deriv_decomp (hφ : DifferentiableOn ℂ φ (ball W r)) (hz : z ∈ ball W r) :
    deriv φ z = dslope φ W z + (z - W) * deriv (dslope φ W) z :=
  (hasDerivAt_decomp hφ hz).deriv

/-- `φ''(W) = 2 ψ'(W)`. -/
theorem deriv_deriv_eq (hφ : DifferentiableOn ℂ φ (ball W r)) (hr : 0 < r) :
    deriv (deriv φ) W = 2 * deriv (dslope φ W) W := by
  have hψ := differentiableOn_dslope_ball hφ hr
  have hψ' : DifferentiableOn ℂ (deriv (dslope φ W)) (ball W r) := hψ.deriv isOpen_ball
  have hW : W ∈ ball W r := mem_ball_self hr
  have hn : ball W r ∈ 𝓝 W := ball_mem_nhds W hr
  have hev : (fun x => dslope φ W x + (x - W) * deriv (dslope φ W) x) =ᶠ[𝓝 W] deriv φ := by
    filter_upwards [hn] with x hx
    exact (deriv_decomp hφ hx).symm
  have h1 : HasDerivAt (fun x => dslope φ W x + (x - W) * deriv (dslope φ W) x)
      (deriv (dslope φ W) W + (1 * deriv (dslope φ W) W +
        (W - W) * deriv (deriv (dslope φ W)) W)) W :=
    ((hψ.differentiableAt hn).hasDerivAt).add
      (((hasDerivAt_id W).sub_const W).mul ((hψ'.differentiableAt hn).hasDerivAt))
  rw [(h1.congr_of_eventuallyEq hev.symm).deriv]
  ring

/-- Off the driver, `ψ` does not vanish when `φ` is injective and `φ'(W) ≠ 0`. -/
theorem dslope_ne_zero {s : Set ℂ} (hinj : InjOn φ s) (hW : W ∈ s) (ha : deriv φ W ≠ 0)
    (hz : z ∈ s) : dslope φ W z ≠ 0 := by
  by_cases hzW : z = W
  · subst hzW; rwa [dslope_same]
  · intro h0
    have h := eq_add_mul_dslope φ W z
    rw [h0, mul_zero, add_zero] at h
    exact hzW (hinj hz hW h)

/-- **The residue of the comparison.** -/
theorem circleIntegral_comparison {ρ : ℝ} (hφ : DifferentiableOn ℂ φ (ball W r)) (hρ : 0 < ρ)
    (hρr : ρ < r) (hinj : InjOn φ (closedBall W ρ)) (ha : deriv φ W ≠ 0) (α β : ℂ) :
    (∮ z in C(W, ρ), (α / (φ z - φ W) - β * deriv φ z / (z - W))) =
      2 * π * I * (α / deriv φ W - β * deriv φ W) := by
  have hr : 0 < r := hρ.trans hρr
  have hsub : closedBall W ρ ⊆ ball W r := closedBall_subset_ball hρr
  have hW : W ∈ closedBall W ρ := mem_closedBall_self hρ.le
  set f : ℂ → ℂ := fun z => α / dslope φ W z - β * deriv φ z with hf
  have hfd : DifferentiableOn ℂ f (closedBall W ρ) := by
    refine DifferentiableOn.sub ?_ ?_
    · exact (differentiableOn_const α).div ((differentiableOn_dslope_ball hφ hr).mono hsub)
        fun z hz => dslope_ne_zero hinj hW ha hz
    · exact (differentiableOn_const β).mul ((hφ.deriv isOpen_ball).mono hsub)
  have heq : EqOn (fun z => (z - W)⁻¹ • f z)
      (fun z => α / (φ z - φ W) - β * deriv φ z / (z - W)) (sphere W ρ) := by
    intro z hz
    have hzW : z - W ≠ 0 := by
      intro h0
      have : dist z W = ρ := hz
      rw [dist_eq_norm, h0, norm_zero] at this
      exact hρ.ne this
    have hψ : dslope φ W z ≠ 0 := dslope_ne_zero hinj hW ha (sphere_subset_closedBall hz)
    have hφz : φ z - φ W = (z - W) * dslope φ W z := by
      rw [eq_add_mul_dslope φ W z]; ring
    simp only [hf, smul_eq_mul, hφz]
    field_simp
  rw [← circleIntegral.integral_congr hρ.le heq,
    hfd.circleIntegral_sub_inv_smul (mem_ball_self hρ), smul_eq_mul]
  simp only [hf, dslope_same]

/-- **The time identity** `ṡ = a² ṫ`, from a vanishing circle integral of `∂_t φ_t`. -/
theorem time_identity {ρ : ℝ} (hφ : DifferentiableOn ℂ φ (ball W r)) (hρ : 0 < ρ)
    (hρr : ρ < r) (hinj : InjOn φ (closedBall W ρ)) (ha : deriv φ W ≠ 0) (sd td : ℂ)
    (h0 : (∮ z in C(W, ρ), (2 * sd / (φ z - φ W) - 2 * td * deriv φ z / (z - W))) = 0) :
    sd = deriv φ W ^ 2 * td := by
  rw [circleIntegral_comparison hφ hρ hρr hinj ha] at h0
  have hπ : (2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  have h1 : 2 * sd / deriv φ W - 2 * td * deriv φ W = 0 :=
    (mul_eq_zero.1 h0).resolve_left hπ
  field_simp at h1
  linear_combination h1 / 2

/-- **The comparison at the driver**: `a²/(φ z - φ W) - φ'(z)/(z - W) → -(3/2) φ''(W)`. -/
theorem tendsto_comparison (hφ : DifferentiableOn ℂ φ (ball W r)) (hr : 0 < r)
    (ha : deriv φ W ≠ 0) :
    Tendsto (fun z => deriv φ W ^ 2 / (φ z - φ W) - deriv φ z / (z - W)) (𝓝[≠] W)
      (𝓝 (-(3 / 2) * deriv (deriv φ) W)) := by
  set ψ := dslope φ W with hψdef
  set a := deriv φ W with hadef
  have hψd := differentiableOn_dslope_ball hφ hr
  have hn : ball W r ∈ 𝓝 W := ball_mem_nhds W hr
  have hψW : ψ W = a := dslope_same φ W
  have hψc : ContinuousAt ψ W := (hψd.differentiableAt hn).continuousAt
  have hψ'c : ContinuousAt (deriv ψ) W :=
    ((hψd.deriv isOpen_ball).differentiableAt hn).continuousAt
  have hslope : Tendsto (slope ψ W) (𝓝[≠] W) (𝓝 (deriv ψ W)) :=
    (hψd.differentiableAt hn).hasDerivAt.tendsto_slope
  have hψt : Tendsto ψ (𝓝[≠] W) (𝓝 a) := hψW ▸ hψc.tendsto.mono_left nhdsWithin_le_nhds
  have hψ't : Tendsto (deriv ψ) (𝓝[≠] W) (𝓝 (deriv ψ W)) :=
    hψ'c.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun z => -(slope ψ W z) * (ψ z + a) / ψ z - deriv ψ z) (𝓝[≠] W)
      (𝓝 (-(deriv ψ W) * (a + a) / a - deriv ψ W)) :=
    (((hslope.neg.mul (hψt.add tendsto_const_nhds)).div hψt ha).sub hψ't)
  have hval : -(deriv ψ W) * (a + a) / a - deriv ψ W = -(3 / 2) * deriv (deriv φ) W := by
    rw [deriv_deriv_eq hφ hr]
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  have hψne : ∀ᶠ z in 𝓝[≠] W, ψ z ≠ 0 := hψt.eventually_ne ha
  filter_upwards [hψne, self_mem_nhdsWithin, nhdsWithin_le_nhds hn] with z hz hzW hzb
  have hzW' : z - W ≠ 0 := sub_ne_zero.2 hzW
  have hφz : φ z - φ W = (z - W) * ψ z := by
    rw [eq_add_mul_dslope φ W z]; ring
  have hd : deriv φ z = ψ z + (z - W) * deriv ψ z := deriv_decomp hφ hzb
  have hsl : slope ψ W z = (ψ z - a) / (z - W) := by
    rw [slope_def_field, hψW]
  rw [hφz, hd, hsl]
  field_simp
  ring

/-- **The time derivative at the driver.** Under the time identity the defining expression of
`∂_t φ_t` extends to the driver with value `-3 ṫ φ''(W)`. -/
theorem tendsto_time_derivative (hφ : DifferentiableOn ℂ φ (ball W r)) (hr : 0 < r)
    (ha : deriv φ W ≠ 0) (td : ℂ) :
    Tendsto (fun z => 2 * (deriv φ W ^ 2 * td) / (φ z - φ W) - 2 * td * deriv φ z / (z - W))
      (𝓝[≠] W) (𝓝 (-3 * td * deriv (deriv φ) W)) := by
  have h := (tendsto_comparison hφ hr ha).const_mul (2 * td)
  have hv : 2 * td * (-(3 / 2) * deriv (deriv φ) W) = -3 * td * deriv (deriv φ) W := by ring
  rw [hv] at h
  refine h.congr fun z => ?_
  ring

/-- `∂₁ H(w, V)` for `H(w, V) = log((φ w - φ V)/(w - V))`, at a point where the quotient lies in
the slit plane (the real branch on the base). -/
theorem hasDerivAt_logRatio {V : ℂ} (hφ : DifferentiableAt ℂ φ W) (hWV : W ≠ V)
    (hφV : φ W ≠ φ V) (hslit : (φ W - φ V) / (W - V) ∈ slitPlane) :
    HasDerivAt (fun w => log ((φ w - φ V) / (w - V)))
      (deriv φ W / (φ W - φ V) - 1 / (W - V)) W := by
  have hWV' : W - V ≠ 0 := sub_ne_zero.2 hWV
  have hφV' : φ W - φ V ≠ 0 := sub_ne_zero.2 hφV
  have hq : HasDerivAt (fun w => (φ w - φ V) / (w - V))
      ((deriv φ W * (W - V) - (φ W - φ V) * 1) / (W - V) ^ 2) W :=
    (hφ.hasDerivAt.sub_const (φ V)).div ((hasDerivAt_id W).sub_const V) hWV'
  have h := hq.clog hslit
  convert h using 1
  field_simp

/-- **The force drift.** Each shared force `(V, v)` adds `-v a ∂₁ H(W, V)` to the drift
difference in old time. -/
theorem force_drift {V : ℂ} (v : ℂ) (hφ : DifferentiableAt ℂ φ W) (hWV : W ≠ V)
    (hφV : φ W ≠ φ V) (hslit : (φ W - φ V) / (W - V) ∈ slitPlane) :
    v * (deriv φ W / (W - V) - deriv φ W ^ 2 / (φ W - φ V)) =
      -v * deriv φ W * deriv (fun w => log ((φ w - φ V) / (w - V))) W := by
  rw [(hasDerivAt_logRatio hφ hWV hφV hslit).deriv]
  have hWV' : W - V ≠ 0 := sub_ne_zero.2 hWV
  have hφV' : φ W - φ V ≠ 0 := sub_ne_zero.2 hφV
  field_simp
  ring

end IGBlueprint.Lib.N4_1
