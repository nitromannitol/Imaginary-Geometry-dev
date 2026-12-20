import InteractingSLE.Foundations.Harmonic.PoissonH
import InteractingSLE.Foundations.Loewner.HullKernel
import InteractingSLE.Spec.Restart.ChartGauss
import QuantumZipper.Proofs.Complex.BasicsReflection
import QuantumZipper.Proofs.Complex.BasicsAutomorphisms
import QuantumZipper.Proofs.Complex.BasicsMontel
import QuantumZipper.Proofs.Complex.BasicsHurwitz

/-!
# Node 14.3 strict route: Carathéodory chart limits and Poisson integral convergence

Deterministic complex-analysis and harmonic-analysis engine for the `n → ∞` limit along
decreasing simply connected domains `D n ↓ U` (`U ⊆ D n ⊆ ℍ`):

* `tendsto_poissonIntegralH_of_ae`: dominated convergence for the half-plane Poisson integral
  `∫ P(w n, t) f n t dt → ∫ P(w, t) f t dt` when `w n → w ∈ ℍ`, `|f n t| ≤ M` a.e., and
  `f n t → f t` a.e.
* `boundaryWord_mean_eq_scaled_poisson`: scale invariance of `BoundaryWord.mean` written as
  `∫ P(c * z, t) (bw.fn (t / c)) dt` for any sorted `bw : BoundaryWord` and `c > 0`.
* `tendsto_scaled_charts`: if `D n` decreases with `KernelConvergesTo D U w₀` (`w₀ = ψ_∞ I`),
  `φ n : D n → ℍ` and `φ_∞ : U → ℍ` are conformal bijections with inverses `ψ n`, `ψ_∞`, and for
  every `R > 0`, eventually `φ n ∘ ψ_∞` extends continuously to `Hbar ∩ ball 0 R` with real values
  on `ℝ ∩ ball 0 R` and value `0` at `0`, then with `y n := (φ n w₀).im > 0` and `c n := y n⁻¹`,
  we have `(φ n w₀).re / y n → 0`, `c n • φ n → φ_∞` locally uniformly on `U`,
  `c n • deriv (φ n) → deriv φ_∞` locally uniformly on `U`, and for every `R > 0`,
  `c n • g̃ n → id` locally uniformly on `Hbar ∩ ball 0 R`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex Function
open scoped NNReal ENNReal Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N14_3Strict

open InteractingSLE QuantumZipper QuantumZipper.CA QuantumZipper.CA.Kernel
open SupercriticalConformalCovariance (IsConformalBijection)

/-! ### Poisson integral dominated convergence and scaling -/

theorem poissonKernelH_nonneg {z : ℂ} (hz : z ∈ H) (t : ℝ) :
    0 ≤ poissonKernelH z t := by
  unfold poissonKernelH
  have him : 0 < z.im := hz
  positivity

private theorem measurable_poissonKernelH (z : ℂ) : Measurable (poissonKernelH z) := by
  unfold poissonKernelH
  exact measurable_const.div (measurable_const.mul
    (((continuous_const.sub Complex.continuous_ofReal).norm.pow 2).measurable))

private theorem poissonKernelH_le_dom {w z : ℂ} (hw : w ∈ H)
    (hre : |z.re - w.re| ≤ 1) (him_lo : w.im / 2 ≤ z.im) (him_hi : z.im ≤ 2 * w.im) (t : ℝ) :
    let c := min (1 / 4 : ℝ) ((w.im / 2) ^ 2 / 4)
    poissonKernelH z t ≤ (2 * w.im) / (Real.pi * c) * ((t - w.re) ^ 2 + 1)⁻¹ := by
  intro c
  have hwim : 0 < w.im := hw
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have h1 : (t - w.re) ^ 2 ≤ 2 * (t - z.re) ^ 2 + 2 := by
    have hsq : (z.re - w.re) ^ 2 ≤ 1 := by
      have := sq_le_sq.2 (show |z.re - w.re| ≤ |(1 : ℝ)| by rw [abs_one]; exact hre)
      simpa using this
    have : t - w.re = (t - z.re) + (z.re - w.re) := by ring
    rw [this]
    nlinarith [sq_nonneg ((t - z.re) - (z.re - w.re))]
  have h2 : c * ((t - w.re) ^ 2 + 1) ≤ (t - z.re) ^ 2 + z.im ^ 2 := by
    have hc1 : c ≤ 1 / 4 := min_le_left _ _
    have hc2 : c ≤ (w.im / 2) ^ 2 / 4 := min_le_right _ _
    have hzsq : (w.im / 2) ^ 2 ≤ z.im ^ 2 := by nlinarith
    have h3 : c * ((t - w.re) ^ 2 + 1) ≤ c * (2 * (t - z.re) ^ 2 + 3) :=
      mul_le_mul_of_nonneg_left (by linarith) hc.le
    have h4 : c * (2 * (t - z.re) ^ 2) ≤ (t - z.re) ^ 2 := by
      nlinarith [sq_nonneg (t - z.re)]
    have h5 : c * 3 ≤ z.im ^ 2 := by nlinarith
    linarith
  have hnorm : ‖z - (t : ℂ)‖ ^ 2 = (t - z.re) ^ 2 + z.im ^ 2 :=
    InteractingSLE.PoissonH.norm_sub_ofReal_sq z t
  have hden_pos : 0 < Real.pi * (c * ((t - w.re) ^ 2 + 1)) := by positivity
  have hden_le : Real.pi * (c * ((t - w.re) ^ 2 + 1)) ≤ Real.pi * ‖z - (t : ℂ)‖ ^ 2 := by
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
  unfold poissonKernelH
  calc z.im / (Real.pi * ‖z - (t : ℂ)‖ ^ 2)
      ≤ (2 * w.im) / (Real.pi * (c * ((t - w.re) ^ 2 + 1))) :=
        div_le_div₀ (by positivity) him_hi hden_pos hden_le
    _ = (2 * w.im) / (Real.pi * c) * ((t - w.re) ^ 2 + 1)⁻¹ := by
        field_simp [hc.ne', Real.pi_pos.ne']

/-- **Dominated convergence for the half-plane Poisson integral.** -/
theorem tendsto_poissonIntegralH_of_ae {w : ℕ → ℂ} {w₀ : ℂ} (hw₀ : w₀ ∈ H)
    (hw : Tendsto w atTop (𝓝 w₀))
    {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ n, AEStronglyMeasurable (f n) volume)
    (hbd : ∀ n, ∀ᵐ t ∂volume, |f n t| ≤ M)
    (hlim : ∀ᵐ t ∂volume, Tendsto (fun n => f n t) atTop (𝓝 (f₀ t))) :
    Tendsto (fun n => ∫ t, poissonKernelH (w n) t * f n t) atTop
      (𝓝 (∫ t, poissonKernelH w₀ t * f₀ t)) := by
  have hwim : 0 < w₀.im := hw₀
  set c : ℝ := min (1 / 4 : ℝ) ((w₀.im / 2) ^ 2 / 4)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  set C : ℝ := (2 * w₀.im) / (Real.pi * c) * M
  set bound : ℝ → ℝ := fun t => C * ((t - w₀.re) ^ 2 + 1)⁻¹
  have hbound_int : Integrable bound volume := by
    have h1 : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) volume := integrable_inv_one_add_sq
    have h2 : Integrable (fun t : ℝ => (1 + (t - w₀.re) ^ 2)⁻¹) volume :=
      h1.comp_sub_right w₀.re
    refine (h2.const_mul C).congr (Eventually.of_forall fun t => ?_)
    simp only [bound, add_comm]
  have hre_ev : ∀ᶠ n in atTop, |(w n).re - w₀.re| ≤ 1 := by
    have ht := (Complex.continuous_re.tendsto w₀).comp hw
    filter_upwards [(Metric.tendsto_nhds.1 ht) 1 one_pos] with n hn
    exact (Real.dist_eq _ _ ▸ hn).le
  have him_lo_ev : ∀ᶠ n in atTop, w₀.im / 2 ≤ (w n).im := by
    have ht := (Complex.continuous_im.tendsto w₀).comp hw
    filter_upwards [(Metric.tendsto_nhds.1 ht) (w₀.im / 2) (half_pos hwim)] with n hn
    rw [Function.comp_apply, Real.dist_eq, abs_lt] at hn
    linarith
  have him_hi_ev : ∀ᶠ n in atTop, (w n).im ≤ 2 * w₀.im := by
    have ht := (Complex.continuous_im.tendsto w₀).comp hw
    filter_upwards [(Metric.tendsto_nhds.1 ht) w₀.im hwim] with n hn
    rw [Function.comp_apply, Real.dist_eq, abs_lt] at hn
    linarith
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · exact Eventually.of_forall fun n =>
      (measurable_poissonKernelH (w n)).aestronglyMeasurable.mul (hm n)
  · filter_upwards [hre_ev, him_lo_ev, him_hi_ev] with n hre hlo hhi
    have hwH : w n ∈ H := lt_of_lt_of_le (half_pos hwim) hlo
    filter_upwards [hbd n] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernelH_nonneg hwH t)]
    calc poissonKernelH (w n) t * |f n t|
        ≤ ((2 * w₀.im) / (Real.pi * c) * ((t - w₀.re) ^ 2 + 1)⁻¹) * M :=
          mul_le_mul (poissonKernelH_le_dom hw₀ hre hlo hhi t) ht (abs_nonneg _) (by positivity)
      _ = bound t := by simp only [bound, C]; ring
  · filter_upwards [hlim] with t ht
    have hker : Tendsto (fun n => poissonKernelH (w n) t) atTop (𝓝 (poissonKernelH w₀ t)) := by
      unfold poissonKernelH
      have hden0 : Real.pi * ‖w₀ - (t : ℂ)‖ ^ 2 ≠ 0 := by
        have hsq : 0 < ‖w₀ - (t : ℂ)‖ ^ 2 := by
          rw [InteractingSLE.PoissonH.norm_sub_ofReal_sq]
          positivity
        positivity
      exact ((Complex.continuous_im.tendsto w₀).comp hw).div
        (tendsto_const_nhds.mul (((hw.sub tendsto_const_nhds).norm).pow 2)) hden0
    exact hker.mul ht

/-- Scaling identity for the half-plane Poisson kernel: `c * P(c * z, c * u) = P(z, u)`. -/
theorem mul_poissonKernelH_scale {c : ℝ} (hc : 0 < c) (z : ℂ) (u : ℝ) :
    c * poissonKernelH ((c : ℂ) * z) (c * u) = poissonKernelH z u := by
  unfold poissonKernelH
  have him : ((c : ℂ) * z).im = c * z.im := by simp
  have hsub : (c : ℂ) * z - ((c * u : ℝ) : ℂ) = (c : ℂ) * (z - (u : ℂ)) := by
    push_cast; ring
  rw [him, hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, mul_pow]
  field_simp [hc.ne']

/-- Scale invariance of the half-plane Poisson integral. -/
theorem integral_poissonKernelH_scale {c : ℝ} (hc : 0 < c) (z : ℂ) (f : ℝ → ℝ) :
    ∫ t, poissonKernelH ((c : ℂ) * z) t * f (t / c) = ∫ u, poissonKernelH z u * f u := by
  have hch := Measure.integral_comp_mul_left
    (fun t : ℝ => poissonKernelH ((c : ℂ) * z) t * f (t / c)) c
  have habs : |c⁻¹| = c⁻¹ := abs_of_pos (inv_pos.2 hc)
  rw [habs, smul_eq_mul] at hch
  have heq : ∫ t, poissonKernelH ((c : ℂ) * z) t * f (t / c) =
      c * ∫ u, poissonKernelH ((c : ℂ) * z) (c * u) * f (c * u / c) := by
    rw [hch, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [heq, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [mul_div_cancel_left₀ u hc.ne', ← mul_assoc, mul_poissonKernelH_scale hc z u]

/-- Scaled Poisson representation of a sorted `BoundaryWord`'s mean on `ℍ`. -/
theorem boundaryWord_mean_eq_scaled_poisson (bw : Restart.BoundaryWord) (hsort : bw.IsSorted)
    {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z ∈ H) :
    bw.mean z = ∫ t, poissonKernelH ((c : ℂ) * z) t * bw.fn (t / c) := by
  rw [bw.mean_eq_harmonicExtH hsort, (bw.stepData hsort).harmonicExtH_eq_poissonIntegralH_bdryLp hz,
    poissonIntegralH, integral_poissonKernelH_scale hc z bw.fn]
  refine MeasureTheory.integral_congr_ae ?_
  have hfin : (bw.jumps : Set ℝ).Countable := bw.jumps.countable_toSet
  have hnull : volume (bw.jumps : Set ℝ) = 0 := hfin.measure_zero volume
  have hae : ∀ᵐ u ∂volume, u ∉ bw.jumps := by
    rw [ae_iff]
    convert hnull using 2
    ext u
    simp
  filter_upwards [(bw.stepData hsort).coeFn_bdryLp, hae] with u hu1 hu2
  rw [hu1, bw.stepData_bdry hsort hu2]

/-! ### Carathéodory + Schwarz reflection + Montel + Hurwitz chart convergence -/

/-- A Möbius automorphism of `ℍ` fixing `I` whose Cayley transform omits `1` on all of `ℝ` is `id`. -/
private theorem eqOn_id_of_rot_ne_one {u : ℂ} (hu : ‖u‖ = 1)
    (hne : ∀ t : ℝ, u * cayley (t : ℂ) ≠ 1) : u = 1 := by
  by_contra h1
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  have hinv_mem : u⁻¹ ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_inv, hu, inv_one]
  have hinv_ne : u⁻¹ ≠ 1 := fun h => h1 (by rw [← inv_inv u, h, inv_one])
  have hmem : u⁻¹ ∈ sphere (0 : ℂ) 1 \ {1} := ⟨hinv_mem, hinv_ne⟩
  rw [Uniformizer.sphere_diff_one] at hmem
  obtain ⟨z, hz, hze⟩ := hmem
  have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz.symm])
  rw [hzr] at hze
  apply hne z.re
  rw [hze, mul_inv_cancel₀ hu0]

/-- Local inverse convergence on `U` from Carathéodory convergence `F n → F_∞` on `𝔻`. -/
private theorem tendstoLocallyUniformlyOn_inv_of_kernel
    {D : ℕ → Set ℂ} {U : Set ℂ}
    {F : ℕ → ℂ → ℂ} {F₀ : ℂ → ℂ}
    (hDo : ∀ n, IsOpen (D n)) (hUo : IsOpen U)
    (hUD : ∀ n, U ⊆ D n)
    (hF : ∀ n, IsConformalBijection (F n) (ball (0 : ℂ) 1) (D n))
    (hF₀ : IsConformalBijection F₀ (ball (0 : ℂ) 1) U)
    (hlim : TendstoLocallyUniformlyOn F F₀ atTop (ball (0 : ℂ) 1)) :
    TendstoLocallyUniformlyOn (fun n => invFunOn (F n) (ball (0 : ℂ) 1))
      (invFunOn F₀ (ball (0 : ℂ) 1)) atTop U := by
  set h : ℕ → ℂ → ℂ := fun n => invFunOn (F n) (ball (0 : ℂ) 1)
  set h₀ : ℂ → ℂ := invFunOn F₀ (ball (0 : ℂ) 1)
  have hh_d : ∀ n, DifferentiableOn ℂ (h n) U := fun n =>
    (isConformalBijection_invFunOn isOpen_ball (hF n)).1.mono (hUD n)
  have hh_bd : ∀ n, ∀ z ∈ U, ‖h n z‖ ≤ 1 := fun n z hz => by
    have hmem : h n z ∈ ball (0 : ℂ) 1 := (isConformalBijection_invFunOn isOpen_ball (hF n)).2.mapsTo (hUD n hz)
    exact (by simpa [Metric.mem_ball, dist_zero_right] using hmem : ‖h n z‖ < 1).le
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hUo]
  intro K hKU hKc
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  obtain ⟨idx, hidx_mono, hidx_bad⟩ := Filter.extraction_of_frequently_atTop hnot
  obtain ⟨ρ, g, hρ, hg_d, hg_lim⟩ := QuantumZipper.CA.montel hUo
    (fun j => hh_d (idx j)) (fun L hLU _ => ⟨1, fun j z hz => hh_bd (idx j) z (hLU hz)⟩)
  -- Identify `g = h₀` on `U`
  have hg_eq : EqOn g h₀ U := by
    intro z hz
    set ζ := h₀ z
    have hζB : ζ ∈ ball (0 : ℂ) 1 := (isConformalBijection_invFunOn isOpen_ball hF₀).2.mapsTo hz
    have hF₀ζ : F₀ ζ = z := hF₀.2.invOn_invFunOn.2 hz
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hUo z hz
    have hcl_sub : closedBall z (r / 2) ⊆ U := fun w hw =>
      hrU (lt_of_le_of_lt (Metric.mem_closedBall.1 hw) (half_lt_self hr))
    have hF_lim_ζ : Tendsto (fun j => F (idx (ρ j)) ζ) atTop (𝓝 z) := by
      rw [← hF₀ζ]
      exact (hlim.tendsto_at hζB).comp (hidx_mono.tendsto_atTop.comp hρ.tendsto_atTop)
    have hgu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hUo).1 hg_lim
      (closedBall z (r / 2)) hcl_sub (isCompact_closedBall z (r / 2))
    have hev_in : ∀ᶠ j in atTop, F (idx (ρ j)) ζ ∈ closedBall z (r / 2) :=
      hF_lim_ζ.eventually (Metric.closedBall_mem_nhds z (half_pos hr))
    have hg_at_F : Tendsto (fun j => h (idx (ρ j)) (F (idx (ρ j)) ζ)) atTop (𝓝 (g z)) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1 hgu) (δ / 2) (half_pos hδ))
      have hgc : ContinuousAt g z := hg_d.continuousOn.continuousAt (hUo.mem_nhds hz)
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 (hgc.tendsto.comp hF_lim_ζ)) (δ / 2) (half_pos hδ)
      obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 hev_in
      refine ⟨max N₁ (max N₂ N₃), fun j hj => ?_⟩
      have h1 := hN₁ j ((le_max_left _ _).trans hj) (F (idx (ρ j)) ζ) (hN₃ j ((le_max_right _ _).trans ((le_max_right _ _).trans hj)))
      have h2 := hN₂ j ((le_max_left _ _).trans ((le_max_right _ _).trans hj))
      calc dist (h (idx (ρ j)) (F (idx (ρ j)) ζ)) (g z)
          ≤ dist (h (idx (ρ j)) (F (idx (ρ j)) ζ)) (g (F (idx (ρ j)) ζ)) + dist (g (F (idx (ρ j)) ζ)) (g z) :=
            dist_triangle _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add (by rwa [dist_comm]) h2
        _ = δ := add_halves δ
    have hconst : ∀ j, h (idx (ρ j)) (F (idx (ρ j)) ζ) = ζ := fun j =>
      (hF (idx (ρ j))).2.invOn_invFunOn.1 hζB
    exact tendsto_nhds_unique hg_at_F (tendsto_const_nhds.congr fun j => (hconst j).symm)
  have hgK := ((tendstoLocallyUniformlyOn_iff_forall_isCompact hUo).1 hg_lim K hKU hKc).congr_right
    (hg_eq.mono hKU)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1 hgK) ε hε)
  exact hidx_bad (ρ N) (fun z hz => hN N le_rfl z hz)

/-- **Main deterministic chart convergence theorem.**
Given open domains `D n ⊇ U` in `ℍ` with `KernelConvergesTo D U w₀` (`w₀ = ψ_∞ I`), conformal
bijections `φ n : D n → ℍ` (inverse `ψ n`) and `φ_∞ : U → ℍ` (inverse `ψ_∞`), suppose that for
every `R > 0`, eventually `φ n ∘ ψ_∞` admits a continuous extension `g̃ n` to `Hbar ∩ ball 0 R`
taking real values on `ℝ ∩ ball 0 R` with `g̃ n 0 = 0`.
Then with `y n := (φ n w₀).im > 0` and `c n := (y n)⁻¹ > 0`:
1. `(φ n w₀).re / y n → 0`,
2. `c n • φ n → φ_∞` locally uniformly on `U`,
3. `c n • deriv (φ n) → deriv φ_∞` locally uniformly on `U`,
4. For every `R > 0`, `c n • g̃ n → id` locally uniformly on `Hbar ∩ ball 0 R`. -/
theorem tendsto_scaled_charts
    {D : ℕ → Set ℂ} {U : Set ℂ}
    (hDo : ∀ n, IsOpen (D n)) (hUo : IsOpen U) (hUD : ∀ n, U ⊆ D n)
    {φ : ℕ → ℂ → ℂ} {ψ : ℕ → ℂ → ℂ} {φ₀ ψ₀ : ℂ → ℂ}
    (hφ : ∀ n, IsConformalBijection (φ n) (D n) H)
    (hψ : ∀ n, BijOn (ψ n) H (D n) ∧ ∀ w ∈ H, φ n (ψ n w) = w)
    (hφ₀ : IsConformalBijection φ₀ U H)
    (hψ₀ : BijOn ψ₀ H U ∧ ∀ w ∈ H, φ₀ (ψ₀ w) = w)
    (hker : KernelConvergesTo D U (ψ₀ I))
    {gExt : ℕ → ℂ → ℂ}
    (hgExt : ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop,
      ContinuousOn (gExt n) (Hbar ∩ ball (0 : ℂ) R) ∧
      EqOn (gExt n) (φ n ∘ ψ₀) (H ∩ ball (0 : ℂ) R) ∧
      (∀ z ∈ ball (0 : ℂ) R, z.im = 0 → (gExt n z).im = 0) ∧
      gExt n 0 = 0) :
    let w₀ := ψ₀ I
    let y : ℕ → ℝ := fun n => (φ n w₀).im
    let c : ℕ → ℝ := fun n => (y n)⁻¹
    (∀ n, 0 < y n) ∧
    Tendsto (fun n => (φ n w₀).re / y n) atTop (𝓝 0) ∧
    TendstoLocallyUniformlyOn (fun n z => ((c n : ℝ) : ℂ) * φ n z) φ₀ atTop U ∧
    TendstoLocallyUniformlyOn (fun n z => ((c n : ℝ) : ℂ) * deriv (φ n) z) (deriv φ₀) atTop U ∧
    (∀ R : ℝ, 0 < R → TendstoLocallyUniformlyOn (fun n z => ((c n : ℝ) : ℂ) * gExt n z)
      id atTop (Hbar ∩ ball (0 : ℂ) R)) := by
  intro w₀ y c
  have hIH : (I : ℂ) ∈ H := by simp [H]
  have hw₀U : w₀ ∈ U := hψ₀.1.mapsTo hIH
  have hw₀D : ∀ n, w₀ ∈ D n := fun n => hUD n hw₀U
  have hy_pos : ∀ n, 0 < y n := fun n => (hφ n).2.mapsTo (hw₀D n)
  have hψ_left : ∀ n, ∀ z ∈ D n, ψ n (φ n z) = z := fun n z hz => by
    obtain ⟨w, hw, hwe⟩ := (hψ n).1.surjOn hz
    rw [← hwe, (hψ n).2 w hw]
  have hψ₀_left : ∀ z ∈ U, ψ₀ (φ₀ z) = z := fun z hz => by
    obtain ⟨w, hw, hwe⟩ := hψ₀.1.surjOn hz
    rw [← hwe, hψ₀.2 w hw]
  have hψ_conf : ∀ n, IsConformalBijection (ψ n) H (D n) := fun n => by
    have hinv := isConformalBijection_invFunOn (hDo n) (hφ n)
    have heq : EqOn (ψ n) (invFunOn (φ n) (D n)) H := fun w hw => by
      have h1 : φ n (invFunOn (φ n) (D n) w) = w := (hφ n).2.invOn_invFunOn.2 hw
      have h2 : invFunOn (φ n) (D n) w ∈ D n := hinv.2.mapsTo hw
      exact (hφ n).2.injOn ((hψ n).1.mapsTo hw) h2 (((hψ n).2 w hw).trans h1.symm)
    exact ⟨hinv.1.congr heq, (hψ n).1⟩
  have hψ₀_conf : IsConformalBijection ψ₀ H U := by
    have hinv := isConformalBijection_invFunOn hUo hφ₀
    have heq : EqOn ψ₀ (invFunOn φ₀ U) H := fun w hw => by
      have h1 : φ₀ (invFunOn φ₀ U w) = w := hφ₀.2.invOn_invFunOn.2 hw
      have h2 : invFunOn φ₀ U w ∈ U := hinv.2.mapsTo hw
      exact hφ₀.2.injOn (hψ₀.1.mapsTo hw) h2 ((hψ₀.2 w hw).trans h1.symm)
    exact ⟨hinv.1.congr heq, hψ₀.1⟩
  -- Define normalized half-plane maps `Φ n z := (φ n z - x n) / y n` sending `w₀ ↦ I`
  set x : ℕ → ℝ := fun n => (φ n w₀).re
  set Φ : ℕ → ℂ → ℂ := fun n z => (φ n z - (x n : ℂ)) / (y n : ℂ)
  set Ψ : ℕ → ℂ → ℂ := fun n w => ψ n ((y n : ℂ) * w + (x n : ℂ))
  have hΦ_w₀ : ∀ n, Φ n w₀ = I := fun n => by
    have hyne : ((y n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy_pos n).ne'
    have hsub : φ n w₀ - (x n : ℂ) = (y n : ℂ) * I := by
      have hre_im : φ n w₀ = ((x n : ℝ) : ℂ) + ((y n : ℝ) : ℂ) * I := (Complex.re_add_im (φ n w₀)).symm
      rw [hre_im]; ring
    simp only [Φ, hsub]
    exact mul_div_cancel_left₀ I hyne
  have hΦ_conf : ∀ n, IsConformalBijection (Φ n) (D n) H := fun n => by
    have hy0 : 0 < y n := hy_pos n
    have haff : IsConformalBijection (fun w : ℂ => (w - (x n : ℂ)) / (y n : ℂ)) H H := by
      refine ⟨fun w _ => ((differentiableAt_id.sub (differentiableAt_const _)).div_const _).differentiableWithinAt,
        ⟨fun w hw => ?_, fun w₁ _ w₂ _ h => ?_, fun w hw => ?_⟩⟩
      · show 0 < ((w - (x n : ℂ)) / (y n : ℂ)).im
        rw [div_ofReal_im, sub_im, ofReal_im, sub_zero]
        exact div_pos hw hy0
      · have hyne : ((y n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy0.ne'
        have h' := congrArg (· * (y n : ℂ)) h
        simp only [div_mul_cancel₀ _ hyne] at h'
        exact sub_left_injective h'
      · refine ⟨(y n : ℂ) * w + (x n : ℂ), ?_, ?_⟩
        · show 0 < ((y n : ℂ) * w + (x n : ℂ)).im
          simp [mul_pos hy0 hw]
        · have hyne : ((y n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy0.ne'
          field_simp [hyne]; ring
    exact ⟨haff.1.comp (hφ n).1 (hφ n).2.mapsTo, haff.2.comp (hφ n).2⟩
  have hΨ_bij : ∀ n, BijOn (Ψ n) H (D n) ∧ ∀ w ∈ H, Φ n (Ψ n w) = w := fun n => by
    have hy0 : 0 < y n := hy_pos n
    have hyne : ((y n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy0.ne'
    have haff : BijOn (fun w : ℂ => (y n : ℂ) * w + (x n : ℂ)) H H :=
      ⟨fun w hw => by show 0 < ((y n : ℂ) * w + (x n : ℂ)).im; simp [mul_pos hy0 hw],
       fun w₁ _ w₂ _ h => mul_left_cancel₀ hyne (add_right_cancel h),
       fun w hw => ⟨(w - (x n : ℂ)) / (y n : ℂ),
         by show 0 < ((w - (x n : ℂ)) / (y n : ℂ)).im; rw [div_ofReal_im, sub_im, ofReal_im, sub_zero]; exact div_pos hw hy0,
         by field_simp [hyne]; ring⟩⟩
    refine ⟨(hψ n).1.comp haff, fun w hw => ?_⟩
    simp only [Φ, Ψ]
    rw [(hψ n).2 _ (haff.mapsTo hw)]
    field_simp [hyne]; ring
  -- Disk maps `F₀ : 𝔻 → U` and `F n : 𝔻 → D n` normalized with `F(0) = w₀`, `F'(0) > 0`
  have hCayInv_conf : IsConformalBijection cayleyInv (ball (0 : ℂ) 1) H :=
    ⟨fun w hw => (differentiableAt_cayleyInv (by intro h; rw [h] at hw; norm_num at hw)).differentiableWithinAt,
     Uniformizer.bijOn_cayleyInv_ball⟩
  have hCay_conf : IsConformalBijection cayley H (ball (0 : ℂ) 1) :=
    ⟨differentiableOn_cayley_Hbar.mono QuantumZipper.H_subset_Hbar, bijOn_cayley_H⟩
  -- Base disk maps `E₀ := ψ₀ ∘ cayleyInv` and `E n := Ψ n ∘ cayleyInv` sending `0 ↦ w₀`
  set E₀ : ℂ → ℂ := ψ₀ ∘ cayleyInv
  set E : ℕ → ℂ → ℂ := fun n => Ψ n ∘ cayleyInv
  have hE₀_conf : IsConformalBijection E₀ (ball (0 : ℂ) 1) U :=
    ⟨hψ₀_conf.1.comp hCayInv_conf.1 hCayInv_conf.2.mapsTo, hψ₀_conf.2.comp hCayInv_conf.2⟩
  have hE_conf : ∀ n, IsConformalBijection (E n) (ball (0 : ℂ) 1) (D n) := fun n =>
    by
      have hΨ_conf : IsConformalBijection (Ψ n) H (D n) := by
        have hinv := isConformalBijection_invFunOn (hDo n) (hΦ_conf n)
        have heq : EqOn (Ψ n) (invFunOn (Φ n) (D n)) H := fun w hw =>
          (hΦ_conf n).2.injOn ((hΨ_bij n).1.mapsTo hw) (hinv.2.mapsTo hw)
            (((hΨ_bij n).2 w hw).trans ((hΦ_conf n).2.invOn_invFunOn.2 hw).symm)
        exact ⟨hinv.1.congr heq, (hΨ_bij n).1⟩
      exact ⟨hΨ_conf.1.comp hCayInv_conf.1 hCayInv_conf.2.mapsTo, hΨ_conf.2.comp hCayInv_conf.2⟩
  have hE₀_0 : E₀ 0 = w₀ := by simp [E₀, cayleyInv, w₀]
  have hE_0 : ∀ n, E n 0 = w₀ := fun n => by
    simp only [E, Function.comp_apply, cayleyInv, add_zero, sub_zero, div_one, mul_one]
    exact (hΦ_conf n).2.injOn ((hΨ_bij n).1.mapsTo hIH) (hw₀D n)
      (((hΨ_bij n).2 I hIH).trans (hΦ_w₀ n).symm)
  -- Rotate the disk so that `F₀'(0) > 0` and `F n'(0) > 0`
  have hE₀_dne : deriv E₀ 0 ≠ 0 :=
    Koebe.deriv_ne_zero_of_injOn isOpen_ball hE₀_conf.1 hE₀_conf.2.injOn (mem_ball_self one_pos)
  have hE_dne : ∀ n, deriv (E n) 0 ≠ 0 := fun n =>
    Koebe.deriv_ne_zero_of_injOn isOpen_ball (hE_conf n).1 (hE_conf n).2.injOn (mem_ball_self one_pos)
  set α₀ : ℂ := conj (deriv E₀ 0) / (‖deriv E₀ 0‖ : ℂ)
  set α : ℕ → ℂ := fun n => conj (deriv (E n) 0) / (‖deriv (E n) 0‖ : ℂ)
  have hα₀_norm : ‖α₀‖ = 1 := by
    simp [α₀, norm_div, Complex.norm_conj, Complex.norm_real, hE₀_dne]
  have hα_norm : ∀ n, ‖α n‖ = 1 := fun n => by
    simp [α, norm_div, Complex.norm_conj, Complex.norm_real, hE_dne n]
  have hrot_conf : ∀ {u : ℂ}, ‖u‖ = 1 → IsConformalBijection (fun ζ => u * ζ) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro u hu
    have hu0 : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; norm_num at hu
    refine ⟨(differentiable_const u |>.mul differentiable_id).differentiableOn,
      ⟨fun ζ hζ => by simpa [mem_ball_zero_iff, norm_mul, hu] using hζ,
       fun _ _ _ _ h => mul_left_cancel₀ hu0 h,
       fun ζ hζ => ⟨u⁻¹ * ζ, by simpa [mem_ball_zero_iff, norm_mul, norm_inv, hu] using hζ,
         by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]⟩⟩⟩
  set F₀ : ℂ → ℂ := fun ζ => E₀ (α₀ * ζ)
  set F : ℕ → ℂ → ℂ := fun n ζ => E n (α n * ζ)
  have hF₀_conf : IsConformalBijection F₀ (ball (0 : ℂ) 1) U :=
    ⟨hE₀_conf.1.comp (hrot_conf hα₀_norm).1 (hrot_conf hα₀_norm).2.mapsTo, hE₀_conf.2.comp (hrot_conf hα₀_norm).2⟩
  have hF_conf : ∀ n, IsConformalBijection (F n) (ball (0 : ℂ) 1) (D n) := fun n =>
    ⟨(hE_conf n).1.comp (hrot_conf (hα_norm n)).1 (hrot_conf (hα_norm n)).2.mapsTo,
     (hE_conf n).2.comp (hrot_conf (hα_norm n)).2⟩
  have hF₀_0 : F₀ 0 = w₀ := by simp [F₀, hE₀_0]
  have hF_0 : ∀ n, F n 0 = w₀ := fun n => by simp [F, hE_0 n]
  have hF₀_dpos : 0 < deriv F₀ 0 := by
    have hd1 : HasDerivAt E₀ (deriv E₀ 0) (α₀ * 0) := by
      rw [mul_zero]
      exact (hE₀_conf.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hd2 : HasDerivAt (fun ζ => α₀ * ζ) α₀ 0 := by simpa using (hasDerivAt_id 0).const_mul α₀
    have hdF : deriv F₀ 0 = deriv E₀ 0 * α₀ := (hd1.comp 0 hd2).deriv
    rw [hdF]
    have hmul : deriv E₀ 0 * α₀ = (‖deriv E₀ 0‖ : ℂ) := by
      simp only [α₀]
      rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq]
      have hn : (‖deriv E₀ 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hE₀_dne)
      field_simp [hn]
    rw [hmul]
    exact Complex.pos_iff.2 ⟨norm_pos_iff.2 hE₀_dne, rfl⟩
  have hF_dpos : ∀ n, 0 < deriv (F n) 0 := fun n => by
    have hd1 : HasDerivAt (E n) (deriv (E n) 0) (α n * 0) := by
      rw [mul_zero]
      exact ((hE_conf n).1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hd2 : HasDerivAt (fun ζ => α n * ζ) (α n) 0 := by simpa using (hasDerivAt_id 0).const_mul (α n)
    have hdF : deriv (F n) 0 = deriv (E n) 0 * α n := (hd1.comp 0 hd2).deriv
    rw [hdF]
    have hmul : deriv (E n) 0 * α n = (‖deriv (E n) 0‖ : ℂ) := by
      simp only [α]
      rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq]
      have hn : (‖deriv (E n) 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hE_dne n))
      field_simp [hn]
    rw [hmul]
    exact Complex.pos_iff.2 ⟨norm_pos_iff.2 (hE_dne n), rfl⟩
  -- Step 1: Carathéodory kernel theorem gives `F n → F₀` locally uniformly on `𝔻`, hence `F n⁻¹ → F₀⁻¹` on `U`
  have hF_lim : TendstoLocallyUniformlyOn F F₀ atTop (ball (0 : ℂ) 1) :=
    caratheodory_kernel_theorem (fun n => (hF_conf n).1) (fun n => (hF_conf n).2.injOn)
      (fun n => (hF_conf n).2.image_eq) hF_0 hF_dpos hF₀_conf.1 hF₀_conf.2.injOn
      hF₀_conf.2.image_eq hF₀_0 hF₀_dpos hker
  have hFinv_lim : TendstoLocallyUniformlyOn (fun n => invFunOn (F n) (ball (0 : ℂ) 1))
      (invFunOn F₀ (ball (0 : ℂ) 1)) atTop U :=
    tendstoLocallyUniformlyOn_inv_of_kernel hDo hUo hUD hF_conf hF₀_conf hF_lim
  -- Relate `cayley ∘ Φ n` to `α n * invFunOn (F n) (ball 0 1)` on `D n`, and `cayley ∘ φ₀` to `α₀ * invFunOn F₀`
  have hFinv_eq : ∀ n, ∀ z ∈ D n, cayley (Φ n z) = α n * invFunOn (F n) (ball (0 : ℂ) 1) z := fun n z hz => by
    set ζ := invFunOn (F n) (ball (0 : ℂ) 1) z
    have hζB : ζ ∈ ball (0 : ℂ) 1 := (isConformalBijection_invFunOn isOpen_ball (hF_conf n)).2.mapsTo hz
    have hFζ : F n ζ = z := (hF_conf n).2.invOn_invFunOn.2 hz
    have hαζ : α n * ζ ∈ ball (0 : ℂ) 1 := (hrot_conf (hα_norm n)).2.mapsTo hζB
    have h1 : Φ n z = cayleyInv (α n * ζ) := by
      rw [← hFζ]
      exact (hΨ_bij n).2 (cayleyInv (α n * ζ)) (cayleyInv_mem_H hαζ)
    rw [h1, cayley_cayleyInv (by intro h; rw [h] at hαζ; norm_num at hαζ)]
  have hF₀inv_eq : ∀ z ∈ U, cayley (φ₀ z) = α₀ * invFunOn F₀ (ball (0 : ℂ) 1) z := fun z hz => by
    set ζ := invFunOn F₀ (ball (0 : ℂ) 1) z
    have hζB : ζ ∈ ball (0 : ℂ) 1 := (isConformalBijection_invFunOn isOpen_ball hF₀_conf).2.mapsTo hz
    have hFζ : F₀ ζ = z := hF₀_conf.2.invOn_invFunOn.2 hz
    have hαζ : α₀ * ζ ∈ ball (0 : ℂ) 1 := (hrot_conf hα₀_norm).2.mapsTo hζB
    have h1 : φ₀ z = cayleyInv (α₀ * ζ) := by
      rw [← hFζ]
      exact hψ₀.2 (cayleyInv (α₀ * ζ)) (cayleyInv_mem_H hαζ)
    rw [h1, cayley_cayleyInv (by intro h; rw [h] at hαζ; norm_num at hαζ)]
  -- Step 2: Uniform lower bound `|F n⁻¹ (ψ₀ w)| > 1/2` near `ℝ`
  have hlow_near_real : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᶠ n in atTop, ∀ w ∈ H, w.im < δ₀ →
      (1 / 2 : ℝ) < ‖invFunOn (F n) (ball (0 : ℂ) 1) (ψ₀ w)‖ := by
    have hcb : closedBall (0 : ℂ) (1 / 2) ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num)
    have hKcpt : IsCompact (F₀ '' closedBall (0 : ℂ) (1 / 2)) :=
      (isCompact_closedBall (0 : ℂ) (1 / 2)).image_of_continuousOn (hF₀_conf.1.continuousOn.mono hcb)
    have hKsub : F₀ '' closedBall (0 : ℂ) (1 / 2) ⊆ U :=
      (image_mono hcb).trans hF₀_conf.2.image_eq.subset
    obtain ⟨ε, hε, hthick⟩ := hKcpt.exists_thickening_subset_open hUo hKsub
    set K₀ := cthickening (ε / 2) (F₀ '' closedBall (0 : ℂ) (1 / 2))
    have hK₀_cpt : IsCompact K₀ := hKcpt.cthickening
    have hK₀_sub : K₀ ⊆ U := (cthickening_subset_thickening' hε (half_lt_self hε) _).trans hthick
    have hφK_cpt : IsCompact (φ₀ '' K₀) :=
      hK₀_cpt.image_of_continuousOn (hφ₀.1.continuousOn.mono hK₀_sub)
    have hφK_ne : (φ₀ '' K₀).Nonempty := by
      refine ⟨φ₀ w₀, w₀, ?_, rfl⟩
      rw [← hF₀_0]
      exact mem_cthickening_of_dist_le _ _ _ _ ⟨0, mem_closedBall_self (by norm_num), rfl⟩
        (by rw [dist_self]; positivity)
    obtain ⟨p, hp, hpmin⟩ := hφK_cpt.exists_isMinOn hφK_ne Complex.continuous_im.continuousOn
    have hpH : p ∈ H := by
      obtain ⟨z, hz, rfl⟩ := hp
      exact hφ₀.2.mapsTo (hK₀_sub hz)
    refine ⟨p.im, hpH, ?_⟩
    have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hF_lim
      (closedBall 0 (1 / 2)) hcb (isCompact_closedBall 0 (1 / 2))
    filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hunif) (ε / 2) (half_pos hε)] with n hn w hwH hwim
    by_contra hle
    push_neg at hle
    set ζ := invFunOn (F n) (ball (0 : ℂ) 1) (ψ₀ w)
    have hζcb : ζ ∈ closedBall (0 : ℂ) (1 / 2) := by rwa [mem_closedBall_zero_iff]
    have hFζ : F n ζ = ψ₀ w := (hF_conf n).2.invOn_invFunOn.2 (hUD n (hψ₀.1.mapsTo hwH))
    have hdist : dist (F n ζ) (F₀ ζ) < ε / 2 := by
      rw [dist_comm]; exact hn ζ hζcb
    have hmemK₀ : ψ₀ w ∈ K₀ := by
      rw [← hFζ]
      exact mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem F₀ hζcb) hdist.le
    have hwmem : w ∈ φ₀ '' K₀ := ⟨ψ₀ w, hmemK₀, hψ₀.2 w hwH⟩
    have hle' : p.im ≤ w.im := hpmin hwmem
    linarith
  -- Step 3: Prove `α n → α₀` by compactness of `S¹`, Schwarz reflection, Montel, and Hurwitz!
  have hα_lim : Tendsto α atTop (𝓝 α₀) := by
    have hsphere : ∀ n, α n ∈ sphere (0 : ℂ) 1 := fun n => by
      rw [mem_sphere_zero_iff_norm]; exact hα_norm n
    have hcpt : IsCompact (sphere (0 : ℂ) 1) := isCompact_sphere (0 : ℂ) 1
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push_neg at hnot
    obtain ⟨ε₀, hε₀, hfreq⟩ := hnot
    have hfreq' : ∃ᶠ n in atTop, ε₀ ≤ dist (α n) α₀ := by
      rw [Filter.frequently_atTop]; exact hfreq
    obtain ⟨σ, hσ, hσε⟩ := extraction_of_frequently_atTop hfreq'
    obtain ⟨αs, hαs_mem, τ, hτ, hα_sub⟩ := hcpt.tendsto_subseq (fun k => hsphere (σ k))
    set sub : ℕ → ℕ := σ ∘ τ
    have hsub : StrictMono sub := hσ.comp hτ
    have hα_sub' : Tendsto (fun k => α (sub k)) atTop (𝓝 αs) := hα_sub
    have hαs_ne : αs ≠ α₀ := by
      intro heq
      rw [heq] at hα_sub'
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hα_sub') ε₀ hε₀
      exact (not_lt.2 (hσε (τ N))) (hN N le_rfl)
    have hαs_norm : ‖αs‖ = 1 := by rwa [mem_sphere_zero_iff_norm] at hαs_mem
    have hα₀_ne : α₀ ≠ 0 := fun h => by rw [h, norm_zero] at hα₀_norm; norm_num at hα₀_norm
    set u : ℂ := αs * α₀⁻¹
    have hu_norm : ‖u‖ = 1 := by simp [u, norm_mul, norm_inv, hαs_norm, hα₀_norm]
    -- Show `u * cayley t ≠ 1` for every `t : ℝ`, contradicting `αs ≠ α₀`!
    have hu_ne_one : ∀ t : ℝ, u * cayley (t : ℂ) ≠ 1 := by
      intro t
      obtain ⟨δ₀, hδ₀, hlow⟩ := hlow_near_real
      set R : ℝ := |t| + 1
      have hR : 0 < R := by positivity
      set δ : ℝ := min (1 / 2) δ₀
      have hδ : 0 < δ := lt_min (by norm_num) hδ₀
      have hball_sub : ball (t : ℂ) δ ⊆ ball (0 : ℂ) R := fun z hz => by
        rw [mem_ball_zero_iff]
        rw [mem_ball] at hz
        have h1 := norm_le_insert' z (t : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs] at h1
        have h2 : ‖z - (t : ℂ)‖ < δ := by rwa [← dist_eq_norm]
        have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
        linarith
      -- For large `k`, `G k := cayley ∘ schwarzReflect (scaled gExt (sub k))` is holomorphic, bounded by `2`, and omits `1` on `B(t, δ)`
      have hev_k : ∀ᶠ k in atTop,
          ContinuousOn (gExt (sub k)) (Hbar ∩ ball (0 : ℂ) R) ∧
          EqOn (gExt (sub k)) (φ (sub k) ∘ ψ₀) (H ∩ ball (0 : ℂ) R) ∧
          (∀ z ∈ ball (0 : ℂ) R, z.im = 0 → (gExt (sub k) z).im = 0) ∧
          (∀ w ∈ H, w.im < δ₀ → (1 / 2 : ℝ) < ‖invFunOn (F (sub k)) (ball (0 : ℂ) 1) (ψ₀ w)‖) := by
        filter_upwards [hsub.tendsto_atTop.eventually (hgExt R hR),
          hsub.tendsto_atTop.eventually hlow] with k hk1 hk2
        exact ⟨hk1.1, hk1.2.1, hk1.2.2.1, hk2⟩
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev_k
      -- Define reflected holomorphic extensions on `B(t, δ)` for `j ↦ sub (j + N)`
      set idx : ℕ → ℕ := fun j => sub (j + N)
      have hidx_mono : StrictMono idx := hsub.comp (fun _ _ hab => Nat.add_lt_add_right hab N)
      set fRefl : ℕ → ℂ → ℂ := fun j z =>
        schwarzReflect (fun w => (gExt (idx j) w - (x (idx j) : ℂ)) / (y (idx j) : ℂ)) z
      set HRefl : ℕ → ℂ → ℂ := fun j z => cayley (fRefl j z)
      have hRefl_holo : ∀ j, DifferentiableOn ℂ (fRefl j) (ball (t : ℂ) δ) ∧
          EqOn (fRefl j) (fun w => Φ (idx j) (ψ₀ w)) (H ∩ ball (t : ℂ) δ) ∧
          (∀ z ∈ ball (t : ℂ) δ, fRefl j (conj z) = conj (fRefl j z)) ∧
          (∀ z ∈ ball (t : ℂ) δ, z.im = 0 → (fRefl j z).im = 0) := by
        intro j
        obtain ⟨hgc, hgeq, hgreal, -⟩ := hN (j + N) (Nat.le_add_left N j)
        set g' : ℂ → ℂ := fun w => (gExt (idx j) w - (x (idx j) : ℂ)) / (y (idx j) : ℂ)
        have hg'd : DifferentiableOn ℂ g' (H ∩ ball (t : ℂ) δ) := by
          have hd : DifferentiableOn ℂ (fun w => Φ (idx j) (ψ₀ w)) (H ∩ ball (t : ℂ) δ) :=
            ((hΦ_conf (idx j)).1.comp hψ₀_conf.1 fun w hw => hUD _ (hψ₀.1.mapsTo hw)).mono inter_subset_left
          refine hd.congr fun w hw => ?_
          have h1 := hgeq ⟨hw.1, hball_sub hw.2⟩
          simp only [g', Φ, Function.comp_apply, idx, h1]
        have hg'c : ContinuousOn g' (Hbar ∩ ball (t : ℂ) δ) :=
          ((hgc.mono (inter_subset_inter_right Hbar hball_sub)).sub continuousOn_const).div_const _
        have hg'r : ∀ z ∈ ball (t : ℂ) δ, z.im = 0 → (g' z).im = 0 := fun z hz hzim => by
          have hr := hgreal z (hball_sub hz) hzim
          simp [g', div_ofReal_im, idx, hr]
        obtain ⟨G, hGd, hGeq, hGconj⟩ := exists_reflection_extension hg'd hg'c hg'r
        have hGe : EqOn (fRefl j) G (ball (t : ℂ) δ) := fun z hz => by
          unfold fRefl schwarzReflect
          split_ifs with him
          · exact (hGeq ⟨him, hz⟩).symm
          · have hcz : conj z ∈ Hbar ∩ ball (t : ℂ) δ :=
              ⟨by simp [Hbar]; linarith, conj_mem_ball_ofReal hz⟩
            change conj (g' (conj z)) = G z
            rw [← hGeq hcz, hGconj z hz, conj_conj]
        refine ⟨hGd.congr hGe, fun w hw => ?_, fun z hz => ?_, fun z hz hzim => ?_⟩
        · rw [hGe hw.2, hGeq ⟨QuantumZipper.H_subset_Hbar hw.1, hw.2⟩]
          have h1 := hgeq ⟨hw.1, hball_sub hw.2⟩
          simp only [g', Φ, Function.comp_apply, idx, h1]
        · rw [hGe (conj_mem_ball_ofReal hz), hGconj z hz, ← hGe hz]
        · rw [hGe hz, hGeq ⟨by simp [Hbar, hzim], hz⟩]
          exact hg'r z hz hzim
      have hHRefl_props : ∀ j,
          DifferentiableOn ℂ (HRefl j) (ball (t : ℂ) δ) ∧
          (∀ z ∈ ball (t : ℂ) δ, ‖HRefl j z‖ ≤ 2) ∧
          (∀ z ∈ ball (t : ℂ) δ, HRefl j z ≠ 1) := by
        intro j
        obtain ⟨-, -, -, hlowj⟩ := hN (j + N) (Nat.le_add_left N j)
        obtain ⟨hfd, hfeq, hfconj, hfreal⟩ := hRefl_holo j
        have hne_negI : ∀ z ∈ ball (t : ℂ) δ, fRefl j z + I ≠ 0 := by
          intro z hz
          rcases lt_trichotomy 0 z.im with him | him | him
          · have h1 : fRefl j z = Φ (idx j) (ψ₀ z) := hfeq ⟨him, hz⟩
            rw [h1]
            exact add_I_ne_zero_of_im_nonneg (le_of_lt ((hΦ_conf (idx j)).2.mapsTo
              (hUD _ (hψ₀.1.mapsTo him))))
          · have h1 : (fRefl j z).im = 0 := hfreal z hz him.symm
            exact add_I_ne_zero_of_im_nonneg (le_of_eq h1.symm)
          · have hczH : conj z ∈ H := by show 0 < (conj z).im; simp [him]
            have hcz_im : (conj z).im < δ₀ := by
              have h1 : |(conj z).im| < δ := by
                have h2 : ‖conj z - (t : ℂ)‖ < δ := by rw [← dist_eq_norm]; exact mem_ball.1 (conj_mem_ball_ofReal hz)
                have h3 : |(conj z - (t : ℂ)).im| ≤ ‖conj z - (t : ℂ)‖ := Complex.abs_im_le_norm _
                simpa using h3.trans_lt h2
              exact (le_abs_self _).trans_lt (h1.trans_le (min_le_right _ _))
            have hlowz := hlowj (conj z) hczH hcz_im
            have h1 : fRefl j (conj z) = Φ (idx j) (ψ₀ (conj z)) :=
              hfeq ⟨hczH, conj_mem_ball_ofReal hz⟩
            have hneI : fRefl j (conj z) ≠ I := by
              intro hI
              have h0 : cayley (Φ (idx j) (ψ₀ (conj z))) = 0 := by rw [← h1, hI]; simp [cayley]
              rw [hFinv_eq (idx j) (ψ₀ (conj z)) (hUD _ (hψ₀.1.mapsTo hczH))] at h0
              have hn0 : ‖invFunOn (F (idx j)) (ball (0 : ℂ) 1) (ψ₀ (conj z))‖ = 0 := by
                have := congrArg norm h0
                simpa [norm_mul, hα_norm (idx j)] using this
              linarith
            intro hnegI
            apply hneI
            have h2 : fRefl j z = -I := eq_neg_of_add_eq_zero_left hnegI
            rw [hfconj z hz, h2]
            simp
        refine ⟨fun z hz => (differentiableAt_cayley (hne_negI z hz)).differentiableWithinAt.comp
            z (hfd z hz) (mapsTo_univ _ _),
          fun z hz => ?_, fun z hz => cayley_ne_one (hne_negI z hz)⟩
        rcases lt_trichotomy 0 z.im with him | him | him
        · have h1 : HRefl j z = cayley (Φ (idx j) (ψ₀ z)) := by simp [HRefl, hfeq ⟨him, hz⟩]
          rw [h1]
          have hlt : ‖cayley (Φ (idx j) (ψ₀ z))‖ < 1 :=
            mem_ball_zero_iff.1 (cayley_mem_ball ((hΦ_conf (idx j)).2.mapsTo
              (hUD _ (hψ₀.1.mapsTo him))))
          linarith
        · have h1 : (fRefl j z).im = 0 := hfreal z hz him.symm
          have hnorm1 : ‖cayley (fRefl j z)‖ = 1 := by
            have := one_sub_sq_norm_cayley (fRefl j z) (hne_negI z hz)
            rw [h1, mul_zero, zero_div] at this
            have hsq : ‖cayley (fRefl j z)‖ ^ 2 = 1 := by linarith
            nlinarith [norm_nonneg (cayley (fRefl j z))]
          simp only [HRefl, hnorm1]; norm_num
        · have hczH : conj z ∈ H := by show 0 < (conj z).im; simp [him]
          have hcz_im : (conj z).im < δ₀ := by
            have h1 : |(conj z).im| < δ := by
              have h2 : ‖conj z - (t : ℂ)‖ < δ := by rw [← dist_eq_norm]; exact mem_ball.1 (conj_mem_ball_ofReal hz)
              have h3 : |(conj z - (t : ℂ)).im| ≤ ‖conj z - (t : ℂ)‖ := Complex.abs_im_le_norm _
              simpa using h3.trans_lt h2
            exact (le_abs_self _).trans_lt (h1.trans_le (min_le_right _ _))
          have hlowz : (1 / 2 : ℝ) < ‖invFunOn (F (idx j)) (ball (0 : ℂ) 1) (ψ₀ (conj z))‖ :=
            hlowj (conj z) hczH hcz_im
          have h1 : fRefl j (conj z) = Φ (idx j) (ψ₀ (conj z)) :=
            hfeq ⟨hczH, conj_mem_ball_ofReal hz⟩
          have hnorm_conj : ‖cayley (fRefl j (conj z))‖ =
              ‖invFunOn (F (idx j)) (ball (0 : ℂ) 1) (ψ₀ (conj z))‖ := by
            rw [h1, hFinv_eq (idx j) _ (hUD _ (hψ₀.1.mapsTo hczH)), norm_mul, hα_norm, one_mul]
          have hinv_norm : ‖HRefl j z‖ * ‖cayley (fRefl j (conj z))‖ = 1 := by
            have hfc := hfconj z hz
            have hnum : ‖fRefl j z - I‖ = ‖fRefl j (conj z) + I‖ := by
              rw [hfc, ← Complex.norm_conj]
              simp [sub_eq_add_neg]
            have hden : ‖fRefl j z + I‖ = ‖fRefl j (conj z) - I‖ := by
              rw [hfc, ← Complex.norm_conj]
              simp [sub_eq_add_neg]
            have hne1 : ‖fRefl j z + I‖ ≠ 0 := norm_ne_zero_iff.2 (hne_negI z hz)
            have hpos_conj : 0 < (fRefl j (conj z)).im := by
              rw [h1]
              exact (hΦ_conf (idx j)).2.mapsTo (hUD _ (hψ₀.1.mapsTo hczH))
            have hne2 : ‖fRefl j (conj z) + I‖ ≠ 0 :=
              norm_ne_zero_iff.2 (add_I_ne_zero_of_im_nonneg hpos_conj.le)
            simp only [HRefl, cayley, norm_div]
            rw [hden] at hne1
            rw [hnum, hden]
            field_simp [hne1, hne2]
          rw [hnorm_conj] at hinv_norm
          have hgt0 : 0 < ‖invFunOn (F (idx j)) (ball (0 : ℂ) 1) (ψ₀ (conj z))‖ := by linarith
          have hle2 : ‖HRefl j z‖ ≤ 2 := by
            have hmul2 : ‖HRefl j z‖ * (1 / 2) ≤ 1 := by
              have hle' : ‖HRefl j z‖ * (1 / 2) ≤ ‖HRefl j z‖ * ‖invFunOn (F (idx j)) (ball (0 : ℂ) 1) (ψ₀ (conj z))‖ :=
                mul_le_mul_of_nonneg_left hlowz.le (norm_nonneg _)
              linarith
            linarith
          exact hle2
      -- Apply Montel on `B(t, δ)`!
      obtain ⟨ρ, fLim, hρ, hfLim_d, hfLim⟩ := montel isOpen_ball
        (fun j => (hHRefl_props j).1) (fun K hK _ => ⟨2, fun j z hz => (hHRefl_props j).2.1 z (hK hz)⟩)
      -- On `B(t, δ) ∩ H`, `HRefl (ρ m) w → u * cayley w`!
      have hEq_upper : EqOn fLim (fun w => u * cayley w) (H ∩ ball (t : ℂ) δ) := by
        intro w ⟨hwH, hwB⟩
        have h1 : Tendsto (fun m => HRefl (ρ m) w) atTop (𝓝 (fLim w)) :=
          hfLim.tendsto_at hwB
        have h2 : Tendsto (fun m => HRefl (ρ m) w) atTop (𝓝 (u * cayley w)) := by
          have heq : ∀ m, HRefl (ρ m) w =
              α (idx (ρ m)) * invFunOn (F (idx (ρ m))) (ball (0 : ℂ) 1) (ψ₀ w) := fun m => by
            simp only [HRefl, (hRefl_holo (ρ m)).2.1 ⟨hwH, hwB⟩]
            exact hFinv_eq (idx (ρ m)) (ψ₀ w) (hUD _ (hψ₀.1.mapsTo hwH))
          simp_rw [heq]
          have ht1 : Tendsto (fun m => α (idx (ρ m))) atTop (𝓝 αs) :=
            hα_sub'.comp ((show StrictMono (fun j => j + N) from fun _ _ hab => Nat.add_lt_add_right hab N).comp hρ).tendsto_atTop
          have ht2 : Tendsto (fun m => invFunOn (F (idx (ρ m))) (ball (0 : ℂ) 1) (ψ₀ w))
              atTop (𝓝 (invFunOn F₀ (ball (0 : ℂ) 1) (ψ₀ w))) :=
            (hFinv_lim.tendsto_at (hψ₀.1.mapsTo hwH)).comp (hidx_mono.comp hρ).tendsto_atTop
          have hlim_prod := ht1.mul ht2
          have hval : αs * invFunOn F₀ (ball (0 : ℂ) 1) (ψ₀ w) = u * cayley w := by
            have h3 := hF₀inv_eq (ψ₀ w) (hψ₀.1.mapsTo hwH)
            rw [hψ₀.2 w hwH] at h3
            have h4 : invFunOn F₀ (ball (0 : ℂ) 1) (ψ₀ w) = α₀⁻¹ * cayley w := by
              rw [h3, ← mul_assoc, inv_mul_cancel₀ hα₀_ne, one_mul]
            rw [h4, ← mul_assoc]
          rwa [hval] at hlim_prod
        exact tendsto_nhds_unique h1 h2
      -- By analytic identity theorem on the connected ball `B(t, δ)`, `fLim = u * cayley` on ALL of `B(t, δ)`!
      have h_ne_negI_B : ∀ z ∈ ball (t : ℂ) δ, z + I ≠ 0 := fun z hz => by
        intro h0
        have hzI : z = -I := eq_neg_of_add_eq_zero_left h0
        rw [hzI, mem_ball, dist_eq_norm] at hz
        have him : |(-I - (t : ℂ)).im| ≤ ‖-I - (t : ℂ)‖ := Complex.abs_im_le_norm _
        have h1 : |(-I - (t : ℂ)).im| = 1 := by simp
        have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
        linarith
      have hu_cay_d : DifferentiableOn ℂ (fun w => u * cayley w) (ball (t : ℂ) δ) :=
        fun z hz => ((differentiableAt_const u).mul (differentiableAt_cayley (h_ne_negI_B z hz))).differentiableWithinAt
      have hEq_ball : EqOn fLim (fun w => u * cayley w) (ball (t : ℂ) δ) := by
        have hp : (t : ℂ) + (δ / 2 : ℝ) * I ∈ H ∩ ball (t : ℂ) δ := by
          refine ⟨show 0 < ((t : ℂ) + (δ / 2 : ℝ) * I).im by simp [half_pos hδ], ?_⟩
          rw [mem_ball, dist_eq_norm]
          simp [abs_of_pos hδ, half_lt_self hδ]
        have hop : IsOpen (H ∩ ball (t : ℂ) δ) := isOpen_H.inter isOpen_ball
        have hev : fLim =ᶠ[𝓝 ((t : ℂ) + (δ / 2 : ℝ) * I)] fun w => u * cayley w :=
          Filter.eventuallyEq_of_mem (hop.mem_nhds hp) hEq_upper
        exact (hfLim_d.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
          (hu_cay_d.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected hp.2 hev
      -- Now apply Hurwitz at `z₀ = t`!
      intro h1
      have hft : fLim (t : ℂ) = 1 := (hEq_ball (mem_ball_self hδ)).trans h1
      have hnc : ¬ ∀ᶠ z in 𝓝 (t : ℂ), fLim z = 1 := by
        intro hev
        obtain ⟨r', hr', hr'eq⟩ := Metric.eventually_nhds_iff.1 hev
        set z' : ℂ := (t : ℂ) + (min (r' / 2) (δ / 2) : ℝ) * I
        have hz'B : z' ∈ ball (t : ℂ) δ := by
          rw [mem_ball, dist_eq_norm]
          have hpos : 0 < min (r' / 2) (δ / 2) := lt_min (half_pos hr') (half_pos hδ)
          simp only [z', add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le,
            Complex.norm_I, mul_one]
          exact (min_le_right _ _).trans_lt (half_lt_self hδ)
        have hz'r : dist z' (t : ℂ) < r' := by
          rw [dist_eq_norm]
          have hpos : 0 < min (r' / 2) (δ / 2) := lt_min (half_pos hr') (half_pos hδ)
          simp only [z', add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le,
            Complex.norm_I, mul_one]
          exact (min_le_left _ _).trans_lt (half_lt_self hr')
        have hz'H : z' ∈ H := by
          show 0 < z'.im
          simp [z', lt_min (half_pos hr') (half_pos hδ)]
        have hval1 : fLim z' = 1 := hr'eq hz'r
        rw [hEq_ball hz'B] at hval1
        have hlt1 : ‖u * cayley z'‖ < 1 := by
          rw [norm_mul, hu_norm, one_mul]
          exact mem_ball_zero_iff.1 (cayley_mem_ball hz'H)
        dsimp only at hval1
        rw [hval1, norm_one] at hlt1
        exact lt_irrefl 1 hlt1
      have hhur := hurwitz_eventually_exists_eq isOpen_ball (fun m => (hHRefl_props (ρ m)).1)
        hfLim (mem_ball_self hδ) hft hnc hδ
      obtain ⟨m, z, hzB, -, hzm⟩ := hhur.exists
      exact (hHRefl_props (ρ m)).2.2 z hzB hzm
    have hu1 : u = 1 := eqOn_id_of_rot_ne_one hu_norm hu_ne_one
    apply hαs_ne
    have hmul := congrArg (· * α₀) hu1
    simpa [u, mul_assoc, inv_mul_cancel₀ hα₀_ne] using hmul
  -- Step 4: Now `cayley ∘ Φ n → cayley ∘ φ₀` locally uniformly on `U`, hence `Φ n → φ₀` locally uniformly on `U`!
  have hCayΦ_lim : TendstoLocallyUniformlyOn (fun n z => cayley (Φ n z)) (fun z => cayley (φ₀ z))
      atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hUo]
    intro K hKU hKc
    have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hUo).1 hFinv_lim K hKU hKc
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    have hbd1 : ∀ z ∈ K, ‖invFunOn F₀ (ball (0 : ℂ) 1) z‖ ≤ 1 := fun z hz =>
      le_of_lt (mem_ball_zero_iff.1 ((isConformalBijection_invFunOn isOpen_ball hF₀_conf).2.mapsTo (hKU hz)))
    filter_upwards [eventually_atTop.2 ((Metric.tendsto_atTop.1 hα_lim) (ε / 2) (half_pos hε)),
      hunif (ε / 2) (half_pos hε)] with n hαn hfn z hz
    rw [hFinv_eq n z (hUD n (hKU hz)), hF₀inv_eq z (hKU hz), dist_eq_norm]
    have hsplit : α₀ * invFunOn F₀ (ball (0 : ℂ) 1) z - α n * invFunOn (F n) (ball (0 : ℂ) 1) z =
        (α₀ - α n) * invFunOn F₀ (ball (0 : ℂ) 1) z +
          α n * (invFunOn F₀ (ball (0 : ℂ) 1) z - invFunOn (F n) (ball (0 : ℂ) 1) z) := by ring
    rw [hsplit]
    calc ‖(α₀ - α n) * invFunOn F₀ (ball (0 : ℂ) 1) z +
            α n * (invFunOn F₀ (ball (0 : ℂ) 1) z - invFunOn (F n) (ball (0 : ℂ) 1) z)‖
        ≤ ‖(α₀ - α n) * invFunOn F₀ (ball (0 : ℂ) 1) z‖ +
            ‖α n * (invFunOn F₀ (ball (0 : ℂ) 1) z - invFunOn (F n) (ball (0 : ℂ) 1) z)‖ := norm_add_le _ _
      _ = ‖α₀ - α n‖ * ‖invFunOn F₀ (ball (0 : ℂ) 1) z‖ +
            1 * ‖invFunOn F₀ (ball (0 : ℂ) 1) z - invFunOn (F n) (ball (0 : ℂ) 1) z‖ := by
          rw [norm_mul, norm_mul, hα_norm n]
      _ ≤ ‖α₀ - α n‖ * 1 + ‖invFunOn F₀ (ball (0 : ℂ) 1) z - invFunOn (F n) (ball (0 : ℂ) 1) z‖ := by
          rw [one_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (hbd1 z hz) (norm_nonneg _)) le_rfl
      _ < ε / 2 + ε / 2 := by
          rw [mul_one, ← dist_eq_norm, dist_comm, ← dist_eq_norm]
          exact add_lt_add hαn (hfn z hz)
      _ = ε := add_halves ε
  have hΦ_lim : TendstoLocallyUniformlyOn Φ φ₀ atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hUo]
    intro K hKU hKc
    have hKimg : IsCompact (cayley '' (φ₀ '' K)) :=
      (hKc.image_of_continuousOn (hφ₀.1.continuousOn.mono hKU)).image_of_continuousOn
        (hCay_conf.1.continuousOn.mono (image_mono hKU |>.trans hφ₀.2.image_eq.subset))
    have hKsub : cayley '' (φ₀ '' K) ⊆ ball (0 : ℂ) 1 := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact cayley_mem_ball (hφ₀.2.mapsTo (hKU hz))
    obtain ⟨δ, hδ, hδB⟩ := hKimg.exists_thickening_subset_open isOpen_ball hKsub
    set L := cthickening (δ / 2) (cayley '' (φ₀ '' K))
    have hLcpt : IsCompact L := hKimg.cthickening
    have hLsub : L ⊆ {w : ℂ | w ≠ 1} := fun w hw h1 => by
      have hwB : w ∈ ball (0 : ℂ) 1 :=
        hδB (cthickening_subset_thickening' hδ (half_lt_self hδ) _ hw)
      rw [h1] at hwB; norm_num at hwB
    have huc : UniformContinuousOn cayleyInv L :=
      hLcpt.uniformContinuousOn_of_continuous (continuousOn_cayleyInv.mono hLsub)
    rw [Metric.uniformContinuousOn_iff] at huc
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨η, hη, hηuc⟩ := huc ε hε
    have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hUo).1 hCayΦ_lim K hKU hKc
    filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hunif) (min η (δ / 2))
      (lt_min hη (half_pos hδ))] with n hn z hz
    have hw1 : cayley (φ₀ z) ∈ L :=
      mem_cthickening_of_dist_le _ _ _ _ ⟨φ₀ z, ⟨z, hz, rfl⟩, rfl⟩ (by rw [dist_self]; positivity)
    have hdist : dist (cayley (φ₀ z)) (cayley (Φ n z)) < min η (δ / 2) := hn z hz
    have hw2 : cayley (Φ n z) ∈ L :=
      mem_cthickening_of_dist_le _ _ _ _ ⟨φ₀ z, ⟨z, hz, rfl⟩, rfl⟩
        (by rw [dist_comm]; exact (hdist.trans_le (min_le_right _ _)).le)
    have he1 : cayleyInv (cayley (φ₀ z)) = φ₀ z :=
      cayleyInv_cayley (add_I_ne_zero_of_im_nonneg (le_of_lt (hφ₀.2.mapsTo (hKU hz))))
    have he2 : cayleyInv (cayley (Φ n z)) = Φ n z :=
      cayleyInv_cayley (add_I_ne_zero_of_im_nonneg (le_of_lt ((hΦ_conf n).2.mapsTo (hUD n (hKU hz)))))
    rw [← he1, ← he2]
    exact hηuc _ hw1 _ hw2 (hdist.trans_le (min_le_left _ _))
  -- Step 5: Schwarz reflection on `Hbar ∩ ball 0 R` gives `((gExt n - x n) / y n) → id` locally uniformly on `Hbar ∩ ball 0 R`!
  have hgExt_Φ_lim : ∀ R : ℝ, 0 < R →
      TendstoLocallyUniformlyOn (fun n z => (gExt n z - (x n : ℂ)) / (y n : ℂ))
        id atTop (Hbar ∩ ball (0 : ℂ) R) := by
    intro R hR
    have hloc : ∀ p ∈ Hbar ∩ ball (0 : ℂ) R, ∃ V ∈ 𝓝[Hbar ∩ ball (0 : ℂ) R] p,
        TendstoUniformlyOn (fun n z => (gExt n z - (x n : ℂ)) / (y n : ℂ)) id atTop V := by
      intro p hp_mem
      rcases lt_or_eq_of_le (show (0 : ℝ) ≤ p.im from hp_mem.1) with hpH | hp0
      · -- Interior point `p ∈ H ∩ ball 0 R`
        have hop : IsOpen (H ∩ ball (0 : ℂ) R) := isOpen_H.inter isOpen_ball
        obtain ⟨r, hr, hcb⟩ := Metric.isOpen_iff.1 hop p ⟨hpH, hp_mem.2⟩
        set B' := closedBall p (r / 2)
        have hB'sub : B' ⊆ H ∩ ball (0 : ℂ) R :=
          (closedBall_subset_ball (half_lt_self hr)).trans hcb
        have hB'nhds : B' ∈ 𝓝[Hbar ∩ ball (0 : ℂ) R] p :=
          nhdsWithin_le_nhds (closedBall_mem_nhds p (half_pos hr))
        refine ⟨B', hB'nhds, ?_⟩
        have hψK : IsCompact (ψ₀ '' B') :=
          (isCompact_closedBall p (r / 2)).image_of_continuousOn
            (hψ₀_conf.1.continuousOn.mono (hB'sub.trans inter_subset_left))
        have hψKsub : ψ₀ '' B' ⊆ U :=
          (image_mono (hB'sub.trans inter_subset_left)).trans hψ₀.1.image_eq.subset
        have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hUo).1 hΦ_lim (ψ₀ '' B') hψKsub hψK
        rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
        intro ε hε
        filter_upwards [hunif ε hε, hgExt R hR] with n hn hg z hz
        have h1 : gExt n z = φ n (ψ₀ z) := hg.2.1 (hB'sub hz)
        have h2 : φ₀ (ψ₀ z) = z := hψ₀.2 z (hB'sub hz).1
        have h3 := hn (ψ₀ z) ⟨z, hz, rfl⟩
        simpa only [id_eq, Φ, h1, h2] using h3
      · -- Real boundary point `p ∈ ℝ ∩ ball 0 R`
        set t : ℝ := p.re
        have hp_eq : p = (t : ℂ) := Complex.ext rfl (by simp [hp0.symm])
        obtain ⟨δ₀, hδ₀, hlow⟩ := hlow_near_real
        obtain ⟨r₁, hr₁, hr₁B⟩ := Metric.isOpen_iff.1 isOpen_ball p hp_mem.2
        set δ : ℝ := min (min r₁ (1 / 2)) δ₀
        have hδ : 0 < δ := lt_min (lt_min hr₁ (by norm_num)) hδ₀
        have hball_sub : ball (t : ℂ) δ ⊆ ball (0 : ℂ) R :=
          (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans (by rwa [← hp_eq])
        set V : Set ℂ := Hbar ∩ closedBall (t : ℂ) (δ / 2)
        have hVnhds : V ∈ 𝓝[Hbar ∩ ball (0 : ℂ) R] p := by
          rw [hp_eq]
          refine mem_nhdsWithin.2 ⟨ball (t : ℂ) (δ / 2), isOpen_ball, mem_ball_self (half_pos hδ), ?_⟩
          rintro z ⟨hzb, hzH, -⟩
          exact ⟨hzH, ball_subset_closedBall hzb⟩
        refine ⟨V, hVnhds, ?_⟩
        obtain ⟨N, hN⟩ := eventually_atTop.1 ((hgExt R hR).and hlow)
        set fR : ℕ → ℂ → ℂ := fun j z =>
          schwarzReflect (fun w => (gExt (j + N) w - (x (j + N) : ℂ)) / (y (j + N) : ℂ)) z
        set HR : ℕ → ℂ → ℂ := fun j z => cayley (fR j z)
        have hfR_holo : ∀ j, DifferentiableOn ℂ (fR j) (ball (t : ℂ) δ) ∧
            EqOn (fR j) (fun w => (gExt (j + N) w - (x (j + N) : ℂ)) / (y (j + N) : ℂ))
              (Hbar ∩ ball (t : ℂ) δ) ∧
            EqOn (fR j) (fun w => Φ (j + N) (ψ₀ w)) (H ∩ ball (t : ℂ) δ) ∧
            (∀ z ∈ ball (t : ℂ) δ, fR j (conj z) = conj (fR j z)) ∧
            (∀ z ∈ ball (t : ℂ) δ, z.im = 0 → (fR j z).im = 0) := by
          intro j
          obtain ⟨⟨hgc, hgeq, hgreal, -⟩, -⟩ := hN (j + N) (Nat.le_add_left N j)
          set g' : ℂ → ℂ := fun w => (gExt (j + N) w - (x (j + N) : ℂ)) / (y (j + N) : ℂ)
          have hg'd : DifferentiableOn ℂ g' (H ∩ ball (t : ℂ) δ) := by
            have hd : DifferentiableOn ℂ (fun w => Φ (j + N) (ψ₀ w)) (H ∩ ball (t : ℂ) δ) :=
              ((hΦ_conf (j + N)).1.comp hψ₀_conf.1 fun w hw => hUD _ (hψ₀.1.mapsTo hw)).mono inter_subset_left
            refine hd.congr fun w hw => ?_
            have h1 := hgeq ⟨hw.1, hball_sub hw.2⟩
            simp only [g', Φ, Function.comp_apply, h1]
          have hg'c : ContinuousOn g' (Hbar ∩ ball (t : ℂ) δ) :=
            ((hgc.mono (inter_subset_inter_right Hbar hball_sub)).sub continuousOn_const).div_const _
          have hg'r : ∀ z ∈ ball (t : ℂ) δ, z.im = 0 → (g' z).im = 0 := fun z hz hzim => by
            have hr := hgreal z (hball_sub hz) hzim
            simp [g', div_ofReal_im, hr]
          obtain ⟨G, hGd, hGeq, hGconj⟩ := exists_reflection_extension hg'd hg'c hg'r
          have hGe : EqOn (fR j) G (ball (t : ℂ) δ) := fun z hz => by
            unfold fR schwarzReflect
            split_ifs with him
            · exact (hGeq ⟨him, hz⟩).symm
            · have hcz : conj z ∈ Hbar ∩ ball (t : ℂ) δ :=
                ⟨by simp [Hbar]; linarith, conj_mem_ball_ofReal hz⟩
              change conj (g' (conj z)) = G z
              rw [← hGeq hcz, hGconj z hz, conj_conj]
          refine ⟨hGd.congr hGe, fun w hw => by rw [hGe hw.2, hGeq hw],
            fun w hw => by
              rw [hGe hw.2, hGeq ⟨QuantumZipper.H_subset_Hbar hw.1, hw.2⟩]
              have h1 := hgeq ⟨hw.1, hball_sub hw.2⟩
              simp only [g', Φ, Function.comp_apply, h1],
            fun z hz => by rw [hGe (conj_mem_ball_ofReal hz), hGconj z hz, ← hGe hz],
            fun z hz hzim => by rw [hGe hz, hGeq ⟨by simp [Hbar, hzim], hz⟩]; exact hg'r z hz hzim⟩
        have hHR_props : ∀ j, DifferentiableOn ℂ (HR j) (ball (t : ℂ) δ) ∧
            (∀ z ∈ ball (t : ℂ) δ, ‖HR j z‖ ≤ 2) ∧ (∀ z ∈ ball (t : ℂ) δ, HR j z ≠ 1) := by
          intro j
          obtain ⟨-, hlowj⟩ := hN (j + N) (Nat.le_add_left N j)
          obtain ⟨hfd, -, hfeq, hfconj, hfreal⟩ := hfR_holo j
          have hne_negI : ∀ z ∈ ball (t : ℂ) δ, fR j z + I ≠ 0 := by
            intro z hz
            rcases lt_trichotomy 0 z.im with him | him | him
            · rw [hfeq ⟨him, hz⟩]
              exact add_I_ne_zero_of_im_nonneg (le_of_lt ((hΦ_conf _).2.mapsTo (hUD _ (hψ₀.1.mapsTo him))))
            · exact add_I_ne_zero_of_im_nonneg (le_of_eq (hfreal z hz him.symm).symm)
            · have hczH : conj z ∈ H := by show 0 < (conj z).im; simp [him]
              have hcz_im : (conj z).im < δ₀ := by
                have h2 : ‖conj z - (t : ℂ)‖ < δ := by rw [← dist_eq_norm]; exact mem_ball.1 (conj_mem_ball_ofReal hz)
                have h3 : |(conj z - (t : ℂ)).im| ≤ ‖conj z - (t : ℂ)‖ := Complex.abs_im_le_norm _
                have h1 : |(conj z).im| < δ := by simpa using h3.trans_lt h2
                exact (le_abs_self _).trans_lt (h1.trans_le (min_le_right _ _))
              have hlowz := hlowj (conj z) hczH hcz_im
              have h1 : fR j (conj z) = Φ (j + N) (ψ₀ (conj z)) := hfeq ⟨hczH, conj_mem_ball_ofReal hz⟩
              intro hnegI
              have h2 : fR j (conj z) = I := by
                rw [hfconj z hz, eq_neg_of_add_eq_zero_left hnegI]; simp
              have h0 : cayley (Φ (j + N) (ψ₀ (conj z))) = 0 := by rw [← h1, h2]; simp [cayley]
              rw [hFinv_eq _ _ (hUD _ (hψ₀.1.mapsTo hczH))] at h0
              have hn0 : ‖invFunOn (F (j + N)) (ball (0 : ℂ) 1) (ψ₀ (conj z))‖ = 0 := by
                have := congrArg norm h0; simpa [norm_mul, hα_norm] using this
              linarith
          refine ⟨fun z hz => (differentiableAt_cayley (hne_negI z hz)).differentiableWithinAt.comp
              z (hfd z hz) (mapsTo_univ _ _),
            fun z hz => ?_, fun z hz => cayley_ne_one (hne_negI z hz)⟩
          rcases lt_trichotomy 0 z.im with him | him | him
          · have h1 : HR j z = cayley (Φ (j + N) (ψ₀ z)) := by simp [HR, hfeq ⟨him, hz⟩]
            rw [h1]
            exact le_of_lt ((mem_ball_zero_iff.1 (cayley_mem_ball ((hΦ_conf _).2.mapsTo
              (hUD _ (hψ₀.1.mapsTo him))))).trans (by norm_num))
          · have h1 : (fR j z).im = 0 := hfreal z hz him.symm
            have hnorm1 : ‖cayley (fR j z)‖ = 1 := by
              have := one_sub_sq_norm_cayley (fR j z) (hne_negI z hz)
              rw [h1, mul_zero, zero_div] at this
              nlinarith [norm_nonneg (cayley (fR j z))]
            simp only [HR, hnorm1]; norm_num
          · have hczH : conj z ∈ H := by show 0 < (conj z).im; simp [him]
            have hcz_im : (conj z).im < δ₀ := by
              have h2 : ‖conj z - (t : ℂ)‖ < δ := by rw [← dist_eq_norm]; exact mem_ball.1 (conj_mem_ball_ofReal hz)
              have h3 : |(conj z - (t : ℂ)).im| ≤ ‖conj z - (t : ℂ)‖ := Complex.abs_im_le_norm _
              have h1 : |(conj z).im| < δ := by simpa using h3.trans_lt h2
              exact (le_abs_self _).trans_lt (h1.trans_le (min_le_right _ _))
            have hlowz := hlowj (conj z) hczH hcz_im
            have h1 : fR j (conj z) = Φ (j + N) (ψ₀ (conj z)) := hfeq ⟨hczH, conj_mem_ball_ofReal hz⟩
            have hnorm_conj : ‖cayley (fR j (conj z))‖ =
                ‖invFunOn (F (j + N)) (ball (0 : ℂ) 1) (ψ₀ (conj z))‖ := by
              rw [h1, hFinv_eq _ _ (hUD _ (hψ₀.1.mapsTo hczH)), norm_mul, hα_norm, one_mul]
            have hinv_norm : ‖HR j z‖ * ‖cayley (fR j (conj z))‖ = 1 := by
              have hfc := hfconj z hz
              have hnum : ‖fR j z - I‖ = ‖fR j (conj z) + I‖ := by
                rw [hfc, ← Complex.norm_conj]; simp [sub_eq_add_neg]
              have hden : ‖fR j z + I‖ = ‖fR j (conj z) - I‖ := by
                rw [hfc, ← Complex.norm_conj]; simp [sub_eq_add_neg]
              have hne1 : ‖fR j z + I‖ ≠ 0 := norm_ne_zero_iff.2 (hne_negI z hz)
              have him_cz : 0 < (fR j (conj z)).im := by
                rw [h1]
                exact (hΦ_conf _).2.mapsTo (hUD _ (hψ₀.1.mapsTo hczH))
              have hne2 : ‖fR j (conj z) + I‖ ≠ 0 :=
                norm_ne_zero_iff.2 (add_I_ne_zero_of_im_nonneg him_cz.le)
              simp only [HR, cayley, norm_div]; rw [hden] at hne1; rw [hnum, hden]; field_simp [hne1, hne2]
            rw [hnorm_conj] at hinv_norm
            have hmul2 : ‖HR j z‖ * (1 / 2) ≤ 1 := by
              have hle' := mul_le_mul_of_nonneg_left hlowz.le (norm_nonneg (HR j z))
              linarith
            linarith
        have hHR_unif : TendstoUniformlyOn HR cayley atTop (closedBall (t : ℂ) (δ / 2)) := by
          by_contra hnot
          rw [Metric.tendstoUniformlyOn_iff] at hnot
          push_neg at hnot
          obtain ⟨ε₁, hε₁, hfreq⟩ := hnot
          obtain ⟨σ, hσ, hσε⟩ := extraction_of_frequently_atTop hfreq
          obtain ⟨ρ, fLim, hρ, hfLim_d, hfLim⟩ := montel isOpen_ball
            (fun k => (hHR_props (σ k)).1)
            (fun L hL _ => ⟨2, fun k z hz => (hHR_props (σ k)).2.1 z (hL hz)⟩)
          have hEq_upper : EqOn fLim cayley (H ∩ ball (t : ℂ) δ) := by
            intro w ⟨hwH, hwB⟩
            have h1 := hfLim.tendsto_at hwB
            have h2 : Tendsto (fun m => HR (σ (ρ m)) w) atTop (𝓝 (cayley w)) := by
              have heq : ∀ m, HR (σ (ρ m)) w = cayley (Φ (σ (ρ m) + N) (ψ₀ w)) := fun m => by
                simp only [HR, (hfR_holo (σ (ρ m))).2.2.1 ⟨hwH, hwB⟩]
              simp_rw [heq]
              have hlim_c := (hCayΦ_lim.tendsto_at (hψ₀.1.mapsTo hwH)).comp
                (((hσ.comp hρ).add_const N).tendsto_atTop)
              rwa [hψ₀.2 w hwH] at hlim_c
            exact tendsto_nhds_unique h1 h2
          have h_ne_negI_B : ∀ z ∈ ball (t : ℂ) δ, z + I ≠ 0 := fun z hz h0 => by
            have hzI : z = -I := eq_neg_of_add_eq_zero_left h0
            rw [hzI, mem_ball, dist_eq_norm] at hz
            have him : |(-I - (t : ℂ)).im| ≤ ‖-I - (t : ℂ)‖ := Complex.abs_im_le_norm _
            have h1 : |(-I - (t : ℂ)).im| = 1 := by simp
            have hδ1 : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
            linarith
          have hcay_d : DifferentiableOn ℂ cayley (ball (t : ℂ) δ) :=
            fun z hz => (differentiableAt_cayley (h_ne_negI_B z hz)).differentiableWithinAt
          have hEq_ball : EqOn fLim cayley (ball (t : ℂ) δ) := by
            have hp' : (t : ℂ) + (δ / 2 : ℝ) * I ∈ H ∩ ball (t : ℂ) δ :=
              ⟨show 0 < ((t : ℂ) + (δ / 2 : ℝ) * I).im by simp [half_pos hδ], by
                rw [mem_ball, dist_eq_norm]
                simp [abs_of_pos hδ, half_lt_self hδ]⟩
            have hop : IsOpen (H ∩ ball (t : ℂ) δ) := isOpen_H.inter isOpen_ball
            exact (hfLim_d.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
              (hcay_d.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected hp'.2
              (Filter.eventuallyEq_of_mem (hop.mem_nhds hp') hEq_upper)
          have hunif' := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hfLim
            (closedBall (t : ℂ) (δ / 2)) (closedBall_subset_ball (half_lt_self hδ))
            (isCompact_closedBall _ _)
          obtain ⟨m, hm⟩ := ((Metric.tendstoUniformlyOn_iff.1 hunif') ε₁ hε₁).exists
          obtain ⟨z, hz, hzε⟩ := hσε (ρ m)
          have h1 := hm z hz
          rw [hEq_ball (closedBall_subset_ball (half_lt_self hδ) hz)] at h1
          exact (not_lt.2 hzε) h1
        have h_ne_negI_V : ∀ z ∈ V, z + I ≠ 0 := fun z hz => add_I_ne_zero_of_im_nonneg hz.1
        have hV_cpt : IsCompact V := (isCompact_closedBall _ _).inter_left isClosed_Hbar
        have hVimg_cpt : IsCompact (cayley '' V) :=
          hV_cpt.image_of_continuousOn (differentiableOn_cayley_Hbar.continuousOn.mono inter_subset_left)
        have hVimg_sub : cayley '' V ⊆ {w : ℂ | w ≠ 1} := by
          rintro _ ⟨z, hz, rfl⟩
          exact cayley_ne_one (h_ne_negI_V z hz)
        obtain ⟨γ, hγ, hγ_sub⟩ := hVimg_cpt.exists_thickening_subset_open isOpen_ne hVimg_sub
        set L := cthickening (γ / 2) (cayley '' V)
        have huc : UniformContinuousOn cayleyInv L :=
          hVimg_cpt.cthickening.uniformContinuousOn_of_continuous
            (continuousOn_cayleyInv.mono ((cthickening_subset_thickening' hγ (half_lt_self hγ) _).trans hγ_sub))
        rw [Metric.uniformContinuousOn_iff] at huc
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        obtain ⟨η, hη, hηuc⟩ := huc ε hε
        obtain ⟨M, hM⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1 hHR_unif)
          (min η (γ / 2)) (lt_min hη (half_pos hγ)))
        refine eventually_atTop.2 ⟨M + N, fun n hn z hz => ?_⟩
        set j := n - N
        have hjN : j + N = n := Nat.sub_add_cancel (le_trans (Nat.le_add_left N M) hn)
        have hjM : M ≤ j := by omega
        have hdist : dist (cayley z) (HR j z) < min η (γ / 2) := hM j hjM z hz.2
        have hw1 : cayley z ∈ L :=
          mem_cthickening_of_dist_le _ _ _ _ ⟨z, hz, rfl⟩ (by rw [dist_self]; positivity)
        have hw2 : HR j z ∈ L :=
          mem_cthickening_of_dist_le _ _ _ _ ⟨z, hz, rfl⟩
            (by rw [dist_comm]; exact (hdist.trans_le (min_le_right _ _)).le)
        have he1 : cayleyInv (cayley z) = z := cayleyInv_cayley (h_ne_negI_V z hz)
        have he2 : cayleyInv (HR j z) = (gExt n z - (x n : ℂ)) / (y n : ℂ) := by
          have hzB : z ∈ Hbar ∩ ball (t : ℂ) δ := ⟨hz.1, closedBall_subset_ball (half_lt_self hδ) hz.2⟩
          have h1 : fR j z = (gExt n z - (x n : ℂ)) / (y n : ℂ) := by
            rw [← hjN]; exact (hfR_holo j).2.1 hzB
          have hne : fR j z + I ≠ 0 := by
            have him0 : 0 ≤ (fR j z).im := by
              rcases lt_or_eq_of_le (show (0 : ℝ) ≤ z.im from hz.1) with hpos | hzero
              · rw [(hfR_holo j).2.2.1 ⟨hpos, hzB.2⟩]
                exact le_of_lt ((hΦ_conf _).2.mapsTo (hUD _ (hψ₀.1.mapsTo hpos)))
              · rw [(hfR_holo j).2.2.2.2 z hzB.2 hzero.symm]
            exact add_I_ne_zero_of_im_nonneg him0
          show cayleyInv (cayley (fR j z)) = _
          rw [cayleyInv_cayley hne, h1]
        have hres := hηuc _ hw1 _ hw2 (hdist.trans_le (min_le_left _ _))
        rwa [he1, he2] at hres
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε p hp
    obtain ⟨V, hV, hVu⟩ := hloc p hp
    exact ⟨V, hV, (Metric.tendstoUniformlyOn_iff.1 hVu) ε hε⟩
  -- Step 6: Evaluate at `z = 0` (`gExt n 0 = 0`) to deduce `x n / y n → 0`!
  have hxy_lim : Tendsto (fun n => x n / y n) atTop (𝓝 0) := by
    have h0mem : (0 : ℂ) ∈ Hbar ∩ ball (0 : ℂ) 1 := ⟨by simp [Hbar], mem_ball_self one_pos⟩
    have h0 := (hgExt_Φ_lim 1 one_pos).tendsto_at h0mem
    have hev : ∀ᶠ n in atTop, (gExt n 0 - (x n : ℂ)) / (y n : ℂ) = -((x n / y n : ℝ) : ℂ) := by
      filter_upwards [hgExt 1 one_pos] with n hn
      rw [hn.2.2.2]
      push_cast; ring
    have hneg : Tendsto (fun n => -((x n / y n : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
      h0.congr' hev
    have hre := (Complex.continuous_re.tendsto (0 : ℂ)).comp hneg
    simpa using hre.neg
  -- Step 7: Add `x n / y n → 0` to get `c n * φ n → φ₀`, `c n * deriv (φ n) → deriv φ₀`, and `c n * gExt n → id`!
  have hxy_const : ∀ S : Set ℂ,
      TendstoLocallyUniformlyOn (fun n (_ : ℂ) => ((x n / y n : ℝ) : ℂ)) (fun _ => (0 : ℂ)) atTop S := fun S => by
    have hu : TendstoUniformlyOn (fun n (_ : ℂ) => ((x n / y n : ℝ) : ℂ)) (fun _ => (0 : ℂ)) atTop S := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have ht : Tendsto (fun n => ((x n / y n : ℝ) : ℂ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp hxy_lim
      filter_upwards [eventually_atTop.2 ((Metric.tendsto_atTop.1 ht) ε hε)] with n hn _ _
      rwa [dist_comm]
    exact hu.tendstoLocallyUniformlyOn
  have hcφ_lim : TendstoLocallyUniformlyOn (fun n z => ((c n : ℝ) : ℂ) * φ n z) φ₀ atTop U := by
    have hadd := (hΦ_lim.add (hxy_const U)).congr_right fun z _ => add_zero (φ₀ z)
    refine hadd.congr fun n z _ => ?_
    have hyne : ((y n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy_pos n).ne'
    simp only [Pi.add_apply, Φ, c]
    push_cast
    field_simp [hyne]
    ring
  have hcderiv_lim : TendstoLocallyUniformlyOn (fun n z => ((c n : ℝ) : ℂ) * deriv (φ n) z)
      (deriv φ₀) atTop U := by
    have hd := hcφ_lim.deriv (Eventually.of_forall fun n =>
      (differentiableOn_const _).mul ((hφ n).1.mono (hUD n))) hUo
    refine hd.congr fun n z hz => ?_
    have h1 := ((hφ n).1.differentiableAt ((hDo n).mem_nhds (hUD n hz))).hasDerivAt
    exact (h1.const_mul ((c n : ℝ) : ℂ)).deriv
  have hcgExt_lim : ∀ R : ℝ, 0 < R →
      TendstoLocallyUniformlyOn (fun n z => ((c n : ℝ) : ℂ) * gExt n z)
        id atTop (Hbar ∩ ball (0 : ℂ) R) := by
    intro R hR
    have hadd := ((hgExt_Φ_lim R hR).add (hxy_const (Hbar ∩ ball (0 : ℂ) R))).congr_right fun z _ => add_zero z
    refine hadd.congr fun n z _ => ?_
    have hyne : ((y n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy_pos n).ne'
    simp only [Pi.add_apply, c]
    push_cast
    field_simp [hyne]
    ring
  exact ⟨hy_pos, hxy_lim, hcφ_lim, hcderiv_lim, hcgExt_lim⟩

end IGBlueprint.Lib.N14_3Strict
