import IGBlueprint.Lib.N25_6WindowReadMeas

/-!
# B1, part B: truncation of `e^{γx/2}` and derivatives

`H = truncH R` is smooth with compact support and `H u = u` for `|u| ≤ R`. For smooth `G` with `G'` of compact support all derivatives
of `x ↦ G(e^{ax})` are bounded: `(G ∘ e^{a·})' = (D G) ∘ e^{a·}` with `D G (u) = a u G'(u)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ContDiff

namespace MoT.S04B1

/-- A smooth function of compact support which is the identity on `[-R, R]`. -/
def truncH (R : ℝ) (u : ℝ) : ℝ :=
  u * (⟨|R| + 1, |R| + 2, by positivity, by linarith⟩ : ContDiffBump (0 : ℝ)) u

theorem contDiff_truncH (R : ℝ) : ContDiff ℝ ∞ (truncH R) := contDiff_id.mul (ContDiffBump.contDiff _)

theorem hasCompactSupport_truncH (R : ℝ) : HasCompactSupport (truncH R) := (ContDiffBump.hasCompactSupport _).mul_left

theorem truncH_eventuallyEq {R u : ℝ} (hu : |u| ≤ R) : truncH R =ᶠ[𝓝 u] id := by
  have : Metric.ball (0 : ℝ) (|R| + 1) ∈ 𝓝 u := Metric.isOpen_ball.mem_nhds (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith [le_abs_self R])
  filter_upwards [this] with w hw
  rw [truncH, ContDiffBump.one_of_mem_closedBall _ (Metric.ball_subset_closedBall hw), mul_one, id]

/-- The derivation `a u G'(u)`. -/
def opD (a : ℝ) (G : ℝ → ℝ) (u : ℝ) : ℝ := a * u * deriv G u

theorem contDiff_opD (a : ℝ) {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (opD a G) :=
  (contDiff_const.mul contDiff_id).mul ((contDiff_infty_iff_deriv.1 hG).2)

theorem hasDerivAt_comp_exp (a : ℝ) {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (x : ℝ) :
    HasDerivAt (fun x => G (Real.exp (a * x))) (opD a G (Real.exp (a * x))) x := by
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (a * x)) (Real.exp (a * x) * a) x := by
    simpa using ((hasDerivAt_id x).const_mul a).exp
  have h2 := (hG.differentiable (by simp) (Real.exp (a * x))).hasDerivAt.comp x h1
  refine h2.congr_deriv ?_
  unfold opD; ring

theorem hasCompactSupport_opD (a : ℝ) {G : ℝ → ℝ} (hG : HasCompactSupport (deriv G)) : HasCompactSupport (opD a G) := hG.mul_left

theorem exists_bound {G : ℝ → ℝ} (hc : Continuous G) (hs : HasCompactSupport G) : ∃ C, ∀ u, |G u| ≤ C := by
  simpa using hs.exists_bound_of_continuous hc

/-- All three derivatives of `G ∘ exp(a ·)` are bounded. -/
theorem derivs_comp_exp_bound (a : ℝ) {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hs : HasCompactSupport (deriv G)) :
    ∃ C, ∀ x, ‖fderiv ℝ (fun x => G (Real.exp (a * x))) x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 (fun x => G (Real.exp (a * x))) x‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 3 (fun x => G (Real.exp (a * x))) x‖ ≤ C := by
  have g1 := contDiff_opD a hG
  have g2 := contDiff_opD a g1
  have g3 := contDiff_opD a g2
  have s1 := hasCompactSupport_opD a hs
  have s2 := hasCompactSupport_opD a s1.deriv
  have s3 := hasCompactSupport_opD a s2.deriv
  obtain ⟨C1, h1⟩ := exists_bound g1.continuous s1
  obtain ⟨C2, h2⟩ := exists_bound g2.continuous s2
  obtain ⟨C3, h3⟩ := exists_bound g3.continuous s3
  have d1 : deriv (fun x => G (Real.exp (a * x))) = fun x => opD a G (Real.exp (a * x)) :=
    funext fun x => (hasDerivAt_comp_exp a hG x).deriv
  have d2 : deriv (fun x => opD a G (Real.exp (a * x))) = fun x => opD a (opD a G) (Real.exp (a * x)) :=
    funext fun x => (hasDerivAt_comp_exp a g1 x).deriv
  have d3 : deriv (fun x => opD a (opD a G) (Real.exp (a * x))) = fun x => opD a (opD a (opD a G)) (Real.exp (a * x)) :=
    funext fun x => (hasDerivAt_comp_exp a g2 x).deriv
  refine ⟨max C1 (max C2 C3), fun x => ⟨?_, ?_, ?_⟩⟩
  · rw [← norm_deriv_eq_norm_fderiv, d1]; exact (h1 _).trans (le_max_left _ _)
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ', iteratedDeriv_one, d1, d2]
    exact (h2 _).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one, d1, d2, d3]
    exact (h3 _).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The drift density `d φ' + (v/2) φ''` of `φ(X)`, `φ = H ∘ e^{a·}`, as a function of `u = e^{aX}`. -/
def genH (v d a : ℝ) (H : ℝ → ℝ) (u : ℝ) : ℝ := d * opD a H u + v / 2 * opD a (opD a H) u

/-- The bracket density `v φ'²`. -/
def brH (v a : ℝ) (H : ℝ → ℝ) (u : ℝ) : ℝ := v * opD a H u ^ 2

/-- The rate `κ = ν Lφ + ν² v φ'²/2` with `L e^{νφ} = κ e^{νφ}`. -/
def rateH (v d a ν : ℝ) (H : ℝ → ℝ) (u : ℝ) : ℝ := ν * genH v d a H u + ν ^ 2 * brH v a H u / 2

theorem dynkinGen_exp {v : ℝ} (hv : 0 ≤ v) (d a ν : ℝ) {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (x : ℝ) :
    QuantumZipper.dynkinGen (fun _ => d) (Real.sqrt v) (fun x => Real.exp (ν * H (Real.exp (a * x)))) x =
      rateH v d a ν H (Real.exp (a * x)) * Real.exp (ν * H (Real.exp (a * x))) := by
  have h1 := hasDerivAt_comp_exp a hH
  have h2 := hasDerivAt_comp_exp a (contDiff_opD a hH)
  have e1 : ∀ x, HasDerivAt (fun x => Real.exp (ν * H (Real.exp (a * x))))
      (Real.exp (ν * H (Real.exp (a * x))) * (ν * opD a H (Real.exp (a * x)))) x := fun x => ((h1 x).const_mul ν).exp
  have e2 := (e1 x).mul ((h2 x).const_mul ν)
  have d1 : deriv (fun x => Real.exp (ν * H (Real.exp (a * x)))) =
      fun x => Real.exp (ν * H (Real.exp (a * x))) * (ν * opD a H (Real.exp (a * x))) := funext fun x => (e1 x).deriv
  have hs : iteratedFDeriv ℝ 2 (fun x => Real.exp (ν * H (Real.exp (a * x)))) x ![Real.sqrt v, Real.sqrt v] =
      v * iteratedDeriv 2 (fun x => Real.exp (ν * H (Real.exp (a * x)))) x := by
    have : (![Real.sqrt v, Real.sqrt v] : Fin 2 → ℝ) = fun i => ![Real.sqrt v, Real.sqrt v] i • (1 : ℝ) := by
      funext i; simp
    rw [this, ContinuousMultilinearMap.map_smul_univ, iteratedDeriv_eq_iteratedFDeriv]
    simp [Fin.prod_univ_two, Real.mul_self_sqrt hv]
  unfold QuantumZipper.dynkinGen
  rw [hs, iteratedDeriv_succ', iteratedDeriv_one, d1]
  have := e2.deriv
  simp only [Pi.mul_def] at this
  rw [this, show fderiv ℝ (fun x => Real.exp (ν * H (Real.exp (a * x)))) x d = d * deriv (fun x => Real.exp (ν * H (Real.exp (a * x)))) x by
    rw [fderiv_eq_smul_deriv, smul_eq_mul], d1]
  unfold rateH genH brH
  ring

/-- Where `H` is the identity: `opD H u = a u`, `genH = (d a + v a²/2) u`, `brH = v a² u²`. -/
theorem opD_truncH (a : ℝ) {R u : ℝ} (hu : |u| ≤ R) : opD a (truncH R) =ᶠ[𝓝 u] fun w => a * w := by
  have h := (truncH_eventuallyEq hu).eventuallyEq_nhds
  filter_upwards [h] with w hw
  rw [opD, hw.deriv_eq, deriv_id, mul_one]

theorem genH_truncH (v d a : ℝ) {R u : ℝ} (hu : |u| ≤ R) : genH v d a (truncH R) u = (d * a + v * a ^ 2 / 2) * u := by
  have h := opD_truncH a hu
  have h2 : opD a (opD a (truncH R)) u = a * u * a := by
    rw [opD, h.deriv_eq]; simp
  rw [genH, h.eq_of_nhds, h2]; ring

theorem brH_truncH (v a : ℝ) {R u : ℝ} (hu : |u| ≤ R) : brH v a (truncH R) u = v * a ^ 2 * u ^ 2 := by
  rw [brH, (opD_truncH a hu).eq_of_nhds]; ring

theorem continuous_genH (v d a : ℝ) {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) : Continuous (genH v d a H) :=
  (continuous_const.mul (contDiff_opD a hH).continuous).add
    (continuous_const.mul (contDiff_opD a (contDiff_opD a hH)).continuous)

theorem continuous_brH (v a : ℝ) {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) : Continuous (brH v a H) :=
  continuous_const.mul ((contDiff_opD a hH).continuous.pow 2)

theorem brH_nonneg {v : ℝ} (hv : 0 ≤ v) (a : ℝ) (H : ℝ → ℝ) (u : ℝ) : 0 ≤ brH v a H u := by unfold brH; positivity

theorem rateH_bound (v d a ν : ℝ) {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (hs : HasCompactSupport H) : ∃ C, ∀ u, |rateH v d a ν H u| ≤ C := by
  have s1 := hasCompactSupport_opD a hs.deriv
  have s2 := hasCompactSupport_opD a s1.deriv
  have h1 : HasCompactSupport (genH v d a H) := (s1.mul_left (f := fun _ => d)).add (s2.mul_left (f := fun _ => v / 2))
  obtain ⟨C1, h1⟩ := exists_bound (continuous_genH v d a hH) h1
  obtain ⟨C2, h2⟩ := exists_bound (contDiff_opD a hH).continuous s1
  refine ⟨|ν| * C1 + ν ^ 2 * (|v| * C2 ^ 2) / 2, fun u => ?_⟩
  unfold rateH brH
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h1 u) (abs_nonneg _)
  · rw [abs_div, abs_mul, abs_mul, abs_pow, abs_pow, sq_abs, abs_two]
    have := pow_le_pow_left₀ (abs_nonneg _) (h2 u) 2
    gcongr

end MoT.S04B1
