import IGBlueprint.Lib.N39_4FinDev
import IGBlueprint.Lib.N39_3FinRep

/-!
# Node 39.4: the pointwise bound for the harmonic part

`e` is a vector of the energy space of `U` which is orthogonal to all tests of `W`, and `W` contains the part of `U` in the ring. If the
mean of `e` in the ring vanishes, then the harmonic function of `e` is bounded in the middle of the ring by a constant times `‖e‖`. The constant
depends on the cut function only (`pt_le`). The scale `r` and the set `U` do not enter.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB QuantumZipper QuantumZipper.K3
open IGBlueprint.Lib.N39_3Fin
open IGBlueprint.Lib.N25_2 (integrable_norm_fderiv_sq)

variable {U W : Window}

/-- Multiplication is bounded in energy, with explicit constants. -/
theorem cut_bd' {P : ℝ} (hP : ∀ u ∈ zeroSpace (U : Set ℂ), ∫ z, u z ^ 2 ≤ P * ∫ z, ‖fderiv ℝ u z‖ ^ 2) {χ : ℂ → ℝ} (hχ : smooth χ)
    {a b : ℝ} (ha : ∀ z, ‖χ z‖ ≤ a) (hb : ∀ z, ‖fderiv ℝ χ z‖ ≤ b) {u : ℂ → ℝ} (hu : u ∈ zeroSpace (U : Set ℂ)) :
    ∫ z, ‖fderiv ℝ (fun z => χ z * u z) z‖ ^ 2 ≤ (2 * a ^ 2 + 2 * b ^ 2 * P) * ∫ z, ‖fderiv ℝ u z‖ ^ 2 := by
  have hE := integrable_norm_fderiv_sq (hu.1.of_le (by simp)) hu.2.1
  have hs := sq_int hu.1.continuous hu.2.1
  have h1 : ∀ z, ‖fderiv ℝ (fun z => χ z * u z) z‖ ^ 2 ≤ 2 * a ^ 2 * ‖fderiv ℝ u z‖ ^ 2 + 2 * b ^ 2 * u z ^ 2 := by
    intro z
    have e : fderiv ℝ (fun z => χ z * u z) z = χ z • fderiv ℝ u z + u z • fderiv ℝ χ z :=
      fderiv_fun_mul (hχ.differentiable (by simp) z) (hu.1.differentiable (by simp) z)
    have h2 : ‖fderiv ℝ (fun z => χ z * u z) z‖ ≤ a * ‖fderiv ℝ u z‖ + b * |u z| := by
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]; exact mul_le_mul_of_nonneg_right (ha z) (norm_nonneg _)
      · rw [norm_smul, mul_comm, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hb z) (abs_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    rw [← sq_abs (u z)]
    nlinarith [sq_nonneg (a * ‖fderiv ℝ u z‖ - b * |u z|)]
  calc ∫ z, ‖fderiv ℝ (fun z => χ z * u z) z‖ ^ 2 ≤ ∫ z, (2 * a ^ 2 * ‖fderiv ℝ u z‖ ^ 2 + 2 * b ^ 2 * u z ^ 2) :=
        integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((hE.const_mul _).add (hs.const_mul _)) (.of_forall h1)
    _ = 2 * a ^ 2 * (∫ z, ‖fderiv ℝ u z‖ ^ 2) + 2 * b ^ 2 * ∫ z, u z ^ 2 := by
        rw [integral_add (hE.const_mul _) (hs.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left (hP u hu) (show 0 ≤ 2 * b ^ 2 by positivity)
        linarith

/-- A cut function in the ring gives tests of `W`. -/
theorem mul_mem {O : Window} (hO : points O ∩ points U ⊆ points W) {χ : ℂ → ℝ} (hχ : smooth χ) (hs : tsupport χ ⊆ points O) {u : ℂ → ℝ}
    (hu : u ∈ zeroSpace (U : Set ℂ)) : (fun z => χ z * u z) ∈ zeroSpace (W : Set ℂ) :=
  have h := mul_zs hχ hu
  ⟨h.1, h.2.1, fun _ hz => hO ⟨hs (tsupport_mul_subset_left (f := χ) (g := u) hz), h.2.2 hz⟩⟩

/-- The pairing with a test of `W` is small near an orthogonal vector. -/
theorem pair_small (hW : W ≤ U) {O : Window} (hO : points O ∩ points U ⊆ points W) {e : EH U} (he : e ∈ (sub hW)ᗮ) {χ : ℂ → ℝ} (hχ : smooth χ)
    (hs : tsupport χ ⊆ points O) (u : zsSub (U : Set ℂ)) :
    ∫ z, gradInner u.1 (fun z => χ z * u.1 z) z ≤ (2 * π) * (‖gradLin U u - e‖ * ‖gradLin U ⟨fun z => χ z * u.1 z, mul_zs hχ u.2⟩‖) := by
  let f : zsSub (U : Set ℂ) := ⟨fun z => χ z * u.1 z, mul_zs hχ u.2⟩
  have h1 : ⟪gradLin U u, gradLin U f⟫ = (2 * π)⁻¹ * ∫ z, gradInner u.1 (fun z => χ z * u.1 z) z := lin_inner u f
  have h2 : ⟪e, gradLin U f⟫ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 he _ (inc_mem hW ⟨fun z => χ z * u.1 z, mul_mem hO hχ hs u.2⟩)
  have h3 : ⟪gradLin U u, gradLin U f⟫ = ⟪gradLin U u - e, gradLin U f⟫ := by rw [inner_sub_left, h2, sub_zero]
  have h4 := real_inner_le_norm (gradLin U u - e) (gradLin U f)
  rw [← h3, h1, inv_mul_le_iff₀ (by positivity)] at h4
  exact h4

/-- The weight at scale `δ`. -/
def nq (y : ℂ) (δ : ℝ) (z : ℂ) : ℝ := qf ((δ⁻¹ : ℝ) • (z - y))

theorem nq_cont (y : ℂ) (δ : ℝ) : Continuous (nq y δ) := qf_cont.comp (by fun_prop)

theorem nq_zero {y : ℂ} {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (h : z ∉ closedBall y δ) : nq y δ z = 0 := by
  refine qf_zero ?_
  rw [mem_closedBall, not_le, dist_eq_norm] at h
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, le_div_iff₀ hδ, one_mul]
  exact h.le

theorem nav_eq (u : ℂ → ℝ) (y : ℂ) {δ : ℝ} (hδ : 0 < δ) : nav u y δ = (δ⁻¹) ^ 2 * ∫ z, u z ^ 2 * nq y δ z := by
  have h1 := Measure.integral_comp_smul volume (fun w : ℂ => u (y + w) ^ 2 * nq y δ (y + w)) δ
  have h2 : ∀ ζ : ℂ, nq y δ (y + δ • ζ) = qf ζ := fun ζ => by
    unfold nq; rw [add_sub_cancel_left, inv_smul_smul₀ hδ.ne']
  simp only [h2] at h1
  rw [nav, h1, integral_add_left_eq_self (fun w : ℂ => u w ^ 2 * nq y δ w), Complex.finrank_real_complex, abs_of_pos (by positivity), smul_eq_mul, inv_pow]

theorem qf_bdd : ∃ Q : ℝ, 0 < Q ∧ ∀ ζ, qf ζ ≤ Q := by
  obtain ⟨Q, hQ⟩ := qf_compact.exists_bound_of_continuous qf_cont
  exact ⟨|Q| + 1, by positivity, fun ζ => ((le_abs_self _).trans (hQ ζ)).trans (by linarith [le_abs_self Q])⟩

/-- A bound of the weight. -/
def Qb : ℝ := qf_bdd.choose

theorem Qb_pos : 0 < Qb := qf_bdd.choose_spec.1

theorem qf_le (ζ : ℂ) : qf ζ ≤ Qb := qf_bdd.choose_spec.2 ζ

theorem nq_nonneg (y : ℂ) (δ : ℝ) (z : ℂ) : 0 ≤ nq y δ z := qf_nonneg _

theorem nq_le (y : ℂ) (δ : ℝ) (z : ℂ) : nq y δ z ≤ Qb := qf_le _

/-- The average at a small scale is at least the value at the point. -/
theorem nav_ge {gh w : ℂ → ℝ} {y : ℂ} (hc : ContinuousAt gh y) (hw : MemLp w 2) {S : Set ℂ} (hS : S ∈ 𝓝 y) (hae : ∀ᵐ z, z ∈ S → w z = gh z) {T : ℝ}
    (hT : ∀ᶠ δ in 𝓝[>] (0 : ℝ), nav w y δ ≤ T) : gh y ^ 2 * (∫ ζ, qf ζ) ≤ T := by
  have hI := qf_pos
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 : ∀ᶠ z in 𝓝 y, gh y ^ 2 - ε / (∫ ζ, qf ζ) < gh z ^ 2 := (hc.pow 2).eventually_const_lt (show gh y ^ 2 - ε / (∫ ζ, qf ζ) < gh y ^ 2 by linarith [div_pos hε hI])
  obtain ⟨η, hη, hB⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem h1 hS)
  obtain ⟨δ, h2, hδ⟩ := (hT.and (Ioc_mem_nhdsGT hη)).exists
  have hint : Integrable fun z => w z ^ 2 * nq y δ z := by
    refine (hw.integrable_sq.mul_const Qb).mono' ((hw.1.pow 2).mul (nq_cont y δ).aestronglyMeasurable) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (nq_nonneg _ _ _))]
    exact mul_le_mul_of_nonneg_left (nq_le _ _ _) (sq_nonneg _)
  have hqi : Integrable (nq y δ) := (nq_cont y δ).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall y δ) fun z hz => nq_zero hδ.1 hz)
  have h3 : (gh y ^ 2 - ε / (∫ ζ, qf ζ)) * ∫ z, nq y δ z ≤ ∫ z, w z ^ 2 * nq y δ z := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hqi.const_mul _) hint ?_
    filter_upwards [hae] with z hz
    by_cases hzB : z ∈ closedBall y δ
    · have h4 := hB (closedBall_subset_closedBall hδ.2 hzB)
      change _ ≤ w z ^ 2 * _
      rw [hz h4.2]
      exact mul_le_mul_of_nonneg_right (le_of_lt h4.1) (qf_nonneg _)
    · change _ * nq y δ z ≤ w z ^ 2 * nq y δ z
      rw [nq_zero hδ.1 hzB, mul_zero, mul_zero]
  have h5 : ∫ ζ, qf ζ = (δ⁻¹) ^ 2 * ∫ z, nq y δ z := by
    have := nav_eq (fun _ => 1) y hδ.1
    simpa [nav] using this
  have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (δ⁻¹) ^ 2 by positivity)
  rw [← nav_eq w y hδ.1, mul_left_comm, ← h5, sub_mul, div_mul_cancel₀ _ hI.ne'] at h6
  linarith

theorem ph_grad_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ ζ, ‖fderiv ℝ ph ζ‖ ≤ B := by
  have hc : HasCompactSupport ph := HasCompactSupport.intro (isCompact_closedBall 0 1) fun ζ hζ => ph_zero (by
    rw [mem_closedBall_zero_iff, not_le] at hζ; exact hζ.le)
  obtain ⟨B, hB⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (ph_smooth.continuous_fderiv (by simp))
  exact ⟨B, (norm_nonneg _).trans (hB 0), hB⟩

theorem phs_abs (y : ℂ) (ρ : ℝ) (z : ℂ) : ‖phs y ρ z‖ ≤ 1 := by
  have h : 0 ≤ phs y ρ z := ph_nonneg _
  rw [Real.norm_of_nonneg h]; exact ph_le _

theorem phs_grad {B : ℝ} (hB : ∀ ζ, ‖fderiv ℝ ph ζ‖ ≤ B) (y : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) : ‖fderiv ℝ (phs y ρ) z‖ ≤ ρ⁻¹ * B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) ((norm_nonneg _).trans (hB 0))) fun v => ?_
  rw [phs_fderiv, norm_mul, Real.norm_of_nonneg (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left (((fderiv ℝ ph _).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))) (by positivity)

namespace Cut

variable {V A : RingDomain} (C : Cut V A) {x : ℂ} {r : ℝ}

/-- The constant of the pointwise bound. -/
def c₃ : ℝ := 2 * (Qb * (4 / C.κ ^ 2) * (2 * C.c₁ * (2 * π))) / ∫ ζ, qf ζ

theorem c₃_nonneg : 0 ≤ C.c₃ := by
  have := C.c₁_nonneg; have := Qb_pos; have := qf_pos
  unfold c₃; positivity

theorem room_ball (hr : 0 < r) {y : ℂ} (hy : r * (C.a + C.κ) ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ r * (C.b - C.κ)) : closedBall y (r * C.κ / 2) ⊆ C.ring x r := by
  intro z hz
  have hκ := C.hκ
  have h0 : 0 < r * C.κ := by positivity
  rw [mem_closedBall, dist_eq_norm] at hz
  have h2 := norm_sub_norm_le (y - x) (y - z)
  have h3 := norm_add_le (z - y) (y - x)
  rw [show y - x - (y - z) = z - x by ring, norm_sub_rev y z] at h2
  rw [show z - y + (y - x) = z - x by ring] at h3
  constructor <;> nlinarith [hy.1, hy.2]

theorem ring_window (hr : 0 < r) : C.ring x r ⊆ points (A.atScale x r) := by
  intro z hz
  have ho : IsOpen {z : ℂ | ‖z - x‖ ∈ Ioo (r * A.lo) (r * A.hi)} := isOpen_Ioo.preimage (by fun_prop)
  change z ∈ interior {z : ℂ | ‖z - x‖ ∈ Ioo (r * A.lo) (r * A.hi)}
  rw [ho.interior_eq]
  have := C.ha; have := C.hb
  constructor <;> nlinarith [hz.1, hz.2]

/-- The average at the scale of the ring. -/
theorem nav_top (hr : 0 < r) {y : ℂ} (hy : r * (C.a + C.κ) ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ r * (C.b - C.κ)) {u : ℂ → ℝ} (hu : smooth u) (hc : HasCompactSupport u) :
    nav u y (r * C.κ / 2) ≤ Qb * (4 / C.κ ^ 2) * (2 * C.c₁ * (∫ z, ‖fderiv ℝ u z‖ ^ 2) + 2 * (π * C.b ^ 2) * C.mn x r u ^ 2) := by
  have hκ := C.hκ; have hb := C.hb0; have hQ := Qb_pos; have hc1 := C.c₁_nonneg
  have hR : 0 < r * C.κ / 2 := by positivity
  have hcu := hu.continuous
  have hD : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  set m := C.mn x r u
  have hv : volume.real (C.ring x r) ≤ π * (r * C.b) ^ 2 := by
    refine (measureReal_mono C.ring_sub measure_closedBall_lt_top.ne).trans (le_of_eq ?_)
    rw [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
    simp [mul_comm]
  have h1 : ∫ z, u z ^ 2 * nq y (r * C.κ / 2) z ≤ Qb * ∫ z in C.ring x r, u z ^ 2 := by
    rw [← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := C.ring x r) fun z hz => by
      rw [nq_zero hR fun h => hz (C.room_ball hr hy h), mul_zero]]
    refine setIntegral_mono (C.ring_int ((hcu.pow 2).mul (nq_cont _ _))) (C.ring_int (by fun_prop)) fun z => ?_
    change u z ^ 2 * _ ≤ Qb * u z ^ 2
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (nq_le _ _ _) (sq_nonneg _)
  have i1 : IntegrableOn (fun z => (u z - m) ^ 2) (C.ring x r) := C.ring_int (by fun_prop)
  have h2 : ∫ z in C.ring x r, u z ^ 2 ≤ 2 * (∫ z in C.ring x r, (u z - m) ^ 2) + volume.real (C.ring x r) * (2 * m ^ 2) := by
    have h3 : ∫ z in C.ring x r, (2 * (u z - m) ^ 2 + 2 * m ^ 2) = 2 * (∫ z in C.ring x r, (u z - m) ^ 2) + volume.real (C.ring x r) * (2 * m ^ 2) := by
      rw [integral_add (i1.const_mul 2) (C.ring_int continuous_const), integral_const_mul, setIntegral_const, smul_eq_mul]
    rw [← h3]
    refine setIntegral_mono (C.ring_int (by fun_prop)) (C.ring_int (by fun_prop)) fun z => ?_
    change u z ^ 2 ≤ 2 * (u z - m) ^ 2 + 2 * m ^ 2
    nlinarith [sq_nonneg (u z - 2 * m)]
  have h4 := C.dev_sq (x := x) hr hu
  have h5 : ∫ z in C.ring x r, ‖fderiv ℝ u z‖ ^ 2 ≤ ∫ z, ‖fderiv ℝ u z‖ ^ 2 :=
    setIntegral_le_integral (integrable_norm_fderiv_sq (hu.of_le (by simp)) hc) (.of_forall fun _ => sq_nonneg _)
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ C.c₁ * r ^ 2 by positivity)
  have h7 := mul_le_mul_of_nonneg_right hv (show 0 ≤ 2 * m ^ 2 by positivity)
  have h8 : ∫ z in C.ring x r, u z ^ 2 ≤ r ^ 2 * (2 * C.c₁ * (∫ z, ‖fderiv ℝ u z‖ ^ 2) + 2 * (π * C.b ^ 2) * m ^ 2) := by
    refine h2.trans (le_trans (add_le_add (mul_le_mul_of_nonneg_left (h4.trans h6) zero_le_two) h7) (le_of_eq ?_)); ring
  rw [nav_eq u y hR]
  refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h8 hQ.le)) (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

/-- **The pointwise bound.** -/
theorem pt_le (hU : Bornology.IsBounded (points U)) (hW : W ≤ U) (hr : 0 < r) (hO : points (A.atScale x r) ∩ points U ⊆ points W)
    {e : EH U} (he : e ∈ (sub hW)ᗮ) {u : ℕ → zsSub (U : Set ℂ)} (hu : Tendsto (fun k => gradLin U (u k)) atTop (𝓝 e))
    (hm : Tendsto (fun k => C.mn x r (u k).1) atTop (𝓝 0)) {w gh : ℂ → ℝ} (hw : MemLp w 2)
    (hlim : Tendsto (fun k => ∫ z, ((u k).1 z - w z) ^ 2) atTop (𝓝 0)) (hgc : ContinuousOn gh (points W))
    (hae : ∀ᵐ y, y ∈ points W → w y = gh y) {y : ℂ} (hyU : y ∈ points U)
    (hy : r * (C.a + C.κ) ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ r * (C.b - C.κ)) : gh y ^ 2 ≤ C.c₃ * ‖e‖ ^ 2 := by
  have hκ := C.hκ; have hQ := Qb_pos; have hI := qf_pos
  obtain ⟨P, hP, hPu⟩ := poinc hU
  obtain ⟨B, hB0, hB⟩ := ph_grad_bdd
  set R := r * C.κ / 2 with hRdef
  have hR : 0 < R := by positivity
  have hball := C.room_ball hr hy
  have hyW : y ∈ points W := hO ⟨C.ring_window hr (hball (mem_closedBall_self hR.le)), hyU⟩
  have hWn : points W ∈ 𝓝 y := W.isOpen.mem_nhds hyW
  have key : ∀ δ ∈ Ioc 0 R, nav w y δ ≤ 2 * (Qb * (4 / C.κ ^ 2) * (2 * C.c₁ * (2 * π * ‖e‖ ^ 2) + 2 * (π * C.b ^ 2) * 0 ^ 2)) := by
    intro δ hδ
    set c := 2 * (1 : ℝ) ^ 2 + 2 * (δ⁻¹ * B) ^ 2 * P with hc
    have hc0 : 0 ≤ c := by positivity
    let E : ℕ → ℝ := fun k => 2 * π * (‖gradLin U (u k) - e‖ * (√c * ‖gradLin U (u k)‖))
    have hE : Tendsto E atTop (𝓝 0) := by
      have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 hu).mul (hu.norm.const_mul (√c))
      have h2 := h1.const_mul (2 * π)
      rw [zero_mul, mul_zero] at h2
      exact h2
    have h1 : ∀ k, nav (u k).1 y δ ≤ nav (u k).1 y R + 2 * δ⁻¹ * E k * (R - δ) := by
      intro k
      refine nav_le (u k).2.1 (u k).2.2.1 y hδ.1 hδ.2 (by positivity) fun ρ hρ => ?_
      have hρ0 : 0 < ρ := hδ.1.trans_le hρ.1
      refine (pair_small hW hO he (phs_smooth y ρ) (((phs_tsupport y hρ0).trans (closedBall_subset_closedBall hρ.2)).trans
        (hball.trans (C.ring_window hr))) (u k)).trans ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (by positivity)
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt hc0, lin_norm, lin_norm]
      have h2 := cut_bd' hPu (phs_smooth y ρ) (a := 1) (b := δ⁻¹ * B) (phs_abs y ρ) (fun z => (phs_grad hB y hρ0 z).trans
          (mul_le_mul_of_nonneg_right (inv_anti₀ hδ.1 hρ.1) hB0)) (u k).2
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
      rw [hc]; ring
    have h2 : ∀ k, nav w y δ ≤ 2 * (Qb * (4 / C.κ ^ 2) * (2 * C.c₁ * (2 * π * ‖gradLin U (u k)‖ ^ 2) + 2 * (π * C.b ^ 2) * C.mn x r (u k).1 ^ 2) +
        2 * δ⁻¹ * E k * (R - δ)) + (δ⁻¹) ^ 2 * (2 * Qb * ∫ z, ((u k).1 z - w z) ^ 2) := by
      intro k
      have h3 := sq_le_lim hw (zs_memLp (u k).2) (nq_nonneg y δ) (nq_le y δ) (nq_cont y δ)
      have h4 := C.nav_top hr hy (u k).2.1 (u k).2.2.1
      have h5 : ∫ z, ‖fderiv ℝ (u k).1 z‖ ^ 2 = 2 * π * ‖gradLin U (u k)‖ ^ 2 := by rw [lin_norm]; field_simp
      rw [h5] at h4
      have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (δ⁻¹) ^ 2 by positivity)
      rw [← nav_eq w y hδ.1, mul_add, mul_left_comm, ← nav_eq _ y hδ.1] at h6
      have h7 : ∫ z, (w z - (u k).1 z) ^ 2 = ∫ z, ((u k).1 z - w z) ^ 2 := by congr 1; funext z; ring
      rw [h7] at h6
      have h8 := (h1 k).trans (add_le_add h4 le_rfl)
      linarith
    refine ge_of_tendsto' (x := (atTop : Filter ℕ)) ?_ h2
    have h3 := ((((((hu.norm.pow 2).const_mul (2 * π)).const_mul (2 * C.c₁)).add ((hm.pow 2).const_mul (2 * (π * C.b ^ 2)))).const_mul
      (Qb * (4 / C.κ ^ 2))).add ((hE.const_mul (2 * δ⁻¹)).mul_const (R - δ))).const_mul 2 |>.add ((hlim.const_mul (2 * Qb)).const_mul ((δ⁻¹) ^ 2))
    simpa only [mul_zero, zero_mul, add_zero] using h3
  have h1 := nav_ge (hgc.continuousAt hWn) hw hWn hae (Filter.mem_of_superset (Ioc_mem_nhdsGT hR) key)
  rw [c₃, div_mul_eq_mul_div, le_div_iff₀ hI]
  refine h1.trans (le_of_eq ?_)
  ring

end Cut

end IGBlueprint.Lib.N39_4Fin
