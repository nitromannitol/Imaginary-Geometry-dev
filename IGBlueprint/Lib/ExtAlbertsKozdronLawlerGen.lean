import QuantumZipper.Proofs.Thm11.FrozenLocalDynkin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The one-point state of radial `SLE₂` on the half cylinder, and its generator

In the coordinate `z` with `w = e^{2iz}` the radial flow is `h_t` with `∂_t h = ½ cot(h - W/2)`. The
state is `(X, Y, L, t)`: `X + iY = h_t(z) - W_t/2`, `L` the logarithm of the conformal radius seen
from `z` relative to its initial value, and the time. With `D = cosh 2Y - cos 2X` its drift is
`(sin 2X / 2D, -sinh 2Y / 2D, -(sinh 2Y / D)², 1)` and its noise is `(-√2/2, 0, 0, 0) dB`.
`gen_mono` computes the generator of `h(L, t) D^p (sinh 2Y)^n`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.ExtAlbertsKozdronLawler

open QuantumZipper QuantumZipper.FrozenMart

/-! ### Bounded Lipschitz functions -/

/-- Bounded and Lipschitz. -/
def BL {E : Type*} [PseudoMetricSpace E] (f : E → ℝ) : Prop :=
  (∃ K, LipschitzWith K f) ∧ ∃ M, ∀ x, |f x| ≤ M

namespace BL
variable {E : Type*} [PseudoMetricSpace E] {f g : E → ℝ}

theorem of_bound (K M : ℝ) (h : ∀ x y, |f x - f y| ≤ K * dist x y) (hM : ∀ x, |f x| ≤ M) : BL f := by
  refine ⟨⟨K.toNNReal, LipschitzWith.of_dist_le_mul fun x y => ?_⟩, M, hM⟩
  rw [Real.dist_eq]
  exact (h x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) dist_nonneg)

theorem bound (h : BL f) : ∃ K M : ℝ, 0 ≤ K ∧ 0 ≤ M ∧ (∀ x y, |f x - f y| ≤ K * dist x y) ∧
    ∀ x, |f x| ≤ M := by
  obtain ⟨⟨K, hK⟩, M, hM⟩ := h
  refine ⟨K, |M|, K.2, abs_nonneg _, fun x y => ?_, fun x => (hM x).trans (le_abs_self _)⟩
  have := hK.dist_le_mul x y
  rwa [Real.dist_eq] at this

theorem const (a : ℝ) : BL (fun _ : E => a) :=
  of_bound 0 |a| (fun x y => by simp) fun _ => le_rfl

theorem mul (hf : BL f) (hg : BL g) : BL (fun x => f x * g x) := by
  obtain ⟨K, M, hK, hM, h1, h2⟩ := hf.bound
  obtain ⟨K', M', hK', hM', h1', h2'⟩ := hg.bound
  refine of_bound (M * K' + M' * K) (M * M') (fun x y => ?_) fun x => ?_
  · have e : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul, mul_assoc, mul_assoc]
    exact add_le_add (mul_le_mul (h2 x) (h1' x y) (abs_nonneg _) hM)
      (mul_le_mul (h2' y) (h1 x y) (abs_nonneg _) hM')
  · rw [abs_mul]; exact mul_le_mul (h2 x) (h2' x) (abs_nonneg _) hM

theorem inv_max (hf : BL f) {δ : ℝ} (hδ : 0 < δ) : BL (fun x => (max δ (f x))⁻¹) := by
  obtain ⟨K, M, hK, hM, h1, h2⟩ := hf.bound
  have hp : ∀ x, 0 < max δ (f x) := fun x => hδ.trans_le (le_max_left _ _)
  refine of_bound (δ⁻¹ * δ⁻¹ * K) δ⁻¹ (fun x y => ?_) fun x => ?_
  · rw [inv_sub_inv (hp x).ne' (hp y).ne', abs_div, abs_of_pos (mul_pos (hp x) (hp y)),
      div_eq_inv_mul, mul_inv, mul_assoc (δ⁻¹ * δ⁻¹)]
    have h3 : |max δ (f y) - max δ (f x)| ≤ |f x - f y| := by
      rw [abs_sub_comm (f x)]
      exact (abs_max_sub_max_le_max _ _ _ _).trans (by simp)
    have h4 : ∀ z, (max δ (f z))⁻¹ ≤ δ⁻¹ := fun z => inv_anti₀ hδ (le_max_left _ _)
    exact mul_le_mul (mul_le_mul (h4 x) (h4 y) (inv_nonneg.2 (hp y).le) (inv_nonneg.2 hδ.le))
      (h3.trans (h1 x y)) (abs_nonneg _) (by positivity)
  · rw [abs_of_pos (inv_pos.2 (hp x))]
    exact inv_anti₀ hδ (le_max_left _ _)

end BL

/-! ### The tamed drift -/

/-- The state space `(X, Y, L, t)`. -/
abbrev St := ℝ × ℝ × ℝ × ℝ

/-- The clamp to `[-1, 1]`. -/
def kl (y : ℝ) : ℝ := max (-1) (min 1 y)

theorem kl_of_mem {y : ℝ} (h0 : -1 ≤ y) (h1 : y ≤ 1) : kl y = y := by
  rw [kl, min_eq_right h1, max_eq_right h0]

theorem kl_mem (y : ℝ) : kl y ∈ Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem abs_kl_sub (x y : ℝ) : |kl x - kl y| ≤ |x - y| := by
  have h : LipschitzWith 1 kl := (LipschitzWith.id.const_min 1).const_max (-1)
  have := h.dist_le_mul x y
  simpa [Real.dist_eq] using this

/-- The pole distance `D = cosh 2Y - cos 2X`. -/
def Dt (x : St) : ℝ := Real.cosh (2 * x.2.1) - Real.cos (2 * x.1)

/-- The tamed pole distance. -/
def Dd (δ : ℝ) (x : St) : ℝ := max δ (Real.cosh (2 * kl x.2.1) - Real.cos (2 * x.1))

/-- The tamed drift. -/
def drift (δ : ℝ) (x : St) : St :=
  (Real.sin (2 * x.1) * (Dd δ x)⁻¹ * (1 / 2), Real.sinh (2 * kl x.2.1) * (Dd δ x)⁻¹ * (-1 / 2),
    Real.sinh (2 * kl x.2.1) * (Dd δ x)⁻¹ * (Real.sinh (2 * kl x.2.1) * (Dd δ x)⁻¹) * (-1), 1)

/-- The noise. -/
def noise : St := (-(Real.sqrt 2 / 2), 0, 0, 0)

theorem abs_fst_le (x y : St) : |x.1 - y.1| ≤ dist x y := by
  rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _

theorem abs_snd_le (x y : St) : |x.2.1 - y.2.1| ≤ dist x y := by
  rw [← Real.dist_eq, Prod.dist_eq, Prod.dist_eq]
  exact (le_max_left _ _).trans (le_max_right _ _)

theorem bl_sin : BL (fun x : St => Real.sin (2 * x.1)) := by
  refine BL.of_bound 2 1 (fun x y => ?_) fun x => Real.abs_sin_le_one _
  have h := Real.abs_sin_sub_sin_le (2 * x.1) (2 * y.1)
  rw [← mul_sub, abs_mul, abs_two] at h
  linarith [abs_fst_le x y]

theorem bl_cos : BL (fun x : St => Real.cos (2 * x.1)) := by
  refine BL.of_bound 2 1 (fun x y => ?_) fun x => Real.abs_cos_le_one _
  have h := Real.abs_cos_sub_cos_le (2 * x.1) (2 * y.1)
  rw [← mul_sub, abs_mul, abs_two] at h
  linarith [abs_fst_le x y]

theorem cosh_le_two {y : ℝ} (hy : y ∈ Icc (-2 : ℝ) 2) : Real.cosh y ≤ Real.cosh 2 := by
  rw [← Real.cosh_abs y]
  exact Real.cosh_le_cosh.2 (by rw [abs_abs, abs_two]; exact abs_le.2 hy)

theorem two_kl_mem (y : ℝ) : 2 * kl y ∈ Icc (-2 : ℝ) 2 := by
  have := kl_mem y
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem abs_sinh_le_cosh (y : ℝ) : |Real.sinh y| ≤ Real.cosh y := by
  rw [abs_le]
  have h1 := Real.cosh_add_sinh y
  have h2 := Real.cosh_sub_sinh y
  have := Real.exp_pos y
  have := Real.exp_pos (-y)
  constructor <;> linarith

theorem bl_kl {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (hb : ∀ y ∈ Icc (-2 : ℝ) 2, |f' y| ≤ Real.cosh 2)
    (hb' : ∀ y ∈ Icc (-2 : ℝ) 2, |f y| ≤ Real.cosh 2) :
    BL (fun x : St => f (2 * kl x.2.1)) := by
  refine BL.of_bound (Real.cosh 2 * 2) (Real.cosh 2) (fun x y => ?_) fun x => hb' _ (two_kl_mem _)
  have h := (convex_Icc (-2 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := f') (C := Real.cosh 2) (fun z _ => (hf z).hasDerivWithinAt)
    (fun z hz => by rw [Real.norm_eq_abs]; exact hb z hz) (two_kl_mem y.2.1) (two_kl_mem x.2.1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_two] at h
  refine h.trans ?_
  rw [mul_assoc]
  have h1 := (abs_kl_sub x.2.1 y.2.1).trans (abs_snd_le x y)
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.cosh_pos 2).le

theorem bl_sinh : BL (fun x : St => Real.sinh (2 * kl x.2.1)) :=
  bl_kl Real.hasDerivAt_sinh
    (fun y hy => by rw [abs_of_pos (Real.cosh_pos y)]; exact cosh_le_two hy)
    fun y hy => (abs_sinh_le_cosh y).trans (cosh_le_two hy)

theorem bl_cosh : BL (fun x : St => Real.cosh (2 * kl x.2.1)) :=
  bl_kl Real.hasDerivAt_cosh (fun y hy => (abs_sinh_le_cosh y).trans (cosh_le_two hy))
    fun y hy => by rw [abs_of_pos (Real.cosh_pos y)]; exact cosh_le_two hy

theorem bl_Dinv {δ : ℝ} (hδ : 0 < δ) : BL (fun x : St => (Dd δ x)⁻¹) := by
  refine BL.inv_max (f := fun x : St => Real.cosh (2 * kl x.2.1) - Real.cos (2 * x.1)) ?_ hδ
  obtain ⟨K, M, hK, hM, h1, h2⟩ := bl_cosh.bound
  obtain ⟨K', M', hK', hM', h1', h2'⟩ := bl_cos.bound
  refine BL.of_bound (K + K') (M + M') (fun x y => ?_) fun x =>
    (abs_sub _ _).trans (add_le_add (h2 x) (h2' x))
  rw [sub_sub_sub_comm, add_mul]
  exact (abs_sub _ _).trans (add_le_add (h1 x y) (h1' x y))

/-- **The tamed drift is bounded and Lipschitz.** -/
theorem drift_admissible {δ : ℝ} (hδ : 0 < δ) :
    (∃ K, LipschitzWith K (drift δ)) ∧ ∃ M, ∀ x, ‖drift δ x‖ ≤ M := by
  have h1 := (bl_sin.mul (bl_Dinv hδ)).mul (BL.const (1 / 2))
  have h2 := (bl_sinh.mul (bl_Dinv hδ)).mul (BL.const (-1 / 2))
  have h3 := ((bl_sinh.mul (bl_Dinv hδ)).mul (bl_sinh.mul (bl_Dinv hδ))).mul (BL.const (-1))
  obtain ⟨⟨K1, a1⟩, M1, b1⟩ := h1
  obtain ⟨⟨K2, a2⟩, M2, b2⟩ := h2
  obtain ⟨⟨K3, a3⟩, M3, b3⟩ := h3
  refine ⟨⟨_, a1.prodMk (a2.prodMk (a3.prodMk (LipschitzWith.const 1)))⟩,
    max M1 (max M2 (max M3 1)), fun x => ?_⟩
  simp only [Prod.norm_def, Real.norm_eq_abs]
  refine max_le_max (b1 x) (max_le_max (b2 x) (max_le_max (b3 x) (by simp [drift])))

/-! ### The generator -/

theorem dynkinGen_of_lines {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : E → E} {e : E}
    {F : E → ℝ} {x : E} (hF : ContDiffAt ℝ 2 F x) {A C : ℝ} {G : ℝ → ℝ}
    (h1 : HasDerivAt (fun r : ℝ => F (x + r • b x)) A 0)
    (h2 : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun r : ℝ => F (x + r • e)) (G r) r)
    (h3 : HasDerivAt G C 0) : dynkinGen b e F x = A + 1 / 2 * C := by
  rw [dynkinGen, fderiv_apply_eq_deriv_line (hF.differentiableAt (by norm_num)), h1.deriv,
    iteratedFDeriv_two_eq_deriv_deriv_line hF]
  have h4 : deriv (fun r : ℝ => F (x + r • e)) =ᶠ[𝓝 0] G := h2.mono fun r hr => hr.deriv
  rw [h4.deriv_eq, h3.deriv]

/-- The test functions `h(L, t) D^p (sinh 2Y)^n`. -/
def tf (h : ℝ × ℝ → ℝ) (p : ℝ) (n : ℕ) (x : St) : ℝ :=
  h x.2.2 * Dt x ^ p * Real.sinh (2 * x.2.1) ^ n

/-- The region off the pole. -/
def Off : Set St := {x | 0 < Dt x}

theorem contDiff_Dt : ContDiff ℝ 3 Dt := by
  unfold Dt
  exact (Real.contDiff_cosh.comp (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).sub
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst))

theorem isOpen_Off : IsOpen Off := isOpen_lt continuous_const contDiff_Dt.continuous

theorem contDiffOn_tf {h : ℝ × ℝ → ℝ} {V : Set St} (hh : ContDiffOn ℝ 3 (fun x : St => h x.2.2) V)
    (p : ℝ) (n : ℕ) : ContDiffOn ℝ 3 (tf h p n) (Off ∩ V) := by
  unfold tf
  refine ((hh.mono inter_subset_right).mul ?_).mul ?_
  · exact contDiff_Dt.contDiffOn.rpow_const_of_ne fun x hx => (ne_of_gt hx.1)
  · exact ((Real.contDiff_sinh.comp
      (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).pow n).contDiffOn

/-- The multiplier of `D^p (sinh 2Y)^n` under the generator. -/
def gm (p : ℝ) (n : ℕ) (x : St) : ℝ :=
  (p ^ 2 * Real.sin (2 * x.1) ^ 2 - p * Real.sinh (2 * x.2.1) ^ 2) / Dt x ^ 2 +
    (p * Real.cos (2 * x.1) - n * Real.cosh (2 * x.2.1)) / Dt x

theorem drift_eq {δ : ℝ} {x : St} (h0 : -1 ≤ x.2.1) (h1 : x.2.1 ≤ 1) (hD : δ ≤ Dt x) :
    drift δ x = (Real.sin (2 * x.1) / (2 * Dt x), -Real.sinh (2 * x.2.1) / (2 * Dt x),
      -(Real.sinh (2 * x.2.1) / Dt x) ^ 2, 1) := by
  have h : Dd δ x = Dt x := by
    rw [Dd, kl_of_mem h0 h1]; exact max_eq_right hD
  rw [drift, h, kl_of_mem h0 h1]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> simp only [div_eq_mul_inv, mul_inv] <;> ring

/-- **The generator of `h(L, t) D^p (sinh 2Y)^n`.** `h'` is the derivative of `h` along
`(-(sinh 2Y / D)², 1)`. -/
theorem gen_mono {δ : ℝ} (hδ : 0 < δ) {h : ℝ × ℝ → ℝ} {p : ℝ} {n : ℕ} {x : St}
    (h0 : -1 ≤ x.2.1) (h1 : x.2.1 ≤ 1) (hD : δ ≤ Dt x) (hh : ContDiffAt ℝ 2 (fun x : St => h x.2.2) x)
    {h' : ℝ} (hh' : HasDerivAt
      (fun r : ℝ => h (x.2.2.1 + r * -(Real.sinh (2 * x.2.1) / Dt x) ^ 2, x.2.2.2 + r * 1)) h' 0) :
    dynkinGen (drift δ) noise (tf h p n) x =
      (h' + h x.2.2 * gm p n x) * (Dt x ^ p * Real.sinh (2 * x.2.1) ^ n) := by
  obtain ⟨X, Y, L, t⟩ := x
  simp only at h0 h1 hh'
  have hDp : 0 < Dt (X, Y, L, t) := hδ.trans_le hD
  set D := Dt (X, Y, L, t) with hDdef
  have hDe : D = Real.cosh (2 * Y) - Real.cos (2 * X) := rfl
  have hC : ContDiffAt ℝ 2 (tf h p n) (X, Y, L, t) := by
    unfold tf
    refine (hh.mul ?_).mul ?_
    · exact (contDiff_Dt.of_le (by norm_num)).contDiffAt.rpow_const_of_ne hDp.ne'
    · exact (((Real.contDiff_sinh.comp
        (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).pow n)).contDiffAt
  have hl : ∀ a c : ℝ, HasDerivAt (fun r : ℝ => 2 * (a + r * c)) (2 * c) 0 := fun a c => by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const c).const_add a).const_mul 2
  set ξ := Real.sin (2 * X) / (2 * D) with hξ
  set η := -Real.sinh (2 * Y) / (2 * D) with hη
  set c := Real.sqrt 2 / 2 with hc
  have hc2 : c ^ 2 = 1 / 2 := by rw [hc, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  -- the drift direction
  have d1 : HasDerivAt (fun r : ℝ => Real.cosh (2 * (Y + r * η)) - Real.cos (2 * (X + r * ξ)))
      (Real.sinh (2 * Y) * (2 * η) + Real.sin (2 * X) * (2 * ξ)) 0 := by
    have a := (hl Y η).cosh
    have b := (hl X ξ).cos
    simp only [zero_mul, add_zero] at a b
    exact (a.sub b).congr_deriv (by ring)
  have d2 := d1.rpow_const (p := p) (Or.inl (by simpa [← hDe] using hDp.ne'))
  have d3 : HasDerivAt (fun r : ℝ => Real.sinh (2 * (Y + r * η)) ^ n)
      (n * Real.sinh (2 * Y) ^ (n - 1) * (Real.cosh (2 * Y) * (2 * η))) 0 := by
    have a := (hl Y η).sinh
    simp only [zero_mul, add_zero] at a
    simpa only [zero_mul, add_zero] using a.fun_pow n
  have d4 := (hh'.mul d2).mul d3
  have e1 : ∀ r : ℝ, tf h p n ((X, Y, L, t) + r • drift δ (X, Y, L, t)) =
      h (L + r * -(Real.sinh (2 * Y) / D) ^ 2, t + r * 1) *
        (Real.cosh (2 * (Y + r * η)) - Real.cos (2 * (X + r * ξ))) ^ p *
          Real.sinh (2 * (Y + r * η)) ^ n := by
    intro r
    rw [drift_eq (x := (X, Y, L, t)) h0 h1 hD]
    rfl
  -- the noise direction
  have g0 : ∀ r : ℝ, HasDerivAt (fun r : ℝ => Real.cosh (2 * Y) - Real.cos (2 * (X + r * -c)))
      (-(2 * c) * Real.sin (2 * (X + r * -c))) r := by
    intro r
    have hl' : HasDerivAt (fun r : ℝ => 2 * (X + r * -c)) (2 * -c) r := by
      simpa using (((hasDerivAt_id r).mul_const (-c)).const_add X).const_mul 2
    exact (hl'.cos.const_sub _).congr_deriv (by ring)
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < Real.cosh (2 * Y) - Real.cos (2 * (X + r * -c)) := by
    refine (g0 0).continuousAt.eventually (lt_mem_nhds ?_)
    simpa [← hDe] using hDp
  have e2 : ∀ r : ℝ, tf h p n ((X, Y, L, t) + r • noise) =
      h (L, t) * (Real.cosh (2 * Y) - Real.cos (2 * (X + r * -c))) ^ p * Real.sinh (2 * Y) ^ n := by
    intro r
    simp only [tf, Dt, noise, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, mul_zero, add_zero]
    rfl
  have g1 : ∀ r : ℝ, 0 < Real.cosh (2 * Y) - Real.cos (2 * (X + r * -c)) → HasDerivAt
      (fun r : ℝ => tf h p n ((X, Y, L, t) + r • noise))
      (h (L, t) * Real.sinh (2 * Y) ^ n * (-(2 * c) * Real.sin (2 * (X + r * -c)) * p *
        (Real.cosh (2 * Y) - Real.cos (2 * (X + r * -c))) ^ (p - 1))) r := by
    intro r hr
    simp only [e2]
    exact ((((g0 r).rpow_const (p := p) (Or.inl hr.ne')).const_mul (h (L, t))).mul_const _).congr_deriv
      (by ring)
  have g2 : HasDerivAt (fun r : ℝ => h (L, t) * Real.sinh (2 * Y) ^ n *
      (-(2 * c) * Real.sin (2 * (X + r * -c)) * p *
        (Real.cosh (2 * Y) - Real.cos (2 * (X + r * -c))) ^ (p - 1)))
      (h (L, t) * Real.sinh (2 * Y) ^ n * ((4 * c ^ 2 * Real.cos (2 * X)) * p * D ^ (p - 1) +
        4 * c ^ 2 * Real.sin (2 * X) ^ 2 * p * (p - 1) * D ^ (p - 1 - 1))) 0 := by
    have a := (hl X (-c)).sin
    have b := (g0 0).rpow_const (p := p - 1) (Or.inl (by simpa [← hDe] using hDp.ne'))
    simp only [zero_mul, add_zero, ← hDe] at a b
    have := (((a.const_mul (-(2 * c))).mul_const p).mul b).const_mul (h (L, t) * Real.sinh (2 * Y) ^ n)
    refine this.congr_deriv ?_
    simp only [zero_mul, add_zero, ← hDe]
    ring
  rw [dynkinGen_of_lines hC (d4.congr_of_eventuallyEq (Eventually.of_forall e1))
    (hev.mono fun r hr => g1 r hr) g2]
  simp only [Pi.mul_apply, zero_mul, add_zero, ← hDe, gm]
  rw [show (4 : ℝ) * c ^ 2 = 2 by rw [hc2]; norm_num, Real.rpow_sub_one hDp.ne' (p - 1),
    Real.rpow_sub_one hDp.ne' p, hξ, hη]
  have hs : (n : ℝ) * Real.sinh (2 * Y) ^ (n - 1) * Real.sinh (2 * Y) = n * Real.sinh (2 * Y) ^ n := by
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  have hs' : (n : ℝ) * Real.sinh (2 * Y) ^ (n - 1) *
      (Real.cosh (2 * Y) * (2 * (-Real.sinh (2 * Y) / (2 * D)))) =
      -(n * Real.sinh (2 * Y) ^ n * Real.cosh (2 * Y) / D) := by
    rw [← hs]; field_simp
  rw [hs', ← hDdef]
  field_simp
  ring

end IGBlueprint.Lib.ExtAlbertsKozdronLawler
