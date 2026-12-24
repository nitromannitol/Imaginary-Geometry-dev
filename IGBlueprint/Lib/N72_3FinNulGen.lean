import IGBlueprint.Lib.GapPath
import QuantumZipper.Proofs.RS.LocalDynkinSuper
import QuantumZipper.Proofs.Thm11.FrozenLocalDynkin

/-!
# Node 72.3, `NullStep`: the weight of two curves which start at the tip

A circle point at the gap `b` on one side of the driver and a circle point at the gap `a` on the other side, with `l` the logarithm of the derivative of
the flow at the first one. `nuF κ (b, a, l) = e^l sin(b/2) sin(a/2)^α sin((a+b)/2)^γ` with `α = 1 - 4/κ`, `γ = (κ-4)/2` is a supermartingale
(`gen_nuF_le`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology QuantumZipper QuantumZipper.FrozenMart
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint.Lib.GapPath

/-- The exponent of the second gap. -/
def nα (κ : ℝ) : ℝ := 1 - 4 / κ

/-- The exponent of the sum. -/
def nγ (κ : ℝ) : ℝ := (κ - 4) / 2

/-- The logarithm of the weight. -/
def nuL (κ : ℝ) (v : ℝ × ℝ × ℝ) : ℝ :=
  v.2.2 + Real.log (Real.sin (v.1 / 2)) + nα κ * Real.log (Real.sin (v.2.1 / 2)) + nγ κ * Real.log (Real.sin ((v.1 + v.2.1) / 2))

/-- **The weight.** -/
def nuF (κ : ℝ) (v : ℝ × ℝ × ℝ) : ℝ := Real.exp (nuL κ v)

/-- The domain of the weight. -/
def nuO : Set (ℝ × ℝ × ℝ) := {v | 0 < v.1 ∧ 0 < v.2.1 ∧ v.1 + v.2.1 < 2 * π}

/-- The drift, tamed at `ε`. -/
def nuB (ε : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (gDrift 1 0 ε v.1, gDrift 1 0 ε v.2.1, -(1 + gDrift 1 0 ε v.1 ^ 2) / 2)

/-- The noise. -/
def nuE (κ : ℝ) : ℝ × ℝ × ℝ := (-Real.sqrt κ, Real.sqrt κ, 0)

theorem isOpen_nuO : IsOpen nuO :=
  (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
    (isOpen_lt (continuous_fst.add (continuous_fst.comp continuous_snd)) continuous_const))

theorem nuO_sin {v : ℝ × ℝ × ℝ} (hv : v ∈ nuO) :
    0 < Real.sin (v.1 / 2) ∧ 0 < Real.sin (v.2.1 / 2) ∧ 0 < Real.sin ((v.1 + v.2.1) / 2) := by
  obtain ⟨h1, h2, h3⟩ := hv
  exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith), Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩

theorem contDiffOn_nuL (κ : ℝ) : ContDiffOn ℝ 3 (nuL κ) nuO := by
  have c1 : ContDiff ℝ 3 fun v : ℝ × ℝ × ℝ => v.1 := contDiff_fst
  have c2 : ContDiff ℝ 3 fun v : ℝ × ℝ × ℝ => v.2.1 := contDiff_fst.comp contDiff_snd
  have c3 : ContDiff ℝ 3 fun v : ℝ × ℝ × ℝ => v.2.2 := contDiff_snd.comp contDiff_snd
  have h1 : ContDiffOn ℝ 3 (fun v : ℝ × ℝ × ℝ => Real.log (Real.sin (v.1 / 2))) nuO :=
    (Real.contDiff_sin.comp (c1.div_const 2)).contDiffOn.log fun v hv => (nuO_sin hv).1.ne'
  have h2 : ContDiffOn ℝ 3 (fun v : ℝ × ℝ × ℝ => Real.log (Real.sin (v.2.1 / 2))) nuO :=
    (Real.contDiff_sin.comp (c2.div_const 2)).contDiffOn.log fun v hv => (nuO_sin hv).2.1.ne'
  have h3 : ContDiffOn ℝ 3 (fun v : ℝ × ℝ × ℝ => Real.log (Real.sin ((v.1 + v.2.1) / 2))) nuO :=
    (Real.contDiff_sin.comp ((c1.add c2).div_const 2)).contDiffOn.log fun v hv => (nuO_sin hv).2.2.ne'
  exact ((c3.contDiffOn.add h1).add (contDiffOn_const.mul h2)).add (contDiffOn_const.mul h3)

theorem contDiffOn_nuF (κ : ℝ) : ContDiffOn ℝ 3 (nuF κ) nuO := (contDiffOn_nuL κ).exp

/-! ### Derivatives along lines -/

/-- The derivative of `log sin (x/2)` along a line. -/
theorem deriv_ls {b p r : ℝ} (h : Real.sin ((b + r * p) / 2) ≠ 0) :
    HasDerivAt (fun r => Real.log (Real.sin ((b + r * p) / 2))) (p / 2 * Real.cot ((b + r * p) / 2)) r := by
  have h1 : HasDerivAt (fun r : ℝ => (b + r * p) / 2) (p / 2) r := by
    simpa using (((hasDerivAt_id r).mul_const p).const_add b).div_const 2
  refine (h1.sin.log h).congr_deriv ?_
  rw [Real.cot_eq_cos_div_sin]; ring

theorem deriv_ct {b p r : ℝ} (h : Real.sin ((b + r * p) / 2) ≠ 0) :
    HasDerivAt (fun r => Real.cot ((b + r * p) / 2)) (-(p / 2) * (1 + Real.cot ((b + r * p) / 2) ^ 2)) r := by
  have h1 : HasDerivAt (fun r : ℝ => b + r * p) p r := by
    simpa using ((hasDerivAt_id r).mul_const p).const_add b
  refine ((GapContraction.hasDerivAt_cot_half h).comp r h1).congr_deriv ?_
  rw [Real.cot_eq_cos_div_sin]
  have := Real.sin_sq_add_cos_sq ((b + r * p) / 2)
  field_simp
  linear_combination p * this

variable {κ : ℝ} {v : ℝ × ℝ × ℝ}

/-- The slope of the logarithm of the weight along a line. -/
def nuS (κ : ℝ) (v d : ℝ × ℝ × ℝ) (r : ℝ) : ℝ :=
  d.2.2 + d.1 / 2 * Real.cot ((v.1 + r * d.1) / 2) + nα κ * (d.2.1 / 2 * Real.cot ((v.2.1 + r * d.2.1) / 2)) +
    nγ κ * ((d.1 + d.2.1) / 2 * Real.cot ((v.1 + v.2.1 + r * (d.1 + d.2.1)) / 2))

theorem line_eq (v d : ℝ × ℝ × ℝ) (r : ℝ) : nuL κ (v + r • d) = v.2.2 + r * d.2.2 + Real.log (Real.sin ((v.1 + r * d.1) / 2)) +
    nα κ * Real.log (Real.sin ((v.2.1 + r * d.2.1) / 2)) + nγ κ * Real.log (Real.sin ((v.1 + v.2.1 + r * (d.1 + d.2.1)) / 2)) := by
  simp only [nuL, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show v.1 + r * d.1 + (v.2.1 + r * d.2.1) = v.1 + v.2.1 + r * (d.1 + d.2.1) by ring]

theorem sin_line {d : ℝ × ℝ × ℝ} {r : ℝ} (h : v + r • d ∈ nuO) : Real.sin ((v.1 + r * d.1) / 2) ≠ 0 ∧ Real.sin ((v.2.1 + r * d.2.1) / 2) ≠ 0 ∧
    Real.sin ((v.1 + v.2.1 + r * (d.1 + d.2.1)) / 2) ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := nuO_sin h
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2 h3
  rw [show v.1 + r * d.1 + (v.2.1 + r * d.2.1) = v.1 + v.2.1 + r * (d.1 + d.2.1) by ring] at h3
  exact ⟨h1.ne', h2.ne', h3.ne'⟩

theorem deriv_nuL {d : ℝ × ℝ × ℝ} {r : ℝ} (h : v + r • d ∈ nuO) : HasDerivAt (fun r : ℝ => nuL κ (v + r • d)) (nuS κ v d r) r := by
  obtain ⟨h1, h2, h3⟩ := sin_line h
  have h0 : HasDerivAt (fun r : ℝ => v.2.2 + r * d.2.2) d.2.2 r := by simpa using ((hasDerivAt_id r).mul_const d.2.2).const_add v.2.2
  have := ((h0.add (deriv_ls h1)).add ((deriv_ls h2).const_mul (nα κ))).add ((deriv_ls h3).const_mul (nγ κ))
  exact this.congr_of_eventuallyEq (Eventually.of_forall fun r => line_eq v d r)

theorem deriv_nuF {d : ℝ × ℝ × ℝ} {r : ℝ} (h : v + r • d ∈ nuO) :
    HasDerivAt (fun r : ℝ => nuF κ (v + r • d)) (nuF κ (v + r • d) * nuS κ v d r) r := (deriv_nuL h).exp

theorem deriv_nuS {d : ℝ × ℝ × ℝ} (h : v ∈ nuO) : HasDerivAt (nuS κ v d) (d.1 / 2 * (-(d.1 / 2) * (1 + Real.cot (v.1 / 2) ^ 2)) +
    nα κ * (d.2.1 / 2 * (-(d.2.1 / 2) * (1 + Real.cot (v.2.1 / 2) ^ 2))) +
    nγ κ * ((d.1 + d.2.1) / 2 * (-((d.1 + d.2.1) / 2) * (1 + Real.cot ((v.1 + v.2.1) / 2) ^ 2)))) 0 := by
  obtain ⟨h1, h2, h3⟩ := sin_line (v := v) (d := d) (r := 0) (by simpa using h)
  have := ((((deriv_ct h1).const_mul (d.1 / 2)).const_add d.2.2).add (((deriv_ct h2).const_mul (d.2.1 / 2)).const_mul (nα κ))).add
    (((deriv_ct h3).const_mul ((d.1 + d.2.1) / 2)).const_mul (nγ κ))
  simp only [zero_mul, add_zero] at this
  exact this

theorem cot_sum {x y : ℝ} (hx : Real.sin x ≠ 0) (hy : Real.sin y ≠ 0) (h : Real.sin (x + y) ≠ 0) :
    Real.cot (x + y) * (Real.cot x + Real.cot y) = Real.cot x * Real.cot y - 1 := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_mul_eq_mul_div, div_eq_iff h, Real.sin_add, Real.cos_add]
  field_simp
  ring

/-- **The generator of the weight.** -/
theorem gen_nuF (hκ : 0 < κ) (hv : v ∈ nuO) {b : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hb : b v = (Real.cot (v.1 / 2), Real.cot (v.2.1 / 2),
    -(1 + Real.cot (v.1 / 2) ^ 2) / 2)) : dynkinGen b (nuE κ) (nuF κ) v = nuF κ v * (-(κ / 8) * (1 + nα κ) - nγ κ / 2 - 1 / 2) := by
  have hcd : ContDiffAt ℝ 3 (nuF κ) v := (contDiffOn_nuF κ).contDiffAt (isOpen_nuO.mem_nhds hv)
  have h0 : ∀ d : ℝ × ℝ × ℝ, v + (0 : ℝ) • d ∈ nuO := fun d => by simpa using hv
  have hev : ∀ᶠ r : ℝ in 𝓝 0, v + r • nuE κ ∈ nuO := by
    have hc : Continuous fun r : ℝ => v + r • nuE κ := by fun_prop
    exact (hc.tendsto 0).eventually (isOpen_nuO.mem_nhds (h0 _))
  unfold dynkinGen
  rw [fderiv_apply_eq_deriv_line (hcd.differentiableAt (by norm_num)), iteratedFDeriv_two_eq_deriv_deriv_line (hcd.of_le (by norm_num)),
    (deriv_nuF (h0 _)).deriv]
  have h1 : deriv (fun r : ℝ => nuF κ (v + r • nuE κ)) =ᶠ[𝓝 0] fun r => nuF κ (v + r • nuE κ) * nuS κ v (nuE κ) r :=
    hev.mono fun r hr => (deriv_nuF hr).deriv
  have h2 : deriv (fun r : ℝ => nuF κ (v + r • nuE κ) * nuS κ v (nuE κ) r) 0 = _ := ((deriv_nuF (h0 (nuE κ))).mul (deriv_nuS (d := nuE κ) hv)).deriv
  rw [h1.deriv_eq, h2]
  obtain ⟨s1, s2, s3⟩ := nuO_sin hv
  have hC : nγ κ * (Real.cot ((v.1 + v.2.1) / 2) * (Real.cot (v.1 / 2) + Real.cot (v.2.1 / 2))) =
      nγ κ * (Real.cot (v.1 / 2) * Real.cot (v.2.1 / 2) - 1) := by
    rw [show (v.1 + v.2.1) / 2 = v.1 / 2 + v.2.1 / 2 by ring] at s3 ⊢
    rw [cot_sum s1.ne' s2.ne' s3.ne']
  have hs : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
  have hα : κ * nα κ = κ - 4 := by unfold nα; field_simp
  have hγ : nγ κ = κ * nα κ / 2 := by rw [hα]; rfl
  rw [hb]
  simp only [nuS, nuE, zero_smul, add_zero, zero_mul]
  set A := Real.cot (v.2.1 / 2)
  set B := Real.cot (v.1 / 2)
  set C := Real.cot ((v.1 + v.2.1) / 2)
  set F := nuF κ v
  linear_combination F / 2 * hC + F * (B ^ 2 / 8 - B * A * nα κ / 4 + nα κ ^ 2 * A ^ 2 / 8 - (1 + B ^ 2) / 8 - nα κ * (1 + A ^ 2) / 8) * hs +
    F * nα κ * A ^ 2 / 8 * hα + F * A * B / 2 * hγ

theorem gen_nuF_le (hκ : 4 < κ) {ε : ℝ} (hv : v ∈ nuO) (h1 : v.1 ∈ Icc ε (2 * π - ε)) (h2 : v.2.1 ∈ Icc ε (2 * π - ε)) :
    dynkinGen (nuB ε) (nuE κ) (nuF κ) v ≤ 0 := by
  have hκ0 : 0 < κ := by linarith
  rw [gen_nuF hκ0 hv (by simp only [nuB, gDrift_of_mem h1, gDrift_of_mem h2, one_mul, sub_zero])]
  have hα : 0 < nα κ := by unfold nα; rw [sub_pos, div_lt_one hκ0]; exact hκ
  have hγ : 0 < nγ κ := by unfold nγ; linarith
  refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
  have : 0 < κ / 8 * (1 + nα κ) := by positivity
  linarith

end IGBlueprint.Lib.N72_3Fin
