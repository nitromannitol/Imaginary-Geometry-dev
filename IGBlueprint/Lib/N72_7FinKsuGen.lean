import IGBlueprint.Lib.N72_7FinKsiCut
import IGBlueprint.Lib.GapPath
import QuantumZipper.Proofs.RS.LocalDynkinSuper
import QuantumZipper.Proofs.Thm11.FrozenLocalDynkin

/-!
# Node 72.7, `SurvP`: the weight of two gaps

`Gf K (u, z) = u^(1-4/K) z^(4/K) (u+z)^((K-4)/4)`, written as an exponential; it is `Fl K u z` on the positive quadrant (`Fl_eq`). `gen_Gf`: its generator
for the drift `(2/u - ρ/z, (ρ+2)/z)`, `ρ = crit K`, and the noise `(√K, -√K)` is `0`. `Gf_mono`: it increases in both gaps.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology QuantumZipper QuantumZipper.FrozenMart
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Ksu

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_7Fin.Ksi (Fl)

variable {K : ℝ} {v d : ℝ × ℝ} {r : ℝ}

/-- The logarithm of the weight. -/
def Lf (K : ℝ) (v : ℝ × ℝ) : ℝ := (1 - 4 / K) * Real.log v.1 + 4 / K * Real.log v.2 + (K - 4) / 4 * Real.log (v.1 + v.2)

/-- **The weight.** -/
def Gf (K : ℝ) (v : ℝ × ℝ) : ℝ := Real.exp (Lf K v)

/-- The quadrant. -/
def Qo : Set (ℝ × ℝ) := {v | 0 < v.1 ∧ 0 < v.2}

/-- The noise. -/
def en (K : ℝ) : ℝ × ℝ := (√K, -√K)

theorem isOpen_Qo : IsOpen Qo := (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)

theorem Fl_eq {u z : ℝ} (hu : 0 < u) (hz : 0 < z) : Fl K u z = Gf K (u, z) := by
  unfold Fl Gf Lf
  rw [Real.rpow_def_of_pos hu, Real.rpow_def_of_pos hz, Real.rpow_def_of_pos (add_pos hu hz), ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

theorem Gf_mono (hK : 4 < K) {η : ℝ} (hη : 0 < η) (h1 : η ≤ v.1) (h2 : η ≤ v.2) : Gf K (η, η) ≤ Gf K v := by
  have hk : 0 < K := by linarith
  have a1 : 0 ≤ 1 - 4 / K := by rw [sub_nonneg, div_le_one hk]; exact hK.le
  have a2 : 0 ≤ 4 / K := by positivity
  have a3 : 0 ≤ (K - 4) / 4 := by linarith
  refine Real.exp_le_exp.2 (add_le_add (add_le_add ?_ ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log hη h1) a1
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log hη h2) a2
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log (by show 0 < η + η; linarith) (add_le_add h1 h2)) a3

theorem contDiffOn_Gf (K : ℝ) : ContDiffOn ℝ 3 (Gf K) Qo := by
  have h1 : ContDiffOn ℝ 3 (fun v : ℝ × ℝ => Real.log v.1) Qo := contDiff_fst.contDiffOn.log fun v hv => hv.1.ne'
  have h2 : ContDiffOn ℝ 3 (fun v : ℝ × ℝ => Real.log v.2) Qo := contDiff_snd.contDiffOn.log fun v hv => hv.2.ne'
  have h3 : ContDiffOn ℝ 3 (fun v : ℝ × ℝ => Real.log (v.1 + v.2)) Qo :=
    (contDiff_fst.add contDiff_snd).contDiffOn.log fun v hv => (add_pos hv.1 hv.2).ne'
  exact (((contDiffOn_const.mul h1).add (contDiffOn_const.mul h2)).add (contDiffOn_const.mul h3)).exp

/-! ### Derivatives along lines -/

theorem deriv_lg {x p r : ℝ} (h : x + r * p ≠ 0) : HasDerivAt (fun r : ℝ => Real.log (x + r * p)) (p / (x + r * p)) r := by
  have h1 : HasDerivAt (fun r : ℝ => x + r * p) p r := by simpa using ((hasDerivAt_id r).mul_const p).const_add x
  exact h1.log h

theorem deriv_iv {x p r : ℝ} (h : x + r * p ≠ 0) : HasDerivAt (fun r : ℝ => p / (x + r * p)) (-(p ^ 2 / (x + r * p) ^ 2)) r := by
  have h1 : HasDerivAt (fun r : ℝ => x + r * p) p r := by simpa using ((hasDerivAt_id r).mul_const p).const_add x
  refine ((h1.inv h).const_mul p).congr_deriv ?_
  ring

/-- The slope of the logarithm of the weight along a line. -/
def Sf (K : ℝ) (v d : ℝ × ℝ) (r : ℝ) : ℝ :=
  (1 - 4 / K) * (d.1 / (v.1 + r * d.1)) + 4 / K * (d.2 / (v.2 + r * d.2)) + (K - 4) / 4 * ((d.1 + d.2) / (v.1 + v.2 + r * (d.1 + d.2)))

theorem line_ne (h : v + r • d ∈ Qo) : v.1 + r * d.1 ≠ 0 ∧ v.2 + r * d.2 ≠ 0 ∧ v.1 + v.2 + r * (d.1 + d.2) ≠ 0 := by
  obtain ⟨h1, h2⟩ := h
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  exact ⟨h1.ne', h2.ne', by nlinarith⟩

theorem deriv_Lf (h : v + r • d ∈ Qo) : HasDerivAt (fun r : ℝ => Lf K (v + r • d)) (Sf K v d r) r := by
  obtain ⟨h1, h2, h3⟩ := line_ne h
  have := (((deriv_lg h1).const_mul (1 - 4 / K)).add ((deriv_lg h2).const_mul (4 / K))).add ((deriv_lg h3).const_mul ((K - 4) / 4))
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  simp only [Lf, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Pi.add_apply]
  rw [show v.1 + r * d.1 + (v.2 + r * d.2) = v.1 + v.2 + r * (d.1 + d.2) by ring]

theorem deriv_Gf (h : v + r • d ∈ Qo) : HasDerivAt (fun r : ℝ => Gf K (v + r • d)) (Gf K (v + r • d) * Sf K v d r) r := (deriv_Lf h).exp

theorem deriv_Sf (h : v ∈ Qo) : HasDerivAt (Sf K v d) ((1 - 4 / K) * -(d.1 ^ 2 / v.1 ^ 2) + 4 / K * -(d.2 ^ 2 / v.2 ^ 2) +
    (K - 4) / 4 * -((d.1 + d.2) ^ 2 / (v.1 + v.2) ^ 2)) 0 := by
  obtain ⟨h1, h2, h3⟩ := line_ne (v := v) (d := d) (r := 0) (by simpa using h)
  have := (((deriv_iv h1).const_mul (1 - 4 / K)).add ((deriv_iv h2).const_mul (4 / K))).add ((deriv_iv h3).const_mul ((K - 4) / 4))
  simp only [zero_mul, add_zero] at this
  exact this

/-- **The generator of the weight is zero.** -/
theorem gen_Gf (hK : 0 < K) (hv : v ∈ Qo) {b : ℝ × ℝ → ℝ × ℝ} (hb : b v = (2 / v.1 - crit K / v.2, (crit K + 2) / v.2)) :
    dynkinGen b (en K) (Gf K) v = 0 := by
  have hcd : ContDiffAt ℝ 3 (Gf K) v := (contDiffOn_Gf K).contDiffAt (isOpen_Qo.mem_nhds hv)
  have h0 : ∀ d : ℝ × ℝ, v + (0 : ℝ) • d ∈ Qo := fun d => by simpa using hv
  have hev : ∀ᶠ r : ℝ in 𝓝 0, v + r • en K ∈ Qo := by
    have hc : Continuous fun r : ℝ => v + r • en K := by fun_prop
    exact (hc.tendsto 0).eventually (isOpen_Qo.mem_nhds (h0 _))
  unfold dynkinGen
  rw [fderiv_apply_eq_deriv_line (hcd.differentiableAt (by norm_num)), iteratedFDeriv_two_eq_deriv_deriv_line (hcd.of_le (by norm_num)),
    (deriv_Gf (h0 _)).deriv]
  have h1 : deriv (fun r : ℝ => Gf K (v + r • en K)) =ᶠ[𝓝 0] fun r => Gf K (v + r • en K) * Sf K v (en K) r := hev.mono fun r hr => (deriv_Gf hr).deriv
  have h2 : deriv (fun r : ℝ => Gf K (v + r • en K) * Sf K v (en K) r) 0 = _ := ((deriv_Gf (h0 (en K))).mul (deriv_Sf (d := en K) hv)).deriv
  rw [h1.deriv_eq, h2, hb]
  obtain ⟨p1, p2⟩ := hv
  have p3 : v.1 + v.2 ≠ 0 := (add_pos p1 p2).ne'
  have hs : √K ^ 2 = K := Real.sq_sqrt hK.le
  simp only [Sf, en, zero_smul, add_zero, zero_mul, add_neg_cancel, zero_div, mul_zero, neg_sq, hs]
  have e : ∀ x y : ℝ, (1 - 4 / K) * (√K / x) + 4 / K * (-√K / y) = √K * ((1 - 4 / K) / x - 4 / K / y) := fun x y => by ring
  rw [e]
  unfold crit
  generalize Gf K v = G
  have e2 : G * (√K * ((1 - 4 / K) / v.1 - 4 / K / v.2)) * (√K * ((1 - 4 / K) / v.1 - 4 / K / v.2)) = G * K * ((1 - 4 / K) / v.1 - 4 / K / v.2) ^ 2 := by
    linear_combination G * ((1 - 4 / K) / v.1 - 4 / K / v.2) ^ 2 * hs
  rw [e2]
  field_simp
  ring

end IGBlueprint.Lib.N72_7Fin.Ksu
