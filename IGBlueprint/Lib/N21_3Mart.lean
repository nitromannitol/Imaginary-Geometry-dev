import IGBlueprint.Lib.N21_3VarFix
import IGBlueprint.Lib.N21_3Char
import IGBlueprint.Lib.N21_3Adm
import QuantumZipper.Proofs.Complex.KoebeCovering

set_option autoImplicit false
noncomputable section

open Complex Set Metric MeasureTheory ProbabilityTheory Filter TopologicalSpace
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open scoped Real

/-! # Node 21.3: the martingale of the centre

IG.tex 9165-9184: "By harmonic averaging `P_t(p) = 1`, so `G_pp = G_0(p, p) − t`. Thus
`exp(iξN_t + ξ²t/2)` is a martingale for `ξ ∈ ωℤ` by `Z_{ξp}`." Under a plane prescription, read
the field with one fixed radial unit-mass test `ψ ≥ 0` in the reciprocal coordinate, supported in
`|z| ≤ δ < c₀ e^{-T}` (`c₀` Koebe's covering constant, so the ball lies in every reciprocal image up
to time `T`, `closedBall_subset_recipImage_koebe`). With `N_t = centerValue` the centre value of the
regular mean (IG.tex (center)) and the record filtration `recFilt`:

  `E[exp(iξN_t) | 𝓖_s] = exp(iξN_s) e^{-ξ²(t-s)/2}`   for `s ≤ t ≤ T`, `rξ ∈ 2πℤ`
  (`condExp_exp_center`).

The proof: the conditional character of `ξ p̃` at each fixed time (`condExp_character_fixed` with
`apply_fixed`), the tower property of `exists_charMart`, the scaling `G(ξp̃) = ξ² G(p̃)`
(`greenCov_planeTest_smul`) and the variance identity `greenCov_fixed_sub`. The weight
`exp(−ξ²G_s(p̃)/2)` is `𝓖_s`-measurable since it is the modulus of the conditional character. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

/-- **The test ball from Koebe's covering theorem.** -/
theorem closedBall_subset_recipImage_koebe {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {δ : ℝ}
    (hδ : δ < QuantumZipper.CA.Koebe.koebeCovConst * Real.exp (-s)) :
    closedBall 0 δ ⊆ recipChart (e.inv s) '' ball 0 1 := by
  have h0 := zero_mem_trace e s
  have hcov := QuantumZipper.CA.Koebe.ball_subset_image_koebe (c := 0) (r := 1)
    (differentiableOn_recipChart hf h0) (injOn_recipChart hf h0)
  have hd : deriv (recipChart (e.inv s)) 0 = (Real.exp (-s) : ℂ) := hf.2.2
  rw [recipChart_zero hf, hd, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_one] at hcov
  exact (closedBall_subset_ball hδ).trans hcov

/-- The centre value `N_s` of the regular mean (IG.tex (center)). -/
def centerValue (e : PlaneRay) (p : Seed) (s : ℝ) : ℝ :=
  (e.lifted p.ρ s).harmonic p.q p.C 0 + p.b * s - π * p.σ

theorem mass_planeTest (ψ : LQGMetric.TestOn puncPlane) : mass (planeTest ψ) = ∫ z, ψ z := by
  have h := SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest invPlane ψ
    (fun _ => 1)
  simp only [one_mul] at h
  exact h

theorem norm_exp_I_mul (a : ℝ) : ‖Complex.exp (I * (a : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I a

/-- The fixed test ball lies in every reciprocal image up to time `T`. -/
theorem closedBall_subset_of_le {e : PlaneRay} (he : e.admissible) {δ T u : ℝ}
    (hδ : δ < QuantumZipper.CA.Koebe.koebeCovConst * Real.exp (-T)) (hu : u ≤ T) :
    closedBall (0 : ℂ) δ ⊆ recipChart (e.inv u) '' ball 0 1 :=
  closedBall_subset_recipImage_koebe (reciprocalDisk_inv he _) (hδ.trans_le
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hu))
      QuantumZipper.CA.Koebe.koebeCovConst_pos.le))

theorem resonant_smul_planeTest {p : Seed} (ψ : LQGMetric.TestOn puncPlane) (hψ1 : ∫ z, ψ z = 1)
    {ξ : ℝ} (hξ : ∃ k : ℤ, p.r * ξ = 2 * π * k) : resonant p.r (ξ • planeTest ψ) := by
  obtain ⟨k, hk⟩ := hξ
  refine ⟨k, ?_⟩
  have hmass : mass (ξ • planeTest ψ) = ξ * mass (planeTest ψ) := by
    simp only [mass, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact integral_const_mul ξ _
  rw [hmass, mass_planeTest, hψ1, mul_one, hk]

/-- **The conditional character of `ξ p̃` at a fixed time** in terms of the centre. -/
theorem condExp_char_center {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
    (ψ : LQGMetric.TestOn puncPlane) (hψ1 : ∫ z, ψ z = 1) {δ T : ℝ}
    (hδ : δ < QuantumZipper.CA.Koebe.koebeCovConst * Real.exp (-T))
    (hsupp : ∀ x, δ < ‖x‖ → ψ x = 0) (hrad : ∀ (c : Circle) (y : ℂ), ψ (c * y) = ψ y)
    {ξ : ℝ} (hξ : ∃ k : ℤ, p.r * ξ = 2 * π * k) {u : ℝ} (hu : u ≤ T) :
    J[fun x : PlanePair p => x.2.character (ξ • planeTest ψ) | recFilt J p.ρ u] =ᵐ[J]
      fun x => Complex.exp (I * ((ξ * centerValue x.1 p u : ℝ) : ℂ)) *
        ((Real.exp (-(ξ ^ 2 * greenCov (x.1.outside u) (planeTest ψ) (planeTest ψ)) / 2) : ℝ)
          : ℂ) := by
  obtain ⟨M, hM, -⟩ := exists_charMart J hJ
  have hm0 : mass (planeTest ψ) = 1 := (mass_planeTest ψ).trans hψ1
  have hres : ∃ k : ℤ, p.r * (ξ * mass (planeTest ψ)) = 2 * π * k := by
    rw [hm0, mul_one]; exact hξ
  have hψB : tsupport ψ ⊆ closedBall 0 δ :=
    tsupport_subset_closedBall (z := 0) (fun x hx => hsupp x (by rwa [sub_zero] at hx))
  have hBall : ∀ {e : PlaneRay} {u : ℝ}, e.admissible → u ≤ T →
      closedBall (0 : ℂ) δ ⊆ recipChart (e.inv u) '' ball 0 1 := fun he hu =>
    closedBall_subset_of_le he hδ hu
  classical
  let n : PlanePair p → ℤ := fun x => if h : ∃ n : ℤ, Represents (M u x) (x.1.outside u)
    (fun z => x.1.mean p u z + n * p.r) then h.choose else 0
  have hMφ : ∀ᵐ x ∂J, M u x (planeTest ψ) =
      (centerValue x.1 p u + n x * p.r) * mass (planeTest ψ) := by
    filter_upwards [(hM u).1, hJ.2.2.1] with x hx he
    have hex := hx.2
    have hn : Represents (M u x) (x.1.outside u) (fun z => x.1.mean p u z + n x * p.r) := by
      simp only [n, dif_pos hex]
      exact hex.choose_spec
    rw [mass_planeTest]
    exact apply_fixed (reciprocalDisk_inv he u) p (hBall he hu) ψ hsupp hrad hn
  have hc := condExp_character_fixed (hM u).2 (planeTest ψ) hres hMφ
  filter_upwards [hc, hJ.2.2.1] with x hx he
  refine hx.trans ?_
  have hsm := greenCov_planeTest_smul (reciprocalDisk_inv he u)
    (isClosed_trace_of_admissible he u) ψ (hψB.trans (hBall he hu)) ξ
  show charGaussian (ξ * centerValue x.1 p u * mass (planeTest ψ))
    (greenCov (x.1.outside u) (ξ • ⇑(planeTest ψ)) (ξ • ⇑(planeTest ψ))) = _
  rw [hsm, hm0, mul_one]
  unfold charGaussian
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The martingale of the centre** (IG.tex 9180-9184). -/
theorem condExp_exp_center {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
    (ψ : LQGMetric.TestOn puncPlane) (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∫ z, ψ z = 1) {δ T : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < QuantumZipper.CA.Koebe.koebeCovConst * Real.exp (-T))
    (hsupp : ∀ x, δ < ‖x‖ → ψ x = 0) (hrad : ∀ (c : Circle) (y : ℂ), ψ (c * y) = ψ y)
    {ξ : ℝ} (hξ : ∃ k : ℤ, p.r * ξ = 2 * π * k) {s t : ℝ} (hst : s ≤ t) (htT : t ≤ T) :
    J[fun x : PlanePair p => Complex.exp (I * ((ξ * centerValue x.1 p t : ℝ) : ℂ)) |
        recFilt J p.ρ s] =ᵐ[J]
      fun x => Complex.exp (I * ((ξ * centerValue x.1 p s : ℝ) : ℂ)) *
        ((Real.exp (-(ξ ^ 2 * (t - s)) / 2) : ℝ) : ℂ) := by
  haveI : IsProbabilityMeasure J := hJ.1
  obtain ⟨_, _, hmart⟩ := exists_charMart J hJ
  have hres' := resonant_smul_planeTest (p := p) ψ hψ1 hξ
  have hBall : ∀ {e : PlaneRay} {u : ℝ}, e.admissible → u ≤ T →
      closedBall (0 : ℂ) δ ⊆ recipChart (e.inv u) '' ball 0 1 := fun he hu =>
    closedBall_subset_of_le he hδ hu
  have hZu : ∀ u, u ≤ T →
      J[fun x : PlanePair p => x.2.character (ξ • planeTest ψ) | recFilt J p.ρ u] =ᵐ[J]
        fun x => Complex.exp (I * ((ξ * centerValue x.1 p u : ℝ) : ℂ)) *
          ((Real.exp (-(ξ ^ 2 * greenCov (x.1.outside u) (planeTest ψ) (planeTest ψ)) / 2) : ℝ)
            : ℂ) := fun u hu => condExp_char_center hJ ψ hψ1 hδ hsupp hrad hξ hu
  -- the variance identity
  have hVts : ∀ᵐ x ∂J, greenCov (x.1.outside t) (planeTest ψ) (planeTest ψ) =
      greenCov (x.1.outside s) (planeTest ψ) (planeTest ψ) - (t - s) := by
    filter_upwards [hJ.2.2.1] with x he
    have h := greenCov_fixed_sub (reciprocalDisk_inv he s) (reciprocalDisk_inv he t) hst
      (isClosed_trace_of_admissible he s) (isClosed_trace_of_admissible he t) ψ hψ0 hδ0
      (hBall he htT) hsupp hrad
    rw [hψ1] at h
    linarith
  set w : PlanePair p → ℝ := fun x =>
    Real.exp (-(ξ ^ 2 * greenCov (x.1.outside s) (planeTest ψ) (planeTest ψ)) / 2) with hw
  set K : ℝ := Real.exp (ξ ^ 2 * (t - s) / 2) with hK
  set Y : ℝ → PlanePair p → ℂ := fun u x => Complex.exp (I * ((ξ * centerValue x.1 p u : ℝ) : ℂ))
    with hY
  set Z : ℝ → PlanePair p → ℂ := fun u =>
    J[fun x : PlanePair p => x.2.character (ξ • planeTest ψ) | recFilt J p.ρ u] with hZ
  have hZs : Z s =ᵐ[J] fun x => Y s x * (w x : ℂ) := hZu s (hst.trans htT)
  have hZt : Z t =ᵐ[J] (fun x => w x * K) • Y t := by
    filter_upwards [hZu t htT, hVts] with x hx hv
    refine hx.trans ?_
    rw [hv, Pi.smul_apply', Complex.real_smul, mul_comm]
    congr 1
    rw [hw, hK]
    push_cast
    rw [← Complex.exp_add]
    congr 1
    ring
  have hYn : ∀ u x, ‖Y u x‖ = 1 := fun u x => norm_exp_I_mul _
  have hwpos : ∀ x, 0 < w x := fun x => Real.exp_pos _
  -- measurability of the weight
  have hwm : AEStronglyMeasurable[recFilt J p.ρ s] w J := by
    refine (stronglyMeasurable_condExp (m := recFilt J p.ρ s) (μ := J)
      (f := fun x : PlanePair p => x.2.character (ξ • planeTest ψ))).norm.aestronglyMeasurable.congr
      ?_
    filter_upwards [hZs] with x hx
    show ‖Z s x‖ = w x
    rw [hx, norm_mul, hYn, one_mul, Complex.norm_real, Real.norm_of_nonneg (hwpos x).le]
  have hZtm : StronglyMeasurable (Z t) :=
    (stronglyMeasurable_condExp (m := recFilt J p.ρ t) (μ := J)
      (f := fun x : PlanePair p => x.2.character (ξ • planeTest ψ))).mono ((recFilt J p.ρ).le t)
  have hYm : AEStronglyMeasurable (Y t) J := by
    have hmeas : Measurable fun z : ℂ => (‖z‖⁻¹ : ℝ) • z := by fun_prop
    refine (hmeas.comp_aemeasurable hZtm.aemeasurable).aestronglyMeasurable.congr ?_
    filter_upwards [hZt] with x hx
    show (‖Z t x‖⁻¹ : ℝ) • Z t x = Y t x
    have hwK : 0 < w x * K := mul_pos (hwpos x) (Real.exp_pos _)
    rw [hx, Pi.smul_apply', norm_smul, hYn, mul_one, Real.norm_of_nonneg hwK.le, smul_smul,
      inv_mul_cancel₀ hwK.ne', one_smul]
  have hYi : Integrable (Y t) J :=
    Integrable.of_bound hYm 1 (Eventually.of_forall fun x => (hYn t x).le)
  have hfYi : Integrable ((fun x => w x * K) • Y t) J := integrable_condExp.congr hZt
  have hpull := condExp_smul_of_aestronglyMeasurable_left (m := recFilt J p.ρ s)
    (hwm.mul_const K) hfYi hYi
  have htower : J[Z t | recFilt J p.ρ s] =ᵐ[J] Z s :=
    (hmart (ξ • planeTest ψ) hres').1.condExp_ae_eq hst
  have hcong := condExp_congr_ae (m := recFilt J p.ρ s) hZt
  filter_upwards [hpull, htower, hcong, hZs] with x h1 h2 h3 h4
  rw [h3, h1, h4, Pi.smul_apply', Complex.real_smul] at h2
  have hne : ((w x * K : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (mul_pos (hwpos x) (Real.exp_pos _)).ne'
  apply mul_left_cancel₀ hne
  rw [h2]
  have hKE' : K * Real.exp (-(ξ ^ 2 * (t - s)) / 2) = 1 := by
    rw [hK, ← Real.exp_add, show ξ ^ 2 * (t - s) / 2 + -(ξ ^ 2 * (t - s)) / 2 = 0 by ring,
      Real.exp_zero]
  have hKE : (K : ℂ) * ((Real.exp (-(ξ ^ 2 * (t - s)) / 2) : ℝ) : ℂ) = 1 := by
    exact_mod_cast hKE'
  show Y s x * (w x : ℂ) = ((w x * K : ℝ) : ℂ) * (Y s x * _)
  rw [Complex.ofReal_mul]
  linear_combination (-(Y s x * (w x : ℂ))) * hKE

end IGBlueprint.Lib.N21_3
