import IGBlueprint.Lib.N37_4FinTipMean
import IGBlueprint.Lib.N4_7Inv
import IGBlueprint.Lib.N26_1FinPlate
import LQGMetric.Field.MarkovWeyl3

/-!
# Node 37.4: the mean of a field given a part of it is harmonic

`lapT`: the Laplacian as a continuous map on tests. `harmonic_of_gen`: a distribution which kills the Laplacians of countably many tests with
support in `A` is harmonic in `A`. `harm_of_fib`: if a field has the Green form of `C` with a harmonic mean, and its conditional laws on an
event have the Green forms of open sets `A x ≤ C` with means `M x`, the means are harmonic in `A x`. The proof uses the exponential moments
of the field along the Laplacians.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Laplacian

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
open InteractingSLE.GFF (testIncl coe_testIncl)

/-- The derivative in a direction. -/
def dirT (U : Window) (v : ℂ) : Test U →L[ℝ] Test U := TestFunction.lineDerivCLM ℝ v

theorem dirT_apply {U : Window} (v : ℂ) (φ : Test U) (z : ℂ) : dirT U v φ z = fderiv ℝ φ z v := by
  rw [dirT, TestFunction.lineDerivCLM_apply_of_le le_top]
  exact (φ.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv

/-- The Laplacian of tests, with the constant of the Green form. -/
def lapT (U : Window) : Test U →L[ℝ] Test U := (-(2 * π)⁻¹ : ℝ) • ((dirT U 1).comp (dirT U 1) + (dirT U Complex.I).comp (dirT U Complex.I))

theorem lapT_apply {U : Window} (φ : Test U) (z : ℂ) : lapT U φ z = -(2 * π)⁻¹ * Δ (⇑φ) z := by
  have h : ∀ v, (⇑(dirT U v φ) : ℂ → ℝ) = fun y => fderiv ℝ φ y v := fun v => funext fun y => dirT_apply v φ y
  show -(2 * π)⁻¹ * (dirT U 1 (dirT U 1 φ) z + dirT U Complex.I (dirT U Complex.I φ) z) = _
  rw [dirT_apply, dirT_apply, h, h, QuantumZipper.K3.laplacian_eq_fderiv_fderiv (φ.contDiff.of_le (by simp))]

/-- A test as an element of the energy space. -/
def zsT {U : Window} (φ : Test U) : zsSub (U : Set ℂ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩

theorem lapT_eq {U : Window} (φ : Test U) : lapT U φ = cmTestOn (zsT φ) := TestFunction.ext fun z => by
  rw [lapT_apply]; rfl

/-- Tests supported in the finite unions of a countable basis. -/
def lgen (U : Window) (q : Finset ℕ × (ℕ × ℕ)) : Test U := testIncl (N4_7Inv.bW q.1 ⊓ U) U (distGen (N4_7Inv.bW q.1 ⊓ U) q.2)

variable {U A : Window}

theorem harmonic_of_gen (hAU : A ≤ U) (M : Fld U) (h : ∀ q, tsupport (lgen U q) ⊆ points A → M (lapT U (lgen U q)) = 0) :
    HarmonicDist M (points A) := by
  have key : ∀ ψ : Test U, tsupport ψ ⊆ points A → M (lapT U ψ) = 0 := fun ψ hψ => by
    obtain ⟨t, h1, h2⟩ := N4_7Inv.exists_cover ψ.hasCompactSupport.isCompact A.isOpen hψ
    set W : Window := N4_7Inv.bW t ⊓ U with hW
    have hWU : W ≤ U := inf_le_right
    let ψ' : Test W := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, fun z hz => ⟨h1 hz, ψ.tsupport_subset hz⟩⟩
    have e : testIncl W U ψ' = ψ := TestFunction.ext fun z => congrFun (coe_testIncl hWU ψ') z
    obtain ⟨j, hj⟩ := N27_1Fin.exists_seq_test ψ'
    have h3 : Tendsto (fun i => M (lapT U (lgen U (t, j i)))) atTop (𝓝 (M (lapT U ψ))) := by
      rw [← e]
      exact ((M.continuous.comp ((lapT U).continuous.comp (testIncl W U).continuous)).tendsto ψ').comp hj
    refine tendsto_nhds_unique h3 (tendsto_const_nhds.congr fun i => (h _ ?_).symm)
    refine Subset.trans ?_ h2
    show tsupport (testIncl W U (distGen W (j i)) : ℂ → ℝ) ⊆ _
    rw [coe_testIncl hWU]
    exact fun z hz => ((distGen W (j i)).tsupport_subset hz).1
  let T : Fld A := M.comp (testIncl A U)
  obtain ⟨g, hg, hr⟩ := MarkovWeyl3.exists_harmonic_of_laplacian_eq_zero T fun f => by
    let ψ : Test A := ⟨f.1, f.2.1, f.2.2.1, f.2.2.2⟩
    have hs : tsupport (testIncl A U ψ : ℂ → ℝ) ⊆ points A := by rw [coe_testIncl hAU]; exact ψ.tsupport_subset
    rw [← key _ hs]
    show M (testIncl A U (cmTestOn f)) = _
    congr 1
    refine TestFunction.ext fun z => ?_
    rw [lapT_apply, coe_testIncl hAU, coe_testIncl hAU]; rfl
  refine ⟨g, hg, fun φ hφ => ?_⟩
  let φ' : Test A := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
  have e : testIncl A U φ' = φ := TestFunction.ext fun z => congrFun (coe_testIncl hAU φ') z
  have := hr φ'
  change M (testIncl A U φ') = _ at this
  rw [e] at this
  exact this

/-- The energy of a Laplacian does not depend on the window. -/
theorem green_lap (hU : ZBAdmissible U) (hAU : A ≤ U) (ψ : Test U) (hψ : tsupport ψ ⊆ points A) :
    greenCov (points A) (lapT U ψ) (lapT U ψ) = greenCov (points U) (lapT U ψ) (lapT U ψ) := by
  rw [lapT_eq, N26_1Fin.coe_cmTestOn]
  have h1 := N26_1Fin.greenCov_lap hU hAU (θ := ψ) ⟨ψ.contDiff, ψ.hasCompactSupport, hψ⟩ (cmTestOn (zsT ψ))
  have h2 := N26_1Fin.greenCov_lap hU le_rfl (θ := ψ) ⟨ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset⟩ (cmTestOn (zsT ψ))
  rw [N26_1Fin.coe_cmTestOn] at h1 h2
  exact h1.trans h2.symm

/-! ### Exponential moments -/

section Exp

variable {Ω : Type} [MeasurableSpace Ω] {Γ : Measure Ω} [IsProbabilityMeasure Γ] {h : Ω → Fld U} {M : Fld U}

/-- The exponential moments of a field with Gaussian characters. -/
theorem expo (hU : ZBAdmissible U) (hAU : A ≤ U) (hh : Measurable h) (hc : Gau A Γ h M) (φ : Test U) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (h x φ)) ∂Γ = ENNReal.ofReal (Real.exp (M φ + greenCov (points A) φ φ / 2)) := by
  set v := greenCov (points A) φ φ with hv
  have hv0 : 0 ≤ v := N26_1Fin.greenCov_nonneg hU hAU φ
  have hd := measurable_dev (M := M) hh φ
  have h1 : ∀ x, ENNReal.ofReal (Real.exp (h x φ)) = ENNReal.ofReal (Real.exp (M φ)) * ENNReal.ofReal (Real.exp (dev h M φ x)) := fun x => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; unfold dev; congr 2; ring
  simp_rw [h1]
  rw [lintegral_const_mul _ (by fun_prop), ← lintegral_map (f := fun y => ENNReal.ofReal (Real.exp y)) (by fun_prop) hd,
    dev_law hU hAU hh hc]
  have h2 : Integrable (fun y : ℝ => Real.exp y) (gaussianReal 0 v.toNNReal) := by
    simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := v.toNNReal) 1
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun y => (Real.exp_pos y).le)]
  have h3 : ∫ y, Real.exp y ∂gaussianReal 0 v.toNNReal = Real.exp (v / 2) := by
    have h4 := (mgf_gaussianReal (p := gaussianReal 0 v.toNNReal) (X := id) (μ := 0) (v := v.toNNReal) ⟨aemeasurable_id, Measure.map_id⟩) 1
    rw [mgf] at h4
    simp only [id, one_mul, zero_add, one_pow, mul_one, Real.coe_toNNReal v hv0] at h4
    exact h4
  rw [h3, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]

/-- Integrals are integrals of the fibres. -/
theorem lintegral_fib {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X}
    {G : Ω → Y} {K : X → Measure Y} (hK : Given P F G K) {f : Y → ℝ≥0∞} (hf : Measurable f) :
    AEMeasurable (fun x => ∫⁻ y, f y ∂K x) (P.map F) ∧ ∫⁻ x, ∫⁻ y, f y ∂K x ∂P.map F = ∫⁻ x, f (G x) ∂P := by
  refine ⟨(Measure.measurable_lintegral hf).comp_aemeasurable hK.2.2.1, ?_⟩
  obtain ⟨κ, hκ, hκK, hj⟩ := N1_1.map_pair_eq_compProd hK
  have h1 : ∫⁻ z, f z.2 ∂P.map (fun x => (F x, G x)) = ∫⁻ x, f (G x) ∂P :=
    lintegral_map' (hf.comp measurable_snd).aemeasurable (hK.1.prodMk hK.2.1)
  rw [← h1, hj, Measure.lintegral_compProd (f := fun z : X × Y => f z.2) (hf.comp measurable_snd)]
  exact lintegral_congr_ae (hκK.mono fun x hx => by simp only; rw [hx])

/-- **The means of the fibres are harmonic.** -/
theorem harm_of_fib [Nonempty Ω] {X : Type} [MeasurableSpace X] (hU : ZBAdmissible U) (hh : Measurable h) (hc : Gau U Γ h M)
    (hM : HarmonicDist M (points U)) {E : Set Ω} {F : Ω → X} {K : X → Measure Ω} (hK : Given (Γ.restrict E) F id K) {A : X → Window}
    (hA : ∀ x, A x ≤ U) : ∀ᵐ x ∂(Γ.restrict E).map F, ∀ M' : Fld U, Gau (A x) (K x) h M' → HarmonicDist M' (points (A x)) := by
  have hM0 : ∀ ψ : Test U, M (lapT U ψ) = 0 := fun ψ => by
    obtain ⟨g, hg, hr⟩ := hM
    rw [lapT_eq, hr _ (cmTestOn (zsT ψ)).tsupport_subset]
    exact LQGMetric.HarmLoc.integral_mul_cmTest_of_harmonic U.isOpen hg (zsTest (zsT ψ).2) ψ.tsupport_subset
  -- one direction and one bound
  have key : ∀ (σ : ℝ) (ψ : Test U) (n : ℕ), ∀ᵐ x ∂(Γ.restrict E).map F, ∃ s : ℕ,
      ∫⁻ y, ENNReal.ofReal (Real.exp (h y (((s : ℝ) * σ) • lapT U ψ))) ∂K x <
        ENNReal.ofReal (Real.exp (((s : ℝ) * σ) ^ 2 * greenCov (points U) (lapT U ψ) (lapT U ψ) / 2 + s / (n + 1))) := by
    intro σ ψ n
    set V := greenCov (points U) (lapT U ψ) (lapT U ψ) with hV
    set g : ℕ → X → ℝ≥0∞ := fun s x => ∫⁻ y, ENNReal.ofReal (Real.exp (h y (((s : ℝ) * σ) • lapT U ψ))) ∂K x with hg
    have h1 : ∀ s : ℕ, ((Γ.restrict E).map F) {x | ENNReal.ofReal (Real.exp (((s : ℝ) * σ) ^ 2 * V / 2 + s / (n + 1))) ≤ g s x} ≤
        ENNReal.ofReal (Real.exp (-(s / (n + 1)))) := fun s => by
      have hf : Measurable fun y => ENNReal.ofReal (Real.exp (h y (((s : ℝ) * σ) • lapT U ψ))) :=
        (Real.measurable_exp.comp ((measurable_distOn_apply _).comp hh)).ennreal_ofReal
      obtain ⟨h2, h3⟩ := lintegral_fib hK hf
      have h4 : ∫⁻ x, g s x ∂(Γ.restrict E).map F ≤ ENNReal.ofReal (Real.exp (((s : ℝ) * σ) ^ 2 * V / 2)) := by
        rw [h3]
        refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
        show ∫⁻ x, ENNReal.ofReal (Real.exp (h x (((s : ℝ) * σ) • lapT U ψ))) ∂Γ ≤ _
        rw [expo hU le_rfl hh hc, map_smul, hM0, smul_zero, zero_add]
        rw [show greenCov (points U) (((s : ℝ) * σ) • lapT U ψ : Test U) (((s : ℝ) * σ) • lapT U ψ : Test U) = ((s : ℝ) * σ) ^ 2 * V by
          rw [N26_1Fin.greenCov_smul_left hU le_rfl, N26_1Fin.greenCov_comm hU le_rfl, N26_1Fin.greenCov_smul_left hU le_rfl]; ring]
      have h5 := (meas_ge_le_lintegral_div h2 (ε := ENNReal.ofReal (Real.exp (((s : ℝ) * σ) ^ 2 * V / 2 + s / (n + 1))))
        (by simpa using Real.exp_pos _) ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right h4 _)
      refine h5.trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
      congr 2; ring
    have h2 : Tendsto (fun s : ℕ => ENNReal.ofReal (Real.exp (-((s : ℝ) / (n + 1))))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine (ENNReal.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
      exact tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
    rw [ae_iff]
    refine le_antisymm (ge_of_tendsto' h2 fun s => (measure_mono fun x hx => ?_).trans (h1 s)) bot_le
    simp only [mem_ofPred_eq, not_exists, not_lt] at hx
    exact hx s
  have key' := ae_all_iff.2 fun q => ae_all_iff.2 fun n => (key 1 (lgen U q) n).and (key (-1) (lgen U q) n)
  filter_upwards [key', hK.2.2.2.1] with x hx hp M' hM'
  refine harmonic_of_gen (hA x) M' fun q hq => ?_
  have hb : ∀ (σ : ℝ) (n : ℕ), (∃ s : ℕ, ∫⁻ y, ENNReal.ofReal (Real.exp (h y (((s : ℝ) * σ) • lapT U (lgen U q)))) ∂K x <
      ENNReal.ofReal (Real.exp (((s : ℝ) * σ) ^ 2 * greenCov (points U) (lapT U (lgen U q)) (lapT U (lgen U q)) / 2 + s / (n + 1)))) →
      σ * M' (lapT U (lgen U q)) ≤ 1 / (n + 1) := by
    rintro σ n ⟨s, hs⟩
    rw [expo hU (hA x) hh hM', map_smul, smul_eq_mul, N26_1Fin.greenCov_smul_left hU (hA x), N26_1Fin.greenCov_comm hU (hA x),
      N26_1Fin.greenCov_smul_left hU (hA x), green_lap hU (hA x) _ hq, ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _), Real.exp_lt_exp] at hs
    by_contra h6
    rw [not_le] at h6
    have h7 : (s : ℝ) * (1 / (n + 1)) ≤ s * (σ * M' (lapT U (lgen U q))) := mul_le_mul_of_nonneg_left h6.le (Nat.cast_nonneg s)
    rw [mul_one_div] at h7
    nlinarith
  have h8 : ∀ r : ℝ, (∀ n : ℕ, r ≤ 1 / ((n : ℝ) + 1)) → r ≤ 0 := fun r hr =>
    ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat hr
  have h9 := h8 _ fun n => hb 1 n (hx q n).1
  have h10 := h8 _ fun n => hb (-1) n (hx q n).2
  linarith

end Exp

end IGBlueprint.Lib.N37_4Fin
