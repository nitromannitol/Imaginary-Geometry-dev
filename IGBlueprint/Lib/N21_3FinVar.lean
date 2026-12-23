import IGBlueprint.Lib.N21_3FinMom
import IGBlueprint.Lib.N21_3Mixed

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory Function
open scoped NNReal Real

/-! # Node 21.3: the linear modes from an arbitrary cut

For a radial bump `a`, the tests `α a Re z + β a Im z` see the field only through the linear
coefficient of the mean. Their conditional characters are Gaussian, the mean moves by the
explicit process `lead`, and the variance drops along an explicit density. Together with
`moments_of_char` this gives the first two moments of `lead` from every cut. -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 QuantumZipper.CA.Koebe

/-- The combination of the cosine and sine tests. -/
def linTest (bRe bIm : LQGMetric.TestOn puncPlane) (α β : ℝ) : LQGMetric.TestOn puncPlane :=
  α • bRe + β • bIm

theorem linTest_apply {a : ℂ → ℝ} {bRe bIm : LQGMetric.TestOn puncPlane}
    (hre : ∀ z, bRe z = a z * z.re) (him : ∀ z, bIm z = a z * z.im) (α β : ℝ) (z : ℂ) :
    linTest bRe bIm α β z = a z * (α * z.re + β * z.im) := by
  show α * bRe z + β * bIm z = _
  rw [hre, him]; ring

theorem mass_linTest {a : ℂ → ℝ} (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y)
    {bRe bIm : LQGMetric.TestOn puncPlane} (hre : ∀ z, bRe z = a z * z.re)
    (him : ∀ z, bIm z = a z * z.im) (α β : ℝ) : mass (planeTest (linTest bRe bIm α β)) = 0 := by
  rw [mass_planeTest]
  simp_rw [linTest_apply hre him]
  exact integral_odd_radial hrad _ fun z => by simp; ring

/-- The driver phase at a cut in the inward chart. -/
theorem inward_trig (e : PlaneRay) (s : ℝ) (u : ℝ≥0) :
    Real.cos ((e.inward s).W u) = Real.cos (e.U (s + u)) ∧
      Real.sin ((e.inward s).W u) = -Real.sin (e.U (s + u)) := by
  have h := N20_0.inward_cis_exteriorDriver e s u
  have e1 : cis (N20_0.exteriorDriver e.U s u) = cis (-e.U (s + u)) := rfl
  rw [e1] at h
  unfold cis at h
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, sub_self, Real.cos_neg, Real.sin_neg] at h1 h2
  exact ⟨h1, h2⟩

/-- **The variance drop of the linear tests between two cuts.** -/
theorem planeVar_sub_lin {e : PlaneRay} (he : e.admissible) {s t T δ : ℝ} (hst : s ≤ t)
    (htT : t ≤ T) (hδ0 : 0 ≤ δ) (hδ : δ < koebeCovConst * Real.exp (-T)) {b : ℂ → ℝ}
    (hbc : Continuous b) (hsupp : ∀ x, δ < ‖x‖ → b x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), b (c * y) = b y) {bRe bIm : LQGMetric.TestOn puncPlane}
    (hre : ∀ z, bRe z = b z * z.re) (him : ∀ z, bIm z = b z * z.im) (α β : ℝ) :
    planeVar e s (linTest bRe bIm α β) - planeVar e t (linTest bRe bIm α β) =
      ∫ v in s..t, (Real.exp v * (α * Real.cos (e.U v) - β * Real.sin (e.U v)) *
        ∫ z, b z * ‖z‖ ^ 2) ^ 2 := by
  set τ : ℝ≥0 := (t - s).toNNReal with hτ
  have hτt : s + (τ : ℝ) = t := by rw [hτ, Real.coe_toNNReal _ (sub_nonneg.2 hst)]; ring
  obtain ⟨hs, hgen, hW⟩ := flow_of_geometricTo (he.2 T).1 (s := s) (t := τ)
    (by rw [hτt]; exact htT)
  have hB : closedBall 0 δ ⊆ recipChart (e.inv (s + τ)) '' ball 0 1 :=
    closedBall_subset_of_le he hδ (by rw [hτt]; exact htT)
  have hsub : ∀ {c : ℂ → ℝ} (f : LQGMetric.TestOn puncPlane), (∀ z, f z = b z * c z) →
      tsupport f ⊆ recipChart (e.inv (s + τ)) '' ball 0 1 := fun {c} f hf => by
    rw [show ⇑f = fun z => b z * c z from funext hf]; exact tsupport_mode_subset hsupp hB c
  have h := greenCov_sub_hadamard_test hs hgen hW (isClosed_trace_of_admissible he s)
    (isClosed_trace_of_admissible he (s + τ)) (linTest bRe bIm α β)
    (hsub _ (linTest_apply hre him α β))
  have hsh : ∫ v in s..t, (Real.exp v * (α * Real.cos (e.U v) - β * Real.sin (e.U v)) *
        ∫ z, b z * ‖z‖ ^ 2) ^ 2 = ∫ u in (0 : ℝ)..τ, (Real.exp (s + u) *
          (α * Real.cos (e.U (s + u)) - β * Real.sin (e.U (s + u))) *
            ∫ z, b z * ‖z‖ ^ 2) ^ 2 := by
    rw [intervalIntegral.integral_comp_add_left (fun v => (Real.exp v *
      (α * Real.cos (e.U v) - β * Real.sin (e.U v)) * ∫ z, b z * ‖z‖ ^ 2) ^ 2) s, add_zero, hτt]
  unfold planeVar
  rw [hsh, ← hτt, h]
  refine intervalIntegral.integral_congr fun (u : ℝ) hu => ?_
  rw [uIcc_of_le τ.coe_nonneg] at hu
  obtain ⟨hVo, hg, hgD, hg0, -⟩ := kernel_chart_recip hs hgen hδ0 hB hu
  have h0 : (0 : ℂ) ∈ recipChart (e.inv (s + τ)) '' ball 0 1 := hB (mem_closedBall_self hδ0)
  have hir : Integrable fun z => bRe z * hadK (e.inward s).W u
      (radialMap (e.inward s).W u.toNNReal (cInv e s z)) :=
    integrable_mul_kernel hVo hg hgD h0 hg0 (e.inward s).W u bRe (hsub _ hre)
  have hii : Integrable fun z => bIm z * hadK (e.inward s).W u
      (radialMap (e.inward s).W u.toNNReal (cInv e s z)) :=
    integrable_mul_kernel hVo hg hgD h0 hg0 (e.inward s).W u bIm (hsub _ him)
  have hk := kernel_modes_recip hs hgen hδ0 hB hbc hsupp hrad hu
  have e1 : (∫ z, linTest bRe bIm α β z * hadK (e.inward s).W u
      (radialMap (e.inward s).W u.toNNReal (cInv e s z))) =
      α * (∫ z, bRe z * hadK (e.inward s).W u
        (radialMap (e.inward s).W u.toNNReal (cInv e s z))) +
      β * ∫ z, bIm z * hadK (e.inward s).W u
        (radialMap (e.inward s).W u.toNNReal (cInv e s z)) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hir.const_mul _)
      (hii.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show (α * bRe z + β * bIm z) * _ = _
    ring
  have er : (∫ z, bRe z * hadK (e.inward s).W u
      (radialMap (e.inward s).W u.toNNReal (cInv e s z))) =
      Real.exp (s + u) * Real.cos ((e.inward s).W u.toNNReal) * ∫ z, b z * ‖z‖ ^ 2 := by
    simp_rw [hre]; exact hk.1
  have ei : (∫ z, bIm z * hadK (e.inward s).W u
      (radialMap (e.inward s).W u.toNNReal (cInv e s z))) =
      Real.exp (s + u) * Real.sin ((e.inward s).W u.toNNReal) * ∫ z, b z * ‖z‖ ^ 2 := by
    simp_rw [him]; exact hk.2
  show (∫ z, linTest bRe bIm α β z * _) ^ 2 = _
  rw [e1, er, ei, (inward_trig e s _).1, (inward_trig e s _).2, Real.coe_toNNReal _ hu.1]
  ring

/-- The mean of a linear test. -/
def modeLin (p : Seed) (a : ℂ → ℝ) (α β u : ℝ) (x : PlanePair p) : ℝ :=
  α * modeRe p a u x + β * modeIm p a u x

section Char

variable {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J) {δ T : ℝ}
  (hδ0 : 0 ≤ δ) (hδ : δ < koebeCovConst * Real.exp (-T))
  {a : ℂ → ℝ} (hac : Continuous a) (hsupp : ∀ x, δ < ‖x‖ → a x = 0)
  (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y)

include hJ hδ0 hδ hac hsupp hrad in
/-- **The conditional characters of the linear tests.** -/
theorem condExp_char_lin {bRe bIm : LQGMetric.TestOn puncPlane}
    (hre : ∀ z, bRe z = a z * z.re) (him : ∀ z, bIm z = a z * z.im) (α β ξ : ℝ) {u : ℝ}
    (hu : u ≤ T) :
    J[fun x : PlanePair p => x.2.character (ξ • planeTest (linTest bRe bIm α β)) |
        recFilt J p.ρ u] =ᵐ[J]
      fun x => charGaussian (ξ * modeLin p a α β u x)
        (ξ ^ 2 * planeVar x.1 u (linTest bRe bIm α β)) := by
  obtain ⟨M, hM, -⟩ := exists_charMart J hJ
  have hm0 := mass_linTest hrad hre him α β
  have hres : resonant p.r (ξ • planeTest (linTest bRe bIm α β)) := ⟨0, by
    simp only [mass, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, show ∫ z, (planeTest (linTest bRe bIm α β)) z =
      mass (planeTest (linTest bRe bIm α β)) from rfl, hm0]
    simp⟩
  classical
  let n : PlanePair p → ℤ := fun x => if h : ∃ n : ℤ, Represents (M u x) (x.1.outside u)
    (fun z => x.1.mean p u z + n * p.r) then h.choose else 0
  filter_upwards [(hM u).2.2.2 _ hres, (hM u).1, hJ.2.2.1,
    greenCov_mode_smul hJ hδ hsupp (linTest bRe bIm α β)
      (c := fun z => α * z.re + β * z.im) (linTest_apply hre him α β) ξ hu] with x hx hxM he hv
  have hv' : greenCov (x.1.outside u) ⇑(ξ • planeTest (linTest bRe bIm α β))
      ⇑(ξ • planeTest (linTest bRe bIm α β)) =
        ξ ^ 2 * planeVar x.1 u (linTest bRe bIm α β) := hv
  rw [hx, map_smul, smul_eq_mul, hv']
  have hn : Represents (M u x) (x.1.outside u) (fun z => x.1.mean p u z + n x * p.r) := by
    simp only [n, dif_pos hxM.2]
    exact hxM.2.choose_spec
  have h1 := apply_fixed_re (reciprocalDisk_inv he u) p hδ0 (closedBall_subset_of_le he hδ hu)
    hac hsupp hrad bRe hre hn
  have h2 := apply_fixed_im (reciprocalDisk_inv he u) p hδ0 (closedBall_subset_of_le he hδ hu)
    hac hsupp hrad bIm him hn
  rw [linTest, planeTest_lin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h1, h2]
  rfl

end Char

end IGBlueprint.Lib.N21_3Fin
