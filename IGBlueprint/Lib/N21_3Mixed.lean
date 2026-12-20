import IGBlueprint.Lib.N21_3ItoOne

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory Function
open scoped NNReal Real

/-! # Node 21.3: the mixed bracket of the two modes (IG.tex 9190-9215)

The bracket of the cosine and sine modes comes by polarisation from the half-sum test
`ψ_S = ½ ψ_Re + ½ ψ_Im` (`bS z = a z (Re z + Im z)/2`).

* `condExp_char_mode_sum`: its conditional characters are Gaussian with mean
  `(modeRe + modeIm)/2`, by linearity of the conditional mean field.
* `planeVar_sub_eq_sum`: its variance drops along `modeDens ((cos + sin)/2)`.
* `modeVar_drop_sum`: hence its variance on `[0, T]` is bounded by its value at `0`.
* `martingale_indicator_of_zero`: a martingale times the indicator of an `𝓕₀` set.
* `exists_mixed_mart`: on a common localisation `B`, the cosine and sine modes `Y¹, Y²` give
  the martingales `1_B Yⁱ_{t∧T}`, `1_B ((Yⁱ_{t∧T})² + Wⁱ_t)` and the mixed one
  `1_B (Y¹_{t∧T} Y²_{t∧T} + W¹²_t)`, where `W¹² = 2 V_S − (V_Re + V_Im)/2` a.e. and
  `W¹²` drops along `e^{2u} cos W_u sin W_u (∫ a|z|²)²` (`modeCross_sub_eq`). -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint InteractingSLE QuantumZipper.CA.Koebe IGBlueprint.Lib.Semimart

/-! ### The half-sum test -/

/-- The half-sum of the cosine and sine tests. -/
def halfSum (bRe bIm : LQGMetric.TestOn puncPlane) : LQGMetric.TestOn puncPlane :=
  (1 / 2 : ℝ) • bRe + (1 / 2 : ℝ) • bIm

theorem planeTest_halfSum (bRe bIm : LQGMetric.TestOn puncPlane) :
    planeTest (halfSum bRe bIm) = (1 / 2 : ℝ) • planeTest bRe + (1 / 2 : ℝ) • planeTest bIm :=
  planeTest_lin bRe bIm _ _

theorem halfSum_apply {a : ℂ → ℝ} {bRe bIm : LQGMetric.TestOn puncPlane}
    (hre : ∀ z, bRe z = a z * z.re) (him : ∀ z, bIm z = a z * z.im) (z : ℂ) :
    halfSum bRe bIm z = a z * ((z.re + z.im) / 2) := by
  show (1 / 2 : ℝ) * bRe z + (1 / 2 : ℝ) * bIm z = _
  rw [hre, him]
  ring

theorem mass_planeTest_halfSum {a : ℂ → ℝ} (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y)
    {bRe bIm : LQGMetric.TestOn puncPlane} (hre : ∀ z, bRe z = a z * z.re)
    (him : ∀ z, bIm z = a z * z.im) : mass (planeTest (halfSum bRe bIm)) = 0 := by
  rw [mass_planeTest]
  simp_rw [halfSum_apply hre him]
  exact integral_odd_radial hrad _ fun z => by simp; ring

/-- The mean of the half-sum mode. -/
def modeSum (p : Seed) (a : ℂ → ℝ) (u : ℝ) (x : PlanePair p) : ℝ :=
  (modeRe p a u x + modeIm p a u x) / 2

section Char

variable {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J) {δ T : ℝ}
  (hδ0 : 0 ≤ δ) (hδ : δ < koebeCovConst * Real.exp (-T))
  {a : ℂ → ℝ} (hac : Continuous a) (hsupp : ∀ x, δ < ‖x‖ → a x = 0)
  (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y)

include hJ hδ0 hδ hac hsupp hrad in
/-- **The conditional characters of the half-sum mode.** -/
theorem condExp_char_mode_sum {bRe bIm : LQGMetric.TestOn puncPlane}
    (hre : ∀ z, bRe z = a z * z.re) (him : ∀ z, bIm z = a z * z.im) (ξ : ℝ) {u : ℝ}
    (hu : u ≤ T) :
    J[fun x : PlanePair p => x.2.character (ξ • planeTest (halfSum bRe bIm)) |
        recFilt J p.ρ u] =ᵐ[J]
      fun x => charGaussian (ξ * modeSum p a u x)
        (greenCov (x.1.outside u) (ξ • planeTest (halfSum bRe bIm))
          (ξ • planeTest (halfSum bRe bIm))) := by
  obtain ⟨M, hM, -⟩ := exists_charMart J hJ
  have hm0 := mass_planeTest_halfSum hrad hre him
  have hres : resonant p.r (ξ • planeTest (halfSum bRe bIm)) := ⟨0, by
    simp only [mass, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, show ∫ z, (planeTest (halfSum bRe bIm)) z =
      mass (planeTest (halfSum bRe bIm)) from rfl, hm0]
    simp⟩
  classical
  let n : PlanePair p → ℤ := fun x => if h : ∃ n : ℤ, Represents (M u x) (x.1.outside u)
    (fun z => x.1.mean p u z + n * p.r) then h.choose else 0
  filter_upwards [(hM u).2.2.2 _ hres, (hM u).1, hJ.2.2.1] with x hx hxM he
  rw [hx, map_smul, smul_eq_mul]
  have hn : Represents (M u x) (x.1.outside u) (fun z => x.1.mean p u z + n x * p.r) := by
    simp only [n, dif_pos hxM.2]
    exact hxM.2.choose_spec
  have h1 := apply_fixed_re (reciprocalDisk_inv he u) p hδ0 (closedBall_subset_of_le he hδ hu)
    hac hsupp hrad bRe hre hn
  have h2 := apply_fixed_im (reciprocalDisk_inv he u) p hδ0 (closedBall_subset_of_le he hδ hu)
    hac hsupp hrad bIm him hn
  rw [planeTest_halfSum, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h1, h2]
  unfold modeSum modeRe modeIm
  congr 2
  ring

end Char

/-! ### The variance rate of the half-sum mode -/

/-- **The half-sum variance drops along `modeDens ((cos + sin)/2)`.** -/
theorem planeVar_sub_eq_sum {e : PlaneRay} (he : e.admissible) {s T' δ : ℝ} (hs0 : 0 ≤ s)
    (hsT : s ≤ T') (hδ0 : 0 ≤ δ) (hδ : δ < koebeCovConst * Real.exp (-T')) {b : ℂ → ℝ}
    (hbc : Continuous b) (hsupp : ∀ x, δ < ‖x‖ → b x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), b (c * y) = b y) {bRe bIm : LQGMetric.TestOn puncPlane}
    (hre : ∀ z, bRe z = b z * z.re) (him : ∀ z, bIm z = b z * z.im) :
    planeVar e 0 (halfSum bRe bIm) - planeVar e s (halfSum bRe bIm) =
      ∫ u in (0 : ℝ)..s, modeDens (fun y => (Real.cos y + Real.sin y) / 2)
        (∫ z, b z * ‖z‖ ^ 2) e u := by
  set τ : ℝ≥0 := s.toNNReal with hτ
  have hτt : (0 : ℝ) + (τ : ℝ) = s := by rw [hτ, Real.coe_toNNReal _ hs0, zero_add]
  obtain ⟨hs, hgen, hW⟩ := flow_of_geometricTo (he.2 T').1 (s := 0) (t := τ)
    (by rw [hτt]; exact hsT)
  have hB : closedBall 0 δ ⊆ recipChart (e.inv (0 + τ)) '' ball 0 1 :=
    closedBall_subset_of_le he hδ (by rw [hτt]; exact hsT)
  have hsub : ∀ {c : ℂ → ℝ} (f : LQGMetric.TestOn puncPlane), (∀ z, f z = b z * c z) →
      tsupport f ⊆ recipChart (e.inv (0 + τ)) '' ball 0 1 := fun {c} f hf => by
    rw [show ⇑f = fun z => b z * c z from funext hf]; exact tsupport_mode_subset hsupp hB c
  have hS : ∀ z, halfSum bRe bIm z = b z * ((z.re + z.im) / 2) := halfSum_apply hre him
  have h := greenCov_sub_hadamard_test hs hgen hW (isClosed_trace_of_admissible he 0)
    (isClosed_trace_of_admissible he (0 + τ)) (halfSum bRe bIm) (hsub _ hS)
  unfold planeVar
  rw [← hτt, h, zero_add]
  refine intervalIntegral.integral_congr fun (u : ℝ) hu => ?_
  rw [uIcc_of_le τ.coe_nonneg] at hu
  obtain ⟨hVo, hg, hgD, hg0, -⟩ := kernel_chart_recip hs hgen hδ0 hB hu
  have h0 : (0 : ℂ) ∈ recipChart (e.inv (0 + τ)) '' ball 0 1 := hB (mem_closedBall_self hδ0)
  have hir : Integrable fun z => bRe z * hadK (e.inward 0).W u
      (radialMap (e.inward 0).W u.toNNReal (cInv e 0 z)) :=
    integrable_mul_kernel hVo hg hgD h0 hg0 (e.inward 0).W u bRe (hsub _ hre)
  have hii : Integrable fun z => bIm z * hadK (e.inward 0).W u
      (radialMap (e.inward 0).W u.toNNReal (cInv e 0 z)) :=
    integrable_mul_kernel hVo hg hgD h0 hg0 (e.inward 0).W u bIm (hsub _ him)
  have hk := kernel_modes_recip hs hgen hδ0 hB hbc hsupp hrad hu
  have e1 : (∫ z, halfSum bRe bIm z * hadK (e.inward 0).W u
      (radialMap (e.inward 0).W u.toNNReal (cInv e 0 z))) =
      (1 / 2 : ℝ) * (∫ z, bRe z * hadK (e.inward 0).W u
        (radialMap (e.inward 0).W u.toNNReal (cInv e 0 z))) +
      (1 / 2 : ℝ) * ∫ z, bIm z * hadK (e.inward 0).W u
        (radialMap (e.inward 0).W u.toNNReal (cInv e 0 z)) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hir.const_mul _)
      (hii.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show ((1 / 2 : ℝ) * bRe z + (1 / 2 : ℝ) * bIm z) * _ = _
    ring
  have er : (∫ z, bRe z * hadK (e.inward 0).W u
      (radialMap (e.inward 0).W u.toNNReal (cInv e 0 z))) =
      Real.exp (0 + u) * Real.cos ((e.inward 0).W u.toNNReal) * ∫ z, b z * ‖z‖ ^ 2 := by
    simp_rw [hre]; exact hk.1
  have ei : (∫ z, bIm z * hadK (e.inward 0).W u
      (radialMap (e.inward 0).W u.toNNReal (cInv e 0 z))) =
      Real.exp (0 + u) * Real.sin ((e.inward 0).W u.toNNReal) * ∫ z, b z * ‖z‖ ^ 2 := by
    simp_rw [him]; exact hk.2
  show (∫ z, halfSum bRe bIm z * _) ^ 2 = _
  rw [e1, er, ei]
  unfold modeDens
  rw [zero_add]
  ring

section Drop

variable {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
  {δ T : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < koebeCovConst * Real.exp (-T))
  {a : ℂ → ℝ} (hac : Continuous a) (hsupp : ∀ x, δ < ‖x‖ → a x = 0)
  (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y)

include hJ hδ0 hδ hac hsupp hrad in
/-- The half-sum variance on `[0, T]` is bounded by its value at `0`. -/
theorem modeVar_drop_sum {bRe bIm : LQGMetric.TestOn puncPlane}
    (hre : ∀ z, bRe z = a z * z.re) (him : ∀ z, bIm z = a z * z.im) :
    ∀ᵐ x ∂J, ∀ s, 0 ≤ s → s ≤ T →
      |modeVar p (planeTest (halfSum bRe bIm)) s x| ≤
        modeVar p (planeTest (halfSum bRe bIm)) 0 x := by
  filter_upwards [hJ.2.2.1] with x he s h1 h2
  have d := planeVar_sub_eq_sum he h1 h2 hδ0 hδ hac hsupp hrad hre him
  have dn : 0 ≤ planeVar x.1 0 (halfSum bRe bIm) - planeVar x.1 s (halfSum bRe bIm) := by
    rw [d]; exact intervalIntegral.integral_nonneg h1 fun u _ => sq_nonneg _
  have n := planeVar_nonneg (reciprocalDisk_inv he s) (isClosed_trace_of_admissible he s)
    (halfSum bRe bIm) ((tsupport_modeTest_subset hsupp _ (halfSum_apply hre him)).trans
      (closedBall_subset_of_le he hδ h2))
  show |planeVar x.1 s (halfSum bRe bIm)| ≤ planeVar x.1 0 (halfSum bRe bIm)
  rw [abs_of_nonneg n]; linarith

end Drop

/-! ### The cross rate -/

/-- The cross density `e^{2u} cos W_u sin W_u C²` of the two modes. -/
def crossDens (C : ℝ) (e : PlaneRay) (u : ℝ) : ℝ :=
  Real.exp u ^ 2 * Real.cos ((e.inward 0).W u.toNNReal) *
    Real.sin ((e.inward 0).W u.toNNReal) * C ^ 2

/-- The cross variance read by polarisation: `2 V_S − (V_Re + V_Im)/2`. -/
def planeCrossVar (e : PlaneRay) (s : ℝ) (bRe bIm : LQGMetric.TestOn puncPlane) : ℝ :=
  2 * planeVar e s (halfSum bRe bIm) - (planeVar e s bRe + planeVar e s bIm) / 2

/-- **The cross variance drops along `crossDens`.** -/
theorem planeCrossVar_sub_eq {e : PlaneRay} (he : e.admissible) {s T' δ : ℝ} (hs0 : 0 ≤ s)
    (hsT : s ≤ T') (hδ0 : 0 ≤ δ) (hδ : δ < koebeCovConst * Real.exp (-T')) {b : ℂ → ℝ}
    (hbc : Continuous b) (hsupp : ∀ x, δ < ‖x‖ → b x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), b (c * y) = b y) {bRe bIm : LQGMetric.TestOn puncPlane}
    (hre : ∀ z, bRe z = b z * z.re) (him : ∀ z, bIm z = b z * z.im) :
    planeCrossVar e 0 bRe bIm - planeCrossVar e s bRe bIm =
      ∫ u in (0 : ℝ)..s, crossDens (∫ z, b z * ‖z‖ ^ 2) e u := by
  have h1 := planeVar_sub_eq_sum he hs0 hsT hδ0 hδ hbc hsupp hrad hre him
  have h2 := planeVar_sub_eq_re he hs0 hsT hδ0 hδ hbc hsupp hrad bRe hre
  have h3 := planeVar_sub_eq_im he hs0 hsT hδ0 hδ hbc hsupp hrad bIm him
  have hi : ∀ {trg : ℝ → ℝ}, Continuous trg →
      IntervalIntegrable (fun u => modeDens trg (∫ z, b z * ‖z‖ ^ 2) e u) volume 0 s :=
    fun htc => (continuousOn_modeDens htc _ he (hs0.trans hsT)).mono
      (Icc_subset_Icc le_rfl hsT) |>.intervalIntegrable_of_Icc hs0
  have i1 := hi (trg := fun y => (Real.cos y + Real.sin y) / 2)
    ((Real.continuous_cos.add Real.continuous_sin).div_const 2)
  have i2 := hi Real.continuous_cos
  have i3 := hi Real.continuous_sin
  have hsp : planeCrossVar e 0 bRe bIm - planeCrossVar e s bRe bIm =
      2 * (planeVar e 0 (halfSum bRe bIm) - planeVar e s (halfSum bRe bIm)) -
        ((planeVar e 0 bRe - planeVar e s bRe) + (planeVar e 0 bIm - planeVar e s bIm)) / 2 := by
    unfold planeCrossVar; ring
  rw [hsp, h1, h2, h3, ← intervalIntegral.integral_add i2 i3, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_div, ← intervalIntegral.integral_sub (i1.const_mul 2)
      ((i2.add i3).div_const 2)]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [modeDens, crossDens]
  ring

/-! ### Martingales on a common localisation -/

theorem martingale_indicator_of_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {f : ℝ≥0 → Ω → ℝ} (hf : Martingale f 𝓕 P)
    {C : Set Ω} (hC : MeasurableSet[𝓕 0] C) :
    Martingale (fun t => C.indicator (f t)) 𝓕 P := by
  refine ⟨fun t => (hf.1 t).indicator (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t) _ hC), fun s t hst => ?_⟩
  refine (condExp_indicator (hf.integrable t) (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ s) _ hC)).trans ?_
  filter_upwards [hf.2 s t hst] with x hx
  by_cases hxC : x ∈ C
  · rw [indicator_of_mem hxC, indicator_of_mem hxC, hx]
  · rw [indicator_of_notMem hxC, indicator_of_notMem hxC]

theorem indicator_indicator_of_subset {Ω : Type*} {B C : Set Ω} (h : B ⊆ C) (f : Ω → ℝ) :
    B.indicator (C.indicator f) = B.indicator f := by
  rw [indicator_indicator, inter_eq_left.2 h]

section Mixed

variable {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
  {δ T : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < koebeCovConst * Real.exp (-T))
  {a : ℂ → ℝ} (hac : Continuous a) (hsupp : ∀ x, δ < ‖x‖ → a x = 0)
  (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y)

/-- The common localisation of the two modes and the half-sum. -/
def mixLoc (K : ℝ) (Y₁ Y₂ : ℝ → PlanePair p → ℝ) (g₁ g₂ g₃ : PlanePair p → ℝ) :
    Set (PlanePair p) :=
  {x | |Y₁ 0 x| ≤ K} ∩ {x | |Y₂ 0 x| ≤ K} ∩ g₁ ⁻¹' Iic K ∩ g₂ ⁻¹' Iic K ∩ g₃ ⁻¹' Iic K

include hJ hδ0 hδ hac hsupp hrad in
/-- **The two modes and their mixed bracket on a common localisation** (IG.tex 9190-9215).
There are continuous adapted versions `Y₁, Y₂` of the cosine and sine modes on `[0, T]`, `𝓡₀`
versions `gᵢ` of the variances at `0` and adapted versions `Wᵢ` of the variances at `t ∧ T`
(of `ψ_Re`, `ψ_Im` and the half-sum), such that for every `K`, with
`B = mixLoc K Y₁ Y₂ g₁ g₂ g₃`, the processes `1_B Yⁱ_{t∧T}`, `1_B ((Yⁱ_{t∧T})² + Wⁱ_t)` and
`1_B (Y¹_{t∧T} Y²_{t∧T} + 2 W³_t − (W¹_t + W²_t)/2)` are martingales of `recFiltNN`. -/
theorem exists_mixed_mart {bRe bIm : LQGMetric.TestOn puncPlane}
    (hre : ∀ z, bRe z = a z * z.re) (him : ∀ z, bIm z = a z * z.im) (hT : 0 ≤ T) :
    ∃ Y₁ Y₂ : ℝ → PlanePair p → ℝ, (∀ u, Measurable (Y₁ u)) ∧ (∀ u, Measurable (Y₂ u)) ∧
      (∀ u, 0 ≤ u → u ≤ T → Y₁ u =ᵐ[J] modeRe p a u) ∧
      (∀ u, 0 ≤ u → u ≤ T → Y₂ u =ᵐ[J] modeIm p a u) ∧
      (∀ x, Continuous fun u => Y₁ u x) ∧ (∀ x, Continuous fun u => Y₂ u x) ∧
      ∃ (g₁ g₂ g₃ : PlanePair p → ℝ) (W₁ W₂ W₃ : ℝ≥0 → PlanePair p → ℝ),
        StronglyMeasurable[recFilt J p.ρ 0] g₁ ∧ StronglyMeasurable[recFilt J p.ρ 0] g₂ ∧
        StronglyMeasurable[recFilt J p.ρ 0] g₃ ∧
        g₁ =ᵐ[J] modeVar p (planeTest bRe) 0 ∧ g₂ =ᵐ[J] modeVar p (planeTest bIm) 0 ∧
        g₃ =ᵐ[J] modeVar p (planeTest (halfSum bRe bIm)) 0 ∧
        StronglyAdapted (recFiltNN J p.ρ) W₁ ∧ StronglyAdapted (recFiltNN J p.ρ) W₂ ∧
        StronglyAdapted (recFiltNN J p.ρ) W₃ ∧
        (∀ t, W₁ t =ᵐ[J] modeVar p (planeTest bRe) (min (t : ℝ) T)) ∧
        (∀ t, W₂ t =ᵐ[J] modeVar p (planeTest bIm) (min (t : ℝ) T)) ∧
        (∀ t, W₃ t =ᵐ[J] modeVar p (planeTest (halfSum bRe bIm)) (min (t : ℝ) T)) ∧
        (∀ K : ℝ, MeasurableSet[recFilt J p.ρ 0] (mixLoc K Y₁ Y₂ g₁ g₂ g₃)) ∧
        ∀ K : ℝ,
          MeasureTheory.Martingale (fun t : ℝ≥0 => (mixLoc K Y₁ Y₂ g₁ g₂ g₃).indicator
            (Y₁ (min (t : ℝ) T))) (recFiltNN J p.ρ) J ∧
          MeasureTheory.Martingale (fun t : ℝ≥0 => (mixLoc K Y₁ Y₂ g₁ g₂ g₃).indicator
            (Y₂ (min (t : ℝ) T))) (recFiltNN J p.ρ) J ∧
          MeasureTheory.Martingale (fun t : ℝ≥0 => (mixLoc K Y₁ Y₂ g₁ g₂ g₃).indicator
            (fun x => Y₁ (min (t : ℝ) T) x ^ 2 + W₁ t x)) (recFiltNN J p.ρ) J ∧
          MeasureTheory.Martingale (fun t : ℝ≥0 => (mixLoc K Y₁ Y₂ g₁ g₂ g₃).indicator
            (fun x => Y₂ (min (t : ℝ) T) x ^ 2 + W₂ t x)) (recFiltNN J p.ρ) J ∧
          MeasureTheory.Martingale (fun t : ℝ≥0 => (mixLoc K Y₁ Y₂ g₁ g₂ g₃).indicator
            (fun x => Y₁ (min (t : ℝ) T) x * Y₂ (min (t : ℝ) T) x +
              (2 * W₃ t x - (W₁ t x + W₂ t x) / 2))) (recFiltNN J p.ρ) J := by
  have : IsProbabilityMeasure J := hJ.1
  set L := firstIncr p T * |∫ z, a z * ‖z‖ ^ 2| with hL
  obtain ⟨Y₁, hm₁, he₁, ha₁, hc₁⟩ := exists_continuous_modeRe hJ hδ0 hδ hac hsupp hrad bRe hre hT
  obtain ⟨Y₂, hm₂, he₂, ha₂, hc₂⟩ := exists_continuous_modeIm hJ hδ0 hδ hac hsupp hrad bIm him hT
  set Y₃ : ℝ → PlanePair p → ℝ := fun u x => (Y₁ u x + Y₂ u x) / 2 with hY₃
  have hm₃ : ∀ u, Measurable (Y₃ u) := fun u => ((hm₁ u).add (hm₂ u)).div_const 2
  have he₃ : ∀ u, 0 ≤ u → u ≤ T → Y₃ u =ᵐ[J] modeSum p a u := fun u h1 h2 => by
    filter_upwards [he₁ u h1 h2, he₂ u h1 h2] with x x1 x2
    simp only [hY₃, modeSum, x1, x2]
  have ha₃ : ∀ u, 0 ≤ u → u ≤ T → AEStronglyMeasurable[recFilt J p.ρ u] (Y₃ u) J :=
    fun u h1 h2 => by
    have h := AEStronglyMeasurable.add (ha₁ u h1 h2) (ha₂ u h1 h2)
    exact h.mul_const (1 / 2 : ℝ) |>.congr (Eventually.of_forall fun x => by
      simp only [Pi.add_apply, hY₃]; ring)
  obtain ⟨g₁, W₁, hg₁, hge₁, hW₁, hWe₁, hM₁⟩ := exists_mode_mart hJ (mass_planeTest_re hrad bRe hre)
    hT (L := L) (fun ξ u hu => by
      filter_upwards [condExp_char_mode_re hJ hδ0 hδ hac hsupp hrad bRe hre ξ hu,
        greenCov_mode_smul hJ hδ hsupp bRe hre ξ hu] with x hx hv
      rw [hx, hv]; rfl) hm₁ he₁ ha₁
    (fun s t _ h2 h3 => by filter_upwards [hJ.2.2.1] with x he using abs_modeRe_sub_le he a h2 h3)
    (modeVar_drop_re hJ hδ0 hδ hac hsupp hrad bRe hre)
  obtain ⟨g₂, W₂, hg₂, hge₂, hW₂, hWe₂, hM₂⟩ := exists_mode_mart hJ (mass_planeTest_im hrad bIm him)
    hT (L := L) (fun ξ u hu => by
      filter_upwards [condExp_char_mode_im hJ hδ0 hδ hac hsupp hrad bIm him ξ hu,
        greenCov_mode_smul hJ hδ hsupp bIm him ξ hu] with x hx hv
      rw [hx, hv]; rfl) hm₂ he₂ ha₂
    (fun s t _ h2 h3 => by filter_upwards [hJ.2.2.1] with x he using abs_modeIm_sub_le he a h2 h3)
    (modeVar_drop_im hJ hδ0 hδ hac hsupp hrad bIm him)
  obtain ⟨g₃, W₃, hg₃, hge₃, hW₃, hWe₃, hM₃⟩ := exists_mode_mart hJ
    (mass_planeTest_halfSum hrad hre him) hT (L := L) (fun ξ u hu => by
      filter_upwards [condExp_char_mode_sum hJ hδ0 hδ hac hsupp hrad hre him ξ hu,
        greenCov_mode_smul hJ hδ hsupp (halfSum bRe bIm) (halfSum_apply hre him) ξ hu]
        with x hx hv
      rw [hx, hv]) hm₃ he₃ ha₃
    (fun s t _ h2 h3 => by
      filter_upwards [hJ.2.2.1] with x he
      have r1 := abs_modeRe_sub_le he a h2 h3
      have r2 := abs_modeIm_sub_le he a h2 h3
      have e : modeSum p a t x - modeSum p a s x =
          ((modeRe p a t x - modeRe p a s x) + (modeIm p a t x - modeIm p a s x)) / 2 := by
        unfold modeSum; ring
      rw [e, abs_div, abs_two]
      linarith [abs_add_le (modeRe p a t x - modeRe p a s x) (modeIm p a t x - modeIm p a s x)])
    (modeVar_drop_sum hJ hδ0 hδ hac hsupp hrad hre him)
  have hY0 : ∀ {Y : ℝ → PlanePair p → ℝ}, (∀ u, Measurable (Y u)) →
      (∀ u, 0 ≤ u → u ≤ T → AEStronglyMeasurable[recFilt J p.ρ u] (Y u) J) →
      Measurable[recFilt J p.ρ 0] (Y 0) := fun hm ha =>
    measurable_readSigma_of_ae J _ (hm 0) (ha 0 le_rfl hT)
  have hY10 := hY0 hm₁ ha₁
  refine ⟨Y₁, Y₂, hm₁, hm₂, he₁, he₂, hc₁, hc₂, g₁, g₂, g₃, W₁, W₂, W₃, hg₁, hg₂, hg₃,
    hge₁, hge₂, hge₃, hW₁, hW₂, hW₃, hWe₁, hWe₂, hWe₃, fun K => ?_, fun K => ?_⟩
  · exact (((((continuous_abs.measurable.comp hY10) measurableSet_Iic).inter
      ((continuous_abs.measurable.comp (hY0 hm₂ ha₂)) measurableSet_Iic)).inter
      (hg₁.measurable measurableSet_Iic)).inter (hg₂.measurable measurableSet_Iic)).inter
      (hg₃.measurable measurableSet_Iic)
  set B := mixLoc K Y₁ Y₂ g₁ g₂ g₃ with hB
  have hB0 : MeasurableSet[recFiltNN J p.ρ 0] B :=
    (((((continuous_abs.measurable.comp hY10) measurableSet_Iic).inter
      ((continuous_abs.measurable.comp (hY0 hm₂ ha₂)) measurableSet_Iic)).inter
      (hg₁.measurable measurableSet_Iic)).inter (hg₂.measurable measurableSet_Iic)).inter
      (hg₃.measurable measurableSet_Iic)
  have hB1 : B ⊆ {x | |Y₁ 0 x| ≤ K} ∩ g₁ ⁻¹' Iic K := fun x hx =>
    ⟨hx.1.1.1.1, hx.1.1.2⟩
  have hB2 : B ⊆ {x | |Y₂ 0 x| ≤ K} ∩ g₂ ⁻¹' Iic K := fun x hx =>
    ⟨hx.1.1.1.2, hx.1.2⟩
  have hB3 : B ⊆ {x | |Y₃ 0 x| ≤ K} ∩ g₃ ⁻¹' Iic K := fun x hx => by
    refine ⟨?_, hx.2⟩
    have h1 : |Y₁ 0 x| ≤ K := hx.1.1.1.1
    have h2 : |Y₂ 0 x| ≤ K := hx.1.1.1.2
    show |(Y₁ 0 x + Y₂ 0 x) / 2| ≤ K
    rw [abs_div, abs_two]
    linarith [abs_add_le (Y₁ 0 x) (Y₂ 0 x)]
  have hloc : ∀ {C : Set (PlanePair p)} {G : ℝ≥0 → PlanePair p → ℝ}, B ⊆ C →
      MeasureTheory.Martingale (fun t => C.indicator (G t)) (recFiltNN J p.ρ) J →
      MeasureTheory.Martingale (fun t => B.indicator (G t)) (recFiltNN J p.ρ) J :=
    fun hBC hm => by
      have := martingale_indicator_of_zero hm hB0
      simp only [indicator_indicator_of_subset hBC] at this
      exact this
  have m1 := hloc hB1 (hM₁ K).1
  have m2 := hloc hB2 (hM₂ K).1
  have q1 := hloc (G := fun t x => Y₁ (min (t : ℝ) T) x ^ 2 + W₁ t x) hB1 (hM₁ K).2
  have q2 := hloc (G := fun t x => Y₂ (min (t : ℝ) T) x ^ 2 + W₂ t x) hB2 (hM₂ K).2
  have q3 := hloc (G := fun t x => Y₃ (min (t : ℝ) T) x ^ 2 + W₃ t x) hB3 (hM₃ K).2
  refine ⟨m1, m2, q1, q2, ?_⟩
  have hcomb := (q3.smul 2).sub ((q1.smul (1 / 2)).add (q2.smul (1 / 2)))
  convert hcomb using 1
  funext t x
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : x ∈ B
  · simp only [indicator_of_mem hx, hY₃]
    ring
  · simp only [indicator_of_notMem hx]
    ring

end Mixed

/-! ### Brackets from martingales on a localisation -/

section Abstract

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- **A bracket from a polarised martingale.** If `1_B (Y¹_{t∧T} Y²_{t∧T} + W_t)` is a martingale,
`W_t = V_{t∧T}` and `V_0 − V_{s∧T} = ∫₀ˢ α` off a null set `N`, then
`1_S Y¹_{t∧T} · 1_S Y²_{t∧T} − ∫₀ᵗ 1_S α` is a martingale for `S = B \ N` (in both orders). -/
theorem bracket_mart_of
    (hcomp : ∀ (t : ℝ≥0) (f : Ω → ℝ), Measurable f → AEStronglyMeasurable[𝓕 t] f P →
      StronglyMeasurable[𝓕 t] f)
    {T K' : ℝ} (hK' : 0 ≤ K') {B N : Set Ω} (hB0 : MeasurableSet[𝓕 0] B) (hNm : MeasurableSet N)
    (hN0 : P N = 0) {Y₁ Y₂ V α : ℝ → Ω → ℝ} (hY₁ : ∀ u, Measurable (Y₁ u))
    (hY₂ : ∀ u, Measurable (Y₂ u))
    (hαi : ∀ x ∈ B \ N, ∀ p q, IntervalIntegrable (fun u => α u x) volume p q)
    (hV : ∀ x ∈ B \ N, ∀ s, 0 ≤ s → ∫ u in (0 : ℝ)..s, α u x = V 0 x - V (min s T) x)
    {g : Ω → ℝ} (hg : StronglyMeasurable[𝓕 0] g) (hge : g =ᵐ[P] V 0)
    (hgS : ∀ x ∈ B \ N, g x = V 0 x) (hgb : ∀ᵐ x ∂P, x ∈ B → |g x| ≤ K')
    {W : ℝ≥0 → Ω → ℝ} (hW : StronglyAdapted 𝓕 W) (hWe : ∀ t, W t =ᵐ[P] V (min (t : ℝ) T))
    (hWS : ∀ x ∈ B \ N, ∀ q : ℚ,
      W (q : ℝ).toNNReal x = V (min (((q : ℝ).toNNReal : ℝ≥0) : ℝ) T) x)
    (hM : MeasureTheory.Martingale (fun t : ℝ≥0 => B.indicator
      (fun x => Y₁ (min (t : ℝ) T) x * Y₂ (min (t : ℝ) T) x + W t x)) 𝓕 P) :
    MeasureTheory.Martingale (fun (t : ℝ≥0) x => (B \ N).indicator (Y₁ (min (t : ℝ) T)) x *
      (B \ N).indicator (Y₂ (min (t : ℝ) T)) x -
        ∫ u in (0 : ℝ)..t, (B \ N).indicator (fun x => α u x) x) 𝓕 P ∧
    MeasureTheory.Martingale (fun (t : ℝ≥0) x => (B \ N).indicator (Y₂ (min (t : ℝ) T)) x *
      (B \ N).indicator (Y₁ (min (t : ℝ) T)) x -
        ∫ u in (0 : ℝ)..t, (B \ N).indicator (fun x => α u x) x) 𝓕 P := by
  set S := B \ N with hS
  have hBm : MeasurableSet B := (𝓕.le 0) _ hB0
  have hSm : MeasurableSet S := hBm.diff hNm
  have hgm : Measurable g := hg.measurable.mono (𝓕.le 0) le_rfl
  have hQ : ∀ (t : ℝ≥0) (x : Ω), S.indicator (Y₁ (min (t : ℝ) T)) x *
      S.indicator (Y₂ (min (t : ℝ) T)) x - ∫ u in (0 : ℝ)..t, S.indicator (fun x => α u x) x =
      S.indicator (fun x => Y₁ (min (t : ℝ) T) x * Y₂ (min (t : ℝ) T) x -
        (V 0 x - V (min (t : ℝ) T) x)) x := by
    intro t x
    by_cases hx : x ∈ S
    · have hA : ∫ u in (0 : ℝ)..t, S.indicator (fun x => α u x) x = ∫ u in (0 : ℝ)..t, α u x :=
        intervalIntegral.integral_congr fun u _ => by simp only [indicator_of_mem hx]
      rw [hA, hV x hx t t.2]
      simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, intervalIntegral.integral_zero]
      ring
  have hQm : ∀ t : ℝ≥0, Measurable fun x => S.indicator (Y₁ (min (t : ℝ) T)) x *
      S.indicator (Y₂ (min (t : ℝ) T)) x - ∫ u in (0 : ℝ)..t, S.indicator (fun x => α u x) x := by
    intro t
    simp_rw [hQ]
    refine measurable_of_tendsto_metrizable (f := fun n => S.indicator (fun x =>
      Y₁ (min (t : ℝ) T) x * Y₂ (min (t : ℝ) T) x - g x + W ((flq n t : ℝ)).toNNReal x))
      (fun n => ?_) ?_
    · exact ((((hY₁ _).mul (hY₂ _)).sub hgm).add
        ((hW _).measurable.mono (𝓕.le _) le_rfl)).indicator hSm
    · refine tendsto_pi_nhds.2 fun x => ?_
      by_cases hx : x ∈ S
      · simp only [indicator_of_mem hx]
        have hc : Continuous fun s => ∫ u in (0 : ℝ)..s, α u x :=
          intervalIntegral.continuous_primitive (hαi x hx) 0
        have hlim := (hc.tendsto (t : ℝ)).comp (tendsto_flq t.2)
        have e : ∀ n, Y₁ (min (t : ℝ) T) x * Y₂ (min (t : ℝ) T) x - g x +
            W ((flq n t : ℝ)).toNNReal x = Y₁ (min (t : ℝ) T) x * Y₂ (min (t : ℝ) T) x -
              ((fun s => ∫ u in (0 : ℝ)..s, α u x) ∘ fun n => ((flq n t : ℚ) : ℝ)) n := fun n => by
          simp only [Function.comp, hV x hx _ (flq_nonneg n t), hgS x hx, hWS x hx,
            Real.coe_toNNReal _ (flq_nonneg n t)]
          ring
        simp_rw [e]
        rw [← hV x hx t t.2]
        exact tendsto_const_nhds.sub hlim
      · simp only [indicator_of_notMem hx]
        exact tendsto_const_nhds
  have hgi : Integrable (B.indicator g) P := by
    refine Integrable.of_bound ((hg.indicator hB0).mono (𝓕.le 0)).aestronglyMeasurable K' ?_
    filter_upwards [hgb] with x hx
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem hxB, Real.norm_eq_abs]; exact hx hxB
    · rw [indicator_of_notMem hxB, norm_zero]; exact hK'
  have hconst : MeasureTheory.Martingale (fun _ : ℝ≥0 => B.indicator g) 𝓕 P :=
    martingale_const_fun 𝓕 P (hg.indicator hB0) hgi
  have hQe : ∀ t : ℝ≥0, (fun x => S.indicator (Y₁ (min (t : ℝ) T)) x *
      S.indicator (Y₂ (min (t : ℝ) T)) x - ∫ u in (0 : ℝ)..t, S.indicator (fun x => α u x) x)
        =ᵐ[P] (fun t : ℝ≥0 => B.indicator (fun x => Y₁ (min (t : ℝ) T) x *
          Y₂ (min (t : ℝ) T) x + W t x) - B.indicator g) t := by
    intro t
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0, hWe t, hge] with x hxN hw hgx
    simp only [hQ, Pi.sub_apply]
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem (show x ∈ S from ⟨hxB, hxN⟩), indicator_of_mem hxB,
        indicator_of_mem hxB, hw, hgx]
      ring
    · rw [indicator_of_notMem (fun h => hxB h.1), indicator_of_notMem hxB,
        indicator_of_notMem hxB, sub_zero]
  have h := martingale_congr_ae (hM.sub hconst)
    (fun t => hcomp t _ (hQm t) (((hM.sub hconst).1 t).aestronglyMeasurable.congr
      (hQe t).symm)) hQe
  refine ⟨h, ?_⟩
  convert h using 1
  funext t x
  ring

omit [IsFiniteMeasure P] in
/-- **`ItoData` from its brackets**, for a finite family of localised processes. -/
theorem itoData_of_brackets
    {ι : Type*} [Fintype ι] {S : Set Ω} (hSm : MeasurableSet S) {T D : ℝ} (hD : 0 ≤ D)
    {Y : ι → ℝ → Ω → ℝ} (hYc : ∀ i x, Continuous fun u => Y i u x)
    (hYb : ∀ i, ∀ x ∈ S, ∀ t : ℝ≥0, |Y i (min (t : ℝ) T) x| ≤ D)
    (hmart : ∀ i, MeasureTheory.Martingale (fun t : ℝ≥0 => S.indicator (Y i (min (t : ℝ) T))) 𝓕 P)
    {α : ι → ι → ℝ → Ω → ℝ}
    (hbr : ∀ i j, MeasureTheory.Martingale (fun (t : ℝ≥0) x => S.indicator (Y i (min (t : ℝ) T)) x *
      S.indicator (Y j (min (t : ℝ) T)) x -
        ∫ u in (0 : ℝ)..t, S.indicator (fun x => α i j u x) x) 𝓕 P)
    (hαb : ∀ i j, ∀ x ∈ S, ∀ u, |α i j u x| ≤ D) (hα0 : ∀ i, ∀ x ∈ S, ∀ u, 0 ≤ α i i u x)
    (hαm : ∀ i j, ∀ x ∈ S, Measurable fun u => α i j u x) :
    ItoData P 𝓕 (fun t x i => S.indicator (Y i (min (t : ℝ) T)) x)
      (fun i t => S.indicator (Y i (min (t : ℝ) T))) (fun _ _ _ => 0)
      (fun i j u => S.indicator (fun x => α i j u x)) D where
  K_nonneg := hD
  mart := hmart
  bdd := fun i t x => by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]; exact hYb i x hx t
    · rw [indicator_of_notMem hx, abs_zero]; exact hD
  cont := fun i x => by
    by_cases hx : x ∈ S
    · simp only [indicator_of_mem hx]
      exact (hYc i x).comp (continuous_subtype_val.min continuous_const)
    · simp only [indicator_of_notMem hx]; exact continuous_const
  bracket := hbr
  a_bdd := fun i j u x => by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]; exact hαb i j x hx u
    · rw [indicator_of_notMem hx, abs_zero]; exact hD
  a_nonneg := fun i u x => by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]; exact hα0 i x hx u
    · rw [indicator_of_notMem hx]
  a_meas := fun i j x => by
    by_cases hx : x ∈ S
    · simp only [indicator_of_mem hx]; exact hαm i j x hx
    · simp only [indicator_of_notMem hx]; exact measurable_const
  b_bdd := fun _ _ _ => by rw [abs_zero]; exact hD
  b_meas := fun _ _ => measurable_const
  eq := fun t x => by
    funext i
    show _ = _ + ∫ u in (0 : ℝ)..(t : ℝ), (0 : ℝ)
    rw [intervalIntegral.integral_zero, add_zero]
    rfl
  adapted := fun t => by
    have h : ∀ i, Measurable[𝓕 t] fun x => S.indicator (Y i (min (t : ℝ) T)) x := fun i =>
      ((hmart i).1 t).measurable
    exact ((@measurable_pi_iff Ω ι (fun _ => ℝ) (𝓕 t) _ _).2 h).stronglyMeasurable

/-- The cut of a continuous bounded density to `[0, T]`. -/
theorem cut_facts {f : ℝ → ℝ} {T D : ℝ} (hD : 0 ≤ D) (hfc : ContinuousOn f (Icc 0 T))
    (hfb : ∀ u ∈ Icc 0 T, |f u| ≤ D) :
    Measurable ((Icc 0 T).indicator f) ∧ (∀ u, |(Icc 0 T).indicator f u| ≤ D) ∧
      ∀ p q, IntervalIntegrable ((Icc 0 T).indicator f) volume p q := by
  have hm : Measurable ((Icc 0 T).indicator f) := by
    have := hfc.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Icc
    convert this using 1
    funext u
    by_cases hu : u ∈ Icc 0 T <;> simp [hu]
  have hb : ∀ u, |(Icc 0 T).indicator f u| ≤ D := fun u => by
    by_cases hu : u ∈ Icc 0 T
    · rw [indicator_of_mem hu]; exact hfb u hu
    · rw [indicator_of_notMem hu, abs_zero]; exact hD
  exact ⟨hm, hb, intervalIntegrable_of_bdd hm hb⟩

end Abstract

/-! ### The two modes as `ItoData` -/

/-- The bracket densities of the two modes. -/
def pairDens (C : ℝ) (e : PlaneRay) : Fin 2 → Fin 2 → ℝ → ℝ :=
  ![![modeDens Real.cos C e, crossDens C e], ![crossDens C e, modeDens Real.sin C e]]

theorem crossDens_facts (C : ℝ) {e : PlaneRay} (he : e.admissible) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (crossDens C e) (Icc 0 T) ∧
      ∀ u ∈ Icc 0 T, |crossDens C e u| ≤ (Real.exp T * |C|) ^ 2 := by
  obtain ⟨-, -, hW⟩ := flow_of_geometricTo (he.2 T).1 (s := 0) (t := T.toNNReal)
    (by rw [Real.coe_toNNReal _ hT, zero_add])
  rw [Real.coe_toNNReal _ hT] at hW
  refine ⟨(((Real.continuous_exp.continuousOn.pow 2).mul
    (Real.continuous_cos.comp_continuousOn hW)).mul
      (Real.continuous_sin.comp_continuousOn hW)).mul continuousOn_const, fun u hu => ?_⟩
  unfold crossDens
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (Real.exp_pos u), mul_pow]
  have hc := Real.abs_cos_le_one ((e.inward 0).W u.toNNReal)
  have hs := Real.abs_sin_le_one ((e.inward 0).W u.toNNReal)
  have he2 : Real.exp u ^ 2 ≤ Real.exp T ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos u).le (Real.exp_le_exp.2 hu.2) 2
  have h0 : 0 ≤ Real.exp u ^ 2 := by positivity
  have hC : 0 ≤ |C| ^ 2 := by positivity
  calc Real.exp u ^ 2 * |Real.cos ((e.inward 0).W u.toNNReal)| *
        |Real.sin ((e.inward 0).W u.toNNReal)| * |C| ^ 2
      ≤ Real.exp u ^ 2 * 1 * 1 * |C| ^ 2 := by gcongr
    _ ≤ Real.exp T ^ 2 * |C| ^ 2 := by rw [mul_one, mul_one]; gcongr

theorem pairDens_facts (C : ℝ) {e : PlaneRay} (he : e.admissible) {T : ℝ} (hT : 0 ≤ T)
    (i j : Fin 2) : ContinuousOn (pairDens C e i j) (Icc 0 T) ∧
      ∀ u ∈ Icc 0 T, |pairDens C e i j u| ≤ (Real.exp T * |C|) ^ 2 := by
  have hm : ∀ {trg : ℝ → ℝ}, (∀ y, |trg y| ≤ 1) → Continuous trg →
      ContinuousOn (modeDens trg C e) (Icc 0 T) ∧
        ∀ u ∈ Icc 0 T, |modeDens trg C e u| ≤ (Real.exp T * |C|) ^ 2 := fun h1 h2 =>
    ⟨continuousOn_modeDens h2 C he hT, fun u hu => by
      have := modeDens_bounds h1 C e hu.2
      rw [abs_of_nonneg this.1]; exact this.2⟩
  fin_cases i <;> fin_cases j
  · exact hm Real.abs_cos_le_one Real.continuous_cos
  · exact crossDens_facts C he hT
  · exact crossDens_facts C he hT
  · exact hm Real.abs_sin_le_one Real.continuous_sin

theorem abs_le_of_rat_path {Z : ℝ → ℝ} (hZ : Continuous Z) {T K L : ℝ}
    (hq : ∀ q : ℚ, (q : ℝ) ∈ Icc 0 T → |Z q - Z 0| ≤ L) (h0 : |Z 0| ≤ K) {u : ℝ}
    (hu : u ∈ Icc 0 T) : |Z u| ≤ K + L := by
  have ht : Tendsto (fun n => |Z (flq n u) - Z 0|) atTop (𝓝 |Z u - Z 0|) :=
    ((hZ.tendsto u).comp (tendsto_flq hu.1)).sub_const _ |>.abs
  have h1 : |Z u - Z 0| ≤ L := le_of_tendsto' ht fun n => hq _
    ⟨flq_nonneg n u, (flq_le hu.1 n).trans hu.2⟩
  calc |Z u| = |(Z u - Z 0) + Z 0| := by ring_nf
    _ ≤ |Z u - Z 0| + |Z 0| := abs_add_le _ _
    _ ≤ K + L := by linarith

section Pair

variable {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
  {δ T : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < koebeCovConst * Real.exp (-T))
  {a : ℂ → ℝ} (hac : Continuous a) (hsupp : ∀ x, δ < ‖x‖ → a x = 0)
  (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y)

include hJ hδ0 hδ hac hsupp hrad in
/-- **The two modes as one `ItoData` on `Fin 2`** (IG.tex 9190-9215): continuous versions
`Y 0, Y 1` of the cosine and sine modes on `[0, T]` and, for each `K ≥ 0`, a set `S`, a.e. the
localisation `|Y_0| ≤ K` and variances at `0` at most `K`, on which `1_S Y_{t∧T}` is `ItoData`
with bracket densities `pairDens`: `(eᵘ cos W_u C)²`, `(eᵘ sin W_u C)²` on the diagonal and
`e^{2u} cos W_u sin W_u C²` off it, `C = ∫ a|z|²`, all cut to `[0, T]`. -/
theorem itoData_modes {bRe bIm : LQGMetric.TestOn puncPlane}
    (hre : ∀ z, bRe z = a z * z.re) (him : ∀ z, bIm z = a z * z.im) (hT : 0 ≤ T) :
    ∃ Y : Fin 2 → ℝ → PlanePair p → ℝ, (∀ i u, Measurable (Y i u)) ∧
      (∀ u, 0 ≤ u → u ≤ T → Y 0 u =ᵐ[J] modeRe p a u) ∧
      (∀ u, 0 ≤ u → u ≤ T → Y 1 u =ᵐ[J] modeIm p a u) ∧ (∀ i x, Continuous fun u => Y i u x) ∧
      ∀ K : ℝ, 0 ≤ K → ∃ S : Set (PlanePair p), MeasurableSet S ∧ (∀ x ∈ S, x.1.admissible) ∧
        (∀ᵐ x ∂J, x ∈ S ↔ |modeRe p a 0 x| ≤ K ∧ |modeIm p a 0 x| ≤ K ∧
          modeVar p (planeTest bRe) 0 x ≤ K ∧ modeVar p (planeTest bIm) 0 x ≤ K ∧
          modeVar p (planeTest (halfSum bRe bIm)) 0 x ≤ K) ∧
        ItoData J (recFiltNN J p.ρ) (fun t x i => S.indicator (Y i (min (t : ℝ) T)) x)
          (fun i t => S.indicator (Y i (min (t : ℝ) T))) (fun _ _ _ => 0)
          (fun i j u => S.indicator (fun x => (Icc 0 T).indicator
            (pairDens (∫ z, a z * ‖z‖ ^ 2) x.1 i j) u))
          (K + firstIncr p T * |∫ z, a z * ‖z‖ ^ 2| + (Real.exp T * |∫ z, a z * ‖z‖ ^ 2|) ^ 2) := by
  have : IsProbabilityMeasure J := hJ.1
  obtain ⟨Y₁, Y₂, hm₁, hm₂, he₁, he₂, hc₁, hc₂, g₁, g₂, g₃, W₁, W₂, W₃, hg₁, hg₂, hg₃,
    hge₁, hge₂, hge₃, hW₁, hW₂, hW₃, hWe₁, hWe₂, hWe₃, hB0, hM⟩ :=
    exists_mixed_mart hJ hδ0 hδ hac hsupp hrad hre him hT
  set C := ∫ z, a z * ‖z‖ ^ 2 with hC
  set L := firstIncr p T * |C| with hL
  set Dd := (Real.exp T * |C|) ^ 2 with hDd
  have hL0 : 0 ≤ L := mul_nonneg (firstIncr_nonneg p T) (abs_nonneg _)
  have hDd0 : 0 ≤ Dd := sq_nonneg _
  refine ⟨![Y₁, Y₂], fun i => by fin_cases i; exacts [hm₁, hm₂], he₁, he₂,
    fun i => by fin_cases i; exacts [hc₁, hc₂], fun K hK => ?_⟩
  set V₁ : ℝ → PlanePair p → ℝ := fun s x => planeVar x.1 s bRe with hV₁
  set V₂ : ℝ → PlanePair p → ℝ := fun s x => planeVar x.1 s bIm with hV₂
  set V₃ : ℝ → PlanePair p → ℝ := fun s x => planeVar x.1 s (halfSum bRe bIm) with hV₃
  have hpath : ∀ {Y m : ℝ → PlanePair p → ℝ}, (∀ u, 0 ≤ u → u ≤ T → Y u =ᵐ[J] m u) →
      (∀ x : PlanePair p, x.1.admissible → ∀ s t, s ≤ t → t ≤ T → |m t x - m s x| ≤ L) →
      ∀ᵐ x ∂J, ∀ q : ℚ, (q : ℝ) ∈ Icc 0 T → |Y q x - Y 0 x| ≤ L := fun hYe hm =>
    ae_all_iff.2 fun q => by
      by_cases hq : (q : ℝ) ∈ Icc 0 T
      · filter_upwards [hYe _ hq.1 hq.2, hYe 0 le_rfl hT, hJ.2.2.1] with x h1 h2 h3 _
        rw [h1, h2]; exact hm x h3 0 q hq.1 hq.2
      · exact Eventually.of_forall fun x h => absurd h hq
  set good : PlanePair p → Prop := fun x => x.1.admissible ∧ g₁ x = V₁ 0 x ∧ g₂ x = V₂ 0 x ∧
    g₃ x = V₃ 0 x ∧
    (∀ q : ℚ, W₁ (q : ℝ).toNNReal x = V₁ (min (((q : ℝ).toNNReal : ℝ≥0) : ℝ) T) x) ∧
    (∀ q : ℚ, W₂ (q : ℝ).toNNReal x = V₂ (min (((q : ℝ).toNNReal : ℝ≥0) : ℝ) T) x) ∧
    (∀ q : ℚ, W₃ (q : ℝ).toNNReal x = V₃ (min (((q : ℝ).toNNReal : ℝ≥0) : ℝ) T) x) ∧
    (∀ q : ℚ, (q : ℝ) ∈ Icc 0 T → |Y₁ q x - Y₁ 0 x| ≤ L) ∧
    (∀ q : ℚ, (q : ℝ) ∈ Icc 0 T → |Y₂ q x - Y₂ 0 x| ≤ L) with hgood
  have hae : ∀ᵐ x ∂J, good x := by
    filter_upwards [hJ.2.2.1, hge₁, hge₂, hge₃, ae_all_iff.2 fun q : ℚ => hWe₁ (q : ℝ).toNNReal,
      ae_all_iff.2 fun q : ℚ => hWe₂ (q : ℝ).toNNReal,
      ae_all_iff.2 fun q : ℚ => hWe₃ (q : ℝ).toNNReal,
      hpath he₁ fun x he s t h1 h2 => abs_modeRe_sub_le he a h1 h2,
      hpath he₂ fun x he s t h1 h2 => abs_modeIm_sub_le he a h1 h2]
      with x h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨N, hEN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  have hgN : ∀ x ∉ N, good x := fun x hx => by
    by_contra h; exact hx (hEN h)
  set B := mixLoc K Y₁ Y₂ g₁ g₂ g₃ with hB
  set S := B \ N with hS
  have hBm : MeasurableSet B := (recFilt J p.ρ).le 0 _ (hB0 K)
  have hSm : MeasurableSet S := hBm.diff hNm
  have hSa : ∀ x ∈ S, x.1.admissible := fun x hx => (hgN x hx.2).1
  have hcomp : ∀ (t : ℝ≥0) (f : PlanePair p → ℝ), Measurable f →
      AEStronglyMeasurable[recFiltNN J p.ρ t] f J → StronglyMeasurable[recFiltNN J p.ρ t] f :=
    fun t f hf hfa => stronglyMeasurable_recFiltNN t hf hfa
  -- the variances at `0` are nonnegative
  have hVn : ∀ {b : LQGMetric.TestOn puncPlane} {c : ℂ → ℝ}, (∀ z, b z = a z * c z) →
      ∀ x : PlanePair p, x.1.admissible → 0 ≤ planeVar x.1 0 b := fun hb x he =>
    planeVar_nonneg (reciprocalDisk_inv he 0) (isClosed_trace_of_admissible he 0) _
      ((tsupport_modeTest_subset hsupp _ hb).trans (closedBall_subset_of_le he hδ hT))
  have hgb : ∀ {gi : PlanePair p → ℝ} {Vi : ℝ → PlanePair p → ℝ}, gi =ᵐ[J] Vi 0 →
      (∀ x : PlanePair p, x.1.admissible → 0 ≤ Vi 0 x) → (∀ x ∈ B, gi x ≤ K) →
      ∀ᵐ x ∂J, 0 ≤ gi x ∧ (x ∈ B → gi x ≤ K) := fun hge hn hle => by
    filter_upwards [hge, hJ.2.2.1] with x h1 h2
    exact ⟨h1 ▸ hn x h2, hle x⟩
  have gb₁ := hgb hge₁ (fun x he => hVn hre x he) fun x hx => hx.1.1.2
  have gb₂ := hgb hge₂ (fun x he => hVn him x he) fun x hx => hx.1.2
  have gb₃ := hgb hge₃ (fun x he => hVn (halfSum_apply hre him) x he) fun x hx => hx.2
  -- the cut densities
  have hcut : ∀ x ∈ S, ∀ i j, Measurable ((Icc 0 T).indicator (pairDens C x.1 i j)) ∧
      (∀ u, |(Icc 0 T).indicator (pairDens C x.1 i j) u| ≤ Dd) ∧
      ∀ p q, IntervalIntegrable ((Icc 0 T).indicator (pairDens C x.1 i j)) volume p q :=
    fun x hx i j => cut_facts hDd0 (pairDens_facts C (hSa x hx) hT i j).1
      (pairDens_facts C (hSa x hx) hT i j).2
  have hVint : ∀ x ∈ S, ∀ i j, ∀ s, 0 ≤ s →
      ∫ u in (0 : ℝ)..s, (Icc 0 T).indicator (pairDens C x.1 i j) u =
        ∫ u in (0 : ℝ)..(min s T), pairDens C x.1 i j u := fun x hx i j s hs =>
    integral_indicator_Icc hT hs (hcut x hx i j).2.2
  have hmin : ∀ {s : ℝ}, 0 ≤ s → 0 ≤ min s T := fun hs => le_min hs hT
  -- the diagonal brackets
  have b00 := bracket_mart_of hcomp hK (hB0 K) hNm hN0 hm₁ hm₁
    (α := fun u x => (Icc 0 T).indicator (pairDens C x.1 0 0) u) (V := V₁)
    (fun x hx => (hcut x hx 0 0).2.2) (fun x hx s hs => by
      rw [hVint x hx 0 0 s hs]
      exact (planeVar_sub_eq_re (hSa x hx) (hmin hs) (min_le_right _ _) hδ0 hδ hac hsupp hrad
        bRe hre).symm) hg₁ hge₁ (fun x hx => (hgN x hx.2).2.1)
    (by filter_upwards [gb₁] with x h hxB; rw [abs_of_nonneg h.1]; exact h.2 hxB)
    hW₁ hWe₁ (fun x hx => (hgN x hx.2).2.2.2.2.1)
    (by simpa only [sq] using (hM K).2.2.1)
  have b11 := bracket_mart_of hcomp hK (hB0 K) hNm hN0 hm₂ hm₂
    (α := fun u x => (Icc 0 T).indicator (pairDens C x.1 1 1) u) (V := V₂)
    (fun x hx => (hcut x hx 1 1).2.2) (fun x hx s hs => by
      rw [hVint x hx 1 1 s hs]
      exact (planeVar_sub_eq_im (hSa x hx) (hmin hs) (min_le_right _ _) hδ0 hδ hac hsupp hrad
        bIm him).symm) hg₂ hge₂ (fun x hx => (hgN x hx.2).2.2.1)
    (by filter_upwards [gb₂] with x h hxB; rw [abs_of_nonneg h.1]; exact h.2 hxB)
    hW₂ hWe₂ (fun x hx => (hgN x hx.2).2.2.2.2.2.1)
    (by simpa only [sq] using (hM K).2.2.2.1)
  -- the cross bracket
  have b01 := bracket_mart_of hcomp (K' := 3 * K) (by linarith) (hB0 K) hNm hN0 hm₁ hm₂
    (α := fun u x => (Icc 0 T).indicator (pairDens C x.1 0 1) u)
    (V := fun s x => 2 * V₃ s x - (V₁ s x + V₂ s x) / 2)
    (g := fun x => 2 * g₃ x - (g₁ x + g₂ x) / 2)
    (W := fun t x => 2 * W₃ t x - (W₁ t x + W₂ t x) / 2)
    (fun x hx => (hcut x hx 0 1).2.2) (fun x hx s hs => by
      rw [hVint x hx 0 1 s hs]
      exact (planeCrossVar_sub_eq (hSa x hx) (hmin hs) (min_le_right _ _) hδ0 hδ hac hsupp hrad
        hre him).symm)
    (((hg₃.measurable.const_mul 2).sub
      ((hg₁.measurable.add hg₂.measurable).div_const 2)).stronglyMeasurable)
    (by filter_upwards [hge₁, hge₂, hge₃] with x h1 h2 h3; simp only [h1, h2, h3]; rfl)
    (fun x hx => by
      obtain ⟨-, h1, h2, h3, -⟩ := hgN x hx.2
      simp only [h1, h2, h3])
    (by
      filter_upwards [gb₁, gb₂, gb₃] with x h1 h2 h3 hxB
      have := h1.2 hxB; have := h2.2 hxB; have := h3.2 hxB
      rw [abs_le]; constructor <;> linarith [h1.1, h2.1, h3.1])
    (fun t => (((hW₃ t).measurable.const_mul 2).sub
      (((hW₁ t).measurable.add (hW₂ t).measurable).div_const 2)).stronglyMeasurable)
    (fun t => by
      filter_upwards [hWe₁ t, hWe₂ t, hWe₃ t] with x h1 h2 h3; simp only [h1, h2, h3]; rfl)
    (fun x hx q => by
      obtain ⟨-, -, -, -, h1, h2, h3, -⟩ := hgN x hx.2
      simp only [h1, h2, h3])
    (hM K).2.2.2.2
  -- the processes
  have hZ : ∀ {Y : ℝ → PlanePair p → ℝ}, (∀ u, Measurable (Y u)) →
      MeasureTheory.Martingale (fun t : ℝ≥0 => B.indicator (Y (min (t : ℝ) T)))
        (recFiltNN J p.ρ) J →
      MeasureTheory.Martingale (fun t : ℝ≥0 => S.indicator (Y (min (t : ℝ) T)))
        (recFiltNN J p.ρ) J := fun hm hMB =>
    martingale_congr_ae hMB (fun t => hcomp t _ ((hm _).indicator hSm)
      ((hMB.1 t).aestronglyMeasurable.congr (indicator_diff_ae hN0 _).symm))
      fun t => indicator_diff_ae hN0 _
  have hYb : ∀ x ∈ S, ∀ t : ℝ≥0, |Y₁ (min (t : ℝ) T) x| ≤ K + L + Dd ∧
      |Y₂ (min (t : ℝ) T) x| ≤ K + L + Dd := fun x hx t => by
    have hu : min (t : ℝ) T ∈ Icc 0 T := ⟨le_min t.2 hT, min_le_right _ _⟩
    have g := hgN x hx.2
    have h1 := abs_le_of_rat_path (hc₁ x) g.2.2.2.2.2.2.2.1 hx.1.1.1.1.1 hu
    have h2 := abs_le_of_rat_path (hc₂ x) g.2.2.2.2.2.2.2.2 hx.1.1.1.1.2 hu
    exact ⟨by linarith, by linarith⟩
  refine ⟨S, hSm, hSa, ?_, ?_⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0, he₁ 0 le_rfl hT, he₂ 0 le_rfl hT,
      hge₁, hge₂, hge₃] with x hxN h1 h2 h3 h4 h5
    show x ∈ B \ N ↔ _
    rw [Set.mem_sdiff, and_iff_left hxN]
    simp only [hB, mixLoc, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic,
      h1, h2, h3, h4, h5, and_assoc]
  refine itoData_of_brackets (Y := ![Y₁, Y₂]) hSm (by linarith)
    (fun i => by fin_cases i; exacts [hc₁, hc₂])
    (fun i x hx t => by fin_cases i; exacts [(hYb x hx t).1, (hYb x hx t).2])
    (fun i => by fin_cases i; exacts [hZ hm₁ (hM K).1, hZ hm₂ (hM K).2.1])
    (fun i j => by fin_cases i <;> fin_cases j; exacts [b00.1, b01.1, b01.2, b11.1])
    (fun i j x hx u => by linarith [(hcut x hx i j).2.1 u])
    (fun i x hx u => by
      fin_cases i
      · by_cases hu : u ∈ Icc 0 T
        · rw [indicator_of_mem hu]; exact sq_nonneg _
        · rw [indicator_of_notMem hu]
      · by_cases hu : u ∈ Icc 0 T
        · rw [indicator_of_mem hu]; exact sq_nonneg _
        · rw [indicator_of_notMem hu])
    (fun i j x hx => (hcut x hx i j).1)

end Pair

end IGBlueprint.Lib.N21_3
