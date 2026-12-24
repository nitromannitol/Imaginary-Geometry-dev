import IGBlueprint.Lib.N11_4Rdm2Fam

/-! # Node 11.4, the middle of a walk: densities which telescope over the stages

A gate has a law in each of two worlds, before a stage (`μ₀`, `μ₁`) and after it (`ν₀`, `ν₁`). `Tilt μ₀ μ₁ ν₀ ν₁ x`: the density of `μ₁` to `μ₀`
is `e^x` times the density of `ν₁` to `ν₀`. If the law after a stage is the law before the next one, the `x` add up (`Tilt.trans`), and the sum is
seen in the first and the last laws only (`tilt_close`). So the number of stages does not matter for the closeness of two arcs. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Sdm
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N11_1FinAff (af aff Pos aff_tilt af_self af_le_one af_comm)
open IGBlueprint.Lib.N11_1FinDefs (af_triangle)
open IGBlueprint.Lib.N11_1Rep (log_close)

variable {Y : Type} [MeasurableSpace Y]

/-- The density between the two worlds before the stage is `e^x` times the density after it. -/
structure Tilt (μ₀ μ₁ ν₀ ν₁ : Measure Y) (x : ℝ) : Prop where
  ac : ν₀ ≪ μ₀
  dens : ∃ D : Y → ℝ≥0∞, Pos D ∧ μ₁ = μ₀.withDensity D ∧ ENNReal.ofReal (Real.exp x) • ν₁ = ν₀.withDensity D

theorem Tilt.trans {μ₀ μ₁ ν₀ ν₁ ξ₀ ξ₁ : Measure Y} {x y : ℝ} [SigmaFinite ν₀] (h : Tilt μ₀ μ₁ ν₀ ν₁ x) (h' : Tilt ν₀ ν₁ ξ₀ ξ₁ y) :
    Tilt μ₀ μ₁ ξ₀ ξ₁ (x + y) := by
  obtain ⟨a, D, hD, d1, d2⟩ := h
  obtain ⟨a', D', hD', d1', d2'⟩ := h'
  refine ⟨a'.trans a, D, hD, d1, ?_⟩
  have e : D =ᵐ[ν₀] fun z => ENNReal.ofReal (Real.exp x) * D' z := by
    refine (withDensity_eq_iff_of_sigmaFinite hD.1.aemeasurable (hD'.1.const_mul _).aemeasurable).1 ?_
    rw [← d2, d1']
    exact (withDensity_smul _ hD'.1).symm
  rw [withDensity_congr_ae (a'.ae_le e), Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_smul, d2']
  exact (withDensity_smul _ hD'.1).symm

theorem Tilt.self {μ₀ μ₁ ν₀ ν₁ : Measure Y} {x : ℝ} (h : Tilt μ₀ μ₁ ν₀ ν₁ x) : Tilt μ₀ μ₁ μ₀ μ₁ 0 := by
  obtain ⟨-, D, hD, d1, -⟩ := h
  exact ⟨Measure.AbsolutelyContinuous.rfl, D, hD, d1, by rw [Real.exp_zero, ENNReal.ofReal_one, one_smul]; exact d1⟩

/-- The relation in terms of affinities. -/
theorem Tilt.af {μ₀ μ₁ ν₀ ν₁ : Measure Y} {x : ℝ} (h : Tilt μ₀ μ₁ ν₀ ν₁ x) : af μ₁ ν₀ = Real.exp (x / 2) * af μ₀ ν₁ := by
  obtain ⟨-, D, hD, d1, d2⟩ := h
  have hr : (Real.exp x).toNNReal ≠ 0 := by simpa using Real.exp_pos x
  have := aff_tilt hD hr d1 d2
  unfold N11_1FinAff.af
  rw [this, ENNReal.toReal_mul]
  congr 1
  rw [ENNReal.coe_toReal, Real.coe_sqrt, Real.coe_toNNReal _ (Real.exp_pos _).le, Real.exp_half]

/-- **The sums of two chains are close**, if the first laws are close and the last ones are. -/
theorem tilt_close {μ₀ μ₁ ν₀ ν₁ μ₀' μ₁' ν₀' ν₁' : Measure Y} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₀]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure μ₀'] [IsProbabilityMeasure μ₁'] [IsProbabilityMeasure ν₀'] [IsProbabilityMeasure ν₁']
    {x x' c η : ℝ} (hc : 0 < c) (h : Tilt μ₀ μ₁ ν₀ ν₁ x) (h' : Tilt μ₀' μ₁' ν₀' ν₁' x')
    (l₀ : c ≤ af μ₀ ν₁) (l₁ : c ≤ af μ₁ ν₀) (l₀' : c ≤ af μ₀' ν₁') (l₁' : c ≤ af μ₁' ν₀')
    (m₀ : 1 - η ≤ af μ₀ μ₀') (m₁ : 1 - η ≤ af μ₁ μ₁') (n₀ : 1 - η ≤ af ν₀ ν₀') (n₁ : 1 - η ≤ af ν₁ ν₁') :
    |x - x'| ≤ 4 * (2 * √(2 * η) / c) :=
  log_close hc l₀ l₁ l₀' l₁' h.af h'.af (af_triangle m₀ n₁) (af_triangle m₁ n₀)

/-- The bound for one chain. -/
theorem tilt_bound {μ₀ μ₁ ν₀ ν₁ : Measure Y} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₀]
    [IsProbabilityMeasure ν₁] {x c : ℝ} (hc : 0 < c) (h : Tilt μ₀ μ₁ ν₀ ν₁ x) (l₀ : c ≤ af μ₀ ν₁) (l₁ : c ≤ af μ₁ ν₀) :
    |x| ≤ 4 * (1 / c) := by
  have u₀ := af_le_one μ₀ ν₁
  have u₁ := af_le_one μ₁ ν₀
  have := log_close (s := 1) (x' := 0) (a0' := 1) (a1' := 1) hc l₀ l₁ (l₀.trans u₀) (l₀.trans u₀)
    h.af (by simp) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  rwa [sub_zero] at this

theorem le_of_af {μ ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ∀ ε : ℝ, 0 < ε → 1 - ε ≤ af μ ν) {A : Set Y}
    (hA : MeasurableSet A) : μ.real A ≤ ν.real A := by
  by_contra hlt
  push Not at hlt
  set p := μ.real A with hp
  set q := ν.real A with hq
  have q0 : 0 ≤ q := measureReal_nonneg
  have p0 : 0 < p := q0.trans_lt hlt
  set t := (p + q) / (2 * p) with ht
  have t0 : 0 < t := by positivity
  have t1 : t < 1 := by rw [ht, div_lt_one (by positivity)]; linarith
  have h1 : (1 : ℝ) ≤ af μ ν := le_of_forall_pos_le_add fun ε hε => by linarith [h ε hε]
  let f : Y → ℝ≥0∞ := A.indicator (fun _ => ENNReal.ofReal t) + Aᶜ.indicator fun _ => 1
  have fA : ∀ y ∈ A, f y = ENNReal.ofReal t := fun y hy => by simp [f, hy]
  have fc : ∀ y ∉ A, f y = 1 := fun y hy => by simp [f, hy]
  have hf : Pos f := ⟨(measurable_const.indicator hA).add (measurable_const.indicator hA.compl), fun y => by
    by_cases hy : y ∈ A
    · rw [fA y hy]; exact ⟨by simpa using t0, ENNReal.ofReal_ne_top⟩
    · rw [fc y hy]; exact ⟨one_ne_zero, ENNReal.one_ne_top⟩⟩
  have i1 : ∫⁻ y, f y ∂μ = ENNReal.ofReal (t * p + (1 - p)) := by
    rw [← lintegral_add_compl _ hA, setLIntegral_congr_fun hA fA, setLIntegral_congr_fun hA.compl fc, setLIntegral_const, setLIntegral_const, one_mul,
      ← ofReal_measureReal, ← ofReal_measureReal, probReal_compl_eq_one_sub hA, ← ENNReal.ofReal_mul t0.le, ← ENNReal.ofReal_add (by positivity)
        (by linarith [(measureReal_le_one : μ.real A ≤ 1)])]
  have i2 : ∫⁻ y, (f y)⁻¹ ∂ν = ENNReal.ofReal (t⁻¹ * q + (1 - q)) := by
    rw [← lintegral_add_compl _ hA, setLIntegral_congr_fun hA fun y hy => congrArg Inv.inv (fA y hy),
      setLIntegral_congr_fun hA.compl fun y hy => congrArg Inv.inv (fc y hy), setLIntegral_const, setLIntegral_const, inv_one, one_mul,
      ← ofReal_measureReal, ← ofReal_measureReal, probReal_compl_eq_one_sub hA, ← ENNReal.ofReal_inv_of_pos t0, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by linarith [(measureReal_le_one : ν.real A ≤ 1)])]
  have h2 := N11_1FinAff.aff_le (P := μ) (Q := ν) hf
  rw [i1, i2, ← ENNReal.ofReal_add (by nlinarith [(measureReal_le_one : μ.real A ≤ 1)])
    (add_nonneg (by positivity) (by linarith [(measureReal_le_one : ν.real A ≤ 1)])), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_div_of_pos two_pos] at h2
  have h3 : af μ ν ≤ (t * p + (1 - p) + (t⁻¹ * q + (1 - q))) / 2 := ENNReal.toReal_le_of_le_ofReal
    (by have := (measureReal_le_one : μ.real A ≤ 1); have := (measureReal_le_one : ν.real A ≤ 1); have : 0 ≤ t⁻¹ * q := by positivity
        have : 0 ≤ t * p := by positivity
        linarith) h2
  have h4 : t⁻¹ * q < p := by
    rw [inv_mul_lt_iff₀ t0, ht]
    have : (p + q) / (2 * p) * p = (p + q) / 2 := by field_simp
    rw [this]; linarith
  have h5 : t * (t⁻¹ * q) = q := by rw [← mul_assoc, mul_inv_cancel₀ t0.ne', one_mul]
  nlinarith

/-- Laws with affinity one are equal. -/
theorem eq_of_af {μ ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ∀ ε : ℝ, 0 < ε → 1 - ε ≤ af μ ν) : μ = ν := by
  refine Measure.ext fun A hA => ?_
  have h1 := le_of_af h hA
  have h2 := le_of_af h hA.compl
  rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA] at h2
  rw [← ofReal_measureReal, ← ofReal_measureReal, le_antisymm h1 (by linarith)]

end IGBlueprint.Lib.N11_4Sdm
