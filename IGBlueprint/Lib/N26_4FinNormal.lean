import IGBlueprint.S26CounterexampleData
import IGBlueprint.Lib.N21_1SurvivorFlow
import IGBlueprint.Lib.RadialFlow

/-!
# Node 26.4: a lattice mixture of one Gaussian law is not normal

`law_parts`: a probability on `ℤ × ℝ` with positive masses, whose second coordinate on the label
`i` is Gaussian with mean `B + r c i` and a common variance `v`, satisfies the clauses of
`HiddenIndex` on its conditional law. The characters are compared at `2π / (r c)`, where the lattice
sum has modulus one, and at `π / (r c)`, where it has modulus less than one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N26_4Fin

open IGBlueprint

theorem cont_cis : Continuous cis := by unfold cis; fun_prop

theorem norm_cis (u : ℝ) : ‖cis u‖ = 1 := by
  unfold cis
  exact Complex.norm_exp_ofReal_mul_I u

theorem charGaussian_eq (m v : ℝ) : charGaussian m v = cis m * ((Real.exp (-(v / 2)) : ℝ) : ℂ) := by
  unfold charGaussian cis
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_charGaussian (m v : ℝ) : ‖charGaussian m v‖ = Real.exp (-(v / 2)) := by
  rw [charGaussian_eq, norm_mul, norm_cis, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem cis_pi_int (i : ℤ) : cis (π * i) = (((-1 : ℝ) ^ i : ℝ) : ℂ) := by
  unfold cis
  rw [show ((π * i : ℝ) : ℂ) * Complex.I = i * (π * Complex.I) by push_cast; ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]
  push_cast
  rfl

variable {ν : Measure (ℤ × ℝ)} [IsProbabilityMeasure ν]

theorem meas_label (i : ℤ) : MeasurableSet {y : ℤ × ℝ | y.1 = i} :=
  measurable_fst (measurableSet_singleton i)

theorem label_union : (⋃ i : ℤ, {y : ℤ × ℝ | y.1 = i}) = univ :=
  eq_univ_of_forall fun y => mem_iUnion.2 ⟨y.1, rfl⟩

theorem label_disj : Pairwise (Function.onFun Disjoint fun i : ℤ => {y : ℤ × ℝ | y.1 = i}) :=
  fun _ _ hab => disjoint_left.2 fun _ hy hy' => hab (hy.symm.trans hy')

theorem int_cis (t : ℝ) : Integrable (fun y : ℤ × ℝ => cis (t * y.2)) ν :=
  Integrable.of_bound (cont_cis.measurable.comp
    (measurable_snd.const_mul t)).aestronglyMeasurable 1
    (Eventually.of_forall fun _ => (norm_cis _).le)

theorem hasSum_mass : HasSum (fun i : ℤ => ν.real {y : ℤ × ℝ | y.1 = i}) 1 := by
  have h := hasSum_integral_iUnion (μ := ν) (f := fun _ => (1 : ℝ)) meas_label label_disj
    (integrable_const _).integrableOn
  rw [label_union] at h
  simpa using h

theorem hasSum_char (t : ℝ) : HasSum (fun i : ℤ => ∫ y in {y : ℤ × ℝ | y.1 = i}, cis (t * y.2) ∂ν)
    (∫ y, cis (t * y.2) ∂ν) := by
  have h := hasSum_integral_iUnion (μ := ν) (f := fun y => cis (t * y.2)) meas_label label_disj
    (int_cis t).integrableOn
  rwa [label_union, setIntegral_univ] at h

omit [IsProbabilityMeasure ν] in
theorem int_snd (t : ℝ) : ∫ x, cis (t * x) ∂ν.map Prod.snd = ∫ y, cis (t * y.2) ∂ν :=
  integral_map measurable_snd.aemeasurable (φ := (Prod.snd : ℤ × ℝ → ℝ))
    (f := fun x => cis (t * x))
    (cont_cis.comp (continuous_const.mul continuous_id)).measurable.aestronglyMeasurable

theorem neg_one_cases (i : ℤ) : (-1 : ℝ) ^ i = 1 ∨ (-1 : ℝ) ^ i = -1 :=
  (Int.even_or_odd i).imp Even.neg_one_zpow Odd.neg_one_zpow

/-- Characters at rational times determine them at all times. -/
theorem all_times {B v : ℝ} {s : Set (ℤ × ℝ)} {a : ℂ}
    (h : ∀ t : ℚ, ∫ y in s, cis (t * y.2) ∂ν = a * charGaussian (t * B) ((t : ℝ) ^ 2 * v)) (t : ℝ) :
    ∫ y in s, cis (t * y.2) ∂ν = a * charGaussian (t * B) (t ^ 2 * v) := by
  have h1 : Continuous fun t : ℝ => ∫ y in s, cis (t * y.2) ∂ν := by
    refine continuous_of_dominated (bound := fun _ => 1)
      (fun t => (cont_cis.measurable.comp (measurable_snd.const_mul t)).aestronglyMeasurable)
      (fun t => Eventually.of_forall fun _ => (norm_cis _).le) (integrable_const _)
      (Eventually.of_forall fun y => cont_cis.comp (continuous_id.mul continuous_const))
  have h2 : Continuous fun t : ℝ => a * charGaussian (t * B) (t ^ 2 * v) := by
    unfold charGaussian
    fun_prop
  exact congrFun (Rat.denseRange_cast.equalizer h1 h2 (funext h)) t

/-- **The mixture is not normal.** -/
theorem not_normal {r B c v : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hpos : ∀ i : ℤ, 0 < ν.real {y | y.1 = i})
    (hch : ∀ i : ℤ, ∀ t : ℝ, ∫ y in {y | y.1 = i}, cis (t * y.2) ∂ν =
      (ν.real {y | y.1 = i} : ℂ) * charGaussian (t * (B + r * c * i)) (t ^ 2 * v)) :
    ¬ normal (ν.map Prod.snd) := by
  rintro ⟨m', v', -, -, hn⟩
  have hrc : 0 < r * c := mul_pos hr hc
  have hn' : ∀ t : ℝ, ∫ y, cis (t * y.2) ∂ν = charGaussian (t * m') (t ^ 2 * v') := fun t => by
    rw [← hn t, int_snd]
  set a : ℤ → ℝ := fun i => ν.real {y | y.1 = i} with ha
  have hs1 : HasSum a 1 := hasSum_mass
  -- the character as a lattice sum
  have hs : ∀ t : ℝ, HasSum (fun i : ℤ => (a i : ℂ) * cis (t * (r * c) * i) *
      charGaussian (t * B) (t ^ 2 * v)) (charGaussian (t * m') (t ^ 2 * v')) := fun t => by
    rw [← hn' t]
    refine (hasSum_char t).congr_fun ?_ |> fun h => h
    intro i
    rw [hch i t, charGaussian_eq, charGaussian_eq, show t * (B + r * c * i) =
      t * (r * c) * i + t * B by ring, cis_add]
    ring
  -- first time
  have e1 : v' = v := by
    have h1 := hs (2 * π / (r * c))
    have h2 : (fun i : ℤ => (a i : ℂ) * cis (2 * π / (r * c) * (r * c) * i) *
        charGaussian (2 * π / (r * c) * B) ((2 * π / (r * c)) ^ 2 * v)) =
        fun i : ℤ => (a i : ℂ) * charGaussian (2 * π / (r * c) * B) ((2 * π / (r * c)) ^ 2 * v) := by
      funext i
      rw [div_mul_cancel₀ _ hrc.ne', show 2 * π * (i : ℝ) = π * ((2 * i : ℤ) : ℝ) by push_cast; ring,
        cis_pi_int, zpow_mul]
      norm_num
    rw [h2] at h1
    have h3 := h1.unique ((Complex.hasSum_ofReal.2 hs1).mul_right _)
    have h4 := congrArg norm h3
    rw [Complex.ofReal_one, one_mul, norm_charGaussian, norm_charGaussian, Real.exp_eq_exp] at h4
    have h5 : (0 : ℝ) < (2 * π / (r * c)) ^ 2 := by positivity
    have h6 : (2 * π / (r * c)) ^ 2 * v' = (2 * π / (r * c)) ^ 2 * v := by linarith
    exact mul_left_cancel₀ h5.ne' h6
  -- second time
  subst e1
  have h1 := hs (π / (r * c))
  set G := charGaussian (π / (r * c) * B) ((π / (r * c)) ^ 2 * v') with hG
  have hsm : Summable fun i : ℤ => a i * (-1 : ℝ) ^ i := by
    refine Summable.of_norm_bounded hs1.summable fun i => ?_
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, mul_one, Real.norm_eq_abs,
      abs_of_pos (hpos i)]
  obtain ⟨S, hS⟩ := hsm
  have h2 : HasSum (fun i : ℤ => (a i : ℂ) * cis (π / (r * c) * (r * c) * i) * G) ((S : ℂ) * G) := by
    refine ((Complex.hasSum_ofReal.2 hS).mul_right G).congr_fun ?_ |> fun h => h
    intro i
    rw [div_mul_cancel₀ _ hrc.ne', cis_pi_int]
    push_cast
    ring
  have h3 := congrArg norm (h1.unique h2)
  rw [norm_mul, hG, norm_charGaussian, norm_charGaussian, Complex.norm_real] at h3
  have h4 : ‖S‖ = 1 := by
    have h5 := Real.exp_pos (-((π / (r * c)) ^ 2 * v' / 2))
    exact (mul_right_cancel₀ h5.ne' (h3.symm.trans (one_mul _).symm))
  have h5 : 0 < 1 - S := by
    have h6 := hs1.sub hS
    have h7 : ∀ i, 0 ≤ a i - a i * (-1 : ℝ) ^ i := fun i => by
      rcases neg_one_cases i with h | h <;> rw [h] <;> linarith [hpos i]
    have h8 := le_hasSum h6 1 fun i _ => h7 i
    rw [zpow_one] at h8
    have := hpos 1
    linarith
  have h9 : 0 < 1 + S := by
    have h6 := hs1.add hS
    have h7 : ∀ i, 0 ≤ a i + a i * (-1 : ℝ) ^ i := fun i => by
      rcases neg_one_cases i with h | h <;> rw [h] <;> linarith [hpos i]
    have h8 := le_hasSum h6 0 fun i _ => h7 i
    rw [zpow_zero] at h8
    have := hpos 0
    linarith
  rw [Real.norm_eq_abs] at h4
  have : |S| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  linarith

/-- **The clauses on one conditional law.** -/
theorem law_parts {r B c v : ℝ} (hr : 0 < r) (hc : 0 < c) (hv : 0 ≤ v)
    (hlaw : ∀ i : ℤ, ν {y | y.1 = i} = discreteLaw r B c {i}) (hpos : ∀ i : ℤ, 0 < ν {y | y.1 = i})
    (hch : ∀ i : ℤ, ∀ t : ℚ, ∫ y in {y | y.1 = i}, cis (t * y.2) ∂ν =
      (ν.real {y | y.1 = i} : ℂ) * charGaussian (t * (B + r * c * i)) ((t : ℝ) ^ 2 * v)) :
    ¬ normal (ν.map Prod.snd) ∧ ν.map Prod.fst = discreteLaw r B c ∧
      ∀ i : ℤ, 0 < ν {y | y.1 = i} ∧
        NormalAt ((normalize (ν.restrict {y | y.1 = i})).map Prod.snd) (B + r * c * i) v := by
  have hpr : ∀ i : ℤ, 0 < ν.real {y | y.1 = i} := fun i =>
    ENNReal.toReal_pos (hpos i).ne' (measure_ne_top _ _)
  refine ⟨not_normal hr hc hpr fun i => all_times (hch i), ?_, fun i => ⟨hpos i, ?_, hv, ?_⟩⟩
  · refine Measure.ext_of_singleton fun i => ?_
    rw [Measure.map_apply measurable_fst (measurableSet_singleton i), ← hlaw i]
    rfl
  · have : IsProbabilityMeasure (normalize (ν.restrict {y | y.1 = i})) := by
      refine ⟨?_⟩
      unfold normalize
      rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
        ENNReal.inv_mul_cancel (hpos i).ne' (measure_ne_top _ _)]
    exact (Measure.isProbabilityMeasure_map_iff (μ := normalize (ν.restrict {y | y.1 = i}))
      measurable_snd.aemeasurable).2 this
  · intro t
    rw [int_snd]
    unfold normalize
    rw [integral_smul_measure, Measure.restrict_apply_univ, all_times (hch i) t,
      ENNReal.toReal_inv]
    show ((ν.real {y | y.1 = i})⁻¹ : ℝ) • _ = _
    have h : (ν.real {y | y.1 = i} : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hpr i).ne'
    rw [Complex.real_smul, Complex.ofReal_inv, inv_mul_cancel_left₀ h]

end IGBlueprint.Lib.N26_4Fin
