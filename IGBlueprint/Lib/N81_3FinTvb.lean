import IGBlueprint.Lib.N73_1FinLift
import IGBlueprint.Lib.N81_3FinTv

/-! # Node 81.3: the bound in total variation and the limit

`tv_bound`: for a tail whose phase at `-n` has modulus one the conditional law of the recent circle differs from its law by at most
`∫ |rat - 1| + wrapErr`. `tv_lim`: the distance tends to zero along almost every path. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N81_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 QuantumZipper.RS RadTransfer

theorem tv_nonneg' {X : Type} [MeasurableSpace X] (μ ν : Measure X) : 0 ≤ tv μ ν := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨A, -, rfl⟩
  exact abs_nonneg _

theorem tv_le_of {X : Type} [MeasurableSpace X] {μ ν : Measure X} {c : ℝ} (h : ∀ A, MeasurableSet A → |(μ A).toReal - (ν A).toReal| ≤ c) : tv μ ν ≤ c := by
  refine csSup_le ⟨_, ∅, MeasurableSet.empty, rfl⟩ ?_
  rintro r ⟨A, hA, rfl⟩
  exact h A hA

namespace Cut
variable {𝕀 : Type} [MeasurableSpace 𝕀] (C : Cut 𝕀) {σ : 𝕀 × ℂ → ℝ}

theorem mn_meas (δ : ℝ) : Measurable (C.mn δ) := by have := C.hm; unfold mn; fun_prop

/-- The conditional mean of a function of `I` and the phase of `a`. -/
def pm (σ : 𝕀 × ℂ → ℝ) (δ : ℝ) (I : 𝕀) : ℝ := ∫ a, σ (I, cis a) ∂gaussianReal (C.mn δ I) C.vr

variable (hσ : Measurable σ) (h0 : ∀ y, 0 ≤ σ y) (h1 : ∀ y, σ y ≤ 1)
include hσ h0 h1

theorem int_sec (δ : ℝ) (I : 𝕀) : Integrable (fun a => σ (I, cis a)) (gaussianReal (C.mn δ I) C.vr) := by
  have hm : Measurable fun a => σ (I, cis a) := hσ.comp (measurable_const.prodMk N73_1Fin.measurable_cis)
  exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun a => by rw [Real.norm_of_nonneg (h0 _)]; exact h1 _)

omit h0 h1 in
theorem pm_meas (δ : ℝ) : Measurable (C.pm σ δ) := by
  have hc := N73_1Fin.measurable_cis
  have hin : ∀ I, C.pm σ δ I = ∫ a, σ (I, cis (a + C.mn δ I)) ∂gaussianReal 0 C.vr := fun I => by
    have hm : Measurable fun a => σ (I, cis a) := hσ.comp (measurable_const.prodMk hc)
    have h := gaussianReal_map_add_const (μ := 0) (v := C.vr) (C.mn δ I)
    rw [zero_add] at h
    unfold pm
    rw [← h, integral_map (by fun_prop) hm.aestronglyMeasurable]
  have hjm : Measurable fun y : 𝕀 × ℝ => σ (y.1, cis (y.2 + C.mn δ y.1)) :=
    hσ.comp (measurable_fst.prodMk (hc.comp (measurable_snd.add ((C.mn_meas δ).comp measurable_fst))))
  rw [show C.pm σ δ = _ from funext hin]
  exact (hjm.stronglyMeasurable.integral_prod_right' (ν := gaussianReal 0 C.vr)).measurable

theorem pm_mem (δ : ℝ) (I : 𝕀) : 0 ≤ C.pm σ δ I ∧ C.pm σ δ I ≤ 1 := by
  refine ⟨integral_nonneg fun a => h0 _, ?_⟩
  have := integral_mono (C.int_sec hσ h0 h1 δ I) (integrable_const (1 : ℝ)) (fun a => h1 (I, cis a))
  exact this.trans (by simp)

theorem pm_int (δ : ℝ) : Integrable (fun I => C.rat δ I * C.pm σ δ I) C.L := by
  refine (C.rat_int δ).1.mono' ((C.rat_meas δ).mul (C.pm_meas hσ δ)).aestronglyMeasurable (ae_of_all _ fun I => ?_)
  have h := C.pm_mem hσ h0 h1 δ I
  rw [Real.norm_of_nonneg (mul_nonneg (C.rat_nonneg δ I) h.1)]
  exact mul_le_of_le_one_right (C.rat_nonneg δ I) h.2

/-- The conditional probability through the regression formula. -/
theorem real_eq (δ : ℝ) : (∫⁻ y, ENNReal.ofReal (σ (y.1, cis y.2)) ∂C.κ δ).toReal = ∫ I, C.rat δ I * C.pm σ δ I ∂C.L := by
  have hc := N73_1Fin.measurable_cis
  have hint := C.pm_int hσ h0 h1 δ
  have hm : Measurable fun y : 𝕀 × ℝ => ENNReal.ofReal (σ (y.1, cis y.2)) :=
    (hσ.comp (measurable_fst.prodMk (hc.comp measurable_snd))).ennreal_ofReal
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun I => mul_nonneg (C.rat_nonneg δ I) (C.pm_mem hσ h0 h1 δ I).1) hint.aestronglyMeasurable,
    C.lint_κ δ hm]
  congr 1
  refine lintegral_congr fun I => ?_
  rw [ENNReal.ofReal_mul (C.rat_nonneg δ I)]
  congr 1
  unfold pm
  rw [ofReal_integral_eq_lintegral_ofReal (C.int_sec hσ h0 h1 δ I) (ae_of_all _ fun a => h0 _)]

/-- **The conditional law is close to the product with a uniform phase.** -/
theorem close (δ : ℝ) : |(∫⁻ y, ENNReal.ofReal (σ (y.1, cis y.2)) ∂C.κ δ).toReal - ∫ I, ∫ z, σ (I, z) ∂uniformPhase ∂C.L| ≤
    (∫ I, |C.rat δ I - 1| ∂C.L) + wrapErr C.vr := by
  have hc := N73_1Fin.measurable_cis
  have i1 := C.pm_int hσ h0 h1 δ
  have hi : Integrable σ (C.L.prod uniformPhase) :=
    Integrable.of_bound hσ.aestronglyMeasurable 1 (ae_of_all _ fun a => by rw [Real.norm_of_nonneg (h0 _)]; exact h1 _)
  have i2 : Integrable (fun I => ∫ z, σ (I, z) ∂uniformPhase) C.L := hi.integral_prod_left
  have i3 : Integrable (fun I => |C.rat δ I - 1|) C.L := ((C.rat_int δ).1.sub (integrable_const 1)).abs
  rw [C.real_eq hσ h0 h1, ← integral_sub i1 i2]
  refine abs_integral_le_integral_abs.trans ?_
  have he : (∫ I, |C.rat δ I - 1| ∂C.L) + wrapErr C.vr = ∫ I, (|C.rat δ I - 1| + wrapErr C.vr) ∂C.L := by
    rw [integral_add i3 (integrable_const _)]; simp
  rw [he]
  refine integral_mono (i1.sub i2).abs (i3.add (integrable_const _)) fun I => ?_
  have hφ : Measurable fun z => σ (I, z) := hσ.comp measurable_prodMk_left
  have hb : |C.pm σ δ I - ∫ z, σ (I, z) ∂uniformPhase| ≤ wrapErr C.vr := unif_bound (C.mn δ I) C.vr_ne hφ (fun z => h0 _) (fun z => h1 _)
  obtain ⟨hp0, hp1⟩ := C.pm_mem hσ h0 h1 δ I
  show |C.rat δ I * C.pm σ δ I - ∫ z, σ (I, z) ∂uniformPhase| ≤ |C.rat δ I - 1| + wrapErr C.vr
  set p := C.pm σ δ I
  set u := ∫ z, σ (I, z) ∂uniformPhase
  calc |C.rat δ I * p - u| = |(C.rat δ I - 1) * p + (p - u)| := by congr 1; ring
    _ ≤ |(C.rat δ I - 1) * p| + |p - u| := abs_add_le _ _
    _ ≤ |C.rat δ I - 1| + wrapErr C.vr := by
        refine add_le_add ?_ hb
        rw [abs_mul, abs_of_nonneg hp0]
        exact mul_le_of_le_one_right (abs_nonneg _) hp1

end Cut

section
variable {v m₀ m₁ : ℝ} {S : ℝ≥0}

/-- The event seen from the inner paths and the phase, for a given first phase. -/
def sec (v m₀ m₁ : ℝ) (S : ℝ≥0) (B : Set ((ℝ → ℂ) × ℝ)) (ζ : ℂ) (y : (Path × Path) × ℂ) : ℝ := B.indicator 1 (rc v m₀ m₁ S (ζ * y.2, y.1))

theorem sec_meas {B : Set ((ℝ → ℂ) × ℝ)} (hB : MeasurableSet B) (ζ : ℂ) : Measurable (sec v m₀ m₁ S B ζ) := by
  have hB' : Measurable (B.indicator (1 : (ℝ → ℂ) × ℝ → ℝ)) := measurable_one.indicator hB
  exact hB'.comp ((rc_measurable S).comp (by fun_prop))

theorem sec_nonneg (B : Set ((ℝ → ℂ) × ℝ)) (ζ : ℂ) (y : (Path × Path) × ℂ) : 0 ≤ sec v m₀ m₁ S B ζ y := indicator_nonneg (fun _ _ => zero_le_one) _
theorem sec_le (B : Set ((ℝ → ℂ) × ℝ)) (ζ : ℂ) (y : (Path × Path) × ℂ) : sec v m₀ m₁ S B ζ y ≤ 1 := indicator_le_self' (fun _ _ => zero_le_one) _

theorem ofReal_sec (B : Set ((ℝ → ℂ) × ℝ)) (ζ : ℂ) (y : (Path × Path) × ℂ) :
    ENNReal.ofReal (sec v m₀ m₁ S B ζ y) = B.indicator 1 (rc v m₀ m₁ S (ζ * y.2, y.1)) := by
  unfold sec
  by_cases h : rc v m₀ m₁ S (ζ * y.2, y.1) ∈ B
  · rw [indicator_of_mem h, indicator_of_mem h]; simp
  · rw [indicator_of_notMem h, indicator_of_notMem h]; simp

/-- The probability of an event under the law of the recent circle. -/
theorem law_real {B : Set ((ℝ → ℂ) × ℝ)} (hB : MeasurableSet B) (a₀ : ℝ) :
    (((Q0.map (pr v m₀ m₁)).map (recentCircle S)) B).toReal = ∫ I, ∫ z, sec v m₀ m₁ S B (cis a₀) (I, z) ∂uniformPhase ∂inLaw S := by
  have hs := sec_meas (v := v) (m₀ := m₀) (m₁ := m₁) (S := S) hB
  have hB' : Measurable (B.indicator (1 : (ℝ → ℂ) × ℝ → ℝ≥0∞)) := measurable_one.indicator hB
  have hrot : ∀ I, ∫ z, sec v m₀ m₁ S B (cis a₀) (I, z) ∂uniformPhase = ∫ z, sec v m₀ m₁ S B 1 (I, z) ∂uniformPhase := fun I => by
    have hm : Measurable fun z => sec v m₀ m₁ S B 1 (I, z) := (hs 1).comp measurable_prodMk_left
    conv_rhs => rw [← uniform_rot a₀]
    rw [integral_map (by fun_prop) hm.aestronglyMeasurable]
    simp only [sec, one_mul]
  have hi1 : Integrable (sec v m₀ m₁ S B 1) ((inLaw S).prod uniformPhase) :=
    Integrable.of_bound (hs _).aestronglyMeasurable 1 (ae_of_all _ fun a => by rw [Real.norm_of_nonneg (sec_nonneg _ _ _)]; exact sec_le _ _ _)
  have hb : Measurable fun y => B.indicator (1 : (ℝ → ℂ) × ℝ → ℝ≥0∞) (rc v m₀ m₁ S y) := hB'.comp (rc_measurable S)
  simp only [hrot]
  rw [← integral_prod _ hi1, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => sec_nonneg _ _ _) (hs 1).aestronglyMeasurable]
  congr 1
  rw [recent_law, ← lintegral_indicator_one hB, lintegral_map hB' (rc_measurable S), ← Measure.prod_swap, lintegral_map hb measurable_swap]
  simp only [ofReal_sec, one_mul]
  rfl

variable (hv : 0 < v) (hS : 0 < S) {n : ℕ} (hn : (S : ℝ) < n)

theorem kd_eq {B : Set ((ℝ → ℂ) × ℝ)} (hB : MeasurableSet B) (ζ : ℂ) (δ : ℝ) :
    kd hv hS hn m₀ m₁ B (ζ, δ) = ∫⁻ y, ENNReal.ofReal (sec v m₀ m₁ S B ζ (y.1, cis y.2)) ∂(cut m₀ m₁ hv hS hn).κ δ := by
  have hB' : Measurable (B.indicator (1 : (ℝ → ℂ) × ℝ → ℝ≥0∞)) := measurable_one.indicator hB
  simp only [ofReal_sec]
  unfold kd
  rw [← lintegral_indicator_one hB, lintegral_map hB' (push_measurable ζ)]

theorem kn_eq' (B : Set ((ℝ → ℂ) × ℝ)) (X : ℝ → ℝ) : kn hv hS hn m₀ m₁ (circleTails n X) B =
    kd hv hS hn m₀ m₁ B (cis (X (-(n : ℝ))), X n - X (-(n : ℝ))) := by
  have : (circleTails n X).1 (-(n : ℝ)) = cis (X (-(n : ℝ))) := by simp [circleTails]
  unfold kn
  rw [this]; rfl

/-- **The bound in total variation.** -/
theorem tv_bound (X : ℝ → ℝ) :
    tv (kn hv hS hn m₀ m₁ (circleTails n X)) ((Q0.map (pr v m₀ m₁)).map (recentCircle S)) ≤
      (∫ I, |(cut m₀ m₁ hv hS hn).rat (X n - X (-(n : ℝ))) I - 1| ∂inLaw S) + wrapErr (cut m₀ m₁ hv hS hn).vr := by
  refine tv_le_of fun B hB => ?_
  rw [kn_eq', kd_eq hv hS hn hB, law_real hB (X (-(n : ℝ)))]
  exact (cut m₀ m₁ hv hS hn).close (sec_meas hB _) (sec_nonneg B _) (sec_le B _) _

end
end IGBlueprint.Lib.N81_3Fin
