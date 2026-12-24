import IGBlueprint.S76QuantumData
import IGBlueprint.Lib.N76_1FinDirCov
import IGBlueprint.Lib.N76_1InwardRead
import IGBlueprint.Lib.N76_1ScalarReadings
import IGBlueprint.Lib.N25_2FieldBasics
import IGBlueprint.Lib.N21_2FinPull

/-! Adding a constant to the field of a bead multiplies its shore lengths. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric QuantumZipper
open scoped ENNReal Real

namespace IGBlueprint.Lib.N76_5Tail

open IGBlueprint IGBlueprint.Lib.N76_1CircleRead IGBlueprint.Lib.N76_1CoupledProbe
  IGBlueprint.Lib.N76_1Fin

/-- The indicator of the upper half plane. -/
def upper (w : ℂ) : ℝ := if 0 < w.im then 1 else 0

theorem measurable_upper : Measurable upper :=
  Measurable.ite (measurableSet_lt measurable_const Complex.measurable_im) measurable_const
    measurable_const

theorem norm_upper_le (w : ℂ) : ‖upper w‖ ≤ 1 := by
  unfold upper; split <;> simp

theorem integral_upper_circle : ∫ v, upper v ∂circleUnif 0 1 = 1 / 2 := by
  rw [CoordReg.integral_circleUnif_eq_circleAverage measurable_upper 0 1]
  have hm : Measurable fun θ => upper (circleMap 0 1 θ) :=
    measurable_upper.comp (continuous_circleMap 0 1).measurable
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun θ => upper (circleMap 0 1 θ)) volume a b :=
    fun a b => (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hm.aestronglyMeasurable
      (ae_of_all _ fun θ => norm_upper_le _)
  have him : ∀ θ, (circleMap 0 1 θ).im = Real.sin θ := fun θ => by
    simp [circleMap_zero, Complex.exp_ofReal_mul_I_im, Complex.sin_ofReal_re]
  have h1 : ∫ θ in (0:ℝ)..π, upper (circleMap 0 1 θ) = π := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (1 : ℝ))]
    · simp
    filter_upwards [volume.ae_ne π] with θ hθ h
    rw [uIoc_of_le Real.pi_pos.le] at h
    unfold upper
    rw [him, if_pos (Real.sin_pos_of_pos_of_lt_pi h.1 (lt_of_le_of_ne h.2 hθ))]
  have h2 : ∫ θ in π..2 * π, upper (circleMap 0 1 θ) = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    refine ae_of_all _ fun θ h => ?_
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at h
    unfold upper
    rw [him, if_neg]
    have h3 := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - π) (by linarith [h.1])
      (by linarith [h.2])
    rw [Real.sin_sub_pi] at h3
    linarith
  unfold Real.circleAverage
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 π) (hint π (2 * π)), h1, h2,
    add_zero, smul_eq_mul]
  field_simp

theorem circle_im_ne : ∀ᵐ v ∂circleUnif 0 1, v.im ≠ 0 := by
  set Z : ℂ → ℝ := fun v => if v.im = 0 then 1 else 0 with hZ
  have hm : Measurable Z := Measurable.ite
    (measurableSet_eq_fun Complex.measurable_im measurable_const) measurable_const measurable_const
  have h0 : ∫ v, Z v ∂circleUnif 0 1 = 0 := by
    rw [CoordReg.integral_circleUnif_eq_circleAverage hm 0 1]
    unfold Real.circleAverage
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    have hc : {θ : ℝ | Real.sin θ = 0}.Countable := by
      refine (countable_range fun k : ℤ => (k : ℝ) * π).mono fun θ hθ => ?_
      exact Real.sin_eq_zero_iff.1 hθ
    filter_upwards [hc.ae_notMem volume] with θ hθ _
    have him : (circleMap 0 1 θ).im = Real.sin θ := by
      simp [circleMap_zero, Complex.exp_ofReal_mul_I_im, Complex.sin_ofReal_re]
    rw [hZ]
    exact if_neg (him ▸ hθ)
  have hint : Integrable Z (circleUnif 0 1) :=
    (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun v => by rw [hZ]; dsimp only; split <;> simp)
  have h1 := (integral_eq_zero_iff_of_nonneg (fun v => by rw [hZ]; dsimp only; split <;> simp)
    hint).1 h0
  filter_upwards [h1] with v hv him
  rw [hZ] at hv
  simp [him] at hv

/-- The mollified circle about a real point gives half of its mass to the upper half plane, in the
limit of small mollification. -/
theorem half_mass {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    Tendsto (fun n : ℕ => ∫ p, upper ((y:ℂ) + ((n:ℝ) + 1)⁻¹ • p.1 + ε • p.2) ∂base) atTop
      (𝓝 (1 / 2)) := by
  have h2 : ∫ p, upper p.2 ∂base = 1 / 2 := by
    rw [base_eq, integral_fun_snd, integral_upper_circle]
    simp
  rw [← h2]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const _)
    (fun n => ae_of_all _ fun p => norm_upper_le _) ?_
  · have hc : Continuous fun p : ℂ × ℂ => (y:ℂ) + ((n:ℝ) + 1)⁻¹ • p.1 + ε • p.2 := by
      fun_prop
    exact (measurable_upper.comp hc.measurable).aestronglyMeasurable
  have hne : ∀ᵐ p ∂base, p.2.im ≠ 0 := by
    rw [base_eq]
    exact Measure.quasiMeasurePreserving_snd.ae circle_im_ne
  filter_upwards [hne] with p hp
  have ht : Tendsto (fun n : ℕ => ((y:ℂ) + ((n:ℝ) + 1)⁻¹ • p.1 + ε • p.2).im) atTop
      (𝓝 (ε * p.2.im)) := by
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const p.1.im).add_const
      (ε * p.2.im)
    rw [zero_mul, zero_add] at h
    refine h.congr fun n => ?_
    rw [Complex.add_im, Complex.add_im, Complex.smul_im, Complex.smul_im, Complex.ofReal_im,
      zero_add, smul_eq_mul, smul_eq_mul, one_div]
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_gt_of_ne hp with h | h
  · filter_upwards [ht.eventually_lt_const (mul_neg_of_pos_of_neg hε h)] with n hn
    unfold upper
    rw [if_neg (not_lt.2 h.le), if_neg (not_lt.2 hn.le)]
  · filter_upwards [ht.eventually_const_lt (mul_pos hε h)] with n hn
    unfold upper
    rw [if_pos h, if_pos hn]

/-- The lower truncation reads the mass of the upper half plane. -/
theorem cut_mass {δ : ℝ} (hδ : 0 < δ) (y ε : ℝ) :
    Tendsto (fun j : ℕ => ∫ w : ℂ, Real.smoothTransition ((j:ℝ) * w.im - 1) *
        circleKernel δ ((y:ℂ), ε) w) atTop
      (𝓝 (∫ p, upper ((y:ℂ) + δ • p.1 + ε • p.2) ∂base)) := by
  rw [← integral_kernel_mul hδ (y:ℂ) ε measurable_upper]
  have hK := (circleKernel_smooth hδ ((y:ℂ), ε)).continuous
  refine tendsto_integral_of_dominated_convergence (circleKernel δ ((y:ℂ), ε)) (fun j => ?_)
    (hK.integrable_of_hasCompactSupport (circleKernel_compact hδ _)) (fun j => ae_of_all _ fun w => ?_)
    (ae_of_all _ fun w => ?_)
  · exact ((Real.smoothTransition.continuous.comp
      ((continuous_const.mul Complex.continuous_im).sub continuous_const)).mul
        hK).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
      (circleKernel_nonneg hδ _ _))]
    exact mul_le_of_le_one_left (circleKernel_nonneg hδ _ _) (Real.smoothTransition.le_one _)
  · refine tendsto_const_nhds.congr' ?_
    by_cases hw : 0 < w.im
    swap
    · refine Eventually.of_forall fun j => ?_
      have h0 : Real.smoothTransition ((j:ℝ) * w.im - 1) = 0 := by
        refine Real.smoothTransition.zero_of_nonpos ?_
        have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) j) (not_lt.1 hw)
        linarith
      dsimp only
      rw [h0, zero_mul]
      unfold upper
      rw [if_neg hw, mul_zero]
    · filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hw).eventually_ge_atTop (2:ℝ)]
        with j hj
      unfold upper
      rw [if_pos hw, Real.smoothTransition.one_of_one_le (by linarith), one_mul, mul_one]

theorem inwardTerm_add (g : Fld quantumStrip) (c y : ℝ) {ε : ℝ} (hε : ε ∈ Ioo (0:ℝ) 1) (n j : ℕ) :
    inwardTerm (shift g c) y ε n j = inwardTerm g y ε n j +
      2 * c * ∫ w : ℂ, Real.smoothTransition ((j:ℝ) * w.im - 1) *
        circleKernel ((n:ℝ) + 1)⁻¹ ((y:ℂ), ε) w := by
  have hδ : (0:ℝ) < ((n:ℝ) + 1)⁻¹ := by positivity
  have hk : ∀ w, circleTest (U := ⊤) (y:ℂ) ε n w = circleKernel ((n:ℝ) + 1)⁻¹ ((y:ℂ), ε) w :=
    fun w => N76_1InwardRead.circleTest_plane_apply hδ ((y:ℂ), ε) w
  set F : ℂ → ℝ := fun w => Real.smoothTransition ((j:ℝ) * w.im - 1) *
    circleTest (U := ⊤) (y:ℂ) ε n w with hF
  have hF' : F = fun w => Real.smoothTransition ((j:ℝ) * w.im - 1) *
      circleKernel ((n:ℝ) + 1)⁻¹ ((y:ℂ), ε) w := funext fun w => by rw [hF]; simp only [hk]
  have hgood := N76_1InwardRead.inward_test_good n j (p := (y, ε)) hε
  have hsub : tsupport (fun w : ℂ => Real.smoothTransition ((j:ℝ) * w.im - 1) *
      circleKernel ((n:ℝ) + 1)⁻¹ ((y:ℂ), ε) w) ⊆ points quantumStrip := by
    rw [N76_1Readings.points_strip]
    exact hgood.2.2
  have hφ : ∀ w, asTest quantumStrip F w = Real.smoothTransition ((j:ℝ) * w.im - 1) *
      circleKernel ((n:ℝ) + 1)⁻¹ ((y:ℂ), ε) w := by
    rw [hF']
    exact Classical.epsilon_spec (show ∃ f : Test quantumStrip, ∀ w, f w =
        Real.smoothTransition ((j:ℝ) * w.im - 1) * circleKernel ((n:ℝ) + 1)⁻¹ ((y:ℂ), ε) w from
      ⟨⟨_, hgood.1, hgood.2.1, hsub⟩, fun _ => rfl⟩)
  have hr : regular quantumStrip (fun _ => c) (asTest quantumStrip F) =
      c * ∫ w : ℂ, Real.smoothTransition ((j:ℝ) * w.im - 1) *
        circleKernel ((n:ℝ) + 1)⁻¹ ((y:ℂ), ε) w := by
    rw [N25_2.regular_apply (locallyIntegrableOn_const c), ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun w => by simp only [hφ])
  unfold inwardTerm
  rw [if_pos hε, if_pos hε]
  change 2 * (g (asTest quantumStrip F) + regular quantumStrip (fun _ => c) (asTest quantumStrip F)) =
    2 * g (asTest quantumStrip F) + _
  rw [hr]
  ring

theorem scalarLimit_eq {a : ℕ → ℝ} {v : ℝ} (h : Tendsto a atTop (𝓝 v)) : scalarLimit a = v := by
  unfold scalarLimit
  rw [dif_pos ⟨v, h⟩]
  exact tendsto_nhds_unique (Exists.choose_spec (⟨v, h⟩ : ∃ v, Tendsto a atTop (𝓝 v))) h

theorem inwardConverges_add {g : Fld quantumStrip} {y ε : ℝ} (hε : ε ∈ Ioo (0:ℝ) 1) (c : ℝ)
    (h : InwardConverges g y ε) :
    InwardConverges (shift g c) y ε ∧ inwardAverage (shift g c) y ε = inwardAverage g y ε + c := by
  set M : ℕ → ℝ := fun n => ∫ p, upper ((y:ℂ) + ((n:ℝ) + 1)⁻¹ • p.1 + ε • p.2) ∂base with hM
  have ht : ∀ᶠ n : ℕ in atTop, Tendsto (inwardTerm (shift g c) y ε n) atTop
      (𝓝 (inwardInner g y ε n + 2 * c * M n)) := by
    refine h.1.mono fun n hn => ?_
    have hδ : (0:ℝ) < ((n:ℝ) + 1)⁻¹ := by positivity
    exact (hn.add ((cut_mass hδ y ε).const_mul (2 * c))).congr fun j =>
      (inwardTerm_add g c y hε n j).symm
  have hi : ∀ᶠ n : ℕ in atTop,
      inwardInner (shift g c) y ε n = inwardInner g y ε n + 2 * c * M n :=
    ht.mono fun n hn => scalarLimit_eq hn
  have ha : Tendsto (inwardInner (shift g c) y ε) atTop (𝓝 (inwardAverage g y ε + c)) := by
    have h3 := h.2.add ((half_mass hε.1 y).const_mul (2 * c))
    rw [show 2 * c * (1 / 2) = c by ring] at h3
    exact h3.congr' (hi.mono fun n hn => hn.symm)
  have he : inwardAverage (shift g c) y ε = inwardAverage g y ε + c := scalarLimit_eq ha
  refine ⟨⟨?_, he ▸ ha⟩, he⟩
  filter_upwards [ht, hi] with n hn hn'
  rw [hn']
  exact hn

theorem dyadicMeasure_eq {m : ℝ → Measure ℝ} {μ : Measure ℝ} (h : dyadicVague univ m μ) :
    dyadicMeasure univ m = μ := by
  have hex : ∃ μ, dyadicVague (univ : Set ℝ) m μ := ⟨μ, h⟩
  unfold dyadicMeasure
  rw [dif_pos hex]
  have h' := hex.choose_spec
  have : IsFiniteMeasureOnCompacts μ := ⟨fun K hK => h.2.1 K (subset_univ _) hK⟩
  have : IsFiniteMeasureOnCompacts hex.choose := ⟨fun K hK => h'.2.1 K (subset_univ _) hK⟩
  exact Measure.ext_of_integral_eq_on_compactlySupported fun f => tendsto_nhds_unique
    (h'.2.2.2 f f.continuous f.hasCompactSupport (subset_univ _))
    (h.2.2.2 f f.continuous f.hasCompactSupport (subset_univ _))

theorem stripLength_add {γ : ℝ} (c : ℝ) {g : Fld quantumStrip} (hP : InwardPatch g)
    (hpos : stripLengthLimit γ g univ ≠ 0) :
    stripLengthLimit γ (shift g c) =
      ENNReal.ofReal (Real.exp (γ * c / 2)) • stripLengthLimit γ g := by
  set r := ENNReal.ofReal (Real.exp (γ * c / 2)) with hr
  set ν := stripLengthLimit γ g with hν
  have hd : dyadicVague univ (stripLengthApprox γ g) ν := by
    by_cases h : ∃ μ, dyadicVague (univ : Set ℝ) (stripLengthApprox γ g) μ
    · have e : ν = h.choose := by
        rw [hν]; unfold stripLengthLimit dyadicMeasure; rw [dif_pos h]
      rw [e]; exact h.choose_spec
    · exact absurd (show ν univ = 0 by
        rw [hν]; unfold stripLengthLimit dyadicMeasure; rw [dif_neg h]; rfl) hpos
  have key : ∀ K : Set ℝ, IsCompact K → ∃ δ > (0:ℝ), ∀ ε ∈ Ioo 0 δ,
      (stripLengthApprox γ (shift g c) ε).restrict K =
        r • (stripLengthApprox γ g ε).restrict K := by
    intro K hK
    obtain ⟨δ, hδ, -, hconv⟩ := hP K hK
    refine ⟨δ, hδ.1, fun ε hε => ?_⟩
    have hε1 : ε ∈ Ioo (0:ℝ) 1 := ⟨hε.1, hε.2.trans_le hδ.2⟩
    unfold stripLengthApprox weight
    rw [if_pos hε1, if_pos hε1, restrict_withDensity hK.measurableSet,
      restrict_withDensity hK.measurableSet, ← withDensity_smul' _ _ (by rw [hr]; exact ENNReal.ofReal_ne_top)]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    rw [(inwardConverges_add hε1 c (hconv y hy ε hε)).2, Pi.smul_apply, smul_eq_mul, hr,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [show γ * (inwardAverage g y ε + c) / 2 = γ * c / 2 + γ * inwardAverage g y ε / 2 by ring,
      Real.exp_add]
    ring
  have hsmall : ∀ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ((2:ℝ) ^ n)⁻¹ ∈ Ioo 0 δ := by
    intro δ hδ
    have h0 : Tendsto (fun n : ℕ => ((2:ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop
    filter_upwards [h0.eventually_lt_const hδ] with n hn
    exact ⟨by positivity, hn⟩
  refine dyadicMeasure_eq ⟨by rw [Measure.smul_apply, hd.1, smul_zero], fun B hB hc => ?_,
    fun B hB hc => ?_, fun f hf hfc hsupp => ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (by rw [hr]; exact ENNReal.ofReal_lt_top) (hd.2.1 B hB hc)
  · obtain ⟨δ, hδ, h⟩ := key B hc
    filter_upwards [hsmall δ hδ, hd.2.2.1 B hB hc] with n hn hfin
    rw [← Measure.restrict_apply_self, h _ hn, Measure.smul_apply, Measure.restrict_apply_self,
      smul_eq_mul]
    exact ENNReal.mul_lt_top (by rw [hr]; exact ENNReal.ofReal_lt_top) hfin
  · obtain ⟨δ, hδ, h⟩ := key (tsupport f) hfc
    have hres : ∀ μ : Measure ℝ, ∫ x, f x ∂μ = ∫ x, f x ∂μ.restrict (tsupport f) := fun μ =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        image_eq_zero_of_notMem_tsupport hx).symm
    rw [integral_smul_measure]
    refine ((hd.2.2.2 f hf hfc hsupp).const_smul r.toReal).congr' ?_
    filter_upwards [hsmall δ hδ] with n hn
    rw [hres (stripLengthApprox γ (shift g c) _), h _ hn, integral_smul_measure, ← hres]

theorem stripShore_shift (g : Fld quantumStrip) (c : ℝ) (s : Side) :
    stripShore (shift g c) s = shift (stripShore g s) c := by
  unfold stripShore
  split
  · set F : ℂ → ℂ := fun z => π * Complex.I - z with hF
    have hd : Differentiable ℂ F := by rw [hF]; fun_prop
    have hi : Function.Injective F := fun x y h => by
      rw [hF] at h; dsimp at h; linear_combination -h
    have hm : MapsTo F (points quantumStrip) (points quantumStrip) := by
      rw [N76_1Readings.points_strip]
      intro z hz
      change 0 < z.im ∧ z.im < π at hz
      change 0 < (F z).im ∧ (F z).im < π
      simp only [hF, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
      constructor <;> linarith [hz.1, hz.2]
    have h := N21_2Fin.pullAdd_shift (U := quantumStrip) (V := quantumStrip) (f := F)
      (g := fun _ => (0:ℝ)) (g' := fun _ => (0:ℝ)) hd.differentiableOn hi.injOn hm continuousOn_const
      c 0 (fun z _ => by simp) g
    rwa [sub_zero] at h
  · rfl

/-- Adding the constant `c` to the field of a bead multiplies both shore lengths by
`exp (γ c / 2)`. -/
theorem length_shift {γ c : ℝ} {B B' : QuantumBead}
    (h : B'.field = B.field + regular quantumStrip (fun _ => c)) (hs : StripReadings γ B.field)
    (s : Side) :
    B'.length γ s = ENNReal.ofReal (Real.exp (γ * c / 2)) • B.length γ s := by
  obtain ⟨-, -, -, -, hsh⟩ := hs
  obtain ⟨hP, -, -, hpos⟩ := hsh s
  unfold QuantumBead.length QuantumBead.shoreField
  rw [show B'.field = shift B.field c from h, stripShore_shift]
  exact stripLength_add c hP hpos.1.ne'

/-- The constant `2/γ log lam` multiplies the lengths by `lam`. -/
theorem length_scale {γ lam : ℝ} (hγ : γ ≠ 0) (hlam : 0 < lam) {B B' : QuantumBead}
    (h : B'.field = B.field + regular quantumStrip (fun _ => 2 / γ * Real.log lam))
    (hs : StripReadings γ B.field) (s : Side) :
    B'.length γ s = ENNReal.ofReal lam • B.length γ s := by
  rw [length_shift h hs s, show γ * (2 / γ * Real.log lam) / 2 = Real.log lam by field_simp,
    Real.exp_log hlam]

end IGBlueprint.Lib.N76_5Tail
