import MoTWeld.PoissonCharacteristic

/-!
# The infinitely divisible laws of the quadrant

For a jump measure `Λ` on the open quadrant with `∫ min(1, z₁+z₂) dΛ < ∞` the law of `∫ z dN` exists (`exists_law`), with two lower bounds: it charges
neighbourhoods of `0` if the mean is small, and the boxes charged by `Λ` if `Λ` is finite.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.Quadrant

/-- The exponent. -/
def Psi (Λ : Measure (ℝ × ℝ)) (ξ : ℝ × ℝ) : ℂ := ∫ z, (1 - cis (dot ξ z)) ∂Λ

theorem measurable_dot (ξ : ℝ × ℝ) : Measurable (dot ξ) := by unfold dot; fun_prop

theorem dot_add (ξ z w : ℝ × ℝ) : dot ξ (z + w) = dot ξ z + dot ξ w := by simp only [dot, Prod.fst_add, Prod.snd_add]; ring

theorem sigmaFinite_of {Λ : Measure (ℝ × ℝ)} (hp : ∀ᵐ z ∂Λ, 0 < z.1 ∧ 0 < z.2)
    (hs : ∫⁻ z, ENNReal.ofReal (min 1 (z.1 + z.2)) ∂Λ < ⊤) : SigmaFinite Λ := by
  refine Measure.sigmaFinite_of_countable (S := insert {z | z.1 + z.2 ≤ 0} (range fun n : ℕ => {z : ℝ × ℝ | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤
    ENNReal.ofReal (min 1 (z.1 + z.2))})) ((countable_range _).insert _) ?_ ?_
  · rintro s (rfl | ⟨n, rfl⟩)
    · have : Λ {z | z.1 + z.2 ≤ 0} = 0 := by
        refine measure_mono_null (fun z hz => ?_) (ae_iff.1 hp)
        simp only [mem_ofPred_eq] at hz ⊢
        rintro ⟨h1, h2⟩; linarith
      rw [this]; exact ENNReal.zero_lt_top
    · have hn : ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≠ 0 := by
        rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
      refine (meas_ge_le_lintegral_div (by fun_prop) hn ENNReal.ofReal_ne_top).trans_lt ?_
      exact ENNReal.div_lt_top hs.ne hn
  · refine eq_univ_of_forall fun z => ?_
    rcases le_or_gt (z.1 + z.2) 0 with h | h
    · exact ⟨_, mem_insert _ _, h⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt h
      refine ⟨_, mem_insert_of_mem _ ⟨n, rfl⟩, ENNReal.ofReal_le_ofReal (le_min ?_ hn.le)⟩
      rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]

theorem dot_small {Λ : Measure (ℝ × ℝ)} (hp : ∀ᵐ z ∂Λ, 0 < z.1 ∧ 0 < z.2)
    (hs : ∫⁻ z, ENNReal.ofReal (min 1 (z.1 + z.2)) ∂Λ < ⊤) (ξ : ℝ × ℝ) : ∫⁻ z, ENNReal.ofReal (min 1 |dot ξ z|) ∂Λ ≠ ⊤ := by
  have h1 : ∫⁻ z, ENNReal.ofReal (|ξ.1| + |ξ.2| + 1) * ENNReal.ofReal (min 1 (z.1 + z.2)) ∂Λ ≠ ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs.ne
  refine ne_top_of_le_ne_top h1 (lintegral_mono_ae ?_)
  filter_upwards [hp] with z ⟨h1, h2⟩
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have a1 := abs_nonneg ξ.1
  have a2 := abs_nonneg ξ.2
  have h3 : |dot ξ z| ≤ (|ξ.1| + |ξ.2|) * (z.1 + z.2) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos h1, abs_of_pos h2]
    nlinarith [mul_nonneg a1 h2.le, mul_nonneg a2 h1.le]
  rcases le_total 1 (z.1 + z.2) with h | h
  · rw [min_eq_left h]; linarith [min_le_left 1 |dot ξ z|]
  · rw [min_eq_right h]; nlinarith [min_le_right 1 |dot ξ z|]

theorem exists_law {Λ : Measure (ℝ × ℝ)} (hp : ∀ᵐ z ∂Λ, 0 < z.1 ∧ 0 < z.2)
    (hs : ∫⁻ z, ENNReal.ofReal (min 1 (z.1 + z.2)) ∂Λ < ⊤) :
    ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧ (∀ ξ, ∫ z, cis (dot ξ z) ∂μ = Complex.exp (-Psi Λ ξ)) ∧
      (∀ᵐ z ∂μ, 0 ≤ z.1 ∧ 0 ≤ z.2) ∧
      (∀ δ : ℝ, 0 < δ → ∫⁻ z, ENNReal.ofReal (z.1 + z.2) ∂Λ < ENNReal.ofReal δ → 0 < μ {z | z.1 < δ ∧ z.2 < δ}) ∧
      (Λ univ ≠ ⊤ → ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ c → 0 < Λ (Icc a b ×ˢ Icc c d) → 0 < μ (Icc a b ×ˢ Icc c d)) := by
  have hσ := sigmaFinite_of hp hs
  obtain ⟨Ω, _, P, N, hP, hN, h⟩ := MoT.POIA.exists_poisson_type Λ
  have m1 : Measurable fun z : ℝ × ℝ => ENNReal.ofReal z.1 := by fun_prop
  have m2 : Measurable fun z : ℝ × ℝ => ENNReal.ofReal z.2 := by fun_prop
  let Z : Ω → ℝ × ℝ := fun ω => ((∫⁻ z, ENNReal.ofReal z.1 ∂N ω).toReal, (∫⁻ z, ENNReal.ofReal z.2 ∂N ω).toReal)
  have hZ : Measurable Z :=
    ((Measure.measurable_lintegral m1).comp hN).ennreal_toReal.prodMk ((Measure.measurable_lintegral m2).comp hN).ennreal_toReal
  have hpos : ∀ᵐ ω ∂P, ∀ᵐ z ∂N ω, 0 < z.1 ∧ 0 < z.2 := by
    have hm : MeasurableSet {z : ℝ × ℝ | ¬(0 < z.1 ∧ 0 < z.2)} :=
      ((measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd)).compl
    have h0 : Λ {z : ℝ × ℝ | ¬(0 < z.1 ∧ 0 < z.2)} = 0 := ae_iff.1 hp
    have h1 := MoT.POIA.mean_set h hm (by rw [h0]; exact ENNReal.zero_ne_top)
    rw [h0] at h1
    filter_upwards [(lintegral_eq_zero_iff (f := fun ω => N ω {z : ℝ × ℝ | ¬(0 < z.1 ∧ 0 < z.2)})
      ((Measure.measurable_coe hm).comp hN)).1 h1] with ω hω
    exact ae_iff.2 hω
  have hint : ∀ ξ, ∀ᵐ ω ∂P, Integrable (dot ξ) (N ω) := fun ξ => ae_integrable h (measurable_dot ξ) (dot_small hp hs ξ)
  have hdot : ∀ ξ, ∀ᵐ ω ∂P, dot ξ (Z ω) = ∫ z, dot ξ z ∂N ω := by
    intro ξ
    filter_upwards [hpos, hint (1, 0), hint (0, 1)] with ω h1 h2 h3
    have h2' : Integrable (fun z : ℝ × ℝ => z.1) (N ω) := h2.congr (.of_forall fun z => by simp [dot])
    have h3' : Integrable (fun z : ℝ × ℝ => z.2) (N ω) := h3.congr (.of_forall fun z => by simp [dot])
    have e1 : (Z ω).1 = ∫ z, z.1 ∂N ω := (integral_eq_lintegral_of_nonneg_ae (h1.mono fun z hz => hz.1.le) h2'.1).symm
    have e2 : (Z ω).2 = ∫ z, z.2 ∂N ω := (integral_eq_lintegral_of_nonneg_ae (h1.mono fun z hz => hz.2.le) h3'.1).symm
    simp only [dot]
    rw [integral_add (h2'.const_mul _) (h3'.const_mul _), integral_const_mul, integral_const_mul, e1, e2]
  refine ⟨P.map Z, inferInstance, fun ξ => ?_, ?_, fun δ hδ hl => ?_, fun hfin a b c d ha hc hB => ?_⟩
  · rw [integral_map (f := fun z => cis (dot ξ z)) hZ.aemeasurable
      (continuous_cis.measurable.comp (measurable_dot ξ)).aestronglyMeasurable, Psi,
      ← charFunctional h hN.aemeasurable (measurable_dot ξ) (dot_small hp hs ξ)]
    exact integral_congr_ae ((hdot ξ).mono fun ω hω => by simp only [hω])
  · refine (ae_map_iff hZ.aemeasurable ?_).2 (.of_forall fun ω => ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩)
    exact (measurableSet_le measurable_const measurable_fst).inter (measurableSet_le measurable_const measurable_snd)
  · have hm : MeasurableSet {z : ℝ × ℝ | z.1 < δ ∧ z.2 < δ} :=
      (measurableSet_lt measurable_fst measurable_const).inter (measurableSet_lt measurable_snd measurable_const)
    rw [Measure.map_apply hZ hm]
    refine pos_iff_ne_zero.2 fun h0 => hl.not_ge ?_
    have h1 : ∀ᵐ ω ∂P, ¬((Z ω).1 < δ ∧ (Z ω).2 < δ) := measure_eq_zero_iff_ae_notMem.1 h0
    rw [← MoT.POIA.lintegral_lintegral h (f := fun z : ℝ × ℝ => ENNReal.ofReal (z.1 + z.2)) (by fun_prop)]
    calc ENNReal.ofReal δ = ∫⁻ _, ENNReal.ofReal δ ∂P := by simp
      _ ≤ _ := lintegral_mono_ae ?_
    filter_upwards [h1, hpos] with ω h2 h3
    by_cases h4 : (Z ω).1 < δ
    · have h5 : δ ≤ (Z ω).2 := not_lt.1 fun h => h2 ⟨h4, h⟩
      refine (ENNReal.ofReal_le_ofReal h5).trans (ENNReal.ofReal_toReal_le.trans (lintegral_mono_ae ?_))
      filter_upwards [h3] with z hz
      exact ENNReal.ofReal_le_ofReal (by linarith [hz.1])
    · refine (ENNReal.ofReal_le_ofReal (not_lt.1 h4)).trans (ENNReal.ofReal_toReal_le.trans (lintegral_mono_ae ?_))
      filter_upwards [h3] with z hz
      exact ENNReal.ofReal_le_ofReal (by linarith [hz.2])
  · set B : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c d with hBdef
    have hBm : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
    have hne : B.Nonempty := nonempty_of_measure_ne_zero hB.ne'
    obtain ⟨p, hp1, hp2⟩ := hne
    have hb : 0 ≤ b := ha.trans (hp1.1.trans hp1.2)
    have hd : 0 ≤ d := hc.trans (hp2.1.trans hp2.2)
    have f1 : Λ B ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))
    have f2 : Λ Bᶜ ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))
    have hi : IndepFun (fun ω => N ω B) (fun ω => N ω Bᶜ) P := by
      have h1 := (MoT.POIA.indepFun_restrict h hN.aemeasurable hBm hBm.compl disjoint_compl_right).comp
        (Measure.measurable_coe MeasurableSet.univ) (Measure.measurable_coe MeasurableSet.univ)
      simpa [Function.comp_def] using! h1
    have e1 : 0 < P {ω | N ω B = 1} := by
      have h1 := h.law B hBm f1
      have h2 : P {ω | N ω B = 1} = P.map (fun ω => N ω B) {1} := by
        rw [Measure.map_apply_of_aemeasurable h1.aemeasurable (measurableSet_singleton _)]; rfl
      have h3 : (fun k : ℕ => (k : ℝ≥0∞)) ⁻¹' {1} = {1} := by ext k; simp
      rw [h2, h1.map_eq, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), h3, poissonMeasure_singleton,
        ENNReal.ofReal_pos]
      have : 0 < ((Λ B).toNNReal : ℝ) := NNReal.coe_pos.2 (ENNReal.toNNReal_pos hB.ne' f1)
      positivity
    have e2 : 0 < P {ω | N ω Bᶜ = 0} := by
      rw [MoT.POIA.void h hBm.compl]
      exact pos_iff_ne_zero.2 fun h0 => f2 (MoT.POIA.nexp_eq_zero.1 h0)
    have e3 : 0 < P ({ω | N ω B = 1} ∩ {ω | N ω Bᶜ = 0}) := by
      have := hi.measure_inter_preimage_eq_mul {1} {0} (measurableSet_singleton _) (measurableSet_singleton _)
      have h4 : P ({ω | N ω B = 1} ∩ {ω | N ω Bᶜ = 0}) = P {ω | N ω B = 1} * P {ω | N ω Bᶜ = 0} := this
      rw [h4]
      exact ENNReal.mul_pos e1.ne' e2.ne'
    rw [Measure.map_apply hZ hBm]
    refine e3.trans_le (measure_mono ?_)
    rintro ω ⟨g1, g2⟩
    simp only [mem_ofPred_eq] at g1 g2
    have box : ∀ (f : ℝ × ℝ → ℝ) (u v : ℝ), 0 ≤ v → (∀ z ∈ B, u ≤ f z ∧ f z ≤ v) →
        (∫⁻ z, ENNReal.ofReal (f z) ∂N ω).toReal ∈ Icc u v := by
      intro f u v hv hf
      have k0 : ∫⁻ z, ENNReal.ofReal (f z) ∂N ω = ∫⁻ z in B, ENNReal.ofReal (f z) ∂N ω := by
        rw [← lintegral_add_compl _ hBm, setLIntegral_measure_zero _ _ g2, add_zero]
      have k1 : ENNReal.ofReal u ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂N ω := by
        rw [k0]
        calc ENNReal.ofReal u = ∫⁻ _ in B, ENNReal.ofReal u ∂N ω := by simp [g1]
          _ ≤ _ := setLIntegral_mono' hBm fun z hz => ENNReal.ofReal_le_ofReal (hf z hz).1
      have k2 : ∫⁻ z, ENNReal.ofReal (f z) ∂N ω ≤ ENNReal.ofReal v := by
        rw [k0]
        calc _ ≤ ∫⁻ _ in B, ENNReal.ofReal v ∂N ω := setLIntegral_mono' hBm fun z hz => ENNReal.ofReal_le_ofReal (hf z hz).2
          _ = _ := by simp [g1]
      exact ⟨(ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top k2)).1 k1, ENNReal.toReal_le_of_le_ofReal hv k2⟩
    exact ⟨box Prod.fst a b hb fun z hz => hz.1, box Prod.snd c d hd fun z hz => hz.2⟩

end MoT.Weld.Quadrant
