import MoT.S04C2BD

/-!
# 4.C2b, lemmas: the Laplace exponent of a size with a power tail, the sum of the sizes over a set of labels
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04C2B

/-! ## The Laplace exponent -/

section Exponent

variable {X : Type} [MeasurableSpace X] {ν : Measure X} {D : X → ℝ≥0∞} {K : ℝ≥0∞} {β : ℝ}

/-- A size with a power tail is finite almost everywhere. -/
theorem ae_ne_top (hK : K ≠ ⊤) (hβ : 0 < β)
    (hT : ∀ z : ℝ, 0 < z → ν {x | ENNReal.ofReal z < D x} = K * ENNReal.ofReal (z ^ (-β))) : ∀ᵐ x ∂ν, D x ≠ ⊤ := by
  rw [ae_iff]
  have h1 : Tendsto (fun z : ℝ => K * ENNReal.ofReal (z ^ (-β))) atTop (𝓝 (K * ENNReal.ofReal 0)) :=
    ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (tendsto_rpow_neg_atTop hβ)) (Or.inr hK)
  rw [ENNReal.ofReal_zero, mul_zero] at h1
  refine le_antisymm (ge_of_tendsto h1 ?_) zero_le
  filter_upwards [eventually_gt_atTop 0] with z hz
  rw [← hT z hz]
  refine measure_mono fun x hx => ?_
  have hx' : D x = ⊤ := not_not.1 hx
  show ENNReal.ofReal z < D x
  rw [hx']; exact ENNReal.ofReal_lt_top

/-- `∫ (1 - e^{-qD}) dν = K Γ(1-β) q^β` if `ν(D > z) = K z^{-β}`, `0 < β < 1`. -/
theorem lintegral_exponent (hD : Measurable D) (hK : K ≠ ⊤) (hβ : 0 < β) (hβ1 : β < 1)
    (hT : ∀ z : ℝ, 0 < z → ν {x | ENNReal.ofReal z < D x} = K * ENNReal.ofReal (z ^ (-β))) {q : ℝ} (hq : 0 < q) :
    ∫⁻ x, (1 - POIA.nexp (ENNReal.ofReal q * D x)) ∂ν = K * ENNReal.ofReal (Real.Gamma (1 - β) * q ^ β) := by
  have hfin := ae_ne_top hK hβ hT
  have hc : Continuous fun t : ℝ => q * Real.exp (-(q * t)) := by fun_prop
  have hprim : ∀ x : ℝ, ∫ t in (0 : ℝ)..x, q * Real.exp (-(q * t)) = 1 - Real.exp (-(q * x)) := by
    intro x
    have hd : ∀ t ∈ uIcc 0 x, HasDerivAt (fun t : ℝ => -Real.exp (-(q * t))) (q * Real.exp (-(q * t))) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => -(q * t)) (-q) t := by
        convert! ((hasDerivAt_id t).const_mul q).neg using 1
        simp
      convert! h1.exp.neg using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    simp; ring
  have h := lintegral_comp_eq_lintegral_meas_lt_mul ν (f := fun x => (D x).toReal) (g := fun t => q * Real.exp (-(q * t)))
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg) hD.ennreal_toReal.aemeasurable (fun t _ => hc.intervalIntegrable _ _)
    (ae_of_all _ fun t => (mul_pos hq (Real.exp_pos _)).le)
  have e1 : ∫⁻ x, (1 - POIA.nexp (ENNReal.ofReal q * D x)) ∂ν =
      ∫⁻ x, ENNReal.ofReal (∫ t in (0 : ℝ)..(D x).toReal, q * Real.exp (-(q * t))) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [hfin] with x hx
    rw [hprim, POIA.nexp_of_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx), ENNReal.toReal_mul, ENNReal.toReal_ofReal hq.le,
      ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
  have e2 : ∫⁻ t in Ioi (0 : ℝ), ν {x | t < (D x).toReal} * ENNReal.ofReal (q * Real.exp (-(q * t))) =
      ∫⁻ t in Ioi (0 : ℝ), K * ENNReal.ofReal (q * (t ^ ((1 - β) - 1) * Real.exp (-(q * t)))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    have h1 : ν {x | t < (D x).toReal} = ν {x | ENNReal.ofReal t < D x} := by
      refine measure_congr ?_
      filter_upwards [hfin] with x hx
      exact propext (ENNReal.ofReal_lt_iff_lt_toReal ht.le hx).symm
    show ν {x | t < (D x).toReal} * ENNReal.ofReal (q * Real.exp (-(q * t))) = _
    rw [h1, hT t ht, mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos ht _).le]
    congr 2
    rw [show (1 - β) - 1 = -β by ring]; ring
  have hi := Real.integral_rpow_mul_exp_neg_mul_Ioi (show 0 < 1 - β by linarith) hq
  have hpos : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (by linarith)
  have hint : IntegrableOn (fun t : ℝ => t ^ ((1 - β) - 1) * Real.exp (-(q * t))) (Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hi]; positivity
  have hm : Measurable fun t : ℝ => ENNReal.ofReal (q * (t ^ ((1 - β) - 1) * Real.exp (-(q * t)))) := by fun_prop
  rw [e1, h, e2, lintegral_const_mul _ hm, ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul q), integral_const_mul, hi]
  · congr 2
    rw [one_div, Real.inv_rpow hq.le, Real.rpow_sub hq, Real.rpow_one]
    have : 0 < q ^ β := Real.rpow_pos_of_pos hq _
    field_simp
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t (ht : 0 < t)
    have := Real.rpow_pos_of_pos ht ((1 - β) - 1)
    positivity

end Exponent

/-! ## The sum of the sizes over a set of labels -/

/-- The sum of the sizes of the points with label in `B`. -/
def sumOn (D : HField → ℝ≥0∞) (B : Set ℝ) (m : Measure (ℝ × HField)) : ℝ≥0∞ := ∫⁻ p in {p | p.1 ∈ B}, D p.2 ∂m

variable {D : HField → ℝ≥0∞}

theorem sumOn_pointMeasure (hD : Measurable D) {B : Set ℝ} (hB : MeasurableSet B) (r : RawChain HField) :
    sumOn D B (pointMeasure r) = ∑' i, if (r i).isSome ∧ lab r i ∈ B then D (fieldAt r i) else 0 := by
  have hB' : MeasurableSet {p : ℝ × HField | p.1 ∈ B} := measurable_fst hB
  have hf : Measurable ({p : ℝ × HField | p.1 ∈ B}.indicator fun p => D p.2) := (hD.comp measurable_snd).indicator hB'
  rw [sumOn, ← lintegral_indicator hB', lintegral_pointMeasure _ hf]
  refine tsum_congr fun i => ?_
  cases h : r i with
  | none => simp
  | some x => by_cases hx : x.1 ∈ B <;> simp [lab, fieldAt, h, hx, Set.indicator]

theorem measurable_sumOn (hD : Measurable D) {B : Set ℝ} (hB : MeasurableSet B) : Measurable (sumOn D B) := by
  have hB' : MeasurableSet {p : ℝ × HField | p.1 ∈ B} := measurable_fst hB
  have e : sumOn D B = fun m => ∫⁻ p, {p : ℝ × HField | p.1 ∈ B}.indicator (fun p => D p.2) p ∂m :=
    funext fun m => (lintegral_indicator hB' _).symm
  rw [e]
  exact Measure.measurable_lintegral ((hD.comp measurable_snd).indicator hB')

/-- The sums over the sets of labels form a measure. -/
theorem sumOn_eq (D : HField → ℝ≥0∞) (m : Measure (ℝ × HField)) {B : Set ℝ} (hB : MeasurableSet B) :
    sumOn D B m = (m.withDensity fun p => D p.2).map Prod.fst B := by
  rw [Measure.map_apply measurable_fst hB, withDensity_apply _ (measurable_fst hB)]; rfl

/-! ## Sizes of beads -/

theorem measurable_total (γ : ℝ) (g : Anc.Gauge) : Measurable (g.total γ) := by
  cases g with
  | len s =>
    have h1 : Measurable (qLen γ) := by
      have := ((S03A2M.choice_borel γ).2 hWin {0}ᶜ ⟨isOpen_compl_singleton, fun _ _ => ⟨1, one_pos, by ext z; exact and_comm⟩⟩).1
      have e : (Anc.edgeLen γ {0}ᶜ : HField → Measure ℝ) = qLen γ := funext fun h => Anc.edgeLen_half γ _ h
      rwa [e] at this
    have h2 : Anc.Gauge.total γ (.len s) = fun h => qLen γ h s.ray := funext fun h => bankTotal_eq γ h s
    rw [h2]
    have h3 : MeasurableSet s.ray := (measurable_const_mul _ measurableSet_Ioi : MeasurableSet ((fun x : ℝ => s.sign * x) ⁻¹' Ioi 0))
    exact (Measure.measurable_coe h3).comp h1
  | area => exact (Measure.measurable_coe MeasurableSet.univ).comp ((S03A2M.choice_borel γ).1 hWin).1

/-- The tail of the size `g` for a bead of the thin wedge, from `S04C1.tails`; the exponent is in `(0,1)`. -/
theorem tail_gauge {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (g : Anc.Gauge) :
    ∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧ 0 < -wedgeDrift γ w / g.rate γ ∧ -wedgeDrift γ w / g.rate γ < 1 ∧
      ∀ z : ℝ, 0 < z → beadMeasure γ (-wedgeDrift γ w) {h | ENNReal.ofReal z < g.total γ h} =
        K * ENNReal.ofReal (z ^ (-(-wedgeDrift γ w / g.rate γ))) := by
  have h0 := hγ.1
  have hc := drift_pos hγ hw'
  have hc' : -wedgeDrift γ w < γ / 2 := by
    have e : -wedgeDrift γ w = γ / 2 - w / γ := by unfold wedgeDrift; field_simp; ring
    have : 0 < w / γ := div_pos hw h0
    linarith
  set c := -wedgeDrift γ w
  obtain ⟨T, -, M⟩ := MoT.S04C1.tails hγ
  cases g with
  | len s =>
    have er : c / Anc.Gauge.rate γ (.len s) = 2 * c / γ := by show c / (γ / 2) = _; field_simp
    rw [er]
    have hq : 0 < 2 * c / γ := by positivity
    have hq1 : 2 * c / γ < 1 := by rw [div_lt_one h0]; linarith
    obtain ⟨K, k0, k1, hK⟩ := (M c hc).1 _ ⟨hq, hq1.le⟩
    exact ⟨K, k0, k1, hq, hq1, fun z hz => by rw [← hK s]; exact (T c hc z hz).1 s⟩
  | area =>
    have hk : (1 : ℝ) / 2 < min 1 (2 / γ ^ 2) := by
      refine lt_min (by norm_num) ?_
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [hγ.2]
    have hq : c / γ < 1 / 2 := by rw [div_lt_iff₀ h0]; linarith
    have := (M c hc).2.2.1 _ ⟨div_pos hc h0, hq.trans hk⟩
    exact ⟨_, this.1, this.2, div_pos hc h0, hq.trans (by norm_num), fun z hz => (T c hc z hz).2.2.1⟩

end MoT.S04C2B
