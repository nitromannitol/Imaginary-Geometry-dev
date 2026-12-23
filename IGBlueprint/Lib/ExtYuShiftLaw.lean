import IGBlueprint.Lib.ExtYuShiftPair

/-!
# Lowering the weights by two: the reversed laws

* `inner_rev`: reversal of the outer curve gives reversal of the inner curve, by cancellation of the
  plain chord in the free pocket of the inner curve (`ρ ≤ 0`);
* `branch_rev`: reversal of the inner curve gives reversal of its branch in the pocket of the outer
  curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.ExtYuShift

open IGBlueprint IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N6_5Fin IGBlueprint.Lib.N3_2

section General
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- The first marginal of a pair law weighted in the second coordinate. -/
theorem fst_weighted {ν : Measure X} [IsProbabilityMeasure ν] {κ : Kernel X Y} [IsMarkovKernel κ]
    {g : Y → ℝ≥0∞} (hg : Measurable g) :
    ((ν ⊗ₘ κ).withDensity fun p => g p.2).fst = ν.withDensity fun x => ∫⁻ y, g y ∂κ x := by
  ext A hA
  rw [Measure.fst_apply hA, withDensity_apply _ (measurable_fst hA), withDensity_apply _ hA]
  have e : (Prod.fst ⁻¹' A : Set (X × Y)) = A ×ˢ univ := by ext; simp
  have mg : Measurable fun p : X × Y => g p.2 := hg.comp measurable_snd
  rw [e, Measure.setLIntegral_compProd mg hA MeasurableSet.univ]
  simp

/-- A pair law weighted in the first coordinate, in the other order. -/
theorem weighted_swap {ν : Measure X} [IsProbabilityMeasure ν] {κ : Kernel X Y} [IsMarkovKernel κ]
    {ν' : Measure Y} [IsProbabilityMeasure ν'] {κ' : Kernel Y X} [IsMarkovKernel κ']
    (h : (ν ⊗ₘ κ).map Prod.swap = ν' ⊗ₘ κ') {g : Y → ℝ≥0∞} (hg : Measurable g) :
    (ν'.withDensity g ⊗ₘ κ').map Prod.swap = (ν ⊗ₘ κ).withDensity fun p => g p.2 := by
  have m1 : Measurable fun p : Y × X => g p.1 := hg.comp measurable_fst
  rw [Measure.withDensity_compProd hg, swap_withDensity m1, ← h, swap_swap]
  rfl

end General

variable {k m ρ : ℝ} {κ₁ κ₂ κ₃ κ₄ : Kernel Curve Curve}

/-- **The inner curve reverses.** -/
theorem inner_rev (hk : flowing k) (hm : -2 < m) (hρ : -2 < m + ρ) (h0 : ρ ≤ 0)
    (H : Orders k m ρ κ₁ κ₂ κ₃ κ₄) (hC : Rev k (pin .right 0 (m + 2) ρ)) :
    Rev k (pin .right 2 m ρ) := by
  have ho := flow_ordinary hk
  have lY := inner_legal hm hρ
  have lC := outer_legal hm hρ
  have lY' := N7_1K.legal_check lY
  have lC' := N7_1K.legal_check lC
  obtain ⟨m1, m2, m3, m4, old, new, -, a2, a3, a4⟩ := H
  obtain ⟨K, K0, K1, hK⟩ := rev_iff.1 hC
  refine rev_iff.2 ?_
  have i1 := prob_reverse hk.1 lC
  have i2 := prob_reverse hk.1 lY
  have i3 := prob_chordal hk.1 lC'
  have i4 := prob_chordal hk.1 lY'
  have i5 := prob_plain hk.1
  have mG := measurable_Fv k ρ
  have av2 : avoid k ≤ 2 := by unfold avoid; linarith [hk.2]
  have av0 : avoid k ≤ 0 := by unfold avoid; linarith [hk.2]
  set G := Fv k ρ
  set μC := reverseLaw (chordal k (pin .right 0 (m + 2) ρ))
  set μY := reverseLaw (chordal k (pin .right 2 m ρ))
  set νC := chordal k (pin .right 0 (m + 2) ρ).check
  set νY := chordal k (pin .right 2 m ρ).check
  set Z := Zv k m ρ
  have Z0 : Z ≠ 0 := Zv_ne_zero hk hm hρ
  have Z1 : Z ≠ ∞ := Zv_ne_top hk hm hρ h0
  -- the outer marginal of the weighted pair
  have hmean : ∀ᵐ x ∂νC, ∫⁻ y, G y ∂κ₃ x = Z * G x := by
    filter_upwards [a3, ae_fine ho lC' (flipMarks (pin .right 2 m ρ)),
      ae_fine ho lC' (flipMarks (flipMarks (pin .right 2 m ρ)))] with x h1 h2 h3
    have h4 := mean_beside ho hm hρ h2.changeEnds h3.changeEnds
    rw [changeEnds_invol] at h4
    rw [h1, h4, mul_comm]
  have hsnd : (νY.withDensity G ⊗ₘ κ₄).snd = (Z * K⁻¹) • μC := by
    have e1 : (νY.withDensity G ⊗ₘ κ₄).snd = ((νY.withDensity G ⊗ₘ κ₄).map Prod.swap).fst :=
      Measure.fst_map_swap.symm
    rw [e1, weighted_swap new mG, fst_weighted mG, withDensity_congr_ae hmean, hK, smul_smul,
      mul_assoc, ENNReal.inv_mul_cancel K0 K1, mul_one]
    exact withDensity_smul Z mG
  set M := Z * K⁻¹
  have M0 : M ≠ 0 := mul_ne_zero Z0 (ENNReal.inv_ne_zero.2 K1)
  have M1 : M ≠ ∞ := ENNReal.mul_ne_top Z1 (ENNReal.inv_ne_top.2 K0)
  have hmass : (νY.withDensity G) univ = M := by
    have h1 := congrArg (fun μ : Measure Curve => μ univ) hsnd
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] at h1
    rw [← h1, Measure.snd_apply MeasurableSet.univ, preimage_univ, Measure.compProd_apply_univ]
  have i6 : IsProbabilityMeasure (M⁻¹ • νY.withDensity G) := ⟨by
    rw [Measure.smul_apply, hmass, smul_eq_mul, ENNReal.inv_mul_cancel M0 M1]⟩
  have hac : M⁻¹ • νY.withDensity G ≪ νY :=
    Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have hacC : μC ≪ νC := by
    rw [hK]
    exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have s1 : (μY ⊗ₘ κ₂).snd = μC := by
    rw [← old, Measure.snd_map_swap, Measure.fst_compProd]
  have s2 : ((M⁻¹ • νY.withDensity G) ⊗ₘ κ₄).snd = μC := by
    rw [Measure.compProd_smul_left, Measure.snd, Measure.map_smul _ measurable_snd.aemeasurable]
    show M⁻¹ • (νY.withDensity G ⊗ₘ κ₄).snd = μC
    rw [hsnd, smul_smul, ENNReal.inv_mul_cancel M0 M1, one_smul]
  have fY : ∀ᵐ c ∂μY, Free c := ae_free_rev ho lY av2 fun r hr => cum_left _ _ _ hr
  have fY' : ∀ᵐ c ∂νY, Free c := ae_free ho lY' av2 fun r hr => check_right _ _ _ hr
  have fC' : ∀ᵐ c ∂νC, Free c := ae_free ho lC' av0 fun r hr => check_right _ _ _ hr
  have key : μY = M⁻¹ • νY.withDensity G := by
    refine cut_unique (Q := adjLaw k 0 0) (κ := κ₂) (κ' := κ₄) fY (hac.ae_le fY')
      (free_adj ho (by norm_num) le_rfl) ?_ (hac.ae_le ?_) (by rw [s1]; exact hacC.ae_le fC')
      (s1.trans s2.symm)
    · filter_upwards [a2, fY] with x h1 h2
      rw [h1]
      exact sample_free ho lC' (fun r hr => check_right _ _ _ hr) h2
    · filter_upwards [a4, fY'] with x h1 h2
      rw [h1]
      exact sample_free ho lC' (fun r hr => check_right _ _ _ hr) h2
  exact ⟨M⁻¹, ENNReal.inv_ne_zero.2 M1, ENNReal.inv_ne_top.2 M0, key⟩

/-- **The branch in the pocket of the outer curve reverses.** -/
theorem branch_rev (hk : flowing k) (hm : -2 < m) (hρ : -2 < m + ρ)
    (H : Orders k m ρ κ₁ κ₂ κ₃ κ₄) (hY : Rev k (pin .right 2 m ρ)) :
    Rev k (pin .right 0 m ρ) := by
  have ho := flow_ordinary hk
  have me := N17_2Rev.measurable_changeEnds
  have lY := inner_legal hm hρ
  have lC := outer_legal hm hρ
  have lY' := N7_1K.legal_check lY
  have lC' := N7_1K.legal_check lC
  obtain ⟨m1, m2, m3, m4, old, new, a1, a2, a3, a4⟩ := H
  obtain ⟨K, K0, K1, hK⟩ := rev_iff.1 hY
  refine rev_iff.2 ?_
  have i0 := prob_chordal hk.1 lC
  have i1 := prob_reverse hk.1 lC
  have i2 := prob_reverse hk.1 lY
  have i3 := prob_chordal hk.1 lC'
  have i4 := prob_chordal hk.1 lY'
  have mG := measurable_Fv k ρ
  have hacY : reverseLaw (chordal k (pin .right 2 m ρ)) ≪ chordal k (pin .right 2 m ρ).check := by
    rw [hK]
    exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have h24 : ∀ᵐ x ∂reverseLaw (chordal k (pin .right 2 m ρ)), κ₂ x = κ₄ x := by
    filter_upwards [a2, hacY.ae_le a4] with x h1 h2 using h1.trans h2.symm
  have e : reverseLaw (chordal k (pin .right 0 (m + 2) ρ)) ⊗ₘ κ₁ =
      K • (chordal k (pin .right 0 (m + 2) ρ).check ⊗ₘ κ₃).withDensity fun p => Fv k ρ p.2 := by
    rw [← swap_swap (_ ⊗ₘ κ₁), old, Measure.compProd_congr h24, hK, Measure.compProd_smul_left,
      Measure.map_smul _ measurable_swap.aemeasurable, weighted_swap new mG]
  obtain ⟨hac, hD⟩ := tilt_kernel mG (Fv_ne_zero k ρ) (Fv_ne_top k ρ) e
  have a3' : ∀ᵐ x ∂reverseLaw (chordal k (pin .right 0 (m + 2) ρ)),
      κ₃ x = sample k (pin .right 2 m ρ).check 0 .left x := hac.ae_le a3
  obtain ⟨c, ⟨h3, D, D0, D1, hc⟩, h1, f1, f2⟩ :=
    ((ae_of_ae_map me.aemeasurable (a3'.and hD)).and (a1.and
      ((ae_fine ho lC (pin .right 2 m ρ)).and
        (ae_fine ho lC (flipMarks (pin .right 2 m ρ)))))).exists
  obtain ⟨q, g1, g2, g3⟩ := pocket_read ho hm hρ f1 f2
  rw [h1, h3, withDensity_congr_ae g3] at hc
  have hbr := g2.1.mono_ac (withDensity_absolutelyContinuous
    (sample k (pin .right 2 m ρ).check 0 .left (changeEnds c))
    fun y => Fv k ρ (changeEnds c) * Fv k ρ (q.branch y))
  have h4 := map_density g2.1 (mG.const_mul (Fv k ρ (changeEnds c)))
  refine ⟨D * Fv k ρ (changeEnds c), mul_ne_zero D0 (Fv_ne_zero _ _ _),
    ENNReal.mul_ne_top D1 (Fv_ne_top _ _ _), ?_⟩
  rw [← g1, hc, Measure.map_smul _ hbr, h4, g2.2, mul_smul]
  congr 1
  exact withDensity_smul _ mG

end IGBlueprint.Lib.ExtYuShift
