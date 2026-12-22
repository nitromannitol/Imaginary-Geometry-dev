import Mathlib

/-!
# Node 6.5: densities of two pair laws with related conditional laws

`P` and `Q` are laws of pairs whose conditional laws in both orders come from the same kernels
`K, H`, those of `Q` after a tilt by `L y` resp. `R x`. Dividing `Q` by `R x * L y` gives a measure
`ν` with the plain kernels in both orders, so the density of `P` against `P + ν` is a function of
`x` alone and of `y` alone (`density_core`). If this function is constant then `Q` is a multiple of
`P` tilted by `R x * L y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_5Fin

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem swap_withDensity {μ : Measure (X × Y)} {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map Prod.swap = (μ.map Prod.swap).withDensity (f ∘ Prod.swap) := by
  ext s hs
  rw [Measure.map_apply measurable_swap hs, withDensity_apply _ (measurable_swap hs),
    withDensity_apply _ hs, setLIntegral_map hs (hf.comp measurable_swap) measurable_swap]
  rfl

theorem swap_swap (μ : Measure (X × Y)) : (μ.map Prod.swap).map Prod.swap = μ := by
  rw [Measure.map_map measurable_swap measurable_swap]
  simp

theorem weight_equiv {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {f : Z → ℝ≥0∞}
    (hf : Measurable f) (h0 : ∀ z, f z ≠ 0) : μ ≪ μ.withDensity f :=
  withDensity_absolutelyContinuous' hf.aemeasurable (Eventually.of_forall h0)

variable {PX QX : Measure X} {PY QY : Measure Y} [IsProbabilityMeasure PX] [IsProbabilityMeasure QX]
  [IsProbabilityMeasure PY] [IsProbabilityMeasure QY] {P Q : Measure (X × Y)}

/-- **The density depends on either coordinate alone.** -/
theorem density_core (K : Kernel X Y) (H : Kernel Y X) [IsMarkovKernel K] [IsMarkovKernel H]
    {L r : Y → ℝ≥0∞} {R l : X → ℝ≥0∞} (hL : Measurable L) (hr : Measurable r) (hR : Measurable R)
    (hl : Measurable l) (L0 : ∀ y, L y ≠ 0) (L1 : ∀ y, L y ≠ ∞) (R0 : ∀ x, R x ≠ 0)
    (R1 : ∀ x, R x ≠ ∞) (r1 : ∀ y, r y ≠ ∞) (l0 : ∀ x, l x ≠ 0)
    (l1 : ∀ x, l x ≠ ∞) (hP : P = PX ⊗ₘ K) (hP' : P.map Prod.swap = PY ⊗ₘ H)
    (hQ : Q = (QX ⊗ₘ K).withDensity fun p => L p.2 * l p.1)
    (hQ' : Q.map Prod.swap = (QY ⊗ₘ H).withDensity fun p => R p.2 * r p.1) :
    ∃ (g : X → ℝ) (h : Y → ℝ), Measurable g ∧ Measurable h ∧
      (∀ᵐ p ∂(P + Q), g p.1 = h p.2) ∧
      ∀ c, (∀ᵐ x ∂(PX + QX), g x = c) → ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧
        QX = C • PX.withDensity fun x => R x * (l x)⁻¹ := by
  set ν := Q.withDensity fun p => (L p.2)⁻¹ * (R p.1)⁻¹ with hν
  set α := QX.withDensity fun x => l x * (R x)⁻¹ with hα
  set β := QY.withDensity fun y => r y * (L y)⁻¹ with hβ
  have mα : Measurable fun x => l x * (R x)⁻¹ := hl.mul hR.inv
  have mβ : Measurable fun y => r y * (L y)⁻¹ := hr.mul hL.inv
  have ftα : ∀ x, l x * (R x)⁻¹ ≠ ∞ := fun x => ENNReal.mul_ne_top (l1 x) (ENNReal.inv_ne_top.2 (R0 x))
  have ftβ : ∀ y, r y * (L y)⁻¹ ≠ ∞ := fun y => ENNReal.mul_ne_top (r1 y) (ENNReal.inv_ne_top.2 (L0 y))
  have fzα : ∀ x, l x * (R x)⁻¹ ≠ 0 := fun x => mul_ne_zero (l0 x) (ENNReal.inv_ne_zero.2 (R1 x))
  have sα : SigmaFinite α := SigmaFinite.withDensity_of_ne_top' ftα
  have sβ : SigmaFinite β := SigmaFinite.withDensity_of_ne_top' ftβ
  have mν : Measurable fun p : X × Y => (L p.2)⁻¹ * (R p.1)⁻¹ :=
    (hL.comp measurable_snd).inv.mul (hR.comp measurable_fst).inv
  have mQ : Measurable fun p : X × Y => L p.2 * l p.1 :=
    (hL.comp measurable_snd).mul (hl.comp measurable_fst)
  have mQ' : Measurable fun p : Y × X => R p.2 * r p.1 :=
    (hR.comp measurable_snd).mul (hr.comp measurable_fst)
  have e1 : ν = α ⊗ₘ K := by
    rw [hν, hQ, ← withDensity_mul _ mQ mν, hα, Measure.withDensity_compProd mα]
    congr 1
    funext p
    simp only [Pi.mul_apply]
    rw [mul_mul_mul_comm, ENNReal.mul_inv_cancel (L0 _) (L1 _), one_mul]
  have e2 : ν.map Prod.swap = β ⊗ₘ H := by
    rw [hν, swap_withDensity mν, hQ', ← withDensity_mul _ mQ' (mν.comp measurable_swap), hβ,
      Measure.withDensity_compProd mβ]
    congr 1
    funext p
    simp only [Pi.mul_apply, Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
    rw [mul_comm (L p.1)⁻¹, mul_mul_mul_comm, ENNReal.mul_inv_cancel (R0 _) (R1 _), one_mul]
  have pP : IsProbabilityMeasure P := by rw [hP]; infer_instance
  have fQ : SigmaFinite Q := by
    rw [hQ]
    exact SigmaFinite.withDensity_of_ne_top' fun p => ENNReal.mul_ne_top (L1 _) (l1 _)
  have sν : SigmaFinite ν := SigmaFinite.withDensity_of_ne_top' fun p =>
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (L0 _)) (ENNReal.inv_ne_top.2 (R0 _))
  set G := PX.rnDeriv (PX + α) with hG
  set F := PY.rnDeriv (PY + β) with hF
  have mG : Measurable G := Measure.measurable_rnDeriv _ _
  have mF : Measurable F := Measure.measurable_rnDeriv _ _
  have hGe : (PX + α).withDensity G = PX :=
    Measure.withDensity_rnDeriv_eq _ _ (Measure.AbsolutelyContinuous.rfl.add_right α)
  have hFe : (PY + β).withDensity F = PY :=
    Measure.withDensity_rnDeriv_eq _ _ (Measure.AbsolutelyContinuous.rfl.add_right β)
  have d1 : P = (P + ν).withDensity (fun p => G p.1) := by
    have : P + ν = (PX + α) ⊗ₘ K := by rw [hP, e1, Measure.compProd_add_left]
    rw [this, ← Measure.withDensity_compProd mG, hGe, hP]
  have d2 : P = (P + ν).withDensity (fun p => F p.2) := by
    have h1 : (P + ν).map Prod.swap = (PY + β) ⊗ₘ H := by
      rw [Measure.map_add _ _ measurable_swap, hP', e2, Measure.compProd_add_left]
    have h2 : P.map Prod.swap = ((P + ν).withDensity fun p => F p.2).map Prod.swap := by
      have h3 := swap_withDensity (μ := P + ν) (f := fun p : X × Y => F p.2) (mF.comp measurable_snd)
      rw [h3, h1, hP']
      have : (fun p : X × Y => F p.2) ∘ Prod.swap = fun p : Y × X => F p.1 := rfl
      rw [this, ← Measure.withDensity_compProd mF, hFe]
    have h4 := congrArg (Measure.map Prod.swap) h2
    rwa [swap_swap, swap_swap] at h4
  have d3 : (fun p : X × Y => G p.1) =ᵐ[P + ν] fun p => F p.2 :=
    (withDensity_eq_iff_of_sigmaFinite (mG.comp measurable_fst).aemeasurable
      (mF.comp measurable_snd).aemeasurable).1 (d1.symm.trans d2)
  have hQν : Q ≪ ν := weight_equiv mν fun p =>
    mul_ne_zero (ENNReal.inv_ne_zero.2 (L1 _)) (ENNReal.inv_ne_zero.2 (R1 _))
  refine ⟨fun x => (G x).toReal, fun y => (F y).toReal, mG.ennreal_toReal, mF.ennreal_toReal, ?_, ?_⟩
  · have : P + Q ≪ P + ν := Measure.AbsolutelyContinuous.add Measure.AbsolutelyContinuous.rfl hQν
    have h5 : ∀ᵐ p ∂(P + Q), G p.1 = F p.2 := this.ae_le d3
    exact h5.mono fun p hp => congrArg ENNReal.toReal hp
  · intro c hc
    have hαQ : α ≪ QX := withDensity_absolutelyContinuous _ _
    have ac : PX + α ≪ PX + QX := Measure.AbsolutelyContinuous.add Measure.AbsolutelyContinuous.rfl hαQ
    have hc' : G =ᵐ[PX + α] fun _ => ENNReal.ofReal c := by
      filter_upwards [ac.ae_le hc, Measure.rnDeriv_lt_top PX (PX + α)] with x h1 h2
      rw [← h1, ENNReal.ofReal_toReal h2.ne]
    set d := ENNReal.ofReal c
    have hd1 : d ≠ ∞ := ENNReal.ofReal_ne_top
    have h1 : PX = d • (PX + α) := by
      conv_lhs => rw [← hGe]
      rw [withDensity_congr_ae hc', withDensity_const]
    have hd0 : d ≠ 0 := fun h => by
      rw [h, zero_smul] at h1
      exact IsProbabilityMeasure.ne_zero PX h1
    have hu : (1 : ℝ≥0∞) = d + d * α univ := by
      have := congrArg (fun μ : Measure X => μ univ) h1
      simpa [mul_add] using this
    have hα0 : α univ ≠ 0 := fun h => by
      have h2 : α = 0 := Measure.measure_univ_eq_zero.1 h
      have h3 : QX ≪ α := weight_equiv mα fzα
      rw [h2] at h3
      exact IsProbabilityMeasure.ne_zero QX (Measure.absolutelyContinuous_zero_iff.1 h3)
    have hd2 : d < 1 := by
      rw [hu]
      exact ENNReal.lt_add_right hd1 (mul_ne_zero hd0 hα0)
    set C := (1 - d) * d⁻¹ with hC
    have hC0 : C ≠ 0 := mul_ne_zero (tsub_pos_of_lt hd2).ne' (ENNReal.inv_ne_zero.2 hd1)
    have hC1 : C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top)
      (ENNReal.inv_ne_top.2 hd0)
    have h2 : α = C • PX := by
      ext s hs
      have h3 : PX s = d * PX s + d * α s := by
        have := congrArg (fun μ : Measure X => μ s) h1
        simpa [mul_add] using this
      have hf : d * PX s ≠ ∞ := ENNReal.mul_ne_top hd1 (measure_ne_top _ _)
      have h4 : d * α s = (1 - d) * PX s := by
        rw [ENNReal.sub_mul fun _ _ => measure_ne_top _ _, one_mul]
        exact ENNReal.eq_sub_of_add_eq hf (by rw [add_comm]; exact h3.symm)
      rw [Measure.smul_apply, smul_eq_mul, hC, mul_comm (1 - d), mul_assoc, ← h4, ← mul_assoc,
        ENNReal.inv_mul_cancel hd0 hd1, one_mul]
    refine ⟨C, hC0, hC1, ?_⟩
    have m3 : Measurable fun x => R x * (l x)⁻¹ := hR.mul hl.inv
    have h5 : QX = α.withDensity fun x => R x * (l x)⁻¹ := by
      rw [hα, ← withDensity_mul _ mα m3]
      conv_lhs => rw [← withDensity_one (μ := QX)]
      congr 1
      funext x
      simp only [Pi.mul_apply, Pi.one_apply]
      have e3 : l x * (R x)⁻¹ * (R x * (l x)⁻¹) = l x * (l x)⁻¹ * (R x * (R x)⁻¹) := by ring
      rw [e3, ENNReal.mul_inv_cancel (l0 x) (l1 x), ENNReal.mul_inv_cancel (R0 x) (R1 x), one_mul]
    rw [h5, h2, withDensity_smul_measure]

end IGBlueprint.Lib.N6_5Fin
