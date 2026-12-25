import MoT.S15A22L

/-!
# 15.A22, part M: the conclusion

`n1_eq_n2`: the two sides of 15.A22 are the same measure on pairs. `main`: 15.A22 for a clock with the properties of 15.A1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical BoundedContinuousFunction

namespace MoT.S15A22

open MoT.Anc MoT.Anc8 MoT.S08A MoT.Sk15

attribute [-instance] IGBlueprint.curveTopology

variable {β C γ w R : ℝ} {ℓ : Stage → ℝ≥0 → ℝ≥0} {κ : Kernel ℝ Curve}

theorem ind_inter (A B : Set ℝ) (x : ℝ) : (B.indicator 1 x : ℝ≥0∞) * A.indicator 1 x = (A ∩ B).indicator 1 x := by
  by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ B <;> simp [h1, h2]

/-- An integral over the pairs with `x ∈ B`. -/
theorem int_restrict {Y : Type*} [MeasurableSpace Y] (l : Measure (ℝ × Y)) {B : Set ℝ} (hB : MeasurableSet B) (A : Set ℝ) (f : Y → ℝ≥0∞) :
    ∫⁻ p, A.indicator 1 p.1 * f p.2 ∂l.restrict (Prod.fst ⁻¹' B) = ∫⁻ p, (A ∩ B).indicator 1 p.1 * f p.2 ∂l := by
  rw [← lintegral_indicator (measurable_fst hB)]
  refine lintegral_congr fun p => ?_
  rw [← ind_inter, mul_assoc]
  by_cases h : p.1 ∈ B
  · rw [indicator_of_mem (show p ∈ Prod.fst ⁻¹' B from h), indicator_of_mem h, Pi.one_apply, one_mul]
  · rw [indicator_of_notMem (show p ∉ Prod.fst ⁻¹' B from h), indicator_of_notMem h, zero_mul]

theorem mass_fst {Y : Type*} [MeasurableSpace Y] (l : Measure (ℝ × Y)) {A : Set ℝ} (hA : MeasurableSet A) :
    l (Prod.fst ⁻¹' A) = ∫⁻ p, A.indicator 1 p.1 ∂l := by
  rw [← lintegral_indicator_one (measurable_fst hA)]; rfl

theorem measurable_ind {A : Set ℝ} (hA : MeasurableSet A) : Measurable (A.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hA

/-- The two measures have the same mass over every Borel set of `x`. -/
theorem mass_n1 (hγ : γ ∈ Ioo 0 2) (hC : 0 ≤ C) (hO : Occ (γ ^ 2) (w - 2) C ℓ (stageLaw (γ ^ 2) (fw (w - 2))))
    (hae : ∀ᵐ a ∂stageLaw (γ ^ 2) (fw (w - 2)), Gd β ℓ a) (h0 : ∀ᵐ a ∂stageLaw (γ ^ 2) (fw (w - 2)), cX ℓ a 0 = 0) {A : Set ℝ} (hA : MeasurableSet A) :
    n1 β (stageLaw (γ ^ 2) (fw (w - 2))) (Prod.fst ⁻¹' A) = ∫⁻ x in Ioi (0 : ℝ), A.indicator 1 x * wt (γ ^ 2) (w - 2) C x := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have := Lib.StageLaw.isProbabilityMeasure_stageLaw hk (fw_ordered (w - 2))
  rw [mass_fst _ hA, int_n1 β _ (F := fun p => A.indicator 1 p.1) ((measurable_ind hA).comp measurable_fst)]
  exact total hk hC hO hae h0 (measurable_ind hA)

theorem mass_n2 (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) [IsFiniteKernel κ]
    (hκ : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), κ x = chordal (γ ^ 2) (pointWord w x)) {A : Set ℝ} (hA : MeasurableSet A) :
    n2 γ w C κ (Prod.fst ⁻¹' A) = ∫⁻ x in Ioi (0 : ℝ), A.indicator 1 x * wt (γ ^ 2) (w - 2) C x := by
  rw [mass_fst _ hA, int_n2 hκ (F := fun p => A.indicator 1 p.1) ((measurable_ind hA).comp measurable_fst)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have := (S15A21.point_facts hγ hw hw' hx).1
  show _ * ∫⁻ _, A.indicator 1 x ∂_ = _
  rw [lintegral_const, measure_univ, mul_one, mul_comm]

theorem mass_fin (hγ : γ ∈ Ioo 0 2) (hw' : w < γ ^ 2 / 2) (hR : 0 < R) :
    ∫⁻ x in Ioi (0 : ℝ), (Iio R).indicator 1 x * wt (γ ^ 2) (w - 2) C x ≠ ⊤ := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have hp : -1 < -(4 / γ ^ 2) - 2 * (w - 2) / γ ^ 2 := by
    rw [show -(4 / γ ^ 2) - 2 * (w - 2) / γ ^ 2 = -(2 * w / γ ^ 2) by field_simp; ring, neg_lt_neg_iff, div_lt_one hk]; linarith
  refine ne_top_of_le_ne_top (wt_fin (C := C) hp hR) ?_
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_mono fun x => ?_
  by_cases h1 : x ∈ Ioi (0 : ℝ)
  · by_cases h2 : x ∈ Iio R
    · rw [indicator_of_mem h1, indicator_of_mem h2, Pi.one_apply, one_mul, indicator_of_mem (show x ∈ Ioo 0 R from ⟨h1, h2⟩)]
    · rw [indicator_of_mem h1, indicator_of_notMem h2, zero_mul]; exact zero_le
  · rw [indicator_of_notMem h1]; exact zero_le

/-- The bound for products, below `R`. -/
theorem prod_le (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hC : 0 ≤ C) (hO : Occ (γ ^ 2) (w - 2) C ℓ (stageLaw (γ ^ 2) (fw (w - 2))))
    (hae : ∀ᵐ a ∂stageLaw (γ ^ 2) (fw (w - 2)), Gd β ℓ a)
    (hcn : ∀ᵐ a ∂stageLaw (γ ^ 2) (fw (w - 2)), {v | Lev.invL (ℓ a) v ≠ Lev.invR (ℓ a) v}.Countable) [IsFiniteKernel κ]
    (hκ : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), κ x = chordal (γ ^ 2) (pointWord w x)) (hR : 0 < R) {A : Set ℝ} (hA : MeasurableSet A) (hAR : A ⊆ Iio R)
    (f : Curve →ᵇ ℝ≥0) :
    ∫⁻ p, A.indicator 1 p.1 * f p.2 ∂n1 β (stageLaw (γ ^ 2) (fw (w - 2))) ≤ ∫⁻ p, A.indicator 1 p.1 * f p.2 ∂n2 γ w C κ := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have := Lib.StageLaw.isProbabilityMeasure_stageLaw hk (fw_ordered (w - 2))
  have hg : Continuous fun y => (f y : ℝ≥0∞) := ENNReal.continuous_coe.comp f.continuous
  have hgm : Measurable fun y => (f y : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
  have hF : Measurable fun p : ℝ × Curve => (A.indicator 1 p.1 : ℝ≥0∞) * f p.2 := ((measurable_ind hA).comp measurable_fst).mul (hgm.comp measurable_snd)
  have hc : ∀ y, (f y : ℝ≥0∞) ≤ (nndist f 0 : ℝ≥0) := fun y => ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f y)
  rw [int_n1 β _ hF, int_n2 hκ hF]
  have h1 := lower hk (by linarith) hC hO hae hcn inferInstance hg hgm hA
  have h2 := upper (C := C) hγ hw hw' hR (measurableSet_Ioi.inter hA) (fun x hx => ⟨hx.1, hAR hx.2⟩) hg hgm hc ENNReal.coe_ne_top
  refine h1.trans ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans (h2.trans ?_))
  rw [inter_comm, ← Measure.restrict_restrict hA, ← lintegral_indicator hA]
  refine lintegral_mono fun x => ?_
  by_cases h : x ∈ A
  · rw [indicator_of_mem h]
    simp only [indicator_of_mem h, Pi.one_apply, one_mul]; exact le_rfl
  · rw [indicator_of_notMem h]; exact zero_le

/-- **The two sides of 15.A22 are the same measure.** -/
theorem n1_eq_n2 (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hC : 0 ≤ C) (hO : Occ (γ ^ 2) (w - 2) C ℓ (stageLaw (γ ^ 2) (fw (w - 2))))
    (hae : ∀ᵐ a ∂stageLaw (γ ^ 2) (fw (w - 2)), Gd β ℓ a) (h0 : ∀ᵐ a ∂stageLaw (γ ^ 2) (fw (w - 2)), cX ℓ a 0 = 0)
    (hcn : ∀ᵐ a ∂stageLaw (γ ^ 2) (fw (w - 2)), {v | Lev.invL (ℓ a) v ≠ Lev.invR (ℓ a) v}.Countable) [IsFiniteKernel κ]
    (hκ : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), κ x = chordal (γ ^ 2) (pointWord w x)) :
    n1 β (stageLaw (γ ^ 2) (fw (w - 2))) = n2 γ w C κ := by
  have hU : ⋃ n : ℕ, (Prod.fst ⁻¹' Iio ((n : ℝ) + 1) : Set (ℝ × Curve)) = univ := by
    refine eq_univ_of_forall fun p => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_gt p.1
    exact ⟨n, show p.1 < (n : ℝ) + 1 by linarith⟩
  refine (Measure.ext_iff_of_iUnion_eq_univ hU).2 fun n => ?_
  have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hB : MeasurableSet (Iio ((n : ℝ) + 1)) := measurableSet_Iio
  have hfin : IsFiniteMeasure ((n1 β (stageLaw (γ ^ 2) (fw (w - 2)))).restrict (Prod.fst ⁻¹' Iio ((n : ℝ) + 1))) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, mass_n1 hγ hC hO hae h0 hB]
    exact (mass_fin hγ hw' hR).lt_top
  refine ext_le (fun A hA => ?_) fun A hA f => ?_
  · rw [Measure.restrict_apply (measurable_fst hA), Measure.restrict_apply (measurable_fst hA), ← preimage_inter,
      mass_n1 hγ hC hO hae h0 (hA.inter hB), mass_n2 hγ hw hw' hκ (hA.inter hB)]
  · rw [int_restrict _ hB A fun y => (f y : ℝ≥0∞), int_restrict _ hB A fun y => (f y : ℝ≥0∞)]
    exact prod_le hγ hw hw' hC hO hae hcn hκ hR (hA.inter hB) inter_subset_right f

/-- **15.A22 for a clock with the properties of 15.A1.** `h1` and `hO` are the first and the third point of 15.A1 for the clock `ℓ`. -/
theorem main (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hC : 0 < C) (hℓ : ContactClock γ w ℓ)
    (h1 : ∀ᵐ a ∂fwdLaw γ w, cX ℓ a 0 = 0 ∧ StrictMono (cX ℓ a) ∧ {v | Lev.invL (ℓ a) v ≠ Lev.invR (ℓ a) v}.Countable)
    (hO : ∀ (v : ℝ≥0) (G : ℝ≥0 × Stage → ℝ≥0∞) (φ : ℝ → ℝ≥0∞), Measurable G → Measurable φ →
      ∫⁻ a, G (cT ℓ a v, stopStage a (cT ℓ a v)) * ∫⁻ s in Ioi v, φ (cX ℓ a s) ∂Lev.leb ∂fwdLaw γ w =
        ∫⁻ a, G (cT ℓ a v, stopStage a (cT ℓ a v)) * (∫⁻ x in Ioi (cX ℓ a v),
          φ x * ENNReal.ofReal (C * deriv (contactChart ℓ a v) x * contactChart ℓ a v x ^ (-(2 * w / γ ^ 2)))) ∂fwdLaw γ w)
    {F : ℝ × Curve → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ a, ∫⁻ s, F (cX ℓ a s, a.segment (cT ℓ a s)) ∂Lev.leb ∂fwdLaw γ w =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (C * x ^ (-(2 * w / γ ^ 2))) * ∫⁻ c, F (x, c) ∂chordal (γ ^ 2) (pointWord w x) := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have h4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have := Lib.StageLaw.isProbabilityMeasure_stageLaw hk (fw_ordered (w - 2))
  have hae : ∀ᵐ a ∂stageLaw (γ ^ 2) (fw (w - 2)), Gd ((1 - 2 * w / γ ^ 2) / 2) ℓ a := by
    filter_upwards [ae_chord hk h4 hw, hℓ.clock] with a h2 h3 using ⟨h2, h3.1, h3.2⟩
  have hO' : Occ (γ ^ 2) (w - 2) C ℓ (stageLaw (γ ^ 2) (fw (w - 2))) := by
    unfold Occ; rw [sub_add_cancel]; exact hO
  obtain ⟨κ, hκf, hκ⟩ := kern hγ hw hw'
  have key := n1_eq_n2 hγ hw hw' hC.le hO' hae (h1.mono fun a h => h.1) (h1.mono fun a h => h.2.2) hκ
  have e1 : ∫⁻ a, ∫⁻ s, F (cX ℓ a s, a.segment (cT ℓ a s)) ∂Lev.leb ∂fwdLaw γ w =
      ∫⁻ p, F p ∂n1 ((1 - 2 * w / γ ^ 2) / 2) (stageLaw (γ ^ 2) (fw (w - 2))) := by
    rw [int_n1 _ _ hF]
    exact lintegral_congr_ae (hae.mono fun a h => lintegral_congr fun s => by rw [xi_eq h, seg_eq h])
  rw [e1, key, int_n2 hκ hF]
  exact lintegral_congr fun x => by rw [wt_eq hk hC.le]

end MoT.S15A22
