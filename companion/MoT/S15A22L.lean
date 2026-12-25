import MoT.S15A22K
import MoT.S15A21

/-!
# 15.A22, part L: two measures on pairs

`ext_le`: two measures on `ℝ × Y` with the same finite mass over every Borel set of `ℝ`, one below the other on products `1_A(x) f(y)`, `f` bounded and
continuous, are equal. `kern`: the laws of the paths to `x` as a kernel. `n1`, `n2`: the two sides of 15.A22 as measures on pairs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical BoundedContinuousFunction

namespace MoT.S15A22

open MoT.Anc MoT.Anc8 MoT.S08A MoT.Sk15

attribute [-instance] IGBlueprint.curveTopology

variable {β k r C γ w R : ℝ} {ℓ : Stage → ℝ≥0 → ℝ≥0}

/-- Two finite measures with the same mass, one below the other on bounded continuous functions, are equal. -/
theorem ext_le1 {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y] [HasOuterApproxClosed Y] [BorelSpace Y] {l1 l2 : Measure Y} [IsFiniteMeasure l1]
    (hm : l1 univ = l2 univ) (hle : ∀ f : Y →ᵇ ℝ≥0, ∫⁻ y, f y ∂l1 ≤ ∫⁻ y, f y ∂l2) : l1 = l2 := by
  refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => le_antisymm (hle f) ?_
  set c : ℝ≥0 := nndist f 0 with hc
  have hfc : ∀ y, f y ≤ c := fun y => BoundedContinuousFunction.NNReal.upper_bound f y
  let f' : Y →ᵇ ℝ≥0 := BoundedContinuousFunction.const Y c - f
  have hf' : ∀ y, (f' y : ℝ≥0∞) + f y = c := fun y => by
    have : f' y = c - f y := rfl
    rw [this, ← ENNReal.coe_add, tsub_add_cancel_of_le (hfc y)]
  have hmf : Measurable fun y => (f y : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
  have hs : ∀ l : Measure Y, ∫⁻ y, f' y ∂l + ∫⁻ y, f y ∂l = c * l univ := fun l => by
    rw [← lintegral_add_right _ hmf, lintegral_congr hf', lintegral_const]
  have hfin : ∫⁻ y, f' y ∂l1 ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top l1 univ)) (le_self_add.trans (hs l1).le)
  refine (ENNReal.add_le_add_iff_left hfin).1 ?_
  calc ∫⁻ y, f' y ∂l1 + ∫⁻ y, f y ∂l2 ≤ ∫⁻ y, f' y ∂l2 + ∫⁻ y, f y ∂l2 := add_le_add_left (hle f') _
    _ = ∫⁻ y, f' y ∂l1 + ∫⁻ y, f y ∂l1 := by rw [hs, hs, hm]

theorem ext_le {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y] [HasOuterApproxClosed Y] [BorelSpace Y] {n1 n2 : Measure (ℝ × Y)} [IsFiniteMeasure n1]
    (hm : ∀ A : Set ℝ, MeasurableSet A → n1 (Prod.fst ⁻¹' A) = n2 (Prod.fst ⁻¹' A))
    (hle : ∀ A : Set ℝ, MeasurableSet A → ∀ f : Y →ᵇ ℝ≥0, ∫⁻ p, A.indicator 1 p.1 * f p.2 ∂n1 ≤ ∫⁻ p, A.indicator 1 p.1 * f p.2 ∂n2) : n1 = n2 := by
  refine Measure.ext_prod fun {A B} hA hB => ?_
  have hA' : MeasurableSet (Prod.fst ⁻¹' A : Set (ℝ × Y)) := measurable_fst hA
  have key : (n1.restrict (Prod.fst ⁻¹' A)).map Prod.snd = (n2.restrict (Prod.fst ⁻¹' A)).map Prod.snd := by
    have hi : ∀ (l : Measure (ℝ × Y)) (f : Y →ᵇ ℝ≥0), ∫⁻ y, f y ∂(l.restrict (Prod.fst ⁻¹' A)).map Prod.snd = ∫⁻ p, A.indicator 1 p.1 * f p.2 ∂l := fun l f => by
      rw [lintegral_map f.continuous.measurable.coe_nnreal_ennreal measurable_snd, ← lintegral_indicator hA']
      refine lintegral_congr fun p => ?_
      by_cases h : p.1 ∈ A
      · rw [indicator_of_mem (show p ∈ Prod.fst ⁻¹' A from h), indicator_of_mem h, Pi.one_apply, one_mul]
      · rw [indicator_of_notMem (show p ∉ Prod.fst ⁻¹' A from h), indicator_of_notMem h, zero_mul]
    refine ext_le1 ?_ fun f => ?_
    · rw [Measure.map_apply measurable_snd MeasurableSet.univ, Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ, Measure.restrict_apply_univ, hm A hA]
    · rw [hi, hi]; exact hle A hA f
  have h2 : ∀ l : Measure (ℝ × Y), l (A ×ˢ B) = (l.restrict (Prod.fst ⁻¹' A)).map Prod.snd B := fun l => by
    rw [Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB), inter_comm]; rfl
  rw [h2, h2, key]

/-- The laws of the paths to `x`, as a kernel. -/
theorem kern (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    ∃ κ : Kernel ℝ Curve, IsFiniteKernel κ ∧ ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), κ x = chordal (γ ^ 2) (pointWord w x) := by
  obtain ⟨h1, h2⟩ := S15A21.n15_A21 hγ hw hw'
  set K := h1.mk _ with hK
  have hKm : Measurable K := h1.measurable_mk
  have hS : MeasurableSet {x | K x univ = 1} := (Measure.measurable_coe MeasurableSet.univ).comp hKm (measurableSet_singleton 1)
  refine ⟨⟨fun x => if K x univ = 1 then K x else 0, Measurable.ite hS hKm measurable_const⟩, ⟨1, ENNReal.one_lt_top, fun x => ?_⟩, ?_⟩
  · show (if K x univ = 1 then K x else 0 : Measure Curve) univ ≤ 1
    split_ifs with h
    · exact h.le
    · simp
  · filter_upwards [h1.ae_eq_mk, h2] with x h3 h4
    change _ = K x at h3
    have h5 : K x univ = 1 := by rw [← h3]; exact h4.1.measure_univ
    exact (ite_eq_left h5).trans h3.symm

/-- The law of `(x_s, path up to T_s)` under `ds ⊗ P`. -/
def n1 (β : ℝ) (μ : Measure Stage) : Measure (ℝ × Curve) := (μ.prod Lev.leb).map fun p => (xi β p.1 p.2, seg p.1 (tau β p.1 p.2))

theorem int_n1 (β : ℝ) (μ : Measure Stage) [SFinite μ] {F : ℝ × Curve → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂n1 β μ = ∫⁻ a, ∫⁻ s, F (xi β a s, seg a (tau β a s)) ∂Lev.leb ∂μ := by
  have hm : Measurable fun p : Stage × ℝ≥0 => (xi β p.1 p.2, seg p.1 (tau β p.1 p.2)) := (measurable_xi β).prodMk (measurable_segTau β)
  rw [n1, lintegral_map hF hm]
  exact lintegral_prod _ (hF.comp hm).aemeasurable

/-- The weight `C x^{-p} dx` with the laws of the paths to `x`. -/
def n2 (γ w C : ℝ) (κ : Kernel ℝ Curve) : Measure (ℝ × Curve) := ((volume.restrict (Ioi 0)).withDensity (wt (γ ^ 2) (w - 2) C)) ⊗ₘ κ

theorem int_n2 {κ : Kernel ℝ Curve} [IsFiniteKernel κ] (hκ : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), κ x = chordal (γ ^ 2) (pointWord w x))
    {F : ℝ × Curve → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂n2 γ w C κ = ∫⁻ x in Ioi (0 : ℝ), wt (γ ^ 2) (w - 2) C x * ∫⁻ c, F (x, c) ∂chordal (γ ^ 2) (pointWord w x) := by
  rw [n2, Measure.lintegral_compProd hF, lintegral_withDensity_eq_lintegral_mul _ (measurable_wt _ _ _) hF.lintegral_kernel_prod_right']
  refine lintegral_congr_ae (hκ.mono fun x hx => ?_)
  show wt (γ ^ 2) (w - 2) C x * ∫⁻ c, F (x, c) ∂κ x = _
  rw [hx]

end MoT.S15A22
