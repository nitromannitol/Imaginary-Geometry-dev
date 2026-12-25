import QuantumZipper.Proofs.Zipper.FieldLawler3Refl
import MoT.S05M6E
import MoT.S03A2
import MoT.S03A2M
import MoT.S03A4
import MoT.S03S2H
import MoT.SrfGroup

/-!
# Piece 8k4, part A: the ambient field is good for the area, for all additive constants at once

* `free_of_given`: a field which is free given `𝒟` plus a deterministic mean `m` is free after subtraction of `m`.
* `good_given`: its restriction to a window on which `m` is continuous is good for the area (`Sk03.AreaGood`), with every constant.
* `area_image`: the total area of the field in a chart is the area of the image of the chart (3.A4).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S08K4

open MoT.Anc Anc6

variable {Ω : Type} {𝒟 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {U W V : Window} {γ : ℝ}

/-- The field without its deterministic mean is free, without any information. -/
theorem free_of_given {K : ℂ → ℂ → ℝ} {m : ℂ → ℝ} {h : Ω → Fld U} (hh : FreeGiven 𝒟 P U K (fun _ => m) h)
    (hm : LocallyIntegrableOn m (points U)) : S03F1.IsFree U K P fun ω => h ω - regular U m := by
  have hP := hh.prob
  have hme : AEMeasurable h P := by simpa using hh.meas
  have hφm : ∀ φ : Test U, AEMeasurable (fun ω => h ω φ) P := fun φ =>
    (LQGMetric.measurable_distOn_apply φ).comp_aemeasurable hme
  have hν : IsProbabilityMeasure (P.map h) := (Measure.isProbabilityMeasure_map_iff hme).2 hP
  have hc : ∀ φ : Test U, Measurable fun y : Fld U => cis (y φ) := fun φ =>
    S03F1.continuous_cis.measurable.comp (LQGMetric.measurable_distOn_apply φ)
  have F := S05M6.free_iff (ν := P.map h) (K := K) hm fun φ hφ => by
    rw [integral_map hme (hc φ).aestronglyMeasurable]
    have h1 := hh.char φ hφ
    simp only [indicator_univ] at h1
    rw [← integral_condExp hh.le (f := fun ω => cis (h ω φ)),
      integral_congr_ae (h1.mono fun ω hω => hω (mem_univ ω))]
    simp
  have ms : Measurable fun y : Fld U => y - regular U m := Lib.N2_3R.measurable_fld_iff.2 fun φ =>
    (LQGMetric.measurable_distOn_apply φ).sub_const (regular U m φ)
  refine ⟨hP, ms.comp_aemeasurable hme, fun φ hφ => ?_⟩
  exact (integral_map hme ((hc φ).comp ms).aestronglyMeasurable).symm.trans (F.char φ hφ)

/-- The restriction of `h + c` to the smaller window. -/
theorem rest_shift (hW : W ≤ U) (h : Fld U) (c : ℝ) :
    restrictField W (shift h c) = restrictField W h + regular W fun _ => c := by
  unfold shift
  rw [S03S2.rest_add hW, S03S2.rest_reg hW (S03S2.loc_cont continuousOn_const)]

/-- **The ambient field is good on `W` with every additive constant.** -/
theorem good_given (hγ : γ ∈ Ioo 0 2) {K : ℂ → ℂ → ℝ} (hM : S03F1.Flat U K) {m : ℂ → ℝ} {h : Ω → Fld U}
    (hh : FreeGiven 𝒟 P U K (fun _ => m) h) (hm : LocallyIntegrableOn m (points U)) (hW : W ≤ U)
    (hmW : ContinuousOn m (points W)) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, Sk03.AreaGood γ (restrictField W (shift (h ω) c)) := by
  have F := free_of_given hh hm
  have L : LocGFF W ((P.map fun ω => h ω - regular U m).map (restrictField W)) := S03S2.loc_rest hW (S03S2.loc_free hM F)
  have mR : Measurable (restrictField W : Fld U → Fld W) := Lib.N2_3R.measurable_restrictField hW
  have a1 := ae_of_ae_map F.meas (ae_of_ae_map mR.aemeasurable (S03A2.area_class hγ W _ L))
  have a2 := ae_of_ae_map F.meas (ae_of_ae_map mR.aemeasurable (S03A2M.class_test.1 W _ L))
  filter_upwards [a1, a2] with ω h1 h2 c
  have hu : ContinuousOn (fun z => m z + c) (points W) := hmW.add continuousOn_const
  have e : restrictField W (shift (h ω) c) =
      restrictField W (h ω - regular U m) + regular W fun z => m z + c := by
    rw [rest_shift hW, S03S2.reg_add (S03S2.loc_cont hmW) (S03S2.loc_cont continuousOn_const), ← add_assoc]
    congr 1
    rw [← S03S2.rest_reg hW hm, ← S03S2.rest_add hW, sub_add_cancel]
  rw [e]
  have G := h1.self
  exact (S03A2M.area_add hγ ⟨G.lim, G.bands, h2⟩ hu).1

/-- A field on `U` is its own restriction. -/
theorem rest_self (h : Fld U) : restrictField U h = h := by
  rw [← S03S2.chg_incl 1 le_rfl h, chg_id]

/-- **The area in a chart is the area of the image.** The chart maps into the window `W`, on which the field is good. -/
theorem area_image (hγ : γ ∈ Ioo 0 2) (hW : W ≤ U) {h : Fld U} (H : Sk03.AreaGood γ (restrictField W h)) {F : ℂ → ℂ}
    (hF : Conf F V W) : qArea γ (chg γ V F h) univ = qArea γ (restrictField W h) (F '' points V) := by
  rw [← S03S2.chg_rest γ hF hW h]
  obtain ⟨g1, g2⟩ := S03A4.area_chart hγ H hF
  rw [← g2 _ Subset.rfl V.isOpen.measurableSet]
  refine le_antisymm ?_ (measure_mono (subset_univ _))
  rw [← union_compl_self (points V)]
  refine (measure_union_le _ _).trans ?_
  rw [g1.lim.1, add_zero]

/-- The image of a chart is open. -/
theorem image_open {F : ℂ → ℂ} (hF : Conf F V W) : IsOpen (F '' points V) :=
  QuantumZipper.CA.isOpen_image_of_injOn' V.isOpen hF.diff hF.inj

end MoT.S08K4
