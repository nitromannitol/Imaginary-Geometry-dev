import IGBlueprint.S24WindowData
import IGBlueprint.Lib.N21_1PairCoincidence
import IGBlueprint.Lib.N21_1PairCode
import IGBlueprint.Lib.N21_1DiskCovariance
import IGBlueprint.Lib.N24_5J
import IGBlueprint.Lib.N23_1SmallCaps
import IGBlueprint.Lib.N23_1AccessAtCut
import IGBlueprint.Lib.N37_3Uniq
import IGBlueprint.Lib.N22_1FiberUniqueRead
import Mathlib.Analysis.Complex.Schwarz
import IGBlueprint.Lib.N21_1PairCodeAtom
import Mathlib.Probability.Kernel.CompProdEqIff

import IGBlueprint.Lib.N24_2_OneWindow
import IGBlueprint.Lib.N24_2_Tie
import IGBlueprint.Lib.N24_2_SlowTest

/-! # 24.2: read the next slow step at a deterministic restart -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

theorem step {q b C : ℝ} {a : CircleWord} (hq : 0 < q)
    {P Q : Measure Run} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {L : Measure (Run × Run)} [IsProbabilityMeasure L]
    (hP : L.map Prod.fst = P) (hQ : L.map Prod.snd = Q)
    (hfield : ∀ᵐ z ∂L, z.1.2 = z.2.2)
    (hclean : ∀ᵐ z ∂L, clean q (b/Real.sqrt q) a (decodeRadial z.1.1) ∧
      clean q (b/Real.sqrt q) a (decodeRadial z.2.1))
    {s : ℝ≥0} (he : P.map (hist s) = Q.map (hist s))
    (hJ : restartOK a q b C s P) (hK : restartOK a q b C s Q) (t : ℝ≥0) :
    ∀ᵐ z ∂L, hist s z.1 = hist s z.2 → slow (decodeRadial z.1.1).W s t →
      hist (s+t) z.1 = hist (s+t) z.2 := by
  let D : Set (Run × Run) := {z | z.1.2 = z.2.2 → hist s z.1 = hist s z.2 →
    slow (decodeRadial z.1.1).W s t → stopAngleCode (s+t) z.1.1.1 = stopAngleCode (s+t) z.2.1.1}
  have hhist : Measurable (hist s) := (measurable_stopRadialCode s).comp measurable_fst
  have hD : MeasurableSet D := by
    have h1 : MeasurableSet {z : Run × Run | z.1.2 = z.2.2} :=
      measurableSet_eq_fun (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd)
    have h2 : MeasurableSet {z : Run × Run | hist s z.1 = hist s z.2} :=
      measurableSet_eq_fun (hhist.comp measurable_fst) (hhist.comp measurable_snd)
    have h3 : MeasurableSet {z : Run × Run | slow (decodeRadial z.1.1).W s t} :=
      (slow_test s t).preimage measurable_fst
    have h4 : MeasurableSet {z : Run × Run |
        stopAngleCode (s+t) z.1.1.1 = stopAngleCode (s+t) z.2.1.1} :=
      measurableSet_eq_fun
        ((measurable_stopAngleCode (s+t)).comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))
        ((measurable_stopAngleCode (s+t)).comp (measurable_fst.comp (measurable_fst.comp measurable_snd)))
    exact h1.imp (h2.imp (h3.imp h4))
  have hK' : ∀ᵐ c ∂P.map (hist s), ((decodeRadial c).atCut a s).legal ∧
      Measurable (fresh a q b s c) ∧
      DiskSurvival q b C ((decodeRadial c).atCut a s)
        ((condDistrib id (hist s) Q c).map (fresh a q b s c)) := by
    rw [he]; exact hK
  have h : ∀ᵐ c ∂P.map (hist s), ∃ E F : Set Run,
      (∀ᵐ x ∂condDistrib id (hist s) P c, x ∈ E) ∧ (∀ᵐ y ∂condDistrib id (hist s) Q c, y ∈ F) ∧
      ∀ x ∈ E, ∀ y ∈ F, (x,y) ∈ D := by
    filter_upwards [hJ, hK'] with c h1 h2
    obtain ⟨hleg, hfm, hS⟩ := h1
    obtain ⟨-, -, hT⟩ := h2
    obtain ⟨E, F, hE, hF, hEF⟩ := one_window hq hleg hS hT
    refine ⟨fresh a q b s c ⁻¹' E, fresh a q b s c ⁻¹' F, ae_of_ae_map hfm.aemeasurable hE,
      ae_of_ae_map hfm.aemeasurable hF, ?_⟩
    intro x hx y hy hxy hh hsl
    have hf : (fresh a q b s c x).2 = (fresh a q b s c y).2 :=
      congrArg ((decodeRadial c).rechart (a.strength q) (chi q) b s) hxy
    have hsl' : slow (fresh a q b s c x).1.W 0 t := by
      refine ⟨hsl.1, fun u hu => ?_⟩
      show dist (cis ((decodeRadial x.1).W (s + (0+u)))) (cis ((decodeRadial x.1).W (s+0))) ≤ _
      rw [zero_add, add_zero]; exact hsl.2 u hu
    have hm := hEF _ hx _ hy hf t hsl'
    refine stopAngleCode_congr fun u hu => ?_
    rcases le_total u s with hus | hsu
    · exact driver_of_hist_eq hh u hus
    · have hu' : u - s ≤ t := tsub_le_iff_left.2 hu
      have h5 := hm (mem_Iic.2 hu')
      change (decodeRadial x.1).W (s + (u - s)) = (decodeRadial y.1).W (s + (u - s)) at h5
      rwa [add_tsub_cancel_of_le hsu] at h5
  filter_upwards [tied_kernel hP hQ hhist he D hD h, hfield, hclean] with z h1 h2 h3 heq hsl
  exact hist_eq_of_driver h3.1 h3.2 (driver_of_stopAngleCode_eq (h1 heq h2 heq hsl))

end IGBlueprint.Lib.N24_2
