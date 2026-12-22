import IGBlueprint.S24Window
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

import IGBlueprint.Lib.N24_2_Run
import IGBlueprint.Lib.N24_2_SmallOpening
import IGBlueprint.Lib.N24_2_Stay
import IGBlueprint.Lib.N24_2_Match

/-! # 24.2: one reference graph for two laws -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

theorem ae_clean {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.legal) :
    ∀ᵐ r ∂radial q μ a, clean q μ a r := by
  obtain ⟨P, hP, F, X, hX, hXc, hL⟩ :=
    exists_radialCode_experiment (μ := μ) hq ha.1 (N24_1.not_killed_of_legal ha)
  letI : IsProbabilityMeasure P := hP
  have hs : ∀ᵐ r ∂radial q μ a, ∃ B, r.solves q μ a B := by
    rw [← hL]
    apply ae_radial_of_experiment hX.2.1 hXc
    filter_upwards [hX.2.2.2.2] with ω hω
    exact ⟨_, hω⟩
  filter_upwards [N24_1.ae_radial_solves_all (μ := μ) hq ha,
    N24_1.ae_life_eq_top_of_legal (μ := μ) hq ha, hs] with r h1 h2 h3
  exact ⟨h1.1, h2, h1.2.2.2.1, h3⟩

theorem one_window {q b C : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal)
    {J K : Measure DiskPair} (hJ : DiskSurvival q b C a J) (hK : DiskSurvival q b C a K) :
    ∃ E F : Set DiskPair, (∀ᵐ x ∂J, x ∈ E) ∧ (∀ᵐ y ∂K, y ∈ F) ∧
      ∀ x ∈ E, ∀ y ∈ F, x.2 = y.2 → ∀ t, slow x.1.W 0 t → EqOn x.1.W y.1.W (Iic t) := by
  obtain ⟨o, hoa, ho, hR, -, hz, hd⟩ := small_opening ha
  subst hoa
  have hz0 : 0 < o.z.im := by linarith [ho.2.1, ho.2.2.1]
  obtain ⟨-, G, hG, hGJ, hGr⟩ := ((n24_1.2 q b C o hq ho).2 J hJ).2
  have hGK := ((n24_1.2 q b C o hq ho).2 K hK).2.1.1.ae_le hGr
  have hsub : hCap (2 * o.R) ≤ hWin := fun z hz' => (PlaneTurn.mem_of_points_hCap hz').1
  have hloc : Measurable (o.localField q b C) := by
    have heq : o.localField q b C = fun k =>
        restrictField (hCap (2 * o.R)) (N24_1.tiltedField o q b C hz0 (default, k)) :=
      funext fun k => (N24_1.restrictField_tiltedField_eq_localField hq ho (default, k)).symm
    rw [heq]
    exact (N25_2.measurable_restrictField hsub).comp
      ((N24_1.measurable_tiltedField o q b C hz0).comp (measurable_const.prodMk measurable_id))
  have hcut : ∀ (M : Measure DiskPair), DiskSurvival q b C o.a M →
      (∀ᵐ p ∂M.map (fun x => (o.cut x.1, o.localField q b C x.2)), G p.2 = p.1) →
      ∀ᵐ x ∂M, clean q (b/Real.sqrt q) o.a x.1 ∧ G (o.localField q b C x.2) = o.cut x.1 := by
    intro M hM hGM
    have hcl : ∀ᵐ x ∂M, clean q (b/Real.sqrt q) o.a x.1 := by
      have h := ae_clean (μ := b/Real.sqrt q) hq ha
      rw [← hM.2.1.1] at h
      exact ae_of_ae_map measurable_fst.aemeasurable h
    have hce : (fun x : DiskPair => (o.cut x.1, o.localField q b C x.2)) =ᵐ[M]
        fun x => (N24_1.cutM o x.1, o.localField q b C x.2) := by
      filter_upwards [hcl] with x hx
      obtain ⟨hv, hl, h0, B, hs⟩ := hx
      rw [N24_1.cutM_eq ho.2.1 ho.2.2.1 hv hl hs.1.1 h0]
    rw [Measure.map_congr hce] at hGM
    have hm : Measurable fun x : DiskPair => (N24_1.cutM o x.1, o.localField q b C x.2) :=
      ((N24_1.measurable_cutM o).comp measurable_fst).prodMk (hloc.comp measurable_snd)
    filter_upwards [hcl, ae_of_ae_map hm.aemeasurable hGM, hce] with x hx h1 h2
    exact ⟨hx, h1.trans (congrArg Prod.fst h2).symm⟩
  refine ⟨{x | clean q (b/Real.sqrt q) o.a x.1 ∧ G (o.localField q b C x.2) = o.cut x.1},
    {x | clean q (b/Real.sqrt q) o.a x.1 ∧ G (o.localField q b C x.2) = o.cut x.1},
    hcut J hJ hGJ, hcut K hK hGK, ?_⟩
  rintro x ⟨hx, hxG⟩ y ⟨hy, hyG⟩ hxy t ht
  have he : o.cut x.1 = o.cut y.1 := by rw [← hxG, ← hyG, hxy]
  exact (match_cut ho hx hy he).mono (Iic_subset_Iic.2 (stay ho hR hz hd hx ht).le)

end IGBlueprint.Lib.N24_2
