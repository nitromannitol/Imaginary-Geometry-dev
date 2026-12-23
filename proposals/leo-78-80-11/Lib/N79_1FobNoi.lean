import IGBlueprint.Lib.N79_1FobTxt
import IGBlueprint.Lib.N79_1FogGap
import IGBlueprint.Lib.N40_2RepNull

/-!
# Node 79.1, second line: the centred field of the disc

`noise`: the field of the disc minus the mean of the word of the gap is a free field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fob

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1F
open IGBlueprint.Lib.N29_1 (ExteriorRecord)

variable {p : PairParameters}

theorem cst_eq (p : PairParameters) : cst p = (ps p).C + p.d := by
  unfold cst Seed.C Seed.σ ps
  rw [lam_def]; ring

theorem fore_harm (v x : ℝ) : (fore p v x).harmonic p.q (cst p) = fun z => (CircleWord.reciprocal (v + x) v p.ρ).harmonic (ps p).q (ps p).C z + p.d := by
  funext z
  unfold fore
  rw [forceWord_harmonic]
  have h : p.right + p.left + 2 = p.ρ := by unfold PairParameters.ρ; ring
  rw [h, cst_eq]
  show (CircleWord.reciprocal (v + x) v p.ρ).harmonic p.q _ z = (CircleWord.reciprocal (v + x) v p.ρ).harmonic p.q _ z + _
  rw [harm_one, harm_one]; ring

theorem fore_cont (v x : ℝ) : ContinuousOn ((fore p v x).harmonic p.q (cst p)) D :=
  (N21_3.harmonicOnNhd_harmonic _ _ _).continuousOn

theorem fore_int (v x : ℝ) : LocallyIntegrableOn ((fore p v x).harmonic p.q (cst p)) (points dWin) := by
  have h : ContinuousOn ((fore p v x).harmonic p.q (cst p)) (points dWin) := by
    rw [N21_1Pair.points_diskWin]; exact fore_cont v x
  exact h.locallyIntegrableOn dWin.isOpen.measurableSet

/-- The mean of the word of the gap, as a field. -/
def fmean (p : PairParameters) (v x : ℝ) : DiskField := regular dWin ((fore p v x).harmonic p.q (cst p))

theorem measurable_fmean (v : ℝ) : Measurable (fmean p v) := by
  refine N25_2.measurable_fld_iff.2 fun ψ => ?_
  have hw : Measurable fun x : ℝ => CircleWord.reciprocal (v + x) v p.ρ := by
    refine measurable_comap_iff.2 ?_
    exact (measurable_const.add measurable_id).prodMk measurable_const
  have h1 : Measurable fun x : ℝ => regular dWin ((CircleWord.reciprocal (v + x) v p.ρ).harmonic (ps p).q (ps p).C) ψ :=
    (N25_2.measurable_eval ψ).comp ((N40_2Rep.measurable_harm (ps p)).comp hw)
  have h2 : ∀ x : ℝ, fmean p v x ψ = regular dWin ((CircleWord.reciprocal (v + x) v p.ρ).harmonic (ps p).q (ps p).C) ψ + ∫ z, p.d * ψ z := fun x => by
    have j1 : ContinuousOn ((CircleWord.reciprocal (v + x) v p.ρ).harmonic (ps p).q (ps p).C) (points dWin) := by
      rw [N21_1Pair.points_diskWin]; exact (N21_3.harmonicOnNhd_harmonic _ _ _).continuousOn
    have i1 := j1.locallyIntegrableOn (μ := volume) dWin.isOpen.measurableSet
    unfold fmean
    rw [N25_2.regular_apply (fore_int v x), N25_2.regular_apply i1, fore_harm,
      ← integral_add (N4_6FieldCompose.integrable_mul_test j1 ψ) (N4_6FieldCompose.integrable_mul_test (U := dWin) (a := fun _ => p.d) continuousOn_const ψ)]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  simp only [h2]
  exact h1.add_const _

/-- **The centred field of the disc is a free field.** -/
theorem noise (hp : p.good) {v : ℝ} {φ : Smp p → DiskField} (h : Starts p v φ) :
    GFF (wpField (ps p).r) (fun k => φ k - fmean p v (gap p k)) fun _ => 0 := by
  have i0 : IsProbabilityMeasure (wpField (ps p).r) := (Classical.epsilon_spec
    (N21_2.existsUnique_isWPField_seed (ps_good hp)).exists : IsWPField (wpField (ps p).r)).1
  obtain ⟨L, hG, hL⟩ := h.law
  obtain ⟨κ, hκ, hκL, hJ⟩ := N1_1.map_pair_eq_compProd hG
  set F : Smp p → ExteriorRecord := fun k => (one p k).record (ps p).ρ 1 with hF
  let x : ExteriorRecord → ℝ := fun z => z.2.2.w - RMk.headV z.2.2
  have hx : Measurable x := (RMk.measurable_cw.comp measurable_snd.snd).sub (RMk.measurable_headV.comp measurable_snd.snd)
  have hxg : ∀ k, x (F k) = gap p k := fun k => by
    show (one p k).w 1 - ((one p k).w 1 - (one p k).X 1) = _
    rw [sub_sub_cancel]; rfl
  let S : ExteriorRecord × DiskField → DiskField := fun y => y.2 - fmean p v (x y.1)
  have hS : Measurable S := N25_2.measurable_fld_iff.2 fun ψ =>
    ((N25_2.measurable_eval ψ).comp measurable_snd).sub ((N25_2.measurable_eval ψ).comp ((measurable_fmean v).comp (hx.comp measurable_fst)))
  have hm : Measurable fun k => φ k - fmean p v (gap p k) := N25_2.measurable_fld_iff.2 fun ψ =>
    ((N25_2.measurable_eval ψ).comp h.meas).sub ((N25_2.measurable_eval ψ).comp ((measurable_fmean v).comp (measurable_gap hp)))
  set Z : Measure DiskField := gffLaw dWin fun _ => (0 : ℝ) with hZ
  have hh : ∀ k, S (F k, φ k) = φ k - fmean p v (gap p k) := fun k => by
    show φ k - fmean p v (x (F k)) = _
    rw [hxg]
  have hlaw : (wpField (ps p).r).map (fun k => φ k - fmean p v (gap p k)) = Z := by
    have e1 : (wpField (ps p).r).map (fun k => φ k - fmean p v (gap p k)) = ((wpField (ps p).r).map F ⊗ₘ κ).map S := by
      rw [← hJ, AEMeasurable.map_map_of_aemeasurable hS.aemeasurable (hG.1.prodMk h.meas.aemeasurable)]
      exact congrArg (fun f => (wpField (ps p).r).map f) (funext fun k => (hh k).symm)
    have iZ : IsProbabilityMeasure Z := (N25_2.gff_gffLaw N21_1Pair.diskWin_admissible (continuousOn_const.locallyIntegrableOn dWin.isOpen.measurableSet)).1
    have iμ : IsProbabilityMeasure ((wpField (ps p).r).map F) := (Measure.isProbabilityMeasure_map_iff hG.1).2 i0
    ext B hB
    rw [e1, Measure.map_apply hS hB, Measure.compProd_apply (hS hB), lintegral_map' (Kernel.measurable_kernel_prodMk_left (hS hB)).aemeasurable hG.1]
    have e2 : ∀ᵐ k ∂wpField (ps p).r, κ (F k) (Prod.mk (F k) ⁻¹' (S ⁻¹' B)) = Z B := by
      filter_upwards [ae_of_ae_map hG.1 hκL, hL] with k h1 h2
      rw [h1, h2, N21_1Pair.diskGffLaw_eq_map_add (fore_int v _), Measure.map_apply (N25_2.measurable_add_fld _) (measurable_prodMk_left (hS hB))]
      congr 1
      ext g
      show S (F k, g + fmean p v (gap p k)) ∈ B ↔ g ∈ B
      rw [show S (F k, g + fmean p v (gap p k)) = g from by
        show g + fmean p v (gap p k) - fmean p v (x (F k)) = g
        rw [hxg, add_sub_cancel_right]]
    rw [lintegral_congr_ae e2, lintegral_const, measure_univ, mul_one]
  have hz : LocallyIntegrableOn (fun _ : ℂ => (0 : ℝ)) (points dWin) := continuousOn_const.locallyIntegrableOn dWin.isOpen.measurableSet
  exact N22_1Fin.gff_map hz (N25_2.gff_gffLaw N21_1Pair.diskWin_admissible hz) i0 hm (by rw [hlaw, Measure.map_id])

/-- The means of the words of the gaps have a common bound. -/
theorem fore_bdd (p : PairParameters) (v : ℝ) : ∃ B, ∀ x ∈ Ioo 0 (2 * π), ∀ z, |(fore p v x).harmonic p.q (cst p) z| ≤ B := by
  refine ⟨|(ps p).C| + (|v| + 2 * π + |p.ρ * v / 2|) / Real.sqrt p.q + |2 / Real.sqrt p.q| * π + |p.ρ / Real.sqrt p.q| * π + |p.d|, fun x hx z => ?_⟩
  rw [fore_harm]
  show |(CircleWord.reciprocal (v + x) v p.ρ).harmonic (ps p).q (ps p).C z + p.d| ≤ _
  rw [harm_one]
  have h0 : 0 ≤ Real.sqrt (ps p).q := Real.sqrt_nonneg _
  have h1 : |(v + x + p.ρ * v / 2) / Real.sqrt (ps p).q| ≤ (|v| + 2 * π + |p.ρ * v / 2|) / Real.sqrt (ps p).q := by
    rw [abs_div, abs_of_nonneg h0]
    refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) le_rfl)) h0
    rw [abs_of_pos hx.1]; exact hx.2.le
  have h2 := fun w : ℂ => Complex.abs_arg_le_pi w
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl h1)) ?_)) ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h2 _) (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h2 _) (abs_nonneg _)

end IGBlueprint.Lib.N79_1Fob
