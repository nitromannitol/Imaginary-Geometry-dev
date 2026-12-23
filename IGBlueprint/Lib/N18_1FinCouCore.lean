import IGBlueprint.Lib.N18_1FinCouThin
import IGBlueprint.Lib.N18_1FinStep
import IGBlueprint.Lib.N18_1FinChr
import IGBlueprint.Lib.N17_3Fin

/-!
# Node 18.1, the critical coupling: the two half-plane fields

`crit_fields`: from `MeanLimit K` and `MeanFlip K`, re-centering the reversed field of the critical
counterflow by a bounded function `E c`, equal to `-2λ'` left of the path and `2λ'` right of it, gives
again the critical counterflow with its field. This is the pattern of `N9_5Fin.coupling`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N9_5Fin
open IGBlueprint.Lib.N7_1F (J)
open IGBlueprint.Lib.N4_5K (offTr gCF)

/-- Reversal of the prime-end chord, read with `changeEnds`. -/
theorem flip_of {k a b : ℝ} (h : AdjacentReversal k a b) :
    (chordal k (.adjacent a b)).map changeEnds = chordal k (.adjacent b a) := by
  have hex : Measurable fun c : Curve => c.map exchange :=
    N61_1.measurable_cmap N17_2Rev.continuous_exchange
  have hrev : Measurable Curve.rev := by
    have e : Curve.rev = fun c => (changeEnds c).map exchange :=
      funext fun c => (exch_exch c.rev).symm
    rw [e]; exact hex.comp N17_2Rev.measurable_changeEnds
  have e1 : (chordal k (.adjacent a b)).map changeEnds =
      ((chordal k (.adjacent a b)).map Curve.rev).map fun c => c.map exchange :=
    (Measure.map_map hex hrev).symm
  have h' : (chordal k (.adjacent a b)).map Curve.rev =
      (chordal k (.adjacent b a)).map fun c => c.map exchange := h.1
  rw [e1, h']
  refine (Measure.map_map hex hex).trans ?_
  refine Eq.trans (Measure.map_congr (Eventually.of_forall fun c => ?_)) Measure.map_id
  exact exch_exch c

theorem crit_flip {K : ℝ} (hK : narrow K) : (chordal K (cw K)).map changeEnds = chordal K (cw K) :=
  flip_of (N17_3Fin.n17_3 K _ _ hK le_rfl le_rfl).1

theorem lp_pos {K : ℝ} (hK : 0 < K) : 0 < lp K := by
  rw [← lam_quarter hK]; exact mul_pos (lam_pos hK) (by linarith)

/-- **The reversed field of the critical counterflow.** -/
theorem crit_fields {K : ℝ} (hK : narrow K) (hML : MeanLimit K) (hMF : MeanFlip K) :
    ∃ E : Curve → ℂ → ℝ, Measurable (fun x : ℂ × Curve => E x.2 x.1) ∧
      (∀ c z, |E c z| ≤ 2 * lp K) ∧
      (∀ᵐ c ∂chordal K (cw K), ∀ z ∈ points Vstrip, stripToH z ∉ c.finiteTrace →
        E c (stripToH z) = if onLeft c z then -2 * lp K else 2 * lp K) ∧
      Measurable (fun x : Curve × HField => (changeEnds x.1, shf K (E x.1) x.2)) ∧
      (paired K (cw K)).map (fun x => (changeEnds x.1, shf K (E x.1) x.2)) = paired K (cw K) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hw : (cw K).ordered := ordered_cw K
  have := isProb_paired hK0 hw
  obtain ⟨M, hM, hlim, h1⟩ := critChar K hK hML
  have hbd := lp_pos hK0
  have hce := N17_2Rev.measurable_changeEnds
  have hflip := crit_flip hK
  have hEq := hMF M hlim
  set E : Curve → ℂ → ℝ := fun c y =>
    max (-(2 * lp K)) (min (2 * lp K) (M c y - 2 * lift K y - M (changeEnds c) (J y))) with hE
  have hEm : Measurable fun x : ℂ × Curve => E x.2 x.1 := by
    have h3 : Measurable fun x : ℂ × Curve => M (changeEnds x.2) (J x.1) :=
      hM.comp ((meas_J.comp measurable_fst).prodMk (hce.comp measurable_snd))
    exact measurable_const.max (measurable_const.min
      ((hM.sub (((measurable_lift K).comp measurable_fst).const_mul 2)).sub h3))
  have hEb : ∀ c z, |E c z| ≤ 2 * lp K := fun c z =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hEv : ∀ᵐ c ∂chordal K (cw K), ∀ y ∈ offTr c,
      E c y = M c y - 2 * lift K y - M (changeEnds c) (J y) := by
    filter_upwards [hEq] with c hc y hy
    show max _ (min _ _) = _
    rw [hc y hy]
    split_ifs
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    · rw [min_eq_right le_rfl, max_eq_right (by linarith)]
  refine ⟨E, hEm, hEb, ?_, ?_⟩
  · filter_upwards [hEq, hEv] with c h3 h4 z hz hzt
    have hy : stripToH z ∈ offTr c := ⟨toH_mem hz, hzt⟩
    rw [h4 _ hy, h3 _ hy, fromH_toH hz]
  have hT : Measurable fun x : Curve × HField => shf K (E x.1) x.2 := by
    refine N25_2.measurable_fld_iff.2 fun Φ => ?_
    have h3 : ∀ x : Curve × HField, shf K (E x.1) x.2 Φ = _ := fun x =>
      shf_apply (hEm.comp (measurable_id.prodMk measurable_const)) (hEb x.1) x.2 Φ
    simp only [h3]
    refine ((N25_2.measurable_eval _).comp measurable_snd).add (Measurable.comp (g := fun c : Curve =>
      ∫ z, (2 * lift K z - E c (J z)) * Φ z) ?_ measurable_fst)
    have h4 : Measurable fun x : Curve × ℂ => (2 * lift K x.2 - E x.1 (J x.2)) * Φ x.2 :=
      ((((measurable_lift K).comp measurable_snd).const_mul 2).sub
        (hEm.comp ((meas_J.comp measurable_snd).prodMk measurable_fst))).mul
        (Φ.continuous.measurable.comp measurable_snd)
    exact h4.stronglyMeasurable.integral_prod_right'.measurable
  have hfst := N4_5ZT.paired_fst hK0 hw
  have r1 := ae_fib (ae_sobJ hK0 hw)
  have r2 := ae_fib (ae_sob hK0 hw)
  rw [hfst] at r1 r2
  have h2' : ∀ᵐ c ∂chordal K (cw K), _ := ae_of_ae_map hce.aemeasurable (hflip.symm ▸ h1)
  have r2' : ∀ᵐ c ∂chordal K (cw K), _ := ae_of_ae_map hce.aemeasurable (hflip.symm ▸ r2)
  have ht : ∀ᵐ c ∂chordal K (cw K), _ :=
    ae_of_ae_map hce.aemeasurable (hflip.symm ▸ ae_thin8 hK0 hK.2 hw)
  have hfib : ∀ᵐ c ∂chordal K (cw K), ((paired K (cw K)).condKernel c).map (shf K (E c)) =
      (paired K (cw K)).condKernel (changeEnds c) := by
    filter_upwards [h1, h2', hEv, r1, r2', ht] with c h3 h4 h5 h6 h7 h8
    exact fibre (hEm.comp (measurable_id.prodMk measurable_const)) (hEb c) h3.2 h4.2 h4.1 h5 h8.1 h6 h7
  have hΨ : Measurable fun x : Curve × HField => (changeEnds x.1, shf K (E x.1) x.2) :=
    (hce.comp measurable_fst).prodMk hT
  refine ⟨hΨ, ?_⟩
  ext A hA
  rw [Measure.map_apply hΨ hA]
  have d : (paired K (cw K)).fst ⊗ₘ (paired K (cw K)).condKernel = paired K (cw K) :=
    (paired K (cw K)).disintegrate _
  have e : (paired K (cw K)).fst = chordal K (cw K) := hfst
  rw [e] at d
  have f : IsProbabilityMeasure (chordal K (cw K)) := by rw [← e]; infer_instance
  have hl : (paired K (cw K)) ((fun x => (changeEnds x.1, shf K (E x.1) x.2)) ⁻¹' A) =
      ∫⁻ c, (paired K (cw K)).condKernel c
        (Prod.mk c ⁻¹' ((fun x : Curve × HField => (changeEnds x.1, shf K (E x.1) x.2)) ⁻¹' A))
        ∂chordal K (cw K) := by
    conv_lhs => rw [← d]
    exact Measure.compProd_apply (hΨ hA)
  have hr : (paired K (cw K)) A = ∫⁻ c, (paired K (cw K)).condKernel (changeEnds c)
      (Prod.mk (changeEnds c) ⁻¹' A) ∂chordal K (cw K) := by
    conv_lhs => rw [← d]
    rw [Measure.compProd_apply hA]
    conv_lhs => rw [← hflip]
    exact lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hce
  rw [hl, hr]
  refine lintegral_congr_ae ?_
  filter_upwards [hfib] with c hc
  have hm : Measurable (shf K (E c)) :=
    meas_shf (hEm.comp (measurable_id.prodMk measurable_const)) (hEb c)
  rw [← hc, Measure.map_apply hm (measurable_prodMk_left hA)]
  rfl

end IGBlueprint.Lib.N18_1Fin
