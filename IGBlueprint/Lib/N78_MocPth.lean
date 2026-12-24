import IGBlueprint.Lib.N78_KmeEnd
import IGBlueprint.Lib.N43_5FinNea
import IGBlueprint.Lib.N43_5FinInH
import IGBlueprint.Lib.N32_3FinBase
import IGBlueprint.Lib.N47_3FinFst
import IGBlueprint.Lib.N78_McoLoc

/-!
# Node 78.1, the continuation: the kernel of a complete boundary line given its path

`path_kern`: for a ready word the field given the whole curve `graphPath` is free off the curve (`flowMean_stopped` without a stop). The curve may end at a
threshold. `path_char`: the characters of a field `Y` with this law on another space, given the curve of `Y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Moc

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N43_5Fin (Kern)

variable {k : ℝ} {v : Word}

theorem ready_ordered (hv : v.ready) : v.ordered := hv.1

/-- The curve and the field. -/
theorem graph_law (hk : flowing k) (hv : v.ready) : (v.field k).map (fun h => (graphPath k v h, h)) = paired k v := by
  have hG := N47_3Fin.graph_spec hk.1 (ready_ordered hv)
  have hm : Measurable fun h : HField => (graphPath k v h, h) := hG.1.prodMk measurable_id
  rw [← N4_1.paired_snd' hk.1 (ready_ordered hv), Measure.map_map hm measurable_snd]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [hG.2] with p hp
  exact Prod.ext hp rfl

theorem cov_meas (φ : HTest) : Measurable fun c : Curve => greenCov (H \ c.finiteTrace) φ φ := N4_5M.measurable_cov_offTr φ φ

theorem trace_sets {O : Set ℂ} (hO : IsOpen O) : MeasurableSet {c : Curve | Disjoint c.finiteTrace O} := by
  convert (N4_5ZR.measurableSet_meet hO).compl using 1
  ext g
  simp only [mem_ofPred_eq, mem_compl_iff, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]

/-- **The kernel given the whole curve.** -/
theorem path_kern (hk : flowing k) (hv : v.ready) :
    Kern (v.field k) (graphPath k v) Curve.finiteTrace (fun h => regular hWin (flowMean k v (graphPath k v h))) := by
  have hG := N47_3Fin.graph_spec hk.1 (ready_ordered hv)
  have hgff := N78_Mco.gff_word k v
  have hP : IsProbabilityMeasure (v.field k) := hgff.1
  obtain ⟨m1, m2, m3⟩ := N78_Kme.flowMean_stopped k hk.1 hk.2 v hv ∅ isClosed_empty
  simp only [N78_Kmn.through_none] at m2 m3
  have hlaw := graph_law hk hv
  have hg : Measurable fun h => (graphPath k v h, h) := hG.1.prodMk measurable_id
  rw [← hlaw] at m2 m3
  have hM : Measurable fun h => regular hWin (flowMean k v (graphPath k v h)) := m1.comp hG.1
  have m2' := ae_of_ae_map hg.aemeasurable m2
  have hrep : ∀ᵐ h ∂v.field k, HarmonicDist (regular hWin (flowMean k v (graphPath k v h))) (H \ (graphPath k v h).finiteTrace) := by
    filter_upwards [m2'] with h a
    exact ⟨_, a.2, fun φ _ => N25_2.regular_apply a.1 φ⟩
  refine ⟨hG.1.aemeasurable, fun O hO _ => trace_sets hO, ae_of_all _ fun h => QuantumZipper.isOpen_H.sdiff (ChartChoice.isClosed_finiteTrace _),
    ⟨hM.aemeasurable, fun B hB => ⟨_, N42_1Fin.observed_le_readSigma hG.1 _ ⟨_, m1 hB, rfl⟩, ae_of_all _ fun _ => Iff.rfl⟩, fun φ => ?_⟩, hrep⟩
  have hci : Integrable (fun h : HField => cis (h φ)) (v.field k) := N42_1Fin.integrable_cis (LQGMetric.measurable_distOn_apply φ).aestronglyMeasurable
  refine (N42_1Fin.condExp_readSigma hG.1 hci).trans ?_
  have hcm : Measurable fun c : Curve => charGaussian (regular hWin (flowMean k v c) φ) (greenCov (H \ c.finiteTrace) φ φ) :=
    measurable_charGaussian.comp (((LQGMetric.measurable_distOn_apply φ).comp m1).prodMk (cov_meas φ))
  have hbd : ∀ x y : ℝ, 0 ≤ y → ‖charGaussian x y‖ ≤ 1 := fun x y hy => by
    unfold charGaussian
    rw [Complex.norm_exp]
    refine Real.exp_le_one_iff.2 ?_
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero,
      zero_sub]
    have : ((y : ℂ) / 2).re = y / 2 := by simp
    rw [this]; linarith
  have hri : Integrable (fun h => charGaussian (regular hWin (flowMean k v (graphPath k v h)) φ) (greenCov (H \ (graphPath k v h).finiteTrace) φ φ)) (v.field k) :=
    Integrable.of_bound (hcm.comp hG.1).aestronglyMeasurable 1 (ae_of_all _ fun h => hbd _ _
      (N42_1Fin.cov_nonneg (QuantumZipper.isOpen_H.sdiff (ChartChoice.isClosed_finiteTrace _)) sdiff_subset φ))
  refine (ae_eq_condExp_of_forall_setIntegral_eq hG.1.comap_le hci (fun s _ _ => hri.integrableOn) (fun s hs _ => ?_) ?_).symm
  · obtain ⟨F, hF, rfl⟩ := hs
    have e := m3 φ F hF
    have hs' : MeasurableSet ((fun x : Curve × HField => x.1) ⁻¹' F) := measurable_fst hF
    rw [setIntegral_map hs' ?_ hg.aemeasurable, setIntegral_map hs' ?_ hg.aemeasurable] at e
    · exact e.symm
    · exact ((hcm.comp measurable_fst).aestronglyMeasurable : AEStronglyMeasurable (fun x : Curve × HField => _) _)
    · exact (N42_1Fin.measurable_cis.comp ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd)).aestronglyMeasurable
  · exact (hcm.stronglyMeasurable.comp_measurable (comap_measurable _)).aestronglyMeasurable

/-- **The characters given the curve**, for a field with this law on another space. -/
theorem path_char (hk : flowing k) (hv : v.ready) {κ : Measure HField} [IsProbabilityMeasure κ] {Y : HField → HField} (hY : Measurable Y)
    (hlaw : κ.map Y = v.field k) (φ : HTest) :
    κ[fun h => cis (Y h φ) | observed fun h => graphPath k v (Y h)] =ᵐ[κ]
      fun h => charGaussian (κ[fun h => Y h φ | observed fun h => graphPath k v (Y h)] h) (greenCov (H \ (graphPath k v (Y h)).finiteTrace) φ φ) := by
  have hG := N47_3Fin.graph_spec hk.1 (ready_ordered hv)
  have hgff := N78_Mco.gff_word k v
  have hP : IsProbabilityMeasure (v.field k) := hgff.1
  have K := path_kern hk hv
  have hci : Integrable (fun h : HField => cis (h φ)) (v.field k) := N42_1Fin.integrable_cis (LQGMetric.measurable_distOn_apply φ).aestronglyMeasurable
  have hi : Integrable (fun h : HField => h φ) (v.field k) := N26_1Fin.gff_integrable hgff φ
  have hci' : Integrable (fun h => cis (Y h φ)) κ := (show Integrable (fun h : HField => cis (h φ)) (κ.map Y) by rw [hlaw]; exact hci).comp_measurable hY
  have hi' : Integrable (fun h => Y h φ) κ := (show Integrable (fun h : HField => h φ) (κ.map Y) by rw [hlaw]; exact hi).comp_measurable hY
  have hp : Measurable fun h => graphPath k v (Y h) := hG.1.comp hY
  have a1 := N32_3Fin.condExp_pull (P := κ) hY.aemeasurable hlaw (F := graphPath k v) hG.1.aemeasurable hci
  have a2 := N32_3Fin.condExp_pull (P := κ) hY.aemeasurable hlaw (F := graphPath k v) hG.1.aemeasurable
    (f := fun h : HField => ((h φ : ℝ) : ℂ)) hi.ofReal
  have b1 := N42_1Fin.condExp_readSigma hp hci'
  have b2 := N42_1Fin.condExp_readSigma hp hi'
  have c1 : ∀ᵐ h ∂κ, (v.field k)[fun h : HField => cis (h φ) | readSigma (v.field k) (graphPath k v)] (Y h) =
      charGaussian (regular hWin (flowMean k v (graphPath k v (Y h))) φ) (greenCov (H \ (graphPath k v (Y h)).finiteTrace) φ φ) :=
    ae_of_ae_map hY.aemeasurable (by rw [hlaw]; exact K.green.2.2 φ)
  have c2 : ∀ᵐ h ∂κ, (v.field k)[fun h : HField => h φ | readSigma (v.field k) (graphPath k v)] (Y h) = regular hWin (flowMean k v (graphPath k v (Y h))) φ :=
    ae_of_ae_map hY.aemeasurable (by rw [hlaw]; exact K.condExp_apply hgff φ)
  have d1 := Complex.ofRealCLM.comp_condExp_comm (μ := v.field k) (m := readSigma (v.field k) (graphPath k v)) hi
  have d1' : ∀ᵐ h ∂κ, _ := ae_of_ae_map hY.aemeasurable (by rw [hlaw]; exact d1)
  have d2 := Complex.ofRealCLM.comp_condExp_comm (μ := κ) (m := readSigma κ fun h => graphPath k v (Y h)) hi'
  filter_upwards [a1, a2, b1, b2, c1, c2, d1', d2] with h a1 a2 b1 b2 c1 c2 d1 d2
  have e : κ[fun h => Y h φ | observed fun h => graphPath k v (Y h)] h = regular hWin (flowMean k v (graphPath k v (Y h))) φ := by
    rw [← b2, ← c2]
    have : ((κ[fun h => Y h φ | readSigma κ fun h => graphPath k v (Y h)] h : ℝ) : ℂ) =
        ((v.field k)[fun h : HField => h φ | readSigma (v.field k) (graphPath k v)] (Y h) : ℝ) := (d2.trans a2.symm).trans d1.symm
    exact_mod_cast this
  rw [e, ← c1, ← b1]
  exact a1.symm

end IGBlueprint.Lib.N78_Moc
