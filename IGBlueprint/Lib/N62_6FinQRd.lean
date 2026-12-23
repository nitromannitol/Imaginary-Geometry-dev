import IGBlueprint.Lib.N62_6FinFlw
import IGBlueprint.Lib.N63_6FinSde
import IGBlueprint.Lib.N63_3FinMir
import IGBlueprint.Lib.N33_1FinBdWord

/-!
# Node 62.6, the mirror: boundary lines

`flip_pull`: the mirrored field in the mirrored chart. `paired_mir`: the mirrored path and the mirrored field have the paired law of the swapped word.
`line_mir`: the line of the mirrored field from the mirrored point with the opposite angle is the mirrored line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_3Fin (flip flip_apply mir mir_apply int_mir test_ext sigma_H sigma_sigma meas_flip law_flip)
open IGBlueprint.Lib.N42_1Fin (Conf)
open IGBlueprint.Lib.N63_6Fin (mst mem_mst mst_valid)

attribute [-instance] curveTopology

/-- **The mirrored field in the mirrored chart.** -/
theorem flip_pull {f f' : ℂ → ℂ} {g g' : ℂ → ℝ} (hf : Conf f) (hf' : Conf f') (cg : ContinuousOn g IGBlueprint.H) (cg' : ContinuousOn g' IGBlueprint.H)
    (h1 : ∀ z ∈ IGBlueprint.H, f' z = -star (f (-star z))) (h2 : ∀ z ∈ IGBlueprint.H, g' z = -g (-star z)) (h : HField) :
    pullAdd hWin f' g' (flip h) = flip (pullAdd hWin f g h) := by
  refine ContinuousLinearMap.ext fun φ => ?_
  have hpush : hf.push (mir φ) = mir (hf'.push φ) := test_ext fun u => by
    rw [hf.push_int, int_mir, int_mir, hf'.push_int]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show u (f (-star z)) * φ z = u (-star (f' z)) * φ z
    by_cases hz : z ∈ IGBlueprint.H
    · rw [h1 z hz]
      congr 2
      rw [star_neg, star_star, neg_neg]
    · rw [show φ z = 0 from φ.zero_on_compl hz, mul_zero, mul_zero]
  refine (hf'.pull cg' (flip h) φ).trans (Eq.trans ?_ (flip_apply (pullAdd hWin f g h) φ).symm)
  refine (congrArg (· + _) (flip_apply h _)).trans ((congrArg Neg.neg (hf.pull cg h (mir φ))).trans ?_).symm
  rw [hpush, int_mir, neg_add]
  congr 1
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show -(g (-star z) * φ z) = g' z * φ z
  by_cases hz : z ∈ IGBlueprint.H
  · rw [h2 z hz]; ring
  · rw [show φ z = 0 from φ.zero_on_compl hz, mul_zero, mul_zero, neg_zero]

theorem conf_add (x : ℝ) : Conf fun z : ℂ => z + (x : ℂ) :=
  ⟨by fun_prop, fun _ _ _ _ h => add_right_cancel h, fun _ hz => (N27_3K4.add_mem x).2 hz⟩

/-- The mirrored field at the mirrored root. -/
theorem flip_move (x c : ℝ) (h : HField) : pullAdd hWin (fun z => z + ((-x : ℝ) : ℂ)) (fun _ => -c) (flip h) = flip (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => c) h) :=
  flip_pull (conf_add x) (conf_add (-x)) continuousOn_const continuousOn_const (fun z _ => by
    rw [star_add, star_neg, star_star, show star (x : ℂ) = (starRingEnd ℂ) (x : ℂ) from rfl, Complex.conj_ofReal]; push_cast; ring) (fun _ _ => rfl) h

theorem mvf_flip (k x φ : ℝ) (h : HField) : mvf k (-x) (-φ) (flip h) = flip (mvf k x φ h) := by
  unfold mvf; rw [neg_mul]; exact flip_move x _ h

theorem move_flip (p : ℝ) (h : HField) : moveField hWin ((-p : ℝ) : ℂ) 0 (flip h) = flip (moveField hWin (p : ℂ) 0 h) := by
  have := flip_move p 0 h
  rwa [neg_zero] at this

/-- The two mirrors together. -/
def twin (p : Curve × HField) : Curve × HField := (p.1.map mirror, flip p.2)

theorem meas_twin : Measurable twin := by
  have h1 : Measurable fun c : Curve => c.map mirror := by
    rw [show (fun c : Curve => c.map mirror) = N1_1.cmap N1_1.iso_mirror from funext fun c => N1_1.map_eq_cmap N1_1.iso_mirror c]
    exact N1_1.measurable_cmap N1_1.iso_mirror
  exact (h1.comp measurable_fst).prodMk (meas_flip.comp measurable_snd)

/-- **The mirrored pair.** -/
theorem paired_mir {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) : (paired k w).map twin = paired k w.swap := by
  have hw' := N15_3.ordered_swap hw
  have m1 := N4_1.aemeasurable_pathPair hk hw
  have m2 := N4_1.aemeasurable_pathPair hk hw'
  have e := N63_3Fin.coupled_swap hk hw
  unfold paired
  rw [← e] at m2 ⊢
  rw [AEMeasurable.map_map_of_aemeasurable m2 N63_3Fin.meas_turnover.aemeasurable, AEMeasurable.map_map_of_aemeasurable meas_twin.aemeasurable m1]
  refine Measure.map_congr ?_
  filter_upwards [N4_1.ae_good2 hk hw] with a ha
  show (a.1.path.map mirror, flip a.2) = ((N1_1.reflStage a.1).path, flip a.2)
  rw [N1_1.path_refl ha.1, N1_1.map_eq_cmap N1_1.iso_mirror]

/-- The pair of a line and its field has the paired law, and the line is read by any graph. -/
theorem chd_law {k : ℝ} (hk : flowing k) {d : Steps} (hd : d.valid) (x φ : ℝ) :
    HasLawOn d.law (fun h => (chd d k x φ h, mvf k x φ h)) (paired k (d.word k x φ)) := by
  have hP : IsProbabilityMeasure d.law := N42_1Fin.prob_law hk hd
  obtain ⟨Γ, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hd (x := x) (θ := φ) (N27_4Fin.gff_law hd)
  obtain ⟨h', hT, -, hA⟩ := N5_2Fin.flow_path hk.1 hF (A := fun ω => completedTrace (Γ ω) (ζ ω)) (Eventually.of_forall fun _ => rfl)
  have h1 := N6_3Fin.ae_graph hk.1 (N5_2.word_ordered d k x φ) hA
  have e : (fun ω => ((completedTrace (Γ ω) (ζ ω)).map (translate (-(x:ℂ))), h' ω)) =ᵐ[d.law] fun h => (chd d k x φ h, mvf k x φ h) := by
    filter_upwards [h1] with h h1
    have h3 : mvf k x φ h = h' h := N27_4Fin.translate_eq (hT h)
    unfold chd
    rw [h3, h1]
  exact ⟨hA.1.congr e, by rw [← Measure.map_congr e]; exact hA.2⟩

/-- The mirrored data give the swapped word. -/
theorem paired_mst {k : ℝ} (hk : 0 < k) {d : Steps} (hd : d.valid) (x φ : ℝ) :
    paired k ((mst d).word k (-x) (-φ)) = paired k (d.word k x φ).swap := by
  have ho := N5_2.word_ordered d k x φ
  obtain ⟨S, hS, h1⟩ := N8_4Fin.heights_swap (k := k) ho
  have hfin : (insert 0 (S ∪ (fun y : ℝ => -y + x) ⁻¹' (d.changes : Set ℝ))).Finite := by
    refine (hS.union ((Finset.finite_toSet _).preimage ?_)).insert 0
    exact (fun a _ b _ h => neg_injective (add_right_cancel h))
  refine N33_1FinBd.paired_eq_of_heights hk (N5_2.word_ordered _ k _ _) (N15_3.ordered_swap ho) hfin fun y hy => ?_
  rw [mem_insert_iff, mem_union, not_or, not_or] at hy
  obtain ⟨h0, h2, h3⟩ := hy
  have h3 : -y + x ∉ d.changes := h3
  rw [h1 y h2, N5_2Fin.heights_value hk hd x φ (neg_ne_zero.2 h0) h3,
    N5_2Fin.heights_value hk (mst_valid hd) (-x) (-φ) h0 (fun h => h3 (by have := mem_mst.1 h; rwa [neg_add, neg_neg] at this))]
  show -d.value (-(y + -x)) + -φ * chi k = _
  rw [show -(y + -x) = -y + x by ring]; ring

theorem map_mir_trn (c : Curve) (x : ℝ) : (c.map mirror).map (translate ((-x : ℝ) : ℂ)) = (c.map (translate x)).map mirror := by
  have h1 : Continuous mirror := N1_1.iso_mirror.continuous
  have h2 : ∀ y : ℝ, Continuous (translate (y : ℂ)) := fun y => N5_2.continuous_translate _
  rw [N17_2Chart.map_map (K := univ) (L := univ) isCompact_univ isCompact_univ (subset_univ _) h1.continuousOn (mapsTo_univ _ _) (h2 _).continuousOn,
    N17_2Chart.map_map (K := univ) (L := univ) isCompact_univ isCompact_univ (subset_univ _) (h2 _).continuousOn (mapsTo_univ _ _) h1.continuousOn]
  congr 1
  funext p
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show translate _ (mirror (pt z)) = mirror (pt (z + x))
    rw [N1_1.mirror_pt, N1_1.mirror_pt]
    show pt (-star z + ((-x : ℝ) : ℂ)) = _
    congr 1
    rw [star_add, show star (x : ℂ) = (starRingEnd ℂ) (x : ℂ) from rfl, Complex.conj_ofReal]; push_cast; ring

/-- **The mirrored line.** -/
theorem line_mir {k : ℝ} (hk : flowing k) {d : Steps} (hd : d.valid) (x φ : ℝ) :
    ∀ᵐ h ∂d.law, (mst d).line k (-x) (-φ) (flip h) = (d.line k x φ h).map mirror := by
  have ho := N5_2.word_ordered d k x φ
  have h1 := (N15_6.fieldGraph_graphPath hk.1 (N5_2.word_ordered (mst d) k (-x) (-φ))).2
  rw [paired_mst hk.1 hd, ← paired_mir hk.1 ho] at h1
  have h2 := ae_of_ae_map meas_twin.aemeasurable h1
  have hl := chd_law hk hd x φ
  rw [← hl.2] at h2
  filter_upwards [ae_of_ae_map hl.1 h2] with h h3
  have h4 : chd (mst d) k (-x) (-φ) (flip h) = (chd d k x φ h).map mirror := by
    unfold chd; rw [mvf_flip]; exact h3
  rw [line_chd, line_chd, h4]
  exact map_mir_trn _ _

end IGBlueprint.Lib.N62_6Fin
