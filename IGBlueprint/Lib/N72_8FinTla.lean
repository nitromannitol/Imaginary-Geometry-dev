import IGBlueprint.Lib.N72_8FinTlaWrd
import IGBlueprint.Lib.N14_4FinStkOrd

/-!
# Node 72.8: `TurnLaw`

`Seen E k r u b`: the pairs (first path, (second path, field)) for which in the pocket of the first path at the mark `r` the piece of the second
path is the path of the sample of the field of the pocket, with the word `pocW`. This is a Borel set. By 5.3 it has full measure for almost every first path,
hence for the joint law. All rational marks at once give all pockets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Tsn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_3Fin Tla
open IGBlueprint.Lib.N65_1Fin (lam_pos)
open IGBlueprint.Lib.N27_4Fin (Clear paired_eq_of_cum)

namespace Tla

variable {k b : ℝ} {u : Word} {E : Set StS}

/-- From the fibres to the joint law. -/
theorem of_given {Ω X Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (h : Given P F G K) {S : Set (X × Y)} (hS : MeasurableSet S)
    (hK : ∀ᵐ ω ∂P, ∀ᵐ y ∂K (F ω), (F ω, y) ∈ S) : ∀ᵐ ω ∂P, (F ω, G ω) ∈ S := by
  have hm : AEMeasurable (fun ω => Sᶜ.indicator (1 : X × Y → ℝ≥0∞) (F ω, G ω)) P :=
    (measurable_one.indicator hS.compl).comp_aemeasurable (h.1.prodMk h.2.1)
  have h7 := (N8_1Fin.given_lint h hm).2.2
  have h9 : ∫⁻ ω, ∫⁻ y, Sᶜ.indicator 1 (F ω, y) ∂K (F ω) ∂P = 0 := by
    rw [lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
    filter_upwards [hK] with ω h
    rw [lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
    filter_upwards [h] with y hy
    exact indicator_of_notMem (fun hh : (F ω, y) ∈ Sᶜ => hh hy) _
  rw [h9] at h7
  filter_upwards [(lintegral_eq_zero_iff' hm).1 h7.symm] with ω h
  by_contra hn
  have h' : Sᶜ.indicator (1 : X × Y → ℝ≥0∞) (F ω, G ω) = 0 := h
  rw [indicator_of_mem (show (F ω, G ω) ∈ Sᶜ from hn)] at h'
  exact one_ne_zero h'

/-- The pocket at the mark `r` shows a sample of `E`. -/
def Seen (E : Set StS) (k r : ℝ) (u : Word) (b : ℝ) (Φ : Curve × HField → HField) : Set (Curve × (Curve × HField)) :=
  {x | x.1 ∈ Clear .right → (pocW r u b x.1, (obsBranch .right r (x.1, x.2.1), Φ (x.1, x.2.2))) ∈ Smp E k}

theorem measurableSet_seen (hE : MeasurableSet E) (k r : ℝ) (u : Word) (b : ℝ) {Φ : Curve × HField → HField} (hΦ : Measurable Φ) :
    MeasurableSet (Seen E k r u b Φ) := by
  have h1 : Measurable fun x : Curve × (Curve × HField) => (pocW r u b x.1, (obsBranch .right r (x.1, x.2.1), Φ (x.1, x.2.2))) :=
    ((measurable_pocW r u b).comp measurable_fst).prodMk
      (((measurable_obsBranch .right r).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
        (hΦ.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  have e : Seen E k r u b Φ = (Prod.fst ⁻¹' Clear .right)ᶜ ∪
      (fun x : Curve × (Curve × HField) => (pocW r u b x.1, (obsBranch .right r (x.1, x.2.1), Φ (x.1, x.2.2)))) ⁻¹' Smp E k := by
    ext x; exact imp_iff_not_or
  rw [e]
  exact (measurable_fst (N27_4Fin.measurableSet_clear .right)).compl.union (h1 (measurableSet_smp hE k))

/-- **One mark.** -/
theorem seen_ae (hk : ordinary k) (hE : FullS k E) (hu : u.legal) (hb : -2 < b) {r : ℚ} (hr : 0 < r) {Φ : Curve × HField → HField} (hΦ : Measurable Φ)
    (hΦe : ∀ c ∈ Clear .right, ∀ p, At r c p → ∀ h, Φ (c, h) = p.inPocket k h)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A B : Ω → Curve} {F : Ω → HField}
    (hC : Conditional P A (fun ω => (B ω, F ω)) (ReadsSecond k .right u b)) : ∀ᵐ ω ∂P, (A ω, (B ω, F ω)) ∈ Seen E k r u b Φ := by
  obtain ⟨K, hG, hR⟩ := hC
  refine of_given hG (measurableSet_seen hE.1 k r u b hΦ) ?_
  filter_upwards [ae_of_ae_map hG.1 hR] with ω h1
  by_cases hc : A ω ∈ Clear .right
  swap
  · exact Eventually.of_forall fun y h => absurd h hc
  obtain ⟨p, hp⟩ := at_ex hc hr
  obtain ⟨v, hv, hP, -⟩ := h1.2.1 p hp.1 hp.2.1
  have hv' := pocW_reads (b := b) hp hu.1
  have hl := N14_4FinStk.legal_read hu hb hv
  have hl' := N14_4FinStk.legal_read hu hb hv'
  have hP' : PathOf k (pocW r u b (A ω)) (K (A ω)) (fun x => p.inPocket k x.2) fun x => p.branch x.1 :=
    ⟨hP.1, hP.2.trans (paired_eq_of_cum hk hl hl' fun s t ht => read_unique hv hv' (fun _ _ => rfl) s ht)⟩
  have h4 : ∀ᵐ y ∂K (A ω), Pasted (A ω) y.1 .right := ae_of_ae_map measurable_fst.aemeasurable h1.1.2.1
  filter_upwards [sample_ae hk hE hl' hP', h4] with y h5 h6 _
  show (_, (obsBranch .right r (A ω, y.1), Φ (A ω, y.2))) ∈ Smp E k
  rw [hΦe _ hc p hp, (obs_eq (good_pasted h6) hp.1 hp.2.2 (inside_branch h6 hp.1 hp.2.1)).2]
  exact h5

end Tla

/-- **The turned path in the pockets of the path.** -/
theorem turnLaw : TurnLaw := by
  intro k hk E hE d hd _ w hw hv
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  have hl := lam_pos hk.1
  set P := w.field k with hP
  have hPp : IsProbabilityMeasure P := N7_1F.isProb_word k _
  have hb : -2 < d / lam k - 2 := by linarith [div_pos hd hl]
  have hA := N69_4Fin.path_graph hk.1 hw.1 (P := P) (F := id) ⟨aemeasurable_id, Measure.map_id⟩
  have hB := N69_4Fin.path_graph hk.1 hv.1 (low_law hk hw hv)
  have law : ∀ {w : Word} {F : HField → HField} {X : HField → Curve}, w.legal → PathOf k w P F X → ∀ᵐ ω ∂P, X ω ∈ Clear .right := by
    intro w F X hw hX
    have hp := ae_ready hk' hw .right
    rw [← N15_6.paired_fst hk.1 hw.1, ← hX.2] at hp
    exact ae_of_ae_map hX.1 (ae_of_ae_map measurable_fst.aemeasurable hp)
  have hC := (N5_3Fin.n5_3 P hPp k d hk' hd _ _ hw hv (low_diff hk hw hv) (fun h => absurd h hk.2.ne) id _ _ hA hB).1
  have hS : ∀ᵐ h ∂P, ∀ r : {r : ℚ // 0 < r}, (graphPath k w h, (graphPath k (low k d w) (shift h (-d)), shift h (-d))) ∈
      Tla.Seen E k r.1 (low k d w) (d / lam k - 2) (exists_fld k r.2).choose :=
    ae_all_iff.2 fun r => seen_ae hk' hE hv hb r.2 (exists_fld k r.2).choose_spec.1 (exists_fld k r.2).choose_spec.2 hC
  filter_upwards [law hw hA, law hv hB, sample_ae hk' hE hw hA, sample_ae hk' hE hv hB, N65_1Fin.pasted_ae hC (law hw hA), hS] with h a1 a2 a3 a4 a5 a6
  change graphPath k w h ∈ Clear .right at a1
  change Pasted (graphPath k w h) _ .right at a5
  have e1 : (sampleStage (k, w, h)).path = graphPath k w h := smp_path a3
  have e2 : (sampleStage (k, low k d w, shift h (-d))).path = graphPath k (low k d w) (shift h (-d)) := smp_path a4
  refine ⟨sampleStage (k, w, h), sampleStage (k, low k d w, shift h (-d)), a3.1, a4.1, ?_⟩
  rw [e1, e2]
  refine ⟨a1.1.1, a1.1.2, a2.1.1, a2.1.2, fun p hp hs => ?_⟩
  obtain ⟨r, hr, hbase⟩ := exists_rat hp hs
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  obtain ⟨q, hq, hqs, hqd, hF⟩ := exists_mark a1.1 hp hr' hbase
  have hat : Tla.At r (graphPath k w h) q := ⟨hq, hqs, hF⟩
  have h7 := a6 ⟨r, hr⟩ a1
  have h8 : (pocW r (low k d w) (d / lam k - 2) (graphPath k w h), (q.branch (graphPath k (low k d w) (shift h (-d))), q.inPocket k (shift h (-d)))) ∈ Smp E k := by
    have h9 : (pocW r (low k d w) (d / lam k - 2) (graphPath k w h), (obsBranch .right r (graphPath k w h, graphPath k (low k d w) (shift h (-d))),
      (exists_fld k hr).choose (graphPath k w h, shift h (-d)))) ∈ Smp E k := h7
    rwa [(exists_fld k hr).choose_spec.2 _ a1 q hat, (obs_eq (good_pasted a5) hq hF (inside_branch a5 hq hqs)).2] at h9
  have hv' := pocW_reads (b := d / lam k - 2) hat hv.1
  exact ⟨q, hq, hqs, hqd, a5.2.2.2.1 q hq hqs, _, _, hv', N5_2.ready_of_legal (N14_4FinStk.legal_read hv hb hv'), smp_path h8, h8.1⟩

end IGBlueprint.Lib.N72_8Fin.Tsn
