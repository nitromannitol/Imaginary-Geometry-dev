import IGBlueprint.Lib.N6_3LandSet
import IGBlueprint.Lib.N6_3Corridor
import IGBlueprint.Lib.N6_3PocketReady
import IGBlueprint.Lib.N6_3PocketRecords
import IGBlueprint.Lib.N5_2EntryAvoid
import IGBlueprint.Lib.N15_1

/-!
# Node 6.3: given the first line, the lines merge with positive conditional probability

IG.tex 2394-2407. Fix a first line `c` and a right pocket `p` of `c` over `y = v - u`
(`p.chart (realPt 1) = realPt y`), with the field `Q` in the pocket given `c` (node 4.5) and the
ambient second line `C` recentred at `y`, agreeing with the local chord of the pocket through the
buffered records (node 5.2; `N6_3PocketRecords.local_records_of_gff`, which needs only the field
law of the pocket, so the pocket need not be eligible). The local chord makes a corridor landing
(node 5.4, `N6_3Corridor.corridor_pos`) on the landing interval of the chosen subarc
(`N6_3LandSet`) with positive probability; on that event the pair lies in the merger event
(`N6_3LandCore.land_merge`). So the merger event has positive `Q`-probability.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N6_3CondCore
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N5_2L IGBlueprint.Lib.N6_3Interval

/-- Positivity through a law: a positive event of the law, together with an almost sure property
of the law, pulled back into a set. -/
theorem pos_of_law {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α] {Q : Measure Ω}
    {L : Ω → α} {μ : Measure α} (hL : HasLawOn Q L μ) {A : Set α} (hA : Positive μ A)
    {Good : α → Prop} (hG : ∀ᵐ l ∂μ, Good l) {S : Set Ω}
    (hS : ∀ᵐ H ∂Q, Good (L H) → L H ∈ A → H ∈ S) : 0 < Q S := by
  obtain ⟨B, hBm, hBA, hBpos⟩ := hA
  have h1 : Q (L ⁻¹' B) = μ B := by
    rw [← hL.2, Measure.map_apply_of_aemeasurable hL.1 hBm]
  have hG' : ∀ᵐ H ∂Q, Good (L H) := by
    have h : ∀ᵐ l ∂Q.map L, Good l := by
      rw [hL.2]
      exact hG
    exact MeasureTheory.ae_of_ae_map hL.1 h
  have h2 : 0 < Q (L ⁻¹' B) := by rw [h1]; exact hBpos
  refine lt_of_lt_of_le h2 (measure_mono_ae ?_)
  filter_upwards [hG', hS] with H hg hs hHB
  exact hs hg (hBA hHB)

/-- **Given the first line, the merger event has positive probability.** -/
theorem cond_merge_pos {k u v θ : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid)
    {Fset : Set {N : Nest // N.valid}} (hFc : Fset.Countable)
    (hF : ∀ N : {N : Nest // N.valid}, ∀ K V : Set (closure half), IsCompact K → IsOpen V →
      K ⊆ N5_2.innerRelative N.val → N5_2.outerRelative N.val ⊆ V →
      ∃ M ∈ Fset, K ⊆ N5_2.innerRelative M.val ∧ N5_2.outerRelative M.val ⊆ V)
    (G : (N : Fset) → Fld N.val.val.middle.inside → Curve)
    (hG : ∀ N : Fset, ∀ B : Launch, B.valid N.val.val →
      (⟨b.word k v θ, id, fun _ => 0⟩ : Launch).matchesOn N.val.val k B →
      ∀ᵐ H ∂B.word.field k, G N (B.localField N.val.val k H) =
        B.segment N.val.val (graphPath k B.word H))
    {c : Curve} {p : Pocket} (hp : p.ofChord c) (hs : p.side = .right)
    (h0 : p.chart (realPt 1) = realPt (v - u))
    (hB : ∀ s : Side, -2 < (b.word k v θ).cum s 0) (hBready : (b.word k v θ).ready)
    {Q : Measure HField} [IsProbabilityMeasure Q]
    (hg : InteractingSLE.IsGFFWithBoundaryData Q (p.inPocket k)
      (N5_2.wordSteps k (N5_3.pocketWord p (b.word k u θ) (-2))).value
      (N5_2.wordSteps k (N5_3.pocketWord p (b.word k u θ) (-2))).changes)
    (hAmbient : ∀ᵐ H ∂Q,
      let H' := pullAdd hWin (fun z => z + (v - u : ℝ)) (fun _ => 0) H
      let C := graphPath k (b.word k v θ) H'
      C.start = pt 0 ∧ C.trace ⊆ closure half ∧ C.Simple ∧
      ∀ N : Fset, G N ((⟨b.word k v θ, id, fun _ => 0⟩ : Launch).localField N.val.val k H') =
        (⟨b.word k v θ, id, fun _ => 0⟩ : Launch).segment N.val.val C)
    {M e q1 q2 : ℝ} (he : 0 < e) (h1 : p.first < q1) (h12 : q1 < q2) (h2 : q2 < p.last)
    (hcs : c.Simple) (hcf : c.finish = pole) (hy : realPt (v - u) ∉ c.trace)
    (hafter : Disjoint (c.run '' Icc q1 1) (realPt '' Icc (-M) (v - u - e)))
    (hBf : ∀ᵐ H ∂Q,
      let C := graphPath k (b.word k v θ) (pullAdd hWin (fun z => z + (v - u : ℝ)) (fun _ => 0) H)
      (∃ n : ℕ, C ∈ MissS (Strip (-M - (v - u)) (-e) (N6_3.rad n))) →
        (C.map (translate ((v - u : ℝ) : ℂ))).finish = pole)
    (hmerge : ∀ᵐ H ∂Q,
      let C := graphPath k (b.word k v θ) (pullAdd hWin (fun z => z + (v - u : ℝ)) (fun _ => 0) H)
      (C.map (translate ((v - u : ℝ) : ℂ))).Simple → ∀ sB rA : ℝ, sB ∈ unitInterval →
        rA ∈ unitInterval → (C.map (translate ((v - u : ℝ) : ℂ))).run sB = c.run rA →
        (C.map (translate ((v - u : ℝ) : ℂ))).run sB ≠ pole →
        (C.map (translate ((v - u : ℝ) : ℂ))).run sB ≠ (C.map (translate ((v - u : ℝ) : ℂ))).run 0 →
        (C.map (translate ((v - u : ℝ) : ℂ))).trace ⊆
          (C.map (translate ((v - u : ℝ) : ℂ))).run '' Icc 0 sB ∪ c.run '' Icc rA 1 ∪ {pole}) :
    0 < Q {H | (c, graphPath k (b.word k v θ)
      (pullAdd hWin (fun z => z + (v - u : ℝ)) (fun _ => 0) H)) ∈
        N6_3MeetEvent.mergeEvent M (v - u) e} := by
  have hpc : p.ofChord c := hp
  have hx1 : (1 : ℝ) ∈ p.side.ray := by
    rw [hs]
    show (0 : ℝ) < Side.sign .right * 1
    simp [Side.sign]
  obtain ⟨hwr, hcum, hmk⟩ := N6_3PocketReady.right_pocket_ready hk.1 hb hpc hs one_pos h0 hB
  obtain ⟨hL, hrecs⟩ :=
    N6_3PocketRecords.local_records_of_gff hk hb hFc hF G hG hp hx1 h0 hwr hg hAmbient
  obtain ⟨J, hJo, hJc, hJ, hJsub⟩ := N6_3LandSet.exists_landing_interval hpc hs hcs h1 h12 h2
  obtain ⟨U, hU, hUspec⟩ := N6_3LandSet.exists_launch_nbhd (M := M) hpc hs h0 he
  have hpos := N6_3Corridor.corridor_pos hk hwr one_pos hcum hmk hJo hJc hJ hU
  have hq1 : 0 ≤ q1 := hpc.1.trans h1.le
  have hq2 : q2 ≤ 1 := h2.le.trans hpc.2.2.1
  refine pos_of_law hL hpos
    (Good := fun l => l.start = pt 0 ∧ l.trace ⊆ closure half ∧ l.Simple ∧
      (pole ∈ l.trace → l.finish = pole)) ?_ ?_
  · filter_upwards [N15_1.ae_start_ready hk.1 hwr, N3_2.ae_trace hk.1 hwr.1,
      N5_2.ae_chordal_simple_ready hk hwr, N5_2.ae_chordal_pole_only_finish hk.1 hwr.1]
      with l a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  · filter_upwards [hrecs, hBf, hmerge] with H hr hbf hm hg hland
    dsimp only at hr hbf hm hg
    obtain ⟨hC0, hCh, hCs, hrec⟩ := hr
    obtain ⟨hl0, hlh, hls, hlpole⟩ := hg
    exact N6_3LandCore.land_merge hF hpc hs h0 hBready hwr hC0 hCh hCs hl0 hlh hls hlpole hrec
      hland hJsub (mem_of_mem_nhds hU) hUspec hcs hcf hq1 hq2 hy hafter hbf hm

end IGBlueprint.Lib.N6_3CondCore
