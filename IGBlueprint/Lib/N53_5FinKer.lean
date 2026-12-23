import IGBlueprint.Lib.N53_5FinDefs
import IGBlueprint.Lib.N46_3FinCur

/-!
# Node 53.5: the chord of the strip from eight on, and the conditional law

`chd_big`: for every `K > 4` the chord of a gap covers both rays in order. `two_sec`: the walls and the chord in every section.
`kerStep`: given the walls, the signed field of the one lens with its chord is a critical pair (the second clause of 46.1).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_4Fin (Chd sgn meas_sgn crd shape_shf occ_shf)
open IGBlueprint.Lib.N46_3Fin (One)
open IGBlueprint.Lib.N40_4Fin (walls sector_shift)
open IGBlueprint.Lib.N36_2Fin (dl scaled_dl)
open IGBlueprint.Lib.N42_4Fin (gchord ChordOK)

variable {K : ℝ} {p : Seed} {g : PlaneField}

/-- The signed field of a gap (`N48_4Fin.law_signed` without the bound `K < 8`). -/
theorem law_big (hK : 4 < K) : (gapHeights (dual K)).law.map (sgn K) = (criticalPair K).field K := by
  have hK0 : 0 < K := by linarith
  have hk := N36_2Fin.flw hK
  obtain ⟨a1, a2⟩ := N47_2Fin.gff_of_law (N40_4Fin.heights_valid (dual K))
  have h1 : (gapHeights (dual K)).law.map (fun f => shift f (π * chi (dual K))) = (plainHeights (dual (dual K))).law := by
    have hv : (plainHeights (dual (dual K))).valid := fun x hx => by
      have hx0 : x ≠ 0 := by simpa [plainHeights] using hx
      rcases lt_or_gt_of_ne hx0 with h | h
      · filter_upwards [gt_mem_nhds h] with z hz; simp [plainHeights, h, hz]
      · filter_upwards [lt_mem_nhds h] with z hz; simp [plainHeights, not_lt.2 h.le, not_lt.2 (le_of_lt hz)]
    refine ExtMillerWu.map_field hk hv (InteractingSLE.WangWu.isGFFWithBoundaryData_congr (fun x _ => ?_) (N14_1.gff_boundary_shift a2 _))
    show (if x < 0 then IGBlueprint.lp (dual K) else -IGBlueprint.lp (dual K)) - π * chi (dual K) + π * chi (dual K) = if x < 0 then lam _ else -lam _
    rw [sub_add_cancel]; rfl
  have h2 := N48_1Fin.law_outPair (G := fun _ => (default : Curve)) hK0 measurable_const
  have h3 := congrArg (Measure.map Prod.fst) h2
  have h5 : Measurable fun g : HField => (g, N48_1Fin.pairG K (fun _ => (default : Curve)) g) :=
    measurable_id.prodMk (N48_1Fin.meas_pairG measurable_const)
  rw [Measure.map_map measurable_fst (N48_1Fin.meas_outPair measurable_const), Measure.map_map measurable_fst h5] at h3
  have h4 : (Prod.fst ∘ fun g : HField => (g, N48_1Fin.pairG K (fun _ => (default : Curve)) g)) = id := rfl
  rw [h4, Measure.map_id] at h3
  have h6 : Measurable fun f : HField => shift f (π * chi (dual K)) := N25_2.measurable_add_fld _
  rw [← h3, ← h1, Measure.map_map (measurable_fst.comp (N48_1Fin.meas_outPair measurable_const)) h6]
  rfl

/-- The law of the chord with its field. -/
theorem pair_big (hK : 4 < K) {J : Measure HField} (hJ : J = (gapHeights (dual K)).law) :
    J.map (fun f => (graphPath K (criticalPair K) (sgn K f), sgn K f)) = paired K (criticalPair K) := by
  have hK0 : 0 < K := by linarith
  have hw : (criticalPair K).ordered := N3_2.ordered_adj _ _
  have hF := N15_6.fieldGraph_graphPath hK0 hw
  have hm2 : Measurable fun g : HField => (graphPath K (criticalPair K) g, g) := hF.1.prodMk measurable_id
  have h4 : J.map (fun f => (graphPath K (criticalPair K) (sgn K f), sgn K f)) =
      ((criticalPair K).field K).map fun g => (graphPath K (criticalPair K) g, g) := by
    rw [hJ, ← law_big hK, Measure.map_map hm2 (meas_sgn K)]; rfl
  rw [h4, ← N4_1.paired_snd' hK0 hw, Measure.map_map hm2 measurable_snd]
  refine (Measure.map_congr (g := id) (hF.2.mono fun x hx => ?_)).trans Measure.map_id
  exact Prod.ext hx rfl

/-- **The chord of a gap covers both rays in order**, for every `K > 4`. -/
theorem chd_big (hK : 4 < K) : ∀ᵐ f ∂(gapHeights (dual K)).law, Chd (graphPath K (criticalPair K) (sgn K f)) := by
  have hK0 : 0 < K := by linarith
  have hw : (criticalPair K).ordered := N3_2.ordered_adj _ _
  have hc : -2 < crit K := by unfold crit; linarith
  have hfl : (criticalPair K).filling K := ⟨N7_1.legal_adj hc hc, fun s r hr => by
    unfold criticalPair
    rw [N5_3Fin.cum_adjacent _ _ s hr]; cases s <;> exact le_rfl⟩
  have h1 : ∀ᵐ g ∂(criticalPair K).field K, Chd (graphPath K (criticalPair K) g) := by
    have h2 := N19_1Cor.fill_facts hK hfl
    rw [show chordal K (criticalPair K) = (paired K (criticalPair K)).map Prod.fst from (N15_6.paired_fst hK0 hw).symm] at h2
    have hF := N15_6.fieldGraph_graphPath hK0 hw
    have h5 : (paired K (criticalPair K)).map Prod.fst = ((criticalPair K).field K).map (graphPath K (criticalPair K)) := by
      rw [← N4_1.paired_snd' hK0 hw, Measure.map_map hF.1 measurable_snd]
      exact Measure.map_congr (hF.2.mono fun x h => h.symm)
    rw [h5] at h2
    exact (ae_of_ae_map hF.1.aemeasurable h2).mono fun g hg => N48_4Fin.chd_of_facts hg
  rw [← law_big hK] at h1
  exact ae_of_ae_map (meas_sgn K).aemeasurable h1

/-- The walls of one field and the chord of its strip, with the order on the two rays. -/
structure Two (K : ℝ) (p : Seed) (g : PlaneField) : Prop extends One K p g where
  chd : ∀ l : Lens, l.occupied p (sectorWalls p g) → l.scaled → Chd (crd K p g l)

/-- **Almost every field**, in the stored section and in the section of the lower wall. -/
theorem two_ae (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, Two K p x.rep ∧ Two K p (sectorField p x) := by
  have hK4 : 4 < K := hp.1
  have hq : ∀ᵐ f ∂(gapHeights p.q).law, ChordOK K (gchord K f) := by
    rw [show p.q = dual K from hp.2.1]
    exact N42_4Fin.chordStep K hK4
  have hq' : ∀ᵐ f ∂(gapHeights p.q).law, Chd (graphPath K (criticalPair K) (sgn K f)) := by
    rw [show p.q = dual K from hp.2.1]
    exact chd_big hK4
  filter_upwards [N46_3Fin.one_ae hp, N48_6Fin.shf_ae hp, N42_4Fin.lawStep K p _ hp hq, N42_4Fin.lawStep K p _ hp hq'] with x a1 a2 a4 a5
  obtain ⟨m, hm⟩ := sector_shift p x
  obtain ⟨b1, b2⟩ := a2 m
  have hw : walls p x = sectorWalls p (shift x.rep (m * p.r)) := by rw [← hm]; rfl
  rw [hw, hm] at a4 a5
  refine ⟨⟨a1, fun l h1 h2 => ?_⟩, ?_⟩
  · rw [← N48_6Fin.crd_shf a1.shape h1 m x.rep]
    exact a5 _ (occ_shf a1.shape b1 b2 h1) ((scaled_dl (j := m)).2 h2)
  · rw [hm]
    exact ⟨⟨shape_shf a1.shape b1 b2, a1.str.deck b1 b2, a4⟩, a5⟩

/-- **The conditional law from eight on.** -/
theorem kerStep : KerStep := by
  intro K p hK hp
  have hK4 : 4 < K := hp.1
  have hK0 : 0 < K := by linarith
  have hr := N21_2.seed_r_pos hp.2.2.1
  have := N40_4Fin.prob_wp hp
  obtain ⟨J, h1, h2⟩ := N40_4Fin.fieldStep K p hp
  obtain ⟨κ, hκ, he, -⟩ := N40_4Fin.exists_cl h1
  refine ⟨J, h1, ?_⟩
  have h4 := N40_4Fin.trans_ae h1 (N40_4Fin.stdAe_wp hr) (N40_4Fin.std_walls hp h1.1)
    (q := fun d h => sectorWalls p h = d ∧ Two K p h) ((two_ae hp).mono fun x hx => ⟨rfl, hx.2⟩)
  filter_upwards [h2, h4, he] with d a1 a2 a3
  have hpr : IsProbabilityMeasure (J d) := a3 ▸ inferInstance
  obtain ⟨h, e, H⟩ := a2.exists
  obtain ⟨o1, o2⟩ := H.lens
  have hG := H.shape.2.2.2.2.2.1 hK
  have hdom := N46_3Fin.dom_full hG.2 o1.1
  rw [e] at o1 o2 hdom
  have hm : Measurable fun f : HField => (graphPath K (criticalPair K) (sgn K f), sgn K f) :=
    ((N15_6.fieldGraph_graphPath hK0 (N3_2.ordered_adj _ _)).1.comp (meas_sgn K)).prodMk (meas_sgn K)
  obtain ⟨m1, m2⟩ := a1.2 _ o1
  refine ⟨o1, o2, hdom, ⟨hm.comp_aemeasurable m1, ?_⟩, ?_⟩
  · refine (AEMeasurable.map_map_of_aemeasurable hm.aemeasurable m1).symm.trans ?_
    exact pair_big hK4 (by rw [m2, hp.2.1])
  · filter_upwards [a2] with h' ⟨e', H'⟩
    refine ⟨by rw [← e']; rfl, ?_⟩
    rw [H'.trace hK, ← e']
    exact (N46_3Fin.packed_adm H'.str.la H'.str.lc).symm

end IGBlueprint.Lib.N53_5Fin
