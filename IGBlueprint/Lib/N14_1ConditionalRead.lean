import IGBlueprint.Lib.N14_1ShoreRead
import IGBlueprint.Lib.N14_1Given
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.S04Path

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- A concrete realization of a joint law has its given conditional, with
the same conditioning and output coordinates. -/
theorem given_of_pair_law {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {F : Ω → X} {G : Ω → Y} (hF : Measurable F) (hG : Measurable G)
    {Q : Measure (X × Y)} (hl : P.map (fun ω => (F ω,G ω)) = Q)
    {K : X → Measure Y} (hK : Given Q Prod.fst Prod.snd K) :
    Given P F G K := by
  let Φ := fun ω => (F ω,G ω)
  have hΦ : Measurable Φ := hF.prodMk hG
  have hm : Q.map Prod.fst = P.map F := by
    rw [← hl,Measure.map_map measurable_fst hΦ]
    rfl
  refine ⟨hF.aemeasurable,hG.aemeasurable,hm ▸ hK.2.2.1,hm ▸ hK.2.2.2.1,?_⟩
  intro A B hA hB
  have he := hK.2.2.2.2 A B hA hB
  have hAB : MeasurableSet {z : X × Y | z.1 ∈ A ∧ z.2 ∈ B} :=
    (measurable_fst hA).inter (measurable_snd hB)
  have hk' : AEMeasurable (fun z : X × Y => K z.1 B) Q :=
    (Measure.measurable_coe hB).comp_aemeasurable (hK.2.2.1.comp_measurable measurable_fst)
  have hk'' : AEMeasurable (fun z : X × Y => K z.1 B) (Q.restrict (Prod.fst ⁻¹' A)) :=
    hk'.mono_measure Measure.restrict_le_self
  rw [← hl,Measure.map_apply hΦ hAB,Measure.restrict_map hΦ (measurable_fst hA)] at he
  rw [← hl,Measure.restrict_map hΦ (measurable_fst hA)] at hk''
  rw [lintegral_map' hk'' hΦ.aemeasurable] at he
  exact he

/-- Disintegrating the left marginal coupling supplies the physical pocket
field law given the actual left graph. -/
theorem given_left_graph_field {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) :
    ∃ K : Curve → Measure HField,
      Given ((w.more 0 2).field k) (pathL k w) id K ∧
      ∀ᵐ c ∂chordal k (w.more 0 2), PocketFields k (w.more 0 2) c (K c) := by
  have hwL := legal_more' hw le_rfl zero_le_two
  obtain ⟨K,hK,hp⟩ := (n4_5 k (w.more 0 2) hk (N5_2.ready_of_legal hwL)).2.1
  have hpath := pathOf_left hk.1 hw.1
  have hm : (paired k (w.more 0 2)).map Prod.fst = chordal k (w.more 0 2) :=
    N15_6.paired_fst hk.1 hwL.1
  exact ⟨K,given_of_pair_law (measurable_pathL hk.1 hw.1) measurable_id hpath.2 hK,hm ▸ hp⟩

/-- In the other order the conditioned field is the regular field of the
actual right graph, with the prescribed global height shift already made. -/
theorem given_right_graph_field {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) :
    ∃ K : Curve → Measure HField,
      Given ((w.more 0 2).field k) (pathR k w) (fun H => shift H (-(2*lam k))) K ∧
      ∀ᵐ c ∂chordal k (w.more 2 0), PocketFields k (w.more 2 0) c (K c) := by
  have hwR := legal_more' hw zero_le_two le_rfl
  obtain ⟨K,hK,hp⟩ := (n4_5 k (w.more 2 0) hk (N5_2.ready_of_legal hwR)).2.1
  have hpath := pathOf_right hk.1 hw.1
  have hm : (paired k (w.more 2 0)).map Prod.fst = chordal k (w.more 2 0) := N15_6.paired_fst hk.1 hwR.1
  exact ⟨K,given_of_pair_law (measurable_pathR hk.1 hw.1) (measurable_shift_c _) hpath.2 hK,hm ▸ hp⟩

/-- The actual global and pocket graph identification under the conditional
field law suffices to obtain the right resampling clause. The exact same
argument applies to legal non-raywise words at four. -/
theorem pair_given_right_of_pocket_graph {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    {K : Curve → Measure HField}
    (hK : Given ((w.more 0 2).field k) (pathL k w) id K)
    (hfields : ∀ᵐ c ∂chordal k (w.more 0 2), PocketFields k (w.more 0 2) c (K c))
    (hgraph : ∀ᵐ c ∂chordal k (w.more 0 2), ∀ p : Pocket, p.ofChord c → p.side = .right →
      ∀ᵐ H ∂K c, pathR k w H =
        (graphPath k (⟨[],w.rechart p.chart .right⟩ : Word)
          (p.inPocket k (shift H (-(2*lam k))))).map p.chart) :
    Given (pairLaw k w) Prod.fst Prod.snd (fun x => shoreLaw k w x (alongRay .right) false true) := by
  have hL := measurable_pathL hk.1 hw.1
  have hR := measurable_pathR hk.1 hw.1
  have hmap : ((w.more 0 2).field k).map (pathL k w) = chordal k (w.more 0 2) := by
    rw [← (pair_marginals hk.1 hw.1).1,pairLaw,Measure.map_map measurable_fst (hL.prodMk hR)]
    rfl
  have hP := hK.2.2.2.1
  rw [hmap] at hP
  have hG := N29_2.given_comp_output hK hR
  have he : ∀ᵐ c ∂chordal k (w.more 0 2), (K c).map (pathR k w) =
      shoreLaw k w c (alongRay .right) false true := by
    filter_upwards [hfields,hgraph,hP,ae_left_path hk hw] with c hf hg hp hc
    letI := hp
    obtain ⟨p,hp',hs,_,_,a,ha,he⟩ := betweenChart_right hc.1 hc.2.1
    have hv := right_pocket_word hw hc.1 hc.2.1 hp' hs
    have hlaw := right_pocket_graphLaw hk.1 hw hc.1 hc.2.1 hf hp' hs
    have hshore := right_shoreLaw_of_read hk.1 hw.1 hc.1 hc.2.1 hp' hs ha he hv.2
    exact (Measure.map_congr (hg p hp' hs)).trans (hlaw.2.trans hshore.symm)
  have hG' := given_kernel_congr hG (by rw [hmap]; exact he)
  exact given_map (hL.prodMk hR) measurable_fst measurable_snd hG'

/-- The reverse order uses the conditional law of the already shifted field
and adds two lambda when reconstructing the left path. -/
theorem pair_given_left_of_pocket_graph {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    {K : Curve → Measure HField}
    (hK : Given ((w.more 0 2).field k) (pathR k w) (fun H => shift H (-(2*lam k))) K)
    (hfields : ∀ᵐ c ∂chordal k (w.more 2 0), PocketFields k (w.more 2 0) c (K c))
    (hgraph : ∀ᵐ c ∂chordal k (w.more 2 0), ∀ p : Pocket, p.ofChord c → p.side = .left →
      ∀ᵐ H ∂K c, pathL k w (shift H (2*lam k)) =
        (graphPath k (⟨w.rechart p.chart .left,[]⟩ : Word)
          (p.inPocket k (shift H (2*lam k)))).map p.chart) :
    Given (pairLaw k w) Prod.snd Prod.fst (fun y => shoreLaw k w (alongRay .left) y true false) := by
  have hL := measurable_pathL hk.1 hw.1
  have hR := measurable_pathR hk.1 hw.1
  have hmap : ((w.more 0 2).field k).map (pathR k w) = chordal k (w.more 2 0) := by
    rw [← (pair_marginals hk.1 hw.1).2,pairLaw,Measure.map_map measurable_snd (hL.prodMk hR)]
    rfl
  let T := fun H : HField => pathL k w (shift H (2*lam k))
  have hT : Measurable T := hL.comp (measurable_shift_c _)
  have hP := hK.2.2.2.1
  rw [hmap] at hP
  have hG := N29_2.given_comp_output hK hT
  have he : ∀ᵐ c ∂chordal k (w.more 2 0), (K c).map T =
      shoreLaw k w (alongRay .left) c true false := by
    filter_upwards [hfields,hgraph,hP,ae_right_path hk hw] with c hf hg hp hc
    letI := hp
    obtain ⟨p,hp',hs,_,_,a,ha,he⟩ := betweenChart_left hc.1 hc.2.1
    have hv := left_pocket_word hw hc.1 hc.2.1 hp' hs
    have hlaw := left_pocket_graphLaw hk.1 hw hc.1 hc.2.1 hf hp' hs
    have hshore := left_shoreLaw_of_read hk.1 hw.1 hc.1 hc.2.1 hp' hs ha he hv.2
    exact (Measure.map_congr (hg p hp' hs)).trans (hlaw.2.trans hshore.symm)
  have hG' := given_kernel_congr hG (by rw [hmap]; exact he)
  have hT' : T ∘ (fun H => shift H (-(2*lam k))) = pathL k w := by
    funext H
    change pathL k w (shift (shift H (-(2*lam k))) (2*lam k)) = pathL k w H
    rw [N25_2Pin.shift_shift,neg_add_cancel,N25_2Pin.shift_zero]
  rw [hT'] at hG'
  exact given_map (hL.prodMk hR) measurable_snd measurable_fst hG'

end IGBlueprint.Lib.N14_1
