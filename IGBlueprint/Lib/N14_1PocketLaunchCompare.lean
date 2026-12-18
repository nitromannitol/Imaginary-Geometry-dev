import IGBlueprint.Lib.N14_1ActualPocketLaunch
import IGBlueprint.S04Local

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N14_1
open IGBlueprint
attribute [local instance] CurveBorel.sphMetric

/-- A fixed pair of valid matched launches compares the actual graph
segments under any common observation law whose individual full fields
are absolutely continuous with respect to their respective word laws. -/
theorem launch_graph_agreement {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℝ} (hk : 0 < k) {N : Nest} (hN : N.valid) {A B : Launch}
    (hA : A.valid N) (hB : B.valid N) (hmatch : A.matchesOn N k B)
    {H H' : Ω → HField} (hH : AEMeasurable H P) (hH' : AEMeasurable H' P)
    (hP : P.map H ≪ A.word.field k) (hP' : P.map H' ≪ B.word.field k)
    (hfield : ∀ᵐ ω ∂P, A.localField N k (H ω) = B.localField N k (H' ω)) :
    ∀ᵐ ω ∂P, A.segment N (graphPath k A.word (H ω)) = B.segment N (graphPath k B.word (H' ω)) := by
  obtain ⟨_,G,hG,hAg,hBg⟩ := (n4_1 k hk).1 N A B hN hA hB hmatch
  have hread {C : Launch} (hC : C.valid N) (hCg : C.agreement N k G) :
      ∀ᵐ H ∂C.word.field k, G (C.localField N k H) = C.segment N (graphPath k C.word H) := by
    have hp := pathOf_graphPath hk hC.1.1 (hasLawOn_id (C.word.field k))
    have he := hCg.1
    rw [← hp.2] at he
    exact ae_of_ae_map hp.1 he
  have hL := ae_of_ae_map hH (hP.ae_le (hread hA hAg))
  have hR := ae_of_ae_map hH' (hP'.ae_le (hread hB hBg))
  filter_upwards [hL,hR,hfield] with ω hl hr hf
  rw [← hl,← hr,hf]

/-- Fixed common holder pockets with the actual legal words have equal
normalized graph launches at four under any joint conditional law with
the two prescribed absolutely continuous field marginals. Neither
independence nor joint absolute continuity of the pocket fields is needed. -/
theorem actual_pocket_graph_launch_at_four {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {c d : Curve} {p q : Pocket} (hc : N4_5I.Good c) (hd : N4_5I.Good d)
    (hp : p.ofChord c) (hq : q.ofChord d) (hs : p.side = q.side)
    (havc : Disjoint c.realTrace p.side.ray) (havd : Disjoint d.realTrace q.side.ray)
    {w v u u' : Word} (hu : u.legal) (hu' : u'.legal)
    (hread : p.readsWord w u 0) (hread' : q.readsWord v u' 0)
    (hwv : ∀ s, w.cum s 0 = v.cum s 0)
    {r β : ℝ} (hr : 0 < r) (hβ : 0 < β)
    (htrace : c.trace ∩ Metric.ball (pt 0) r = d.trace ∩ Metric.ball (pt 0) r)
    {H H' : Ω → HField} (hH : AEMeasurable (fun ω => p.inPocket 4 (H ω)) P)
    (hH' : AEMeasurable (fun ω => q.inPocket 4 (H' ω)) P)
    (hP : P.map (fun ω => p.inPocket 4 (H ω)) ≪ u.field 4)
    (hP' : P.map (fun ω => q.inPocket 4 (H' ω)) ≪ u'.field 4)
    (hfield : ∀ᵐ ω ∂P, restrictField (hCap β) (H ω) = restrictField (hCap β) (H' ω)) :
    let F := InverseOn q.chart (closure half) ∘ p.chart
    ∃ η > 0, ∃ a : ℂ → ℝ, let N := N6_3Nest.semiNest η
      N.valid ∧ (N37_3.idLaunch u).valid N ∧ (⟨u',F,a⟩ : Launch).valid N ∧
      ∀ᵐ ω ∂P, (N37_3.idLaunch u).segment N (graphPath 4 u (p.inPocket 4 (H ω))) =
        (⟨u',F,a⟩ : Launch).segment N (graphPath 4 u' (q.inPocket 4 (H' ω))) := by
  intro F
  obtain ⟨η,hη,a,hN,hA,hB,hmatch,hlocal⟩ := exists_actual_pocket_launch_at_four hc hd hp hq hs havc havd
    hu hu' hread hread' hwv hr hβ htrace
  refine ⟨η,hη,a,hN,hA,hB,launch_graph_agreement (by norm_num) hN hA hB hmatch hH hH' hP hP' ?_⟩
  filter_upwards [hfield] with ω hω
  exact hlocal (H ω) (H' ω) hω

end IGBlueprint.Lib.N14_1
