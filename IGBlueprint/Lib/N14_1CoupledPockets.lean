import IGBlueprint.Lib.N14_1PocketClosure
import IGBlueprint.Lib.N14_1InitialCoupling

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

attribute [local instance] CurveBorel.sphMetric

/-- The initial extension is legal and raywise for both marginal words. -/
theorem initial_word_raywise {w : Word} (hw : w.legal) :
    let v := Word.adjacent (w.cum .left 0) (w.cum .right 0)
    v.legal ∧ Raywise (v.more 0 2) ∧ Raywise (v.more 2 0) := by
  intro v
  have hV : v.legal := N7_1.legal_adj (hw.2 .left 0 le_rfl) (hw.2 .right 0 le_rfl)
  have hv : Raywise v := by
    intro s r hr
    cases s
    · rw [show v.cum .left r = w.cum .left 0 from N7_1.cum_adj_left _ _ hr,
        show v.cum .left 0 = w.cum .left 0 from N7_1.cum_adj_left _ _ le_rfl]
    · rw [show v.cum .right r = w.cum .right 0 from N7_1.cum_adj_right _ _ hr,
        show v.cum .right 0 = w.cum .right 0 from N7_1.cum_adj_right _ _ le_rfl]
  exact ⟨hV,(raywise_more_iff v 0 2).2 hv,(raywise_more_iff v 2 0).2 hv⟩

/-- Every chart of the true free-side pocket is based at the common physical
root, and its domain has the same local closure as any chart of the free-side
pocket of a matched holder. -/
theorem common_pocket_closure_of_cap {c d : Curve} (hc : N4_5I.Good c) (hd : N4_5I.Good d)
    {side : Side} (havc : Disjoint c.realTrace side.ray) (havd : Disjoint d.realTrace side.ray)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hpre : c.through (N6_3Nest.semiCap ρ).edge.trace = d.through (N6_3Nest.semiCap ρ).edge.trace)
    {p q : Pocket} (hp : p.ofChord c) (hq : q.ofChord d) (hps : p.side = side) (hqs : q.side = side) :
    ∃ ε > 0, closure (onSphere p.dom) ∩ ball (pt 0) ε =
      closure (onSphere q.dom) ∩ ball (pt 0) ε := by
  have hp0 : p.entry = pt 0 := by
    unfold Pocket.entry
    rw [hp.2.2.2.2.1.1.2.1,(first_last hc.1 hc.2.1 hc.2.2.1 hp (hps ▸ havc)).1,hc.2.1]
  have hq0 : q.entry = pt 0 := by
    unfold Pocket.entry
    rw [hq.2.2.2.2.1.1.2.1,(first_last hd.1 hd.2.1 hd.2.2.1 hq (hqs ▸ havd)).1,hd.2.1]
  have hbase := (base_eq hc havc hp hps).trans (base_eq hd havd hq hqs).symm
  obtain ⟨r,hr,htr⟩ := exists_common_trace_of_semiCap hc.1 hd.1
    ⟨hc.2.1,hc.2.2.1,hc.2.2.2.1⟩ ⟨hd.2.1,hd.2.2.1,hd.2.2.2.1⟩ hρ hpre
  exact exists_common_pocket_closure hp hq hp0 hq0 hbase hr htr

/-- The original and raywise extensions can be sampled jointly so that
both actual local fields and graph openings agree, and the true pockets
of both possible holder lines share their physical closure at the root.
The closure equality holds for every choice of the pocket charts. -/
theorem exists_initial_pair_common_pockets {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) :
    let v := Word.adjacent (w.cum .left 0) (w.cum .right 0)
    ∃ ρ > 0, let N := N6_3Nest.semiNest ρ
      ∃ J : Measure (HField × HField), IsProbabilityMeasure J ∧
        J.map Prod.fst = (w.more 0 2).field k ∧ J.map Prod.snd ≪ (v.more 0 2).field k ∧
        ∀ᵐ z ∂J, restrictField N.middle.inside z.1 = restrictField N.middle.inside z.2 ∧
          (pathL k w z.1).through N.inner.edge.trace = (pathL k v z.2).through N.inner.edge.trace ∧
          (pathR k w z.1).through N.inner.edge.trace = (pathR k v z.2).through N.inner.edge.trace ∧
          (∀ p q : Pocket, p.ofChord (pathL k w z.1) → q.ofChord (pathL k v z.2) →
            p.side = .right → q.side = .right → ∃ ε > 0,
              closure (onSphere p.dom) ∩ ball (pt 0) ε = closure (onSphere q.dom) ∩ ball (pt 0) ε) ∧
          (∀ p q : Pocket, p.ofChord (pathR k w z.1) → q.ofChord (pathR k v z.2) →
            p.side = .left → q.side = .left → ∃ ε > 0,
              closure (onSphere p.dom) ∩ ball (pt 0) ε = closure (onSphere q.dom) ∩ ball (pt 0) ε) := by
  intro v
  obtain ⟨ρ,hρ,J,hJ,hμ,hν,hobs⟩ := exists_initial_pair_coupling hk hw
  have hv : v.legal := (initial_word_raywise hw).1
  have hFw := (measurable_pathL hk.1 hw.1).prodMk (measurable_pathR hk.1 hw.1)
  have hFv := (measurable_pathL hk.1 hv.1).prodMk (measurable_pathR hk.1 hv.1)
  have hwP := ae_of_ae_map hFw.aemeasurable (ae_pair_pockets hk hw)
  have hvP := ae_of_ae_map hFv.aemeasurable (ae_pair_pockets hk hv)
  have hwJ := ae_of_ae_map measurable_fst.aemeasurable (hμ.symm ▸ hwP)
  have hvJ := ae_of_ae_map measurable_snd.aemeasurable (hν.ae_le hvP)
  refine ⟨ρ,hρ,J,hJ,hμ,hν,?_⟩
  filter_upwards [hobs,hwJ,hvJ] with z hobs hwP hvP
  obtain ⟨hfield,hL,hR⟩ := hobs
  refine ⟨hfield,hL,hR,?_,?_⟩
  · intro p q hp hq hps hqs
    exact common_pocket_closure_of_cap hwP.1.1 hvP.1.1 hwP.1.2.1 hvP.1.2.1 hρ hL hp hq hps hqs
  · intro p q hp hq hps hqs
    exact common_pocket_closure_of_cap hwP.2.1 hvP.2.1 hwP.2.2.1 hvP.2.2.1 hρ hR hp hq hps hqs

end IGBlueprint.Lib.N14_1
