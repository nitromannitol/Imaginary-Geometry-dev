import IGBlueprint.Lib.N47_4FinVDen

/-!
# Node 47.4: the dictionary of the first hits is dense along its programs

`dic_dense` (deterministic): if the chart of the log extends continuously and the runs of all programs are good, the dictionary is dense.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_3Fin
open IGBlueprint.Lib.N40_1Fin (ds al_iff)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {k : ℝ} {b : Steps} {F : SphereMap} {D : HitBook} {L : WordLog} {h : HField}

theorem dic_dense (hF : ContinuousOn F (closure half)) (hi : InjOn F (closure half)) (hm : MapsTo F half disc) (hL : US (logG F L))
    (hP : ∀ (l : List (angs × ℕ)) (ψ : angs), Path k b (PL l ψ D F L) h) : (dic L F D).dense (s0 k b h) k angs := by
  intro p hp hav θ hθ hr u v huv hv
  obtain ⟨l, rfl⟩ := list_ds hp
  obtain ⟨h1, h2⟩ := sim_run (ψ := ⟨θ, hθ⟩) (al_iff.2 hav) le_rfl
  rw [List.take_length] at h1 h2
  have hPl := hP l ⟨θ, hθ⟩
  set c := (s0 k b h).run k (ds (dic L F D) l) with hc
  have hst := hPl.st l.length
  have hla := hPl.launch l.length _ (by rw [h1]; exact pl_last) (by rw [h1]; exact hr)
  have hmv := mv_run hPl l.length (by rw [h1]; exact h2)
  rw [h1] at hst hla hmv
  have hgeo : Geo c.chart c.past := (hst.live h2).1.geo
  have hreg : Reg (c.turn k θ) (c.strand k θ) := hla.ok.reg
  obtain ⟨Γ, hΓ, hΓe⟩ := hL.ext (continuous_logG (hF.mono subset_closure) L)
  have hc1 : ContinuousOn (Γ ∘ c.chart) (closure half) := hΓ.comp hgeo.cont hgeo.maps
  have hG : ∀ z : HP, logG F (L ++ c.record.map evr) z = (Γ ∘ c.chart) (pt z) := fun z => by
    have e1 : logG F (L ++ c.record.map evr) z = logG F L (mv (c.record.map evr) z) := by unfold logG; rw [mv_append]
    rw [e1, hΓe]
    exact congrArg Γ (hmv z)
  obtain ⟨q, s, a1, a2, a3⟩ := hit_dense (D := D) hreg hc1 hG (emb_logG hF hi _) (fun z => hm ⟨_, (mv _ z).2, rfl⟩) huv hv
  obtain ⟨n, hn⟩ := nm_surj (.inl q)
  have e : dic L F D θ n c.record (c.strand k θ) = s := by
    unfold dic
    rw [hn, ← a1]
    exact robT_eq (Γ := fun z => (Γ ∘ c.chart) (pt z)) (((tests_compact D (.inl q)).image OnePoint.continuous_coe).isClosed)
      (hc1.comp OnePoint.continuous_coe.continuousOn fun z hz => mem_cl hz) hG hreg.cont fun t => eta_im hreg t
  refine ⟨n, by rw [e]; exact a2, hr, ?_, ?_, ?_⟩
  · show 0 < dic L F D θ n c.record (c.strand k θ)
    rw [e]; exact bot_le.trans_lt a2.1
  · show dic L F D θ n c.record (c.strand k θ) < _
    rw [e]; exact a2.2.trans_le hv
  · show (c.strand k θ).η (dic L F D θ n c.record (c.strand k θ)).toNNReal ∈ _
    rw [e]; exact a3

end IGBlueprint.Lib.N47_4Fin
