import IGBlueprint.Lib.N80_5FinFasShf
import IGBlueprint.Lib.N80_5FinJnExc5
import IGBlueprint.Lib.N26_1GeometricRead

/-!
# Node 80.5: the exterior exit law of the turned ray and the shifted field (for `ExteriorExitFromF`)

* `turned`: turning the driver by whole turns, history by history, keeps the premises on the ray.
* `prescription_shift`: from the Markov clause for `(a, H)` with mean `m`, where `N + g` is grounded for `m + g`, the law of
  `(a, H + g)` has the exterior form of 22.1 with mean `m + g`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N80_5FinFas

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5
open scoped NNReal ENNReal Real Classical

/-- The premises on the ray do not read the lift of the driver. -/
theorem turned {e : PlaneRay} {V : Window} (n : ℤ) (h : e.stoppedAt V ∧ e.canonicalTo (e.exitTime V)) :
    (e.addIndex n).stoppedAt V ∧ (e.addIndex n).canonicalTo ((e.addIndex n).exitTime V) := by
  refine ⟨⟨h.1.1, h.1.2.1, ?_⟩, N26_1.geometricTo_addIndex h.2.1 n, N26_1.passiveTo_addIndex h.2.2 n⟩
  show (e.exitRay V).addIndex n = e.addIndex n
  rw [h.1.2.2]

theorem prescription_shift {Ω : Type} [MeasurableSpace Ω] {U V : Window} (q : Seed) (P : Measure Ω) [IsProbabilityMeasure P]
    {a : Ω → PlaneRay} {H : Ω → Fld U} {m g : ℂ → ℝ} (ha : AEMeasurable a P) (hH : Measurable H)
    (hU : properData U m) (hg : Harmonic (points U) g) (hG : GFF P H m)
    (hpath : ∀ᵐ r ∂P.map a, r.stoppedAt V ∧ r.admissibleTo (r.exitTime V) ∧ (q.ρ = 0 → r.passiveTo (r.exitTime V)))
    (hmarkov : ∀ τ, exitStop V (P.map fun x => (a x, H x)) τ → ∃ N : ExitPair U → Fld U,
      (∀ᵐ y ∂P.map fun x => (a x, H x), y.1.grounded q (fun z => m z + g z) (τ y.1) (N y + regular U g)) ∧
      GreenGivenOn (P.map fun x => (a x, H x)) (readSigma (P.map fun x => (a x, H x)) (stopRead τ)) Prod.snd N
        (fun y => points U \ y.1.trace (τ y.1)) (fun y => y.1.exterior (τ y.1))) :
    ∃ J : Measure (ExitPair U), properData U (fun z => m z + g z) ∧ ExteriorPrescription q (fun z => m z + g z) V J ∧
      J.map (fun y => rayQ y.1) = P.map (fun x => rayQ (a x)) := by
  have hpair : AEMeasurable (fun x => (a x, H x)) P := ha.prodMk hH.aemeasurable
  have hUg : properData U (fun z => m z + g z) :=
    ⟨hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1, InnerProductSpace.HarmonicOnNhd.add hU.2.2.2.2 hg⟩
  have hmi : LocallyIntegrableOn m (points U) := N22_1Fin.locallyIntegrableOn_of_proper hU
  have hgi : LocallyIntegrableOn g (points U) :=
    ContinuousOn.locallyIntegrableOn (fun z hz => (hg z hz).1.continuousAt.continuousWithinAt) U.isOpen.measurableSet
  set J₀ := P.map fun x => (a x, H x) with hJ₀
  have hJ₀p : IsProbabilityMeasure J₀ := (Measure.isProbabilityMeasure_map_iff hpair).2 inferInstance
  set S := shiftEquiv (U := U) (regular U g) with hS
  have hSm := S.measurable
  have hfst₀ : J₀.map Prod.fst = P.map a := by
    rw [hJ₀, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpair]; rfl
  have hfst : (J₀.map S).map Prod.fst = P.map a := by
    rw [Measure.map_map measurable_fst hSm, ← hfst₀]; rfl
  have hsnd : (J₀.map S).map Prod.snd = P.map (fun x => H x + regular U g) := by
    rw [Measure.map_map measurable_snd hSm, hJ₀,
      AEMeasurable.map_map_of_aemeasurable (measurable_snd.comp hSm).aemeasurable hpair]; rfl
  have hrayQ : Measurable rayQ := Measurable.of_eval fun r => N22_1Fin.measurable_rayη (r : ℝ)
  refine ⟨J₀.map S, hUg, ⟨?_, ?_, fun τ hτ => ?_⟩, ?_⟩
  · exact N22_1Fin.gff_map (hmi.add hgi) (gff_shift hmi hgi hG)
      ((Measure.isProbabilityMeasure_map_iff hSm.aemeasurable).2 hJ₀p) measurable_snd hsnd
  · rw [← hfst] at hpath
    exact ae_of_ae_map measurable_fst.aemeasurable hpath
  · have hτ₀ : exitStop V J₀ τ := by
      refine ⟨?_, S.measurableEmbedding.ae_map_iff.1 hτ.2⟩
      rw [hfst₀, ← hfst]; exact hτ.1
    obtain ⟨N, hN, hgr⟩ := hmarkov τ hτ₀
    refine ⟨fun y => N (y.1, y.2 - regular U g) + regular U g, S.measurableEmbedding.ae_map_iff.2 ?_,
      greenGivenOn_shift J₀ (regular U g) τ N hgr⟩
    filter_upwards [hN] with y hy
    show y.1.grounded q _ (τ y.1) (N (y.1, y.2 + regular U g - regular U g) + regular U g)
    rw [add_sub_cancel_right]
    exact hy
  · show (J₀.map S).map (rayQ ∘ Prod.fst) = _
    rw [← Measure.map_map hrayQ measurable_fst, hfst,
      AEMeasurable.map_map_of_aemeasurable hrayQ.aemeasurable ha]
    rfl

end IGBlueprint.Lib.N80_5FinFas

end
