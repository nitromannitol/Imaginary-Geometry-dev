import IGBlueprint.Lib.N77_3FinCmp
import IGBlueprint.Lib.N77_3FinFirstAcc
import IGBlueprint.Lib.N13_1FinRat

/-!
# Node 77.3: the chart of the retained paths is unique up to a dilation

`tip_local`: near the interior tip of a simple path, the complement of the path is locally connected.
`Dom.law`: two charts for the same retained paths give the same law of the chord without weights.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N77_3Fin

open IGBlueprint
open IGBlueprint.Lib.N13_1Fin (Sem Fine)
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The retained paths of a pair with different interior tips. -/
structure Tips (z : Curve × Curve) : Prop where
  simple : z.1.Simple
  tip : z.1.finish ∈ half
  off : pole ∉ z.1.trace
  apart : z.1.finish ∉ z.2.trace

namespace Sup

/-- **Local connectedness at the tip.** -/
theorem tip_local {b : Curve} {R : Set Sph} (hs : b.Simple) (hb : b.finish ∈ half) (hbp : pole ∉ b.trace)
    (hR : IsClosed R) (hbR : b.finish ∉ R) : ∃ O, IsOpen O ∧ b.finish ∈ O ∧
      ∀ p ∈ O \ (b.trace ∪ R), ∀ q ∈ O \ (b.trace ∪ R),
        ∃ D, IsPreconnected D ∧ D ⊆ half \ (b.trace ∪ R) ∧ p ∈ D ∧ q ∈ D := by
  have hne : ∀ t ∈ unitInterval, b.run t ≠ pole := fun t ht e => hbp ⟨t, ht, e⟩
  have hval : ∀ q : Sph, q ≠ pole → pt (value q) = q := fun q hq => N17_2Chart.pt_value hq
  have hfm : b.finish ∈ b.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  set t₀ := value b.finish with ht₀
  have e₀ : pt t₀ = b.finish := hval _ fun e => hbp (e ▸ hfm)
  have ht₀H : t₀ ∈ H := mem_half.1 (e₀ ▸ hb)
  have harc : N59_2Fin.TipArc b.finiteTrace t₀ (fun u => value (b.run u)) ∅ := by
    refine ⟨isCompact_empty, fun u hu => ?_, fun u hu v hv e => hs hu hv ?_, rfl, ?_, fun r _ => id⟩
    · exact ((N4_5.continuousAt_value (hne u hu)).comp (N17_2Window.continuous_run b).continuousAt).continuousWithinAt
    · rw [← hval _ (hne u hu), ← hval _ (hne v hv)]; exact congrArg pt e
    · rw [empty_union]
      ext z
      constructor
      · rintro ⟨u, hu, e⟩; exact ⟨u, hu, by show value (b.run u) = z; rw [e]; rfl⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, (hval _ (hne u hu)).symm⟩
  have ho : IsOpen (pt ⁻¹' Rᶜ ∩ H) := (hR.isOpen_compl.preimage OnePoint.continuous_coe).inter N1_1.isOpen_H
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 ho t₀ ⟨by show pt t₀ ∈ Rᶜ; rw [e₀]; exact hbR, ht₀H⟩
  obtain ⟨δ', hδ', hδδ, hc⟩ := harc.local_conn hδ
  refine ⟨pt '' ball t₀ δ', OnePoint.isOpenMap_coe _ isOpen_ball, ⟨t₀, mem_ball_self hδ', e₀⟩, ?_⟩
  rintro _ ⟨⟨u', hu', rfl⟩, hu⟩ _ ⟨⟨v', hv', rfl⟩, hv⟩
  have hu2 : u' ∉ b.finiteTrace := fun h => hu (.inl h)
  have hv2 : v' ∉ b.finiteTrace := fun h => hv (.inl h)
  set C := connectedComponentIn (ball t₀ δ \ b.finiteTrace) u' with hC
  have hCs : C ⊆ ball t₀ δ \ b.finiteTrace := connectedComponentIn_subset _ _
  have huC : u' ∈ C := mem_connectedComponentIn ⟨ball_subset_ball hδδ hu', hu2⟩
  refine ⟨pt '' C, isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn, ?_,
    ⟨u', huC, rfl⟩, ⟨v', hc _ ⟨hu', hu2⟩ _ ⟨hv', hv2⟩, rfl⟩⟩
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨mem_half.2 (hδO (hCs hz).1).2, fun h => h.elim (hCs hz).2 (hδO (hCs hz).1).1⟩

theorem trace_shut (c : Curve) : IsClosed c.trace := (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed

end Sup

open Sup

variable {z : Curve × Curve} {ψ φ : SphereMap}

theorem Dom.sub (h : Dom z ψ) : ψ '' half ⊆ half \ kept z := by
  obtain ⟨p, -, e⟩ := h.comp
  rw [e]; exact connectedComponentIn_subset _ _

/-- The two charts have the same image. -/
theorem Dom.image_eq (hz : Tips z) (h : Dom z ψ) (h' : Dom z φ) : ψ '' half = φ '' half := by
  obtain ⟨O, hO, hbO, hc⟩ := tip_local hz.simple hz.tip hz.off (trace_shut z.2) hz.apart
  have near : ∀ {χ : SphereMap}, Dom z χ → ∃ y ∈ χ '' half, y ∈ O \ kept z := by
    intro χ hχ
    have h4 : χ ⁻¹' O ∈ 𝓝[closure half] (pt 0) :=
      (hχ.fine.cont _ pt_zero_mem).tendsto (by rw [hχ.zero]; exact hO.mem_nhds hbO)
    obtain ⟨O', hO', heO, hsub⟩ := mem_nhdsWithin.1 h4
    obtain ⟨y, hyO, hy⟩ := mem_closure_iff.1 pt_zero_mem O' hO' heO
    exact ⟨χ y, ⟨y, hy, rfl⟩, hsub ⟨hyO, subset_closure hy⟩, (hχ.sub ⟨y, hy, rfl⟩).2⟩
  obtain ⟨y, hy, hyO⟩ := near h
  obtain ⟨y', hy', hyO'⟩ := near h'
  obtain ⟨D, d1, d2, d3, d4⟩ := hc y hyO y' hyO'
  obtain ⟨p, -, e⟩ := h.comp
  obtain ⟨p', -, e'⟩ := h'.comp
  rw [e] at hy
  rw [e'] at hy'
  rw [e, e', connectedComponentIn_eq hy, connectedComponentIn_eq hy']
  exact (connectedComponentIn_eq (d1.subset_connectedComponentIn d3 d2 d4))

/-- **The law does not depend on the chart.** -/
theorem Dom.law {k : ℝ} (hk : 0 < k) (hz : Tips z) (h : Dom z ψ) (h' : Dom z φ) :
    inChart ψ (chordal k .bare) = inChart φ (chordal k .bare) := by
  have h1 : ChordChart φ (ψ '' half) (ψ (pt 0)) (ψ pole) := by
    rw [h.image_eq hz h', h.zero, h.inf, ← h'.zero, ← h'.inf]
    exact h'.fine.cht
  obtain ⟨a, ha, he⟩ := h.fine.unique h1
  exact (N13_1Fin.chart_scale hk N1_3.ordered_bare ha h.fine.cont he).symm

/-- The null events do not depend on the chart. -/
theorem Dom.ae {k : ℝ} (hk : 0 < k) (hz : Tips z) (h : Dom z ψ) (h' : Dom z φ) {N : Set Curve} (hN : MeasurableSet N) :
    (∀ᵐ x ∂chordal k .bare, x.map ψ ∈ N) ↔ ∀ᵐ x ∂chordal k .bare, x.map φ ∈ N := by
  have m1 := N14_1.aemeasurable_map_chordal hk N1_3.ordered_bare h.fine.cont
  have m2 := N14_1.aemeasurable_map_chordal hk N1_3.ordered_bare h'.fine.cont
  rw [← ae_map_iff (p := fun y => y ∈ N) m1 hN, ← ae_map_iff (p := fun y => y ∈ N) m2 hN]
  have := h.law hk hz h'
  unfold inChart at this
  rw [this]

end IGBlueprint.Lib.N77_3Fin
