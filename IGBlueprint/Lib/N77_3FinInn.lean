import IGBlueprint.Lib.N77_3FinGeo
import IGBlueprint.Lib.DefectA03Arc

/-!
# Node 77.3: the path between two retained paths

`inner_iff`: read in the domain between the two retained paths, the rest of the second chord has the null events of the chord
without weights, on the event that it stays in the open half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N77_3Fin

open IGBlueprint
open IGBlueprint.Lib.N13_1Fin (Sem Fine kor_shut kor_zero kor_pole kor_half exch_half)
open IGBlueprint.Lib.N7_3Fin (map_facts)
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

namespace Sup

/-- Compositions of images. -/
theorem map_two {c : Curve} {h g : SphereMap} (hc : c.trace ⊆ closure half) (hh : Fine h) (hg : Fine g) :
    (c.map h).map g = c.map (g ∘ h) :=
  N17_2Chart.map_map half_compact half_compact hc hh.cont hh.maps hg.cont

theorem sub_rev {c : Curve} (hc : c.trace ⊆ closure half) : c.rev.trace ⊆ closure half := by
  rw [N14_1.trace_rev_eq]; exact hc

variable {k : ℝ}

theorem inner_iff (hk4 : flowing k) {b d : Curve} {U U' : Set Sph} {f h : SphereMap} (hf : Fine f) (hh : Fine h)
    (hU : IsComp (half \ b.trace) U) (hfU : ChordChart f U b.finish pole) (hdc : d.trace ⊆ closure half)
    (hU' : IsComp (half \ d.trace) U') (hhU : ChordChart h U' d.finish pole) {v : Word} (hv : v.legal)
    (h0 : ∀ s, v.cum s 0 = 0) (ht : ∀ s, v.total s = 0)
    (hX : ∀ᵐ X ∂chordal k v, ((X.map h).map (f ∘ exchange)).Simple ∧
      ((X.map h).map (f ∘ exchange)).trace ∩ kept (b, d.map (f ∘ exchange)) ⊆ {b.finish, (d.map (f ∘ exchange)).finish})
    {N : Set Curve} :
    (∀ᵐ X ∂chordal k v, ((X.map h).map (f ∘ exchange)).rev.openTrace ⊆ half → ((X.map h).map (f ∘ exchange)).rev ∈ N) ↔
      ∀ᵐ x ∂chordal k .bare, x.map (f ∘ exchange ∘ h ∘ exchange) ∈ N := by
  have hk : ordinary k := ⟨hk4.1, hk4.2.le⟩
  have hD := dom_make hf hh hU hfU hdc hU' hhU
  set g : SphereMap := f ∘ exchange with hg
  have hgf : Fine g := hf.comp Fine.exch
  have hG : Fine (g ∘ h) := hgf.comp hh
  have e0 : (g ∘ h) (pt 0) = (d.map g).finish := by
    rw [(map_facts hdc hgf.cont).2.1, Function.comp_apply, hhU.2.1]
  have e1 : (g ∘ h) pole = b.finish := by
    show f (exchange (h pole)) = _
    rw [hhU.2.2, N17_2Ends.exchange_pole, hfU.2.1]
  have hψ : ∀ p, (f ∘ exchange ∘ h ∘ exchange) (exchange p) = (g ∘ h) p := fun p => by
    show f (exchange (h (exchange (exchange p)))) = f (exchange (h p))
    rw [N3_2.exchange_exchange]
  -- the event that the path stays in the half-plane
  have hev : ∀ᵐ X ∂chordal k v, (((X.map h).map g).rev.openTrace ⊆ half ↔ X.openTrace ⊆ half) := by
    filter_upwards [hX, N5_3Fin.legal_good hk hv] with X hX1 hX2
    obtain ⟨a1, a2⟩ := hX1
    obtain ⟨b1, b2, b3, b4⟩ := hX2
    rw [DefectA03.openTrace_rev a1]
    rw [map_two b4 hh hgf] at a1 a2 ⊢
    obtain ⟨m1, m2, m3⟩ := map_facts b4 hG.cont
    constructor
    · intro h1 p hp
      have hpt := hp
      rw [N9_3Fin.openTrace_simple b1] at hpt
      have hpc : p ∈ closure half := b4 hpt.1
      have n0 : (g ∘ h) p ≠ (g ∘ h) (pt 0) := fun e => hpt.2 (.inl ((hG.sg p hpc _ kor_zero e).trans b2.symm))
      have n1 : (g ∘ h) p ≠ (g ∘ h) pole := fun e => hpt.2 (.inr ((hG.sg p hpc _ kor_pole e).trans b3.symm))
      have h2 : (g ∘ h) p ∈ (X.map (g ∘ h)).trace := m3 ▸ ⟨p, hpt.1, rfl⟩
      have h3 : (g ∘ h) p ∈ half := by
        refine h1 ?_
        rw [N9_3Fin.openTrace_simple a1, m1, m2, show X.start = pt 0 from b2, show X.finish = pole from b3]
        exact ⟨h2, fun h => h.elim n0 n1⟩
      have h4 : (g ∘ h) p ∉ kept (b, d.map g) := fun h => by
        rcases a2 ⟨h2, h⟩ with h | h
        · exact n1 (h.trans e1.symm)
        · exact n0 ((mem_singleton_iff.1 h).trans e0.symm)
      have h5 : exchange p ∈ half := by
        refine fine_up hD.fine hD.comp (Fine.exch.maps hpc) ?_
        rw [hψ]; exact ⟨h3, h4⟩
      have := Fine.exch.up h5
      rwa [N3_2.exchange_exchange] at this
    · intro h1
      rw [(open_map hG ⟨⟨b2, b3, b4⟩, b1, h1⟩).2.2.2]
      rintro _ ⟨p, hp, rfl⟩
      exact hG.up (h1 hp)
  have step1 : (∀ᵐ X ∂chordal k v, ((X.map h).map g).rev.openTrace ⊆ half → ((X.map h).map g).rev ∈ N) ↔
      ∀ᵐ X ∂chordal k v, X.openTrace ⊆ half → ((X.map h).map g).rev ∈ N :=
    eventually_congr (hev.mono fun X hX => by rw [hX])
  rw [step1, zero_iff hk hv h0 ht (P := fun X => ((X.map h).map g).rev ∈ N),
    ← bare_rev hk4 (P := fun X => ((X.map h).map g).rev ∈ N)]
  refine eventually_congr ((N13_1Fin.bare_mid hk).mono fun x hx => ?_)
  have hxc := hx.1.2.2
  have e : ((((changeEnds x).map h).map g)).rev = x.map (f ∘ exchange ∘ h ∘ exchange) := by
    have h1 : (changeEnds x).trace ⊆ closure half := by
      show (x.rev.map exchange).trace ⊆ _
      rw [(map_facts (sub_rev hxc) Fine.exch.cont).2.2]
      rintro _ ⟨p, hp, rfl⟩
      exact Fine.exch.maps (sub_rev hxc hp)
    rw [map_two h1 hh hgf]
    show ((x.rev.map exchange).map (g ∘ h)).rev = _
    rw [map_two (sub_rev hxc) Fine.exch hG, ← map_rev ((hG.comp Fine.exch).cont.mono hxc), N14_1.rev_rev_curve]
    rfl
  rw [e]

end Sup

end IGBlueprint.Lib.N77_3Fin
