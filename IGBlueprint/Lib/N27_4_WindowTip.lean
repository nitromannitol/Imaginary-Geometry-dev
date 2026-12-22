import IGBlueprint.Lib.N27_4_SlitInverse
import IGBlueprint.Lib.N27_4TwoSlitCutActive
import IGBlueprint.Lib.N27_4_LinkFacts

/-! The exterior of a slit determines its tip and driver (Node 27.4, card 120). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem window_tip {a b : Stage} (ha : InnerStage a) (hb : InnerStage b)
    {s : ℝ≥0} (hs : 0 < s) (he : H \ a.track s = H \ b.track s) :
    a.track s = b.track s ∧ a.η s = b.η s ∧ a.W s = b.W s ∧
      EqOn (a.unzip s) (b.unzip s) H := by
  have sub : ∀ {p q : Stage}, InnerStage p → InnerStage q → H \ p.track s = H \ q.track s →
      p.track s ⊆ q.track s := by
    rintro p q hp hq hpq _ ⟨u, hu, rfl⟩
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ u from zero_le) with h0 | h0
    · exact ⟨0, ⟨le_rfl, zero_le⟩, by rw [← h0, hp.1.1.1, hq.1.1.1]⟩
    · have h1 : p.η u ∈ H := eta_mem_H_of_pos hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
        hp.2.2.2.2.2.1 hp.2.2.2.2.2.2 h0
      by_contra h2
      have h3 : p.η u ∈ H \ p.track s := by
        rw [hpq]
        exact ⟨h1, h2⟩
      exact h3.2 ⟨u, hu, rfl⟩
  have s1 := sub ha hb he
  have s2 := sub hb ha he.symm
  have htr : a.track s = b.track s := s1.antisymm s2
  have ca := N2_5.continuous_eta_of_generated ha.1
  have cb := N2_5.continuous_eta_of_generated hb.1
  have ja := eta_injective_of_simple ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1
  have jb := eta_injective_of_simple hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1
  have hb1 : Topology.IsClosedEmbedding fun u : Icc (0 : ℝ≥0) s => b.η u :=
    (cb.comp continuous_subtype_val).isClosedEmbedding (jb.comp Subtype.val_injective)
  have hex : ∀ u : Icc (0 : ℝ≥0) s, ∃ v : Icc (0 : ℝ≥0) s, b.η v = a.η u := fun u => by
    obtain ⟨v, hv, h⟩ := s1 ⟨u, u.2, rfl⟩
    exact ⟨⟨v, hv⟩, h⟩
  choose f hf using hex
  have cf : Continuous f := by
    refine hb1.isEmbedding.continuous_iff.2 ?_
    have e : (fun u : Icc (0 : ℝ≥0) s => b.η u) ∘ f = fun u : Icc (0 : ℝ≥0) s => a.η u :=
      funext hf
    rw [e]
    exact ca.comp continuous_subtype_val
  have f0 : f ⟨0, ⟨le_rfl, zero_le⟩⟩ = ⟨0, ⟨le_rfl, zero_le⟩⟩ := by
    refine Subtype.ext (jb ?_)
    rw [hf]
    change a.η 0 = b.η 0
    rw [ha.1.1.1, hb.1.1.1]
  let g : ℝ≥0 → ℝ≥0 := fun u => (f (projIcc 0 s zero_le u) : ℝ≥0)
  have hg : ∀ u (hu : u ∈ Icc (0 : ℝ≥0) s), g u = f ⟨u, hu⟩ := fun u hu => by
    change ((f (projIcc 0 s zero_le u) : Icc (0 : ℝ≥0) s) : ℝ≥0) = _
    rw [projIcc_of_mem _ hu]
  have cg : Continuous g := continuous_subtype_val.comp (cf.comp continuous_projIcc)
  have h0m : (0 : ℝ≥0) ∈ Icc (0 : ℝ≥0) s := ⟨le_rfl, zero_le⟩
  have hsm : s ∈ Icc (0 : ℝ≥0) s := ⟨zero_le, le_rfl⟩
  have g0 : g 0 = 0 := by
    rw [hg 0 h0m, f0]
  have ig : InjOn g (Icc 0 s) := fun u hu v hv h => by
    rw [hg u hu, hg v hv] at h
    have h1 : f ⟨u, hu⟩ = f ⟨v, hv⟩ := Subtype.ext h
    have h2 : a.η u = a.η v := by
      rw [← hf ⟨u, hu⟩, ← hf ⟨v, hv⟩, h1]
    exact ja h2
  have mg : StrictMonoOn g (Icc 0 s) :=
    cg.continuousOn.strictMonoOn_of_injOn_Icc zero_le (by rw [g0]; exact zero_le) ig
  have gs : g s = s := by
    obtain ⟨u, hu, h⟩ := s2 ⟨s, hsm, rfl⟩
    have h1 : g u = s := by
      rw [hg u hu]
      exact jb ((hf ⟨u, hu⟩).trans h)
    refine le_antisymm ?_ ?_
    · rw [hg s hsm]
      exact (f ⟨s, hsm⟩).2.2
    · calc s = g u := h1.symm
        _ ≤ g s := mg.monotoneOn hu hsm hu.2
  have htip : a.η s = b.η s := by
    have h1 := hf ⟨s, hsm⟩
    rw [← hg s hsm, gs] at h1
    exact h1.symm
  obtain ⟨-, a2, -, -, a5, -, a7, a8⟩ := slit_inverse ha hs
  obtain ⟨-, -, -, -, -, b6, -, b8⟩ := slit_inverse hb hs
  rw [← htr, ← htip] at b8
  haveI : (𝓝[H] (0 : ℂ)).NeBot := N27_4CapBoundary.neBot_nhdsWithin_H Complex.zero_im.ge
  haveI : (𝓝[H \ fillH (a.track s)] (a.η s)).NeBot :=
    (tendsto_nhdsWithin_iff.2 ⟨a7, eventually_mem_nhdsWithin.mono fun w hw => a2.mapsTo hw⟩).neBot
  have hW : a.W s = b.W s := by
    have e : ∀ z, slitForward a s z + ((a.W s : ℂ) - (b.W s : ℂ)) = slitForward b s z := fun z => by
      unfold slitForward
      rw [htr]
      ring
    have h1 := (a8.add_const ((a.W s : ℂ) - (b.W s : ℂ))).congr e
    have h2 := tendsto_nhds_unique b8 h1
    rw [zero_add] at h2
    exact Complex.ofReal_injective (sub_eq_zero.1 h2.symm)
  refine ⟨htr, htip, hW, fun z hz => ?_⟩
  have p1 : a.unzip s z ∈ H \ fillH (b.track s) := by
    rw [← htr]
    exact a2.mapsTo hz
  have p2 : slitForward b s (a.unzip s z) = z := by
    have h1 : slitForward b s (a.unzip s z) = slitForward a s (a.unzip s z) := by
      unfold slitForward
      rw [htr, hW]
    exact h1.trans (a5 hz)
  have p3 := b6 p1
  rw [p2] at p3
  exact p3.symm

end IGBlueprint.Lib.N27_4
