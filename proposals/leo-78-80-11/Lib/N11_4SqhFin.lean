import IGBlueprint.Lib.N11_4SqhRun

/-! # Node 11.4, the middle of a walk: `LinkStep`, `LocStepF`, `SealStepF`

`linkStep`: after each part of a stroke the old chord and the chord with the gate shut are linked. `locStepF`: seen twins stay seen twins when the same gate is shut in both.
`sealStepF`: the same when it is shut in one of them and lies off the domain of the other. -/

set_option autoImplicit false
open Set Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Scw

theorem linkStep : LinkStep := by
  intro k N B δ far g E _ hδ hv hs σ hσ hd hf
  have hg := good_of hv false
  obtain ⟨Λ, hL⟩ := N11_4Sqd.exists_low hv hs
  obtain ⟨h, hT⟩ := hL.exists_top hv hs
  obtain ⟨Q, R⟩ := rn_of hg hσ
  have H0 := base_bs hv hs hL hT
  have m0 : ({pt 0} : Set Sph) ⊆ Q := singleton_subset_iff.2 R.zero
  constructor
  · rintro a (rfl | ⟨a, t, ha, h0, ht, hp, rfl⟩)
    · obtain ⟨h1, ψ, G, M, L⟩ := H0.lk_of k (R.tc hg H0.S m0 (empty_subset _) (fun p _ h => absurd h (notMem_empty _)) hf isClosed_empty)
      exact ⟨h1, E.alt.d, .inl rfl, ψ, G, M, L⟩
    · obtain ⟨s1, s2, -⟩ := part_facts hg hσ ha h0 ht (.inl hp)
      have s3 := N11_4Sqc.simple_of_map ha h0 ht hg.2.1.2 hg.2.1.1.2.2.1.injOn s1
      obtain ⟨b, T, b1, b2, b3, b4, H⟩ := bs_of hδ hv hs hL hT ha h0 ht s1 (hd.mono_left s2)
      obtain ⟨h1, ψ, G, M, L⟩ := H.lk_of k (R.tc hg H.S (R.part hg (N11_4Sqc.nice_of_fine ha h0 ht s3) s2) (empty_subset _)
        (fun p _ h => absurd h (notMem_empty _)) hf isClosed_empty)
      exact ⟨h1, _, .inr ⟨b, T, b1, b2, b3, b4.symm ▸ hp, rfl⟩, ψ, G, M, L⟩
  · rintro a τ (⟨rfl, rfl⟩ | ⟨a, t, ha, h0, ht, e, rfl, rfl⟩)
    · obtain ⟨h1, ψ, G, M, L⟩ := H0.lk_of k (R.tc hg H0.S m0 Subset.rfl (by rintro _ rfl _; rfl) hf (trace_cl _))
      exact ⟨h1, E.alt.d, .inl ⟨rfl, rfl⟩, ψ, G, M, L⟩
    · obtain ⟨s1, s2, s4⟩ := part_facts hg hσ ha h0 ht (.inr ⟨τ, e, rfl⟩)
      have s3 := N11_4Sqc.simple_of_map ha h0 ht hg.2.1.2 hg.2.1.1.2.2.1.injOn s1
      obtain ⟨b, T, b1, b2, b3, b4, H⟩ := bs_of hδ hv hs hL hT ha h0 ht s1 (hd.mono_left s2)
      have hs' : τ.trace ⊆ (((a.segment t).map E.before.d.f).join τ).trace := by rw [N7_3Fin.trace_join e]; exact subset_union_right
      have tip := (stg_fine hg.1.1 ha h0 ht s3).2
      obtain ⟨h1, ψ, G, M, L⟩ := H.lk_of k (R.tc hg H.S (R.part hg (N11_4Sqc.nice_of_fine ha h0 ht s3) s2) hs' (fun p hp hpT => by
        have e1 := N62_6Fin.finish_map' (c := a.segment t) (hg.2.1.2.mono H.S.sub)
        have e2 := N19_2.trace_map_eq H.S.sub hg.2.1.2
        rw [tip]
        exact (N7_4Fin.join_meet e s4 (e2.symm.subset ⟨p, hp, rfl⟩) hpT).trans (e.symm.trans e1)) hf (trace_cl _))
      exact ⟨h1, _, .inr ⟨b, T, b1, b2, b3, by rw [b4]; exact e, by rw [b4], rfl⟩, ψ, G, M, L⟩

/-- **S5.** Seen twins stay seen twins, when the same gate is shut in both. -/
theorem locStepF : LocStepF := locStepF_of keepStep linkStep

/-- **S6.** The same, when the gate is shut in one of them and lies off the domain of the other. -/
theorem sealStepF : SealStepF := sealStepF_of keepStep linkStep

end IGBlueprint.Lib.N11_4Sqh
