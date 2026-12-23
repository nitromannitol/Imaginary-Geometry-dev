import IGBlueprint.Lib.S2_N11_4FrVMeet
import IGBlueprint.Lib.S2_N11_4FreUse

/-!
# Node 11.4, the comparison of the reversed chord: the gate cuts off the goal

`cap_of`: in the chart of a chord `d` with `Meet`, the far side of the gate is joined to infinity off the gate. The way
goes to the corner of the rectangle, round the rectangle near its rim, and then through the rest of the region.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4FrV

open IGBlueprint.Lib.N14_1FinTrcInn IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Fre

variable {E : EndBox} {r₀ : ℝ} {d m : ChordData} {ℓ : Side → ℝ}

/-- A compact part of the rectangle with its right side keeps away from the three other sides. -/
theorem core_of (hE : E.valid) (hr : r₀ ∈ Ioo (5 / 2 : ℝ) 4) {G : Set Sph} (hG : IsCompact G)
    (h : G ⊆ E.F '' vb r₀) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ G ⊆ E.F '' cb (-1 + ε) r₀ (5 / 4 - ε) := by
  have R := rc hr
  set A : Set ℂ := cb (-1) r₀ (5 / 4) ∩ E.F ⁻¹' G with hA
  have hAc : IsCompact A := by
    have hc : IsClosed (cb (-1) r₀ (5 / 4)) := (cb_compact _ _ _).isClosed
    exact (cb_compact _ _ _).of_isClosed_subset
      ((hE.1.mono (cb_frame R)).preimage_isClosed_of_isClosed hc hG.isClosed) inter_subset_left
  have hAv : ∀ z ∈ A, z ∈ vb r₀ := by
    rintro z ⟨hz, hz'⟩
    obtain ⟨w, hw, e⟩ := h hz'
    exact hE.2.1 (cb_frame R (vb_sub _ hw)) (cb_frame R hz) e ▸ hw
  obtain ⟨ε, hε, hε'⟩ := hAc.exists_forall_le' (f := fun z : ℂ => min (z.re + 1) (5 / 4 - |z.im|)) (a := 0)
    (by fun_prop) fun z hz => lt_min (by linarith [(hAv z hz).1.1]) (by linarith [(hAv z hz).2])
  refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun p hp => ?_⟩
  obtain ⟨z, hz, rfl⟩ := h hp
  have h1 := hε' z ⟨vb_sub _ hz, hp⟩
  have h2 : min ε 1 ≤ ε := min_le_left _ _
  have h3 := h1.trans (min_le_left _ _)
  have h4 := h1.trans (min_le_right _ _)
  exact ⟨z, ⟨⟨by linarith, hz.1.2⟩, by linarith⟩, rfl⟩

/-- **The gate cuts off the goal in the chart of `d`.** -/
theorem cap_of (hE : E.valid) (hr : r₀ ∈ Ioo (5 / 2 : ℝ) 4) (D : Meet E r₀ d) (M : Mid E r₀ m)
    (hseg : ∀ u ∈ closure half, (m.f u ∈ E.F '' wl r₀ (5 / 4) ↔ u ∈ seg ℓ))
    (hend : ∃ z : ℂ, z.re = r₀ ∧ |z.im| = 5 / 4 ∧ m.f (realPt (ℓ .right)) = E.F z)
    {φ : SphereMap} (hφ : Chg d m ℓ φ) {G C : Set Sph} (hG : IsCompact G) (hGs : G ⊆ half ∪ seg ℓ)
    (hC : C ⊆ half) (hCc : IsPreconnected C) (hCG : Disjoint C G) (hCe : realPt (ℓ .right) ∈ closure C) {g : Sph}
    (hg : g ∈ C) : pole ∈ connectedComponentIn (closure half \ φ '' G) (φ g) := by
  have R := rc hr
  have hmc : ContinuousOn m.f (closure half) := M.good.2.1.2
  have hinj : InjOn m.f (closure half) := (rect_chart hE R (M.region ▸ M.good.2.1)).1
  have hGv : m.f '' G ⊆ E.F '' vb r₀ := by
    rintro _ ⟨u, hu, rfl⟩
    exact M.maps hseg hr (hGs hu)
  obtain ⟨ε, hε, hε1, hGP⟩ := core_of hE hr
    (hG.image_of_continuousOn (hmc.mono fun u hu => seg_cl (hGs hu))) hGv
  set P : Set Sph := E.F '' cb (-1 + ε) r₀ (5 / 4 - ε) with hP
  have hPc' : cb (-1 + ε) r₀ (5 / 4 - ε) ⊆ cb (-1) r₀ (5 / 4) := fun z hz =>
    ⟨⟨by linarith [hz.1.1], hz.1.2⟩, by linarith [hz.2]⟩
  have hPv : cb (-1 + ε) r₀ (5 / 4 - ε) ⊆ vb r₀ := fun z hz =>
    ⟨⟨by linarith [hz.1.1], hz.1.2⟩, by linarith [hz.2]⟩
  have hPc : IsClosed P :=
    ((cb_compact _ _ _).image_of_continuousOn (hE.1.mono (hPc'.trans (cb_frame R)))).isClosed
  have hUr := D.good.2.1.1.2.1
  have hRo : IsOpen (E.F '' bx (-1) r₀ (5 / 4)) := bx_im_open hE R
  have hdiff : E.F '' bx (-1) r₀ (5 / 4) \ P = E.F '' (bx (-1) r₀ (5 / 4) \ cb (-1 + ε) r₀ (5 / 4 - ε)) :=
    image_diff hE (bx_frame R) (hPc'.trans (cb_frame R))
  -- the region without the core
  have hW : IsPreconnected (d.region \ P) := by
    refine off_core hUr.1 hUr.2.isPreconnected hRo D.inner hPc ?_ ?_ ?_
    · rintro _ ⟨⟨z, hz, rfl⟩, hzU⟩
      rcases vb_cases (hPv hz) with k | k
      · exact mem_image_of_mem _ k
      · exact absurd hzU (D.wall z k)
    · rw [hdiff]
      exact (ring_conn (by linarith) (by linarith [hr.1]) (by linarith) (by linarith)).image _
        (hE.1.mono (sdiff_subset.trans (bx_frame R)))
    · rw [hdiff]
      refine Nonempty.image _ ⟨⟨-1 + ε / 2, 0⟩, ⟨⟨?_, ?_⟩, ?_⟩, fun k => ?_⟩
      · show -1 < -1 + ε / 2
        linarith
      · show -1 + ε / 2 < r₀
        linarith [hr.1]
      · show |(0 : ℝ)| < 5 / 4
        norm_num
      · have : -1 + ε ≤ -1 + ε / 2 := k.1.1
        linarith
  have hmC : m.f '' C ⊆ E.F '' bx (-1) r₀ (5 / 4) := M.region ▸ image_mono hC
  -- the far side of the gate comes close to the corner
  obtain ⟨c, hc, hcP⟩ : ∃ c ∈ C, m.f c ∉ P := by
    obtain ⟨z, hz1, hz2, hz3⟩ := hend
    have h1 : m.f (realPt (ℓ .right)) ∈ Pᶜ := by
      rw [hz3]
      refine im_notMem hE R (hPc'.trans (cb_frame R)) ⟨⟨by linarith [hr.1], hz1.le⟩, hz2.le⟩ fun k => ?_
      have := k.2
      linarith
    have hx := N2_9.realPt_mem_closure_half (ℓ .right)
    have h2 := ((hmc _ hx).mono (hC.trans subset_closure)).preimage_mem_nhdsWithin (hPc.isOpen_compl.mem_nhds h1)
    have := mem_closure_iff_nhdsWithin_neBot.1 hCe
    obtain ⟨c, hc1, hc2⟩ := Filter.nonempty_of_mem (inter_mem h2 self_mem_nhdsWithin)
    exact ⟨c, hc2, hc1⟩
  have hD : IsPreconnected (d.region \ P ∪ m.f '' C) :=
    hW.union (m.f c) ⟨D.inner (hmC (mem_image_of_mem _ hc)), hcP⟩ (mem_image_of_mem _ hc)
      (hCc.image _ (hmc.mono (hC.trans subset_closure)))
  have hDU : d.region \ P ∪ m.f '' C ⊆ d.region := union_subset sdiff_subset (hmC.trans D.inner)
  set S : Set Sph := half ∩ d.f ⁻¹' (d.region \ P ∪ m.f '' C) with hS
  have hSc : IsPreconnected S := preimage_conn D.good.2.1 D.good.2.2 hD hDU
  have hpP : d.f pole ∉ P := fun k => D.last (image_mono hPv k)
  have hpS : pole ∈ closure S := by
    have hp : pole ∈ closure half := N17_2Chart.pole_mem
    have h1 : d.f ⁻¹' Pᶜ ∈ 𝓝[half] pole :=
      ((D.good.2.1.2 pole hp).mono subset_closure).preimage_mem_nhdsWithin (hPc.isOpen_compl.mem_nhds hpP)
    rw [mem_closure_iff_nhdsWithin_neBot]
    have : (𝓝[half] pole).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp
    refine this.mono (le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_))
    filter_upwards [h1, self_mem_nhdsWithin] with u hu hu'
    exact ⟨hu', Or.inl ⟨mem_image_of_mem _ hu', hu⟩⟩
  have hSp : IsPreconnected (insert pole S) :=
    hSc.subset_closure (subset_insert _ _) (insert_subset hpS subset_closure)
  have hgS : φ g ∈ S := by
    refine ⟨hφ.int (hC hg), ?_⟩
    show d.f (φ g) ∈ d.region \ P ∪ m.f '' C
    rw [hφ.agree g (Or.inl (hC hg))]
    exact Or.inr (mem_image_of_mem _ hg)
  refine hSp.subset_connectedComponentIn (mem_insert_of_mem _ hgS) ?_ (mem_insert _ _)
  rintro u hu
  refine ⟨?_, ?_⟩
  · rcases hu with rfl | hu
    · exact N17_2Chart.pole_mem
    · exact subset_closure hu.1
  · rintro ⟨q, hq, e⟩
    have hfq : d.f u = m.f q := e ▸ hφ.agree q (hGs hq)
    have hqP : m.f q ∈ P := hGP (mem_image_of_mem _ hq)
    rcases hu with rfl | hu
    · exact hpP (hfq ▸ hqP)
    · rcases hu.2 with k | ⟨c', hc', k⟩
      · exact k.2 (hfq ▸ hqP)
      · have : c' = q := hinj (subset_closure (hC hc')) (seg_cl (hGs hq)) (k.trans hfq)
        exact disjoint_left.1 hCG hc' (this ▸ hq)

end Lib.N11_4FrV
end IGBlueprint
