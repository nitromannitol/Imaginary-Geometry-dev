import IGBlueprint.Lib.N64_5FinRy
import IGBlueprint.Lib.N54_1FinHit

/-!
# Node 64.5: the old band and the image of the half-plane

* `chart_inc`: the inclusion is a strip chart onto its image.
* `old_free`: the image of the half-plane and the point `0` are off the old path.
* `old_inter`: the old band meets the image of the closed half-plane in the lap.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N64_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem rim_trace pre_of_ordered)
open IGBlueprint.Lib.N57_2Fin (rim_of of_rim)

local notation "I" => unitInterval

section

variable {d : Fusion} (h : N65_2Fin.Good d)
include h

theorem inc_embeds : embeds d (inclusion d) := Classical.epsilon_spec (p := embeds d) ⟨_, h.embeds_Ph⟩

/-- **The inclusion is a strip chart.** -/
theorem chart_inc : StripChart (inclusion d) (inclusion d '' half) (inclusion d (pt 0)) (inclusion d pole) := by
  obtain ⟨-, -, -, h1, h2, h3, -, h4, -⟩ := inc_embeds h
  have hd : ∀ z, pt z ∈ half → inclusion d (pt z) ≠ pole ∧ DifferentiableAt ℂ (localCoord (inclusion d)) z := fun z hz =>
    ⟨fun e => pole_not_half (e ▸ h3 hz), h4.differentiableAt (isOpen_lt continuous_const Complex.continuous_im |>.mem_nhds (N57_2Fin.pt_half.1 hz))⟩
  have hi : InjOn (inclusion d) half := h2.mono subset_closure
  have ho : IsOpen (inclusion d '' half) := N47_2Fin.open_image N1_1.isOpen_half pole_not_half hi hd
  exact ⟨⟨⟨⟨N1_2.isRegion_half, ⟨ho, N1_2.isRegion_half.2.image _ (h1.mono subset_closure)⟩, hi.bijOn_image, h1.mono subset_closure,
    fun z hz _ => (hd z hz).2⟩, h1⟩, rfl, rfl⟩, h2⟩

/-- **The image of the half-plane and `0` are off the old path.** -/
theorem old_free (ht : oneTurn d) (hc : ContinuousOn (coverIn d.u) (old d).trace) {y : Sph} (hy : y ∈ insert (pt 0) half) : inclusion d y ∉ (old d).trace := by
  have hcl : y ∈ closure half := by
    rcases hy with rfl | hy
    · exact N6_6.pt_zero_mem_closure_half
    · exact subset_closure hy
  have hin : coverOut Complex.I y ∈ half := by
    by_cases h0 : y = pt 0
    · rw [h0, N65_2Fin.out_zero]; exact ⟨_, N65_2Fin.I_mem, rfl⟩
    · exact (N65_2Fin.out_real hcl h0).2 (hy.resolve_left h0)
  intro hx
  have h1 : coverIn d.u (inclusion d y) ∈ Fusion.cell d := by
    rw [h.incl hcl, h.over hcl]
    exact h.marked.2.1.1.2.2.1.mapsTo hin
  have h2 : coverIn d.u (inclusion d y) ∈ (Fusion.past d).trace := by
    rw [← ht.2.1, N54_1Fin.trace_map_on hc]
    exact ⟨_, hx, rfl⟩
  exact (connectedComponentIn_subset _ _ h1).2 h2

/-- **The old band meets the image of the closed half-plane in the lap.** -/
theorem old_inter {J T : Curve} (hl : oldLap d (Fusion.side d) J T) : (oldBanks d).closed ∩ inclusion d '' closure half = J.trace := by
  obtain ⟨⟨ht, ⟨hord, hfill, hsub, hdisk⟩, -, hcont⟩, -, -, -, -, -, -, hW, -, hΓ⟩ := hl
  have hE := inc_embeds h
  have hrim : (oldBanks d).rim ⊆ (old d).trace := rim_trace (pre_of_ordered hord)
  have htr : (old d).trace ⊆ (oldBanks d).closed := by rw [hfill]; exact fun x hx hx' => (connectedComponentIn_subset _ _ hx') hx
  have hfree := fun {y : Sph} hy => old_free h (y := y) ht (hcont.mono htr) hy
  have hZc : IsClosed (oldBanks d).closed := (N60_4Fin.closed_facts hord).1
  have hDo : IsOpen (⋃ C ∈ (oldBanks d).disks, C.U) := isOpen_biUnion fun C hC => N57_2Fin.disk_open hC
  have h00 : inclusion d (pt 0) = pt 0 := hE.1
  have hz : pt 0 ∉ (oldBanks d).closed := by
    rintro (h1 | h1)
    · obtain ⟨C, hC, hx⟩ := mem_iUnion₂.1 h1
      exact zero_not_half (hdisk C hC hx)
    · exact hfree (mem_insert _ _) (h00.symm ▸ hrim h1)
  -- the image of the open half-plane is off the band
  have hopen : ∀ y ∈ half, inclusion d y ∉ (oldBanks d).closed := by
    have hS : IsPreconnected (inclusion d '' half) := (N1_2.isRegion_half.2.image _ (hE.2.2.2.1.mono subset_closure)).isPreconnected
    have h0cl : pt 0 ∈ closure (inclusion d '' half) := by
      rw [← h00]
      exact hE.2.2.2.1.image_closure (mem_image_of_mem _ N6_6.pt_zero_mem_closure_half)
    obtain ⟨x, hx1, hx2⟩ := mem_closure_iff.1 h0cl _ hZc.isOpen_compl hz
    have hcov : inclusion d '' half ⊆ (⋃ C ∈ (oldBanks d).disks, C.U) ∪ (oldBanks d).closedᶜ := by
      rintro _ ⟨y, hy, rfl⟩
      by_cases h1 : inclusion d y ∈ (oldBanks d).closed
      · exact Or.inl (h1.resolve_right fun h2 => hfree (mem_insert_of_mem _ hy) (hrim h2))
      · exact Or.inr h1
    intro y hy h1
    have h2 : inclusion d y ∈ ⋃ C ∈ (oldBanks d).disks, C.U := h1.resolve_right fun h2 => hfree (mem_insert_of_mem _ hy) (hrim h2)
    obtain ⟨z, -, hz1, hz2⟩ := hS _ _ hDo hZc.isOpen_compl hcov ⟨_, ⟨y, hy, rfl⟩, h2⟩ ⟨x, hx2, hx1⟩
    exact hz2 (Or.inl hz1)
  apply Subset.antisymm
  · rintro _ ⟨h1, y, hy, rfl⟩
    have hyh : y ∉ half := fun h2 => hopen y h2 h1
    have hy0 : y ≠ pt 0 := fun e => hz (by rw [e, h00] at h1; exact h1)
    have hrimy : inclusion d y ∈ (oldBanks d).rim := h1.resolve_left fun h2 => by
      have h3 : inclusion d y ∈ closure (inclusion d '' half) := hE.2.2.2.1.image_closure (mem_image_of_mem _ hy)
      obtain ⟨_, h4, y', hy', rfl⟩ := mem_closure_iff.1 h3 _ hDo h2
      exact hopen y' hy' (Or.inl h4)
    rw [← hΓ]
    refine ⟨hrim hrimy, ?_⟩
    rw [← hE.2.2.2.2.2.2.1]
    exact ⟨y, ⟨by rw [N1_1.isOpen_half.frontier_eq]; exact ⟨hy, hyh⟩, hy0⟩, rfl⟩
  · intro x hx
    rw [← hΓ] at hx
    refine ⟨htr hx.1, ?_⟩
    have h1 := hx.2
    rw [← hE.2.2.2.2.2.2.1] at h1
    exact image_mono (sdiff_subset.trans frontier_subset_closure) h1

end

end IGBlueprint.Lib.N64_5Fin
