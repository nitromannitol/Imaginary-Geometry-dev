import IGBlueprint.Lib.N64_7FinDnn

/-!
# Node 64.7: the first clause (deterministic), and the past in the image of a curve

`detStep : DetStep`. The past of the target in the filled block is the image of the changed band, off the image of its sides.
`mapStep : MapStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N64_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (wp wp_half half_ne disk_open band_closed)
open IGBlueprint.Fusion (inclusion X old oldBanks back)
open IGBlueprint.Fusion (Y)
open IGBlueprint.Lib.N66_3Fin (lapS)

variable {d : Fusion} {r' : Radial}

namespace Ctx

variable (c : Ctx d r')
include c

theorem ch_sub : (changed d).closed ⊆ (joined d).closed := by
  rw [c.base.glue.2.2.2.2.2.2.2.2.2.2.1]; exact subset_union_left

omit c in
theorem ch_open : IsOpen (changed d).occupied := isOpen_biUnion fun _ hC => disk_open hC

theorem ch_occ : (changed d).occupied ⊆ (joined d).occupied :=
  ((interior_maximal (fun _ h => Or.inl h) ch_open).trans c.ch_int).trans c.int_occ

/-- A point of the half-plane is not over the old band. -/
theorem old_out {p : Sph} (hp : p ∈ half) : inclusion d p ∉ (oldBanks d).closed := fun h => by
  have h1 : inclusion d p ∈ inclusion d '' lapS (Fusion.side d) := N66_3Fin.old_lap c.base c.good ▸ ⟨h, _, subset_closure hp, rfl⟩
  obtain ⟨y, hy, e⟩ := h1
  have h2 := N66_3Fin.lapS_front _ hy
  rw [c.base.incl_inj (frontier_subset_closure h2) (subset_closure hp) e, N1_1.isOpen_half.frontier_eq] at h2
  exact h2.2 hp

/-- An inside point of the changed band over the cell is the image of a point of the half-plane. -/
theorem ch_lift {a : Sph} (ha : a ∈ (changed d).occupied) (hF : coverIn d.u a ∈ Fusion.cell d) : ∃ p ∈ half, inclusion d p = a := by
  rcases N66_3Fin.occ_cases c.base c.good (c.ch_occ ha) with h | ⟨p, hp, e⟩
  · exfalso
    have h1 : a ∈ inclusion d '' lapS (Fusion.side d) := by
      rw [← N66_3Fin.old_lap c.base c.good]
      refine ⟨h, ?_⟩
      have h2 : a ∈ (back d).trace := by rw [← c.base.glue.2.2.2.2.2.2.2.2.2.1]; exact ⟨Or.inl ha, h⟩
      have h3 := N64_6Fin.lapArc_trace (N64_6Fin.lapOf (N64_6Fin.foot d)) 0
      have hcl : (N64_6Fin.lapArc (N64_6Fin.lapOf (N64_6Fin.foot d)) 0).trace ⊆ closure half := by
        rw [h3.1]; rintro _ ⟨x, -, rfl⟩; exact N64_6Fin.front_cl (N64_6Fin.lapAt_front x)
      have h4 : a ∈ N64_6Fin.up d '' (N64_6Fin.lapArc (N64_6Fin.lapOf (N64_6Fin.foot d)) 0).trace := by
        rw [← N54_1Fin.trace_map_on (c.base.up_cont.mono hcl)]; exact h2
      obtain ⟨x, hx, e⟩ := h4
      exact ⟨_, N63_6Fin.toRight_cl (Fusion.side d) (hcl hx), e⟩
    obtain ⟨y, hy, e⟩ := h1
    have h2 := N66_3Fin.lapS_front _ hy
    have hy0 : y ≠ pt 0 := by
      rintro rfl
      rw [N66_3Fin.lapS_eq] at hy
      obtain ⟨t, -, h3⟩ := hy
      exact N57_2Fin.wp_ne _ h3
    rw [← e, c.ovr (frontier_subset_closure h2), ← c.good.marked.2.1.1.2.2.1.image_eq] at hF
    obtain ⟨x, hx, e'⟩ := hF
    have h3 := c.good.inj (subset_closure hx) (out_cl (frontier_subset_closure h2)) e'
    have h4 := (N65_2Fin.out_real (frontier_subset_closure h2) hy0).1 (h3 ▸ hx)
    rw [N1_1.isOpen_half.frontier_eq] at h2
    exact h2.2 h4
  · exact ⟨p, hp, e⟩

end Ctx

/-- **`DetStep`.** -/
theorem detStep : DetStep := by
  intro d r' P B c hR ⟨hPc, hPh, S, hSH, hSd, hPS, hS⟩ hB
  refine c.clauses ?_
  rw [hB]
  have hcell := c.good.marked.2.1.1.2.2.1.image_eq
  have hFc : ContinuousOn (coverIn d.u) (changed d).closed := c.fCont.mono c.ch_sub
  have hcl : IsClosed (coverIn d.u '' (changed d).closed) := ((band_closed _).isCompact.image_of_continuousOn hFc).isClosed
  apply Subset.antisymm
  · rintro _ ⟨⟨x, hx, rfl⟩, hxE⟩
    refine ⟨?_, hxE⟩
    have h1 : Fusion.chart d x ∈ coverIn d.u '' (changed d).closed := by
      have h2 : ContinuousWithinAt (Fusion.chart d) (P ∩ pt '' S) x := (c.chartCont x (hPh hx)).mono fun y hy => hPh hy.1
      refine closure_minimal ?_ hcl (h2.mem_closure_image (hPS hx))
      rintro _ ⟨_, ⟨h3, z, hz, rfl⟩, rfl⟩
      obtain ⟨-, q, hq, hqG, hqe⟩ := (hS z hz).resolve_right fun h => h.1 h3
      have hqh : wp q ∈ half := wp_half hq
      have h4 : inclusion d (wp q) ∈ (joined d).closed := (N66_3Fin.fill_base c.base c.good hqh).2 (by rw [c.lift]; exact hqG)
      rw [c.base.glue.2.2.2.2.2.2.2.2.2.2.1] at h4
      exact ⟨_, h4.resolve_right (c.old_out hqh), by rw [c.ovr (subset_closure hqh), hqe]⟩
    obtain ⟨v, hv | hv, e⟩ := h1
    · exact ⟨v, hv, e⟩
    · exact absurd ⟨v, hv, e⟩ hxE.2
  · rintro _ ⟨⟨a, ha, rfl⟩, haE⟩
    refine ⟨?_, haE⟩
    obtain ⟨p, hp, rfl⟩ := c.ch_lift ha haE.1
    rw [c.ovr (subset_closure hp)]
    refine ⟨_, ?_, rfl⟩
    by_contra hn
    set V := half ∩ inclusion d ⁻¹' (changed d).occupied with hV
    have hVo : IsOpen V := (c.base.incl_cont.mono subset_closure).isOpen_inter_preimage N1_1.isOpen_half Ctx.ch_open
    have hTo : IsOpen (coverOut Complex.I '' V) := by
      have h1 : coverOut Complex.I '' V = exchange ⁻¹' (coverIn Complex.I '' V) := by
        ext x; constructor
        · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, (N3_2.exchange_exchange (coverIn Complex.I p)).symm⟩
        · rintro ⟨p, hp, e⟩; exact ⟨p, hp, by show exchange (coverIn Complex.I p) = x; rw [e, N3_2.exchange_exchange]⟩
      rw [h1]
      exact (N64_8Fin.P_open N65_2Fin.I_mem hVo inter_subset_left).preimage N17_2Rev.continuous_exchange
    have hph : coverOut Complex.I p ∈ half := (N65_2Fin.out_real (subset_closure hp) (half_ne hp)).2 hp
    obtain ⟨z₀, hz₀, e₀⟩ := hph
    have hO : IsOpen (pt ⁻¹' (coverOut Complex.I '' V ∩ Pᶜ)) := (hTo.inter hPc.isOpen_compl).preimage OnePoint.continuous_coe
    obtain ⟨z, hz, hzS⟩ := _root_.mem_closure_iff.1 (hSd hz₀) _ hO (by
      show pt z₀ ∈ coverOut Complex.I '' V ∩ Pᶜ; rw [e₀]; exact ⟨⟨p, ⟨hp, ha⟩, rfl⟩, hn⟩)
    obtain ⟨⟨p', hp', e'⟩, hzP⟩ := hz
    exact c.dn_off hR ((hS z hzS).resolve_left fun h => hzP h.1).2 hp'.1 e' (c.ch_occ hp'.2)

/-- **`MapStep`.** -/
theorem mapStep : MapStep := by
  intro d A hg hA hI
  have hc : ContinuousOn (Fusion.chart d) A.trace := hg.marked.2.1.2.mono hA
  obtain ⟨σ, hσ⟩ := N47_2Fin.exists_seen hc (hg.inj.mono hA)
  have hu : Fusion.chart d (pt Complex.I) = pt d.u := by
    have h1 := hg.over N6_6.pt_zero_mem_closure_half
    rw [N57_2Fin.Ph_zero, N64_8Fin.P_zero, N65_2Fin.out_zero] at h1
    exact h1.symm
  have h1 := hσ.first hI
  rw [hu] at h1
  have ha := N4_1.firstTime_mem A {pt Complex.I}
  set a := A.firstTime {pt Complex.I} with had
  have hσa : σ a ∈ unitInterval := by
    have h2 := hσ.mono.monotoneOn (⟨le_rfl, zero_le_one⟩ : (0:ℝ) ∈ unitInterval) ha ha.1
    have h3 := hσ.mono.monotoneOn ha (⟨zero_le_one, le_rfl⟩ : (1:ℝ) ∈ unitInterval) ha.2
    rw [hσ.zero] at h2; rw [hσ.one] at h3; exact ⟨h2, h3⟩
  show ((A.map (Fusion.chart d)).part 0 ((A.map (Fusion.chart d)).firstTime {pt d.u})).trace = Fusion.chart d '' (A.part 0 a).trace
  rw [h1, N15_1.trace_part _ le_rfl hσa.1 hσa.2, N15_1.trace_part _ le_rfl ha.1 ha.2]
  ext x; constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc ha.1 hσ.cont.continuousOn (by rw [hσ.zero]; exact ht)
    exact ⟨_, ⟨s, hs, rfl⟩, (hσ.run s ⟨hs.1, hs.2.trans ha.2⟩).symm⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    have hsI : s ∈ unitInterval := ⟨hs.1, hs.2.trans ha.2⟩
    refine ⟨σ s, ⟨?_, hσ.mono.monotoneOn hsI ha hs.2⟩, hσ.run s hsI⟩
    have h2 := hσ.mono.monotoneOn (⟨le_rfl, zero_le_one⟩ : (0:ℝ) ∈ unitInterval) hsI hs.1
    rwa [hσ.zero] at h2

end IGBlueprint.Lib.N64_7Fin
