import IGBlueprint.Lib.N66_1FinJoi
import IGBlueprint.Lib.N66_1FinGeo
import IGBlueprint.Lib.N57_2FinOcc
import IGBlueprint.Lib.N65_2FinInc

/-!
# Node 66.1: the glued banks occupy the cover (deterministic)

`joined_occ`: the clauses of `occupiedAt` for the glued banks. The clauses at the target come from the intrinsic banks; that the cover is injective on
the disks and takes them off the banks is the part of 64.7 which is used (`Core`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (first_run run_mem front_cases across_sub open_sub walk_closed disk_ne prec_iff contact_on contact_of pre_of_ordered trace_closed front_rim disk_closed)
open IGBlueprint.Lib.N60_4Fin (ft ft_mem ft_inj Bk disk_same)
open IGBlueprint.Fusion (old rPlus Γ oldBanks)
open IGBlueprint.Fusion (intrinsic)
open IGBlueprint.Lib.N64_6Fin (Base Clk Pts Mid Mb)
open IGBlueprint.Fusion (Y newPart ahead T q)
open IGBlueprint.Fusion (X inclusion retained back lap p y betweenJoins)
open IGBlueprint.Lib.N57_2Fin (cov_open cov_disc cov_zero cov_cont comp_of near_int near_con half_ne)

local notation "I" => unitInterval

variable {d : Fusion} {θ m r : ℝ} {z : Sph}

section
variable (h : Base d) (hi : (intrinsic d).occupiedAt Complex.I (Y d))
include h

theorem zero_old : pt 0 ∉ (oldBanks d).closed := fun hz => by
  obtain ⟨m, r, hp⟩ := N64_6Fin.exists_pts h
  rcases hz with h1 | h1
  · obtain ⟨C, hC, h2⟩ := mem_iUnion₂.1 h1
    exact half_ne (h.oldShape.2.1.2.2.2 C hC h2) rfl
  · obtain ⟨s, h2⟩ := N57_2Fin.of_rim h1
    exact Pts.zero_off h hp (h.old_sub s h2)

/-- Near the target the banks are the images of the intrinsic banks. -/
theorem rim_near {s : Side} (hz : z ∈ (N64_6Fin.joined d s).trace) (ho : z ∉ (oldBanks d).closed) : ∃ w ∈ (intrinsic d s).trace, inclusion d w = z := by
  obtain ⟨m, r, hp⟩ := N64_6Fin.exists_pts h
  obtain ⟨w, w1, w2, -⟩ := N64_6Fin.mem_new h hp hz fun hz' => ho (h.old_closed hz')
  exact ⟨w, w1, w2⟩

theorem start_joined (s : Side) : (N64_6Fin.joined d s).start = pt 0 := by
  obtain ⟨m, r, hp⟩ := N64_6Fin.exists_pts h
  rcases N64_6Fin.side_cases d s with rfl | rfl
  · rw [N64_6Fin.joined_side, N64_6Fin.join_start _ _ ((Pts.arm_ends h hp).2.trans (Pts.ret_ends h hp).1.symm)]
    exact (Pts.arm_ends h hp).1
  · rw [N64_6Fin.joined_opp, N64_6Fin.join_start _ _ ((Pts.opp_ends h hp).2.trans (show (N64_6Fin.Z d).start = rPlus d from (h.oldWalk _).2.1).symm)]
    exact (Pts.opp_ends h hp).1

/-- The image of a neighborhood of the target. -/
theorem push_near {O : Set Sph} (hO : IsOpen O) (h0 : pt 0 ∈ O) : ∃ V, IsOpen V ∧ pt 0 ∈ V ∧ ∀ w ∈ closure half, inclusion d w ∈ V → w ∈ O := by
  have h1 : IsCompact (closure half \ O) := (isClosed_closure.sdiff hO).isCompact
  refine ⟨(inclusion d '' (closure half \ O))ᶜ, (h1.image_of_continuousOn (h.incl_cont.mono sdiff_subset)).isClosed.isOpen_compl, ?_, fun w hw hv => ?_⟩
  · rintro ⟨w, hw, e⟩
    exact hw.2 (h.incl_inj hw.1 N6_6.pt_zero_mem_closure_half (e.trans h.incl_zero.symm) ▸ h0)
  · by_contra hn; exact hv ⟨w, ⟨hw, hn⟩, rfl⟩

theorem pull_near {O : Set Sph} (hO : IsOpen O) (h0 : pt 0 ∈ O) : ∃ V, IsOpen V ∧ pt 0 ∈ V ∧ ∀ w ∈ closure half, w ∈ V → inclusion d w ∈ O := by
  have h1 : inclusion d ⁻¹' O ∈ 𝓝[closure half] (pt 0) := h.incl_cont _ N6_6.pt_zero_mem_closure_half (by rw [h.incl_zero]; exact hO.mem_nhds h0)
  obtain ⟨V, hV, h2, h3⟩ := mem_nhdsWithin.1 h1
  exact ⟨V, hV, h2, fun w hw hv => h3 ⟨hv, hw⟩⟩

include hi

/-- There are contacts of the glued banks arbitrarily near the target. -/
theorem con_near {O : Set Sph} (hO : IsOpen O) (h0 : pt 0 ∈ O) : ∃ w ∈ (intrinsic d).contacts, inclusion d w ∈ O ∧ w ≠ pt 0 ∧ inclusion d w ∈ (N64_6Fin.joined d).contacts := by
  obtain ⟨m, r, hp⟩ := N64_6Fin.exists_pts h
  have K := ord_bk h.inn.1
  obtain ⟨V, hV, v0, hv⟩ := pull_near h hO h0
  -- the points of the intrinsic path up to the foot
  have hc : IsCompact ((Y d).run '' Icc 0 (ft (Y d) ((Mb d).run m))) := isCompact_Icc.image (N17_2Window.continuous_run _)
  have hfoot := N64_6Fin.foot_mem hp
  have hz : pt 0 ∉ (Y d).run '' Icc 0 (ft (Y d) ((Mb d).run m)) := by
    rintro ⟨t, ht, e⟩
    have h1 : pt 0 ∈ (intrinsic d).contacts := ⟨(h.walk .left).2.1 ▸ run_mem _ N47_2Fin.mem0, (h.walk .right).2.1 ▸ run_mem _ N47_2Fin.mem0⟩
    have h2 := ord_once h.inn.1 h1 ⟨N47_2Fin.mem1, h.finish⟩
    have h3 := ord_once h.inn.1 h1 ⟨⟨ht.1, ht.2.trans (ft_mem _ _).2⟩, e⟩
    have h4 : ft (Y d) ((Mb d).run m) = 1 := le_antisymm (ft_mem _ _).2 (by linarith [ht.2])
    have h5 : (Mb d).run m = pt 0 := by rw [← first_run (K.sub hfoot), show (Y d).firstTime {(Mb d).run m} = 1 from h4]; exact h.finish
    have h6 := (h.walk (Fusion.side d)).1 (Pts.mI hp) N47_2Fin.mem0 (h5.trans (h.walk (Fusion.side d)).2.1.symm)
    exact hp.hm.1.ne' h6
  obtain ⟨w, w1, w2, w3⟩ := (near_con (h.walk .left).1 (S := (intrinsic d).contacts) fun x hx => hx.1).1 hi.2.2.2.2.2.2 (V ∩ ((Y d).run '' Icc 0 (ft (Y d) ((Mb d).run m)))ᶜ)
    (hV.inter hc.isClosed.isOpen_compl) (by rw [(h.walk .left).2.1]; exact ⟨v0, hz⟩)
  rw [(h.walk .left).2.1] at w3
  have h1 : ft (Y d) ((Mb d).run m) ≤ ft (Y d) w := by
    by_contra hlt
    exact w2.2 ⟨_, ⟨(ft_mem _ _).1, (not_le.1 hlt).le⟩, first_run (K.sub w1.1)⟩
  exact ⟨w, w1, hv w (h.bank_cl _ w1.1) w2.1, w3, N64_6Fin.new_con h hp w1 h1⟩

/-- The last contact before the joint is not the target. -/
theorem p_lt : ft (X d) (p d) < 1 := by
  obtain ⟨m, r, hp⟩ := N64_6Fin.exists_pts h
  obtain ⟨θ, hk⟩ := N64_6Fin.exists_clk h
  have M := N64_6Fin.exists_mid h hp hk
  have K := N64_6Fin.joined_bk h hp hk
  refine lt_of_le_of_ne (ft_mem _ _).2 fun e => ?_
  obtain ⟨w, w1, -, w3, w4⟩ := con_near h hi isOpen_univ (mem_univ _)
  have hwY := (ord_bk h.inn.1).sub w1.1
  have hx1 : (X d).run 1 = pt 0 := by have := (h.glue.2.2.2.2.2.2.2.1.1 .left).2.1; rw [start_joined h] at this; exact this.symm
  have h1 : ft (X d) (inclusion d w) < 1 := by
    refine lt_of_le_of_ne (ft_mem _ _).2 fun e => w3 ?_
    have h2 : inclusion d w = pt 0 := by rw [← first_run (K.sub w4.1), show (X d).firstTime {inclusion d w} = 1 from e]; exact hx1
    exact h.incl_inj (h.bank_cl _ w1.1) N6_6.pt_zero_mem_closure_half (h2.trans h.incl_zero.symm)
  have hoff := con_off h hp hk w4 (ft_mem (Y d) w) (by rw [first_run hwY])
  rcases M.cases _ w4 with h2 | h2
  · rw [e] at h2; exact absurd h1 (not_lt.2 h2.1)
  · exact hoff (h.old_sub _ (Pts.ret_old h hp h2.2.1))

/-- Near the target the closed band is the image of the intrinsic band. -/
theorem band_near : ∃ O, IsOpen O ∧ pt 0 ∈ O ∧ ∀ z ∈ (N64_6Fin.joined d).closed, z ∈ O → ∃ w ∈ (intrinsic d).closed, inclusion d w = z := by
  obtain ⟨m, r, hp⟩ := N64_6Fin.exists_pts h
  obtain ⟨θ, hk⟩ := N64_6Fin.exists_clk h
  have hO := joined_ordered h
  have hJ : pt 0 ∉ ⋃ C ∈ {C | betweenJoins d C}, closure C.U := fun hz => by
    obtain ⟨C, hC, h1⟩ := mem_iUnion₂.1 hz
    have hx1 : (X d).run 1 = pt 0 := by have := (h.glue.2.2.2.2.2.2.2.1.1 .left).2.1; rw [start_joined h] at this; exact this.symm
    have h2 := (visit_in hO hC.1 h1 ⟨N47_2Fin.mem1, hx1⟩).2
    rw [hC.2.2] at h2
    exact absurd (p_lt h hi) (not_lt.2 h2)
  have hcl : IsClosed (⋃ C ∈ {C | betweenJoins d C}, closure C.U) := by
    by_cases hne : ∃ C, betweenJoins d C
    · obtain ⟨C, hC⟩ := hne
      have hu := (N64_6Fin.gapStep d h).2.2.2.2.1
      have e : {C | betweenJoins d C} = {C} := Subset.antisymm (fun D hD => hu.unique hD hC) (singleton_subset_iff.2 hC)
      rw [e, biUnion_singleton]; exact isClosed_closure
    · push Not at hne
      have e : {C | betweenJoins d C} = ∅ := eq_empty_of_forall_notMem hne
      rw [e, biUnion_empty]; exact isClosed_empty
  refine ⟨(oldBanks d).closedᶜ ∩ (⋃ C ∈ {C | betweenJoins d C}, closure C.U)ᶜ, (N57_2Fin.band_closed _).isOpen_compl.inter hcl.isOpen_compl, ⟨zero_old h, hJ⟩, fun z hz hzO => ?_⟩
  rcases hz with h1 | h1
  · obtain ⟨C, hC, h2⟩ := mem_iUnion₂.1 h1
    rcases N64_6Fin.kindStep d h C hC with h3 | h3 | ⟨B, hB, e, -⟩
    · exact absurd (mem_iUnion₂.2 ⟨C, h3, subset_closure h2⟩) hzO.2
    · exact absurd (Or.inl (mem_iUnion₂.2 ⟨C, h3.1, h2⟩)) hzO.1
    · rw [e] at h2; obtain ⟨w, hw, rfl⟩ := h2; exact ⟨w, Or.inl (mem_iUnion₂.2 ⟨B, hB, hw⟩), rfl⟩
  · obtain ⟨s, h2⟩ := N57_2Fin.of_rim h1
    obtain ⟨w, w1, w2⟩ := rim_near h h2 hzO.1
    exact ⟨w, walk_closed s w1, w2⟩

/-- **The cover is continuous on the closed band.** -/
theorem joined_cont (hu : d.u ∈ H) (hch : ContinuousOn (Fusion.chart d) (closure half)) : ContinuousOn (coverDisk d.u) (N64_6Fin.joined d).closed := by
  intro x hx
  by_cases hx0 : x = pt 0
  swap
  · exact (cov_cont _ hx0).continuousWithinAt
  subst hx0
  obtain ⟨-, -, -, h4, h5, h6, -, -, h9⟩ := h.emb
  -- the cover after the inclusion
  have hQ : (intrinsic d).closed ⊆ closure half := h.inn.2.2.1
  have hg : ContinuousOn (fun w => coverDisk d.u (inclusion d w)) (intrinsic d).closed := by
    have h1 : ContinuousOn (fun w => diskToHalf d.u (coverDisk d.u (inclusion d w))) (intrinsic d).closed := by
      refine ContinuousOn.congr (f := fun w => Fusion.chart d (coverOut Complex.I w)) ?_ fun w hw => h9 (hQ hw)
      exact hch.comp ((out_cont N65_2Fin.I_mem).comp_continuousOn hi.2.1) fun w hw => N65_2Fin.out_half (hQ hw)
    have hemb : Topology.IsInducing (diskToHalf d.u) := ((N59_2Fin.continuous_diskToHalf d.u hu).isClosedEmbedding (fun a b h => N36_2Fin.inj_toHalf hu h)).isInducing
    exact hemb.continuousOn_iff.2 h1
  obtain ⟨O, hO, o0, ho⟩ := band_near h hi
  intro N hN
  have h0 : pt 0 ∈ (intrinsic d).closed := walk_closed .left ((h.walk .left).2.1 ▸ run_mem _ N47_2Fin.mem0)
  have h1 := hg _ h0 (by show N ∈ 𝓝 (coverDisk d.u (inclusion d (pt 0))); rw [h.incl_zero]; exact hN)
  obtain ⟨V, hV, v0, hv⟩ := mem_nhdsWithin.1 h1
  obtain ⟨V', hV', v0', hv'⟩ := push_near h hV v0
  refine mem_nhdsWithin.2 ⟨O ∩ V', hO.inter hV', ⟨o0, v0'⟩, ?_⟩
  rintro z ⟨⟨z1, z2⟩, hz⟩
  obtain ⟨w, hw, rfl⟩ := ho z hz z1
  exact hv ⟨hv' w (hQ hw) z2, hw⟩

/-- **The glued banks occupy the cover.** -/
theorem joined_occ (hu : d.u ∈ H) (hch : ContinuousOn (Fusion.chart d) (closure half)) (hc : Core d) : (N64_6Fin.joined d).occupiedAt d.u (X d) := by
  have hE := joined_encloses h
  have hcont := joined_cont h hi hu hch
  have hinj : InjOn (coverDisk d.u) (N64_6Fin.joined d).occupied := fun x hx y hy e => hc.1 hx hy (congrArg (diskToHalf d.u) e)
  have hoff : ∀ x ∈ (N64_6Fin.joined d).occupied, coverDisk d.u x ∉ coverDisk d.u '' (N64_6Fin.joined d).rim := fun x hx ⟨y, hy, e⟩ =>
    disjoint_left.1 hc.2 ⟨x, hx, rfl⟩ ⟨y, hy, congrArg (diskToHalf d.u) e⟩
  have hs := fun s => (hE.1.1 s).1
  refine ⟨hE, hcont, hinj, fun C hC => ?_, fun z hz _ _ => ?_, fun s => ?_, ?_⟩
  · have hU := N60_4Fin.disk_open hC
    have hUh := hE.2.2.2 C hC
    have hoc : ∀ x ∈ C.U, x ∈ (N64_6Fin.joined d).occupied := fun x hx => mem_iUnion₂.2 ⟨C, hC, hx⟩
    refine comp_of ((N60_4Fin.disk_conn hC).image _ (hcont.mono fun x hx => Or.inl (hoc x hx))) (cov_open _ hU hUh) ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨cov_disc _ (hUh hx), hoff x (hoc x hx)⟩
    · have hcl := disk_closed hC
      have h1 : closure (coverDisk d.u '' C.U) ⊆ coverDisk d.u '' closure C.U :=
        closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn (hcont.mono hcl)).isClosed
      refine h1.trans ?_
      rintro _ ⟨x, hx, rfl⟩
      by_cases hxU : x ∈ C.U
      · exact Or.inl ⟨x, hxU, rfl⟩
      · exact Or.inr ⟨x, front_rim hC (by rw [hU.frontier_eq]; exact ⟨hx, hxU⟩), rfl⟩
  · refine Subset.antisymm (fun t ht => ord_once hE.1 hz ht) (singleton_subset_iff.2 ⟨ft_mem _ _, first_run ((ord_bk hE.1).sub hz.1)⟩)
  · refine (near_int (hs s)).2 ?_
    obtain ⟨O, hO, o0, ho⟩ := (near_int (h.walk s).1).1 (hi.2.2.2.2.2.1 s)
    rw [(h.walk s).2.1] at o0 ho
    obtain ⟨V, hV, v0, hv⟩ := push_near h hO o0
    rw [start_joined h]
    refine ⟨V ∩ (oldBanks d).closedᶜ, hV.inter (N57_2Fin.band_closed _).isOpen_compl, ⟨v0, zero_old h⟩, fun w hw hwV hw0 => ?_⟩
    obtain ⟨x, x1, rfl⟩ := rim_near h hw hwV.2
    exact h.emb.2.2.2.2.2.1 (ho x x1 (hv x (h.bank_cl _ x1) hwV.1) fun e => hw0 (by rw [e, h.incl_zero]))
  · refine (near_con (hs .left) (S := (N64_6Fin.joined d).contacts) fun x hx => hx.1).2 fun O hO o0 => ?_
    rw [start_joined h] at o0 ⊢
    obtain ⟨w, w1, w2, w3, w4⟩ := con_near h hi hO o0
    exact ⟨_, w4, w2, fun e => w3 (h.incl_inj (h.bank_cl _ w1.1) N6_6.pt_zero_mem_closure_half (e.trans h.incl_zero.symm))⟩

end

end IGBlueprint.Lib.N66_1Fin
