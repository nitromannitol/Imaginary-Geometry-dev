import IGBlueprint.Lib.N78_MyfSet
import IGBlueprint.Lib.N78_MubCel

/-!
# Node 78.1, `HeldSideStep`: the piece of the moving path does not pass the held path

`cell_side`: the piece of the moving path in the chart of a chamber (with any exit) is a simple curve with values on the moving path. `cell_avoid`: it does not
pass the place of 0 of a side chart whose half disk is off the paths. Else it would run along the real line near this place, and the paths would share an arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N78_Myf

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Mpq IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N78_Mub
open IGBlueprint.E3 (cellPiece)
open IGBlueprint.Lib.N78_Mue (room rank_of)
open IGBlueprint.Lib.N79_1RulHld (Arm pt_emb)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1Rul (rail)

variable {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber}

/-- **The piece of the moving path in a chamber**, for any exit of the chamber. -/
theorem cell_side (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second) :
    (cellPiece I D B).Simple ∧ ∀ x ∈ (cellPiece I D B).trace, x ∈ closure half ∧ D.chart x ∈ B.trace := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hs := sep_of hI o
  have hB : B.Simple := by cases second; exacts [(o.1 false).1, (o.1 true).1]
  have pas := fun w hw => IGBlueprint.PassesProof.passes_at I hI hs A B second o w hw
  obtain ⟨qB, off⟩ := pas _ hD.2.2.2.1
  obtain ⟨P, e, h1, h2, h3⟩ : ∃ P : Curve, cellPiece I D B = P.map (InverseOn D.chart (closure half)) ∧ P.Simple ∧ P.trace ⊆ closure D.U ∧
      P.trace ⊆ B.trace := by
    by_cases dis : Disjoint (closure D.U) I.oneEdge
    · have hl : D.leave ∈ (I.pieces A second).1.trace ∩ (I.pieces A second).2.trace ∧
          (I.pieces A second).1.firstTime {D.enter} < (I.pieces A second).1.firstTime {D.leave} := by
        rcases hD.2.2.2.2 with h | h
        · exact absurd h fun h => disjoint_left.1 dis (by
            rw [← N79_1RulWtr.chart_onto hD.2.1]
            exact ⟨pole, N4_5.pole_mem_closure_half, (N79_1Rul.chart_strip hD.2.1).1.2.2⟩) h
        · exact h
      refine ⟨D.piece B, by unfold cellPiece; rw [ite_eq_left dis], ?_, IGBlueprint.Piece.pocket_inside I hI hs A B second o D hD dis,
        IGBlueprint.Root782.between_sub _ _ _⟩
      obtain ⟨t1, t2⟩ := N17_2Step.firstTime_spec qB
      obtain ⟨t3, t4⟩ := N17_2Step.firstTime_spec (pas _ hl.1).1
      refine N12_2Fin.part_simple hB (s := ⟨_, t1⟩) (t := ⟨_, t3⟩) fun h => ?_
      have h1 : B.firstTime {D.enter} = B.firstTime {D.leave} := congrArg Subtype.val h
      have h2 : D.enter = D.leave := by rw [← t2, ← t4, h1]
      exact absurd hl.2 (by rw [h2]; exact lt_irrefl _)
    · obtain ⟨F, h₀, h₁, b, c, a₀, a₁, R⟩ := exists_fr I hI hs A B second o
      obtain ⟨t1, t2⟩ := N17_2Step.firstTime_spec qB
      have lt : B.firstTime {D.enter} < 1 := lt_of_le_of_ne t1.2 fun h => off (by
        rw [← t2, h]; cases second; exacts [(o.1 false).2.2.1, (o.1 true).2.2.1])
      have ht : (B.part (B.firstTime {D.enter}) 1).trace = B.run '' Icc (B.firstTime {D.enter}) 1 := N15_1.trace_part B t1.1 lt.le le_rfl
      refine ⟨B.part (B.firstTime {D.enter}) 1, ?_, ?_, ?_, ?_⟩
      · unfold cellPiece; rw [ite_eq_right dis, N14_1.after_through_simple hB]
      · exact N12_2Fin.part_simple hB (s := ⟨_, t1⟩) (t := ⟨1, right_mem_Icc.2 zero_le_one⟩) fun h => lt.ne (congrArg Subtype.val h)
      · rw [ht]
        rintro _ ⟨t, h, rfl⟩
        exact Fr.last_in R hm (finish_off hI o) hD (not_disjoint_iff_nonempty_inter.1 dis) qB off t h
      · rw [ht]; exact image_mono (Icc_subset_Icc_left t1.1)
  have hM : D.marked := hD.2.1
  have hc : ContinuousOn (InverseOn D.chart (closure half)) (closure D.U) := by
    rw [← N79_1RulWtr.chart_onto hM]
    exact N14_1.continuousOn_inverseOn N79_1Rul.isCompact_half (N79_1Rul.chart_cont hM) (N79_1Rul.chart_inj hM)
  have back : ∀ x ∈ closure D.U, InverseOn D.chart (closure half) x ∈ closure half ∧ D.chart (InverseOn D.chart (closure half) x) = x := fun x hx => by
    obtain ⟨q, hq, e1, e2, -⟩ := place hM hx
    rw [e2]; exact ⟨hq, e1⟩
  have hi : InjOn (InverseOn D.chart (closure half)) (closure D.U) := fun x hx y hy h => by
    rw [← (back x hx).2, ← (back y hy).2, h]
  rw [e]
  refine ⟨N7_4Fin.simple_map' h1 (hc.mono h2) (hi.mono h2), fun x hx => ?_⟩
  rw [(N7_4Fin.map_facts' (hc.mono h2)).2.2] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨(back y (h2 hy)).1, by rw [(back y (h2 hy)).2]; exact h3 hy⟩

/-- **The piece does not pass the place of 0.** -/
theorem cell_avoid (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second) {e₀ : Side} {ρ : ℝ} {ψ g : ℂ → ℂ}
    (hU : Up ρ ψ) (hg : ∀ z ∈ closure (halfDisk ρ), D.chart (pt (ψ z)) = pt (g z)) (hoff : ∀ z ∈ halfDisk ρ, g z ∉ range (ext B))
    (hr : ∀ x ∈ Icc (-ρ) ρ, g (x : ℝ) ∈ range (rail I A second e₀)) : ψ 0 ∉ (cellPiece I D B).finiteTrace := by
  obtain ⟨hs, hc⟩ := cell_side hI o hD
  set c := cellPiece I D B with hcd
  intro h
  obtain ⟨Y, Q⟩ : ∃ e Y, Arm B e I.modulus Y := by
    cases second
    · obtain ⟨Y₁, Y₂, R⟩ := rank_of hI (show I.ordered (B, A) from o); exact ⟨_, _, R.one⟩
    · obtain ⟨Y₁, Y₂, R⟩ := rank_of hI (show I.ordered (A, B) from o); exact ⟨_, _, R.two⟩
  obtain ⟨Y', Q⟩ := Q
  have inB : ∀ z : ℂ, pt z ∈ B.trace → z ∈ range (ext B) := fun z hz => Q.range_iff.2 (Or.inr (Or.inl hz))
  obtain ⟨t₀, ht₀, e₁⟩ := h
  obtain ⟨V, hV, hVo, hV0⟩ := _root_.mem_nhds_iff.1 hU.onto
  have cc := N17_2Window.continuous_run c
  have h1 : c.run ⁻¹' (pt '' V) ∈ 𝓝 t₀ := cc.continuousAt.preimage_mem_nhds (by rw [e₁]; exact (pt_emb.isOpenMap _ hVo).mem_nhds ⟨_, hV0, rfl⟩)
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 h1
  -- an interval of times
  obtain ⟨a, b, hab, hsub⟩ : ∃ a b : ℝ, a < b ∧ ∀ t ∈ Icc a b, t ∈ Icc (0 : ℝ) 1 ∧ c.run t ∈ pt '' V := by
    refine ⟨max 0 (t₀ - δ / 2), min 1 (t₀ + δ / 2), max_lt (lt_min one_pos (by linarith [ht₀.1])) (lt_min (by linarith [ht₀.2]) (by linarith)), fun t ht => ?_⟩
    refine ⟨⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩, hb ?_⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right _ _).trans ht.1], by linarith [ht.2.trans (min_le_right _ _)]⟩
  have cl0 : ∀ x ∈ Ioo (-ρ) ρ, ((x : ℝ) : ℂ) ∈ closure (halfDisk ρ) := fun x hx => real_cl hU.pos (Ioo_subset_Icc_self hx)
  have key : ∀ t ∈ Icc a b, ∃ z, D.chart (c.run t) = pt z ∧ z ∈ range (rail I A second e₀) ∧ z ∈ range (ext B) := fun t ht => by
    obtain ⟨ht1, w, hw, ew⟩ := hsub t ht
    obtain ⟨k1, k2⟩ := hc (c.run t) ⟨t, ht1, rfl⟩
    rw [← ew] at k1 k2 ⊢
    have im : 0 ≤ w.im := by
      have h2 : w ∈ closure H := N79_1RulHld.closure_pt.1 k1
      rwa [show closure H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0] at h2
    rcases im.eq_or_lt with h2 | h2
    · obtain ⟨x, hx, ex⟩ := (hV hw).2 h2.symm
      have h3 := hg _ (cl0 x hx)
      rw [ex] at h3
      exact ⟨_, h3, hr x (Ioo_subset_Icc_self hx), inB _ (h3 ▸ k2)⟩
    · obtain ⟨z, hz, ez⟩ := (hV hw).1 h2
      have h3 := hg _ (subset_closure hz)
      rw [ez] at h3
      exact absurd (inB _ (h3 ▸ k2)) (hoff z hz)
  have cm : MapsTo c.run (Icc a b) (closure half) := fun t ht => (hc _ ⟨t, (hsub t ht).1, rfl⟩).1
  refine no_other hI o e₀ (γ := fun t => value (D.chart (c.run t))) hab (fun t ht => ?_) (fun t ht u hu e => ?_) (fun t ht => ?_) fun t ht => ?_
  · refine ContinuousAt.comp_continuousWithinAt (g := value) ?_ ((N79_1Rul.chart_cont hD.2.1).comp cc.continuousOn cm t ht)
    obtain ⟨z, h2, -⟩ := key t ht
    show ContinuousAt value (D.chart (c.run t))
    rw [h2]; exact N74_1Full.continuousAt_value' _
  · obtain ⟨z, h2, -⟩ := key t ht
    obtain ⟨z', h3, -⟩ := key u hu
    have h4 : z = z' := by have h5 : value (D.chart (c.run t)) = value (D.chart (c.run u)) := e; rw [h2, h3] at h5; exact h5
    exact hs (hsub t ht).1 (hsub u hu).1 (N79_1Rul.chart_inj hD.2.1 (cm ht) (cm hu) (by rw [h2, h3, h4]))
  · obtain ⟨z, h2, h3, -⟩ := key t ht
    show value (D.chart (c.run t)) ∈ _
    rw [h2]; exact h3
  · obtain ⟨z, h2, -, h3⟩ := key t ht
    show value (D.chart (c.run t)) ∈ _
    rw [h2]; exact h3

end IGBlueprint.Lib.N78_Myf
