import IGBlueprint.Lib.N11_4TgfTim
import IGBlueprint.Lib.N11_4Tgf

/-! # Node 11.4, `TrimGateStmt`, L3: a flank near the first end

The key sees a flank up to its first visit of the level `-20L`. A flank with a label may come back after that visit (not within `-6L`), before the end of its central arc.
`Turns J κ k C`: all that may follow the cut arc of the key lies in `C`. `flank_near`: then a flank has within the level `-14L` only points of the key and of `C`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Tfa IGBlueprint.Lib.N11_4Tga IGBlueprint.Lib.N11_4Tgf

local notation "I" => unitInterval

variable {J : Junction}

/-- **What may follow the cut arcs of the key lies in `C`.** -/
def Turns (J : Junction) (κ : Shape) (k : Key) (C : Set Sph) : Prop :=
  ∀ t, ∀ Q ∈ J.flank κ t, ∀ y ∈ Q.K, y.trace ⊆ closure half → ∀ a ∈ unitInterval, movedTo J.e Q.off (y.part 0 a) = cutB J κ k t → (movedTo J.e Q.off (y.part a 1)).trace ⊆ C

/-- A piece of a flank, from the coordinates of the shields to the base coordinates. -/
theorem moved_seg {D a b : ℝ} {c : Curve} (ha : a ∈ I) (hb : b ∈ I) :
    movedTo J.e (((max J.a J.b : ℕ) : ℝ) * J.L) (seg (path J D c) a b) = seg (base J D c) a b :=
  flankB_seg (k := (fun _ => seg (path J D c) a b, default)) (t := .left) ha hb rfl

/-- A piece of a path is cut at a time of the path. -/
theorem seg_cut {F : ℝ → Sph} (hF : ContinuousOn F I) {s τ T : ℝ} (hs : s ∈ I) (hT : T ∈ I) (hsT : s < T) (hτ : τ ∈ Icc s T) :
    ∃ a ∈ I, (seg F s T).part 0 a = seg F s τ ∧ (seg F s T).part a 1 = seg F τ T := by
  obtain ⟨φ, h1, h2, h3, h4, h5, -, h6⟩ := N11_1FinFin.clock_exists (seg_cont hF hs hT)
  have h0 : 0 < T - s := sub_pos.2 hsT
  have hx : (τ - s) / (T - s) ∈ I := ⟨div_nonneg (sub_nonneg.2 hτ.1) h0.le, (div_le_one h0).2 (by linarith [hτ.2])⟩
  have e : s + (T - s) * ((τ - s) / (T - s)) = τ := by rw [mul_div_cancel₀ _ h0.ne']; ring
  refine ⟨φ ((τ - s) / (T - s)), h3 hx, ?_, ?_⟩
  · have h := part_seg h1 h2 h3 h6 (s := 0) (t := (τ - s) / (T - s)) I0 hx
    rw [h4, seg_seg, e, mul_zero, add_zero] at h
    exact h
  · have h := part_seg h1 h2 h3 h6 (s := (τ - s) / (T - s)) (t := 1) hx I1
    rw [h5, seg_seg, e, mul_one, add_sub_cancel] at h
    exact h

/-- **A flank within the level `-14L`**: the arc of the key, or `C`. -/
theorem flank_near (hJ : J.OK) {t : Side} {D : ℝ} {c : Curve} (hc : halfChord c) (sc : c.Simple)
    (hf : J.flankOK (J.flank .redraw t) t D (D + (J.box .redraw).off) c) {k : Key} (hk : k.1 t = J.nearArc (J.deep D) c) {C : Set Sph}
    (hC : Turns J .redraw k C) {p : Sph} (hp : p ∈ J.e.near (-(14 * J.L))) (hpc : dilation (Real.exp (J.e.sign * D)) p ∈ c.trace) :
    p ∈ (flankB J k t).trace ∪ C := by
  have hL := hJ.pos
  obtain ⟨u, hu, e⟩ := (trace_path J c).1 hpc
  have ep : base J D c u = p := N6_5.dilation_inj (Real.exp_pos _).ne' ((back_base D c u).trans e)
  have hF := path_cont J D c
  -- the point is within the level `-15L` of the shields
  have h15 : path J D c u ∈ lev J 15 := by
    refine (dn_near _ _ _ _).2 ?_
    rw [← ep] at hp
    refine near_mono ?_ ((N11_4F.near_dil _ _ _ _).1 hp)
    have := mul_le_mul_of_nonneg_right (max_le_one hJ) hL.le
    have h1 : J.deep D ≤ D + J.L := by
      show D + _ * J.L ≤ _
      linarith
    linarith
  by_cases h : J.e.wallValue (J.p.wall t) = 0
  · obtain ⟨τ, W⟩ := wall_of hJ h hc sc hf
    have huτ : u < τ := by
      by_contra k'
      exact W.gone hu (not_lt.1 k') (lev_mono hL (by norm_num) h15)
    left
    rw [flankB_seg I0 W.τI (hk.trans (near_eq W.τI W.reach W.top)), ← ep]
    exact (seg_mem (base_cont D c) I0 W.τI W.τI.1).2 ⟨u, ⟨hu.1, huτ.le⟩, rfl⟩
  · have hf' := hf
    rw [flank_some h] at hf'
    obtain ⟨⟨-, -, u3⟩, h2⟩ := hf'
    have hB := hJ.models.edgeBox J.h t h
    have hK := (hJ.central.edgeCompact J.h t h).2
    obtain ⟨s, T, P, hv, hv', -, h20, -⟩ := flank_more hL (hB.box ▸ hB.valid.1) (hJ.models.edgeThrough J.h t h) (fun y hy => (hK y hy).2.2.2.1) hc sc u3 h2
    have h20' : path J D c T ∉ lev J 20 := h20
    have st : path J D c 0 = endPt J := P.start
    obtain ⟨τ, hτ, hr, -, ht⟩ := first_time J hF P.t_mem st h20'
    have hsI : s ∈ I := ⟨P.s_mem.1, P.s_mem.2.trans P.t_mem.2⟩
    have hτI : τ ∈ I := ⟨hτ.1, hτ.2.trans P.t_mem.2⟩
    have hsτ : s < τ := by
      by_contra k'
      have h4 : path J D c τ ∈ lev J 4 := P.near τ ⟨hτ.1, not_lt.1 k'⟩
      exact ((mem_lev J).1 (lev_mono hL (by norm_num) h4 : _ ∈ lev J 20)).2.ne ((mem_level J).1 ht).2
    have huT : u < T := by
      by_contra k'
      exact P.far u ⟨not_lt.1 k', hu.2⟩ h15
    have hk' := hk.trans (near_eq hτI hr ht)
    rcases le_total u τ with h1 | h1
    · left
      rw [flankB_seg I0 hτI hk', ← ep]
      exact (seg_mem (base_cont D c) I0 hτI hτI.1).2 ⟨u, ⟨hu.1, h1⟩, rfl⟩
    · right
      have hg : cutOf J .redraw t D = (J.A.edge J.h t).gate J.e (J.deep D) := by unfold cutOf; rw [flank_some h]; rfl
      have e1 : cutB J .redraw k t = seg (base J D c) s τ :=
        cutB_seg hJ le_rfl hsI.1 hsτ.le hτI.2 hk' (by rw [hg, mem_gate]; exact hv) fun v hv1 hsv => by rw [hg, mem_gate]; exact hv' v hv1 hsv
      obtain ⟨a, ha, a1, a2⟩ := seg_cut hF hsI P.t_mem (hsτ.trans_le hτ.2) ⟨hsτ.le, hτ.2⟩
      have a3 : movedTo J.e (J.edgePiece t).off ((seg (path J D c) s T).part 0 a) = cutB J .redraw k t := by
        rw [a1, e1]; exact moved_seg hsI hτI
      have a5 : seg (path J D c) s T ∈ (J.edgePiece t).K := P.arc
      have a6 : (seg (path J D c) s T).trace ⊆ closure half := fun q hq => by
        obtain ⟨v, hv, rfl⟩ := (seg_mem hF hsI P.t_mem P.s_mem.2).1 hq
        exact P.half v ⟨hsI.1.trans hv.1, hv.2.trans P.t_mem.2⟩
      refine hC t (J.edgePiece t) (flank_some h) _ a5 a6 a ha a3 ?_
      have a4 : movedTo J.e (J.edgePiece t).off (seg (path J D c) τ T) = seg (base J D c) τ T := moved_seg hτI P.t_mem
      rw [a2, a4, ← ep]
      exact (seg_mem (base_cont D c) hτI P.t_mem hτ.2).2 ⟨u, ⟨h1, huT.le⟩, rfl⟩

end IGBlueprint.Lib.N11_4Tgg
