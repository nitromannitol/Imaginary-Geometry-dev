import IGBlueprint.Lib.N11_4SsaPth

/-!
# Node 11.4, the middle of a walk: `PoseStep`

`tip_V`, `tip_W`: the gates at an end do not contain the end. `launch_mem`, `launch_ne`: the launch point is on the path, and not its start.
`aim`: the path of a ready state does not pass the far end. `poseStep`: **a ready state is posed**, for both walks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N11_4Ssa

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdj IGBlueprint.Lib.N11_4Sdm
open IGBlueprint.Lib.N11_4Ssn (Posed PoseStep zone)
open IGBlueprint.Lib.N12_2Fin (tip tip_near near_iff level_iff)
open Strand (Based)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt}

/-- The tip of an end is in no neighbourhood of the other one. -/
theorem tip_far (e : End) (r : ℝ) : tip e ∉ (oth e).near r :=
  N11_4Sdc.near_off (r := -r) le_rfl _ (tip_near e _)

/-- A dilation keeps the two tips. -/
theorem zm_tip (e e' : End) (h : ℝ) : zm e h (tip e') = tip e' := by
  cases e'
  · show dilation _ (pt 0) = pt 0
    rw [N6_5.dilation_pt, mul_zero]
  · rfl

theorem tip_level (e : End) (d : ℝ) : tip e ∉ extendedLevel e d := fun h => by
  obtain ⟨h1, h2, -⟩ := level_iff.1 h
  cases e
  · exact h1 rfl
  · exact h2 rfl

/-- The first gate does not contain the end. -/
theorem tip_V (G : Geo Φ) (e : End) : tip e ∉ Φ.V e := fun h => by
  by_cases ha : e.activePart Φ.u Φ.i
  · rw [(V_act ha).1] at h
    exact tip_far e _ (zm_tip e e _ ▸ v_near (e' := oth e) (G.tube e (act_ne ha)) (mem_gate.1 h))
  · rw [(V_flat ha).1] at h
    exact tip_level e _ h

theorem tip_W (G : Geo Φ) (e : End) : tip e ∉ Φ.W e := fun h => by
  by_cases ha : e.activePart Φ.u Φ.i
  · rw [(V_act ha).2] at h
    have O := G.tube e (act_ne ha)
    have h1 := N11_4Rdn.band_near (e := oth e) O.pos (O.area (image_mono (fun _ h => h.1) (mem_gateW.1 h)))
    exact tip_far e _ (zm_tip e e _ ▸ h1)
  · rw [(V_flat ha).2] at h
    exact tip_level e _ h

theorem first_of (h : Ready Φ N₀ B₀ z) : N11_4Sdj.Before Φ z.y := h.around.first

/-- The way lies in the closed half plane. -/
theorem way_half (h : Ready Φ N₀ B₀ z) : (way z.u z.m).trace ⊆ closure half := by
  obtain ⟨φ, V, L, h1, -⟩ := h.lane
  exact h1.trans (closure_mono L.sub)

theorem way_near (G : Geo Φ) (B : Based Φ.p Φ.L A Φ.a Φ.J₀) (h : Ready Φ N₀ B₀ z) : (Φ.path (way z.u z.m)).trace ⊆ Zn Φ Φ.a :=
  near_front G B (first_of h) h.way.simple (h.way.start.trans (turn_zero _)) (way_half h) h.way.dep

theorem way_trace (h : Ready Φ N₀ B₀ z) : z.m.trace ⊆ (way z.u z.m).trace := by
  unfold way
  rw [N7_3Fin.trace_join (N11_4Ssn.way_links h).2]
  exact subset_union_right

/-- The launch point is on the last part of the way. -/
theorem launch_mem (h : Ready Φ N₀ B₀ z) : z.d.launch ∈ z.m.trace := by
  cases hz : z.μ with
  | fresh =>
    obtain ⟨-, e1, e2⟩ := h.fresh hz
    rw [e2, e1, N7_3Base.curve_trace_const]; rfl
  | launch => rw [(h.launch hz).1]; exact ⟨1, I1, rfl⟩
  | idle => exact (h.idle hz).2.2.2.2.1

theorem launch_ne (G : Geo Φ) (h : Ready Φ N₀ B₀ z) : z.d.launch ≠ (way z.u z.m).start := by
  rw [h.way.start, turn_zero]
  have off : z.d.launch ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b → z.d.launch ≠ tip Φ.a := fun h1 h2 => h1 (Or.inl (h2 ▸ tip_near _ _))
  cases hz : z.μ with
  | fresh =>
    obtain ⟨σ, τ, H⟩ := cut_front G h.way.front
    have hW := h.way.dep.hit
    rw [H.path, (seg_ends (N11_3Fin.run_cont _) I0 H.hτ).2, ← H.fin, ← (h.fresh hz).2.2] at hW
    exact fun h1 => tip_W G Φ.a (h1 ▸ hW)
  | launch =>
    refine off ?_
    rw [(h.launch hz).1]; exact (h.launch hz).2.2.1
  | idle => exact off (h.idle hz).2.2.2.2.2.1

/-- **The path of a ready state does not pass the far end.** -/
theorem aim (G : Geo Φ) (B : Based Φ.p Φ.L A Φ.a Φ.J₀) (h : Ready Φ N₀ B₀ z) : Φ.b.turn (pt 0) ∉ (way z.u z.m).trace := by
  rw [turn_zero]
  rintro ⟨t, ht, e⟩
  obtain ⟨σ, τ, H⟩ := cut_front G h.way.front
  have cr := N11_3Fin.run_cont (way z.u z.m)
  have near := way_near G B h
  have far : tip Φ.b ∉ Zn Φ Φ.a := fun h1 => by
    have h2 := tip_far Φ.b (Φ.h Φ.a - 40 * Φ.L)
    rw [show oth Φ.b = Φ.a from oth_B _] at h2
    exact h2 h1
  have lt : τ < t := by
    by_contra hn
    refine far (near ?_)
    rw [H.path, ← e]
    exact (seg_mem cr I0 H.hτ H.hτ.1).2 ⟨t, ⟨ht.1, not_lt.1 hn⟩, rfl⟩
  have later := fun v hv => H.later h.way.simple rfl h.link.symm (t := v) hv
  have hm : tip Φ.b ∈ z.m.trace := e ▸ later t ⟨lt.le, ht.2⟩
  cases hz : z.μ with
  | fresh =>
    rw [(h.fresh hz).2.1, N7_3Base.curve_trace_const, mem_singleton_iff, H.fin] at hm
    refine far (near ?_)
    rw [H.path, hm]
    exact (seg_mem cr I0 H.hτ H.hτ.1).2 ⟨τ, ⟨H.hτ.1, le_rfl⟩, rfl⟩
  | launch => exact disjoint_left.1 (h.launch hz).2.2.2.2 hm (tip_near _ _)
  | idle =>
    obtain ⟨-, -, hw, hV, -⟩ := h.idle hz
    obtain ⟨φ, V, L, -⟩ := h.lane
    have t1 : t ≠ 1 := fun h1 => by
      refine tip_V G Φ.b ?_
      rw [← e, h1, show (way z.u z.m).run 1 = z.m.finish from N11_4Ssn.way_finish h]
      exact hV
    refine no_turn L.simple h.way.simple H.hτ (fun v hv => N11_4Ssn.wal_eq (Φ := Φ) z.x z.y ▸ hw (later v hv)) ⟨lt, lt_of_le_of_ne ht.2 t1⟩ ?_
    rw [e]
    have h1 := L.chord
    cases Φ.b
    · exact Or.inl h1.1.symm
    · exact Or.inr h1.2.1.symm

/-- **A ready state is posed.** -/
theorem posed (G : Geo Φ) (B : Based Φ.p Φ.L A Φ.a Φ.J₀) (h : Ready Φ N₀ B₀ z) : Posed Φ (zone Φ z) z := by
  obtain ⟨p1, p2, p3, p4⟩ := N11_4Ssn.thr h.way.simple (way_trace h (launch_mem h)) (launch_ne G h)
  have sub : z.P.trace ⊆ (way z.u z.m).trace := N11_4Ssn.pre_trace h.way.simple p1
  obtain ⟨φ, V, L, h1, h2⟩ := h.lane
  exact
    { chart := h.good.2.1
      sub := h.good.2.2
      ordered := h.good.1.1
      lane := ⟨φ, V, L, sub.trans h1, h2⟩
      simple := p2
      start := p4.trans h.way.start
      tip := p3.symm
      off := h.way.off.mono_left sub
      goal := h.goal
      aim := fun h3 => aim G B h (sub h3)
      region := h.region
      banks := h.banks
      readings := h.readings }

theorem poseStep_of {Adm : Profile → ℝ → Scheme → Prop} (hv : ∀ p L A, Adm p L A → ∀ e, (A e).valid p e L) (i : Bool) (k : ℝ) (p : Profile) :
    PoseStep Adm i k p := by
  refine Eventually.of_forall fun L A hA J₀ J₁ h₀ h₁ s => ⟨80 * L, ?_⟩
  intro C D D₀ D₁ Φ ok N₀ B₀ z h
  exact posed (N11_4Sdc.geo_of (Φ := Φ) (hv p L A hA) h₀ h₁ le_rfl ok) h₀ h

/-- **`PoseStep`** for the labels of the scheme. -/
theorem poseStep (i : Bool) (k : ℝ) (p : Profile) : PoseStep N11_4Gek.AdmUsedK i k p := poseStep_of (fun _ _ _ h => h.used.1.redraw.1) i k p

end IGBlueprint.Lib.N11_4Ssa
