import IGBlueprint.Lib.N11_4SdoFlk
import IGBlueprint.Lib.N11_4SdgCut

/-! # Node 11.4, the end of a side: the path up to the gate at a point of the arrival

`WayV`: all clauses of `OKV` and `TidyX` which speak only of the path `way u m`, the middle and the first walk. `way_placed`: they hold at every point of `PlacedW`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N11_4Sdo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdj IGBlueprint.Lib.N11_4Rdn
open IGBlueprint.Lib.N12_2Fin (tip)
open Strand (Based)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {x y m : Curve} {u : Curve × Curve} {d : ChordData} {Dm : ℝ}

/-- The path up to the gate, beside the middle and the wall or the first walk. -/
structure WayV (Φ : Strand A) (x y : Curve) (u : Curve × Curve) (m : Curve) : Prop where
  behind : Behind Φ.J₁ Φ.s (ht Φ) (way u m) m
  fin_eq : (way u m).finish = m.finish
  simple : (way u m).Simple
  start : (way u m).start = Φ.a.turn (pt 0)
  half : (way u m).trace ⊆ closure half
  aim : Φ.b.turn (pt 0) ∉ (way u m).trace
  run : ∀ v ∈ Ioc (0 : ℝ) 1, (way u m).run v ≠ pole
  tip_half : (way u m).finish ∈ IGBlueprint.half
  tip_v : (zoomEnd Φ.J₁.e (ht Φ) m).finish ∈ (Φ.J₁.edgePiece Φ.s).F.box.v
  tip_off : ∀ t, (way u m).finish ∉ (flk Φ x y t).trace
  off : Disjoint (way u m).trace x.openTrace

/-- A point of the closed half plane on no end is on the open curve. -/
theorem open_of {x : Curve} (hx : halfChord x) {q : Sph} (h : q ∈ x.trace) (h1 : q ∈ half) : q ∈ x.openTrace := by
  obtain ⟨t, ht, rfl⟩ := h
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h => ?_, lt_of_le_of_ne ht.2 fun h => ?_⟩, rfl⟩
  · rw [← h, show x.run 0 = pt 0 from hx.1] at h1
    exact N15_1.pt_notMem_half (z := 0) rfl h1
  · rw [h, show x.run 1 = pole from hx.2.1] at h1
    exact N15_1.pole_notMem_half h1

theorem half_off_ray {s : Side} {q : Sph} (hq : q ∈ half) : q ∉ closure s.physicalRay := fun h => by
  rcases N14_1.closure_physicalRay s h with e | ⟨x₂, -, e⟩
  · exact N15_1.pole_notMem_half (e ▸ hq)
  · exact N15_1.pt_notMem_half (z := (x₂ : ℂ)) (by simp) (by rw [show pt (x₂ : ℂ) = q from e]; exact hq)

theorem ends_two (e : End) : (e.turn (pt 0) = pt 0 ∧ (oth e).turn (pt 0) = pole) ∨ (e.turn (pt 0) = pole ∧ (oth e).turn (pt 0) = pt 0) := by
  have h : End.top.turn (pt 0) = pole := N17_2Ends.exchange_pt_zero
  cases e
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr ⟨h, rfl⟩

/-- **The path up to the gate at a point of the arrival.** -/
theorem way_placed (G : Geo Φ) (B₀ : Based Φ.p Φ.L A Φ.a Φ.J₀) (B₁ : Based Φ.p Φ.L A Φ.b Φ.J₁) (ok : Φ.OK Dm) (hb : N11_4Sde.Boxed Φ.i Φ.b Φ.u)
    (P : PlacedW Φ x y u m d) : WayV Φ x y u m := by
  have L0 := G.pos
  have hy : Before Φ y := fun h => (P.first h).1
  have Hd := N11_4Sdc.head_placed G B₀ P
  obtain ⟨c, cs, ch, co, -, M, e1, e2⟩ := P.walk
  have cr := N11_3Fin.run_cont c
  have ic : InjOn c.run I := cs
  have eh : ht Φ = Φ.h Φ.b := ok.tied₁.deep.symm
  obtain ⟨g1, g2⟩ := act_box hb
  have g2' : Φ.J₁.e.wallValue (Φ.J₁.p.wall Φ.s) ≠ 0 := by rw [B₁.at_, B₁.prof]; exact g2
  -- the times
  have hn : Disjoint (Φ.path c).trace (Φ.V Φ.b) := by
    refine (G.dj Φ.a).mono (N11_4Sdc.path_near G B₀ hy cs ch M.dep) ?_
    rw [show oth Φ.a = Φ.b from oth_A _, (V_act g1).1]
    intro q hq
    have h3 := (N11_4.zoom_mem_near Φ.b (Φ.h Φ.b) _ _).1 (v_near (e' := Φ.b) (G.tube Φ.b g2) (mem_gate.1 hq))
    exact N11_4Rdn.near_mono (by linarith) h3
  obtain ⟨τ, β, T⟩ := N11_4Sdg.at_mid G M hn
  have hβ : β ∈ I := mem_I T.hτ I1 T.hβ
  have ew : way u m = seg c.run 0 β := by
    have := (T.way G).1
    rw [e1, e2, (T.thr G).1] at this
    exact this.symm
  have em : m = seg c.run τ β := by rw [← e2]; exact (T.arc G).1
  have wt : ∀ q, q ∈ (way u m).trace ↔ ∃ v ∈ Icc 0 β, c.run v = q := fun q => by rw [ew]; exact seg_mem cr I0 hβ hβ.1
  have fw : (way u m).finish = c.run β := by rw [ew]; exact (seg_ends cr I0 hβ).2
  have fm : m.finish = c.run β := by rw [em]; exact (seg_ends cr T.hτ hβ).2
  -- the ends of the walk
  have oa : oth Φ.a = Φ.b := oth_A _
  have c0 : c.run 0 = Φ.a.turn (pt 0) ∧ c.run 1 = Φ.b.turn (pt 0) ∧ c.trace ⊆ closure half := by
    rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
    · rw [hi, ite_eq_left rfl] at ch
      have ea : Φ.a = .bottom := by unfold Strand.a; rw [hi]; rfl
      have eb : Φ.b = .top := by unfold Strand.b; rw [hi]; rfl
      rw [ea, eb, show End.top.turn (pt 0) = pole from N17_2Ends.exchange_pt_zero]
      exact ch
    · rw [hi, ite_eq_right Bool.false_ne_true] at ch
      have ea : Φ.a = .top := by unfold Strand.a; rw [hi]; rfl
      have eb : Φ.b = .bottom := by unfold Strand.b; rw [hi]; rfl
      rw [ea, eb, show End.top.turn (pt 0) = pole from N17_2Ends.exchange_pt_zero]
      refine ⟨?_, ?_, (N14_1.trace_rev_eq c) ▸ ch.2.2⟩
      · exact (N11_4Sdc.rev_run1 c).symm.trans ch.2.1
      · exact (N11_4Sdc.rev_run0 c).symm.trans ch.1
  obtain ⟨c0, c1, ct⟩ := c0
  -- the gate
  have hvm : m.finish ∈ Φ.V Φ.b := Hd.hit
  have hbox : (Φ.J₁.edgePiece Φ.s).F.box = (lbl Φ Φ.b).B := by
    rw [show lbl Φ Φ.b = Φ.J₁.A.edge Φ.J₁.h Φ.s from ok.tied₁.edges Φ.s]
    exact (B₁.ok.models.edgeBox Φ.J₁.h Φ.s g2').box
  have gate : ∀ q, q ∈ Φ.V Φ.b ↔ dilation (Real.exp (-(Φ.J₁.e.sign * ht Φ))) q ∈ (Φ.J₁.edgePiece Φ.s).F.box.v := fun q => by
    rw [(V_act g1).1, mem_gate, hbox, B₁.at_, eh]; rfl
  have zf : (zoomEnd Φ.J₁.e (ht Φ) m).finish = dilation (Real.exp (-(Φ.J₁.e.sign * ht Φ))) m.finish :=
    N62_6Fin.finish_map' (N11_4ProtectedStroke.cont_zoom _ _).continuousOn
  have tv : (zoomEnd Φ.J₁.e (ht Φ) m).finish ∈ (Φ.J₁.edgePiece Φ.s).F.box.v := by rw [zf]; exact (gate _).1 hvm
  have V := (B₁.ok.models.edgeBox Φ.J₁.h Φ.s g2').valid
  have av : ∀ q ∈ (Φ.J₁.edgePiece Φ.s).F.box.v, q ∈ (Φ.J₁.edgePiece Φ.s).F.box.area := fun q hq => image_mono (fun _ h => h.1) hq
  have th : c.run β ∈ half := by
    rw [← fm]
    have h := V.1.2.2 (av _ tv)
    rw [zf] at h
    exact (dilationHomeo_mem_half (Real.exp_pos _) _).1 h
  have βne : ∀ v ∈ Icc (0 : ℝ) β, c.run v ≠ Φ.b.turn (pt 0) := fun v hv h => by
    have h1 : v = 1 := ic (mem_I I0 hβ hv) I1 (h.trans c1.symm)
    have h2 : β = 1 := le_antisymm hβ.2 (h1 ▸ hv.2)
    rw [h2, c1] at th
    have h3 := ends_two Φ.b
    rcases h3 with h3 | h3 <;> rw [h3.1] at th
    · exact N15_1.pt_notMem_half (z := 0) rfl th
    · exact N15_1.pole_notMem_half th
  have near_b : c.run β ∈ Φ.b.near (Φ.h Φ.b - 40 * Φ.L) := by
    rw [← fm]
    have h := hvm
    rw [(V_act g1).1] at h
    have := (N11_4.zoom_mem_near Φ.b (Φ.h Φ.b) _ _).1 (v_near (e' := Φ.b) (G.tube Φ.b g2) (mem_gate.1 h))
    exact N10_9Fin.near_mono (by linarith) this
  have offx : ∀ v ∈ I, c.run v ∉ x.openTrace := fun v hv h => disjoint_left.1 co ⟨v, hv, rfl⟩ h
  -- the reading from the tip
  have bx := M.boxed₁ hb
  rw [e2] at bx
  have ob : oth Φ.b = Φ.a := oth_B _
  have far : ∀ z ∈ (u.2.join u.1).trace, dilation (Real.exp (-(Φ.J₁.e.sign * ht Φ))) z ∈ (oth Φ.J₁.e).near (20 * Φ.J₁.L) := fun z hz => by
    have h := Hd.near₂ hz
    have es : Φ.b.sign * Φ.h Φ.b = Φ.a.sign * (-Φ.h Φ.b) := by
      have := N11_4Sdc.sign_oth Φ.b
      rw [ob] at this
      rw [this]; ring
    rw [B₁.at_, B₁.len, eh, ob, es]
    refine (N11_4.zoom_mem_near Φ.a (-Φ.h Φ.b) _ _).2 (N10_9Fin.near_mono ?_ h)
    linarith [G.deep Φ.a, G.deep Φ.b]
  have fst : (zoomEnd Φ.J₁.e (ht Φ) m).trace ∩ (Φ.J₁.edgePiece Φ.s).F.box.v ⊆ {(zoomEnd Φ.J₁.e (ht Φ) m).finish} := by
    rintro q ⟨hq, hqv⟩
    have hq' : q ∈ dilation (Real.exp (-(Φ.J₁.e.sign * ht Φ))) '' m.trace :=
      (N62_6Fin.trace_map' (N11_4ProtectedStroke.cont_zoom _ _).continuousOn) ▸ hq
    obtain ⟨p, hp, rfl⟩ := hq'
    rw [em] at hp
    obtain ⟨v, hv, rfl⟩ := (seg_mem cr T.hτ hβ T.hβ.1).1 hp
    have hvI : v ∈ I := mem_I T.hτ hβ hv
    have h1 : v = β := by
      by_contra hne
      exact T.ov v hvI (lt_of_le_of_ne hv.2 hne) ((gate _).2 hqv)
    rw [h1, zf, fm]; rfl
  have BH : Behind Φ.J₁ Φ.s (ht Φ) (way u m) m := by
    have q1 := bx.1; have q2 := bx.2.1; have q3 := bx.2.2
    refine back_facts B₁.ok g2' Hd.link₂ far ?_ ?_ ?_ tv fst
    · rw [B₁.at_, B₁.len, eh]; exact q1
    · rw [B₁.at_, eh]; exact q2
    · rw [B₁.at_, eh]; exact q3
  refine ⟨BH, fw.trans fm.symm, ?_, ?_, ?_, ?_, ?_, fw ▸ th, tv, ?_, ?_⟩
  · have h0 : 0 < β := lt_of_le_of_ne hβ.1 fun h => by
      rw [← h, c0] at th
      rcases ends_two Φ.a with h3 | h3 <;> rw [h3.1] at th
      · exact N15_1.pt_notMem_half (z := 0) rfl th
      · exact N15_1.pole_notMem_half th
    rw [ew]; exact simple_part ic cr I0 hβ h0
  · rw [ew]; exact (seg_ends cr I0 hβ).1.trans c0
  · intro q hq
    obtain ⟨v, hv, rfl⟩ := (wt q).1 hq
    exact ct ⟨v, mem_I I0 hβ hv, rfl⟩
  · intro hq
    obtain ⟨v, hv, h⟩ := (wt _).1 hq
    exact βne v hv h
  · intro v hv h
    have h1 : (way u m).run v ∈ (way u m).trace := ⟨v, ⟨hv.1.le, hv.2⟩, rfl⟩
    have ws : (way u m).Simple := by
      have h0 : 0 < β := lt_of_le_of_ne hβ.1 fun h => by
        rw [← h, c0] at th
        rcases ends_two Φ.a with h3 | h3 <;> rw [h3.1] at th
        · exact N15_1.pt_notMem_half (z := 0) rfl th
        · exact N15_1.pole_notMem_half th
      rw [ew]; exact simple_part ic cr I0 hβ h0
    have ws0 : (way u m).run 0 = Φ.a.turn (pt 0) := by
      show (way u m).start = _
      rw [ew]; exact (seg_ends cr I0 hβ).1.trans c0
    rcases ends_two Φ.a with h3 | h3
    · obtain ⟨v', hv', h'⟩ := (wt _).1 h1
      refine βne v' hv' (h'.trans (h.trans ?_))
      rw [← oa]; exact h3.2.symm
    · have := ws ⟨hv.1.le, hv.2⟩ I0 (h.trans (ws0.trans h3.1).symm)
      exact hv.1.ne' this
  · intro t h
    rw [fw] at h
    by_cases ht : t = Φ.s
    · subst ht
      exact half_off_ray th (flat_b (x := x) hb hy le_rfl ⟨h, near_b⟩)
    · rw [flk_opp Φ x y ht] at h
      exact offx β hβ (open_of P.mid.1.1 h th)
  · refine disjoint_left.2 fun q hq => ?_
    obtain ⟨v, hv, rfl⟩ := (wt q).1 hq
    exact offx v (mem_I I0 hβ hv)

end IGBlueprint.Lib.N11_4Sdo
