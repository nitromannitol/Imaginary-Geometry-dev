import IGBlueprint.Lib.N11_4SdjEvt

/-!
# Node 11.4, `JoinPart` of the walks: from the events to the outer parts

`sees_of_arr`: a walk which passes the three events has outer parts as `Sees` asks, if they have no wall interval at a boxed end.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N11_4Sdj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Rdj
open IGBlueprint.Lib.N11_4Sde

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {e : End} {c y : Curve} {F : ℝ → Sph} {θ ω b : ℝ}

/-- Near a boxed end the walk has no wall interval. -/
def NoWall (Φ : Strand A) (c : Curve) : Prop := ∀ e, N11_4Sde.Boxed Φ.i e Φ.u → ∀ o : Curve, o.trace ⊆ c.trace →
  o.trace ⊆ e.near (Φ.h e - 4 * Φ.L) → noRealInterval o Φ.s

theorem path_times (G : Geo Φ) (h : (Φ.path c).finish ∈ Φ.W Φ.a) :
    ∃ τ ∈ I, c.run τ ∈ Φ.W Φ.a ∧ (∀ u ∈ I, u < τ → c.run u ∉ Φ.W Φ.a) ∧ Φ.path c = seg c.run 0 τ := by
  have cr := N11_3Fin.run_cont c
  obtain ⟨τ, hτ, h1, -, h3⟩ := seg_through cr I0 I1 (G.W_closed Φ.a)
  simp only [sub_zero, one_mul, zero_add] at h1 h3
  rw [← seg_run c] at h3
  have h4 : Φ.path c = seg c.run 0 τ := h3
  rw [h4, (seg_ends cr I0 hτ).2] at h
  exact ⟨τ, hτ, h, h1, h4⟩

theorem sees_of_arr (P : Place Φ) (hy : Before Φ y) (hs : (chord Φ.i c).Simple) (hh : halfChord (chord Φ.i c)) (N : NoWall Φ c)
    (H : Φ.Arr y c) : Sees Φ y c := by
  have G := P.geo
  have ic : InjOn c.run I := simple_chord hs
  have cr := N11_3Fin.run_cont c
  have dA : dir Φ.i Φ.a c.run = c.run := dir_A _ _
  have dB : dir Φ.i Φ.b c.run = fun u => c.run (1 - u) := dir_B _ _
  have xa : Φ.a.outward (chord Φ.i c) = seg c.run 0 1 := by rw [out_chord cr (seg_run c), dA]
  have xb : Φ.b.outward (chord Φ.i c) = seg (dir Φ.i Φ.b c.run) 0 1 := out_chord cr (seg_run c)
  have cb : ContinuousOn (dir Φ.i Φ.b c.run) I := dir_cont cr
  have sub : ∀ {a b : ℝ}, a ∈ I → b ∈ I → a ≤ b → (seg c.run a b).trace ⊆ c.trace := fun {a b} ha hb hab q hq => by
    obtain ⟨u, hu, rfl⟩ := (seg_mem cr ha hb hab).1 hq
    exact ⟨u, mem_I ha hb hu, rfl⟩
  have dep := H.mid.dep
  obtain ⟨τ, hτ, wτ, ow, e1⟩ := path_times G dep.hit
  refine ⟨hy, hs, hh, dep.hit, ?_, ?_⟩
  · rcases states Φ.i Φ.a Φ.u with h | h | h
    · obtain ⟨g1, g2⟩ := act_box h
      have O := G.tube Φ.a g2
      have hB : (lbl Φ Φ.a).B.valid := O.box
      have k6 : (Φ.J₀.edgePiece Φ.s).F.outer = (lbl Φ Φ.a).broad := by
        obtain ⟨ok, he, hL, hp, hl, -⟩ := P.at₀
        have hw' : Φ.J₀.e.wallValue (Φ.J₀.p.wall Φ.s) ≠ 0 := by rw [hp, he]; exact g2
        rw [hl]; exact (ok.models.edgeBox Φ.J₀.h Φ.s hw').outer
      have k7 : (Φ.J₀.edgePiece Φ.s).F.box = (lbl Φ Φ.a).B := by
        obtain ⟨ok, he, hL, hp, hl, -⟩ := P.at₀
        have hw' : Φ.J₀.e.wallValue (Φ.J₀.p.wall Φ.s) ≠ 0 := by rw [hp, he]; exact g2
        rw [hl]; exact (ok.models.edgeBox Φ.J₀.h Φ.s hw').box
      have cz : ContinuousOn (fun u => zm Φ.a (Φ.h Φ.a) (c.run u)) I := zcont _ _ cr
      have fr := dep.boxed h
      rw [e1, zseg _ _ cr I0 hτ] at fr
      obtain ⟨-, -, -, fr4, fr5⟩ := fr
      change (Φ.J₀.edgePiece Φ.s).F.outer.follows ((Φ.J₀.edgePiece Φ.s).F.box.toV _).rev at fr4
      have fr6 : ((Φ.J₀.edgePiece Φ.s).F.box.toV _).finish ∈ (Φ.J₀.edgePiece Φ.s).F.box.v := fr5.1
      rw [k6, k7] at fr4
      rw [k7] at fr6
      -- the first time on `w`
      rw [(V_act g1).2] at wτ ow
      have hw : (lbl Φ Φ.a).B.toW (seg (fun u => zm Φ.a (Φ.h Φ.a) (c.run u)) 0 1) = seg (fun u => zm Φ.a (Φ.h Φ.a) (c.run u)) 0 τ :=
        hit_up cz I0 I1 hτ (w_closed hB) (fun u hu _ h1 h2 => ow u hu h1 (mem_gateW.2 h2)) (mem_gateW.1 wτ)
      obtain ⟨σ, T, hσ, hT, -, oT, a1, -, a3, -⟩ := cut_times hB cz
      have eT : T = τ := by
        have h1 := hw.symm.trans a1
        exact (zinj _ _ ic) hT hτ (seg_finish cz cz I0 hτ I0 hT h1).2.symm
      subst eT
      rw [← hw, toV_toW hB, a3] at fr4 fr6
      have hσI := mem_I I0 hT hσ
      rw [(seg_ends cz I0 hσI).2] at fr6
      rw [seg_rev cz I0 hσI] at fr4
      have vσ : c.run σ ∈ Φ.V Φ.a := by rw [(V_act g1).1]; exact mem_gate.2 fr6
      have e3 := (cross_eq G hT hσ vσ (fun u hu h1 h2 h3 => oT u hu h1 h2 (by rw [(V_act g1).1] at h3; exact mem_gate.1 h3)) e1).2
      have nr : ∀ u ∈ Icc 0 σ, c.run u ∈ Φ.a.near (Φ.h Φ.a - 4 * Φ.L) := near_of_follows O hh cr xa hσI fr4
      rw [e3]
      refine ⟨by rw [(seg_ends cr I0 hσI).2]; exact vσ, fun _ => ⟨?_, ?_⟩, fun h3 => absurd g1 (act_flat h3), fun h3 => ?_⟩
      · rw [zseg _ _ cr I0 hσI, seg_rev cz I0 hσI]; exact fr4
      · refine N Φ.a h _ (sub I0 hσI hσI.1) fun q hq => ?_
        obtain ⟨u, hu, rfl⟩ := (seg_mem cr I0 hσI hσI.1).1 hq
        exact nr u hu
      · unfold N11_4Sde.Boxed at h; rw [h3.1] at h
        exact absurd h3.2 (not_lt.2 (le_of_lt h))
    · have g1 := act_flat h
      have vw : Φ.V Φ.a = Φ.W Φ.a := (V_flat g1).1.trans (V_flat g1).2.symm
      have e3 := (cross_eq G hτ ⟨hτ.1, le_rfl⟩ (by rw [vw]; exact wτ) (fun u hu h1 h2 => absurd h1 (not_lt.2 h2)) e1).2
      rw [e3, ← e1]
      exact ⟨by rw [vw]; exact dep.hit, fun h3 => absurd (act_box h3).1 g1, fun _ => dep.flat h, fun h3 => absurd (act_twin h3).1 g1⟩
    · obtain ⟨g1, g2⟩ := act_twin h
      have fy := hy h.1
      have yr := N11_3Fin.run_cont y
      obtain ⟨r, w, R, -, -⟩ := all_times G.first first_before (first_test fy)
      have E := (R Φ.a).at_
      rw [(V_twin h).1, (V_twin h).2.1] at E
      change EndAt _ _ _ (dir true Φ.a y.run) _ _ at E
      have cy : ContinuousOn (dir true Φ.a y.run) I := dir_cont yr
      have oy : Φ.a.outward y = seg (dir true Φ.a y.run) 0 1 := out_chord (i := true) yr (seg_run y)
      have e2 : Φ.path (Φ.a.outward y) = seg (dir true Φ.a y.run) 0 (w Φ.a) := by
        show (Φ.a.outward y).through _ = _
        rw [oy]; exact hit_up cy I0 I1 E.mem (G.W_closed _) (fun u hu _ h => E.w_off u hu h) E.at_w
      have e3 : seg (dir true Φ.a y.run) 0 (w Φ.a) = seg c.run 0 τ := by rw [← e2, ← dep.twin h, e1]
      obtain ⟨σ, hσ, b1, b2, b3⟩ := seg_move cy cr I0 E.mem I0 hτ hτ.1 e3 E.le
      have hσI := mem_I I0 hτ hσ
      have e4 := (cross_eq G hτ hσ (b1 ▸ E.at_v) (fun u hu h1 h2 h3 => by
        obtain ⟨u', hu', b4, -⟩ := seg_move cr cy hσI hτ E.memθ E.mem E.le.2 b3.symm ⟨h1.le, h2⟩
        have h5 : u' = r Φ.a := le_antisymm (not_lt.1 fun h5 => E.v_off u' (mem_I E.memθ E.mem hu') h5 (b4 ▸ h3)) hu'.1
        exact h1.ne (ic hσI hu (by rw [b4, h5, b1]))) e1).2
      have q2 := read_cut ((firstTest_iff y).1 fy).1 cy oy E.memθ (G.V_closed _) E.at_v E.v_off
      rw [e4]
      refine ⟨by rw [(seg_ends cr I0 hσI).2]; exact b1 ▸ E.at_v, fun h3 => ?_, fun h3 => absurd g1 (act_flat h3), fun _ => by rw [q2, b2]⟩
      unfold N11_4Sde.Boxed at h3; rw [h.1] at h3
      exact absurd h.2 (not_lt.2 (le_of_lt h3))
  · obtain ⟨-, τ', β, -, hτ', hβ, -, -, -, b4, b5⟩ := any_pieces G c
    have hβI := mem_I hτ' I1 hβ
    have vβ : c.run β ∈ Φ.V Φ.b := by have := H.mid.hit; rwa [b4, (seg_ends cr hτ' hβI).2] at this
    have rv : (Φ.tail c).rev = seg c.run 1 β := by rw [b5, seg_rev cr hβI I1]
    refine ⟨by rw [rv, (seg_ends cr I1 hβI).2]; exact vβ, fun h => ?_, fun h => ?_, fun h => H.twin h⟩
    · obtain ⟨g1, g2⟩ := act_box h
      have k6 : Φ.F₁.F.outer = (lbl Φ Φ.b).broad := by
        obtain ⟨ok, he, hL, hp, hl, -⟩ := P.at₁
        have hw' : Φ.J₁.e.wallValue (Φ.J₁.p.wall Φ.s) ≠ 0 := by rw [hp, he]; exact g2
        rw [hl]; exact (ok.models.edgeBox Φ.J₁.h Φ.s hw').outer
      have fo := H.boxed h
      rw [k6] at fo
      refine ⟨by rw [zoom_rev, N14_1.rev_rev_curve]; exact fo, N Φ.b h _ ?_ ?_⟩
      · rw [N11_4Rdn.trace_rev', b5]; exact sub hβI I1 hβI.2
      · rw [b5, zseg _ _ cr hβI I1] at fo
        have k7 := seg_flip (fun u => zm Φ.b (Φ.h Φ.b) (c.run u)) (1 - β) 0
        rw [sub_zero, sub_sub_cancel] at k7
        rw [← k7] at fo
        have nr := near_of_follows (F := dir Φ.i Φ.b c.run) (G.tube Φ.b g2) hh cb xb (flip_mem hβI) (by rw [dB]; exact fo)
        rw [N11_4Rdn.trace_rev', b5]
        rintro q hq
        obtain ⟨u, hu, rfl⟩ := (seg_mem cr hβI I1 hβI.2).1 hq
        have := nr (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
        rw [dB] at this
        change c.run (1 - (1 - u)) ∈ _ at this
        rwa [sub_sub_cancel] at this
    · rw [N11_4Rdn.trace_rev']; exact H.flat h

end IGBlueprint.Lib.N11_4Sdj

end
