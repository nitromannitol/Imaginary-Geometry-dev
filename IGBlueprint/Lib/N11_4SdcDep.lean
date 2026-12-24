import IGBlueprint.Lib.N11_4SdjRoot

/-!
# Node 11.4, the carry step of the walks: the departure stays near its own end

`geo_of`: the geometry of a strand from its labels. `front_near`: a front of a box stays near the end of the box.
`path_near`: the path of a walk up to the gate at its first end stays near that end, whatever the state of the end is.
`Head`, `head_of`: what the carry step needs of the two parts before the arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Sdc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Rdj
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sdj
open IGBlueprint.Lib.N12_2Fin (tip ray_unique level_near)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {c y : Curve} {Dm : ℝ}

theorem geo_of (hv : ∀ e, (A e).valid Φ.p e Φ.L) (B₀ : Strand.Based Φ.p Φ.L A Φ.a Φ.J₀) (B₁ : Strand.Based Φ.p Φ.L A Φ.b Φ.J₁)
    (hD : 80 * Φ.L ≤ Dm) (ok : Φ.OK Dm) : Geo Φ := by
  have L0 : 0 < Φ.L := B₀.len ▸ B₀.ok.pos
  have dp : ∀ e, Φ.D ≤ Φ.h e := fun e =>
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) L0.le)).trans (le_max_left _ _)
  have hd := ok.deep
  refine ⟨hv, L0, fun e he => ?_, fun e => by linarith [dp e]⟩
  have key : ∀ (J : Junction), Strand.Based Φ.p Φ.L A e J → lbl Φ e = J.A.edge J.h Φ.s → TubeOK (wide (lbl Φ e)) e Φ.L :=
    fun J B hl => by
      rw [hl, ← B.len]
      have := tubeOK_edge B.ok (s := Φ.s) (by rw [B.at_, B.prof]; exact he)
      rwa [B.at_] at this
  rcases end_cases Φ.i e with h | h
  · subst h; exact key _ B₀ (ok.tied₀.edges Φ.s)
  · subst h; exact key _ B₁ (ok.tied₁.edges Φ.s)

theorem half_cl : half ⊆ closure half := subset_closure

/-- **A front stays near the end of its box.** -/
theorem front_near {F : BoxData} {N : ℕ} {H L : ℝ} {e : End} {B : ArcLabel} (hB : F.box = B.B) (hO : F.outer = B.broad)
    (hV : N11_4R.boxValid F N H) (O : TubeOK (wide B) e L) {z : Curve} (hz : F.front z) (hh : z.trace ⊆ closure half) :
    z.trace ⊆ e.near (-40 * L) := by
  have L0 := O.pos
  obtain ⟨h1, -, h3, h4, -⟩ := hz
  have hK := (hV.2.2.2.2.2.2.2.1 _ h3).2.2.2
  have ar : ∀ q ∈ (F.box.crossing z).trace, q ∈ e.near (-40 * L) := fun q hq => by
    obtain ⟨w, hw, rfl⟩ := hK hq
    exact N11_4Rdn.band_near L0 (O.area (show F.box.F w ∈ B.B.area from hB ▸ ⟨w, hw.1.1, rfl⟩))
  have zr := N11_3Fin.run_cont z
  obtain ⟨T, σ, C, -⟩ := N11_3Fin.exists_cut hV.1 z
  have hσ : σ ∈ I := mem_I I0 C.T_mem C.σ_mem
  have h5 : (F.box.toV z).rev.trace ⊆ e.near (-(4 * L)) := by
    refine follows_near O.broad (show B.broad.follows _ from hO ▸ h4) ?_
    rw [N11_4Rdn.trace_rev', C.toV]
    refine Subset.trans ?_ hh
    intro q hq
    obtain ⟨u, hu, rfl⟩ := (seg_mem zr I0 hσ hσ.1).1 hq
    exact ⟨u, mem_I I0 hσ hu, rfl⟩
  intro q hq
  rw [h1, C.toW] at hq
  obtain ⟨u, hu, rfl⟩ := (seg_mem zr I0 C.T_mem C.T_mem.1).1 hq
  rcases le_total u σ with h | h
  · refine N11_4Rdn.near_mono (by linarith) (h5 ?_)
    rw [N11_4Rdn.trace_rev', C.toV]
    exact (seg_mem zr I0 hσ hσ.1).2 ⟨u, ⟨hu.1, h⟩, rfl⟩
  · refine ar _ ?_
    rw [C.cross]
    exact (seg_mem zr hσ C.T_mem C.σ_mem.2).2 ⟨u, ⟨h, hu.2⟩, rfl⟩

/-- **The path up to the gate at the first end stays near this end.** -/
theorem path_near (G : Geo Φ) (B₀ : Strand.Based Φ.p Φ.L A Φ.a Φ.J₀) (hy : Before Φ y) (hs : c.Simple)
    (hh : halfChord (chord Φ.i c)) (hd : Φ.Dep y c) : (Φ.path c).trace ⊆ Zn Φ Φ.a := by
  have cr := N11_3Fin.run_cont c
  have ic : InjOn c.run I := hs
  have L0 := G.pos
  obtain ⟨-, τ, -, -, hτ, -, e1, -⟩ := any_pieces G c
  have dA : dir Φ.i Φ.a c.run = c.run := dir_A _ _
  have hW := hd.hit
  rw [e1, (seg_ends cr I0 hτ).2] at hW
  rcases states Φ.i Φ.a Φ.u with h | h | h
  · obtain ⟨-, h2⟩ := act_box h
    have hw : Φ.J₀.e.wallValue (Φ.J₀.p.wall Φ.s) ≠ 0 := by rw [B₀.at_, B₀.prof]; exact h2
    have O := tubeOK_edge B₀.ok hw
    have V := B₀.ok.models.edgeBox Φ.J₀.h Φ.s hw
    have f := hd.boxed h
    have hz := half_zoom (e := Φ.a) (h := Φ.h Φ.a) hh (dir_cont (i := Φ.i) (e := Φ.a) cr) (out_chord cr (seg_run c))
    rw [dA] at hz
    have ez : zoomEnd Φ.a (Φ.h Φ.a) (Φ.path c) = seg (fun u => zm Φ.a (Φ.h Φ.a) (c.run u)) 0 τ := by
      rw [e1]; exact zoom_seg Φ.a _ cr I0 hτ
    have zc := zcont Φ.a (Φ.h Φ.a) cr
    have n := front_near V.box V.outer V.valid O f (by
      rw [ez]
      intro q hq
      obtain ⟨u, hu, rfl⟩ := (seg_mem zc I0 hτ hτ.1).1 hq
      exact hz u (mem_I I0 hτ hu))
    rw [B₀.at_, B₀.len, ez] at n
    intro q hq
    rw [e1] at hq
    obtain ⟨u, hu, rfl⟩ := (seg_mem cr I0 hτ hτ.1).1 hq
    have := (zoom_mem_near Φ.a (Φ.h Φ.a) _ _).1 (n ((seg_mem zc I0 hτ hτ.1).2 ⟨u, hu, rfl⟩))
    exact N11_4Rdn.near_mono (by linarith) this
  · have f := hd.flat h
    rw [(V_flat (act_flat h)).2] at hW
    rw [e1] at f ⊢
    have h3 : ∀ v ∈ Icc 0 τ, c.run v ∈ closure Φ.s.physicalRay := fun v hv => f ((seg_mem cr I0 hτ hτ.1).2 ⟨v, hv, rfl⟩)
    intro q hq
    obtain ⟨u, hu, rfl⟩ := (seg_mem cr I0 hτ hτ.1).1 hq
    by_cases h4 : c.run u ∈ Φ.a.near (Φ.h Φ.a)
    · exact N11_4Rdn.near_mono (by linarith) h4
    · have t0 := (dir_ends (e := Φ.a) cr (seg_run c) hh).1
      rw [dA] at t0
      obtain ⟨v, hv, h5⟩ := meets' cr t0 (mem_I I0 hτ hu) h4
      have h6 := ray_unique (h3 v ⟨hv.1, hv.2.trans hu.2⟩) (h3 τ ⟨hτ.1, le_rfl⟩) h5 hW
      have h8 : v = τ := ic (mem_I I0 hτ ⟨hv.1, hv.2.trans hu.2⟩) hτ h6
      rw [show u = τ from le_antisymm hu.2 (h8 ▸ hv.2)]
      exact level_near (by linarith) hW
  · have yr := N11_3Fin.run_cont y
    obtain ⟨θ, ω, T⟩ := end_times G.first first_before (first_test (hy h.1)) Φ.a
    have E := T.at_
    rw [show (fst₁ Φ).i = true from rfl] at E
    have yd : ContinuousOn (dir true Φ.a y.run) I := dir_cont yr
    have e2 : Φ.path (Φ.a.outward y) = seg (dir true Φ.a y.run) 0 ω := by
      have h7 : Φ.a.outward y = seg (dir true Φ.a y.run) 0 1 := out_chord (i := true) yr (seg_run y)
      unfold Strand.path
      rw [h7]
      have w1 := (V_twin h).2.1
      refine hit_up yd I0 I1 E.mem (G.W_closed Φ.a) (fun u hu _ h9 => ?_) ?_
      · rw [← w1]; exact E.w_off u hu h9
      · rw [← w1]; exact E.at_w
    rw [hd.twin h, e2]
    intro q hq
    obtain ⟨u, hu, rfl⟩ := (seg_mem yd I0 E.mem E.mem.1).1 hq
    exact E.near u hu

/-- What the carry step needs of the crossing `q`, the part `o` before it and the arc `m`. -/
structure Head (Φ : Strand A) (u : Curve × Curve) (m : Curve) : Prop where
  arc : m.Simple
  both : (u.1.join m).Simple
  near₁ : u.1.trace ⊆ Zn Φ Φ.a
  near₂ : (u.2.join u.1).trace ⊆ Zn Φ Φ.a
  link₁ : u.1.finish = m.start
  link₂ : (u.2.join u.1).finish = m.start
  hit : m.finish ∈ Φ.V Φ.b

theorem head_of (G : Geo Φ) (B₀ : Strand.Based Φ.p Φ.L A Φ.a Φ.J₀) (hy : Before Φ y) (hs : c.Simple)
    (hh : halfChord (chord Φ.i c)) (hd : Φ.Mid y c) : Head Φ (Φ.front c) (Φ.arc c) := by
  have cr := N11_3Fin.run_cont c
  have ic : InjOn c.run I := hs
  have near := path_near G B₀ hy hs hh hd.dep
  obtain ⟨σ, τ, β, hσ, hτ, hβ, e1, e2, e3, e4, -⟩ := any_pieces G c
  have hσI := mem_I I0 hτ hσ
  have hβI := mem_I hτ I1 hβ
  have sm := hd.simple
  have lt : τ < β := lt_of_le_of_ne hβ.1 fun h => by
    have := sm I0 I1 (by
      rw [e4, ← h]
      exact (seg_ends cr hτ hτ).1.trans (seg_ends cr hτ hτ).2.symm)
    exact zero_ne_one this
  have j : (Φ.out c).join (Φ.cross c) = Φ.path c := by rw [e3, e2, e1]; exact seg_join' cr I0 hτ hσ
  refine ⟨sm, ?_, ?_, ?_, ?_, ?_, hd.hit⟩
  · show ((Φ.cross c).join (Φ.arc c)).Simple
    rw [e2, e4, seg_join' cr hσI hβI ⟨hσ.2, hβ.1⟩]
    exact simple_part ic cr hσI hβI (hσ.2.trans_lt lt)
  · refine Subset.trans ?_ near
    show (Φ.cross c).trace ⊆ _
    rw [e2, e1]
    intro q hq
    obtain ⟨u, hu, rfl⟩ := (seg_mem cr hσI hτ hσ.2).1 hq
    exact (seg_mem cr I0 hτ hτ.1).2 ⟨u, ⟨hσ.1.trans hu.1, hu.2⟩, rfl⟩
  · show ((Φ.out c).join (Φ.cross c)).trace ⊆ _
    rw [j]; exact near
  · show (Φ.cross c).finish = _
    rw [e2, e4, (seg_ends cr hσI hτ).2, (seg_ends cr hτ hβI).1]
  · show ((Φ.out c).join (Φ.cross c)).finish = _
    rw [j, e1, e4, (seg_ends cr I0 hτ).2, (seg_ends cr hτ hβI).1]

end IGBlueprint.Lib.N11_4Sdc
