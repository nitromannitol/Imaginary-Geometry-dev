import IGBlueprint.Lib.N11_4SsnLnk
import IGBlueprint.Lib.N11_4SdcCar

/-!
# Node 11.4, the middle of a walk: the path in its pieces

`near_front`: a path which begins at the tip of its first end, in the closed half plane, stays near this end up to its first gate
(`N11_4Sdc.path_near` for a path which need not be a whole chord).
`Cut`, `cut_front`: the times of a path `way u m` whose pieces before the arc are `u`.
`no_turn`: a simple path along an arc does not pass an end of the arc at an inner time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Ssa

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Rdj
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdj IGBlueprint.Lib.N11_4Sdc
open IGBlueprint.Lib.N12_2Fin (tip ray_unique level_near)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {c y m : Curve} {u : Curve × Curve}

/-- **The path up to the gate at the first end stays near this end.** -/
theorem near_front (G : Geo Φ) (B₀ : Strand.Based Φ.p Φ.L A Φ.a Φ.J₀) (hy : N11_4Sdj.Before Φ y) (hs : c.Simple)
    (h0 : c.start = tip Φ.a) (hh : c.trace ⊆ closure half) (hd : Φ.Dep y c) : (Φ.path c).trace ⊆ Zn Φ Φ.a := by
  have cr := N11_3Fin.run_cont c
  have ic : InjOn c.run I := hs
  have L0 := G.pos
  obtain ⟨-, τ, -, -, hτ, -, e1, -⟩ := any_pieces G c
  have hW := hd.hit
  rw [e1, (seg_ends cr I0 hτ).2] at hW
  rcases states Φ.i Φ.a Φ.u with h | h | h
  · obtain ⟨-, h2⟩ := act_box h
    have hw : Φ.J₀.e.wallValue (Φ.J₀.p.wall Φ.s) ≠ 0 := by rw [B₀.at_, B₀.prof]; exact h2
    have O := tubeOK_edge B₀.ok hw
    have V := B₀.ok.models.edgeBox Φ.J₀.h Φ.s hw
    have f := hd.boxed h
    have ez : zoomEnd Φ.a (Φ.h Φ.a) (Φ.path c) = seg (fun u => zm Φ.a (Φ.h Φ.a) (c.run u)) 0 τ := by
      rw [e1]; exact zoom_seg Φ.a _ cr I0 hτ
    have zc := zcont Φ.a (Φ.h Φ.a) cr
    have n := front_near V.box V.outer V.valid O f (by
      rw [ez]
      intro q hq
      obtain ⟨u, hu, rfl⟩ := (seg_mem zc I0 hτ hτ.1).1 hq
      exact N6_5.dilation_mapsTo_closure_half (Real.exp_pos _) (hh ⟨u, mem_I I0 hτ hu, rfl⟩))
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
    · obtain ⟨v, hv, h5⟩ := meets' cr h0 (mem_I I0 hτ hu) h4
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

/-- The times of the path `c`: up to `σ` it is `u.2`, up to `τ` the crossing `u.1`, then it runs on `m`. -/
structure Cut (Φ : Strand A) (u : Curve × Curve) (c : Curve) (σ τ : ℝ) : Prop where
  hσ : σ ∈ Icc 0 τ
  hτ : τ ∈ I
  path : Φ.path c = seg c.run 0 τ
  fst : u.1 = seg c.run σ τ
  snd : u.2 = seg c.run 0 σ
  link : u.2.finish = u.1.start
  head : u.2.join u.1 = seg c.run 0 τ
  fin : u.1.finish = c.run τ
  fin' : (u.2.join u.1).finish = c.run τ
  arc : ∃ β ∈ Icc τ 1, Φ.arc c = seg c.run τ β

theorem cut_front (G : Geo Φ) (h : Φ.front c = u) : ∃ σ τ, Cut Φ u c σ τ := by
  subst h
  have cr := N11_3Fin.run_cont c
  obtain ⟨σ, τ, β, hσ, hτ, hβ, e1, e2, e3, e4, -⟩ := any_pieces G c
  have hσI := mem_I I0 hτ hσ
  have j : (Φ.out c).join (Φ.cross c) = seg c.run 0 τ := by rw [e3, e2]; exact seg_join' cr I0 hτ hσ
  refine ⟨σ, τ, hσ, hτ, e1, e2, e3, ?_, j, ?_, ?_, β, hβ, e4⟩
  · show (Φ.out c).finish = (Φ.cross c).start
    rw [e2, e3, (seg_ends cr I0 hσI).2, (seg_ends cr hσI hτ).1]
  · show (Φ.cross c).finish = _
    rw [e2, (seg_ends cr hσI hτ).2]
  · show ((Φ.out c).join (Φ.cross c)).finish = _
    rw [j, (seg_ends cr I0 hτ).2]

/-- After the crossing the path runs on `m`. -/
theorem Cut.later {σ τ : ℝ} (hc : c.Simple) (H : Cut Φ u c σ τ) (e : c = way u m) (hl : u.1.finish = m.start) {t : ℝ} (ht : t ∈ Icc τ 1) :
    c.run t ∈ m.trace := by
  have l : (u.2.join u.1).finish = m.start := H.fin'.trans (H.fin.symm.trans hl)
  rcases ht.1.eq_or_lt with h | h
  · rw [← h, ← H.fin, hl]; exact ⟨0, I0, rfl⟩
  have hI := mem_I H.hτ I1 ht
  have h1 : c.run t ∈ (way u m).trace := e ▸ ⟨t, hI, rfl⟩
  unfold way at h1
  rw [N7_3Fin.trace_join l, H.head] at h1
  refine h1.resolve_left fun h2 => ?_
  obtain ⟨v, hv, h3⟩ := (seg_mem (N11_3Fin.run_cont c) I0 H.hτ H.hτ.1).1 h2
  have := hc (mem_I I0 H.hτ hv) hI h3
  linarith [hv.2]

/-- **A simple path along an arc does not pass an end of the arc at an inner time.** -/
theorem no_turn {η : Curve} (hη : η.Simple) (hc : c.Simple) {τ t : ℝ} (hτ : τ ∈ I) (h : ∀ v ∈ Icc τ 1, c.run v ∈ η.trace) (ht : t ∈ Ioo τ 1)
    (he : c.run t = η.start ∨ c.run t = η.finish) : False := by
  choose! g gI gr using h
  have ηr := N11_3Fin.run_cont η
  have cr := N11_3Fin.run_cont c
  have sub : Icc τ 1 ⊆ I := Icc_subset_Icc_left hτ.1
  have ig : InjOn g (Icc τ 1) := fun a ha b hb hab => hc (sub ha) (sub hb) (by rw [← gr a ha, ← gr b hb, hab])
  have cg : ContinuousOn g (Icc τ 1) := by
    have emb : IsClosedEmbedding (Set.domRestrict (Icc (0:ℝ) 1) η.run) :=
      (continuousOn_iff_continuous_domRestrict.1 ηr).isClosedEmbedding (injOn_iff_injective.1 hη)
    rw [continuousOn_iff_continuous_domRestrict]
    let g' : Icc τ 1 → I := fun v => ⟨g v, gI v v.2⟩
    have h1 : Continuous g' := by
      rw [emb.isInducing.continuous_iff]
      have : Set.domRestrict (Icc (0:ℝ) 1) η.run ∘ g' = Set.domRestrict (Icc τ 1) c.run := funext fun v => gr v v.2
      rw [this]
      exact continuousOn_iff_continuous_domRestrict.1 (cr.mono sub)
    exact continuous_subtype_val.comp h1
  have hτ1 : τ ≤ 1 := hτ.2
  have m0 : τ ∈ Icc τ 1 := ⟨le_rfl, hτ1⟩
  have m1 : (1 : ℝ) ∈ Icc τ 1 := ⟨hτ1, le_rfl⟩
  have mt : t ∈ Icc τ 1 := ⟨ht.1.le, ht.2.le⟩
  have key : g t = 0 ∨ g t = 1 := by
    rcases he with he | he
    · exact Or.inl (hη (gI t mt) I0 ((gr t mt).trans he))
    · exact Or.inr (hη (gI t mt) I1 ((gr t mt).trans he))
  have a := gI τ m0; have b := gI 1 m1
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hτ1 cg ig with h | h
  · have h1 := h m0 mt ht.1; have h2 := h mt m1 ht.2
    rcases key with k | k <;> rw [k] at h1 h2
    · exact absurd a.1 (not_le.2 h1)
    · exact absurd b.2 (not_le.2 h2)
  · have h1 := h m0 mt ht.1; have h2 := h mt m1 ht.2
    rcases key with k | k <;> rw [k] at h1 h2
    · exact absurd b.1 (not_le.2 h2)
    · exact absurd a.2 (not_le.2 h1)

end IGBlueprint.Lib.N11_4Ssa
