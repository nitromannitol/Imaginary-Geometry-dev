import IGBlueprint.Lib.N11_4SdjDown

/-!
# Node 11.4, `JoinPart` of the walks: a walk of the test passes the three events

`ShortStep`: the central arc of a label is found before the walk has gone for good into a small neighbourhood of the other end.
`free_part`: the clause at an end without a box. `arr_of_test`: a walk of the test satisfies `Dep`, `Mid` and `Arr`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Sdj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Rdj
open IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N12_2Fin (tip on_wall)

local notation "I" => unitInterval

/-- **The central arc does not need the far end** (named, used as a hypothesis). A chord which uses a shield label has a central arc in
the compact family of the label. If from the time `b` on the chord stays above the height `M` at the other end, where `M` depends on the
junction only, then such an arc ends before the time `b`. -/
def ShortStep : Prop := ∀ J : Junction, J.OK → ∀ s : Side, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ M : ℝ,
  ∀ c, Uses (J.A.edge J.h s) J.e c → ∀ b ∈ unitInterval,
    (∀ u ∈ Icc b 1, (centralPart (J.A.edge J.h s) J.e c).run u ∈ (oth J.e).near M) →
      startIn (J.edgeK J.h s) J.e (20 * J.L) (15 * J.L) ((centralPart (J.A.edge J.h s) J.e c).part 0 b)

variable {A : Scheme} {Φ : Strand A} {e : End} {c y : Curve} {F G : ℝ → Sph} {θ ω a b t : ℝ}

theorem part_run {c : Curve} (a b : ℝ) : c.part a b = seg c.run a b := rfl

/-- `ShortStep` for a path in physical coordinates. -/
theorem short_use {J : Junction} {s : Side} {M : ℝ}
    (hM : ∀ c, Uses (J.A.edge J.h s) J.e c → ∀ b ∈ unitInterval,
      (∀ u ∈ Icc b 1, (centralPart (J.A.edge J.h s) J.e c).run u ∈ (oth J.e).near M) →
        startIn (J.edgeK J.h s) J.e (20 * J.L) (15 * J.L) ((centralPart (J.A.edge J.h s) J.e c).part 0 b))
    {h r : ℝ} (hr : M ≤ r + h) (hh : halfChord c) (hs : c.Simple) (hu : (J.A.edge J.h s).fits J.e h false c)
    (hF : ContinuousOn F I) (hc : J.e.outward c = seg F 0 1) (hE : BoxAt (J.A.edge J.h s).B (fun u => zm J.e h (F u)) θ ω)
    (hB : (J.A.edge J.h s).B.valid) (hb : b ∈ Icc θ 1) (far : ∀ u ∈ Icc b 1, F u ∈ (oth J.e).near r) :
    startIn (J.edgeK J.h s) J.e (20 * J.L) (15 * J.L) (seg (fun u => zm J.e h (F u)) θ b) := by
  have cz := zcont J.e h hF
  have hθ : θ ∈ I := ⟨hE.s_mem.1, hE.s_mem.2.trans hE.T_mem.2⟩
  have hbI : b ∈ I := mem_I hθ I1 hb
  have u1 : Uses (J.A.edge J.h s) J.e (zoomEnd J.e h c) :=
    ⟨N6_5.halfChord_map_dilation hh (Real.exp_pos _), N11_4ProtectedStroke.simple_zoom _ _ hs, hu⟩
  set d := centralPart (J.A.edge J.h s) J.e (zoomEnd J.e h c) with hd
  have ed : d = seg (fun u => zm J.e h (F u)) θ 1 := by
    rw [hd]; unfold centralPart
    rw [out_zoom hF hc]
    exact (box_times hB cz hE.s_mem hE.T_mem hE.at_v hE.at_w hE.w_off hE.v_off).2.2.2
  have cd := N11_3Fin.run_cont d
  have e1 : seg (fun u => zm J.e h (F u)) θ 1 = seg d.run 0 1 := ed.symm.trans (seg_run d)
  obtain ⟨b', hb', e2, e3, e4⟩ := seg_move cz cd hθ I1 I0 I1 zero_le_one e1 hb
  rw [e3]
  refine hM _ u1 b' hb' fun u hu => ?_
  obtain ⟨u', hu', e5, -⟩ := seg_move cd cz hb' I1 hbI I1 hb.2 e4.symm hu
  rw [e5]
  have e6 : zm J.e h (F u') = dilation (Real.exp (-((oth J.e).sign * (-h)))) (F u') := by
    unfold zm; congr 2; cases J.e <;> simp [oth, End.sign]
  rw [e6]
  exact (zoom_mem_near _ _ _ _).2 (near_mono (by linarith) (far u' hu'))

/-! ### An end without a box -/

/-- Near the end the walk runs along the wall or repeats the first walk, up to a time before `b`. -/
theorem free_part {R Z : Set Sph} (hF : ContinuousOn F I) (hG : ContinuousOn G I) (iG : InjOn G I) (ha : a ∈ I) (hb : b ∈ Icc a 1)
    (hz : F a ∈ Z) (off : ∀ u ∈ Icc b 1, F u ∉ Z) {P Q : Prop} (hPQ : P ∨ Q)
    (hP : P → ∃ t ∈ I, (∀ u ∈ Icc 0 t, F u ∈ R) ∧ ∀ u ∈ Icc t 1, F u ∉ Z)
    (hQ : Q → ∃ a' ∈ I, seg F 0 a = seg G 0 a' ∧ ∃ u v, Sev Z F G u v) (hPQ' : P → ¬Q) :
    ∃ d, d.Prefix (seg F a b) ∧ Disjoint ((seg F a b).after d).trace Z ∧ (P → d.trace ⊆ R) ∧
      ∀ a' ∈ I, seg F 0 a = seg G 0 a' → Q → d.Prefix (seg G a' 1) := by
  have hbI := mem_I ha I1 hb
  rcases hPQ with h | h
  · obtain ⟨t, ht, h1, h2⟩ := hP h
    have at_ : a < t := not_le.1 fun h3 => h2 a ⟨h3, ha.2⟩ hz
    have hm : min t b ∈ Icc a b := ⟨le_min at_.le hb.1, min_le_right _ _⟩
    refine ⟨seg F a (min t b), (prefix_seg hF ha hbI hb.1).2 ⟨_, hm, rfl⟩, (rest_miss hF ha hbI hm).2 fun v hv => ?_, fun _ => ?_,
      fun _ _ _ hq => absurd hq (hPQ' h)⟩
    · rcases le_total t b with h3 | h3
      · rw [min_eq_left h3] at hv; exact h2 v ⟨hv.1, hv.2.trans hbI.2⟩
      · rw [min_eq_right h3] at hv; exact off v ⟨hv.1, hv.2.trans hbI.2⟩
    · rintro q hq
      obtain ⟨v, hv, rfl⟩ := (seg_mem hF ha (mem_I ha hbI hm) hm.1).1 hq
      exact h1 v ⟨ha.1.trans hv.1, hv.2.trans (min_le_left _ _)⟩
  · obtain ⟨a₀, ha₀, e0, u₀, v₀, sv₀⟩ := hQ h
    obtain ⟨u, v, sv, hu⟩ : ∃ u v, Sev Z F G u v ∧ u ≤ b := by
      rcases le_total u₀ b with h3 | h3
      · exact ⟨u₀, v₀, sv₀, h3⟩
      · obtain ⟨w, -, h4⟩ := sv₀.cut hF hG (w := b) ⟨hbI.1, h3⟩ fun t ht => off t ⟨ht.1, ht.2.trans sv₀.1.2⟩
        exact ⟨b, w, h4, le_rfl⟩
    have h1 : a < u := sv.le ha hz
    obtain ⟨v1, hv1, e1, -, e2⟩ := seg_move hF hG I0 sv.1 I0 sv.2.1 sv.2.1.1 sv.2.2.1 ⟨ha.1, h1.le⟩
    have hv1I := mem_I I0 sv.2.1 hv1
    refine ⟨seg F a u, (prefix_seg hF ha hbI hb.1).2 ⟨u, ⟨h1.le, hu⟩, rfl⟩, (rest_miss hF ha hbI ⟨h1.le, hu⟩).2 fun t ht =>
      sv.2.2.2.1 t ⟨ht.1, ht.2.trans hbI.2⟩, fun hp => absurd h (hPQ' hp), fun a' ha' e3 _ => ?_⟩
    have e4 : v1 = a' := iG hv1I ha' (e1.symm.trans (seg_finish hF hG I0 ha I0 ha' e3).2)
    rw [← e4]
    exact (prefix_seg hG hv1I I1 hv1I.2).2 ⟨v, ⟨hv1.2, sv.2.1.2⟩, e2⟩

/-- The clause at a free end of a tested walk, from the time `x` (one of its two times). -/
theorem free_end (G : Geo Φ) (hy : Before Φ y) (hc : c ∈ Φ.test y) (T : Tm Φ e y c θ ω) {x b : ℝ} (hx : x = θ ∨ x = ω)
    (hb : b ∈ Icc x 1) (off : ∀ u ∈ Icc b 1, dir Φ.i e c.run u ∉ Zn Φ e) (hn : ¬N11_4Sde.Boxed Φ.i e Φ.u) :
    ∃ d, d.Prefix (seg (dir Φ.i e c.run) x b) ∧ Disjoint ((seg (dir Φ.i e c.run) x b).after d).trace (Zn Φ e) ∧
      (Flat Φ.i e Φ.u → d.trace ⊆ closure Φ.s.physicalRay) ∧
      ∀ x' ∈ I, seg (dir Φ.i e c.run) 0 x = seg (dir true e y.run) 0 x' → Twin Φ.i e Φ.u → d.Prefix (seg (dir true e y.run) x' 1) := by
  obtain ⟨hs, hh, ht⟩ := (test_iff G.val hy).1 hc
  have cr := N11_3Fin.run_cont c
  have cd : ContinuousOn (dir Φ.i e c.run) I := dir_cont cr
  have yr := N11_3Fin.run_cont y
  have E := T.at_
  have hxm : x ∈ Icc 0 ω := by rcases hx with h | h <;> rw [h]; exacts [E.le, ⟨E.mem.1, le_rfl⟩]
  have hxI := mem_I I0 E.mem hxm
  have key : Twin Φ.i e Φ.u → InjOn (dir true e y.run) I := fun h => dir_inj ((firstTest_iff y).1 (hy h.1)).1
  have h3 : Flat Φ.i e Φ.u ∨ Twin Φ.i e Φ.u := (states Φ.i e Φ.u).resolve_left hn
  have h4 : Flat Φ.i e Φ.u → ¬Twin Φ.i e Φ.u := fun h h' => act_flat h (act_twin h').1
  have flat : Flat Φ.i e Φ.u → ∃ t ∈ I, (∀ u ∈ Icc 0 t, dir Φ.i e c.run u ∈ closure Φ.s.physicalRay) ∧
      ∀ u ∈ Icc t 1, dir Φ.i e c.run u ∉ Zn Φ e := fun h => by
    have o1 := out_chord (i := Φ.i) (e := e) cr (seg_run c)
    have h6 := outward_ends (e := e) hh
    have h7 := flat_prefix (e := e) (d := Φ.h e - 40 * Φ.L) (σ := Φ.s) (h6.1.trans (turn_zero e)) (by rw [h6.2]; exact pole_far e _)
      (simple_outward e hs) ((run_iff (P := fun q => q ∈ Zn Φ e → q ∈ closure Φ.s.physicalRay) cd o1).2 ((ht e).flat h))
    obtain ⟨u, hu, h8, h9⟩ := (prefix_run (P := fun b => b.trace ⊆ closure Φ.s.physicalRay) cd o1).1 h7.2
    exact ⟨u, hu, fun v hv => h8 ((seg_mem cd I0 hu hu.1).2 ⟨v, hv, rfl⟩), h9⟩
  by_cases hT : Twin Φ.i e Φ.u
  · refine free_part cd (dir_cont (i := true) (e := e) yr) (key hT) hxI hb (E.near x hxm) off h3 flat (fun h => ?_) h4
    obtain ⟨θ', ω', E', a1, a2, a3⟩ := T.twin h
    rcases hx with h5 | h5 <;> rw [h5]
    · exact ⟨θ', E'.memθ, a1, a3⟩
    · exact ⟨ω', E'.mem, a2, a3⟩
  · obtain ⟨d, d1, d2, d3, -⟩ := free_part (R := closure Φ.s.physicalRay) cd cd
      (dir_inj (simple_chord hs)) hxI hb (E.near x hxm) off (P := Flat Φ.i e Φ.u) (Q := False)
      (Or.inl (h3.resolve_right hT)) flat (fun h => h.elim) fun _ h => h
    exact ⟨d, d1, d2, d3, fun _ _ _ h => absurd h hT⟩

end IGBlueprint.Lib.N11_4Sdj

end
