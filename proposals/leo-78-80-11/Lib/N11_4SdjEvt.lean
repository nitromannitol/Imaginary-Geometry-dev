import IGBlueprint.Lib.N11_4SdjArr
import IGBlueprint.Lib.S2_N11_4StrokeStop

/-!
# Node 11.4, `JoinPart` of the walks: a walk of the test passes the three events

`Place Φ`: the labels and heights of the strand are those of its two junctions, and the central arcs are found before the other end.
`box_end`: what the test of a label gives at a boxed end. `arr_of_test`: `Dep`, `Mid`, `Arr`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Sdj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Rdj
open IGBlueprint.Lib.N11_4Sde

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {e : End} {c y : Curve} {F : ℝ → Sph} {θ ω b : ℝ}

/-- The central arcs of the shield label of `J` are found before the height `M` at the other end. -/
def Short (J : Junction) (s : Side) (M : ℝ) : Prop := ∀ c, Uses (J.A.edge J.h s) J.e c → ∀ b ∈ unitInterval,
  (∀ u ∈ Icc b 1, (centralPart (J.A.edge J.h s) J.e c).run u ∈ (oth J.e).near M) →
    startIn (J.edgeK J.h s) J.e (20 * J.L) (15 * J.L) ((centralPart (J.A.edge J.h s) J.e c).part 0 b)

/-- One end of a strand and its junction. -/
structure PlaceAt (Φ : Strand A) (e : End) (J : Junction) : Prop where
  ok : J.OK
  end_ : J.e = e
  len : J.L = Φ.L
  prof : J.p = Φ.p
  lab : lbl Φ e = J.A.edge J.h Φ.s
  short : e.wallValue Φ.u ≠ 0 → ∃ M, Short J Φ.s M ∧ M ≤ Φ.h (oth e) - 40 * Φ.L + Φ.h e

structure Place (Φ : Strand A) : Prop where
  geo : Geo Φ
  at₀ : PlaceAt Φ Φ.a Φ.J₀
  at₁ : PlaceAt Φ Φ.b Φ.J₁

theorem zseg (e : End) (h : ℝ) (hF : ContinuousOn F I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    zoomEnd e h (seg F a b) = seg (fun u => zm e h (F u)) a b := zoom_seg e h hF ha hb

/-- **What the test of a label gives at a boxed end.** -/
theorem box_end {J : Junction} (P : PlaceAt Φ e J) (hw : e.wallValue Φ.u ≠ 0) {x : Curve} (hh : halfChord x) (hs : x.Simple)
    (hF : ContinuousOn F I) (hx : e.outward x = seg F 0 1) (hu : (lbl Φ e).fits e (Φ.h e) false x)
    (E : EndAt ((lbl Φ e).gate e (Φ.h e)) (gateW (lbl Φ e) e (Φ.h e)) (Zn Φ e) F θ ω) (hb : b ∈ Icc ω 1)
    (far : ∀ u ∈ Icc b 1, F u ∈ Zn Φ (oth e)) :
    let B := (J.edgePiece Φ.s).F
    let Z := fun u => zm e (Φ.h e) (F u)
    B.front (seg Z 0 ω) ∧ startIn (J.edgePiece Φ.s).K e (20 * Φ.L) (15 * Φ.L) (seg Z θ b) ∧ (seg Z θ b).through B.box.w ∈ B.K ∧
      B.box.fromW (seg Z θ b) = seg Z ω b ∧ Disjoint (seg Z ω b).trace (B.box.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2}) ∧
      B.outer = (lbl Φ e).broad := by
  intro B Z
  obtain ⟨ok, he, hL, hp, hl, hsh⟩ := P
  obtain ⟨M, hM, hM'⟩ := hsh hw
  subst he
  have hw' : J.e.wallValue (J.p.wall Φ.s) ≠ 0 := by rw [hp]; exact hw
  have hF' : LabelBox (J.A.edge J.h Φ.s) J.e J.N J.H (J.edge J.h Φ.s) := ok.models.edgeBox J.h Φ.s hw'
  rw [hl] at hu E ⊢
  rw [← hL]
  have hB : (J.A.edge J.h Φ.s).B.valid := (ok.valid.2.1 J.h Φ.s hw').1
  have cz : ContinuousOn Z I := zcont _ _ hF
  have BA : BoxAt (J.A.edge J.h Φ.s).B Z θ ω := ⟨E.le, E.mem, mem_gate.1 E.at_v, mem_gateW.1 E.at_w,
    fun u hu h1 h2 => E.w_off u hu h1 (mem_gateW.2 h2), fun u hu h1 h2 => E.v_off u hu h1 (mem_gate.2 h2)⟩
  have hθ := E.memθ
  have hbI := mem_I E.mem I1 hb
  have T := box_times hB cz BA.s_mem BA.T_mem BA.at_v BA.at_w BA.w_off BA.v_off
  have hx' : zoomEnd J.e (Φ.h J.e) x = _ := rfl
  have h1 : halfChord (zoomEnd J.e (Φ.h J.e) x) := N6_5.halfChord_map_dilation hh (Real.exp_pos _)
  have h2 : (zoomEnd J.e (Φ.h J.e) x).Simple := N11_4ProtectedStroke.simple_zoom _ _ hs
  have h3 := out_zoom (h := Φ.h J.e) hF hx
  have h4 : (J.A.edge J.h Φ.s).B.toW (seg Z 0 1) = seg Z 0 ω := hit_up cz I0 I1 E.mem (w_closed hB) (fun u hu _ h => BA.w_off u hu h) BA.at_w
  have h5 : (seg Z θ b).through (J.A.edge J.h Φ.s).B.w = seg Z θ ω :=
    hit_up cz hθ hbI ⟨E.le.2, hb.1⟩ (w_closed hB) (fun u hu _ h => BA.w_off u hu h) BA.at_w
  have bx : B.box = (J.A.edge J.h Φ.s).B := hF'.box
  refine ⟨?_, ?_, ?_, ?_, ?_, hF'.outer⟩
  · have h6 := stop_front hF' h1 h2 hu
    rw [h3, hF'.box, h4] at h6
    exact h6
  · exact short_use hM (h := Φ.h J.e) (r := Φ.h (oth J.e) - 40 * Φ.L) hM' hh hs hu hF hx BA hB ⟨E.le.2.trans hb.1, hb.2⟩ far
  · rw [bx, h5, ← T.1, ← h3]
    have h6 := hF'.crossing _ h1 h2 hu
    rwa [hF'.box] at h6
  · rw [bx]
    unfold EndBox.fromW EndBox.toW
    rw [h5]; exact rest_up cz hθ hbI ⟨E.le.2, hb.1⟩
  · have h6 := hu.1.2.2.1.2
    rw [h3, T.2.2.1] at h6
    rw [bx]
    refine h6.mono_left fun q hq => ?_
    obtain ⟨u, hu', rfl⟩ := (seg_mem cz E.mem hbI hb.1).1 hq
    exact (seg_mem cz E.mem I1 E.mem.2).2 ⟨u, ⟨hu'.1, hu'.2.trans hbI.2⟩, rfl⟩

theorem simple_part {a b : ℝ} (iF : InjOn F I) (hF : ContinuousOn F I) (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    (seg F a b).Simple := by
  have h : seg F a b = seg (fun x => F (a + (b - a) * x)) 0 1 := by rw [seg_seg]; norm_num
  rw [h]
  refine simple_seg' (seg_cont hF ha hb) fun u hu v hv e1 => ?_
  have h2 := iF (mid_mem ha hb hu) (mid_mem ha hb hv) e1
  exact mul_left_cancel₀ (sub_pos.2 hab).ne' (add_left_cancel h2)

/-- **A walk of the test passes the three events.** -/
theorem arr_of_test (P : Place Φ) (hy : Before Φ y) (hc : c ∈ Φ.test y) : Φ.Arr y c := by
  have G := P.geo
  obtain ⟨hs, hh, ht⟩ := (test_iff G.val hy).1 hc
  have ic : InjOn c.run I := simple_chord hs
  have cr := N11_3Fin.run_cont c
  have yr := N11_3Fin.run_cont y
  obtain ⟨t, w, h1, h2, h3⟩ := all_times G hy hc
  have hoa : oth Φ.a = Φ.b := oth_A _
  have hob : oth Φ.b = Φ.a := oth_B _
  have dA : dir Φ.i Φ.a c.run = c.run := dir_A _ _
  have dB : dir Φ.i Φ.b c.run = fun u => c.run (1 - u) := dir_B _ _
  have w1 : w Φ.a < 1 - w Φ.b := by have := h3 Φ.a; rwa [hoa] at this
  obtain ⟨e1, e2, e3, e4, e5⟩ := test_pieces G h1 w1
  have Ta := h1 Φ.a; have Tb := h1 Φ.b
  have Ea := Ta.at_; have Eb := Tb.at_
  have wa := Ea.mem; have wb := Eb.mem
  have ta := Ea.memθ; have tb := Eb.memθ
  have le1 : w Φ.a ≤ 1 - t Φ.b := by linarith [Eb.le.2]
  have xa : Φ.a.outward (chord Φ.i c) = seg c.run 0 1 := by rw [out_chord cr (seg_run c), dA]
  have xb : Φ.b.outward (chord Φ.i c) = seg (dir Φ.i Φ.b c.run) 0 1 := out_chord cr (seg_run c)
  have cb : ContinuousOn (dir Φ.i Φ.b c.run) I := dir_cont cr
  have rb : (Φ.arc c).rev = seg (dir Φ.i Φ.b c.run) (t Φ.b) (1 - w Φ.a) := by
    rw [e4, seg_rev cr wa (flip_mem tb), dB, seg_flip, sub_sub_cancel]
  -- away from the ends
  have farb : ∀ u ∈ Icc (1 - t Φ.b) 1, c.run u ∈ Zn Φ (oth Φ.a) := fun u hu => by
    have := (h2 Φ.a).near_b u (by rw [hoa]; exact hu); rwa [dA] at this
  have fara : ∀ u ∈ Icc (1 - w Φ.a) 1, dir Φ.i Φ.b c.run u ∈ Zn Φ (oth Φ.b) := fun u hu => by
    have := Ea.near (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [dA] at this; rw [dB, hob]; exact this
  have offa : ∀ u ∈ Icc (1 - t Φ.b) 1, dir Φ.i Φ.a c.run u ∉ Zn Φ Φ.a := fun u hu h => by
    rw [dA] at h; exact disjoint_left.1 (G.dj Φ.a) h (farb u hu)
  have offb : ∀ u ∈ Icc (1 - w Φ.a) 1, dir Φ.i Φ.b c.run u ∉ Zn Φ Φ.b := fun u hu h =>
    disjoint_left.1 (G.dj Φ.b) h (fara u hu)
  -- the first walk at a twin end
  have first : ∀ e, Twin Φ.i e Φ.u → ∀ θ' ω', EndAt (Φ.V e) (Φ.W e) (Zn Φ e) (dir true e y.run) θ' ω' →
      (e.outward y).through (Φ.W e) = seg (dir true e y.run) 0 ω' ∧
      (e.outward y).after ((e.outward y).through (Φ.W e)) = seg (dir true e y.run) ω' 1 ∧
      N14_1.cutToRead e (Φ.V e) y = seg (dir true e y.run) 0 θ' ∧
      (e.outward y).after (N14_1.cutToRead e (Φ.V e) y) = seg (dir true e y.run) θ' 1 := fun e h θ' ω' E => by
    have cy : ContinuousOn (dir true e y.run) I := dir_cont yr
    have oy : e.outward y = seg (dir true e y.run) 0 1 := out_chord (i := true) yr (seg_run y)
    have q1 : (e.outward y).through (Φ.W e) = seg (dir true e y.run) 0 ω' := by
      rw [oy]; exact hit_up cy I0 I1 E.mem (G.W_closed e) (fun u hu _ h => E.w_off u hu h) E.at_w
    have q2 := read_cut ((firstTest_iff y).1 (hy h.1)).1 cy oy E.memθ (G.V_closed e) E.at_v E.v_off
    exact ⟨q1, by rw [q1, oy]; exact rest_up cy I0 I1 E.mem, q2, by rw [q2, oy]; exact rest_up cy I0 I1 E.memθ⟩
  have dep : Φ.Dep y c := by
    refine ⟨?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [e1, (seg_ends cr I0 wa).2]; have := Ea.at_w; rwa [dA] at this
    · obtain ⟨g1, g2⟩ := act_box h
      rw [(V_act g1).1, (V_act g1).2, dA] at Ea
      rw [e1, zseg _ _ cr I0 wa]
      exact (box_end P.at₀ g2 hh hs cr xa ((ht _).box h) Ea ⟨le1, by linarith [tb.1]⟩ farb).1
    · rw [e1]
      rintro q hq
      obtain ⟨u, hu, rfl⟩ := (seg_mem cr I0 wa wa.1).1 hq
      have := Ta.flat h u hu; rwa [dA] at this
    · obtain ⟨θ', ω', E', -, a2, -⟩ := Ta.twin h
      rw [e1, show Φ.path (Φ.a.outward y) = _ from (first _ h _ _ E').1, ← a2, dA]
  refine ⟨⟨dep, ?_, ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [e4]; exact simple_part ic cr wa (flip_mem tb) (by linarith [Eb.le.2])
  · rw [e4, (seg_ends cr wa (flip_mem tb)).2]; have := Eb.at_v; rwa [dB] at this
  · obtain ⟨g1, g2⟩ := act_box h
    rw [(V_act g1).1, (V_act g1).2, dA] at Ea
    obtain ⟨-, k2, -, -, k5, -⟩ := box_end P.at₀ g2 hh hs cr xa ((ht _).box h) Ea ⟨le1, by linarith [tb.1]⟩ farb
    rw [e2, e4, zseg _ _ cr ta wa, zseg _ _ cr wa (flip_mem tb), seg_join' (zcont _ _ cr) ta (flip_mem tb) ⟨Ea.le.2, le1⟩]
    exact ⟨k2, k5.mono_right interior_subset⟩
  · obtain ⟨d, d1, d2, d3, d4⟩ := free_end G hy hc Ta (Or.inr rfl) (b := 1 - t Φ.b) ⟨le1, by linarith [tb.1]⟩ offa h
    rw [dA] at d1 d2
    rw [e4]
    refine ⟨d, d1, d2, d3, fun hT => ?_⟩
    obtain ⟨θ', ω', E', -, a2, -⟩ := Ta.twin hT
    show d.Prefix ((Φ.a.outward y).after ((Φ.a.outward y).through (Φ.W Φ.a)))
    rw [(first _ hT _ _ E').2.1]
    exact d4 ω' E'.mem a2 hT
  · obtain ⟨g1, g2⟩ := act_box h
    rw [(V_act g1).1, (V_act g1).2] at Eb
    obtain ⟨-, k2, k3, k4, k5, -⟩ := box_end P.at₁ g2 hh hs cb xb ((ht _).box h) Eb (b := 1 - w Φ.a) ⟨by linarith, by linarith [wa.1]⟩ fara
    rw [rb, zseg _ _ cb tb (flip_mem wa)]
    refine ⟨k2, k3, ?_⟩
    have k4' : Φ.F₁.F.box.fromW (seg (fun u => zm Φ.b (Φ.h Φ.b) (dir Φ.i Φ.b c.run u)) (t Φ.b) (1 - w Φ.a)) = _ := k4
    rw [k4']; exact k5
  · obtain ⟨d, d1, d2, d3, d4⟩ := free_end G hy hc Tb (Or.inl rfl) (b := 1 - w Φ.a) ⟨by linarith [Eb.le.2], by linarith [wa.1]⟩ offb h
    rw [rb]
    refine ⟨d, d1, d2, d3, fun hT => ?_⟩
    obtain ⟨θ', ω', E', a1, -, -⟩ := Tb.twin hT
    rw [(first _ hT _ _ E').2.2.2]
    exact d4 θ' E'.memθ a1 hT
  · obtain ⟨g1, g2⟩ := act_box h
    have k := Tb.box h
    rw [(V_act g1).1, (V_act g1).2] at Eb
    obtain ⟨-, -, -, -, -, k6⟩ := box_end P.at₁ g2 hh hs cb xb ((ht _).box h) Eb (b := 1 - w Φ.a) ⟨by linarith, by linarith [wa.1]⟩ fara
    rw [show Φ.F₁.F.outer = _ from k6, e5, zseg _ _ cr (flip_mem tb) I1]
    rw [dB] at k
    have k7 := seg_flip (fun u => zm Φ.b (Φ.h Φ.b) (c.run u)) (t Φ.b) 0
    rw [sub_zero] at k7
    rw [← k7]; exact k
  · rw [e5]
    rintro q hq
    obtain ⟨u, hu, rfl⟩ := (seg_mem cr (flip_mem tb) I1 (flip_mem tb).2).1 hq
    have := Tb.flat h (1 - u) ⟨by linarith [hu.2], by linarith [hu.1, Eb.le.2]⟩
    rw [dB] at this
    change c.run (1 - (1 - u)) ∈ _ at this
    rwa [sub_sub_cancel] at this
  · obtain ⟨θ', ω', E', a1, -, -⟩ := Tb.twin h
    rw [(first _ h _ _ E').2.2.1, ← a1, e5, seg_rev cr (flip_mem tb) I1, dB, seg_flip, sub_zero]

end IGBlueprint.Lib.N11_4Sdj

end
