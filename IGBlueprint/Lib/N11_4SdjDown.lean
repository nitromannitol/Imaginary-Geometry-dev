import IGBlueprint.Lib.N11_4SdjPcs

/-!
# Node 11.4, `JoinPart` of the walks: the reading down

`EO Φ e y o`: what is asked of the part `o` of a walk beyond the gate at the end `e`. `Sees Φ y c`: a walk whose two outer parts are of
this kind. `down`: if such a walk has the crossing and the arc of a walk of the test, and the first walks have the same record, then it
is in the test.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Sdj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Rdj
open IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N12_2Fin (tip meets ray_unique level_near)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {e : End} {c c' y y' o : Curve} {F F' : ℝ → Sph} {θ σ β : ℝ}

/-- What is asked of the part of a walk beyond the gate. -/
structure EO (Φ : Strand A) (e : End) (y o : Curve) : Prop where
  fin : o.finish ∈ Φ.V e
  box : N11_4Sde.Boxed Φ.i e Φ.u → (lbl Φ e).broad.follows (zoomEnd e (Φ.h e) o).rev ∧ noRealInterval o Φ.s
  flat : Flat Φ.i e Φ.u → o.trace ⊆ closure Φ.s.physicalRay
  twin : Twin Φ.i e Φ.u → o = N14_1.cutToRead e (Φ.V e) y

structure Sees (Φ : Strand A) (y c : Curve) : Prop where
  before : Before Φ y
  simple : (chord Φ.i c).Simple
  half : halfChord (chord Φ.i c)
  hit : (Φ.path c).finish ∈ Φ.W Φ.a
  oa : EO Φ Φ.a y (Φ.out c)
  ob : EO Φ Φ.b y (Φ.tail c).rev

theorem meets' (hF : ContinuousOn F I) (h0 : F 0 = tip e) {d u : ℝ} (hu : u ∈ I) (h : F u ∉ e.near d) :
    ∃ v ∈ Icc 0 u, F v ∈ extendedLevel e d := by
  have hc := N11_3Fin.run_cont (seg F 0 1)
  have e1 := seg_run (seg F 0 1)
  obtain ⟨u', hu', e2, e3, -⟩ := seg_move hF hc I0 I1 I0 I1 zero_le_one e1 hu
  obtain ⟨v, hv, h1⟩ := meets (e := e) (d := d) (a := seg F 0 1) ((seg_ends hF I0 I1).1.trans h0) hu' (e2 ▸ h)
  obtain ⟨v', hv', e4, -⟩ := seg_move hc hF I0 hu' I0 hu hu.1 e3.symm hv
  exact ⟨v', hv', e4 ▸ h1⟩

/-- The first walk is a walk of the test of its strand. -/
theorem first_test (hy : y ∈ FirstTest Φ.C Φ.p Φ.L Φ.D Φ.s) : y ∈ (fst₁ Φ).test y := hy
theorem first_before : Before (fst₁ Φ) y := fun h => by cases (h : true = false)

/-- The part beyond the gate is near the end. -/
theorem eo_near (G : Geo Φ) (hy : Before Φ y) (hi : InjOn c.run I) (hh : halfChord (chord Φ.i c)) (hθ : θ ∈ I)
    (h : EO Φ e y (seg (dir Φ.i e c.run) 0 θ)) : ∀ u ∈ Icc 0 θ, dir Φ.i e c.run u ∈ Zn Φ e := by
  have cr := N11_3Fin.run_cont c
  have cd : ContinuousOn (dir Φ.i e c.run) I := dir_cont cr
  have L0 := G.pos
  rcases states Φ.i e Φ.u with hs | hs | hs
  · obtain ⟨h1, h2⟩ := act_box hs
    have h3 := (h.box hs).1
    rw [zoom_seg e _ cd I0 hθ, seg_rev (zcont e _ cd) I0 hθ] at h3
    intro u hu
    exact near_mono (by linarith) (near_of_follows (G.tube e h2) hh cd (out_chord cr (seg_run c)) hθ h3 u hu)
  · intro u hu
    have h1 := act_flat hs
    have h2 := h.fin
    rw [(seg_ends cd I0 hθ).2, (V_flat h1).1] at h2
    have h3 : ∀ v ∈ Icc 0 θ, dir Φ.i e c.run v ∈ closure Φ.s.physicalRay := fun v hv =>
      h.flat hs ((seg_mem cd I0 hθ hθ.1).2 ⟨v, hv, rfl⟩)
    have h7 : dir Φ.i e c.run θ ∈ Zn Φ e := level_near (by linarith) h2
    by_cases h4 : dir Φ.i e c.run u ∈ e.near (Φ.h e)
    · exact near_mono (by linarith) h4
    · obtain ⟨v, hv, h5⟩ := meets' cd (dir_ends cr (seg_run c) hh).1 (mem_I I0 hθ hu) h4
      have h6 := ray_unique (h3 v ⟨hv.1, hv.2.trans hu.2⟩) (h3 θ ⟨hθ.1, le_rfl⟩) h5 h2
      have h8 : v = θ := dir_inj hi (mem_I I0 hθ ⟨hv.1, hv.2.trans hu.2⟩) hθ h6
      rw [show u = θ from le_antisymm hu.2 (h8 ▸ hv.2)]; exact h7
  · obtain ⟨t, w, -, h2, -⟩ := all_times G.first first_before (first_test (hy hs.1))
    have yr := N11_3Fin.run_cont y
    have h3 := h.twin hs
    have h4 := (read_chord (Φ := fst₁ Φ) (g := (fst₁ Φ).V) (fun _ => rfl) G.first ((firstTest_iff y).1 (hy hs.1)).1 h2).2 e
    rw [(V_twin hs).1] at h4
    have h5 := h3.trans h4
    intro u hu
    have h6 : dir Φ.i e c.run u ∈ (seg (dir Φ.i e c.run) 0 θ).trace := (seg_mem cd I0 hθ hθ.1).2 ⟨u, hu, rfl⟩
    rw [h5] at h6
    obtain ⟨v, hv, e1⟩ := (seg_mem (dir_cont yr) I0 (h2 e).memσ (h2 e).memσ.1).1 h6
    rw [← e1]; exact (h2 e).near_a v hv

/-! ### The times of a walk with the record of a tested one -/

/-- The four pieces of any walk. -/
theorem any_pieces (G : Geo Φ) (c : Curve) : ∃ σ τ β, σ ∈ Icc 0 τ ∧ τ ∈ I ∧ β ∈ Icc τ 1 ∧ Φ.path c = seg c.run 0 τ ∧
    Φ.cross c = seg c.run σ τ ∧ Φ.out c = seg c.run 0 σ ∧ Φ.arc c = seg c.run τ β ∧ Φ.tail c = seg c.run β 1 := by
  have cr := N11_3Fin.run_cont c
  obtain ⟨τ, hτ, -, -, h1⟩ := seg_through cr I0 I1 (G.W_closed Φ.a)
  rw [← seg_run c, sub_zero, one_mul, zero_add] at h1
  have e1 : Φ.path c = seg c.run 0 τ := h1
  obtain ⟨x, hx, -, -, h2⟩ := seg_through cr hτ I0 (G.V_closed Φ.a)
  have hσ : τ + (0 - τ) * x ∈ Icc 0 τ := ⟨by nlinarith [hτ.1, hx.2], by nlinarith [hτ.1, hx.1]⟩
  set σ := τ + (0 - τ) * x
  have hσI := mem_I I0 hτ hσ
  obtain ⟨z, hz, -, -, h3⟩ := seg_through cr hτ I1 (G.V_closed Φ.b)
  have hβ : τ + (1 - τ) * z ∈ Icc τ 1 := ⟨by nlinarith [hτ.2, hz.1], by nlinarith [hτ.2, hz.2]⟩
  set β := τ + (1 - τ) * z
  have e2 : Φ.arc c = seg c.run τ β := by unfold Strand.arc; rw [after_path hτ e1]; exact h3
  refine ⟨σ, τ, β, hσ, hτ, hβ, e1, ?_, ?_, e2, ?_⟩
  · unfold Strand.cross
    rw [e1, seg_rev cr I0 hτ, h2]; exact seg_rev cr hτ hσI
  · unfold Strand.out
    rw [e1, seg_rev cr I0 hτ, h2, rest_down cr I0 hτ hσ]; exact seg_rev cr hσI I0
  · unfold Strand.tail
    rw [e2, after_path hτ e1]; exact rest_up cr hτ I1 hβ

/-- The record seen from both ends. -/
theorem rec_all (i : Bool) (hF : ContinuousOn F I) (hF' : ContinuousOn F' I) {t t' : End → ℝ} (ht : ∀ e, t e ∈ I) (ht' : ∀ e, t' e ∈ I)
    {e₀ : End} (h : seg (dir i e₀ F) (t e₀) (1 - t (oth e₀)) = seg (dir i e₀ F') (t' e₀) (1 - t' (oth e₀))) (e : End) :
    seg (dir i e F) (t e) (1 - t (oth e)) = seg (dir i e F') (t' e) (1 - t' (oth e)) := by
  have key : ∀ (F : ℝ → Sph) (t : End → ℝ), ContinuousOn F I → (∀ e, t e ∈ I) →
      seg (dir i (oth e₀) F) (t (oth e₀)) (1 - t e₀) = (seg (dir i e₀ F) (t e₀) (1 - t (oth e₀))).rev := fun F t hF ht => by
    rw [← dir_oth, seg_flip, sub_sub_cancel, seg_rev (dir_cont hF) (ht e₀) (flip_mem (ht _))]
  have h2 : e = e₀ ∨ e = oth e₀ := by cases e <;> cases e₀ <;> simp [oth]
  rcases h2 with h2 | h2
  · rw [h2]; exact h
  · rw [h2, oth_oth, key F t hF ht, key F' t' hF' ht', h]

/-- **The times of a walk with the crossing and the arc of a tested walk.** -/
theorem cuts_down (G : Geo Φ) (S : Sees Φ y c) (hy' : Before Φ y') (hc' : c' ∈ Φ.test y') (ec : Φ.cross c = Φ.cross c')
    (em : Φ.arc c = Φ.arc c') : ∃ t t' : End → ℝ, CutAll Φ c t ∧ CutAll Φ c' t' ∧
      (∀ e, EO Φ e y (seg (dir Φ.i e c.run) 0 (t e))) ∧
      ∀ e, seg (dir Φ.i e c.run) (t e) (1 - t (oth e)) = seg (dir Φ.i e c'.run) (t' e) (1 - t' (oth e)) := by
  have cr := N11_3Fin.run_cont c
  have cr' := N11_3Fin.run_cont c'
  have ic : InjOn c.run I := simple_chord S.simple
  obtain ⟨t', w', h1', h2', h3'⟩ := all_times G hy' hc'
  have w1 : w' Φ.a < 1 - w' Φ.b := by have := h3' Φ.a; rwa [show oth Φ.a = Φ.b from oth_A _] at this
  obtain ⟨-, a2, -, a4, -⟩ := test_pieces G h1' w1
  obtain ⟨σ, τ, β, hσ, hτ, hβ, b1, b2, b3, b4, b5⟩ := any_pieces G c
  have hσI := mem_I I0 hτ hσ
  have hβI := mem_I hτ I1 hβ
  have C' := h2' Φ.a
  rw [show oth Φ.a = Φ.b from oth_A _, show dir Φ.i Φ.a c'.run = c'.run from dir_A _ _] at C'
  have oa := S.oa; have ob := S.ob
  rw [b3] at oa
  rw [b5, seg_rev cr hβI I1] at ob
  have er : seg c.run σ β = seg c'.run (t' Φ.a) (1 - t' Φ.b) := by
    refine seg_glue cr cr' hσI hβI ⟨hσ.2, hβ.1⟩ C'.memσ C'.memβ ⟨(h1' Φ.a).at_.le.2, by linarith [(h1' Φ.b).at_.le.2]⟩ ?_ ?_
    · rw [← b2, ← a2, ec]
    · rw [← b4, ← a4, em]
  obtain ⟨f1, f2⟩ := seg_finish cr cr' hσI hβI C'.memσ C'.memβ er
  have dA : dir Φ.i Φ.a c.run = c.run := dir_A _ _
  have dB : dir Φ.i Φ.b c.run = fun u => c.run (1 - u) := dir_B _ _
  have fb : seg (dir Φ.i Φ.b c.run) 0 (1 - β) = seg c.run 1 β := by
    rw [dB, seg_flip, sub_zero, sub_sub_cancel]
  have na := eo_near G S.before ic S.half (e := Φ.a) hσI (by rw [dA]; exact oa)
  have nb := eo_near G S.before ic S.half (e := Φ.b) (flip_mem hβI) (by rw [fb]; exact ob)
  rw [dA] at na
  rw [dB] at nb
  have nb' : ∀ u ∈ Icc β 1, c.run u ∈ Zn Φ Φ.b := fun u hu => by
    have : c.run (1 - (1 - u)) ∈ Zn Φ Φ.b := nb (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rwa [sub_sub_cancel] at this
  have va : c.run σ ∈ Φ.V Φ.a := f1 ▸ C'.at_a
  have vb : c.run β ∈ Φ.V Φ.b := f2 ▸ C'.at_b
  have dj := C'.disj
  have lt : σ < β := lt_of_le_of_ne (hσ.2.trans hβ.1) fun h => disjoint_left.1 dj (na σ ⟨hσI.1, le_rfl⟩) (nb' σ ⟨h.ge, hσI.2⟩)
  have vz : ∀ e, Φ.V e ⊆ Zn Φ e := fun e => by
    have L0 := G.pos
    by_cases h : e.activePart Φ.u Φ.i
    · rw [(V_act h).1]; exact N11_4.gate_sub (G.tube e (act_ne h)).box (G.tube e (act_ne h)).area L0 e
    · rw [(V_flat h).1]; exact level_near (by linarith)
  have C : Cut2 (Φ.V Φ.a) (Zn Φ Φ.a) (Φ.V Φ.b) (Zn Φ Φ.b) c.run σ β := by
    refine ⟨hσI, hβI, lt, va, vb, fun u hu h1 h2 => ?_, fun u hu h1 h2 => ?_, na, nb', dj⟩
    · rcases le_total u β with h3 | h3
      · obtain ⟨u', hu', e1, -⟩ := seg_move cr cr' hσI hβI C'.memσ C'.memβ C'.lt.le er ⟨h1.le, h3⟩
        have h4 : u' = t' Φ.a := le_antisymm (not_lt.1 fun h4 => C'.off_a u' (mem_I C'.memσ C'.memβ hu') h4 (e1 ▸ h2)) hu'.1
        exact h1.ne (ic hσI hu (by rw [e1, h4, f1]))
      · exact disjoint_left.1 dj (vz _ h2) (nb' u ⟨h3, hu.2⟩)
    · rcases le_total u σ with h3 | h3
      · exact disjoint_left.1 dj (na u ⟨hu.1, h3⟩) (vz _ h2)
      · obtain ⟨u', hu', e1, -⟩ := seg_move cr cr' hσI hβI C'.memσ C'.memβ C'.lt.le er ⟨h3, h1.le⟩
        have h4 : u' = 1 - t' Φ.b := le_antisymm hu'.2 (not_lt.1 fun h4 => C'.off_b u' (mem_I C'.memσ C'.memβ hu') h4 (e1 ▸ h2))
        exact h1.ne (ic hu hβI (by rw [e1, h4, f2]))
  let t : End → ℝ := fun e => if e = Φ.a then σ else 1 - β
  have ta : t Φ.a = σ := ite_eq_left rfl
  have tb : t Φ.b = 1 - β := ite_eq_right (AB _)
  have hoa : oth Φ.a = Φ.b := oth_A _
  have hob : oth Φ.b = Φ.a := oth_B _
  have CA : CutAll Φ c t := fun e => by
    rcases end_cases Φ.i e with h | h
    · rw [show e = Φ.a from h, hoa, ta, tb, sub_sub_cancel, dA]; exact C
    · rw [show e = Φ.b from h, hob, ta, tb, dB]; exact C.flip
  refine ⟨t, t', CA, h2', fun e => ?_, rec_all Φ.i cr cr' (fun e => (CA e).memσ) (fun e => (h2' e).memσ) (e₀ := Φ.a) ?_⟩
  · rcases end_cases Φ.i e with h | h
    · rw [show e = Φ.a from h, ta, dA]; exact oa
    · rw [show e = Φ.b from h, tb, fb]; exact ob
  · rw [hoa, ta, tb, sub_sub_cancel, dA, show dir Φ.i Φ.a c'.run = c'.run from dir_A _ _]; exact er

/-- **The reading down.** -/
theorem down (G : Geo Φ) (S : Sees Φ y c) (hy' : Before Φ y') (hc' : c' ∈ Φ.test y') (es : (Φ.seen y).1 = (Φ.seen y').1)
    (ec : Φ.cross c = Φ.cross c') (em : Φ.arc c = Φ.arc c') : c ∈ Φ.test y := by
  have cr := N11_3Fin.run_cont c
  have cr' := N11_3Fin.run_cont c'
  have ic : InjOn c.run I := simple_chord S.simple
  obtain ⟨hs', hh', T'⟩ := (test_iff G.val hy').1 hc'
  have ic' : InjOn c'.run I := simple_chord hs'
  obtain ⟨t, t', C, C', E, er⟩ := cuts_down G S hy' hc' ec em
  refine (test_iff G.val S.before).2 ⟨S.simple, S.half, fun e => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := act_box h
    have K := C e; have K' := C' e
    rw [(V_act h1).1] at K K'
    have h3 := ((E e).box h).1
    rw [zoom_seg e _ (dir_cont cr) I0 K.memσ, seg_rev (zcont e _ (dir_cont cr)) I0 K.memσ] at h3
    exact fits_down (G.tube e h2) S.half S.simple hh' (dir_cont cr) (dir_inj ic) (dir_cont cr') (dir_inj ic') (out_chord cr (seg_run c))
      (out_chord cr' (seg_run c')) K K' (er e) h3 ((T' e).box h)
  · exact real_down (dir_cont cr) (dir_cont cr') (C e) (C' e) (er e) ((E e).box h).2 ((T' e).real h)
  · exact flat_down (dir_cont cr) (dir_cont cr') (C e) (C' e) (er e) ((T' e).flat h) fun u hu =>
      (E e).flat h ((seg_mem (dir_cont cr) I0 (C e).memσ (C e).memσ.1).2 ⟨u, hu, rfl⟩)
  · have fy := S.before h.1
    have fy' := hy' h.1
    have yr := N11_3Fin.run_cont y
    have yr' := N11_3Fin.run_cont y'
    have iy' : InjOn y'.run I := ((firstTest_iff y').1 fy').1
    obtain ⟨r, -, -, R, -⟩ := all_times G.first first_before (first_test fy)
    obtain ⟨r', -, -, R', -⟩ := all_times G.first first_before (first_test fy')
    have q := read_chord (Φ := fst₁ Φ) (g := (fst₁ Φ).V) (fun _ => rfl) G.first ((firstTest_iff y).1 fy).1 R
    have q' := read_chord (Φ := fst₁ Φ) (g := (fst₁ Φ).V) (fun _ => rfl) G.first ((firstTest_iff y').1 fy').1 R'
    have es' : N14_1.centralRecordRead (fst₁ Φ).V (chord true y) = N14_1.centralRecordRead (fst₁ Φ).V (chord true y') := by
      unfold Strand.seen at es
      rw [h.1] at es
      exact es
    have e0 := q.1.symm.trans (es'.trans q'.1)
    have ey := rec_all true yr yr' (fun e => (R e).memσ) (fun e => (R' e).memσ) (e₀ := .bottom) e0 e
    have q2 := q.2 e
    have K := R e; have K' := R' e
    rw [(V_twin h).1] at K K' q2
    exact sev_down (dir_cont cr) (dir_cont cr') (dir_cont yr) (dir_cont yr') (dir_inj iy') (C e) (C' e) K K' (er e) ey
      (((E e).twin h).trans q2) ((T' e).twin h)

end IGBlueprint.Lib.N11_4Sdj

end
