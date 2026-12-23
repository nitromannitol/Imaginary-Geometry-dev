import IGBlueprint.Lib.N11_4SdjTest

/-!
# Node 11.4, `JoinPart` of the walks: the times of a tested walk, its pieces and its record

`all_times`: a walk of the test has its two times at each end. `path_eq`, `cross_eq`, `out_eq`, `arc_eq`, `tail_eq`: the four pieces are
the parts between these times. `read_eq`: the record is crossing and arc, the missing ends are the other two pieces.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Sdj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Rdj
open IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N12_2Fin (tip)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {e : End} {c y : Curve} {H : ℝ → Sph} {a b θ : ℝ}

/-- The other end. -/
def oth (e : End) : End := if e = .bottom then .top else .bottom
theorem oth_oth (e : End) : oth (oth e) = e := by cases e <;> rfl
theorem oth_A (i : Bool) : oth (endA i) = endB i := by cases i <;> rfl
theorem oth_B (i : Bool) : oth (endB i) = endA i := by cases i <;> rfl

/-- What the geometry needs of the labels and the heights. -/
structure Geo (Φ : Strand A) : Prop where
  val : ∀ e, (A e).valid Φ.p e Φ.L
  pos : 0 < Φ.L
  tube : ∀ e, e.wallValue Φ.u ≠ 0 → TubeOK (wide (lbl Φ e)) e Φ.L
  deep : ∀ e, 80 * Φ.L ≤ Φ.h e

theorem Geo.first (G : Geo Φ) : Geo (fst₁ Φ) := ⟨G.val, G.pos, G.tube, G.deep⟩

theorem Geo.dj (G : Geo Φ) (e : End) : Disjoint (Zn Φ e) (Zn Φ (oth e)) := by
  have h1 := G.deep .bottom; have h2 := G.deep .top; have h3 := G.pos
  have h : Disjoint (Zn Φ .bottom) (Zn Φ .top) := N12_2Fin.near_disj (by linarith)
  cases e
  · exact h
  · exact h.symm

/-! ### The gates -/

theorem states (i : Bool) (e : End) (u : Wall) : Boxed i e u ∨ Flat i e u ∨ Twin i e u := by
  cases i
  · rcases lt_trichotomy (e.wallValue u) 0 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨rfl, h⟩)
  · rcases lt_or_ge 0 (e.wallValue u) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem act_box (h : Boxed Φ.i e Φ.u) : e.activePart Φ.u Φ.i ∧ e.wallValue Φ.u ≠ 0 := by
  unfold N11_4Sde.Boxed at h; unfold End.activePart
  split_ifs at h ⊢
  · exact ⟨h, h.ne'⟩
  · exact ⟨h.ne, h.ne⟩

theorem act_flat (h : Flat Φ.i e Φ.u) : ¬e.activePart Φ.u Φ.i := by
  unfold Flat at h; unfold End.activePart
  split_ifs at h ⊢
  · exact not_lt.2 h
  · exact not_not.2 h

theorem act_twin (h : Twin Φ.i e Φ.u) : e.activePart Φ.u Φ.i ∧ e.wallValue Φ.u ≠ 0 := by
  unfold End.activePart
  rw [h.1]
  exact ⟨h.2.ne', h.2.ne'⟩

theorem V_act (h : e.activePart Φ.u Φ.i) : Φ.V e = (lbl Φ e).gate e (Φ.h e) ∧ Φ.W e = gateW (lbl Φ e) e (Φ.h e) :=
  ⟨ite_eq_left h, ite_eq_left h⟩

theorem V_flat (h : ¬e.activePart Φ.u Φ.i) : Φ.V e = extendedLevel e (Φ.h e) ∧ Φ.W e = extendedLevel e (Φ.h e) :=
  ⟨ite_eq_right h, ite_eq_right h⟩

theorem act_ne {i : Bool} {e : End} {u : Wall} (h : e.activePart u i) : e.wallValue u ≠ 0 := by
  unfold End.activePart at h
  split_ifs at h
  · exact h.ne'
  · exact h

theorem level_closed (e : End) (d : ℝ) : IsClosed (extendedLevel e d) := by
  have h : extendedLevel e d = {z | high (e.sign * d) z}ᶜ ∩ {z | low (e.sign * d) z}ᶜ := rfl
  rw [h]; exact (N14_1.isOpen_high _).isClosed_compl.inter (N14_1.isOpen_low _).isClosed_compl

theorem Geo.V_closed (G : Geo Φ) (e : End) : IsClosed (Φ.V e) := by
  by_cases h : e.activePart Φ.u Φ.i
  · rw [(V_act h).1]; exact N11_4Rdn.gate_closed (G.tube e (act_ne h)).box _ _
  · rw [(V_flat h).1]; exact level_closed _ _

theorem Geo.W_closed (G : Geo Φ) (e : End) : IsClosed (Φ.W e) := by
  by_cases h : e.activePart Φ.u Φ.i
  · rw [(V_act h).2]; exact gateW_closed (G.tube e (act_ne h)).box _ _
  · rw [(V_flat h).2]; exact level_closed _ _

/-- The gate of the first walk where the second one repeats it. -/
theorem V_twin (h : Twin Φ.i e Φ.u) : (fst₁ Φ).V e = Φ.V e ∧ (fst₁ Φ).W e = Φ.W e ∧ Boxed (fst₁ Φ).i e (fst₁ Φ).u := by
  have h1 : e.activePart (fst₁ Φ).u (fst₁ Φ).i := h.2
  have h2 := V_act (Φ := fst₁ Φ) h1
  have h3 := V_act (act_twin h).1
  exact ⟨h2.1.trans h3.1.symm, h2.2.trans h3.2.symm, h.2⟩

/-! ### The times -/

/-- The two times at the end `e`, with what the test says of the part before them. -/
structure Tm (Φ : Strand A) (e : End) (y c : Curve) (θ ω : ℝ) : Prop where
  at_ : EndAt (Φ.V e) (Φ.W e) (Zn Φ e) (dir Φ.i e c.run) θ ω
  box : Boxed Φ.i e Φ.u → (lbl Φ e).broad.follows (seg (fun u => zm e (Φ.h e) (dir Φ.i e c.run u)) θ 0)
  flat : Flat Φ.i e Φ.u → ∀ u ∈ Icc 0 ω, dir Φ.i e c.run u ∈ closure Φ.s.physicalRay
  twin : Twin Φ.i e Φ.u → ∃ θ' ω', EndAt (Φ.V e) (Φ.W e) (Zn Φ e) (dir true e y.run) θ' ω' ∧
    seg (dir Φ.i e c.run) 0 θ = seg (dir true e y.run) 0 θ' ∧ seg (dir Φ.i e c.run) 0 ω = seg (dir true e y.run) 0 ω' ∧
    ∃ u v, Sev (Zn Φ e) (dir Φ.i e c.run) (dir true e y.run) u v

theorem end_times (G : Geo Φ) (hy : Before Φ y) (hc : c ∈ Φ.test y) (e : End) : ∃ θ ω, Tm Φ e y c θ ω := by
  obtain ⟨hs, hh, ht⟩ := (test_iff G.val hy).1 hc
  have cr := N11_3Fin.run_cont c
  have yr := N11_3Fin.run_cont y
  have ic : InjOn c.run I := simple_chord hs
  have L0 := G.pos
  rcases states Φ.i e Φ.u with h | h | h
  · obtain ⟨h1, h2⟩ := act_box h
    obtain ⟨θ, ω, E, f⟩ := endAt_box (G.tube e h2) hh (dir_cont (i := Φ.i) (e := e) cr) (out_chord cr (seg_run c)) ((ht e).box h)
    refine ⟨θ, ω, ?_, fun _ => f, fun h3 => absurd h1 (act_flat h3), fun h3 => ?_⟩
    · rw [(V_act h1).1, (V_act h1).2]; exact E
    · unfold N11_4Sde.Boxed at h; rw [h3.1] at h
      exact absurd h3.2 (not_lt.2 (le_of_lt h))
  · obtain ⟨e0, e1⟩ := dir_ends (i := Φ.i) (e := e) cr (seg_run c) hh
    obtain ⟨t, E, f⟩ := endAt_flat (e := e) (h := Φ.h e) (r := Φ.h e - 40 * Φ.L) (σ := Φ.s) (dir_cont (i := Φ.i) (e := e) cr) (dir_inj ic)
      e0 (e1 _) (by linarith) ((ht e).flat h)
    have h1 := act_flat h
    refine ⟨t, t, ?_, fun h3 => absurd (act_box h3).1 h1, fun _ => f, fun h3 => absurd (act_twin h3).1 h1⟩
    rw [(V_flat h1).1, (V_flat h1).2]; exact E
  · obtain ⟨h1, h2⟩ := act_twin h
    obtain ⟨y1, y2, y3⟩ := (firstTest_iff y).1 (hy h.1)
    obtain ⟨θ, ω, E, f⟩ := endAt_box (G.tube e h2) (h := Φ.h e) y2 (dir_cont (i := true) (e := e) yr)
      (out_chord (i := true) yr (seg_run y)) ((y3 e).box h.2)
    have hsv := (ht e).twin h
    obtain ⟨v, u, sv⟩ := hsv
    have sv' := sv.symm
    have iy : InjOn y.run I := y1
    obtain ⟨θ', ω', E', -, a1, a2, -⟩ := E.move (dir_cont (i := true) (e := e) yr) (dir_cont (i := Φ.i) (e := e) cr) (dir_inj ic)
      sv'.1 sv'.2.1 sv'.2.2.1 (sv'.le E.mem (E.near ω ⟨E.mem.1, le_rfl⟩)).le
      fun t ht hlt hv => sv'.2.2.2.2 t ⟨hlt.le, ht.2⟩ (N11_4.gate_sub (G.tube e h2).box (G.tube e h2).area L0 e hv)
    refine ⟨θ', ω', ?_, fun h3 => ?_, fun h3 => absurd h1 (act_flat h3), fun _ => ⟨θ, ω, ?_, a1.symm, a2.symm, v, u, sv⟩⟩
    · rw [(V_act h1).1, (V_act h1).2]; exact E'
    · unfold N11_4Sde.Boxed at h3; rw [h.1] at h3
      exact absurd h.2 (not_lt.2 (le_of_lt h3))
    · rw [(V_act h1).1, (V_act h1).2]; exact E

/-- The times at both ends, and the walk between its gates seen from each end. -/
def CutAll (Φ : Strand A) (c : Curve) (t : End → ℝ) : Prop :=
  ∀ e, Cut2 (Φ.V e) (Zn Φ e) (Φ.V (oth e)) (Zn Φ (oth e)) (dir Φ.i e c.run) (t e) (1 - t (oth e))

theorem dir_oth (i : Bool) (e : End) (F : ℝ → Sph) : (fun u => dir i e F (1 - u)) = dir i (oth e) F := by
  funext u
  rcases end_cases i e with h | h
  · rw [h, oth_A, dir_A, dir_B]
  · rw [h, oth_B, dir_A, dir_B]; show F (1 - (1 - u)) = F u; rw [sub_sub_cancel]

theorem all_times (G : Geo Φ) (hy : Before Φ y) (hc : c ∈ Φ.test y) :
    ∃ t w : End → ℝ, (∀ e, Tm Φ e y c (t e) (w e)) ∧ CutAll Φ c t ∧ ∀ e, w e < 1 - w (oth e) := by
  choose t w h using end_times G hy hc
  have key := fun e => cut2_of (h e).at_ (by rw [dir_oth]; exact (h (oth e)).at_) (G.dj e)
  exact ⟨t, w, h, fun e => (key e).1, fun e => (key e).2⟩

/-! ### The pieces -/

section pieces
variable {σ τ β : ℝ}

theorem path_eq (G : Geo Φ) (hτ : τ ∈ I) (hw : c.run τ ∈ Φ.W Φ.a) (off : ∀ u ∈ I, u < τ → c.run u ∉ Φ.W Φ.a) :
    Φ.path c = seg c.run 0 τ := by
  have h := hit_up (N11_3Fin.run_cont c) I0 I1 hτ (G.W_closed Φ.a) (fun u hu _ h => off u hu h) hw
  rwa [← seg_run c] at h

theorem thr_eq (G : Geo Φ) (hτ : τ ∈ I) (hσ : σ ∈ Icc 0 τ) (hv : c.run σ ∈ Φ.V Φ.a) (off : ∀ u ∈ I, σ < u → u ≤ τ → c.run u ∉ Φ.V Φ.a)
    (e : Φ.path c = seg c.run 0 τ) : (Φ.path c).rev.through (Φ.V Φ.a) = seg c.run τ σ := by
  rw [e, seg_rev (N11_3Fin.run_cont c) I0 hτ]
  exact hit_down (N11_3Fin.run_cont c) I0 hτ hσ (G.V_closed Φ.a) off hv

theorem cross_eq (G : Geo Φ) (hτ : τ ∈ I) (hσ : σ ∈ Icc 0 τ) (hv : c.run σ ∈ Φ.V Φ.a)
    (off : ∀ u ∈ I, σ < u → u ≤ τ → c.run u ∉ Φ.V Φ.a) (e : Φ.path c = seg c.run 0 τ) :
    Φ.cross c = seg c.run σ τ ∧ Φ.out c = seg c.run 0 σ := by
  have hσI : σ ∈ I := mem_I I0 hτ hσ
  have h := thr_eq G hτ hσ hv off e
  have cr := N11_3Fin.run_cont c
  unfold Strand.cross Strand.out
  rw [h, e, seg_rev cr I0 hτ, rest_down cr I0 hτ hσ]
  exact ⟨seg_rev cr hτ hσI, seg_rev cr hσI I0⟩

theorem after_path (hτ : τ ∈ I) (e : Φ.path c = seg c.run 0 τ) : c.after (Φ.path c) = seg c.run τ 1 := by
  rw [e]
  have h := rest_up (N11_3Fin.run_cont c) I0 I1 hτ
  rwa [← seg_run c] at h

theorem arc_eq (G : Geo Φ) (hτ : τ ∈ I) (hβ : β ∈ Icc τ 1) (hv : c.run β ∈ Φ.V Φ.b)
    (off : ∀ u ∈ I, τ ≤ u → u < β → c.run u ∉ Φ.V Φ.b) (e : Φ.path c = seg c.run 0 τ) :
    Φ.arc c = seg c.run τ β ∧ Φ.tail c = seg c.run β 1 := by
  have cr := N11_3Fin.run_cont c
  have h1 : Φ.arc c = seg c.run τ β := by
    unfold Strand.arc
    rw [after_path hτ e]
    exact hit_up cr hτ I1 hβ (G.V_closed Φ.b) off hv
  refine ⟨h1, ?_⟩
  unfold Strand.tail
  rw [h1, after_path hτ e]
  exact rest_up cr hτ I1 hβ

end pieces

/-- The pieces of a walk of the test. -/
theorem test_pieces (G : Geo Φ) {t w : End → ℝ} (ht : ∀ e, Tm Φ e y c (t e) (w e)) (hw : w Φ.a < 1 - w Φ.b) :
    Φ.path c = seg c.run 0 (w Φ.a) ∧ Φ.cross c = seg c.run (t Φ.a) (w Φ.a) ∧ Φ.out c = seg c.run 0 (t Φ.a) ∧
      Φ.arc c = seg c.run (w Φ.a) (1 - t Φ.b) ∧ Φ.tail c = seg c.run (1 - t Φ.b) 1 := by
  have ha := (ht Φ.a).at_
  have hb := (ht Φ.b).at_
  rw [show dir Φ.i Φ.a c.run = c.run from dir_A _ _] at ha
  rw [show dir Φ.i Φ.b c.run = fun u => c.run (1 - u) from dir_B _ _] at hb
  have e1 := path_eq G ha.mem ha.at_w ha.w_off
  obtain ⟨e2, e3⟩ := cross_eq G ha.mem ha.le ha.at_v (fun u hu h _ => ha.v_off u hu h) e1
  obtain ⟨e4, e5⟩ := arc_eq G ha.mem (β := 1 - t Φ.b) ⟨by linarith [hb.le.2], by linarith [hb.le.1]⟩ hb.at_v (fun u hu _ h h1 =>
    hb.v_off (1 - u) (flip_mem hu) (by linarith) (by show c.run (1 - (1 - u)) ∈ _; rw [sub_sub_cancel]; exact h1)) e1
  exact ⟨e1, e2, e3, e4, e5⟩

/-! ### The record -/

theorem between_seg (cH : ContinuousOn H I) (iH : InjOn H I) (ha : a ∈ I) (hb : b ∈ I) :
    (seg H 0 1).between (H a) (H b) = seg H a b := by
  obtain ⟨φ, f1, f2, f3, -, -, -, f7⟩ := N11_1FinFin.clock_exists (seg_cont cH I0 I1)
  have h' : ∀ s ∈ I, (seg H 0 1).run (φ s) = H s := fun s hs => (f7 s hs).trans (by rw [sub_zero, one_mul, zero_add])
  have hs := simple_seg' cH iH
  show (seg H 0 1).part ((seg H 0 1).firstTime {H a}) ((seg H 0 1).firstTime {H b}) = _
  rw [← h' a ha, ← h' b hb, N15_8Fin.firstTime_run hs (f3 ha), N15_8Fin.firstTime_run hs (f3 hb)]
  have h := part_seg f1 f2 f3 f7 ha hb
  rw [seg_seg] at h
  refine Eq.trans h ?_
  norm_num

theorem read_cut {x : Curve} (hx : x.Simple) (cH : ContinuousOn H I) (hc : e.outward x = seg H 0 1) (hθ : θ ∈ I) {V : Set Sph}
    (hV : IsClosed V) (hv : H θ ∈ V) (off : ∀ u ∈ I, θ < u → H u ∉ V) : N14_1.cutToRead e V x = seg H 0 θ := by
  rw [N14_1.cutToRead_eq e V hx]
  show ((e.outward x).rev.after ((e.outward x).rev.through V)).rev = _
  rw [hc, seg_rev cH I0 I1, hit_down cH I0 I1 hθ hV (fun u hu h _ => off u hu h) hv, rest_down cH I0 I1 hθ, seg_rev cH hθ I0]

/-- The record of the walk from the bottom to the top, and its missing ends. -/
theorem read_chord {g : PairOfCuts} (hg : ∀ e, g e = Φ.V e) (G : Geo Φ) (hs : c.Simple) {t : End → ℝ} (ht : CutAll Φ c t) :
    N14_1.centralRecordRead g (chord Φ.i c) = seg (dir Φ.i .bottom c.run) (t .bottom) (1 - t .top) ∧
      ∀ e, N14_1.cutToRead e (g e) (chord Φ.i c) = seg (dir Φ.i e c.run) 0 (t e) := by
  have cr := N11_3Fin.run_cont c
  have ic : InjOn c.run I := hs
  have h1 : ∀ e, N14_1.cutToRead e (g e) (chord Φ.i c) = seg (dir Φ.i e c.run) 0 (t e) := fun e =>
    read_cut (chord_simple hs) (dir_cont cr) (out_chord cr (seg_run c)) (ht e).memσ (hg e ▸ G.V_closed e) (hg e ▸ (ht e).at_a)
      (hg e ▸ (ht e).off_a)
  refine ⟨?_, h1⟩
  unfold N14_1.centralRecordRead
  rw [h1, h1, (seg_ends (dir_cont cr) I0 (ht .bottom).memσ).2, (seg_ends (dir_cont cr) I0 (ht .top).memσ).2]
  have e1 : dir Φ.i .top c.run (t .top) = dir Φ.i .bottom c.run (1 - t .top) := by
    have := congrFun (dir_oth Φ.i .top c.run) (1 - t .top)
    rw [sub_sub_cancel] at this; exact this
  have e2 : chord Φ.i c = seg (dir Φ.i .bottom c.run) 0 1 := out_chord (e := .bottom) cr (seg_run c)
  rw [e1, e2]
  exact between_seg (dir_cont cr) (dir_inj ic) (ht .bottom).memσ (ht .bottom).memβ

/-- **The record and the missing ends of a walk of the test.** -/
theorem read_eq (G : Geo Φ) (hy : Before Φ y) (hc : c ∈ Φ.test y) :
    Φ.read c = ((Φ.cross c).join (Φ.arc c), Φ.ends (Φ.out c, Φ.tail c)) := by
  obtain ⟨t, w, h1, h2, h3⟩ := all_times G hy hc
  have hs := simple_chord ((test_iff G.val hy).1 hc).1
  have cr := N11_3Fin.run_cont c
  obtain ⟨-, e2, e3, e4, e5⟩ := test_pieces G h1 (by have := h3 Φ.a; rwa [show oth Φ.a = Φ.b from oth_A _] at this)
  have ha := (h1 Φ.a).at_
  have tb : t Φ.b ∈ I := (h2 Φ.b).memσ
  have w1 : w Φ.a ≤ 1 - t Φ.b := by
    have := h3 Φ.a; rw [show oth Φ.a = Φ.b from oth_A _] at this
    linarith [(h1 Φ.b).at_.le.2]
  have jn : (Φ.cross c).join (Φ.arc c) = seg c.run (t Φ.a) (1 - t Φ.b) := by
    rw [e2, e4]; exact seg_join' cr ha.memθ (flip_mem tb) ⟨ha.le.2, w1⟩
  have en : ∀ e, Φ.ends (Φ.out c, Φ.tail c) e = seg (dir Φ.i e c.run) 0 (t e) := fun e => by
    unfold Strand.ends
    rcases end_cases Φ.i e with h | h
    · rw [h]; rw [ite_eq_left (show endA Φ.i = Φ.a from rfl), dir_A]; exact e3
    · rw [h]; rw [ite_eq_right (show endB Φ.i ≠ Φ.a from AB _), dir_B]
      show (Φ.tail c).rev = _
      rw [e5, seg_rev cr (flip_mem tb) I1, seg_flip, sub_zero]; rfl
  rw [jn]
  unfold Strand.read
  cases hi : Φ.i
  · have h4 := read_chord (Φ := Φ) (g := Φ.C.wCut Φ.p Φ.L Φ.D Φ.s false) (fun e => by unfold Strand.V; rw [hi]) G hs h2
    rw [hi] at h4
    refine Prod.ext ?_ (funext fun e => ?_)
    · show (N14_1.centralRecordRead _ (chord false c)).rev = _
      rw [h4.1, seg_rev (dir_cont cr) (h2 .bottom).memσ (flip_mem (h2 .top).memσ)]
      rw [show dir false .bottom c.run = fun u => c.run (1 - u) from dir_B false _, seg_flip, sub_sub_cancel]
      rw [show Φ.a = .top by unfold Strand.a; rw [hi]; rfl, show Φ.b = .bottom by unfold Strand.b; rw [hi]; rfl]
    · exact (h4.2 e).trans ((en e).trans (by rw [hi])).symm
  · have h4 := read_chord (Φ := Φ) (g := Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true) (fun e => by unfold Strand.V; rw [hi]) G hs h2
    rw [hi] at h4
    refine Prod.ext ?_ (funext fun e => ?_)
    · show N14_1.centralRecordRead _ (chord true c) = _
      rw [h4.1, show dir true .bottom c.run = c.run from dir_A true _]
      rw [show Φ.a = .bottom by unfold Strand.a; rw [hi]; rfl, show Φ.b = .top by unfold Strand.b; rw [hi]; rfl]
    · exact (h4.2 e).trans ((en e).trans (by rw [hi])).symm

end IGBlueprint.Lib.N11_4Sdj

end
