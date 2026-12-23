import IGBlueprint.Lib.N11_4SdjTwo
import IGBlueprint.Lib.N11_4SdeStr

/-!
# Node 11.4, `JoinPart` of the walks: the test, end by end

`chord i c`: the walk from the bottom to the top. `dir i e F`: the path of the walk, drawn away from the end `e`. `test_iff`: the test
of a walk is that it is simple, joins the two ends, and at each end satisfies the clause of its state (`EndTest`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Sdj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Rdj
open IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N12_2Fin (tip on_wall level_iff ray_unique meets level_near near_iff tip_near near_anti cl_zero after_disj)

local notation "I" => unitInterval

variable {i : Bool} {e : End} {F : ℝ → Sph} {c y : Curve} {d : ℝ}

def chord (i : Bool) (c : Curve) : Curve := if i then c else c.rev
def dir (i : Bool) (e : End) (F : ℝ → Sph) (u : ℝ) : Sph := if e = endA i then F u else F (1 - u)

theorem dir_A (i : Bool) (F : ℝ → Sph) : dir i (endA i) F = F := by funext u; exact ite_eq_left rfl
theorem dir_B (i : Bool) (F : ℝ → Sph) : dir i (endB i) F = fun u => F (1 - u) := by
  funext u; exact ite_eq_right (by cases i <;> simp [endA, endB])

theorem dir_cont (hF : ContinuousOn F I) : ContinuousOn (dir i e F) I := by
  unfold dir; split_ifs
  · exact hF
  · exact flip_cont hF

theorem dir_inj (hF : InjOn F I) : InjOn (dir i e F) I := by
  unfold dir; split_ifs
  · exact hF
  · exact flip_inj hF

theorem chord_simple (hc : c.Simple) : (chord i c).Simple := by
  unfold chord; split_ifs
  · exact hc
  · exact N14_1.simple_rev hc

theorem simple_chord (hc : (chord i c).Simple) : c.Simple := by
  unfold chord at hc; split_ifs at hc
  · exact hc
  · have := N14_1.simple_rev hc; rwa [N14_1.rev_rev_curve] at this

theorem out_chord (hF : ContinuousOn F I) (hc : c = seg F 0 1) : e.outward (chord i c) = seg (dir i e F) 0 1 := by
  have r : c.rev = seg (fun u => F (1 - u)) 0 1 := by rw [seg_flip, hc, seg_rev hF I0 I1]; norm_num
  have rr : c.rev.rev = c := N14_1.rev_rev_curve c
  cases i <;> cases e
  · show c.rev = _; rw [r]; rfl
  · show c.rev.rev = _; rw [rr, hc]; rfl
  · show c = _; rw [hc]; rfl
  · show c.rev = _; rw [r]; rfl

theorem outA (i : Bool) (c : Curve) : (endA i).outward (chord i c) = c := by
  cases i
  · exact N14_1.rev_rev_curve c
  · rfl

theorem outB (i : Bool) (c : Curve) : (endB i).outward (chord i c) = c.rev := by cases i <;> rfl

theorem end_cases (i : Bool) (e : End) : e = endA i ∨ e = endB i := by cases i <;> cases e <;> simp [endA, endB]
theorem AB (i : Bool) : endB i ≠ endA i := by cases i <;> simp [endA, endB]

theorem turn_zero (e : End) : e.turn (pt 0) = tip e := by
  cases e
  · rfl
  · exact N17_2Ends.exchange_pt_zero

theorem pole_far (e : End) (d : ℝ) : e.turn pole ∉ e.near d := by
  intro h
  have h1 : low (-d) (e.turn (e.turn pole)) := h
  have h2 : e.turn (e.turn pole) = pole := by
    cases e
    · rfl
    · show exchange (exchange pole) = pole
      exact N3_2.exchange_exchange _
  rw [h2] at h1
  rcases h1 with h1 | h1
  · exact OnePoint.infty_ne_coe 0 h1
  · exact h1.1 rfl

/-- The ends of the outward path. -/
theorem dir_ends (hF : ContinuousOn F I) (hc : c = seg F 0 1) (hh : halfChord (chord i c)) :
    dir i e F 0 = tip e ∧ ∀ d, dir i e F 1 ∉ e.near d := by
  have h1 := outward_ends (e := e) hh
  rw [out_chord hF hc, (seg_ends (dir_cont hF) I0 I1).1, (seg_ends (dir_cont hF) I0 I1).2] at h1
  exact ⟨h1.1.trans (turn_zero e), fun d => by rw [h1.2]; exact pole_far e d⟩

/-! ### Flat ends -/

theorem flat_eq {a : Curve} {σ : Side} (h0 : a.start = tip e) (hf : a.finish ∉ e.near d)
    (hr : ∀ u ∈ I, a.run u ∈ e.near d → a.run u ∈ closure σ.physicalRay) (ha : a.Simple) :
    a.trace ∩ e.near d = closure σ.physicalRay ∩ e.near d := by
  have hs : a.trace ∩ e.near d ⊆ closure σ.physicalRay := by rintro _ ⟨⟨u, hu, rfl⟩, h⟩; exact hr u hu h
  refine Subset.antisymm (fun q hq => ⟨hs hq, hq.2⟩) fun q hq => ⟨?_, hq.2⟩
  obtain ⟨t, ht, -, -, h2, h3⟩ := on_wall ha h0 hf hs
  rcases near_iff.1 hq.2 with h | ⟨h4, h5, h6⟩
  · rw [h, ← h0]; exact ⟨0, I0, rfl⟩
  · have h7 : a.run t ∉ e.near (e.sign * level q) := fun h => h3 t ⟨le_rfl, ht.2⟩ (near_anti h6.le h)
    obtain ⟨v, hv, h8⟩ := meets h0 ht h7
    have h9 := ray_unique (h2 v hv) hq.1 h8 (level_iff.2 ⟨h4, h5, rfl⟩)
    exact ⟨v, ⟨hv.1, hv.2.trans ht.2⟩, h9⟩

theorem flat_prefix {a : Curve} {σ : Side} (h0 : a.start = tip e) (hf : a.finish ∉ e.near d) (ha : a.Simple)
    (hr : ∀ u ∈ I, a.run u ∈ e.near d → a.run u ∈ closure σ.physicalRay) :
    a.trace ∩ e.near d ⊆ closure σ.physicalRay ∧
      ∃ b, b.Prefix a ∧ b.trace ⊆ closure σ.physicalRay ∧ Disjoint (a.after b).trace (e.near d) := by
  have hs : a.trace ∩ e.near d ⊆ closure σ.physicalRay := by rintro _ ⟨⟨u, hu, rfl⟩, h⟩; exact hr u hu h
  obtain ⟨t, ht, -, -, h2, h3⟩ := on_wall ha h0 hf hs
  refine ⟨hs, a.part 0 t, ⟨t, ht, rfl⟩, ?_, after_disj ha ht h3⟩
  rw [N15_1.trace_part a le_rfl ht.1 ht.2]
  rintro _ ⟨v, hv, rfl⟩; exact h2 v hv

theorem run_iff {P : Sph → Prop} (hF : ContinuousOn F I) {a : Curve} (h : a = seg F 0 1) :
    (∀ u ∈ I, P (a.run u)) ↔ ∀ u ∈ I, P (F u) := by
  have key : ∀ q, (∃ u ∈ I, a.run u = q) ↔ ∃ u ∈ I, F u = q := fun q => by
    have h1 := seg_mem (q := q) hF I0 I1 zero_le_one
    rw [← h] at h1; exact h1
  constructor
  · intro h1 u hu
    obtain ⟨v, hv, e1⟩ := (key (F u)).2 ⟨u, hu, rfl⟩
    exact e1 ▸ h1 v hv
  · intro h1 u hu
    obtain ⟨v, hv, e1⟩ := (key (a.run u)).1 ⟨u, hu, rfl⟩
    exact e1 ▸ h1 v hv

/-! ### The clauses -/

variable {A : Scheme} (Φ : Strand A)

/-- The neighbourhood of an end which the test looks at. -/
def Zn (e : End) : Set Sph := e.near (Φ.h e - 40 * Φ.L)

/-- The label of the shield. -/
def lbl (e : End) : ArcLabel := Φ.C.edges e Φ.s

/-- The clause of the test at the end `e`; the paths of the walk and of the first walk, drawn away from `e`. -/
structure EndTest (e : End) (y c : Curve) : Prop where
  box : Boxed Φ.i e Φ.u → (lbl Φ e).fits e (Φ.h e) false (chord Φ.i c)
  real : Boxed Φ.i e Φ.u → ∃ u ∈ I, noRealInterval (seg (dir Φ.i e c.run) 0 u) Φ.s ∧ ∀ t ∈ Icc u 1, dir Φ.i e c.run t ∉ Zn Φ e
  flat : Flat Φ.i e Φ.u → ∀ u ∈ I, dir Φ.i e c.run u ∈ Zn Φ e → dir Φ.i e c.run u ∈ closure Φ.s.physicalRay
  twin : Twin Φ.i e Φ.u → ∃ u v, Sev (Zn Φ e) (dir Φ.i e c.run) (dir true e y.run) u v

/-- The strand of the first walk. -/
def fst₁ : Strand A := { Φ with i := true }

variable {Φ}

theorem prefix_run (hF : ContinuousOn F I) {a : Curve} (ha : a = seg F 0 1) {P : Curve → Prop} {Z : Set Sph} :
    (∃ b, b.Prefix a ∧ P b ∧ Disjoint (a.after b).trace Z) ↔ ∃ u ∈ I, P (seg F 0 u) ∧ ∀ t ∈ Icc u 1, F t ∉ Z := by
  rw [ha]; exact prefix_iff hF I0 I1 zero_le_one

theorem firstTest_iff (y : Curve) : y ∈ FirstTest Φ.C Φ.p Φ.L Φ.D Φ.s ↔
    y.Simple ∧ halfChord y ∧ ∀ e, EndTest (fst₁ Φ) e y y := by
  have hc := N11_3Fin.run_cont y
  have o : ∀ e : End, e.outward y = seg (dir true e y.run) 0 1 := fun e => out_chord (i := true) hc (seg_run y)
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun e => ⟨fun hu => (h4 e hu).1, fun hu => ?_, fun hu => ?_, fun hu => absurd hu.1 (by simp [fst₁])⟩⟩
    · exact (prefix_run (dir_cont hc) (o e)).1 (h4 e hu).2
    · have h5 := (h3 e hu).1
      refine (run_iff (P := fun q => q ∈ Zn Φ e → q ∈ closure Φ.s.physicalRay) (dir_cont hc) (o e)).1 fun u hu hz => ?_
      exact h5 ⟨⟨u, hu, rfl⟩, hz⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun e hu => ?_, fun e hu => ⟨(h3 e).box hu, ?_⟩⟩
    · have h5 := (run_iff (P := fun q => q ∈ Zn Φ e → q ∈ closure Φ.s.physicalRay) (dir_cont hc) (o e)).2 ((h3 e).flat hu)
      have h6 := outward_ends (e := e) h2
      exact flat_prefix (h6.1.trans (turn_zero e)) (by rw [h6.2]; exact pole_far e _) (simple_outward e h1) h5
    · exact (prefix_run (dir_cont hc) (o e)).2 ((h3 e).real hu)

/-- A walk with the visits of one along the wall is along the wall. -/
theorem sev_flat {F G : ℝ → Sph} {Z R : Set Sph} (hF : ContinuousOn F I) (hG : ContinuousOn G I) {u v : ℝ} (h : Sev Z F G u v)
    (hR : ∀ t ∈ I, F t ∈ Z → F t ∈ R) : ∀ t ∈ I, G t ∈ Z → G t ∈ R := by
  intro t ht hz
  obtain ⟨t', ht', e1, -⟩ := seg_move hG hF I0 h.2.1 I0 h.1 h.1.1 h.2.2.1.symm ⟨ht.1, (h.symm.le ht hz).le⟩
  rw [e1] at hz ⊢
  exact hR t' (mem_I I0 h.1 ht') hz

theorem secondTest_iff (hv : ∀ e, (A e).valid Φ.p e Φ.L) (hi : Φ.i = false) (hy : y ∈ FirstTest Φ.C Φ.p Φ.L Φ.D Φ.s) :
    (y, c) ∈ SideTest Φ.C Φ.p Φ.L Φ.D Φ.s ↔ (chord Φ.i c).Simple ∧ halfChord (chord Φ.i c) ∧ ∀ e, EndTest Φ e y c := by
  have hyc := N11_3Fin.run_cont y
  have hcc := N11_3Fin.run_cont c
  have oy : ∀ e : End, e.outward y = seg (dir true e y.run) 0 1 := fun e => out_chord (i := true) hyc (seg_run y)
  have oc : ∀ e : End, e.outward (chord Φ.i c) = seg (dir Φ.i e c.run) 0 1 := fun e => out_chord hcc (seg_run c)
  have cy : ∀ e, ContinuousOn (dir true e y.run) I := fun e => dir_cont hyc
  have cc : ∀ e, ContinuousOn (dir Φ.i e c.run) I := fun e => dir_cont hcc
  obtain ⟨y1, y2, y3⟩ := (firstTest_iff y).1 hy
  have ec : chord Φ.i c = shield (y, c) := by rw [hi]; rfl
  have bx : ∀ e, Boxed Φ.i e Φ.u ↔ e.wallValue (Φ.p.wall Φ.s) < 0 := fun e => by rw [hi]; exact Iff.rfl
  have fl : ∀ e, Flat Φ.i e Φ.u ↔ e.wallValue (Φ.p.wall Φ.s) = 0 := fun e => by rw [hi]; exact Iff.rfl
  have tw : ∀ e, Twin Φ.i e Φ.u ↔ 0 < e.wallValue (Φ.p.wall Φ.s) := fun e => by unfold Twin; rw [hi]; simp [Strand.u]
  have sv : ∀ e, SameEndVisits (Zn Φ e) (e.outward y) (e.outward (chord Φ.i c)) ↔
      ∃ u v, Sev (Zn Φ e) (dir true e y.run) (dir Φ.i e c.run) u v := fun e => by
    rw [oy, oc]; exact sev_iff (cy e) (cc e)
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hs : (chord Φ.i c).Simple := ec ▸ (h1 false).1
    have hh : halfChord (chord Φ.i c) := ec ▸ (h1 false).2
    refine ⟨hs, hh, fun e => ⟨fun hu => ?_, fun hu => ?_, fun hu => ?_, fun hu => ?_⟩⟩
    · rw [ec]; exact h3 e ((bx e).1 hu).ne
    · have h4 := (h2 e).2.2.2 ((bx e).1 hu).ne
      change ∃ d : Curve, d.Prefix (e.outward (shield (y, c))) ∧ noRealInterval d Φ.s ∧ Disjoint ((e.outward (shield (y, c))).after d).trace (Zn Φ e) at h4
      rw [← ec] at h4
      exact (prefix_run (cc e) (oc e)).1 h4
    · have h4 := (h2 e).2.2.1 ((fl e).1 hu)
      change SameEndVisits _ (e.outward y) (e.outward (shield (y, c))) at h4
      rw [← ec] at h4
      obtain ⟨u, v, h5⟩ := (sv e).1 h4
      exact sev_flat (cy e) (cc e) h5 ((y3 e).flat (show e.wallValue (Φ.p.wall Φ.s) ≤ 0 from ((fl e).1 hu).le))
    · have h4 := (h2 e).1 ((tw e).1 hu)
      change SameEndVisits _ (e.outward y) (e.outward (shield (y, c))) at h4
      rw [← ec] at h4
      obtain ⟨u, v, h5⟩ := (sv e).1 h4
      exact ⟨v, u, h5.symm⟩
  · rintro ⟨hs, hh, h3⟩
    have same : ∀ e, 0 < e.wallValue (Φ.p.wall Φ.s) → SameEndVisits (Zn Φ e) (e.outward y) (e.outward (chord Φ.i c)) := fun e hu => by
      obtain ⟨u, v, h5⟩ := (h3 e).twin ((tw e).2 hu)
      exact (sv e).2 ⟨v, u, h5.symm⟩
    refine ⟨fun j => ?_, fun e => ?_, fun e hu => ?_⟩
    · cases j
      · show (shield (y, c)).Simple ∧ halfChord (shield (y, c))
        rw [← ec]; exact ⟨hs, hh⟩
      · exact ⟨y1, y2⟩
    · show (_ → SameEndVisits (Zn Φ e) (e.outward y) (e.outward (shield (y, c)))) ∧ (_ → _) ∧
        (_ → SameEndVisits (Zn Φ e) (e.outward y) (e.outward (shield (y, c)))) ∧ (_ → ∃ d, d.Prefix (e.outward (shield (y, c))) ∧
          noRealInterval d Φ.s ∧ Disjoint ((e.outward (shield (y, c))).after d).trace (Zn Φ e))
      rw [← ec]
      refine ⟨same e, hy.2.2.1 e, fun hu => ?_, fun hu => ?_⟩
      · have e1 := outward_ends (e := e) y2
        have e2 := outward_ends (e := e) hh
        have p1 := flat_eq (e := e) (d := Φ.h e - 40 * Φ.L) (σ := Φ.s) (e1.1.trans (turn_zero e)) (by rw [e1.2]; exact pole_far e _)
          ((run_iff (P := fun q => q ∈ Zn Φ e → q ∈ closure Φ.s.physicalRay) (cy e) (oy e)).2
            ((y3 e).flat (show e.wallValue (Φ.p.wall Φ.s) ≤ 0 from hu.le))) (simple_outward e y1)
        have p2 := flat_eq (e := e) (d := Φ.h e - 40 * Φ.L) (σ := Φ.s) (e2.1.trans (turn_zero e)) (by rw [e2.2]; exact pole_far e _)
          ((run_iff (P := fun q => q ∈ Zn Φ e → q ∈ closure Φ.s.physicalRay) (cc e) (oc e)).2 ((h3 e).flat ((fl e).2 hu)))
          (simple_outward e hs)
        exact (cl_zero (simple_outward e y1) (simple_outward e hs) (e1.1.trans (turn_zero e)) (e2.1.trans (turn_zero e))
          (by rw [e1.2]; exact pole_far e _) (by rw [e2.2]; exact pole_far e _) p1 p2).2.2.1 rfl
      · rcases lt_or_gt_of_ne hu with h | h
        · exact (prefix_run (cc e) (oc e)).2 ((h3 e).real ((bx e).2 h))
        · exact noReal_of_sameEndVisits (near_open e _) (simple_outward e hs) (simple_outward e y1)
            (N12_2Fin.same_symm (same e h)) (hy.2.2.2 e h).2
    · show ((A e).edge (Φ.C.h e) Φ.s).fits e (Φ.C.shieldHeight Φ.L Φ.D e) false (shield (y, c))
      rw [← ec]
      rcases lt_or_gt_of_ne hu with h | h
      · exact (h3 e).box ((bx e).2 h)
      · exact fits_of_sameEndVisits (((hv e).2.1 (Φ.C.h e) Φ.s hu).2.2.2.2).1 hs y1 hh y2 (N12_2Fin.same_symm (same e h))
          (hy.2.2.2 e h).1

/-- The first walk is tested when the second one is drawn. -/
def Before (Φ : Strand A) (y : Curve) : Prop := Φ.i = false → y ∈ FirstTest Φ.C Φ.p Φ.L Φ.D Φ.s

/-- **The test of a walk, end by end.** -/
theorem test_iff (hv : ∀ e, (A e).valid Φ.p e Φ.L) (hy : Before Φ y) :
    c ∈ Φ.test y ↔ (chord Φ.i c).Simple ∧ halfChord (chord Φ.i c) ∧ ∀ e, EndTest Φ e y c := by
  cases hi : Φ.i
  · have h1 := secondTest_iff (c := c) hv hi (hy hi)
    rw [hi] at h1
    rw [← h1]
    unfold Strand.test
    rw [hi]; exact Iff.rfl
  · have h1 := firstTest_iff (Φ := Φ) c
    have e1 : fst₁ Φ = Φ := by obtain ⟨a, b, c, d, f, g, h, i, j, k, l⟩ := Φ; change d = true at hi; subst hi; rfl
    rw [e1] at h1
    unfold Strand.test
    rw [hi, ite_eq_left rfl, h1]
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun e => ⟨fun h => ⟨h.box, h.real, h.flat, fun hu => ?_⟩,
      fun h => ⟨h.box, h.real, h.flat, fun hu => ?_⟩⟩)) <;>
    · have := hu.1; rw [hi] at this; cases this

end IGBlueprint.Lib.N11_4Sdj

end
