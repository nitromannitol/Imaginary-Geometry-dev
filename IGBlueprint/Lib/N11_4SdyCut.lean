import IGBlueprint.Lib.N11_4SdyAse
import IGBlueprint.Lib.N11_4SdjFin
import IGBlueprint.Lib.N11_4SdaDefs

/-!
# Node 11.4, `StayStep`: the rest of a walk at an end without a box

`back`: if `G` contains a beginning of `a`, they have the same beginning. `follow`: a walk with `Stick` which meets its bank has the rest of
the bank. `stay_tail`: so a walk with `Mid` has `Arr`, and at a flat end the rest is `rayTail`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Sdy

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Rdj
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sdj
open IGBlueprint.Lib.N12_2Fin (tip initial part_of_initial level_near ray_unique)
open IGBlueprint.Lib.N11_4Sda (rayTail)

local notation "I" => unitInterval

section
variable {a c : Curve} {G : ℝ → Sph} {r θ θ' ν' d : ℝ} {e : End}

/-- **Two paths with a common beginning.** -/
theorem back (ha : a.Simple) (cG : ContinuousOn G I) (iG : InjOn G I) (h0 : G 0 = a.start) (hr : 0 < r) (hr1 : r ≤ 1)
    (h : ∀ u ∈ Icc 0 r, a.run u ∈ G '' I) (hθ' : θ' ∈ Icc 0 r) (hθ : θ ∈ I) (he : a.run θ' = G θ) :
    seg G 0 θ = seg a.run 0 θ' := by
  have ac := N11_3Fin.run_cont a
  have rI : r ∈ I := ⟨hr.le, hr1⟩
  set g := seg G 0 1 with hg
  have gs : g.Simple := simple_seg' cG iG
  have gc := N11_3Fin.run_cont g
  have g0 : g.start = a.start := (seg_ends cG I0 I1).1.trans h0
  set Q := a.run '' Icc 0 r with hQ
  have qc : IsClosed Q := (isCompact_Icc.image (N17_2Window.continuous_run a)).isClosed
  have qp : IsPreconnected Q := isPreconnected_Icc.image _ (N17_2Window.continuous_run a).continuousOn
  have qs : Q ⊆ g.trace := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨v, hv, e1⟩ := h u hu
    exact (seg_mem cG I0 I1 zero_le_one).2 ⟨v, hv, e1⟩
  have q0 : g.start ∈ Q := g0 ▸ ⟨0, ⟨le_rfl, hr.le⟩, rfl⟩
  obtain ⟨t, ht, h1⟩ := initial gs qc qp qs q0
  have t0 : 0 < t := by
    obtain ⟨v, hv, e1⟩ := qs ⟨r, ⟨hr.le, le_rfl⟩, rfl⟩
    have h2 := (h1 v hv).1 (e1 ▸ ⟨r, ⟨hr.le, le_rfl⟩, rfl⟩)
    refine lt_of_lt_of_le (lt_of_le_of_ne hv.1 fun h3 => ?_) h2
    rw [← h3] at e1
    exact hr.ne (ha I0 rI (g0.symm.trans e1))
  have e2 : seg g.run 0 t = seg a.run 0 r := by
    refine _root_.IGBlueprint.Lib.N11_4Gate.eq_of_trace (simple_part gs gc I0 ht t0) (simple_part ha ac I0 rI hr) ?_ ?_
    · exact (seg_ends gc I0 ht).1.trans (g0.trans (seg_ends ac I0 rI).1.symm)
    · refine (part_of_initial ht qs h1).trans ?_
      exact (N15_1.trace_part a le_rfl hr.le hr1).symm
  obtain ⟨u, hu, e3, e4, -⟩ := seg_move ac gc I0 rI I0 ht t0.le e2.symm hθ'
  obtain ⟨v, hv, e5, e6, -⟩ := seg_move gc cG I0 I1 I0 I1 zero_le_one (seg_run g).symm (mem_I I0 ht hu)
  have e7 : v = θ := iG hv hθ (by rw [← e5, ← e3, he])
  rw [← e7, ← e6, ← e4]

/-- **A walk which meets its bank near the end has the rest of the bank.** -/
theorem follow (ha : a.Simple) (cG : ContinuousOn G I) (iG : InjOn G I) (h0 : G 0 = a.start) (hc : c.trace ⊆ G '' I)
    (hS : Stick e d a c) (h1 : 0 ≤ θ') (h2 : θ' < ν') (h3 : ν' ≤ 1) (hn : ∀ u ∈ Icc 0 θ', a.run u ∈ e.near d)
    (hi : ∀ u ∈ Icc θ' ν', a.run u ∈ c.trace) (hθ : θ ∈ I) (he : a.run θ' = G θ) : seg G 0 θ = seg a.run 0 θ' := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 ((N12_2Fin.near_open e d).preimage (N17_2Window.continuous_run a)) θ' (hn θ' ⟨h1, le_rfl⟩)
  set t := min (θ' + ε / 2) ν' with ht
  have t1 : θ' < t := lt_min (by linarith) h2
  have t2 : t ≤ ν' := min_le_right _ _
  set r := (θ' + t) / 2 with hr
  have r1 : θ' < r := by rw [hr]; linarith
  have r2 : r < t := by rw [hr]; linarith
  have key := hS r t (h1.trans_lt r1) r2 (t2.trans h3) (fun u hu => by
    rcases le_total u θ' with h4 | h4
    · exact hn u ⟨hu.1, h4⟩
    · refine h ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [hu.2.trans (min_le_left _ _)]) fun u hu => hi u ⟨r1.le.trans hu.1, hu.2.trans t2⟩
  exact back ha cG iG h0 (h1.trans_lt r1) ((r2.le.trans t2).trans h3) (fun u hu => hc (key u hu)) ⟨h1, r1.le⟩ hθ he

/-- A bank along the wall may be replaced by the wall. -/
theorem stick_ray {y : Curve} (ha : a.Simple) (hy : y.Simple) (h0 : y.start = a.start) (hn : a.trace ∩ e.near d ⊆ y.trace)
    (hS : Stick e d y c) : Stick e d a c := by
  intro r t hr hrt ht hz hi
  have ac := N11_3Fin.run_cont a
  have yc := N11_3Fin.run_cont y
  have tI : t ∈ I := ⟨(hr.trans hrt).le, ht⟩
  have sub : ∀ u ∈ Icc 0 t, a.run u ∈ y.run '' I := fun u hu => hn ⟨⟨u, mem_I I0 tI hu, rfl⟩, hz u hu⟩
  obtain ⟨t₁, m1, e1⟩ := sub t ⟨tI.1, le_rfl⟩
  have s1 := back ha yc hy h0 (hr.trans hrt) ht sub ⟨tI.1, le_rfl⟩ m1 e1.symm
  obtain ⟨r₁, m2, e2, s2, s3⟩ := seg_move ac yc I0 tI I0 m1 m1.1 s1.symm ⟨hr.le, hrt.le⟩
  have rI : r ∈ I := ⟨hr.le, hrt.le.trans ht⟩
  have mr : r₁ ∈ I := mem_I I0 m1 m2
  have p1 : 0 < r₁ := lt_of_le_of_ne m2.1 fun h => hr.ne (ha I0 rI (by rw [e2, ← h]; exact h0.symm))
  have p2 : r₁ < t₁ := lt_of_le_of_ne m2.2 fun h => hrt.ne (ha rI tI (by rw [e2, h, e1]))
  have key := hS r₁ t₁ p1 p2 m1.2 (fun u hu => by
    obtain ⟨v, hv, e3, -⟩ := seg_move yc ac I0 m1 I0 tI tI.1 s1 hu
    rw [e3]; exact hz v hv) fun u hu => by
    obtain ⟨v, hv, e3, -⟩ := seg_move yc ac mr m1 rI tI hrt.le s3.symm hu
    rw [e3]; exact hi v hv
  intro u hu
  obtain ⟨v, hv, e3, -⟩ := seg_move ac yc I0 rI I0 mr mr.1 s2 hu
  rw [e3]; exact key v hv

end

variable {A : Scheme} {Φ : Strand A} {x y c : Curve}

/-- What is used almost surely of the walk. -/
def Stays (Φ : Strand A) (y c : Curve) : Prop :=
  (Φ.i = true → End.top.wallValue Φ.u ≤ 0 → Stick .top (Φ.h Φ.b - 40 * Φ.L) (End.top.outward (alongRay Φ.s)) c) ∧
    (Φ.i = false → 0 ≤ End.bottom.wallValue Φ.u → Stick .bottom (Φ.h Φ.b - 40 * Φ.L) y c)

theorem ray_half (s : Side) : halfChord (alongRay s) :=
  ⟨N14_1.alongRay_start s, N14_1.alongRay_finish s, (N7_3Fin.last_alongRay s).walk.sub⟩

theorem ray_tr (s : Side) : (alongRay s).trace = closure s.physicalRay := by rw [N10_7Fin.rim_trace, N10_7Fin.closure_ray]

/-- **The rest of a walk at an end without a box.** -/
theorem stay_tail (G : Geo Φ) (hb : ¬N11_4Sde.Boxed Φ.i Φ.b Φ.u) (hy : Before Φ y) (hs : (chord Φ.i c).Simple)
    (hh : halfChord (chord Φ.i c)) (hS : Stays Φ y c) (M : Φ.Mid y c) :
    Φ.Arr y c ∧ (Flat Φ.i Φ.b Φ.u → Φ.tail c = rayTail Φ.b Φ.s (Φ.h Φ.b)) := by
  have ic : InjOn c.run I := simple_chord hs
  have cr := N11_3Fin.run_cont c
  have L0 := G.pos
  obtain ⟨-, τ, β, -, hτ, hβ, -, -, -, e1, e2⟩ := any_pieces G c
  have hβI := mem_I hτ I1 hβ
  have vβ : c.run β ∈ Φ.V Φ.b := by have := M.hit; rwa [e1, (seg_ends cr hτ hβI).2] at this
  set F : ℝ → Sph := dir Φ.i Φ.b c.run with hF
  have dB : F = fun u => c.run (1 - u) := dir_B _ _
  have cF : ContinuousOn F I := dir_cont cr
  have iF : InjOn F I := dir_inj ic
  have F0 : F 0 = tip Φ.b := (dir_ends (i := Φ.i) (e := Φ.b) cr (seg_run c) hh).1
  have cs : c.trace ⊆ F '' I := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨1 - u, flip_mem hu, by rw [dB]; show c.run (1 - (1 - u)) = _; rw [sub_sub_cancel]⟩
  have sc : ∀ u ∈ I, F u ∈ c.trace := fun u hu => ⟨1 - u, flip_mem hu, by rw [dB]⟩
  set θ := 1 - β with hθd
  have hθ : θ ∈ I := flip_mem hβI
  have hω : 1 - τ ∈ I := flip_mem hτ
  have hle : θ ≤ 1 - τ := by rw [hθd]; linarith [hβ.1]
  have Fθ : F θ = c.run β := by rw [dB, hθd]; show c.run (1 - (1 - β)) = _; rw [sub_sub_cancel]
  have rv : (Φ.tail c).rev = seg F 0 θ := by
    have := seg_flip c.run 0 (1 - β)
    rw [sub_zero, sub_sub_cancel] at this
    rw [e2, seg_rev cr hβI I1, dB, hθd, this]
  have rt : Φ.tail c = (seg F 0 θ).rev := by rw [← rv, N14_1.rev_rev_curve]
  have ra : (Φ.arc c).rev = seg F θ (1 - τ) := by
    have := seg_flip c.run (1 - β) (1 - τ)
    rw [sub_sub_cancel, sub_sub_cancel] at this
    rw [e1, seg_rev cr hτ hβI, dB, hθd, this]
  obtain ⟨d, d1, d2, d3, d4⟩ := M.free₁ hb
  rw [ra] at d1 d2
  obtain ⟨ν, hν, rfl⟩ := (prefix_seg cF hθ hω hle).1 d1
  have far : F ν ∉ Φ.b.near (Φ.h Φ.b - 40 * Φ.L) := (rest_miss cF hθ hω hν).1 d2 ν ⟨le_rfl, hν.2⟩
  have hνI := mem_I hθ hω hν
  rcases states Φ.i Φ.b Φ.u with h | h | h
  · exact absurd h hb
  · have g1 := act_flat h
    rw [(V_flat g1).1] at vβ
    set a := Φ.b.outward (alongRay Φ.s) with ha
    have as : a.Simple := N11_4Rdn.simple_outward _ (ray_simple _)
    have tr : a.trace = closure Φ.s.physicalRay := (N11_4Rdn.trace_outward _ _).trans (ray_tr _)
    have ends := outward_ends (e := Φ.b) (ray_half Φ.s)
    have a0 : a.start = tip Φ.b := ends.1.trans (turn_zero _)
    have a1 : ∀ d, a.finish ∉ Φ.b.near d := fun d => by rw [show a.finish = _ from ends.2]; exact pole_far _ _
    obtain ⟨t, E, -⟩ := endAt_flat' (e := Φ.b) (h := Φ.h Φ.b) (r := Φ.h Φ.b - 40 * Φ.L) (σ := Φ.s) as a0 (a1 _) (by linarith)
      (inter_subset_left.trans tr.subset)
    have on : ∀ u ∈ Icc θ ν, F u ∈ a.trace := fun u hu => by
      rw [tr]; exact d3 h ((seg_mem cF hθ hνI hν.1).2 ⟨u, hu, rfl⟩)
    obtain ⟨θ', hθ', b1⟩ := on θ ⟨le_rfl, hν.1⟩
    obtain ⟨ν', hν', b2⟩ := on ν ⟨hν.1, le_rfl⟩
    have lv : a.run θ' ∈ extendedLevel Φ.b (Φ.h Φ.b) := by rw [b1, Fθ]; exact vβ
    have et : θ' = t := le_antisymm (not_lt.1 fun h => E.v_off θ' hθ' h lv) (not_lt.1 fun h => E.w_off θ' hθ' h lv)
    subst et
    have lt : θ' < ν' := not_le.1 fun h => far (b2 ▸ E.near ν' ⟨hν'.1, h⟩)
    have St : Stick Φ.b (Φ.h Φ.b - 40 * Φ.L) a c := by
      cases hi : Φ.i
      · have eb : Φ.b = .bottom := by unfold Strand.b; rw [hi]; rfl
        have h' : Φ.b.wallValue Φ.u = 0 := by unfold Flat at h; rw [hi] at h; exact h
        have hy' := hy hi
        have q1 := hS.2 hi (by rw [← eb]; exact h'.ge)
        have q2 := (hy'.2.2.1 Φ.b h'.le).1
        rw [← eb] at q1
        have yo : Φ.b.outward y = y := by rw [eb]; rfl
        rw [yo] at q2
        have y1 := outward_ends (e := Φ.b) hy'.2.1
        rw [yo] at y1
        refine stick_ray as hy'.1 ((y1.1.trans (turn_zero _)).trans a0.symm) ?_ q1
        rw [tr, ← flat_eq (e := Φ.b) (d := Φ.h Φ.b - 40 * Φ.L) (σ := Φ.s) (y1.1.trans (turn_zero _)) (by rw [y1.2]; exact pole_far _ _)
          (fun u hu hz => q2 ⟨⟨u, hu, rfl⟩, hz⟩) hy'.1]
        exact inter_subset_left
      · have eb : Φ.b = .top := by unfold Strand.b; rw [hi]; rfl
        have h' : Φ.b.wallValue Φ.u ≤ 0 := by unfold Flat at h; rw [hi] at h; exact h
        have q1 := hS.1 hi (by rw [← eb]; exact h')
        rw [ha]
        rwa [← eb] at q1
    have key := follow as cF iF (F0.trans a0.symm) cs St hθ'.1 lt hν'.2 E.near (fun u hu => by
      have q := N6_4Fin.arc_sub as (K := F '' Icc θ ν) (isPreconnected_Icc.image _ (cF.mono fun u hu => mem_I hθ hνI hu))
        (by rintro _ ⟨u, hu, rfl⟩; exact on u hu) hθ' hν' (by rw [b1]; exact ⟨θ, ⟨le_rfl, hν.1⟩, rfl⟩)
        (by rw [b2]; exact ⟨ν, ⟨hν.1, le_rfl⟩, rfl⟩) ⟨u, hu, rfl⟩
      obtain ⟨v, hv, e3⟩ := q
      rw [← e3]; exact sc v (mem_I hθ hνI hv)) hθ b1
    have ac := N11_3Fin.run_cont a
    refine ⟨⟨M, fun h' => absurd h' hb, fun _ => ?_, fun h' => absurd (act_twin h').1 g1⟩, fun _ => ?_⟩
    · rw [rt, key, N11_4Rdn.trace_rev', ← tr]
      rintro q hq
      obtain ⟨u, hu, rfl⟩ := (seg_mem ac I0 hθ' hθ'.1).1 hq
      exact ⟨u, mem_I I0 hθ' hu, rfl⟩
    · rw [rt, key]
      unfold rayTail
      have h1 := hit_up ac I0 I1 hθ' (level_closed Φ.b (Φ.h Φ.b)) (fun u hu _ h => E.w_off u hu h) E.at_w
      rw [← seg_run a] at h1
      exact congrArg Curve.rev h1.symm
  · have fy := hy h.1
    have eb : Φ.b = .bottom := by unfold Strand.b; rw [h.1]; rfl
    have yr := N11_3Fin.run_cont y
    obtain ⟨r, w, R, -, -⟩ := all_times G.first first_before (first_test fy)
    have E := (R Φ.b).at_
    rw [(V_twin h).1, (V_twin h).2.1] at E
    change EndAt _ _ (Zn Φ Φ.b) (dir true Φ.b y.run) _ _ at E
    have dy : dir true Φ.b y.run = y.run := by rw [eb]; exact dir_A true _
    have yo : Φ.b.outward y = y := by rw [eb]; rfl
    rw [dy] at E
    have q2 := read_cut (e := Φ.b) fy.1 yr (yo.trans (seg_run y)) E.memθ (G.V_closed _) E.at_v E.v_off
    have d5 := d4 h
    have af : y.after (seg y.run 0 (r Φ.b)) = seg y.run (r Φ.b) 1 := by
      have h := rest_up yr I0 I1 E.memθ
      rwa [← seg_run y] at h
    rw [q2, yo, af] at d5
    obtain ⟨ν', hν', e3⟩ := (prefix_seg yr E.memθ I1 E.memθ.2).1 d5
    have hν'I := mem_I E.memθ I1 hν'
    obtain ⟨b1, b2⟩ := seg_finish cF yr hθ hνI E.memθ hν'I e3
    have y1 := outward_ends (e := Φ.b) fy.2.1
    rw [yo] at y1
    have lt : r Φ.b < ν' := lt_of_le_of_ne hν'.1 fun h => far (by
      rw [b2, ← h]; exact E.near _ E.le)
    have q1 := hS.2 h.1 (by rw [← eb]; exact h.2.le)
    rw [← eb] at q1
    have key := follow fy.1 cF iF (F0.trans (y1.1.trans (turn_zero _)).symm) cs q1 E.memθ.1 lt hν'.2
      (fun u hu => E.near u ⟨hu.1, hu.2.trans E.le.2⟩) (fun u hu => by
        obtain ⟨v, hv, e4, -⟩ := seg_move yr cF E.memθ hν'I hθ hνI hν.1 e3.symm hu
        rw [e4]; exact sc v (mem_I hθ hνI hv)) hθ b1.symm
    exact ⟨⟨M, fun h' => absurd h' hb, fun h' => absurd (act_twin h).1 (act_flat h'), fun _ => by rw [rv, key, q2]⟩,
      fun h' => absurd (act_twin h).1 (act_flat h')⟩

end IGBlueprint.Lib.N11_4Sdy

end
