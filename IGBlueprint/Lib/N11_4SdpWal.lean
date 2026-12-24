import IGBlueprint.Lib.N11_4SdpDefs
import IGBlueprint.Lib.N11_4SdjRoot
import IGBlueprint.Lib.N9_4FinPkt
import IGBlueprint.Lib.N63_1FinJon
import IGBlueprint.Lib.N10_7Connector

/-!
# Node 11.4, the departure of a walk: the wall curve at an end without a box

There the walk repeats the curve `eta` on its side (the wall, or the first walk) up to the second gate. `wall_front`: the crossing and the
part before it are read from the record and the missing ends of the first walk. `walk_path`: a pass in a lane begins like the wall curve.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N11_4Sdp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sdj
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Strokes
open IGBlueprint.Lib.N11_4Rdj (wide)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {y c : Curve} {F G : ℝ → Sph} {θ ω : ℝ}

theorem ray_closure (s : Side) : (alongRay s).trace ⊆ closure s.physicalRay := N10_7.alongRay_trace_sub_closure_ray s

theorem geo_of {Dm : ℝ} (hv : ∀ e, (A e).valid Φ.p e Φ.L) (B₀ : Strand.Based Φ.p Φ.L A Φ.a Φ.J₀) (B₁ : Strand.Based Φ.p Φ.L A Φ.b Φ.J₁)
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

/-- The pieces of a curve which has its two times at the first end. -/
theorem pieces_at (H : Geo Φ) {Z : Set Sph} (hF : ContinuousOn F I) (E : EndAt (Φ.V Φ.a) (Φ.W Φ.a) Z F θ ω) {b : Curve} (hb : b = seg F 0 1) :
    Φ.path b = seg F 0 ω ∧ Φ.cross b = seg F θ ω ∧ Φ.out b = seg F 0 θ := by
  have h1 : Φ.path b = seg F 0 ω := by
    rw [hb]
    exact hit_up hF I0 I1 E.mem (H.W_closed Φ.a) (fun u hu _ h => E.w_off u hu h) E.at_w
  have h2 : (Φ.path b).rev.through (Φ.V Φ.a) = seg F ω θ := by
    rw [h1, seg_rev hF I0 E.mem]
    exact hit_down hF I0 E.mem E.le (H.V_closed Φ.a) (fun t ht h _ => E.v_off t ht h) E.at_v
  refine ⟨h1, ?_, ?_⟩
  · show ((Φ.path b).rev.through (Φ.V Φ.a)).rev = _
    rw [h2, seg_rev hF E.mem E.memθ]
  · show ((Φ.path b).rev.after ((Φ.path b).rev.through (Φ.V Φ.a))).rev = _
    rw [h2, h1, seg_rev hF I0 E.mem, rest_down hF I0 E.mem E.le, seg_rev hF E.memθ I0]

/-- The three clauses of a departure speak of the path only. -/
theorem dep_congr {c' : Curve} (h : Φ.path c = Φ.path c') (H : Φ.Dep y c') : Φ.Dep y c :=
  ⟨h ▸ H.hit, fun k => h ▸ H.boxed k, fun k => h ▸ H.flat k, fun k => h ▸ H.twin k⟩

theorem front_congr {c' : Curve} (h : Φ.path c = Φ.path c') : Φ.front c = Φ.front c' := by
  unfold Strand.front Strand.cross Strand.out
  rw [h]

/-- The curve on the side of the walk, drawn away from the first end. -/
def wallC (Φ : Strand A) (y : Curve) : Curve := Φ.a.outward (eta Φ.i Φ.s y)

/-- The crossing and the first part, read from what is seen. -/
def crossV (Φ : Strand A) (w : Curve × Curve) : Curve :=
  if Φ.i then Φ.cross (wallC Φ default) else (Φ.a.outward w.2).through (Φ.W Φ.a)
def outV (Φ : Strand A) (v : View) : Curve := if Φ.i then Φ.out (wallC Φ default) else v.2.2 Φ.a

theorem out_true (e : End) (y : Curve) : e.outward y = seg (dir true e y.run) 0 1 :=
  out_chord (i := true) (N11_3Fin.run_cont y) (seg_run y)

theorem gates_first (hb : ¬Boxed Φ.i Φ.a Φ.u) (hi : Φ.i = false) : (fst₁ Φ).V Φ.a = Φ.V Φ.a ∧ (fst₁ Φ).W Φ.a = Φ.W Φ.a ∧
    (Flat Φ.i Φ.a Φ.u → Flat (fst₁ Φ).i Φ.a (fst₁ Φ).u) := by
  rcases states Φ.i Φ.a Φ.u with h | h | h
  · exact absurd h hb
  · have h0 : Φ.a.wallValue Φ.u = 0 := by unfold Flat at h; rw [hi] at h; exact h
    have h' : Flat (fst₁ Φ).i Φ.a (fst₁ Φ).u := h0.le
    exact ⟨((V_flat (act_flat h')).1.trans (V_flat (act_flat h)).1.symm), ((V_flat (act_flat h')).2.trans (V_flat (act_flat h)).2.symm),
      fun _ => h'⟩
  · obtain ⟨h1, h2, -⟩ := V_twin h
    refine ⟨h1, h2, fun h3 => ?_⟩
    unfold Flat at h3; rw [hi] at h3
    exact absurd h.2 (by rw [show Φ.a.wallValue Φ.u = 0 from h3]; exact lt_irrefl _)

/-- **The wall curve at an end without a box**: its times, and its two pieces as they are seen. -/
theorem wall_front (H : Geo Φ) (hb : ¬Boxed Φ.i Φ.a Φ.u) (hy : Before Φ y) (x : Curve) :
    ∃ θ ω, EndAt (Φ.V Φ.a) (Φ.W Φ.a) (Zn Φ Φ.a) (dir true Φ.a (eta Φ.i Φ.s y).run) θ ω ∧
      Φ.front (wallC Φ y) = (crossV Φ (Φ.view x y).1, outV Φ (Φ.view x y)) ∧ Φ.Dep y (wallC Φ y) := by
  have L0 := H.pos
  -- from the times to the departure
  have fin : ∀ θ ω, EndAt (Φ.V Φ.a) (Φ.W Φ.a) (Zn Φ Φ.a) (dir true Φ.a (eta Φ.i Φ.s y).run) θ ω →
      (Flat Φ.i Φ.a Φ.u → ∀ u ∈ Icc 0 ω, dir true Φ.a (eta Φ.i Φ.s y).run u ∈ closure Φ.s.physicalRay) → Φ.Dep y (wallC Φ y) := by
    intro θ ω E hf
    have cF : ContinuousOn (dir true Φ.a (eta Φ.i Φ.s y).run) I := dir_cont (N11_3Fin.run_cont _)
    obtain ⟨p1, -, -⟩ := pieces_at H cF E (out_true _ _)
    refine ⟨?_, fun h => absurd h hb, fun h => ?_, fun h => ?_⟩
    · show (Φ.path (wallC Φ y)).finish ∈ _
      rw [show Φ.path (wallC Φ y) = _ from p1, (seg_ends cF I0 E.mem).2]; exact E.at_w
    · rw [show Φ.path (wallC Φ y) = _ from p1]
      intro q hq
      obtain ⟨u, hu, rfl⟩ := (seg_mem cF I0 E.mem E.mem.1).1 hq
      exact hf h u hu
    · unfold wallC eta; rw [h.1]; rfl
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · have hf : Flat Φ.i Φ.a Φ.u := (states Φ.i Φ.a Φ.u).resolve_left hb |>.resolve_right fun h => by rw [hi] at h; cases h.1
    have ha : Φ.a = .bottom := by show endA Φ.i = _; rw [hi]; rfl
    have he : eta Φ.i Φ.s y = alongRay Φ.s := by unfold eta; rw [hi]; rfl
    have cr := N11_3Fin.run_cont (alongRay Φ.s)
    have hS : InjOn (alongRay Φ.s).run I := N7_3Fin.alongRay_simple Φ.s
    obtain ⟨e0, e1⟩ := dir_ends (i := true) (e := Φ.a) cr (seg_run _) (N9_4Fin.ray_chord Φ.s)
    obtain ⟨t, E, f⟩ := endAt_flat (e := Φ.a) (h := Φ.h Φ.a) (r := Φ.h Φ.a - 40 * Φ.L) (σ := Φ.s) (dir_cont (i := true) (e := Φ.a) cr)
      (dir_inj hS) e0 (e1 _) (by linarith) (fun u hu hz => by
        have h1 : dir true Φ.a (alongRay Φ.s).run u ∈ (alongRay Φ.s).trace := by
          unfold dir; split_ifs
          · exact ⟨u, hu, rfl⟩
          · exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, rfl⟩
        exact ray_closure Φ.s h1)
    have E' : EndAt (Φ.V Φ.a) (Φ.W Φ.a) (Zn Φ Φ.a) (dir true Φ.a (eta Φ.i Φ.s y).run) t t := by
      rw [he, (V_flat (act_flat hf)).1, (V_flat (act_flat hf)).2]; exact E
    refine ⟨t, t, E', ?_, fin t t E' fun _ => by rw [he]; exact f⟩
    have hw : wallC Φ default = wallC Φ y := by unfold wallC eta; rw [hi]; rfl
    show (_, _) = (_, _)
    unfold crossV outV
    rw [hi, hw]; rfl
  · have h1 := first_test (hy hi)
    obtain ⟨g1, g2, g3⟩ := gates_first hb hi
    obtain ⟨t, w, T, K, lt⟩ := all_times H.first (Φ := fst₁ Φ) first_before h1
    have he : eta Φ.i Φ.s y = y := by unfold eta; rw [hi]; rfl
    have cr := N11_3Fin.run_cont y
    have sy : y.Simple := (hy hi).1
    have E : EndAt (Φ.V Φ.a) (Φ.W Φ.a) (Zn Φ Φ.a) (dir true Φ.a y.run) (t Φ.a) (w Φ.a) := by
      have := (T Φ.a).at_
      rw [g1, g2] at this
      exact this
    have E' : EndAt (Φ.V Φ.a) (Φ.W Φ.a) (Zn Φ Φ.a) (dir true Φ.a (eta Φ.i Φ.s y).run) (t Φ.a) (w Φ.a) := by rw [he]; exact E
    refine ⟨_, _, E', ?_, fin _ _ E' fun h => by rw [he]; exact (T Φ.a).flat (g3 h)⟩
    have cF : ContinuousOn (dir true Φ.a y.run) I := dir_cont cr
    obtain ⟨-, p2, p3⟩ := pieces_at H cF E (out_true Φ.a y)
    have hw : wallC Φ y = Φ.a.outward y := by unfold wallC; rw [he]
    obtain ⟨r1, r2⟩ := read_chord (Φ := fst₁ Φ) (g := Φ.C.wCut Φ.p Φ.L Φ.D Φ.s true) (fun e => rfl) H.first sy K
    have ha : Φ.a = .top := by show endA Φ.i = _; rw [hi]; rfl
    have s1 : (Φ.view x y).1.2 = seg (dir true .bottom y.run) (t .bottom) (1 - t .top) := by
      show (Φ.seen y).1 = _
      unfold Strand.seen; rw [hi]; exact r1
    have s2 : (Φ.view x y).2.2 Φ.a = seg (dir true Φ.a y.run) 0 (t Φ.a) := by
      show (Φ.seen y).2 Φ.a = _
      unfold Strand.seen; rw [hi]; exact r2 Φ.a
    have s3 : Φ.a.outward (Φ.view x y).1.2 = seg (dir true Φ.a y.run) (t Φ.a) (1 - t (oth Φ.a)) := by
      rw [s1, ha]
      show (seg _ _ _).rev = _
      rw [seg_rev (dir_cont cr) (K .bottom).memσ (show 1 - t .top ∈ I from (K .bottom).memβ)]
      have h2 := dir_oth true .bottom y.run
      show _ = seg (dir true (oth .bottom) y.run) (t .top) (1 - t .bottom)
      rw [← h2, seg_flip]
      norm_num
    have K' := K Φ.a
    show (Φ.cross _, Φ.out _) = _
    unfold crossV outV
    rw [hi, hw, p2, p3, s2]
    refine Prod.ext ?_ rfl
    show _ = (Φ.a.outward (Φ.view x y).1.2).through _
    rw [s3]
    refine (hit_up cF K'.memσ K'.memβ ⟨E.le.2, ?_⟩ (H.W_closed Φ.a) (fun u hu _ h => E.w_off u hu h) E.at_w).symm
    exact (lt Φ.a).le.trans (by linarith [(T (oth Φ.a)).at_.le.2])

/-- A path along the wall in a chart: the part up to a closed set `W` ends at the first point of `W`, if up to there the curve is in `Z`. -/
theorem line_hyp {s : Side} {φ : SphereMap} (cφ : ContinuousOn φ (closure half)) (iφ : InjOn φ (closure half)) {e : End} {d : ℝ} {V W : Set Sph}
    (cF : ContinuousOn F I) (E : EndAt V W (e.near d) F θ ω) (hF : (alongRay s).map φ = seg F 0 1) (hp : φ pole = e.turn pole) {P : ℝ → Prop}
    (h0 : ¬P 0) (hP : ∀ r : ℝ, 0 < r → φ (realPt (s.sign * r)) ∈ e.near d → ¬P r) :
    (∃ r : ℝ, 0 ≤ r ∧ φ (realPt (s.sign * r)) ∈ W) ∧
      ∀ r : ℝ, 0 ≤ r → P r → ∃ r' : ℝ, 0 ≤ r' ∧ r' ≤ r ∧ φ (realPt (s.sign * r')) ∈ W := by
  set G : ℝ → Sph := fun u => φ ((alongRay s).run u) with hG
  have cr := N11_3Fin.run_cont (alongRay s)
  have sub : MapsTo (alongRay s).run I (closure half) := fun u hu => (N9_4Fin.ray_chord s).2.2 ⟨u, hu, rfl⟩
  have cG : ContinuousOn G I := cφ.comp cr sub
  have e1 : seg F 0 1 = seg G 0 1 := by rw [← hF, seg_all]; rfl
  obtain ⟨ω', hω', h1, h2, -⟩ := seg_move cF cG I0 I1 I0 I1 zero_le_one e1 E.mem
  have ss : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign, Side.select]
  have inZ : ∀ u ∈ Icc 0 ω', G u ∈ e.near d := fun u hu => by
    have h3 : G u ∈ (seg G 0 ω').trace := (seg_mem cG I0 hω' hω'.1).2 ⟨u, hu, rfl⟩
    rw [← h2] at h3
    obtain ⟨v, hv, h4⟩ := (seg_mem cF I0 E.mem E.mem.1).1 h3
    rw [← h4]; exact E.near v hv
  obtain ⟨r, hr, h3⟩ : ∃ r : ℝ, 0 ≤ r ∧ (alongRay s).run ω' = realPt (s.sign * r) := by
    have h3 : (alongRay s).run ω' ∈ (alongRay s).trace := ⟨ω', hω', rfl⟩
    rw [N7_3Fin.alongRay_trace] at h3
    rcases h3 with h3 | ⟨x, hx, h3⟩
    · exact absurd (inZ ω' ⟨hω'.1, le_rfl⟩) (by show φ _ ∉ _; rw [h3, hp]; exact pole_far e d)
    · exact ⟨s.sign * x, hx, by rw [← mul_assoc, ss, one_mul, h3]⟩
  have hW : φ (realPt (s.sign * r)) ∈ W := by
    rw [← h3]; show G ω' ∈ W; rw [← h1]; exact E.at_w
  refine ⟨⟨r, hr, hW⟩, fun q hq hPq => ⟨r, hr, ?_, hW⟩⟩
  have hq0 : 0 < q := lt_of_le_of_ne hq fun h => h0 (h ▸ hPq)
  have hn : φ (realPt (s.sign * q)) ∉ e.near d := fun h => hP q hq0 h hPq
  obtain ⟨v, hv, h4⟩ : realPt (s.sign * q) ∈ (alongRay s).trace := by
    rw [N7_3Fin.alongRay_trace]
    exact Or.inr ⟨s.sign * q, by show 0 ≤ s.sign * (s.sign * q); rw [← mul_assoc, ss, one_mul]; exact hq, rfl⟩
  have hv' : ω' ≤ v := by
    by_contra hc
    exact hn (by have := inZ v ⟨hv.1, (not_le.1 hc).le⟩; rw [hG] at this; simpa only [h4] using this)
  have := N63_1Fin.ray_le hω' hv hv' h3 h4
  rwa [← mul_assoc, ← mul_assoc, ss, one_mul, one_mul] at this

end IGBlueprint.Lib.N11_4Sdp
