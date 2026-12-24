import IGBlueprint.Lib.N11_4SrbBak
import IGBlueprint.Lib.N11_4SqmPth
import IGBlueprint.Lib.N11_4SdjFin

/-! # Node 11.4, the middle of a walk, `SiteStepA`: a bank at the first end

`label_bank`: the times of a bank which uses a label, with a compact family for its part after the last `v`; the coordinates are those of the shields, the label sits
by `t` higher. `cover`: a connected set which starts with an arc and leaves the window covers the arc as far as this stays in the window. `rayArc_*`: the wall. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Src

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Sdj (oth dir dir_cont dir_inj out_chord dir_ends mem_I meets' zcont zoom_outward startIn_iff level_closed)
open IGBlueprint.Lib.N12_2Fin (tip tip_near near_iff level_iff level_near ray_unique)
open IGBlueprint.Lib.N11_4Srb (use_times from_key moved_eq not_level)
open IGBlueprint.Lib.N11_4Sqg (rayArc)

local notation "I" => unitInterval

variable {A : ArcLabel} {e : End} {c : Curve} {F : ℝ → Sph} {d t L n : ℝ} {m : Bool} {K : Set Curve}

/-- The clauses of a bank in the coordinates of the shields: `G` runs away from the end; `a` is its part from the last `v`, at the time `σ`, up to the level `-20L`,
which it meets first at the time `x`. -/
structure Bank (e : End) (L : ℝ) (G : ℝ → Sph) (a : Curve) (σ x : ℝ) : Prop where
  lo : σ ∈ Icc 0 x
  lt : σ < x
  hi : x ∈ I
  eq : a = seg G σ x
  lev : G x ∈ extendedLevel e (-(20 * L))
  first : ∀ u ∈ Icc 0 x, G u ∈ e.near (-(21 * L))
  late : ∀ u ∈ Icc x 1, G u ∉ e.near (-(6 * L))

theorem label_bank (v : A.valid e L n m) (hL : 0 < L) (hs : c.Simple) (hh : halfChord c) (hu : A.fits e (d + t) false c)
    (hK : ∀ y ∈ K, Staged e L y) (hst : startIn K e (20 * L) (15 * L) (centralPart A e (zoomEnd e (d + t) c))) (ht : t ∈ Icc (-L) 0) :
    ∃ σ x T, x ≤ T ∧ T ∈ I ∧ seg (fun u => zm e (d + t) (dir true e c.run u)) σ T ∈ K ∧
      Bank e L (fun u => zm e d (dir true e c.run u)) (zoomEnd e (-t) (A.B.fromV (zoomEnd e t ((e.outward (zoomEnd e d c)).through (extendedLevel e (-(20 * L))))))) σ x ∧
      (A.B.toV (e.outward (zoomEnd e (d + t) c))).trace = (fun u => zm e (d + t) (dir true e c.run u)) '' Icc 0 σ := by
  have cr := N11_3Fin.run_cont c
  have cF : ContinuousOn (dir true e c.run) I := dir_cont cr
  set F := dir true e c.run with hF
  have F0 : F 0 = tip e := (dir_ends (i := true) cr (seg_run c) hh).1
  obtain ⟨σ, T₁, h1, h2, h3, h4, h5, h6, h7⟩ := use_times v hL hs hh hu
  have hσ : σ ∈ I := mem_I I0 h2 h1
  have ct := zcont e (d + t) cF
  have cd := zcont e d cF
  have ez : e.outward (zoomEnd e (d + t) c) = seg (fun u => zm e (d + t) (F u)) 0 1 := N11_4Sdj.out_zoom cF (N11_4Srb.out_run e c)
  obtain ⟨-, b2, -, b4⟩ := box_times v.1 ct h1 h2 h3 h4 h5 h6
  have es : centralPart A e (zoomEnd e (d + t) c) = seg (fun u => zm e (d + t) (F u)) σ 1 := by
    unfold centralPart; rw [ez]; exact b4
  rw [es, startIn_iff ct hσ I1 hσ.2] at hst
  obtain ⟨T, hT, k1, k2, k3⟩ := hst
  have TI : T ∈ I := mem_I hσ I1 hT
  have zn : ∀ (q : Sph) (h r : ℝ), zm e h q ∈ e.near r ↔ q ∈ e.near (h + r) := fun q h r => zoom_mem_near e h r q
  have k2' : zm e d (F T) ∉ e.near (-(20 * L)) := fun k => k2 ((zn _ _ _).2 (N10_9Fin.near_mono (by linarith [ht.2]) ((zn _ _ _).1 k)))
  have key := from_key (e := e) (d := d) (t := t) v.1 cF F0 h1 h2 h3 h4 h5 h6 (ℓ := -(20 * L)) (fun u hu =>
    (zn _ _ _).2 (N10_9Fin.near_mono (by linarith [ht.1]) ((zn _ _ _).1 (h7 u hu)))) hT k2'
  rw [← show e.outward c = seg F 0 1 from N11_4Srb.out_run e c, ← zoom_outward] at key
  -- the first visit of the level
  obtain ⟨x', hx', a1, a2, a3⟩ := seg_through cd hσ TI (level_closed e (-(20 * L)))
  set x := σ + (T - σ) * x' with hx
  have xm : x ∈ Icc σ T := ⟨by nlinarith [hx'.1, hT.1], by nlinarith [hx'.2, hT.1]⟩
  have xI : x ∈ I := mem_I hσ TI xm
  have before : ∀ u ∈ Icc 0 T₁, zm e d (F u) ∈ e.near (-(20 * L)) := fun u hu =>
    (zn _ _ _).2 (N10_9Fin.near_mono (by linarith [ht.1]) ((zn _ _ _).1 (h7 u hu)))
  have d0 : zm e d (F 0) = tip e := by
    rw [F0]; exact N11_4Ssa.zm_tip e e d
  have off : ∀ u ∈ Ico 0 x, zm e d (F u) ∉ extendedLevel e (-(20 * L)) := fun u hu => by
    rcases le_total u σ with h | h
    · exact not_level (before u ⟨hu.1, h.trans h1.2⟩)
    · obtain ⟨r, hr, e1, e2⟩ := lin_mem' (show u ∈ Icc σ T from ⟨h, hu.2.le.trans xm.2⟩)
      rw [e1]
      refine a1 r hr ?_
      by_contra k
      have : x ≤ u := by rw [e1, hx]; nlinarith [hT.1, not_lt.1 k]
      exact absurd hu.2 (not_lt.2 this)
  have lev : zm e d (F x) ∈ extendedLevel e (-(20 * L)) := by
    rcases hx'.2.lt_or_eq with h | h
    · exact a2 h
    · have xT : x = T := by rw [hx, h]; ring
      obtain ⟨w, hw, h8⟩ := meets' cd d0 TI k2'
      rcases hw.2.lt_or_eq with h9 | h9
      · exact absurd h8 (off w ⟨hw.1, xT ▸ h9⟩)
      · rw [xT, ← h9]; exact h8
  have near : ∀ u ∈ Ico 0 x, zm e d (F u) ∈ e.near (-(20 * L)) := fun u hu => by
    by_contra k
    obtain ⟨w, hw, h8⟩ := meets' cd d0 (mem_I I0 xI ⟨hu.1, hu.2.le⟩) k
    exact off w ⟨hw.1, hw.2.trans_lt hu.2⟩ h8
  refine ⟨σ, x, T, xm.2, TI, k1, ⟨⟨hσ.1, xm.1⟩, lt_of_le_of_ne xm.1 fun k => not_level (before σ ⟨hσ.1, h1.2⟩) (k ▸ lev), xI, ?_, lev, fun u hu => ?_, fun u hu => ?_⟩, ?_⟩
  · rw [key, zoom_seg e d cF hσ TI]; exact a3
  · rcases hu.2.lt_or_eq with h | h
    · exact N10_9Fin.near_mono (by linarith) (near u ⟨hu.1, h⟩)
    · rw [h]; exact level_near (by linarith) lev
  · intro k
    have k := (zn _ _ _).1 k
    have uI : u ∈ I := mem_I xI I1 hu
    rcases le_total u T with h | h
    · refine N11_4Rfl.staged_seg ct hσ TI hT.1 (hK _ k1) x xm u ⟨xm.1.trans hu.1, h⟩ hu.1 (fun k' => ?_) ((zn _ _ _).2 (N10_9Fin.near_mono (by linarith [ht.2]) k))
      exact not_level (N10_9Fin.near_mono (show -(20 * L) ≤ -(20 * L) from le_rfl) ((zn _ _ _).2 (N10_9Fin.near_mono (by linarith [ht.1]) ((zn _ _ _).1 k')))) lev
    · exact k3 u ⟨h, uI.2⟩ ((zn _ _ _).2 (N10_9Fin.near_mono (by linarith [ht.2]) k))
  · rw [ez, b2, seg_trace ct I0 hσ, uIcc_of_le hσ.1]

/-! ### Covering an arc -/

/-- **A connected set which starts with the path `F` and leaves the open window `W`, in which it lies on `F`, contains `F` as long as this stays in `W`.** -/
theorem cover (cF : ContinuousOn F I) (iF : InjOn F I) {P W : Set Sph} (hP : IsPreconnected P) (oW : IsOpen W) (h0 : F 0 ∈ P)
    {q : Sph} (hq : q ∈ P) (hq' : q ∉ W) (sub : P ∩ W ⊆ F '' I) {u : ℝ} (hu : u ∈ I) (hW : ∀ v ∈ Icc 0 u, F v ∈ W) : F u ∈ P := by
  by_contra hn
  -- the part of the arc from the time `u` on is closed, and `P` lies on the arc before `u` or off the arc up to `u`
  have k1 : IsClosed (F '' Icc u 1) := (isCompact_Icc.image_of_continuousOn (cF.mono (Icc_subset_Icc_left hu.1))).isClosed
  have k2 : IsClosed (F '' Icc 0 u) := (isCompact_Icc.image_of_continuousOn (cF.mono (Icc_subset_Icc_right hu.2))).isClosed
  have hU : IsOpen (W ∩ (F '' Icc u 1)ᶜ) := oW.inter k1.isOpen_compl
  have hV : IsOpen (F '' Icc 0 u)ᶜ := k2.isOpen_compl
  have cov : P ⊆ (W ∩ (F '' Icc u 1)ᶜ) ∪ (F '' Icc 0 u)ᶜ := fun p hp => by
    by_cases h : p ∈ F '' Icc 0 u
    · obtain ⟨v, hv, rfl⟩ := h
      refine Or.inl ⟨hW v hv, ?_⟩
      rintro ⟨w, hw, e'⟩
      have : w = v := iF ⟨hu.1.trans hw.1, hw.2⟩ ⟨hv.1, hv.2.trans hu.2⟩ e'
      have : v = u := le_antisymm hv.2 (this ▸ hw.1)
      exact hn (this ▸ hp)
    · exact Or.inr h
  obtain ⟨p, hp, ⟨hp1, hp2⟩, hp3⟩ := hP _ _ hU hV cov ⟨_, h0, hW 0 ⟨le_rfl, hu.1⟩, by
      rintro ⟨w, hw, e'⟩
      have h1 : w = 0 := iF ⟨hu.1.trans hw.1, hw.2⟩ I0 e'
      have : u = 0 := le_antisymm (h1 ▸ hw.1) hu.1
      exact hn (this ▸ h0)⟩ ⟨q, hq, fun ⟨v, hv, e'⟩ => hq' (e' ▸ hW v hv)⟩
  obtain ⟨v, hv, rfl⟩ := sub ⟨hp, hp1⟩
  rcases le_total v u with h | h
  · exact hp3 ⟨v, ⟨hv.1, h⟩, rfl⟩
  · exact hp2 ⟨v, ⟨h, hv.2⟩, rfl⟩

/-! ### The wall -/

theorem ray_out (e : End) (s : Side) : (e.outward (alongRay s)).trace = closure s.physicalRay := by rw [N12_2Fin.out_trace, N11_4Sdy.ray_tr]

theorem ray_start (e : End) (s : Side) : (e.outward (alongRay s)).start = tip e := N12_2Fin.out_start (N9_4Fin.ray_chord s)

theorem ray_fin (e : End) (s : Side) : (e.outward (alongRay s)).finish = tip (oth e) := N12_2Fin.out_finish (N9_4Fin.ray_chord s)

theorem near_or (e : End) (r : ℝ) (p : Sph) : p ∈ e.near r ∨ p ∈ extendedLevel e r ∨ p ∈ (oth e).near (-r) := by
  by_cases h0 : p = tip e
  · exact Or.inl (h0 ▸ tip_near _ _)
  by_cases h1 : p = tip (oth e)
  · exact Or.inr (Or.inr (h1 ▸ tip_near _ _))
  have h2 : p ≠ pt 0 ∧ p ≠ pole := by
    cases e
    · exact ⟨h0, h1⟩
    · exact ⟨h1, h0⟩
  have h3 : (oth e).sign = -e.sign := by cases e <;> simp [oth, End.sign]
  rcases lt_trichotomy r (e.sign * level p) with h | h | h
  · exact Or.inl (near_iff.2 (Or.inr ⟨h2.1, h2.2, h⟩))
  · exact Or.inr (Or.inl (level_iff.2 ⟨h2.1, h2.2, h.symm⟩))
  · exact Or.inr (Or.inr (near_iff.2 (Or.inr ⟨h2.1, h2.2, by rw [h3]; linarith⟩)))

theorem ray_dir (e : End) (s : Side) : ContinuousOn (dir true e (alongRay s).run) I ∧ InjOn (dir true e (alongRay s).run) I ∧
    dir true e (alongRay s).run 0 = tip e ∧ dir true e (alongRay s).run 1 = tip (oth e) ∧ dir true e (alongRay s).run '' I = closure s.physicalRay := by
  have cr := N11_3Fin.run_cont (alongRay s)
  have cF := dir_cont (i := true) (e := e) cr
  have h := N11_4Srb.out_run e (alongRay s)
  refine ⟨cF, dir_inj (N7_3Fin.alongRay_simple s), ?_, ?_, ?_⟩
  · rw [← ray_start e s, h]; exact (seg_ends cF I0 I1).1.symm
  · rw [← ray_fin e s, h]; exact (seg_ends cF I0 I1).2.symm
  · rw [← ray_out e s, h, seg_trace cF I0 I1, uIcc_of_le zero_le_one]

/-- On the wall the levels fall. -/
theorem ray_mono (e : End) (s : Side) {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (h : u ≤ v) {r : ℝ} (hn : dir true e (alongRay s).run v ∈ e.near r) :
    dir true e (alongRay s).run u ∈ e.near r := by
  obtain ⟨cF, iF, F0, F1, tr⟩ := ray_dir e s
  set F := dir true e (alongRay s).run
  by_contra k
  have on : ∀ w ∈ I, F w ∈ closure s.physicalRay := fun w hw => tr ▸ mem_image_of_mem F hw
  obtain ⟨w, hw, h1⟩ := meets' cF F0 hu k
  have : ∃ w' ∈ Icc v 1, F w' ∈ extendedLevel e r := by
    by_contra hno
    push Not at hno
    have hp : IsPreconnected (F '' Icc v 1) := isPreconnected_Icc.image _ (cF.mono (Icc_subset_Icc_left hv.1))
    obtain ⟨p, -, hp1, hp2⟩ := hp _ _ (N10_9Fin.isOpen_near e r) (N10_9Fin.isOpen_near (oth e) (-r)) (by
      rintro _ ⟨w', hw', rfl⟩
      rcases near_or e r (F w') with h2 | h2 | h2
      exacts [Or.inl h2, absurd h2 (hno w' hw'), Or.inr h2]) ⟨_, ⟨v, ⟨le_rfl, hv.2⟩, rfl⟩, hn⟩
      ⟨_, ⟨1, ⟨hv.2, le_rfl⟩, rfl⟩, by rw [F1]; exact tip_near _ _⟩
    exact N11_4Sdc.near_off (e := e) (r := r) (r' := -r) (by rw [neg_neg]) p hp1 hp2
  obtain ⟨w', hw', h2⟩ := this
  have wI : w ∈ I := ⟨hw.1, hw.2.trans hu.2⟩
  have wI' : w' ∈ I := ⟨hv.1.trans hw'.1, hw'.2⟩
  have e1 : w = w' := iF wI wI' (ray_unique (on w wI) (on w' wI') h1 h2)
  have e2 : w = v := le_antisymm (hw.2.trans h) (e1 ▸ hw'.1)
  exact not_level hn (e2 ▸ h1)

/-- **The arc of the wall.** -/
theorem ray_bank {J : Junction} (hL : 0 < J.L) (s : Side) : ∃ x, Bank J.e J.L (dir true J.e (alongRay s).run) (rayArc J s) 0 x := by
  obtain ⟨cF, iF, F0, F1, tr⟩ := ray_dir J.e s
  have h := N11_4Srb.out_run J.e (alongRay s)
  set F := dir true J.e (alongRay s).run
  have cl := level_closed J.e (-(20 * J.L))
  obtain ⟨x, hx, a1, a2, a3⟩ := seg_through cF I0 I1 cl
  simp only [sub_zero, one_mul, zero_add] at a1 a2 a3
  have nf : ∀ r, F 1 ∉ J.e.near r := fun r => by
    rw [F1]
    have := N11_4Ssa.tip_far (oth J.e) r
    rwa [N11_4Sdj.oth_oth] at this
  have lev : F x ∈ extendedLevel J.e (-(20 * J.L)) := by
    rcases hx.2.lt_or_eq with k | k
    · exact a2 k
    · obtain ⟨w, hw, h8⟩ := meets' cF F0 I1 (nf (-(20 * J.L)))
      rcases hw.2.lt_or_eq with h9 | h9
      · exact absurd h8 (a1 w hw (by rw [k]; exact h9))
      · rw [k, ← h9]; exact h8
  have x0 : 0 < x := hx.1.lt_of_ne fun k => not_level (F0 ▸ tip_near _ _) (k ▸ lev)
  refine ⟨x, ⟨le_rfl, hx.1⟩, x0, hx, ?_, lev, fun u hu => ?_, fun u hu k => ?_⟩
  · unfold N11_4Sqg.rayArc; rw [h]; exact a3
  · exact ray_mono J.e s ⟨hu.1, hu.2.trans hx.2⟩ hx hu.2 (level_near (by linarith) lev)
  · exact not_level (N10_9Fin.near_mono (by linarith) (ray_mono J.e s hx ⟨hx.1.trans hu.1, hu.2⟩ hu.1 k)) lev

end IGBlueprint.Lib.N11_4Src
