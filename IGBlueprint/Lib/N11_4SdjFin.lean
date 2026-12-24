import IGBlueprint.Lib.N11_4SdjLim
import IGBlueprint.Lib.N11_4GeoArcs

/-!
# Node 11.4: `JoinPart` for both walks

`shortStep`: the central arc of a shield label is found before the walk has gone for good to the other end.
`joinPart`: **`JoinPart` at `AdmUsedK` for both walks**, without further hypotheses.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Sdj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Rdj

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

local notation "I" => unitInterval

theorem not_two {e : End} {q : Sph} {r r' : ℝ} (h : 0 ≤ r + r') (h0 : q ∈ e.near r) (h1 : q ∈ (oth e).near r') : False := by
  cases e
  · exact N11_4Rdn.not_both h h0 h1
  · exact N11_4Rdn.not_both (by linarith) h1 h0

/-- Two simple chords from `e` which agree up to a time after which both are near the other end use the same labels. -/
theorem uses_change {A : ArcLabel} {e : End} {L : ℝ} (O : TubeOK (wide A) e L) {c c' : Curve} (hh : halfChord c) (hs : c.Simple)
    (hh' : halfChord c') (hs' : c'.Simple) {F G : ℝ → Sph} (hF : ContinuousOn F I) (iF : InjOn F I) (hG : ContinuousOn G I) (iG : InjOn G I)
    (eF : e.outward c = seg F 0 1) (eG : e.outward c' = seg G 0 1) {t : ℝ} (ht : t ∈ I) (hFG : ∀ u ∈ Icc 0 t, G u = F u)
    (h0 : F 0 ∈ e.near (-40 * L)) (h1 : G 1 = F 1)
    (farF : ∀ u ∈ Icc t 1, F u ∉ e.near (-40 * L)) (farG : ∀ u ∈ Icc t 1, G u ∉ e.near (-40 * L)) (hu : A.uses e false c) :
    A.uses e false c' := by
  have pre : seg G 0 t = seg F 0 t := N5_2.ofFun_congr fun x hx => hFG _ ⟨by nlinarith [hx.1, ht.1], by nlinarith [hx.2, ht.1]⟩
  have sev : SameEndVisits (e.near (-40 * L)) (seg F 0 1) (seg G 0 1) := by
    refine ⟨seg F 0 t, seg_prefix hF ht, pre ▸ seg_prefix hG ht, ?_, ?_⟩
    · rw [rest_up hF I0 I1 ht, disjoint_left]
      intro q hq
      obtain ⟨u, hu, rfl⟩ := (seg_mem hF ht I1 ht.2).1 hq
      exact farF u hu
    · rw [← pre, rest_up hG I0 I1 ht, disjoint_left]
      intro q hq
      obtain ⟨u, hu, rfl⟩ := (seg_mem hG ht I1 ht.2).1 hq
      exact farG u hu
  have om : OrderedMatch (e.near (-40 * L)) (seg F 0 1) (seg G 0 1) := by
    refine orderedMatch_of_sameEndVisits (N10_9Fin.isOpen_near _ _) (simple_seg' hF iF) (simple_seg' hG iG) ?_ ?_ sev
    · show (seg F 0 1).start ∈ _
      rw [(seg_ends hF I0 I1).1]; exact h0
    · show (seg F 0 1).finish = (seg G 0 1).finish
      rw [(seg_ends hF I0 I1).2, (seg_ends hG I0 I1).2, h1]
  have om' : OrderedMatch (e.near (-40 * L)) c c' := by
    rw [← outward_outward e c, ← outward_outward e c', eF, eG]
    cases e
    · exact om
    · exact orderedMatch_rev (simple_seg' hF iF) (simple_seg' hG iG) om
  exact (O.loc.2 _ _ hh hh' hs hs' om').1 hu

/-- `startIn` for a part of a path. -/
theorem startIn_iff {F : ℝ → Sph} (hF : ContinuousOn F I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) (K : Set Curve) (e : End) (n m : ℝ) :
    startIn K e n m (seg F a b) ↔ ∃ s ∈ Icc a b, seg F a s ∈ K ∧ F s ∉ e.near (-n) ∧ ∀ u ∈ Icc s b, F u ∉ e.near (-m) := by
  rw [N11_4Arr.seg_startIn hF ha hb]
  constructor
  · rintro ⟨r, hr, h1, h2, h3⟩
    refine ⟨_, ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩, h1, h2, fun u hu => ?_⟩
    obtain ⟨x, hx, e1, -⟩ := lin_mem' (show u ∈ Icc (a + (b - a) * r) b from hu)
    have e2 : u = a + (b - a) * (r + (1 - r) * x) := by rw [e1]; ring
    rw [e2]
    exact h3 _ ⟨by nlinarith [hx.1, hr.2], by nlinarith [hx.2, hr.2]⟩
  · rintro ⟨s, hs, h1, h2, h3⟩
    obtain ⟨r, hr, e1, -⟩ := lin_mem' hs
    rw [e1] at h1 h2 h3
    exact ⟨r, hr, h1, h2, fun x hx => h3 _ ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩⟩

/-- **`ShortStep` holds**, with the height `40 L`. -/
theorem shortStep : ShortStep := by
  intro J hJ s hw
  set A := J.A.edge J.h s with hA
  set e := J.e with he
  have O : TubeOK (wide A) e J.L := tubeOK_edge hJ hw
  have L0 : 0 < J.L := O.pos
  obtain ⟨Kc, Ks⟩ := hJ.central.edgeCompact J.h s hw
  have hK : IsClosed (J.edgeK J.h s) := (IGBlueprint.Lib.N11_4Ar.isCompact_of_compactCurves Kc).isClosed
  refine ⟨40 * J.L, fun c hu b hb far => ?_⟩
  obtain ⟨hh, hs, u0⟩ := hu
  set F := pth e 0 c.run with hFd
  have hF : ContinuousOn F I := pth_cont e 0 (N11_3Fin.run_cont c)
  have iF : InjOn F I := pth_inj e 0 hs
  have eF : e.outward c = seg F 0 1 := by rw [← outward_zoom, N11_4ProtectedStroke.zoom_nil]
  have fit : A.fits e 0 false c := by show A.uses e false (zoomEnd e 0 c); rw [N11_4ProtectedStroke.zoom_nil]; exact u0
  obtain ⟨θ, ω, B, n1⟩ := uses_times O hh fit
  have B : BoxAt A.B F θ ω := B
  have hB : A.B.valid := O.box
  have hθ : θ ∈ I := ⟨B.s_mem.1, B.s_mem.2.trans B.T_mem.2⟩
  have cen : ∀ {c' : Curve} {G : ℝ → Sph}, ContinuousOn G I → e.outward c' = seg G 0 1 → BoxAt A.B G θ ω → centralPart A e c' = seg G θ 1 :=
    fun hG eG B' => by
      unfold centralPart; rw [eG]
      exact (box_times hB hG B'.s_mem B'.T_mem B'.at_v B'.at_w B'.w_off B'.v_off).2.2.2
  set d := centralPart A e c with hd
  have ed : d = seg F θ 1 := cen hF eF B
  have cd := N11_3Fin.run_cont d
  obtain ⟨b', hb', e1, e2, e3⟩ := seg_move cd hF I0 I1 hθ I1 hθ.2 ((seg_run d).symm.trans ed) hb
  have hbI : b' ∈ I := mem_I hθ I1 hb'
  have far' : ∀ u ∈ Icc b' 1, F u ∈ (oth e).near (40 * J.L) := fun u hu => by
    obtain ⟨v, hv, e4, -⟩ := seg_move hF cd hbI I1 hb I1 hb.2 e3.symm hu
    rw [e4]; exact far v hv
  show startIn _ e _ _ (seg d.run 0 b)
  rw [e2]
  rcases hb'.2.eq_or_lt with h1 | h1
  · rw [h1, ← ed]
    exact hJ.central.edgeArc J.h s hw c ⟨hh, hs, u0⟩
  refine (startIn_iff hF hθ hbI hb'.1 _ _ _ _).2 ?_
  have away : ∀ {q : Sph}, q ∈ (oth e).near (40 * J.L) → q ∉ e.near (-40 * J.L) := fun h h' => not_two (by linarith) h' h
  have boxn : ∀ {q : Sph}, q ∈ A.B.area → q ∈ e.near (-40 * J.L) := fun h => N11_4Rdn.band_near L0 (O.area h)
  have vA : ∀ {q : Sph}, q ∈ A.B.v → q ∈ A.B.area := fun h => image_mono (fun _ h => h.1) h
  have wA : ∀ {q : Sph}, q ∈ A.B.w → q ∈ A.B.area := fun h => image_mono (fun _ h => h.1) h
  have hω : ω ≤ b' := not_lt.1 fun h => away (far' ω ⟨h.le, B.T_mem.2⟩) (boxn (wA B.at_w))
  have hnear : F 0 ∈ e.near (-40 * J.L) := N11_4Rdn.near_mono (by linarith) (n1 0 ⟨le_rfl, hθ.1⟩)
  have oF := outward_ends (e := e) hh
  rw [eF, (seg_ends hF I0 I1).1, (seg_ends hF I0 I1).2] at oF
  have trF : F '' I = c.trace := by
    rw [← trace_outward e, eF]; ext q
    exact ⟨fun ⟨u, hu, e4⟩ => (seg_mem hF I0 I1 zero_le_one).2 ⟨u, hu, e4⟩, fun h => (seg_mem hF I0 I1 zero_le_one).1 h⟩
  have ends : ∀ u ∈ Ioo (0 : ℝ) 1, F u ≠ pt 0 ∧ F u ≠ pole := fun u hu => by
    have a0 : F u ≠ F 0 := fun h => hu.1.ne' (iF ⟨hu.1.le, hu.2.le⟩ I0 h)
    have a1 : F u ≠ F 1 := fun h => hu.2.ne (iF ⟨hu.1.le, hu.2.le⟩ I1 h)
    rw [oF.1] at a0; rw [oF.2] at a1
    generalize e = f at a0 a1
    cases f
    · exact ⟨a0, a1⟩
    · exact ⟨fun h => a1 (h.trans N6_3.exchange_pole.symm), fun h => a0 (h.trans N17_2Ends.exchange_pt_zero.symm)⟩
  have hNN : e.near (-(15 * J.L)) ⊆ e.near (-(20 * J.L)) := N11_4Rdn.near_mono (by linarith)
  obtain ⟨s', hs', C⟩ := short_core (N := e.near (-(20 * J.L))) (N' := e.near (-(15 * J.L))) (W := (oth e).near (40 * J.L)) hK
    (fun c hc => (Ks c hc).1) (N10_9Fin.isOpen_near _ _) (N10_9Fin.isOpen_near _ _) hNN (N10_9Fin.isOpen_near _ _) hF iF hθ.1 ⟨hb'.1, h1⟩ far'
    (fun lo hi h0 hlt h2 => exists_zig hs hh hF iF trF ends h0 hlt h2)
    fun t₁ t₂ Γ ρ h2 h3 Z h hh' farG => by
      have hG : ContinuousOn (Γ h) I := Z.path ⟨hh'.1.le, hh'.2⟩
      have iG := Z.inj h hh'
      have t12 := Z.lt
      have t0 : 0 < t₁ := hbI.1.trans_lt h2
      have ht : t₁ ∈ I := ⟨t0.le, by linarith⟩
      have eq0 : ∀ u ∈ Icc 0 t₁, Γ h u = F u := fun u hu => Z.off h u fun h' => by linarith [h'.1, hu.2]
      have eq1 : Γ h 1 = F 1 := Z.off h 1 fun h' => by linarith [h'.2]
      set y := seg (Γ h) 0 1 with hy
      have ys : y.Simple := simple_seg' hG iG
      have yt : y.trace ⊆ closure half := by
        intro q hq
        obtain ⟨u, hu, rfl⟩ := (seg_mem hG I0 I1 zero_le_one).1 hq
        by_cases h4 : u ∈ Ioo t₁ t₂
        · exact subset_closure (Z.half h hh' u h4)
        · rw [Z.off h u h4]; exact hh.2.2 (trF ▸ ⟨u, hu, rfl⟩)
      have hyc : halfChord (e.outward y) := halfChord_outward ((seg_ends hG I0 I1).1.trans ((eq0 0 ⟨le_rfl, t0.le⟩).trans oF.1))
        ((seg_ends hG I0 I1).2.trans (eq1.trans oF.2)) yt
      have eG : e.outward (e.outward y) = seg (Γ h) 0 1 := outward_outward e y
      have uG : A.uses e false (e.outward y) := uses_change O hh hs hyc (simple_outward e ys) hF iF hG iG eF eG ht eq0 hnear eq1
        (fun u hu => away (far' u ⟨h2.le.trans hu.1, hu.2⟩)) (fun u hu => away (farG u hu)) u0
      have ωt : ω ≤ t₁ := hω.trans h2.le
      have BG : BoxAt A.B (Γ h) θ ω := by
        refine ⟨B.s_mem, B.T_mem, ?_, ?_, fun u hu h4 => ?_, fun u hu h4 => ?_⟩
        · rw [eq0 θ ⟨hθ.1, B.s_mem.2.trans ωt⟩]; exact B.at_v
        · rw [eq0 ω ⟨B.T_mem.1, ωt⟩]; exact B.at_w
        · rw [eq0 u ⟨hu.1, h4.le.trans ωt⟩]; exact B.w_off u hu h4
        · rcases le_total u t₁ with h5 | h5
          · rw [eq0 u ⟨hu.1, h5⟩]; exact B.v_off u hu h4
          · exact fun h6 => away (farG u ⟨h5, hu.2⟩) (boxn (vA h6))
      have st := hJ.central.edgeArc J.h s hw _ ⟨hyc, simple_outward e ys, uG⟩
      rw [show centralPart (J.A.edge J.h s) J.e (e.outward y) = seg (Γ h) θ 1 from cen hG eG BG] at st
      obtain ⟨s', h4, h5, h6, h7⟩ := (startIn_iff hG hθ I1 hθ.2 _ _ _ _).1 st
      exact ⟨s', h4, h5, h6, h7⟩
  exact ⟨s', hs', C.mem, C.off, fun u hu => C.late u ⟨hu.1, hu.2.trans hbI.2⟩⟩

/-- **`JoinPart` for both walks**: the test of the walk and its record, read in the four pieces. -/
theorem joinPart (i : Bool) (k : ℝ) (p : Profile) (hk : ordinary k) (hp : p.valid) (hw : p.one = none) :
    N11_4Sde.JoinPart N11_4Gek.AdmUsedK i k p := joinPart_short shortStep i k p hk hp hw

end IGBlueprint.Lib.N11_4Sdj

end
