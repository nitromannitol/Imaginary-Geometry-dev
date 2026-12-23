import IGBlueprint.Lib.N11_4SdjSeg
import IGBlueprint.Lib.N12_2FinIni

/-!
# Node 11.4, `JoinPart` of the walks: the two times at one end

`EndAt V W Z F θ ω`: the path `F`, drawn away from an end, leaves the gate `V` for the last time at `θ`, comes to the gate `W` for
the first time at `ω ≥ θ`, and is in the neighbourhood `Z` until then. `endAt_box`: a walk which fits a label. `endAt_flat`: a walk
along the wall. `EndAt.move`: a walk with the same visits as one which has these times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Sdj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Rdj
open IGBlueprint.Lib.N12_2Fin (on_wall level_iff ray_unique meets level_near)

local notation "I" => unitInterval

structure EndAt (V W Z : Set Sph) (F : ℝ → Sph) (θ ω : ℝ) : Prop where
  le : θ ∈ Icc 0 ω
  mem : ω ∈ I
  at_v : F θ ∈ V
  at_w : F ω ∈ W
  w_off : ∀ u ∈ I, u < ω → F u ∉ W
  v_off : ∀ u ∈ I, θ < u → F u ∉ V
  near : ∀ u ∈ Icc 0 ω, F u ∈ Z

variable {V W Z : Set Sph} {F G : ℝ → Sph} {θ ω u v : ℝ}

theorem EndAt.memθ (h : EndAt V W Z F θ ω) : θ ∈ I := ⟨h.le.1, h.le.2.trans h.mem.2⟩

/-- **A path with the same beginning has the same times.** -/
theorem EndAt.move (h : EndAt V W Z F θ ω) (hF : ContinuousOn F I) (hG : ContinuousOn G I) (iG : InjOn G I) (hu : u ∈ I) (hv : v ∈ I)
    (e : seg F 0 u = seg G 0 v) (hω : ω ≤ u) (off : ∀ t ∈ I, v < t → G t ∉ V) :
    ∃ θ' ω', EndAt V W Z G θ' ω' ∧ ω' ≤ v ∧ seg F 0 θ = seg G 0 θ' ∧ seg F 0 ω = seg G 0 ω' ∧ seg F θ ω = seg G θ' ω' ∧
      seg F ω u = seg G ω' v := by
  obtain ⟨ω', hω', e1, e2, e3⟩ := seg_move hF hG I0 hu I0 hv hv.1 e ⟨h.mem.1, hω⟩
  have mω : ω' ∈ I := mem_I I0 hv hω'
  obtain ⟨θ', hθ', e4, e5, e6⟩ := seg_move hF hG I0 h.mem I0 mω mω.1 e2 h.le
  have mθ : θ' ∈ I := mem_I I0 mω hθ'
  refine ⟨θ', ω', ⟨hθ', mω, e4 ▸ h.at_v, e1 ▸ h.at_w, fun t ht hlt hw => ?_, fun t ht hlt hv' => ?_, fun t ht => ?_⟩, hω'.2, e5, e2, e6, e3⟩
  · obtain ⟨t', ht', e7, -⟩ := seg_move hG hF I0 mω I0 h.mem h.mem.1 e2.symm ⟨ht.1, hlt.le⟩
    have h1 : t' = ω := le_antisymm ht'.2 (not_lt.1 fun h2 => h.w_off t' (mem_I I0 h.mem ht') h2 (e7 ▸ hw))
    exact hlt.ne (iG ht mω (by rw [e7, h1, e1]))
  · rcases le_or_gt t v with h1 | h1
    · have e8 : seg F θ u = seg G θ' v := seg_glue hF hG h.memθ hu ⟨h.le.2, hω⟩ mθ hv ⟨hθ'.2, hω'.2⟩ e6 e3
      obtain ⟨t', ht', e7, -⟩ := seg_move hG hF mθ hv h.memθ hu (h.le.2.trans hω) e8.symm ⟨hlt.le, h1⟩
      have h2 : t' = θ := le_antisymm (not_lt.1 fun h2 => h.v_off t' (mem_I h.memθ hu ht') h2 (e7 ▸ hv')) ht'.1
      exact hlt.ne (iG mθ ht (by rw [e7, h2, e4]))
    · exact off t ht h1 hv'
  · obtain ⟨t', ht', e7, -⟩ := seg_move hG hF I0 mω I0 h.mem h.mem.1 e2.symm ht
    rw [e7]; exact h.near t' ht'

/-! ### Along the wall -/

/-- The clause on the wall: before `t` the path runs along the wall, after `t` it is away. -/
theorem endAt_flat' {e : End} {h r : ℝ} {σ : Side} {a : Curve} (ha : a.Simple) (h0 : a.start = N12_2Fin.tip e) (hf : a.finish ∉ e.near h)
    (hr : r < h) (hw : a.trace ∩ e.near r ⊆ closure σ.physicalRay) :
    ∃ t, EndAt (extendedLevel e h) (extendedLevel e h) (e.near r) a.run t t ∧ ∀ u ∈ Icc 0 t, a.run u ∈ closure σ.physicalRay := by
  have sub : e.near h ⊆ e.near r := near_mono hr.le
  obtain ⟨t, ht, -, h1, h2, h3⟩ := on_wall ha h0 hf ((inter_subset_inter_right _ sub).trans hw)
  have nl : ∀ q, q ∈ e.near h → q ∉ extendedLevel e h := fun q hq hl => by
    obtain ⟨b1, b2, b3⟩ := level_iff.1 hl
    have h4 : (e.near h) = {z | if e = .bottom then low (-h) z else high h z} := N12_2Fin.near_eq e h
    rw [h4] at hq
    cases e
    · rcases hq with hq | ⟨-, hq⟩
      · exact b1 hq
      · simp only [End.sign] at b3; linarith
    · rcases hq with hq | ⟨-, hq⟩
      · exact b2 hq
      · simp only [End.sign] at b3; linarith
  have atl : a.run t ∈ extendedLevel e h := by
    obtain ⟨v, hv, h4⟩ := meets h0 ht (h3 t ⟨le_rfl, ht.2⟩)
    rcases hv.2.lt_or_eq with h5 | h5
    · exact absurd h4 (nl _ (h1 v ⟨hv.1, h5⟩))
    · rw [← h5]; exact h4
  refine ⟨t, ⟨⟨ht.1, le_rfl⟩, ht, atl, atl, fun u hu hlt => nl _ (h1 u ⟨hu.1, hlt⟩), fun u hu hlt hl => ?_, fun u hu => ?_⟩, h2⟩
  · have h4 : a.run u ∈ closure σ.physicalRay := hw ⟨⟨u, hu, rfl⟩, level_near hr hl⟩
    exact hlt.ne (ha ht hu (ray_unique (h2 t ⟨ht.1, le_rfl⟩) h4 atl hl))
  · rcases hu.2.lt_or_eq with h4 | h4
    · exact sub (h1 u ⟨hu.1, h4⟩)
    · rw [h4]; exact level_near hr atl

theorem seg_injOn (hF : ContinuousOn F I) (iF : InjOn F I) : InjOn (seg F 0 1).run I := simple_seg' hF iF

theorem endAt_flat {e : End} {h r : ℝ} {σ : Side} (hF : ContinuousOn F I) (iF : InjOn F I) (h0 : F 0 = N12_2Fin.tip e)
    (hf : F 1 ∉ e.near h) (hr : r < h) (hw : ∀ u ∈ I, F u ∈ e.near r → F u ∈ closure σ.physicalRay) :
    ∃ t, EndAt (extendedLevel e h) (extendedLevel e h) (e.near r) F t t ∧ ∀ u ∈ Icc 0 t, F u ∈ closure σ.physicalRay := by
  have hE := seg_ends hF I0 I1
  obtain ⟨t, h1, h2⟩ := endAt_flat' (e := e) (h := h) (r := r) (σ := σ) (a := seg F 0 1) (simple_seg' hF iF) (hE.1.trans h0)
    (by rw [hE.2]; exact hf) hr (by
      rintro q ⟨hq, hn⟩
      obtain ⟨u, hu, rfl⟩ := (seg_mem hF I0 I1 zero_le_one).1 hq
      exact hw u hu hn)
  have hc := N11_3Fin.run_cont (seg F 0 1)
  obtain ⟨θ', ω', h3, -, -, e1, e2, -⟩ := h1.move hc hF iF I1 I1 (seg_run (seg F 0 1)).symm h1.mem.2
    fun u hu h => absurd h (not_lt.2 hu.2)
  have hθ : θ' = ω' := by
    refine le_antisymm h3.le.2 (not_lt.1 fun h4 => h3.v_off ω' h3.mem h4 h3.at_w)
  subst hθ
  refine ⟨θ', h3, fun u hu => ?_⟩
  obtain ⟨u', hu', e3, -⟩ := seg_move hF hc I0 h3.mem I0 h1.mem h1.mem.1 e1.symm hu
  rw [e3]; exact h2 u' hu'

/-! ### Across a box -/

/-- The second gate of a box. -/
def gateW (A : ArcLabel) (e : End) (h : ℝ) : Set Sph := dilation (Real.exp (e.sign * h)) '' A.B.w

theorem mem_gateW {A : ArcLabel} {e : End} {h : ℝ} {q : Sph} : q ∈ gateW A e h ↔ zm e h q ∈ A.B.w := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [zm_dil]; exact hr
  · intro hq
    exact ⟨_, hq, zm_inj e h (zm_dil e h _)⟩

theorem gateW_closed {A : ArcLabel} (hE : A.B.valid) (e : End) (h : ℝ) : IsClosed (gateW A e h) :=
  ((w_closed hE).isCompact.image (N17_2Rev.continuous_dilation (Real.exp_pos _))).isClosed

theorem zcont (e : End) (h : ℝ) (hF : ContinuousOn F I) : ContinuousOn (fun u => zm e h (F u)) I := (zm_cont _ _).comp_continuousOn hF
theorem zinj (e : End) (h : ℝ) (iF : InjOn F I) : InjOn (fun u => zm e h (F u)) I := fun _ hu _ hv e1 => iF hu hv (zm_inj e h e1)

theorem zoom_rev (e : End) (h : ℝ) (c : Curve) : zoomEnd e h c.rev = (zoomEnd e h c).rev := by
  have hc := N11_3Fin.run_cont c
  have e1 : zoomEnd e h c = seg (fun u => zm e h (c.run u)) 0 1 := Times.zoom_run e h c
  rw [e1, seg_rev (zcont e h hc) I0 I1, show c.rev = seg c.run 1 0 from rfl]
  exact zoom_seg e h hc I1 I0

theorem zoom_outward (e : End) (h : ℝ) (c : Curve) : e.outward (zoomEnd e h c) = zoomEnd e h (e.outward c) := by
  cases e
  · rfl
  · exact (zoom_rev .top h c).symm

/-- The outward path in the coordinates of the label. -/
theorem out_zoom {e : End} {h : ℝ} {c : Curve} (hF : ContinuousOn F I) (hc : e.outward c = seg F 0 1) :
    e.outward (zoomEnd e h c) = seg (fun u => zm e h (F u)) 0 1 := by
  rw [zoom_outward, hc]; exact zoom_seg e h hF I0 I1

theorem half_zoom {e : End} {h : ℝ} {c : Curve} (hh : halfChord c) (hF : ContinuousOn F I) (hc : e.outward c = seg F 0 1) :
    ∀ u ∈ I, zm e h (F u) ∈ closure half := by
  intro u hu
  have hz : halfChord (zoomEnd e h c) := N6_5.halfChord_map_dilation hh (Real.exp_pos _)
  refine hz.2.2 ?_
  rw [← trace_outward e, out_zoom hF hc]
  exact (seg_mem (zcont e h hF) I0 I1 zero_le_one).2 ⟨u, hu, rfl⟩

/-- A path which leaves the end in the tube is near the end. -/
theorem near_of_follows {A : ArcLabel} {e : End} {L h : ℝ} (O : TubeOK (wide A) e L) {c : Curve} (hh : halfChord c)
    (hF : ContinuousOn F I) (hc : e.outward c = seg F 0 1) (hθ : θ ∈ I)
    (hf : A.broad.follows (seg (fun u => zm e h (F u)) θ 0)) : ∀ u ∈ Icc 0 θ, F u ∈ e.near (h - 4 * L) := by
  intro u hu
  have h1 := tube_near O (zcont e h hF) (half_zoom hh hF hc) hθ hf u hu
  have h2 := (zoom_mem_near e h _ _).1 h1
  rwa [← sub_eq_add_neg] at h2

theorem endAt_box {A : ArcLabel} {e : End} {L h : ℝ} (O : TubeOK (wide A) e L) {c : Curve} (hh : halfChord c)
    (hF : ContinuousOn F I) (hc : e.outward c = seg F 0 1) (hu : A.fits e h false c) :
    ∃ θ ω, EndAt (A.gate e h) (gateW A e h) (e.near (h - 40 * L)) F θ ω ∧ A.broad.follows (seg (fun u => zm e h (F u)) θ 0) := by
  have cz := zcont e h hF
  obtain ⟨u1, -, u3⟩ := hu
  rw [out_zoom hF hc] at u1 u3
  obtain ⟨s, T, a1, a2, a3, a4, a5, a6, a7⟩ := passes_times O.box cz u1
  have hsI : s ∈ I := ⟨a1.1, a1.2.trans a2.2⟩
  change A.B.toV _ = _ at a7
  rw [a7, seg_rev cz I0 hsI] at u3
  refine ⟨s, T, ⟨a1, a2, mem_gate.2 a3, mem_gateW.2 a4, fun u hu h1 h2 => a5 u hu h1 (mem_gateW.1 h2),
    fun u hu h1 h2 => a6 u hu h1 (mem_gate.1 h2), fun u hu => ?_⟩, u3⟩
  rcases le_total u s with h1 | h1
  · exact near_mono (by linarith [O.pos]) (near_of_follows O hh hF hc hsI u3 u ⟨hu.1, h1⟩)
  · have h2 := u1.2.1.2.2.2.1
    have h3 := (box_times O.box cz a1 a2 a3 a4 a5 a6).1
    change A.B.crossing _ = _ at h3
    rw [h3] at h2
    have h4 := h2 ((seg_mem cz hsI a2 a1.2).2 ⟨u, ⟨h1, hu.2⟩, rfl⟩)
    have h5 : zm e h (F u) ∈ A.B.area := image_mono (fun _ h => h.1.1) h4
    have h6 := (zoom_mem_near e h _ _).1 (band_near O.pos (O.area h5) : zm e h (F u) ∈ e.near (-40 * L))
    rwa [neg_mul, ← sub_eq_add_neg] at h6

end IGBlueprint.Lib.N11_4Sdj

end
