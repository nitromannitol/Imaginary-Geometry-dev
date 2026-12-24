import IGBlueprint.Lib.N11_4RdnCore
import IGBlueprint.Lib.N15_8FinGlue
import IGBlueprint.Lib.N6_5Dilate
import IGBlueprint.Lib.N17_2Rev

/-!
# Node 11.4, `ReadingsDown`: a chord with the middle of a chord of the broad test passes the longer test

`down_core`: `x'` uses the two labels with the broad tubes, `x` has the same arc between the gates and leaves the two
boxes along the longer tubes.  Then `x` uses both labels with the longer tubes and its record is that arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Rdn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4

local notation "I" => unitInterval

/-- What the readings use of a middle label. -/
structure TubeOK (A : ArcLabel) (e : End) (L : ℝ) : Prop where
  pos : 0 < L
  box : A.B.valid
  area : A.B.area ⊆ band 0 (L / 2)
  loc : A.localTest e L true
  broad : ∀ i, i < A.broad.n → A.broad.patch i ∩ closure half ⊆ e.near (-(4 * L))
  longer : ∀ i, i < A.longer.n → A.longer.patch i ∩ closure half ⊆ e.near (-(4 * L))
  narrower : ∀ c, A.longer.follows c → A.broad.follows c
  off : ∀ c, A.broad.follows c → Disjoint c.trace A.B.w
  ext : ∀ c, A.broad.follows c → c.start ∈ A.B.v → A.B.exterior c.rev

/-- The zoom of the label coordinates at the height `h`. -/
def zm (e : End) (h : ℝ) : SphereMap := dilation (Real.exp (-(e.sign * h)))

theorem zm_cont (e : End) (h : ℝ) : Continuous (zm e h) := N17_2Rev.continuous_dilation (Real.exp_pos _)

theorem zm_inj (e : End) (h : ℝ) : Function.Injective (zm e h) := N6_5.dilation_inj (Real.exp_pos _).ne'

/-- The path of a curve in the coordinates of a label, outward from the end. -/
def pth (e : End) (h : ℝ) (X : ℝ → Sph) (u : ℝ) : Sph := zm e h (X (if e = .bottom then u else 1 - u))

theorem flip_mem {u : ℝ} (hu : u ∈ I) : 1 - u ∈ I := ⟨by linarith [hu.2], by linarith [hu.1]⟩

variable {X X' : ℝ → Sph} {a b : ℝ}

theorem pth_cont (e : End) (h : ℝ) (hX : ContinuousOn X I) : ContinuousOn (pth e h X) I := by
  refine (zm_cont e h).comp_continuousOn ?_
  cases e
  · exact hX
  · show ContinuousOn (fun u => X (1 - u)) I
    exact hX.comp (by fun_prop) fun u hu => flip_mem hu

theorem pth_inj (e : End) (h : ℝ) (hX : InjOn X I) : InjOn (pth e h X) I := by
  intro u hu v hv e1
  have e2 := zm_inj e h e1
  cases e
  · exact hX hu hv e2
  · have := hX (flip_mem hu) (flip_mem hv) e2
    linarith

theorem zoom_seg (e : End) (h : ℝ) (hX : ContinuousOn X I) (ha : a ∈ I) (hb : b ∈ I) :
    zoomEnd e h (seg X a b) = seg (fun u => zm e h (X u)) a b :=
  N11_1FinFin.map_path (seg_cont hX ha hb) (zm_cont e h).continuousOn

theorem pth_bottom (h : ℝ) (X : ℝ → Sph) (a b : ℝ) :
    seg (pth .bottom h X) a b = seg (fun u => zm .bottom h (X u)) a b := rfl

theorem pth_top (h : ℝ) (X : ℝ → Sph) (a b : ℝ) :
    seg (pth .top h X) a b = seg (fun u => zm .top h (X u)) (1 - a) (1 - b) := by
  refine N5_2.ofFun_congr fun x _ => ?_
  show zm .top h (X (1 - (a + (b - a) * x))) = zm .top h (X (1 - a + (1 - b - (1 - a)) * x))
  congr 2; ring

theorem outward_zoom (e : End) (h : ℝ) (c : Curve) :
    e.outward (zoomEnd e h c) = seg (pth e h c.run) 0 1 := by
  have hc := N11_3Fin.run_cont c
  have e0 : zoomEnd e h c = seg (fun u => zm e h (c.run u)) 0 1 := by
    conv_lhs => rw [seg_run c]
    exact zoom_seg e h hc I0 I1
  cases e
  · exact e0
  · rw [pth_top, sub_zero, sub_self]
    show (zoomEnd .top h c).rev = _
    rw [e0]
    exact seg_rev ((zm_cont _ _).comp_continuousOn hc) I0 I1

/-- The start of a chord is not in the box. -/
theorem start_pos {e : End} {c : Curve} (hc : halfChord c) {F : ℝ → Sph} (hF : ContinuousOn F I)
    (eF : e.outward c = seg F 0 1) {E : EndBox} (hE : E.valid) {s : ℝ} (hs : 0 ≤ s) (hv : F s ∈ E.v) : 0 < s := by
  refine lt_of_le_of_ne hs fun h => ?_
  have h1 := (outward_ends (e := e) hc).1
  rw [eF, (seg_ends hF I0 I1).1, h] at h1
  have h2 : F s ∈ half := hE.2.2 (image_mono (fun _ h => h.1) hv)
  rw [h1] at h2
  cases e
  · exact N15_1.pt_notMem_half (z := 0) rfl h2
  · have e3 : End.top.turn (pt 0) = pole := N17_2Ends.exchange_pt_zero
    rw [e3] at h2
    exact N15_1.pole_notMem_half h2

/-- `uses_splice` with the clauses of the label put in. -/
theorem uses_splice' {A : ArcLabel} {e : End} {L : ℝ} (O : TubeOK A e L) {F G : ℝ → Sph}
    (hF : ContinuousOn F I) (hiF : InjOn F I) (hG : ContinuousOn G I) (hiG : InjOn G I)
    {cF cG : Curve} (hcF : halfChord cF) (sF : cF.Simple) (hcG : halfChord cG)
    (eF : e.outward cF = seg F 0 1) (eG : e.outward cG = seg G 0 1) (hu : A.uses e false cG)
    {s t s' t' T' : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hB : BoxAt A.B G s' T') (hst' : s' ≤ t')
    (ht' : t' ≤ 1) (hmid : seg F s t = seg G s' t') (hv : F s ∈ A.B.v)
    (hlong : A.longer.follows (seg F s 0)) (hnear : ∀ u ∈ Icc 0 s, F u ∈ e.near (-(4 * L)))
    (farF : ∀ u ∈ Icc t 1, F u ∉ e.near (-40 * L)) (farG : ∀ u ∈ Icc t' 1, G u ∉ e.near (-40 * L)) :
    A.uses e true cF := by
  have hsI : s ∈ I := ⟨h0, hst.trans ht⟩
  have hL := O.pos
  have hbr := O.narrower _ hlong
  refine uses_splice O.box O.loc hF hiF hG hiG hcF sF hcG eF eG hu (start_pos hcF hF eF O.box h0 hv) hst ht hB hst' ht'
    hmid hlong (fun u hu h => ?_) ?_ (fun u hu => near_mono (by linarith) (hnear u hu)) farF farG
  · refine disjoint_left.1 (O.off _ hbr) ?_ h
    rw [seg_trace hF hsI I0, uIcc_of_ge h0]
    exact ⟨u, hu, rfl⟩
  · rw [← seg_rev hF hsI I0]
    exact O.ext _ hbr (by rw [(seg_ends hF hsI I0).1]; exact hv)

/-! ### The record -/

theorem zm_dil (e : End) (h : ℝ) (q : Sph) : zm e h (dilation (Real.exp (e.sign * h)) q) = q := by
  induction q using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt ((Real.exp (-(e.sign * h)) : ℂ) * ((Real.exp (e.sign * h) : ℂ) * z)) = pt z
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]

theorem mem_gate {A : ArcLabel} {e : End} {h : ℝ} {q : Sph} : q ∈ A.gate e h ↔ zm e h q ∈ A.B.v := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [zm_dil]; exact hr
  · intro hq
    exact ⟨_, hq, zm_inj e h (zm_dil e h _)⟩

theorem gate_closed {A : ArcLabel} (hE : A.B.valid) (e : End) (h : ℝ) : IsClosed (A.gate e h) :=
  ((v_closed hE).isCompact.image (N17_2Rev.continuous_dilation (Real.exp_pos _))).isClosed

/-- The record of a simple chord from the last visit of the bottom gate to the first visit of the top gate. -/
theorem between_times {c : Curve} (hs : c.Simple) {g : PairOfCuts} (h0 : IsClosed (g .bottom))
    (h1 : IsClosed (g .top)) (ha : a ∈ I) (hb : b ∈ I) (va : c.run a ∈ g .bottom)
    (oa : ∀ u ∈ I, a < u → c.run u ∉ g .bottom) (vb : c.run b ∈ g .top) (ob : ∀ u ∈ I, u < b → c.run u ∉ g .top) :
    c.betweenCuts g = seg c.run a b := by
  have hc := N11_3Fin.run_cont c
  have r : c.rev = seg c.run 1 0 := rfl
  have e0 : (c.ends g .bottom).finish = c.run a := by
    show ((c.rev.after (c.rev.through (g .bottom))).rev).finish = _
    rw [r, hit_down hc I0 I1 ha h0 (fun t ht h _ => oa t ht h) va, rest_down hc I0 I1 ha, seg_rev hc ha I0,
      (seg_ends hc I0 ha).2]
  have e1 : (c.ends g .top).finish = c.run b := by
    show ((c.rev.rev.after (c.rev.rev.through (g .top))).rev).finish = _
    rw [N14_1.rev_rev_curve]
    have e2 : c.through (g .top) = seg c.run 0 b := by
      conv_lhs => rw [seg_run c]
      exact hit_up hc I0 I1 hb h1 (fun t ht _ h => ob t ht h) vb
    have e3 : c.after (seg c.run 0 b) = seg c.run b 1 := by
      conv_lhs => rw [seg_run c, ← seg_run c]
      have := rest_up hc I0 I1 hb
      rwa [← seg_run c] at this
    rw [e2, e3, seg_rev hc hb I1, (seg_ends hc I1 hb).2]
  show c.part (c.firstTime {_}) (c.firstTime {_}) = _
  rw [e0, e1, N15_8Fin.firstTime_run hs ha, N15_8Fin.firstTime_run hs hb]
  rfl

/-! ### The two ends together -/

/-- A point near the bottom in the coordinates of the first label is far from the top in those of the second. -/
theorem heights {L h0 h1 : ℝ} (hh : 44 * L ≤ h0 + h1) {r r' : ℝ} (hr : -(44 * L) ≤ r + r') {q : Sph}
    (a : zm .bottom h0 q ∈ End.bottom.near r) (b : zm .top h1 q ∈ End.top.near r') : False :=
  not_both (by linarith) ((zoom_mem_near _ _ _ _).1 a) ((zoom_mem_near _ _ _ _).1 b)

theorem v_near {A : ArcLabel} {e e' : End} {L : ℝ} (O : TubeOK A e L) {q : Sph} (h : q ∈ A.B.v) :
    q ∈ e'.near (-40 * L) :=
  band_near O.pos (O.area (image_mono (fun _ h => h.1) h))

theorem tube_near {A : ArcLabel} {e : End} {L : ℝ} (O : TubeOK A e L) {F : ℝ → Sph} (hF : ContinuousOn F I)
    (hh : ∀ u ∈ I, F u ∈ closure half) {s : ℝ} (hs : s ∈ I) (h : A.broad.follows (seg F s 0)) :
    ∀ u ∈ Icc 0 s, F u ∈ e.near (-(4 * L)) := by
  have t : (seg F s 0).trace = F '' Icc 0 s := by rw [seg_trace hF hs I0, uIcc_of_ge hs.1]
  intro u hu
  refine follows_near O.broad h ?_ (t ▸ ⟨u, hu, rfl⟩)
  rw [t]
  rintro _ ⟨v, hv, rfl⟩
  exact hh v ⟨hv.1, hv.2.trans hs.2⟩

theorem pth_half (e : End) (h : ℝ) {c : Curve} (hc : halfChord c) : ∀ u ∈ I, pth e h c.run u ∈ closure half := by
  intro u hu
  have hz : halfChord (zoomEnd e h c) := N6_5.halfChord_map_dilation hc (Real.exp_pos _)
  refine hz.2.2 ?_
  rw [← trace_outward e, outward_zoom, seg_all, ← seg_all]
  exact (seg_mem (pth_cont e h (N11_3Fin.run_cont c)) I0 I1 zero_le_one).2 ⟨u, hu, rfl⟩

/-- The times of a chord which uses a label. -/
theorem uses_times {A : ArcLabel} {e : End} {L h : ℝ} (O : TubeOK A e L) {c : Curve} (hc : halfChord c)
    (hu : A.fits e h false c) : ∃ s T, BoxAt A.B (pth e h c.run) s T ∧
      ∀ u ∈ Icc 0 s, pth e h c.run u ∈ e.near (-(4 * L)) := by
  have hF := pth_cont e h (N11_3Fin.run_cont c)
  obtain ⟨u1, -, u3⟩ := hu
  rw [outward_zoom] at u1 u3
  obtain ⟨s, T, a1, a2, a3, a4, a5, a6, a7⟩ := passes_times O.box hF u1
  have hsI : s ∈ I := ⟨a1.1, a1.2.trans a2.2⟩
  refine ⟨s, T, ⟨a1, a2, a3, a4, a5, a6⟩, tube_near O hF (pth_half e h hc) hsI ?_⟩
  rw [a7, seg_rev hF I0 hsI] at u3
  exact u3

theorem down_core {A₀ A₁ : ArcLabel} {L h0 h1 : ℝ} (O₀ : TubeOK A₀ .bottom L) (O₁ : TubeOK A₁ .top L)
    (hh : 44 * L ≤ h0 + h1) {g : PairOfCuts} (g0 : g .bottom = A₀.gate .bottom h0) (g1 : g .top = A₁.gate .top h1)
    {x x' : Curve} (hx : halfChord x) (sx : x.Simple) (hx' : halfChord x') (sx' : x'.Simple)
    (u0 : A₀.fits .bottom h0 false x') (u1 : A₁.fits .top h1 false x')
    {σ τ : ℝ} (h0σ : 0 ≤ σ) (hστ : σ ≤ τ) (hτ1 : τ ≤ 1)
    (v0 : zm .bottom h0 (x.run σ) ∈ A₀.B.v) (l0 : A₀.longer.follows (seg (fun u => zm .bottom h0 (x.run u)) σ 0))
    (v1 : zm .top h1 (x.run τ) ∈ A₁.B.v) (l1 : A₁.longer.follows (seg (fun u => zm .top h1 (x.run u)) τ 1))
    (hmid : x'.betweenCuts g = seg x.run σ τ) :
    A₀.fits .bottom h0 true x ∧ A₁.fits .top h1 true x ∧ x.betweenCuts g = seg x.run σ τ := by
  have hL := O₀.pos
  have hc := N11_3Fin.run_cont x
  have hc' := N11_3Fin.run_cont x'
  have hσI : σ ∈ I := ⟨h0σ, hστ.trans hτ1⟩
  have hτI : τ ∈ I := ⟨h0σ.trans hστ, hτ1⟩
  have cl0 : IsClosed (g .bottom) := g0 ▸ gate_closed O₀.box _ _
  have cl1 : IsClosed (g .top) := g1 ▸ gate_closed O₁.box _ _
  -- the other chord
  obtain ⟨a, T₀, B0, n0⟩ := uses_times O₀ hx' u0
  obtain ⟨b', T₁, B1, n1⟩ := uses_times O₁ hx' u1
  obtain ⟨b, rfl⟩ : ∃ b, b' = 1 - b := ⟨1 - b', by ring⟩
  have haI : a ∈ I := ⟨B0.s_mem.1, B0.s_mem.2.trans B0.T_mem.2⟩
  have hbI' : 1 - b ∈ I := ⟨B1.s_mem.1, B1.s_mem.2.trans B1.T_mem.2⟩
  have hbI : b ∈ I := by have := flip_mem hbI'; rwa [sub_sub_cancel] at this
  have p0 : ∀ (y : Curve) (u : ℝ), pth .bottom h0 y.run u = zm .bottom h0 (y.run u) := fun _ _ => rfl
  have p1 : ∀ (y : Curve) (u : ℝ), pth .top h1 y.run (1 - u) = zm .top h1 (y.run u) := fun y u => by
    show zm .top h1 (y.run (1 - (1 - u))) = _
    rw [sub_sub_cancel]
  have n1' : ∀ u ∈ Icc b 1, zm .top h1 (x'.run u) ∈ End.top.near (-(4 * L)) := fun u hu => by
    rw [← p1]; exact n1 _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hab : a ≤ b := by
    by_contra h
    exact heights hh (by linarith) (n0 a ⟨haI.1, le_rfl⟩) (n1' a ⟨(not_le.1 h).le, haI.2⟩)
  have R' : x'.betweenCuts g = seg x'.run a b := by
    refine between_times sx' cl0 cl1 haI hbI ?_ (fun u hu h => ?_) ?_ (fun u hu h => ?_)
    · rw [g0, mem_gate]; exact B0.at_v
    · rw [g0, mem_gate]; exact B0.v_off u hu h
    · rw [g1, mem_gate, ← p1]; exact B1.at_v
    · rw [g1, mem_gate, ← p1]; exact B1.v_off _ (flip_mem hu) (by linarith)
  have M : seg x.run σ τ = seg x'.run a b := hmid.symm.trans R'
  have M' : seg x.run τ σ = seg x'.run b a := by
    rw [← seg_rev hc hσI hτI, M, seg_rev hc' haI hbI]
  have Ma : x.run σ = x'.run a := by rw [← (seg_ends hc hσI hτI).1, M, (seg_ends hc' haI hbI).1]
  have Mb : x.run τ = x'.run b := by rw [← (seg_ends hc hσI hτI).2, M, (seg_ends hc' haI hbI).2]
  have Mu : ∀ u ∈ Icc σ τ, ∃ u' ∈ Icc a b, x'.run u' = x.run u := fun u hu => by
    rw [← seg_mem hc' haI hbI hab, ← M]
    exact (seg_mem hc hσI hτI hστ).2 ⟨u, hu, rfl⟩
  -- near the ends
  have c0 := pth_cont .bottom h0 hc
  have c1 := pth_cont .top h1 hc
  have m0 : ∀ u ∈ Icc 0 σ, zm .bottom h0 (x.run u) ∈ End.bottom.near (-(4 * L)) :=
    tube_near O₀ c0 (pth_half _ _ hx) hσI (O₀.narrower _ l0)
  have l1' : A₁.longer.follows (seg (pth .top h1 x.run) (1 - τ) 0) := by
    rw [pth_top, sub_sub_cancel, sub_zero]; exact l1
  have m1t := tube_near O₁ c1 (pth_half _ _ hx) (flip_mem hτI) (O₁.narrower _ l1')
  have m1 : ∀ u ∈ Icc τ 1, zm .top h1 (x.run u) ∈ End.top.near (-(4 * L)) := fun u hu => by
    rw [← p1]; exact m1t _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have z0 : halfChord (zoomEnd .bottom h0 x) := N6_5.halfChord_map_dilation hx (Real.exp_pos _)
  have z0' : halfChord (zoomEnd .bottom h0 x') := N6_5.halfChord_map_dilation hx' (Real.exp_pos _)
  have z1 : halfChord (zoomEnd .top h1 x) := N6_5.halfChord_map_dilation hx (Real.exp_pos _)
  have z1' : halfChord (zoomEnd .top h1 x') := N6_5.halfChord_map_dilation hx' (Real.exp_pos _)
  refine ⟨?_, ?_, ?_⟩
  · refine uses_splice' O₀ c0 (pth_inj _ _ sx) (pth_cont _ _ hc') (pth_inj _ _ sx') z0
      (N6_5.simple_map_dilation sx (Real.exp_pos _)) z0' (outward_zoom _ _ _) (outward_zoom _ _ _) u0
      h0σ hστ hτ1 B0 hab hbI.2 ?_ v0 l0 m0 (fun u hu h => ?_) (fun u hu h => ?_)
    · rw [pth_bottom, pth_bottom, ← zoom_seg _ _ hc hσI hτI, M, zoom_seg _ _ hc' haI hbI]
    · exact heights hh (by linarith) h (m1 u hu)
    · exact heights hh (by linarith) h (n1' u hu)
  · refine uses_splice' O₁ c1 (pth_inj _ _ sx) (pth_cont _ _ hc') (pth_inj _ _ sx') z1
      (N6_5.simple_map_dilation sx (Real.exp_pos _)) z1' (outward_zoom _ _ _) (outward_zoom _ _ _) u1
      (s := 1 - τ) (t := 1 - σ) (t' := 1 - a) (by linarith) (by linarith) (by linarith) B1 (by linarith)
      (by linarith [haI.1]) ?_ (by rw [p1]; exact v1) l1' m1t (fun u hu h => ?_) (fun u hu h => ?_)
    · rw [pth_top, pth_top, sub_sub_cancel, sub_sub_cancel, sub_sub_cancel, sub_sub_cancel,
        ← zoom_seg _ _ hc hτI hσI, M', zoom_seg _ _ hc' hbI haI]
    · exact heights hh (by linarith) (m0 (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩) h
    · exact heights hh (by linarith) (n0 (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩) h
  · refine between_times sx cl0 cl1 hσI hτI ?_ (fun u hu h k => ?_) ?_ (fun u hu h k => ?_)
    · rw [g0, mem_gate]; exact v0
    · rw [g0, mem_gate] at k
      rcases le_or_gt u τ with h2 | h2
      · obtain ⟨u', hu', e⟩ := Mu u ⟨h.le, h2⟩
        rw [← e] at k
        have h3 : u' ≤ a := by
          by_contra h3
          exact B0.v_off u' ⟨haI.1.trans hu'.1, hu'.2.trans hbI.2⟩ (not_le.1 h3) k
        have h4 : u' = a := le_antisymm h3 hu'.1
        rw [h4, ← Ma] at e
        exact h.ne (sx hσI hu e)
      · exact heights hh (by linarith) (v_near (e' := .bottom) O₀ k) (m1 u ⟨h2.le, hu.2⟩)
    · rw [g1, mem_gate]; exact v1
    · rw [g1, mem_gate] at k
      rcases le_or_gt σ u with h2 | h2
      · obtain ⟨u', hu', e⟩ := Mu u ⟨h2, h.le⟩
        rw [← e] at k
        have h3 : b ≤ u' := by
          by_contra h3
          exact B1.v_off (1 - u') (flip_mem ⟨haI.1.trans hu'.1, hu'.2.trans hbI.2⟩) (by linarith [not_le.1 h3])
            (by rw [p1]; exact k)
        have h4 : u' = b := le_antisymm hu'.2 h3
        rw [h4, ← Mb] at e
        exact h.ne (sx hu hτI e.symm)
      · exact heights hh (by linarith) (m0 u ⟨hu.1, h2.le⟩) (v_near (e' := .top) O₁ k)

end IGBlueprint.Lib.N11_4Rdn
