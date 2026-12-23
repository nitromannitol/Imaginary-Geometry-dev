import IGBlueprint.Lib.N11_4RdnTimes
import IGBlueprint.Lib.S2_N11_4ProtectedStroke

/-!
# Node 11.4, `JoinPart`: the pieces of a chord of the test, and the reading down

`fst₀`, `rst₀`, `armT`, `tl`: the crossing of the bottom box, what follows its first `w`, the arc from there to the first `v`
of the top box, and what follows the arc. `Times` are the three times of a chord which uses both labels; the pieces are the
parts between them (`Times.*`). `down`: a chord whose crossing and arc are those of a chord of the test, and whose ends run
in the tubes of the labels, is in the test.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Rdj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn

local notation "I" => unitInterval

/-- The label with its broad tube in both places. -/
def wide (A : ArcLabel) : ArcLabel := ⟨A.B, A.checkArc, A.broad, A.broad⟩

theorem wide_uses (A : ArcLabel) (e : End) (b : Bool) (c : Curve) : (wide A).uses e b c ↔ A.uses e false c := by
  cases b <;> rfl

theorem wide_fits (A : ArcLabel) (e : End) (h : ℝ) (b : Bool) (c : Curve) : (wide A).fits e h b c ↔ A.fits e h false c :=
  wide_uses A e b _

theorem wide_gate (A : ArcLabel) (e : End) (h : ℝ) : (wide A).gate e h = A.gate e h := rfl

/-! ### The pieces -/

/-- The crossing of the bottom box, in the coordinates of the box. -/
def fst₀ (B : EndBox) (h : ℝ) (x : Curve) : Curve := B.crossing (B.toW (zoomEnd .bottom h x))

/-- What follows the first `w` of the bottom box. -/
def rst₀ (B : EndBox) (h : ℝ) (x : Curve) : Curve := zoomEnd .bottom (-h) (B.fromW (zoomEnd .bottom h x))

/-- The arc up to the first `v` of the top box. -/
def armT (B : EndBox) (h : ℝ) (c : Curve) : Curve := zoomEnd .top (-h) ((zoomEnd .top h c).through B.v)

/-- What follows the arc, in the coordinates of the top box. -/
def tl (B : EndBox) (h : ℝ) (c : Curve) : Curve := (zoomEnd .top h c).after ((zoomEnd .top h c).through B.v)

/-- The label of the middle, read off the pieces. -/
def lab (h : ℝ) (t : Curve × Curve) : Curve := (zoomEnd .bottom (-h) t.1).join t.2

theorem unzoom_seg (e : End) (h : ℝ) {X : ℝ → Sph} (hX : ContinuousOn X I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    zoomEnd e (-h) (seg (fun u => zm e h (X u)) a b) = seg X a b := by
  rw [← zoom_seg e h hX ha hb]
  exact N11_4ProtectedStroke.zoom_cancel_neg e h _

/-! ### The times of a chord of the test -/

/-- The last `v` and the first `w` of the bottom box, and the first `v` of the top box. -/
structure Times (A₀ A₁ : ArcLabel) (h0 h1 : ℝ) (X : ℝ → Sph) (a τ b : ℝ) : Prop where
  box : BoxAt A₀.B (fun u => zm .bottom h0 (X u)) a τ
  τb : τ ≤ b
  b1 : b ≤ 1
  at_b : zm .top h1 (X b) ∈ A₁.B.v
  off_b : ∀ u ∈ I, u < b → zm .top h1 (X u) ∉ A₁.B.v
  low : A₀.broad.follows (seg (fun u => zm .bottom h0 (X u)) a 0)
  high : A₁.broad.follows (seg (fun u => zm .top h1 (X u)) b 1)

theorem follows_of_fits {A : ArcLabel} {e : End} {L h : ℝ} (O : TubeOK (wide A) e L) {c : Curve}
    (hu : A.fits e h false c) : ∃ s T, BoxAt A.B (pth e h c.run) s T ∧ A.broad.follows (seg (pth e h c.run) s 0) := by
  have hF := pth_cont e h (N11_3Fin.run_cont c)
  obtain ⟨u1, -, u3⟩ := hu
  rw [outward_zoom] at u1 u3
  obtain ⟨s, T, a1, a2, a3, a4, a5, a6, a7⟩ := passes_times O.box hF u1
  have hsI : s ∈ I := ⟨a1.1, a1.2.trans a2.2⟩
  refine ⟨s, T, ⟨a1, a2, a3, a4, a5, a6⟩, ?_⟩
  change A.B.toV (seg (pth e h c.run) 0 1) = _ at a7
  rw [a7, seg_rev hF I0 hsI] at u3
  exact u3

/-- A chord which uses both labels has its times. -/
theorem times_of {A₀ A₁ : ArcLabel} {L h0 h1 : ℝ} (O₀ : TubeOK (wide A₀) .bottom L) (O₁ : TubeOK (wide A₁) .top L)
    (hh : 44 * L ≤ h0 + h1) {x : Curve} (hx : halfChord x)
    (u0 : A₀.fits .bottom h0 false x) (u1 : A₁.fits .top h1 false x) :
    ∃ a τ b, Times A₀ A₁ h0 h1 x.run a τ b := by
  have hL := O₀.pos
  obtain ⟨a, τ, B0, f0⟩ := follows_of_fits O₀ u0
  obtain ⟨b', T₁, B1, f1⟩ := follows_of_fits O₁ u1
  have hbI' : b' ∈ I := ⟨B1.s_mem.1, B1.s_mem.2.trans B1.T_mem.2⟩
  have p1 : ∀ u : ℝ, pth .top h1 x.run (1 - u) = zm .top h1 (x.run u) := fun u => by
    show zm .top h1 (x.run (1 - (1 - u))) = _
    rw [sub_sub_cancel]
  have n1 : ∀ u ∈ Icc 0 b', pth .top h1 x.run u ∈ End.top.near (-(4 * L)) :=
    tube_near O₁ (pth_cont _ _ (N11_3Fin.run_cont x)) (pth_half _ _ hx) hbI' f1
  refine ⟨a, τ, 1 - b', ⟨B0, ?_, by linarith [hbI'.1], ?_, fun u hu h => ?_, f0, ?_⟩⟩
  · by_contra h
    have h2 : 1 - τ ∈ Icc 0 b' := ⟨by linarith [B0.T_mem.2], by linarith [not_le.1 h]⟩
    have h3 := n1 _ h2
    rw [p1] at h3
    exact heights hh (r := -40 * L) (by linarith)
      (band_near (e := .bottom) hL (O₀.area (image_mono (fun _ h => h.1) B0.at_w))) h3
  · exact B1.at_v
  · rw [← p1]
    exact B1.v_off _ (flip_mem hu) (by linarith)
  · rw [pth_top, sub_zero] at f1
    exact f1

namespace Times

variable {A₀ A₁ : ArcLabel} {h0 h1 : ℝ} {a τ b : ℝ} {x : Curve}

theorem ma {X : ℝ → Sph} (t : Times A₀ A₁ h0 h1 X a τ b) : a ∈ I := ⟨t.box.s_mem.1, t.box.s_mem.2.trans t.box.T_mem.2⟩
theorem mτ {X : ℝ → Sph} (t : Times A₀ A₁ h0 h1 X a τ b) : τ ∈ I := t.box.T_mem
theorem mb {X : ℝ → Sph} (t : Times A₀ A₁ h0 h1 X a τ b) : b ∈ I := ⟨t.box.T_mem.1.trans t.τb, t.b1⟩

theorem cont₀ (x : Curve) (h : ℝ) : ContinuousOn (fun u => zm .bottom h (x.run u)) I :=
  (zm_cont _ _).comp_continuousOn (N11_3Fin.run_cont x)

theorem cont₁ (x : Curve) (h : ℝ) : ContinuousOn (fun u => zm .top h (x.run u)) I :=
  (zm_cont _ _).comp_continuousOn (N11_3Fin.run_cont x)

theorem zoom_run (e : End) (h : ℝ) (x : Curve) : zoomEnd e h x = seg (fun u => zm e h (x.run u)) 0 1 := by
  conv_lhs => rw [seg_run x]
  exact zoom_seg e h (N11_3Fin.run_cont x) I0 I1

theorem fst_eq (t : Times A₀ A₁ h0 h1 x.run a τ b) (E : A₀.B.valid) :
    fst₀ A₀.B h0 x = seg (fun u => zm .bottom h0 (x.run u)) a τ := by
  unfold fst₀
  rw [crossing_toW E, zoom_run]
  exact (box_times E (cont₀ x h0) t.box.s_mem t.box.T_mem t.box.at_v t.box.at_w t.box.w_off t.box.v_off).1

theorem toV_eq (t : Times A₀ A₁ h0 h1 x.run a τ b) (E : A₀.B.valid) :
    A₀.B.toV (A₀.B.toW (zoomEnd .bottom h0 x)) = seg (fun u => zm .bottom h0 (x.run u)) 0 a := by
  rw [toV_toW E, zoom_run]
  exact (box_times E (cont₀ x h0) t.box.s_mem t.box.T_mem t.box.at_v t.box.at_w t.box.w_off t.box.v_off).2.1

theorem rst_eq (t : Times A₀ A₁ h0 h1 x.run a τ b) (E : A₀.B.valid) : rst₀ A₀.B h0 x = seg x.run τ 1 := by
  unfold rst₀
  rw [zoom_run .bottom h0 x, (box_times E (cont₀ x h0) t.box.s_mem t.box.T_mem t.box.at_v t.box.at_w t.box.w_off t.box.v_off).2.2.1]
  exact unzoom_seg _ _ (N11_3Fin.run_cont x) t.mτ I1

theorem thr_eq (t : Times A₀ A₁ h0 h1 x.run a τ b) (E : A₁.B.valid) :
    (zoomEnd .top h1 (seg x.run τ 1)).through A₁.B.v = seg (fun u => zm .top h1 (x.run u)) τ b := by
  rw [zoom_seg _ _ (N11_3Fin.run_cont x) t.mτ I1]
  exact hit_up (cont₁ x h1) t.mτ I1 ⟨t.τb, t.b1⟩ (v_closed E) (fun u hu _ h => t.off_b u hu h) t.at_b

theorem arm_eq (t : Times A₀ A₁ h0 h1 x.run a τ b) (E : A₁.B.valid) : armT A₁.B h1 (seg x.run τ 1) = seg x.run τ b := by
  unfold armT
  rw [t.thr_eq E]
  exact unzoom_seg _ _ (N11_3Fin.run_cont x) t.mτ t.mb

theorem tl_eq (t : Times A₀ A₁ h0 h1 x.run a τ b) (E : A₁.B.valid) :
    tl A₁.B h1 (seg x.run τ 1) = seg (fun u => zm .top h1 (x.run u)) b 1 := by
  unfold tl
  rw [t.thr_eq E, zoom_seg _ _ (N11_3Fin.run_cont x) t.mτ I1]
  exact rest_up (cont₁ x h1) t.mτ I1 ⟨t.τb, t.b1⟩

/-- The label is the part of the chord between the outer times. -/
theorem lab_eq (t : Times A₀ A₁ h0 h1 x.run a τ b) (E₀ : A₀.B.valid) (E₁ : A₁.B.valid) :
    lab h0 (fst₀ A₀.B h0 x, armT A₁.B h1 (rst₀ A₀.B h0 x)) = seg x.run a b := by
  show (zoomEnd .bottom (-h0) (fst₀ A₀.B h0 x)).join (armT A₁.B h1 (rst₀ A₀.B h0 x)) = _
  rw [t.rst_eq E₀, t.arm_eq E₁, t.fst_eq E₀, unzoom_seg _ _ (N11_3Fin.run_cont x) t.ma t.mτ]
  exact seg_join' (N11_3Fin.run_cont x) t.ma t.mb ⟨t.box.s_mem.2, t.τb⟩

theorem between_eq (t : Times A₀ A₁ h0 h1 x.run a τ b) (E₀ : A₀.B.valid) (E₁ : A₁.B.valid) (hs : x.Simple) {g : PairOfCuts}
    (g0 : g .bottom = A₀.gate .bottom h0) (g1 : g .top = A₁.gate .top h1) : x.betweenCuts g = seg x.run a b := by
  refine between_times hs (g0 ▸ N11_4Rdn.gate_closed E₀ _ _) (g1 ▸ N11_4Rdn.gate_closed E₁ _ _) t.ma t.mb ?_ (fun u hu h => ?_) ?_
    (fun u hu h => ?_)
  · rw [g0, mem_gate]; exact t.box.at_v
  · rw [g0, mem_gate]; exact t.box.v_off u hu h
  · rw [g1, mem_gate]; exact t.at_b
  · rw [g1, mem_gate]; exact t.off_b u hu h

/-- The missing end at the bottom. -/
theorem end₀ (t : Times A₀ A₁ h0 h1 x.run a τ b) (E₀ : A₀.B.valid) {g : PairOfCuts}
    (g0 : g .bottom = A₀.gate .bottom h0) : x.ends g .bottom = seg x.run 0 a := by
  have hc := N11_3Fin.run_cont x
  have r : x.rev = seg x.run 1 0 := rfl
  show (x.rev.after (x.rev.through (g .bottom))).rev = _
  have v1 : x.run a ∈ g .bottom := by rw [g0, mem_gate]; exact t.box.at_v
  have v2 : ∀ u ∈ I, a < u → u ≤ 1 → x.run u ∉ g .bottom := fun u hu h _ => by
    rw [g0, mem_gate]; exact t.box.v_off u hu h
  rw [r, hit_down hc I0 I1 t.ma (g0 ▸ N11_4Rdn.gate_closed E₀ _ _) v2 v1, rest_down hc I0 I1 t.ma, seg_rev hc t.ma I0]

/-- The missing end at the top. -/
theorem end₁ (t : Times A₀ A₁ h0 h1 x.run a τ b) (E₁ : A₁.B.valid) {g : PairOfCuts}
    (g1 : g .top = A₁.gate .top h1) : x.ends g .top = seg x.run 1 b := by
  have hc := N11_3Fin.run_cont x
  have e2 : x.through (g .top) = seg x.run 0 b := by
    conv_lhs => rw [seg_run x]
    refine hit_up hc I0 I1 t.mb (g1 ▸ N11_4Rdn.gate_closed E₁ _ _) (fun u hu _ h => ?_) ?_
    · rw [g1, mem_gate]; exact t.off_b u hu h
    · rw [g1, mem_gate]; exact t.at_b
  have e3 : x.after (seg x.run 0 b) = seg x.run b 1 := by
    have := rest_up hc I0 I1 t.mb
    rwa [← seg_run x] at this
  show ((x.rev.rev.after (x.rev.rev.through (g .top))).rev) = _
  rw [N14_1.rev_rev_curve, e2, e3, seg_rev hc t.mb I1]

end Times

/-! ### Reading down -/

/-- What is asked of a chord besides its crossing and its arc: a condition on its pieces at the two ends only. -/
def Outer (A₀ A₁ : ArcLabel) (h0 h1 : ℝ) (x : Curve) : Prop :=
  A₀.broad.follows (A₀.B.toV (A₀.B.toW (zoomEnd .bottom h0 x))).rev ∧
    (A₀.B.toV (A₀.B.toW (zoomEnd .bottom h0 x))).finish ∈ A₀.B.v ∧
    ((zoomEnd .top h1 (rst₀ A₀.B h0 x)).through A₁.B.v).finish ∈ A₁.B.v ∧
    A₁.broad.follows (tl A₁.B h1 (rst₀ A₀.B h0 x))

/-- **The reading down.** `x'` is in the test, `x` has the crossing and the arc of `x'`, and its ends run in the tubes. -/
theorem down {A₀ A₁ : ArcLabel} {L h0 h1 : ℝ} (O₀ : TubeOK (wide A₀) .bottom L) (O₁ : TubeOK (wide A₁) .top L)
    (hh : 44 * L ≤ h0 + h1) {x x' : Curve} (hx : halfChord x) (sx : x.Simple) (hx' : halfChord x') (sx' : x'.Simple)
    (u0 : A₀.fits .bottom h0 false x') (u1 : A₁.fits .top h1 false x') (ho : Outer A₀ A₁ h0 h1 x)
    (e0 : fst₀ A₀.B h0 x = fst₀ A₀.B h0 x') (e1 : armT A₁.B h1 (rst₀ A₀.B h0 x) = armT A₁.B h1 (rst₀ A₀.B h0 x')) :
    A₀.fits .bottom h0 false x ∧ A₁.fits .top h1 false x := by
  have hc := N11_3Fin.run_cont x
  have E₀ : A₀.B.valid := O₀.box
  have E₁ : A₁.B.valid := O₁.box
  set g : PairOfCuts := fun e => match e with
    | .bottom => A₀.gate .bottom h0
    | .top => A₁.gate .top h1 with hg
  obtain ⟨a, τ', b, t⟩ := times_of O₀ O₁ hh hx' u0 u1
  have rec' : x'.betweenCuts g = lab h0 (fst₀ A₀.B h0 x', armT A₁.B h1 (rst₀ A₀.B h0 x')) := by
    rw [t.lab_eq E₀ E₁, t.between_eq E₀ E₁ sx' rfl rfl]
  rw [← e0, ← e1] at rec'
  obtain ⟨o1, o2, o3, o4⟩ := ho
  -- the bottom box
  have cF := Times.cont₀ x h0
  obtain ⟨σ, T, hσ, hT, -, -, a1, a2, a3, a4⟩ := cut_times E₀ cF
  have hσI : σ ∈ I := ⟨hσ.1, hσ.2.trans hT.2⟩
  rw [toV_toW E₀, Times.zoom_run, a3] at o1 o2
  rw [seg_rev cF I0 hσI] at o1
  rw [(seg_ends cF I0 hσI).2] at o2
  have ef : fst₀ A₀.B h0 x = seg (fun u => zm .bottom h0 (x.run u)) σ T := by
    unfold fst₀
    rw [crossing_toW E₀, Times.zoom_run, a2]
  have er : rst₀ A₀.B h0 x = seg x.run T 1 := by
    unfold rst₀
    rw [Times.zoom_run .bottom h0 x, a4]
    exact unzoom_seg _ _ hc hT I1
  -- the top box
  have cG := Times.cont₁ x h1
  rw [er, zoom_seg _ _ hc hT I1] at o3
  unfold tl at o4
  rw [er, zoom_seg _ _ hc hT I1] at o4
  obtain ⟨τ, hτ, eτ⟩ : ∃ τ ∈ Icc T 1, (seg (fun u => zm .top h1 (x.run u)) T 1).through A₁.B.v =
      seg (fun u => zm .top h1 (x.run u)) T τ := by
    obtain ⟨y, hy, -, -, h3⟩ := seg_through cG hT I1 (v_closed E₁)
    exact ⟨T + (1 - T) * y, ⟨by nlinarith [hy.1, hT.2], by nlinarith [hy.2, hT.2]⟩, h3⟩
  have hτI : τ ∈ I := ⟨hT.1.trans hτ.1, hτ.2⟩
  rw [eτ, (seg_ends cG hT hτI).2] at o3
  rw [eτ, rest_up cG hT I1 hτ] at o4
  have em : armT A₁.B h1 (rst₀ A₀.B h0 x) = seg x.run T τ := by
    unfold armT
    rw [er, zoom_seg _ _ hc hT I1, eτ]
    exact unzoom_seg _ _ hc hT hτI
  have el : lab h0 (fst₀ A₀.B h0 x, armT A₁.B h1 (rst₀ A₀.B h0 x)) = seg x.run σ τ := by
    show (zoomEnd .bottom (-h0) (fst₀ A₀.B h0 x)).join (armT A₁.B h1 (rst₀ A₀.B h0 x)) = _
    rw [em, ef, unzoom_seg _ _ hc hσI hT]
    exact seg_join' hc hσI hτI ⟨hσ.2, hτ.1⟩
  rw [el] at rec'
  obtain ⟨r0, r1, -⟩ := down_core O₀ O₁ hh (g := g) rfl rfl hx sx hx' sx' ((wide_fits _ _ _ _ _).2 u0)
    ((wide_fits _ _ _ _ _).2 u1) hσ.1 (hσ.2.trans hτ.1) hτ.2 o2 o1 o3 o4 rec'
  exact ⟨(wide_fits _ _ _ _ _).1 r0, (wide_fits _ _ _ _ _).1 r1⟩

end IGBlueprint.Lib.N11_4Rdj

end
