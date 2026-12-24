import IGBlueprint.Lib.N11_4TrimChoiceStart

/-! # Node 11.4: what lies deep at the first end

Deep at the first end the only obstacles are the closing rays of the fixed chord.  The closing of one flank is a
piece of the flank, the ray from its end to the end point, and a piece of the box side. -/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real unitInterval ComplexConjugate

noncomputable section

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F

namespace Choice

variable {J₀ J₁ : Junction} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
  {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {S : Set MidRec}
  {x₀ x : MidChord}

/-! ### Depths -/

theorem closure_near_sub (e : End) {d d' : ℝ} (h : d < d') : closure (e.near d') ⊆ e.near d := by
  rw [OffAProof.near_eq, OffAProof.near_eq]
  have cl : IsClosed ((fun w : ℂ => (w : Sph)) '' closedBall 0 (Real.exp (-d'))) :=
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  exact (closure_minimal (preimage_mono (image_mono ball_subset_closedBall))
    (cl.preimage (OffAProof.turn_cont e))).trans
    (preimage_mono (image_mono (closedBall_subset_ball (Real.exp_lt_exp.2 (by linarith)))))

/-- A point of the box, moved to the height `d`, is less than `d + L` deep. -/
theorem area_shallow (e : End) {B : EndBox} (hB : B.valid) {L : ℝ} (hA : B.area ⊆ band 0 (L / 2)) {d d' : ℝ}
    (h : d + L / 2 ≤ d') {w : Sph} (hw : w ∈ B.area) : dilation (Real.exp (e.sign * d)) w ∉ e.near d' := by
  intro k
  rw [near_up] at k
  have := (N11_4F.mem_near_iff e (d' - d) (hB.2.2 hw)).1 k
  have := (N11_4F.depth_box e hB hA hw).2
  linarith

/-- An edge label does not start below the middle box. -/
theorem off_le {J : Junction} (hJ : J.OK) {t : Side} {P : Piece} (hP : J.flank .redraw t = some P) :
    (J.box .redraw).off ≤ P.off := by
  simp only [Junction.flank] at hP
  split at hP
  · cases hP
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left J.a J.b) hJ.pos.le
  · exact absurd hP (by simp)

/-! ### The closing of one flank -/

/-- The three pieces of the closing of one flank, with what is needed of each. -/
structure Parts (J : Junction) (t : Side) (P : Piece) (c₀ c : Curve) (D₀ D : ℝ) : Prop where
  eq : closing J .redraw c₀ D₀ D t c = dilation (Real.exp (J.e.sign * (D - D₀))) ''
      ((farTail J .redraw c₀ D₀ t P).trace ∪ endRay J.e (farTail J .redraw c₀ D₀ t P).finish) ∪
    link P.X.B J.e (D + P.off)
      (dilation (Real.exp (J.e.sign * (D - D₀))) (c₀.cutTo J.e (cutOf J .redraw t D₀)).finish) (cutPoint J.e c)
  level : (farTail J .redraw c₀ D₀ t P).finish ∈ extendedLevel J.e (D₀ + P.off + 10 * J.L)
  shallow : Disjoint (farTail J .redraw c₀ D₀ t P).trace (J.e.near (D₀ + P.off + 11 * J.L))
  deep : (farTail J .redraw c₀ D₀ t P).trace ⊆ J.e.near (D₀ + P.off - 5 * J.L)
  first : (c₀.cutTo J.e (cutOf J .redraw t D₀)).finish ∈ (farTail J .redraw c₀ D₀ t P).trace
  link_sub : link P.X.B J.e (D + P.off)
      (dilation (Real.exp (J.e.sign * (D - D₀))) (c₀.cutTo J.e (cutOf J .redraw t D₀)).finish) (cutPoint J.e c) ⊆
    dilation (Real.exp (J.e.sign * (D + P.off))) '' vMid P.X.B
  link_zero : linkPoint P.X.B J.e (D + P.off)
      (dilation (Real.exp (J.e.sign * (D - D₀))) (c₀.cutTo J.e (cutOf J .redraw t D₀)).finish) (cutPoint J.e c) 0
    = dilation (Real.exp (J.e.sign * (D - D₀))) (c₀.cutTo J.e (cutOf J .redraw t D₀)).finish
  link_pre : IsPreconnected (link P.X.B J.e (D + P.off)
      (dilation (Real.exp (J.e.sign * (D - D₀))) (c₀.cutTo J.e (cutOf J .redraw t D₀)).finish) (cutPoint J.e c))
  link_one : linkPoint P.X.B J.e (D + P.off)
      (dilation (Real.exp (J.e.sign * (D - D₀))) (c₀.cutTo J.e (cutOf J .redraw t D₀)).finish) (cutPoint J.e c) 1
    = cutPoint J.e c

theorem parts {J : Junction} (hJ : J.OK) {t : Side} {P : Piece} (hP : J.flank .redraw t = some P)
    {c₀ c' c : Curve} {D₀ H₀ D H : ℝ} (f₀ : FlankAt J D₀ H₀ .redraw t c₀) (f : FlankAt J D H .redraw t c')
    (hcp : cutPoint J.e c = (c'.cutTo J.e (cutOf J .redraw t D)).finish) : Parts J t P c₀ c D₀ D := by
  obtain ⟨-, hB, hA, -⟩ := flank_facts hJ hP
  have pos := hJ.pos
  have off := (((off_bounds hJ .redraw).2.2 t P hP).1)
  have eZ : ∀ y : ℝ, cutOf J .redraw t y = P.X.gate J.e (y + P.off) := fun y => by
    unfold cutOf
    rw [hP]
  have uses : Uses P.X J.e (zoomEnd J.e (D₀ + P.off) c₀) := by
    have h := f₀.ok
    rw [hP] at h
    exact h.1
  have cut₀ : ∃ w ∈ vMid P.X.B, (c₀.cutTo J.e (cutOf J .redraw t D₀)).finish
      = dilation (Real.exp (J.e.sign * (D₀ + P.off))) w := by
    obtain ⟨-, -, -, -, -, ⟨w, hw, e⟩, -⟩ := label_beyond (D := D₀) (H := H₀) hJ hP f₀.simple f₀.chord f₀.ok
    exact ⟨w, hw, e.symm⟩
  have cut₁ : ∃ w ∈ vMid P.X.B, cutPoint J.e c = dilation (Real.exp (J.e.sign * (D + P.off))) w := by
    obtain ⟨-, -, -, -, -, ⟨w, hw, e⟩, -⟩ := label_beyond (D := D) (H := H) hJ hP f.simple f.chord f.ok
    exact ⟨w, hw, hcp.trans e.symm⟩
  have shift : ∀ w : Sph, dilation (Real.exp (J.e.sign * (D - D₀)))
      (dilation (Real.exp (J.e.sign * (D₀ + P.off))) w) = dilation (Real.exp (J.e.sign * (D + P.off))) w := by
    intro w
    rw [dil_add]
    congr 2
    ring
  obtain ⟨w₀, hw₀, e₀⟩ := cut₀
  obtain ⟨w₁, hw₁, e₁⟩ := cut₁
  set a := c₀.cutTo J.e (cutOf J .redraw t D₀) with ha
  set g := farTail J .redraw c₀ D₀ t P with hg
  have gtr : g.trace = a.rev.run '' Icc 0 (a.rev.firstTime (extendedLevel J.e (D₀ + P.off + 10 * J.L))) :=
    N15_1.trace_part a.rev le_rfl (N2_9.firstTime_nonneg _ _) (N2_9.firstTime_le_one _ _)
  have gsub : g.trace ⊆ a.trace := by
    rw [gtr]
    rintro _ ⟨u, hu, rfl⟩
    have : a.rev.run u ∈ a.rev.trace :=
      ⟨u, ⟨hu.1, hu.2.trans (N2_9.firstTime_le_one _ _)⟩, rfl⟩
    rwa [N14_1.trace_rev_eq] at this
  have aways : a.trace ⊆ dilation (Real.exp (J.e.sign * (D₀ + P.off))) '' closure (⋃ r ∈ {r | Way P.X J.e r}, r.trace) := by
    rw [ha, eZ]
    exact tail_label hB f₀.chord f₀.simple uses
  have pre : IsPreconnected a.trace := by
    rw [ha, trace_cutTo_simple f₀.simple]
    exact isPreconnected_Icc.image _ ((N1_2.continuousOn_run _).mono
      (Icc_subset_Icc (N2_9.firstTime_nonneg _ _) le_rfl))
  have closed : IsClosed (extendedLevel J.e (D₀ + P.off + 10 * J.L)) := N14_1.isClosed_atLevel _
  have gfin : g.finish ∈ extendedLevel J.e (D₀ + P.off + 10 * J.L) := by
    have fin : g.finish = a.rev.run (a.rev.firstTime (extendedLevel J.e (D₀ + P.off + 10 * J.L))) :=
      N1_1J.part_finish _ _ _
    have far : J.e.turn (pt 0) ∈ a.trace := by
      rw [ha, trace_cutTo_simple f₀.simple]
      refine ⟨1, ⟨N2_9.firstTime_le_one _ _, le_rfl⟩, ?_⟩
      have h1 : (J.e.outward c₀).rev.run 1 = (J.e.outward c₀).start := rev_finish' (J.e.outward c₀)
      rw [h1]
      exact (outward_ends J.e f₀.chord).1
    have afin : a.finish ∈ a.trace := ⟨1, unitInterval.one_mem, rfl⟩
    have m := meets_level J.e pre afin far (d := D₀ + P.off + 10 * J.L) (d₁ := D₀ + P.off + J.L)
      (d₂ := D₀ + P.off + 20 * J.L) (by rw [e₀]; exact vMid_shallow J.e hB hA (by linarith) hw₀)
      (start_near J.e _) (by linarith) (by linarith)
    rw [fin]
    refine run_firstTime_closed closed ?_
    rwa [N14_1.trace_rev_eq]
  have a0 : a.rev.run 0 = a.finish := N1_1J.part_start _ _ _
  have τ0 : 0 ≤ a.rev.firstTime (extendedLevel J.e (D₀ + P.off + 10 * J.L)) := N2_9.firstTime_nonneg _ _
  have gsh : Disjoint g.trace (J.e.near (D₀ + P.off + 11 * J.L)) := by
    rw [disjoint_left, gtr]
    rintro _ ⟨v, hv, rfl⟩ hn
    have v1 : v ≤ 1 := hv.2.trans (N2_9.firstTime_le_one _ _)
    have C : IsPreconnected (a.rev.run '' Icc 0 v) :=
      isPreconnected_Icc.image _ ((N1_2.continuousOn_run _).mono (Icc_subset_Icc le_rfl v1))
    have m := meets_level J.e C (p := a.rev.run 0) (q := a.rev.run v) ⟨0, ⟨le_rfl, hv.1⟩, rfl⟩
      ⟨v, ⟨hv.1, le_rfl⟩, rfl⟩ (d := D₀ + P.off + 10 * J.L) (d₁ := D₀ + P.off + J.L)
      (d₂ := D₀ + P.off + 11 * J.L) (by rw [a0, e₀]; exact vMid_shallow J.e hB hA (by linarith) hw₀)
      hn (by linarith) (by linarith)
    obtain ⟨_, ⟨u, hu, rfl⟩, hl⟩ := m
    have first : a.rev.firstTime (extendedLevel J.e (D₀ + P.off + 10 * J.L)) ≤ u := by
      refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨⟨hu.1, hu.2.trans v1⟩, hl⟩)
      rintro y (rfl | ⟨hy, -⟩)
      · exact zero_le_one
      · exact hy.1
    have uv : u = v := le_antisymm hu.2 (hv.2.trans first)
    rw [uv] at hl
    obtain ⟨w, ew, nw⟩ := OffAProof.atLevel_turn hl
    rw [OffAProof.near_eq, mem_preimage, ew] at hn
    obtain ⟨y, hy, ey⟩ := hn
    rw [OnePoint.coe_injective ey, mem_ball_zero_iff, nw] at hy
    exact absurd (Real.exp_lt_exp.1 hy) (by linarith)
  have gdeep : g.trace ⊆ J.e.near (D₀ + P.off - 5 * J.L) := by
    refine gsub.trans (aways.trans ?_)
    rintro _ ⟨z, hz, rfl⟩
    have z4 : z ∈ J.e.near (-(5 * J.L)) := by
      refine closure_near_sub J.e (d' := -(4 * J.L)) (by linarith) (closure_mono (way_near hJ hP) hz)
    rw [near_up, show D₀ + P.off - 5 * J.L - (D₀ + P.off) = -(5 * J.L) by ring]
    exact z4
  have first : a.finish ∈ g.trace := by
    rw [gtr, ← a0]
    exact ⟨0, ⟨le_rfl, τ0⟩, rfl⟩
  set m := Real.exp (J.e.sign * (D - D₀)) with hm
  have back : ∀ (y : ℝ) (w : Sph), dilation (Real.exp (-y)) (dilation (Real.exp y) w) = w := fun y w => by
    have := undil (-y) w
    rwa [neg_neg] at this
  have lp : ∀ u, linkPoint P.X.B J.e (D + P.off) (dilation m a.finish) (cutPoint J.e c) u
      = dilation (Real.exp (J.e.sign * (D + P.off)))
        (vPoint P.X.B (vHeight P.X.B w₀) (vHeight P.X.B w₁) u) := by
    intro u
    unfold linkPoint gateHeight
    rw [e₀, hm, shift, e₁, back, back]
  have mid : ∀ w ∈ vMid P.X.B, (∀ y, vPoint P.X.B (vHeight P.X.B w) y 0 = w) ∧
      ∀ y, vPoint P.X.B y (vHeight P.X.B w) 1 = w := by
    intro w hw
    have wv : w ∈ P.X.B.v := by
      obtain ⟨z, ⟨hz, h0, -⟩, rfl⟩ := hw
      exact ⟨z, ⟨hz, h0⟩, rfl⟩
    exact vPoint_vHeight hB wv
  have lc : IsPreconnected (link P.X.B J.e (D + P.off) (dilation m a.finish) (cutPoint J.e c)) := by
    refine isPreconnected_Icc.image _ (Continuous.continuousOn ?_)
    have e : linkPoint P.X.B J.e (D + P.off) (dilation m a.finish) (cutPoint J.e c) = fun u =>
        dilation (Real.exp (J.e.sign * (D + P.off))) (vPoint P.X.B (vHeight P.X.B w₀) (vHeight P.X.B w₁) u) :=
      funext lp
    rw [e]
    refine (N17_2Rev.continuous_dilation (Real.exp_pos _)).comp ?_
    refine hB.1.comp_continuous (f := fun u : ℝ => (⟨0, max (-4) (min 4 ((1 - u) * vHeight P.X.B w₀
      + u * vHeight P.X.B w₁))⟩ : ℂ)) ?_ fun u => ⟨?_, ?_⟩
    · have e' : (fun u : ℝ => (⟨0, max (-4) (min 4 ((1 - u) * vHeight P.X.B w₀ + u * vHeight P.X.B w₁))⟩ : ℂ))
          = fun u : ℝ => ((max (-4) (min 4 ((1 - u) * vHeight P.X.B w₀ + u * vHeight P.X.B w₁)) : ℝ) : ℂ)
            * Complex.I := by
        funext u
        apply Complex.ext <;> simp
      rw [e']
      fun_prop
    · exact ⟨by norm_num, by norm_num⟩
    · exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  refine ⟨?_, gfin, gsh, gdeep, first, ?_, ?_, lc, ?_⟩
  · unfold closing
    rw [hP]
    rfl
  · rintro _ ⟨u, hu, rfl⟩
    rw [lp]
    exact ⟨_, vSeg_mid hB hw₀ hw₁ ⟨u, hu, rfl⟩, rfl⟩
  · rw [lp, (mid w₀ hw₀).1, e₀]
    exact (shift _).symm
  · rw [lp, (mid w₁ hw₁).2, e₁]

/-! ### The closing rays in the chart of the end -/

/-- A point of the closing ray moved to the height `D` lies on the ray from the end point under the angle
`dirOf`. -/
theorem ray_angle {J : Junction} {t : Side} {P : Piece} (hP : J.flank .redraw t = some P) {D : ℝ} {d : ℝ}
    (hl : (farTail J .redraw (x₀.c t) x₀.D₀ t P).finish ∈ extendedLevel J.e d) {y : Sph}
    (hy : y ∈ dilation (Real.exp (J.e.sign * (D - x₀.D₀))) ''
      endRay J.e (farTail J .redraw (x₀.c t) x₀.D₀ t P).finish) :
    ∃ k : ℝ, 0 ≤ k ∧
      y = J.e.turn (((k : ℂ) * Complex.exp ((dirOf J .redraw x₀ D t : ℂ) * Complex.I) : ℂ) : Sph) := by
  set f := (farTail J .redraw (x₀.c t) x₀.D₀ t P).finish with hf
  obtain ⟨w, ew, nw⟩ := OffAProof.atLevel_turn hl
  set Δ := D - x₀.D₀ with hΔ
  have mv : ∀ z : ℂ, dilation (Real.exp (J.e.sign * Δ)) (J.e.turn (z : Sph))
      = J.e.turn (((Real.exp (-Δ) : ℂ) * z : ℂ) : Sph) := by
    intro z
    have h := OffAProof.turn_dil J.e Δ (J.e.turn (z : Sph))
    rw [OffAProof.turn_turn'] at h
    have h' := congrArg J.e.turn h
    rw [OffAProof.turn_turn'] at h'
    exact h'
  have θ : dirOf J .redraw x₀ D t = Complex.arg w := by
    have e1 : dirOf J .redraw x₀ D t
        = Complex.arg (value (J.e.turn (dilation (Real.exp (J.e.sign * Δ)) f))) := by
      unfold dirOf
      rw [hP]
    have e2 : f = J.e.turn (w : Sph) := by rw [← ew, OffAProof.turn_turn']
    rw [e1, e2, mv, OffAProof.turn_turn']
    exact Complex.arg_real_mul w (Real.exp_pos _)
  obtain ⟨_, ⟨r, rfl⟩, rfl⟩ := hy
  refine ⟨Real.exp (-Δ) * ((r : ℝ) * ‖w‖), mul_nonneg (Real.exp_pos _).le (mul_nonneg r.2.1 (norm_nonneg _)), ?_⟩
  have e3 : dilation (r : ℝ) (J.e.turn f) = ((((r : ℝ) : ℂ) * w : ℂ) : Sph) := by
    rw [ew]
    rfl
  change dilation (Real.exp (J.e.sign * Δ)) (J.e.turn (dilation (r : ℝ) (J.e.turn f))) = _
  rw [e3, mv, θ]
  congr 2
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
  push_cast
  ring

/-! ### Deep at the first end -/

/-- The level beyond which only the closing rays are seen at the first end. -/
def deepLevel (J₀ J₁ : Junction) (x : MidChord) : ℝ :=
  max (x.D₀ + 20 * J₀.L) (20 * J₁.L - x.D₁)

/-- Everything else is shallower than `deepLevel`. -/
structure Deep (J₀ J₁ : Junction) (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (x₀ x : MidChord)
    (b : Bridge J₀ .redraw x) (q : Sph) : Prop where
  beyond : ∀ t, q ∉ Choice.beyond J₀ .redraw x t
  area : q ∉ up J₀ .redraw x '' (J₀.box .redraw).F.box.area
  cross : q ∉ up J₀ .redraw x '' (x.cross J₀ .redraw).trace
  arm : ∀ s, q ∉ b.arm s
  gates : ∀ i, q ∉ closure (phys (x.key J₀ J₁ .redraw) i '' withRails)
  near : q ∈ J₀.e.near (x.height₀ J₀ .redraw - 5 * J₀.L)
  other : ∀ t, q ∉ closing J₁ .redraw (x₀.c t) x₀.D₁ x.D₁ t ((trim J₀ J₁ .redraw x).2.1 t)
  own : ∀ t, q ∈ closing J₀ .redraw (x₀.c t) x₀.D₀ x.D₀ t ((trim J₀ J₁ .redraw x).2.1 t) →
    ∃ P, J₀.flank .redraw t = some P ∧ q ∈ dilation (Real.exp (J₀.e.sign * (x.D₀ - x₀.D₀))) ''
        endRay J₀.e (farTail J₀ .redraw (x₀.c t) x₀.D₀ t P).finish ∧
      (farTail J₀ .redraw (x₀.c t) x₀.D₀ t P).finish ∈ extendedLevel J₀.e (x₀.D₀ + P.off + 10 * J₀.L)

theorem parts₀ (St : Setting J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ phys W S x₀)
    (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) {t : Side} {P : Piece}
    (hP : J₀.flank .redraw t = some P) :
    Parts J₀ t P (x₀.c t) ((trim J₀ J₁ .redraw x).2.1 t) x₀.D₀ x.D₀ :=
  parts St.ends.ok₀ hP (flankAt₀ St.base St.simple t) (flankAt₀ ok hs t)
    (cutPoint_trim St.ends St.allows₀ St.allows₁ ok hs t).1

theorem parts₁ (St : Setting J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ phys W S x₀)
    (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) {t : Side} {P : Piece}
    (hP : J₁.flank .redraw t = some P) :
    Parts J₁ t P (x₀.c t) ((trim J₀ J₁ .redraw x).2.1 t) x₀.D₁ x.D₁ :=
  parts St.ends.ok₁ hP (flankAt₁ St.base St.simple t) (flankAt₁ ok hs t)
    (cutPoint_trim St.ends St.allows₀ St.allows₁ ok hs t).2

theorem closing_none {J : Junction} {t : Side} (hP : J.flank .redraw t = none) (c₀ c : Curve) (D₀ D : ℝ) :
    closing J .redraw c₀ D₀ D t c = ∅ := by
  unfold closing
  rw [hP]

/-- The closing of a flank at the first end stays within five label lengths behind the box. -/
theorem closing_near (St : Setting J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ phys W S x₀)
    (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (t : Side) :
    closing J₀ .redraw (x₀.c t) x₀.D₀ x.D₀ t ((trim J₀ J₁ .redraw x).2.1 t) ⊆
      J₀.e.near (x.height₀ J₀ .redraw - 5 * J₀.L) := by
  have hJ := St.ends.ok₀
  have pos := hJ.pos
  cases hP : J₀.flank .redraw t with
  | none =>
    rw [closing_none hP]
    exact empty_subset _
  | some P =>
    have p := parts₀ St ok hs hP
    obtain ⟨-, hB, hA, -⟩ := flank_facts hJ hP
    have le := off_le hJ hP
    have eH : x.height₀ J₀ .redraw = x.D₀ + (J₀.box .redraw).off := rfl
    have lvl : x.height₀ J₀ .redraw - 5 * J₀.L ≤ x.D₀ + P.off - 5 * J₀.L := by linarith
    refine Subset.trans ?_ (near_mono J₀.e lvl)
    have mv : ∀ z, z ∈ J₀.e.near (x₀.D₀ + P.off - 5 * J₀.L) →
        dilation (Real.exp (J₀.e.sign * (x.D₀ - x₀.D₀))) z ∈ J₀.e.near (x.D₀ + P.off - 5 * J₀.L) := by
      intro z hz
      rw [near_up, show x.D₀ + P.off - 5 * J₀.L - (x.D₀ - x₀.D₀) = x₀.D₀ + P.off - 5 * J₀.L by ring]
      exact hz
    rw [p.eq]
    refine union_subset ?_ (p.link_sub.trans ?_)
    · rintro _ ⟨z, hz | hz, rfl⟩
      · exact mv z (p.deep hz)
      · refine mv z (endRay_near J₀.e ?_ hz)
        exact near_mono J₀.e (by linarith) (level_near J₀.e (d' := x₀.D₀ + P.off + 9 * J₀.L) (by linarith) p.level)
    · rintro _ ⟨z, hz, rfl⟩
      have za : z ∈ P.X.B.area := by
        obtain ⟨y, hy, rfl⟩ := hz
        exact ⟨y, hy.1, rfl⟩
      rw [near_up, show x.D₀ + P.off - 5 * J₀.L - (x.D₀ + P.off) = -(5 * J₀.L) by ring]
      exact box_near J₀.e hB hA (by linarith) za

/-- The closing of a flank at the other end lies in the hull of that end. -/
theorem closing_other (St : Setting J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ phys W S x₀)
    (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (t : Side) :
    closing J₁ .redraw (x₀.c t) x₀.D₁ x.D₁ t ((trim J₀ J₁ .redraw x).2.1 t) ⊆ hull J₁ .redraw x.D₁ := by
  cases hP : J₁.flank .redraw t with
  | none =>
    rw [closing_none hP]
    exact empty_subset _
  | some P =>
    refine (closing_behind St.ends.ok₁ hP (flankAt₁ St.base St.simple t) (flankAt₁ ok hs t)
      (cutPoint_trim St.ends St.allows₀ St.allows₁ ok hs t).2).trans (union_subset ?_ subset_union_left)
    exact (subset_iUnion (fun t => behind J₁ .redraw t x.D₁) t).trans subset_union_right

/-- A closing at the other end is nowhere near the first end. -/
theorem closing_other_far (St : Setting J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ phys W S x₀)
    (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (t : Side) {q : Sph} {δ : ℝ}
    (hδ : 20 * J₁.L - x.D₁ ≤ δ) (hq : q ∈ J₀.e.near δ) :
    q ∉ closing J₁ .redraw (x₀.c t) x₀.D₁ x.D₁ t ((trim J₀ J₁ .redraw x).2.1 t) := by
  have hJ := St.ends.ok₁
  have pos := hJ.pos
  have ne : J₁.e ≠ J₀.e := St.ends.other.symm
  cases hP : J₁.flank .redraw t with
  | none =>
    rw [closing_none hP]
    exact notMem_empty _
  | some P =>
    intro h
    have p0 := (((off_bounds hJ .redraw).2.2 t P hP).1).1
    refine notMem_far ne (b := x.D₁ - 5 * J₁.L) (by linarith) hq ?_
    rcases closing_behind hJ hP (flankAt₁ St.base St.simple t) (flankAt₁ ok hs t)
      (cutPoint_trim St.ends St.allows₀ St.allows₁ ok hs t).2 h with h | h
    swap
    · exact closure_mono (near_mono J₁.e (by linarith)) h
    obtain ⟨-, hB, hA, -⟩ := flank_facts hJ hP
    unfold behind at h
    rw [hP] at h
    obtain ⟨w, hw | hw, rfl⟩ := h
    · have wa : w ∈ P.X.B.area := by
        obtain ⟨z, hz, rfl⟩ := hw
        exact ⟨z, hz.1, rfl⟩
      refine subset_closure ?_
      rw [near_up, show x.D₁ - 5 * J₁.L - (x.D₁ + P.off) = -(5 * J₁.L) - P.off by ring]
      exact box_near J₁.e hB hA (by linarith) wa
    · have gc : Continuous (dilation (Real.exp (J₁.e.sign * (x.D₁ + P.off)))) :=
        N17_2Rev.continuous_dilation (Real.exp_pos _)
      refine closure_mono ?_ (image_closure_subset_closure_image gc ⟨w, hw, rfl⟩)
      rintro _ ⟨z, hz, rfl⟩
      rw [near_up]
      exact near_mono J₁.e (by linarith) (way_near hJ hP hz)

theorem deep (St : Setting J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ phys W S x₀)
    (ok : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (b : Bridge J₀ .redraw x) {q : Sph}
    (hq : q ∈ J₀.e.near (deepLevel J₀ J₁ x)) : Deep J₀ J₁ phys x₀ x b q := by
  have hJ := St.ends.ok₀
  have pos := hJ.pos
  set δ := deepLevel J₀ J₁ x with hδ
  have δ0 : x.D₀ + 20 * J₀.L ≤ δ := le_max_left _ _
  have δ1 : 20 * J₁.L - x.D₁ ≤ δ := le_max_right _ _
  obtain ⟨-, -, eB, -, hA, bv, -⟩ := box_facts hJ (κ := .redraw) trivial
  set B := (J₀.box .redraw).F.box with hBdef
  have bB : B.valid := bv.1
  have hA' : B.area ⊆ band 0 (J₀.L / 2) := eB.symm ▸ hA
  have o0 := (off_bounds hJ .redraw).1.1
  have o1 := (off_bounds hJ .redraw).1.2
  have eH : x.height₀ J₀ .redraw = x.D₀ + (J₀.box .redraw).off := rfl
  have area : q ∉ up J₀ .redraw x '' B.area := by
    rintro ⟨z, hz, rfl⟩
    exact area_shallow J₀.e bB hA' (d := x.height₀ J₀ .redraw) (d' := δ) (by linarith) hz hq
  have beyondq : ∀ t, q ∉ beyond J₀ .redraw x t := by
    intro t h
    have f := flankAt₀ ok hs t
    cases hP : J₀.flank .redraw t with
    | none =>
      obtain ⟨τ, -, -, -, e, dj⟩ := wall_beyond (D := x.D₀) hP f.simple f.chord
      unfold beyond at h
      rw [e] at h
      have dp := ((off_bounds hJ .redraw).2.1 x.D₀).1
      exact disjoint_left.1 dj h (near_mono J₀.e (by linarith) hq)
    | some P =>
      have p1 := (((off_bounds hJ .redraw).2.2 t P hP).1).2
      exact disjoint_left.1 (label_far (D := x.D₀) (H := x.height₀ J₀ .redraw) hJ hP f.simple f.chord f.ok) h
        (near_mono J₀.e (by linarith) hq)
  have cross : q ∉ up J₀ .redraw x '' (x.cross J₀ .redraw).trace := by
    rintro ⟨z, hz, rfl⟩
    have cr : N11_4R.Crosses B (x.cross J₀ .redraw) := bv.2.2.2.2.2.2.2.1 _ ok.front.2.2.1
    obtain ⟨y, hy, rfl⟩ := cr.2.2.2 hz
    refine area ⟨_, ⟨y, ?_, rfl⟩, rfl⟩
    exact ⟨⟨hy.2.1.trans' (by norm_num), hy.2.2.trans (by norm_num)⟩, hy.1.2.le.trans (by norm_num)⟩
  have shallowD : ∀ {P : Piece} {t : Side}, J₀.flank .redraw t = some P →
      q ∉ dilation (Real.exp (J₀.e.sign * (x.D₀ + P.off))) '' P.X.B.area := by
    rintro P t hP ⟨z, hz, rfl⟩
    obtain ⟨-, hB, hAP, -⟩ := flank_facts hJ hP
    have p1 := (((off_bounds hJ .redraw).2.2 t P hP).1).2
    exact area_shallow J₀.e hB hAP (d := x.D₀ + P.off) (d' := δ) (by linarith) hz hq
  have arm : ∀ s, q ∉ b.arm s := by
    intro s h
    rcases h with (h | h) | h
    · obtain ⟨y, ⟨ζ, hζ, rfl⟩, rfl⟩ := h
      have m := (convex_roomStart.segment_subset b.start (b.face s).1) hζ
      refine area ⟨_, ?_, rfl⟩
      rw [eB]
      exact ⟨ζ, roomStart_frame m, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := h
      have sh := (b.level s hy).2
      refine sh (subset_closure ?_)
      have := (near_up J₀.e x.D₀ δ y).1 hq
      exact near_mono J₀.e (by linarith) this
    · obtain ⟨P, hP, y, ⟨ζ, hζ, rfl⟩, rfl⟩ := mem_iUnion₂.1 h
      obtain ⟨hz, hx, -⟩ := b.tie s P hP
      have m := (convex_roomStart.segment_subset hz hx) hζ
      exact shallowD hP ⟨_, ⟨ζ, roomStart_frame m, rfl⟩, rfl⟩
  have gates : ∀ i, q ∉ closure (phys (x.key J₀ J₁ .redraw) i '' withRails) := by
    intro i h
    refine disjoint_left.1 (St.closed x ok hs i) h (Or.inl (Or.inl (subset_closure ?_)))
    exact near_mono J₀.e (by linarith) hq
  have nearq : q ∈ J₀.e.near (x.height₀ J₀ .redraw - 5 * J₀.L) := near_mono J₀.e (by linarith) hq
  refine ⟨beyondq, area, cross, arm, gates, nearq, fun t => closing_other_far St ok hs t δ1 hq, ?_⟩
  intro t h
  cases hP : J₀.flank .redraw t with
  | none =>
    rw [closing_none hP] at h
    exact h.elim
  | some P =>
    have p := parts₀ St ok hs hP
    have p1 := (((off_bounds hJ .redraw).2.2 t P hP).1).2
    refine ⟨P, rfl, ?_, p.level⟩
    rw [p.eq, image_union] at h
    rcases h with (h | h) | h
    · obtain ⟨z, hz, rfl⟩ := h
      rw [near_up] at hq
      exact absurd (near_mono J₀.e (by linarith) hq) (disjoint_left.1 p.shallow hz)
    · exact h
    · obtain ⟨z, hz, rfl⟩ := p.link_sub h
      have za : z ∈ P.X.B.area := by
        obtain ⟨y, hy, rfl⟩ := hz
        exact ⟨y, hy.1, rfl⟩
      exact (shallowD hP ⟨z, za, rfl⟩).elim

end Choice

end IGBlueprint.Lib.N11_4
