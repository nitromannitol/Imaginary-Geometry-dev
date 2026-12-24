import IGBlueprint.Lib.N14_1FinTrcMea

/-!
# The step `LeftIn`: cuts and records by times

`Cross E F S T`: the path `F` meets the line `w` of the box `E` first at the time `T`, and before that the line `v` last at
the time `S`. Then the pieces of every stretch of `F` around `[S, T]` are stretches of `F`. `pic n e x`: the path of the
picture of the window. `reading_seg`: the central record is a stretch of the curve.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrcInn
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N11_3Fin

attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- The path meets `w` first at the time `T`, and before that `v` last at the time `S`. -/
structure Cross (E : EndBox) (F : ℝ → Sph) (S T : ℝ) : Prop where
  S0 : 0 ≤ S
  ST : S ≤ T
  T1 : T ≤ 1
  w : F T ∈ E.w
  w_off : ∀ s ∈ Ico 0 T, F s ∉ E.w
  v : F S ∈ E.v
  v_off : ∀ s ∈ Ioc S T, F s ∉ E.v

variable {E : EndBox} {F : ℝ → Sph} {S T a b : ℝ}

/-- **The pieces of a stretch.** -/
theorem Cross.pieces (h : Cross E F S T) (hE : E.valid) (hF : ContinuousOn F I) (ha : 0 ≤ a) (haS : a ≤ S) (hTb : T ≤ b)
    (hb : b ≤ 1) : E.toW (seg F a b) = seg F a T ∧ E.crossing (seg F a b) = seg F S T ∧ E.toV (seg F a b) = seg F a S ∧
      E.fromW (seg F a b) = seg F T b ∧ E.fromV (seg F a b) = seg F S b := by
  have hS1 := h.ST.trans h.T1
  have iT : T ∈ I := ⟨h.S0.trans h.ST, h.T1⟩
  have iS : S ∈ I := ⟨h.S0, hS1⟩
  have ia : a ∈ I := ⟨ha, haS.trans hS1⟩
  have ib : b ∈ I := ⟨iT.1.trans hTb, hb⟩
  have haT : a ≤ T := haS.trans h.ST
  obtain ⟨x, hx, ex, hx'⟩ := lin_mem' (a := a) (b := b) (s := T) ⟨haT, hTb⟩
  obtain ⟨y, hy, ey, hy'⟩ := lin_mem (a := a) (b := T) (s := S) ⟨haS, h.ST⟩
  obtain ⟨z, hz, ez, -⟩ := lin_mem' (a := a) (b := b) (s := S) ⟨haS, h.ST.trans hTb⟩
  have e1 : E.toW (seg F a b) = seg F a T := by
    unfold EndBox.toW
    rw [seg_through_eq hF ia ib (w_closed hE) hx (fun r hr hrx => h.w_off _ ⟨?_, hx' r hr hrx⟩) (by rw [← ex]; exact h.w), ← ex]
    exact ha.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 (haT.trans hTb)) hr.1))
  have e2 : (E.toW (seg F a b)).rev.through E.v = seg F T S := by
    rw [e1, seg_rev hF ia iT, seg_through_eq hF iT ia (v_closed hE) hy (fun r hr hry => h.v_off _ ⟨hy' r hr hry, ?_⟩)
      (by rw [← ey]; exact h.v), ← ey]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 haT) hr.1)
  have e3 : E.crossing (seg F a b) = seg F S T := by
    unfold EndBox.crossing; rw [e2, seg_rev hF iT iS]
  have e4 : E.toV (seg F a b) = seg F a S := by
    unfold EndBox.toV
    rw [e3, seg_rev hF iS iT, e1, seg_rev hF ia iT, ey, seg_after hF iT ia hy, ← ey, seg_rev hF iS ia]
  refine ⟨e1, e3, e4, ?_, ?_⟩
  · unfold EndBox.fromW
    rw [e1, ex, seg_after hF ia ib hx, ← ex]
  · unfold EndBox.fromV
    rw [e4, ez, seg_after hF ia ib hz, ← ez]

/-! ### The path of the picture -/

/-- The path of the picture of the window at the end `e`. -/
def pic (n : ℕ) (e : End) (x : Curve) : ℝ → Sph := match e with
  | .bottom => fun t => N10_9Fin.dl (lev n .bottom) (x.run t)
  | .top => fun t => antiExchange (N10_9Fin.dl (lev n .top) (x.run (1 - t)))

/-- The time of the curve at a time of the picture. -/
def tm (e : End) (t : ℝ) : ℝ := match e with
  | .bottom => t
  | .top => 1 - t

theorem dl_cont (h : ℝ) : Continuous (N10_9Fin.dl h) := N10_9Fin.dil_cont h

/-- The other end. -/
def oth (e : End) : End := match e with
  | .bottom => .top
  | .top => .bottom

theorem pic_cont (n : ℕ) (e : End) (x : Curve) : Continuous (pic n e x) := by
  have h := N17_2Window.continuous_run x
  cases e
  · exact (dl_cont _).comp h
  · exact continuous_anti.comp ((dl_cont _).comp (h.comp (by fun_prop)))

theorem map_seg {f : SphereMap} (hf : Continuous f) (hF : ContinuousOn F I) (ha : a ∈ I) (hb : b ∈ I) :
    (seg F a b).map f = seg (f ∘ F) a b := N5_2.map_ofFun (seg_cont hF ha hb) hf

theorem cen_bottom (n : ℕ) (x : Curve) (ha : a ∈ I) (hb : b ∈ I) :
    cen n .bottom (seg x.run a b) = seg (pic n .bottom x) a b := map_seg (dl_cont _) (run_cont x) ha hb

theorem cen_top (n : ℕ) (x : Curve) (ha : a ∈ I) (hb : b ∈ I) :
    cen n .top (seg x.run a b) = seg (pic n .top x) (1 - b) (1 - a) := by
  show (((seg x.run a b).map (N10_9Fin.dl (lev n .top))).map antiExchange).rev = _
  have h1 : ContinuousOn (N10_9Fin.dl (lev n .top) ∘ x.run) I := (dl_cont _).comp_continuousOn (run_cont x)
  rw [map_seg (dl_cont _) (run_cont x) ha hb, map_seg continuous_anti h1 ha hb,
    seg_rev (continuous_anti.comp_continuousOn h1) ha hb]
  refine N17_2Chart.ofFun_congr fun u => ?_
  show antiExchange (N10_9Fin.dl _ (x.run (b + (a - b) * u))) = antiExchange (N10_9Fin.dl _ (x.run (1 - (1 - b + (1 - a - (1 - b)) * u))))
  congr 3; ring

theorem cen_eq (n : ℕ) (e : End) (x : Curve) : cen n e x = seg (pic n e x) 0 1 := by
  cases e
  · conv_lhs => rw [seg_run x]
    exact cen_bottom n x I0 I1
  · conv_lhs => rw [seg_run x]
    rw [cen_top n x I0 I1, sub_self, sub_zero]

theorem unc_cen (n : ℕ) (e : End) (c : Curve) : unc n e (cen n e c) = c := by
  have hd : ∀ h : ℝ, ∀ p, N10_9Fin.dl (-h) (N10_9Fin.dl h p) = p := N10_9Fin.dl_neg
  have hr := run_cont c
  have hc := dl_cont (lev n e)
  have h1 : ContinuousOn (N10_9Fin.dl (lev n e) ∘ c.run) I := hc.comp_continuousOn hr
  conv_lhs => rw [seg_run c]
  conv_rhs => rw [seg_run c]
  cases e
  · show ((seg c.run 0 1).map (N10_9Fin.dl _)).map (N10_9Fin.dl _) = _
    rw [map_seg hc hr I0 I1, map_seg (dl_cont _) h1 I0 I1]
    exact N17_2Chart.ofFun_congr fun u => hd _ _
  · show (((((seg c.run 0 1).map (N10_9Fin.dl _)).map antiExchange).rev.map antiExchange).rev).map (N10_9Fin.dl _) = _
    have h2 := continuous_anti.comp_continuousOn h1
    have h3 := continuous_anti.comp_continuousOn h2
    rw [map_seg hc hr I0 I1, map_seg continuous_anti h1 I0 I1, seg_rev h2 I0 I1, map_seg continuous_anti h2 I1 I0,
      seg_rev h3 I1 I0, map_seg (dl_cont _) h3 I0 I1]
    refine N17_2Chart.ofFun_congr fun u => ?_
    show N10_9Fin.dl _ (antiExchange (antiExchange (N10_9Fin.dl _ (c.run _)))) = c.run _
    rw [anti_anti, hd]

/-! ### The record -/

/-- **The central record is a stretch of the curve**, and so are its pictures. -/
theorem reading_seg {n : ℕ} {G : End → EndBox} (hG : ∀ e, (G e).valid) {x : Curve} {S T : End → ℝ}
    (h : ∀ e, Cross (G e) (pic n e x) (S e) (T e)) (h1 : S .bottom + T .top ≤ 1) (h2 : T .bottom + S .top ≤ 1) :
    reading n G x = seg x.run (S .bottom) (1 - S .top) ∧ ∀ e, cen n e (reading n G x) = seg (pic n e x) (S e) (1 - S (oth e)) := by
  have b0 := (h .bottom).S0
  have b1 := (h .bottom).ST
  have b2 := (h .bottom).T1
  have t0 := (h .top).S0
  have t1 := (h .top).ST
  have t2 := (h .top).T1
  have ib : S .bottom ∈ I := ⟨b0, b1.trans b2⟩
  have it : 1 - S .top ∈ I := ⟨by linarith, by linarith⟩
  have e1 : cut n (G .bottom) .bottom x = seg x.run (S .bottom) 1 := by
    unfold cut
    rw [cen_eq, ((h .bottom).pieces (hG _) (pic_cont _ _ _).continuousOn le_rfl b0 b2 le_rfl).2.2.2.2,
      ← cen_bottom n x ib I1, unc_cen]
  have e2 : reading n G x = seg x.run (S .bottom) (1 - S .top) := by
    unfold reading
    rw [e1]
    unfold cut
    rw [cen_top n x ib I1, sub_self, ((h .top).pieces (hG _) (pic_cont _ _ _).continuousOn le_rfl t0 (by linarith)
      (by linarith)).2.2.2.2]
    have := cen_top n x ib it
    rw [sub_sub_cancel] at this
    rw [← this, unc_cen]
  refine ⟨e2, fun e => ?_⟩
  rw [e2]
  cases e
  · exact cen_bottom n x ib it
  · have := cen_top n x ib it
    rwa [sub_sub_cancel] at this

end IGBlueprint.Lib.N14_1FinTrcInn
