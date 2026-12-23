import IGBlueprint.Lib.N11_4RokCut

/-!
# Node 11.4: the arrival chord between two shields, after a departure and a middle arc

`arr_redraw`: all clauses of `ArrChord.OK` at `.redraw` from the clauses of the middle chord (`MidChord.OK` at `.redraw`), the arc and the gate, and
the slit near the end is that of the arc. The proof is that of `S2_N11_4ProtectedArr.arr_of_two` (shape `.free`); there the flanks are the two rays, here
they are any flanks: the arc runs in the domain (`hrun`), and that is all which was used of the rays.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Rok

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Protected IGBlueprint.Lib.N11_4Gate
open IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.LiftedFuture IGBlueprint.Lib.N16_1Fin
open IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Arr IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Rgd

theorem flanks_closed (c : Side → Curve) : IsClosed (⋃ t, (c t).trace) := by
  have e : (⋃ t, (c t).trace) = (c .left).trace ∪ (c .right).trace := by
    refine Subset.antisymm (iUnion_subset fun t => ?_)
      (union_subset (subset_iUnion (fun t => (c t).trace) _) (subset_iUnion (fun t => (c t).trace) _))
    cases t
    exacts [subset_union_left, subset_union_right]
  rw [e]
  exact (N4_1.isCompact_trace _).isClosed.union (N4_1.isCompact_trace _).isClosed

/-- **The arrival chord from the middle chord, the arc and the gate**, between two shields. -/
theorem arr_redraw {J₀ J₁ : Junction} (hE : MidChord.Ends J₀ J₁) (hbot : J₀.e = .bottom)
    (htop : J₁.e = .top) {x : MidChord} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ}
    {B₀ : ℝ} (hx : x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀) (hρ : ∀ s q, ρ s q = r₁ s) (hys : x.P.Simple) (hy0 : x.P.start ∉ half)
    {R : ℝ} (hR : ∀ q ∈ x.P.trace, ∃ z : ℂ, q = pt z ∧ ‖z‖ ≤ R)
    (hfar : R < Real.exp (x.height₁ J₁ .redraw - 20 * J₁.L))
    {m y : Curve} (hms : m.Simple) (hm0 : m.start = x.d.launch) (hrun : ∀ s ∈ Ioc (0 : ℝ) 1, m.run s ∈ x.d.region)
    (hbase : ∀ p ∈ closure half, x.d.f p = x.d.launch → p = pt 0)
    (hcen : startIn (J₁.box .redraw).K J₁.e (20 * J₁.L) (15 * J₁.L)
      (zoomEnd J₁.e (x.height₁ J₁ .redraw) m.rev))
    (hcr : (zoomEnd J₁.e (x.height₁ J₁ .redraw) m.rev).through (J₁.box .redraw).F.box.w ∈ (J₁.box .redraw).F.K)
    (hct : Disjoint ((J₁.box .redraw).F.box.fromW (zoomEnd J₁.e (x.height₁ J₁ .redraw) m.rev)).trace
      ((J₁.box .redraw).F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2}))
    (G : GateBy (zoomData J₁.e (x.height₁ J₁ .redraw) x.d) (J₁.box .redraw).F.box.v
      (zoomEnd J₁.e (x.height₁ J₁ .redraw) m) y) :
    ArrChord.OK J₁ .redraw ⟨x.D₁, zoomData J₁.e (-(x.height₁ J₁ .redraw))
        (slit (zoomData J₁.e (x.height₁ J₁ .redraw) x.d) y), x.c, x.P.join m⟩ r₁ N₀ B₀ ∧
      J₁.nearSlit (x.height₁ J₁ .redraw) (x.P.join m) = J₁.nearSlit (x.height₁ J₁ .redraw) m := by
  have hFc := flanks_closed x.c
  set h : ℝ := x.height₁ J₁ .redraw with hh
  have hsign : J₁.e.sign = 1 := by rw [htop]; rfl
  set dil : SphereMap := dilation (Real.exp (-(J₁.e.sign * h))) with hdil
  have hdilc : Continuous dil := cont_zoom J₁.e h
  have hdili : Function.Injective dil := inj_zoom J₁.e h
  have hL : 0 < J₁.L := hE.ok₁.pos
  -- the box
  have hV : N11_4R.boxValid (J₁.box .redraw).F J₁.N J₁.H := (hE.ok₁.models.midBox J₁.i).valid
  have hbox : (J₁.box .redraw).F.box = (J₁.A.mid J₁.i).B := (hE.ok₁.models.midBox J₁.i).box
  have hBv : (J₁.box .redraw).F.box.valid := hV.1
  have hvc : IsClosed (J₁.box .redraw).F.box.v := v_closed hBv
  have hwc : IsClosed (J₁.box .redraw).F.box.w := w_closed hBv
  have hva : (J₁.box .redraw).F.box.v ⊆ (J₁.box .redraw).F.box.area := image_mono fun _ h => h.1
  have hah : (J₁.box .redraw).F.box.area ⊆ half := hBv.2.2
  have harea : ∀ q ∈ (J₁.box .redraw).F.box.area, ¬ low (-(20 * J₁.L)) q := by
    intro q hq hl
    rw [hbox] at hq
    refine ((hE.ok₁.valid.1 J₁.i).2.1 hq).2 ?_
    rcases hl with hl | ⟨h1, h2⟩
    · exact Or.inl hl
    · exact Or.inr ⟨h1, lt_trans h2 (by linarith)⟩
  have hfarn : ∀ q, low (-(20 * J₁.L)) q → ∀ M : ℝ, M ≤ 20 * J₁.L → q ∉ J₁.e.near (-M) := by
    intro q hq M hM
    rw [htop]
    exact far_near hq hM
  have hyfar : ∀ q ∈ x.P.trace, low (-(20 * J₁.L)) (dil q) := by
    intro q hq
    obtain ⟨w, rfl, hw⟩ := hR q hq
    have e : dil (pt w) = pt ((Real.exp (-h) : ℂ) * w) := by
      rw [hdil, hsign, one_mul]; rfl
    rw [e]
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [mul_zero]; exact Or.inl rfl
    refine Or.inr ⟨N15_1.pt_ne_pole _, ?_⟩
    show Real.log ‖(Real.exp (-h) : ℂ) * w‖ < -(20 * J₁.L)
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.log_mul (Real.exp_pos _).ne' hn.ne', Real.log_exp]
    have := (Real.log_lt_iff_lt_exp hn).2 (hw.trans_lt hfar)
    linarith
  -- the path as one function
  have hab : x.P.finish = m.start := by rw [hm0, hx.tip]
  set Φ : ℝ → Sph := N1_1J.joinF x.P m with hΦd
  have hΦc : Continuous Φ := N1_1J.continuous_joinF hab
  have hΦ : ContinuousOn Φ unitInterval := hΦc.continuousOn
  have hΦ0 : ∀ s : ℝ, s ≤ 1 / 2 → Φ s = x.P.run (2 * s) := fun s hs => ite_eq_left hs
  have hΦ1 : ∀ s : ℝ, 1 / 2 ≤ s → Φ s = m.run (2 * s - 1) := by
    intro s hs
    rcases lt_or_eq_of_le hs with hlt | rfl
    · exact ite_eq_right (not_le.2 hlt)
    · rw [hΦ0 _ le_rfl, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
      exact hab
  have h12 : (1 / 2 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
  have ey : seg Φ 0 (1 / 2) = x.P := by
    refine Eq.trans ?_ (N42_1Fin.ofFun_run x.P)
    refine N5_2.ofFun_congr fun s hs => ?_
    rw [hΦ0 _ (by linarith [hs.2])]
    congr 1; ring
  have em : seg Φ (1 / 2) 1 = m := by
    refine Eq.trans ?_ (N42_1Fin.ofFun_run m)
    refine N5_2.ofFun_congr fun s hs => ?_
    rw [hΦ1 _ (by linarith [hs.1])]
    congr 1; ring
  have ej : x.P.join m = seg Φ 0 1 := by rw [seg_all]; rfl
  set H : ℝ → Sph := fun s => dil (Φ s) with hHd
  have hH : ContinuousOn H unitInterval := hdilc.comp_continuousOn hΦ
  have hmap : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, zoomEnd J₁.e h (seg Φ a b) = seg H a b :=
    fun a ha b hb => N11_1FinFin.map_path (N11_3Fin.seg_cont hΦ ha hb) hdilc.continuousOn
  have eback : zoomEnd J₁.e h (x.P.join m).rev = seg H 1 0 := by
    rw [ej, seg_rev hΦ I0 I1, hmap 1 I1 0 I0]
  have emr : zoomEnd J₁.e h m.rev = seg H 1 (1 / 2) := by
    conv_lhs => rw [← em]
    rw [seg_rev hΦ h12 I1, hmap 1 I1 _ h12]
  have ezm : zoomEnd J₁.e h m = seg H (1 / 2) 1 := by
    conv_lhs => rw [← em]
    rw [hmap _ h12 1 I1]
  have hy12 : ∀ s ∈ Icc (0 : ℝ) (1 / 2), Φ s ∈ x.P.trace := fun s hs => by
    rw [hΦ0 s hs.2]
    exact ⟨2 * s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
  have hHfar : ∀ s ∈ Icc (0 : ℝ) (1 / 2), low (-(20 * J₁.L)) (H s) := fun s hs => hyfar _ (hy12 s hs)
  -- the domain of the middle chord
  have hlaunchy : x.d.launch ∈ x.P.trace := by
    rw [hx.tip]
    exact ⟨1, I1, rfl⟩
  have hmne : ∀ s ∈ unitInterval, s ≠ 0 → m.run s ≠ x.d.launch := by
    intro s hs hs0 e
    exact hs0 (hms hs I0 (e.trans hm0.symm))
  have hmfy : m.finish ∉ x.P.trace := fun hc => (region_sub hx.region (hrun 1 ⟨one_pos, le_rfl⟩)).2 (Or.inr hc)
  have hmy : ∀ q ∈ m.trace, q ∈ x.P.trace → q = x.d.launch := by
    rintro _ ⟨s, hs, rfl⟩ hc
    rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0]; exact hm0
    · exact absurd (Or.inr hc) (region_sub hx.region (hrun s ⟨h0, hs.2⟩)).2
  -- the new chart
  set dA : ChordData := zoomData J₁.e (-h)
    (slit (zoomData J₁.e h x.d) y) with hdA
  obtain ⟨a, t, C⟩ := cut_of hx.good hm0 hrun hbase G
  have hzoomf : ∀ q, (slit (zoomData J₁.e h x.d) y).f q = dil (dA.f q) := fun q => by
    rw [← zoomData_cancel J₁.e h (slit (zoomData J₁.e h x.d) y)]
    rfl
  have hzm : zoomData J₁.e h dA =
      slit (zoomData J₁.e h x.d) y := zoomData_cancel _ _ _
  have hdAlaunch : dA.launch = m.finish := by
    have e0 : dil (dA.f (pt 0)) = dil m.finish := by
      rw [← hzoomf]
      refine G.launch.trans ?_
      exact N62_6Fin.finish_map' hdilc.continuousOn
    exact hdili e0
  have hdApole : dA.f pole = x.d.goal := by
    have e0 : dil (dA.f pole) = dil x.d.goal := by
      rw [← hzoomf]
      exact G.goal
    exact hdili e0
  have hgoalpole : x.d.goal = pole := by
    rw [hx.goal, htop]
    exact N17_2Ends.exchange_pt_zero
  have hdilpole : dil pole = pole := rfl
  have hjf : (x.P.join m).finish = m.finish := N1_1.join_finish x.P m hab
  have hjtr : (x.P.join m).trace = x.P.trace ∪ m.trace := by
    have e1 : x.P.trace = Φ '' Icc 0 (1 / 2) := by
      conv_lhs => rw [← ey]
      rw [N11_3Fin.seg_trace hΦ I0 h12, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have e2 : m.trace = Φ '' Icc (1 / 2) 1 := by
      conv_lhs => rw [← em]
      rw [N11_3Fin.seg_trace hΦ h12 I1, uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    rw [e1, e2, ← image_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num), ej,
      N11_3Fin.seg_trace hΦ I0 I1, uIcc_of_le zero_le_one]
  -- the box coordinates
  have hH1 : H 1 = (zoomEnd J₁.e h m).finish := by
    rw [ezm, (seg_ends hH h12 I1).2]
  have hH1v : H 1 ∈ (J₁.box .redraw).F.box.v := hH1 ▸ G.finish
  have hH1a : H 1 ∈ (J₁.box .redraw).F.box.area := hva hH1v
  have hH12 : low (-(20 * J₁.L)) (H (1 / 2)) := hHfar _ ⟨by norm_num, le_rfl⟩
  have hcr' : (seg H 1 (1 / 2)).through (J₁.box .redraw).F.box.w ∈ (J₁.box .redraw).F.K := emr ▸ hcr
  have hcross := hV.2.2.2.2.2.2.2.1 _ hcr'
  have hmeet : ∃ s ∈ Icc (1 / 2 : ℝ) 1, H s ∈ (J₁.box .redraw).F.box.w := by
    obtain ⟨y₁, hy₁, -, -, e⟩ := seg_through hH I1 h12 hwc
    have hmem : 1 + (1 / 2 - 1) * y₁ ∈ unitInterval := N11_3Fin.mid_mem I1 h12 hy₁
    have hf := hcross.2.2.1
    rw [e, (seg_ends hH I1 hmem).2] at hf
    exact ⟨_, ⟨by linarith [hy₁.2], by linarith [hy₁.1]⟩, hf⟩
  obtain ⟨x₁, hx₁, hx₁w, hthm, hthb⟩ := through_back hH hwc hmeet
  have hx₁m : 1 - x₁ / 2 ∈ unitInterval := ⟨by linarith [hx₁.2], by linarith [hx₁.1]⟩
  have hback : (⟨x.D₁, dA, x.c, x.P.join m⟩ : ArrChord).back J₁ .redraw = seg H 1 0 := eback
  have hzoomed : (⟨x.D₁, dA, x.c, x.P.join m⟩ : ArrChord).zoomed J₁ .redraw =
      slit (zoomData J₁.e h x.d) y := hzm
  refine ⟨⟨?good, ?bounded, ?tip, ?launch, ?goal, ?central, ?crossing, ?first, ?flanks, ?region, ?banks,
    ?meets, ?readings, ?clean, ?psimple, ?pbase, ?tipoff, ?faroff, ?center⟩, ?nearSlit⟩
  case good => rw [hzoomed]; exact G.good
  case bounded => rw [hzoomed]; exact G.bounded N₀ B₀ hx.bounded
  case tip => exact hdAlaunch.trans hjf.symm
  case launch => rw [hzoomed, G.launch]; exact G.finish
  case goal =>
    rw [hzoomed, G.goal]
    show dil x.d.goal = J₁.e.turn (pt 0)
    rw [hgoalpole, hdilpole, htop]
    exact N17_2Ends.exchange_pt_zero.symm
  case central =>
    rw [hback]
    refine startIn_back hH (emr ▸ hcen) fun s hs => ?_
    exact hfarn _ (hHfar s hs) _ (by linarith)
  case crossing =>
    rw [hback, hthb, ← hthm]
    exact hcr'
  case first =>
    rw [hback]
    rintro q ⟨hq, hqv⟩
    rw [N11_3Fin.seg_trace hH I1 I0, uIcc_of_ge zero_le_one] at hq
    obtain ⟨s, hs, rfl⟩ := hq
    rw [(seg_ends hH I1 I0).1]
    rcases le_or_gt s (1 / 2) with hs2 | hs2
    · exact absurd (hHfar s ⟨hs.1, hs2⟩) (harea _ (hva hqv))
    have hqz : H s ∈ (zoomEnd J₁.e h m).trace := by
      rw [ezm, N11_3Fin.seg_trace hH h12 I1, uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
      exact ⟨s, ⟨hs2.le, hs.2⟩, rfl⟩
    rw [hH1]
    exact G.first ⟨hqz, hqv⟩
  case flanks => exact hx.flanks₁
  case region =>
    show IsComp (half \ ((⋃ t, (x.c t).trace) ∪ (x.P.join m).trace)) (dA.f '' half)
    have hψ : Extended x.d.f half x.d.region := hx.good.2.1
    have hbij : BijOn x.d.f half x.d.region := hψ.1.2.2.1
    have hgo : ∀ U ⊆ half, IsOpen U → IsOpen (x.d.f '' U) := fun U h1 h2 => isOpen_image_uniform hψ hx.good.2.2 h1 h2
    obtain ⟨V, hVc, hV2⟩ := segChart_chord C.stage C.pos
    have hbV : BijOn (segChart (a.segment t)) half V := hV2.1.1.2.2.1
    have hVsub : V ⊆ half := by
      obtain ⟨q, -, e⟩ := hVc
      rw [e]
      exact (connectedComponentIn_subset _ _).trans sdiff_subset
    have e1 : dA.f = x.d.f ∘ segChart (a.segment t) := funext C.df
    have hA : IsComp (half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace)) (x.d.f '' half) := by
      rw [hbij.image_eq]; exact hx.region
    have hB : IsComp (half \ (a.segment t).trace) (segChart (a.segment t) '' half) := by
      rw [hbV.image_eq]; exact hVc
    have := isComp_comp hψ.2 hbij.injOn hgo hA (fun q hq => hVsub (hbV.mapsTo hq)) hB C.sub
    rw [e1, hjtr, ← union_assoc, C.tr]
    exact this
  case banks =>
    intro s
    have eside : arriveSide J₁.e s = s := by rw [arriveSide, ite_eq_left htop]
    show dA.f '' s.physicalRay ⊆ (x.c (arriveSide J₁.e s)).trace ∪ (x.P.join m).trace
    rw [eside, hjtr]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    by_cases hp : dA.f (realPt u) ∈ m.trace
    · exact Or.inr (Or.inr hp)
    obtain ⟨x₀, hx₀, e, -⟩ := C.old hx.good hu hp
    have hb := hx.banks s ⟨realPt x₀, ⟨x₀, hx₀, rfl⟩, rfl⟩
    have edep : departSide J₀.e s = s := by rw [departSide, ite_eq_left hbot]
    rw [edep] at hb
    rw [e]
    exact hb.imp_right Or.inl
  case meets =>
    rw [hzoomed]
    have hτ : (seg H 1 (1 - x₁ / 2)).start = H 1 := (seg_ends hH I1 hx₁m).1
    have hτc : N11_4R.Crosses (J₁.box .redraw).F.box (seg H 1 (1 - x₁ / 2)) := hthm ▸ hcross
    have hz1 : H 1 ∈ (J₁.box .redraw).F.box.F '' {z ∈ EndBox.strip | z.re ∈ Icc 0 2} := by
      refine hτc.2.2.2 ?_
      rw [← hτ]
      exact ⟨0, I0, rfl⟩
    obtain ⟨r, hr, -, -, hreg⟩ := (hE.ok₁.models.midInner J₁.i).fixed
    change r ∈ Ioo (5 / 2 : ℝ) 4 at hr
    change (J₁.box .redraw).F.fixed.region = (J₁.box .redraw).F.box.F '' {z : ℂ | z.re ∈ Ioo (-1) r ∧ |z.im| < 2}
      at hreg
    have hfg : (J₁.box .redraw).F.fixed.good := hV.2.2.2.2.2.2.2.2.1
    have hfo : IsOpen (J₁.box .redraw).F.fixed.region :=
      isOpen_image_uniform hfg.2.1 hfg.2.2 Subset.rfl N17_2Far.isOpen_half
    have hzf : H 1 ∈ (J₁.box .redraw).F.fixed.region := by
      rw [hreg]
      refine image_mono ?_ hz1
      rintro w ⟨hw, hw2⟩
      exact ⟨⟨by linarith [hw2.1], by linarith [hw2.2, hr.1]⟩, by linarith [hw.2]⟩
    have hfa : (J₁.box .redraw).F.fixed.region ⊆ (J₁.box .redraw).F.box.area := by
      rw [hreg]
      refine image_mono ?_
      rintro w ⟨hw, hw2⟩
      refine ⟨⟨by linarith [hw.1], by linarith [hw.2, hr.2]⟩, by linarith⟩
    have hcl := image_closure_of_launch G.good
    rw [G.launch, ← hH1] at hcl
    obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.1 hcl _ hfo hzf
    exact ⟨q, hq2, hfa hq1⟩
  case readings =>
    intro s u hu hnear
    rw [hzoomed, hzoomf] at hnear
    change (dA.f (realPt u) ∉ (x.P.join m).trace → dA.w.cum s |u| = r₁ s) ∧
      (dA.f (realPt u) ∉ ⋃ t, (x.c t).trace → dA.w.cum s |u| = 0)
    refine ⟨fun hn => ?_, fun hn => C.path hx.good hFc (hx.off_flanks s) hu hn⟩
    rw [hjtr] at hn
    exact C.flank hx.good (fun v hv k => (hx.off_path s v hv k).trans (hρ _ _)) hu hn
  case clean =>
    rw [hzoomed]
    intro u hu hu0
    rw [hzoomf]
    change u ∈ dA.w.marks at hu
    rcases C.marks hx.good hu hu0 with e | ⟨v, hv, hv0, e⟩
    · rw [e]; exact hfarn _ (hyfar _ hlaunchy) _ le_rfl
    · rw [e]; exact hx.clean₁ v hv hv0
  case psimple =>
    show (x.P.join m).Simple
    rw [ej]
    refine simple_seg hΦ fun s₁ h1 s₂ h2 e => ?_
    have mixed : ∀ s₁ ∈ unitInterval, ∀ s₂ ∈ unitInterval, s₁ ≤ 1 / 2 → 1 / 2 < s₂ → Φ s₁ ≠ Φ s₂ := by
      intro s₁ h1 s₂ h2 c1 c2 e
      rw [hΦ0 _ c1, hΦ1 _ c2.le] at e
      have hs : 2 * s₂ - 1 ∈ unitInterval := ⟨by linarith, by linarith [h2.2]⟩
      refine hmne _ hs (by linarith : (0 : ℝ) < 2 * s₂ - 1).ne' (hmy _ ⟨_, hs, rfl⟩ ?_)
      rw [← e]
      exact ⟨2 * s₁, ⟨by linarith [h1.1], by linarith⟩, rfl⟩
    rcases le_or_gt s₁ (1 / 2) with c1 | c1 <;> rcases le_or_gt s₂ (1 / 2) with c2 | c2
    · rw [hΦ0 _ c1, hΦ0 _ c2] at e
      have := hys ⟨by linarith [h1.1], by linarith⟩ ⟨by linarith [h2.1], by linarith⟩ e
      linarith
    · exact absurd e (mixed s₁ h1 s₂ h2 c1 c2)
    · exact absurd e.symm (mixed s₂ h2 s₁ h1 c2 c1)
    · rw [hΦ1 _ c1.le, hΦ1 _ c2.le] at e
      have := hms ⟨by linarith, by linarith [h1.2]⟩ ⟨by linarith, by linarith [h2.2]⟩ e
      linarith
  case pbase =>
    show (x.P.join m).start ∉ half
    have e : (x.P.join m).start = x.P.start := by
      rw [ej, (seg_ends hΦ I0 I1).1, hΦ0 0 (by norm_num), mul_zero]
      rfl
    rw [e]
    exact hy0
  case tipoff =>
    intro s
    show (x.P.join m).finish ∉ (x.c s).trace
    rw [hjf]
    exact fun hc => (region_sub hx.region (hrun 1 ⟨one_pos, le_rfl⟩)).2 (Or.inl (mem_iUnion.2 ⟨s, hc⟩))
  case faroff =>
    show dA.f pole ∉ (x.P.join m).trace
    rw [hdApole, hgoalpole, hjtr]
    rintro (hc | hc)
    · obtain ⟨w, e, -⟩ := hR _ hc
      exact N15_1.pt_ne_pole w e.symm
    · obtain ⟨s, hs, e⟩ := hc
      rcases hs.1.eq_or_lt with h0 | h0
      · obtain ⟨w, e', -⟩ := hR _ hlaunchy
        rw [← h0] at e
        exact N15_1.pt_ne_pole w (e'.symm.trans (hm0.symm.trans e))
      · exact N15_1.pole_notMem_half (e ▸ (region_sub hx.region (hrun s ⟨h0, hs.2⟩)).1)
  case center =>
    rw [hback]
    have e1 : (J₁.box .redraw).F.box.fromW (seg H 1 0) = (seg H 1 0).after (seg H 1 (1 - x₁ / 2)) := by
      show (seg H 1 0).after ((seg H 1 0).through (J₁.box .redraw).F.box.w) = _
      rw [hthb]
    have e2 : (J₁.box .redraw).F.box.fromW (zoomEnd J₁.e h m.rev) =
        (seg H 1 (1 / 2)).after (seg H 1 (1 - x₁ / 2)) := by
      rw [emr]
      show (seg H 1 (1 / 2)).after ((seg H 1 (1 / 2)).through (J₁.box .redraw).F.box.w) = _
      rw [hthm]
    rw [e1, after_back hH hx₁, ← e2]
    refine Disjoint.union_left (Set.disjoint_left.2 ?_) hct
    rintro _ ⟨s, hs, rfl⟩ ⟨w, hw, e⟩
    exact harea _ (e ▸ mem_image_of_mem _ hw.1) (hHfar s hs)
  case nearSlit =>
    have hW : IsClosed (extendedLevel J₁.e (-(20 * J₁.L))) := by
      have e : extendedLevel J₁.e (-(20 * J₁.L)) =
          {q | high (-(20 * J₁.L)) q}ᶜ ∩ {q | low (-(20 * J₁.L)) q}ᶜ := by
        rw [extendedLevel, hsign, one_mul]; rfl
      rw [e]
      exact (N14_1.isOpen_high _).isClosed_compl.inter (N14_1.isOpen_low _).isClosed_compl
    have e0 : extendedLevel J₁.e (-(20 * J₁.L)) = atLevel (-(20 * J₁.L)) := by
      rw [extendedLevel, hsign, one_mul]
    have hmeet' : ∃ s ∈ Icc (1 / 2 : ℝ) 1, H s ∈ extendedLevel J₁.e (-(20 * J₁.L)) := by
      rw [e0]
      exact meets_level hH hH12 (harea _ hH1a)
    obtain ⟨x₂, -, -, t1, t2⟩ := through_back hH hW hmeet'
    show (zoomEnd J₁.e h (x.P.join m).rev).through _ = (zoomEnd J₁.e h m.rev).through _
    rw [eback, emr, t1, t2]

end IGBlueprint.Lib.N11_4Rok

end
