import IGBlueprint.Lib.N11_4SdoTxt
import IGBlueprint.Lib.N11_4RokArr
import IGBlueprint.Lib.N11_4SdcCar

/-! # Node 11.4, the end of a side: the path up to the gate, seen from the tip

`back_facts`: a path `q` far from the box, followed by an arc `m` which ends at the gate. The central part, the crossing, the first gate, what follows the crossing and the slit of the
whole path are those of the arc. This is the part of `N11_4Rok.arr_redraw` on the path, for both ends. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N11_4Sdo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Protected IGBlueprint.Lib.N16_1Fin
open IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Arr IGBlueprint.Lib.N11_4ProtectedStroke
open IGBlueprint.Lib.N11_4Sdj (oth level_closed)

/-- What is read of a path from its tip, at the box of the walk. -/
structure Behind (J : Junction) (s : Side) (h : ℝ) (P m : Curve) : Prop where
  central : startIn (J.edgePiece s).K J.e (20 * J.L) (15 * J.L) (zoomEnd J.e h P.rev)
  crossing : (zoomEnd J.e h P.rev).through (J.edgePiece s).F.box.w ∈ (J.edgePiece s).F.K
  first : (zoomEnd J.e h P.rev).trace ∩ (J.edgePiece s).F.box.v ⊆ {(zoomEnd J.e h P.rev).start}
  center : Disjoint ((J.edgePiece s).F.box.fromW (zoomEnd J.e h P.rev)).trace ((J.edgePiece s).F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2})
  slit : J.nearSlit h P = J.nearSlit h m
  inner : ∃ O : Set Sph, IsOpen O ∧ O ⊆ (J.edgePiece s).F.box.area ∧ (zoomEnd J.e h m).finish ∈ O

theorem back_facts {J : Junction} (ok : J.OK) {s : Side} (al : J.e.wallValue (J.p.wall s) ≠ 0) {h : ℝ} {q m : Curve} (link : q.finish = m.start)
    (far : ∀ z ∈ q.trace, dilation (Real.exp (-(J.e.sign * h))) z ∈ (oth J.e).near (20 * J.L))
    (hcen : startIn (J.edgePiece s).K J.e (20 * J.L) (15 * J.L) (zoomEnd J.e h m.rev))
    (hcr : (zoomEnd J.e h m.rev).through (J.edgePiece s).F.box.w ∈ (J.edgePiece s).F.K)
    (hct : Disjoint ((J.edgePiece s).F.box.fromW (zoomEnd J.e h m.rev)).trace ((J.edgePiece s).F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2}))
    (hv : (zoomEnd J.e h m).finish ∈ (J.edgePiece s).F.box.v) (hf : (zoomEnd J.e h m).trace ∩ (J.edgePiece s).F.box.v ⊆ {(zoomEnd J.e h m).finish}) :
    Behind J s h (q.join m) m := by
  set dil : SphereMap := dilation (Real.exp (-(J.e.sign * h))) with hdil
  have hdilc : Continuous dil := cont_zoom J.e h
  have hL : 0 < J.L := ok.pos
  have hV : N11_4R.boxValid (J.edgePiece s).F J.N J.H := (ok.models.edgeBox J.h s al).valid
  have hbox : (J.edgePiece s).F.box = (J.A.edge J.h s).B := (ok.models.edgeBox J.h s al).box
  have O := N11_4Sdj.tubeOK_edge ok al
  have hBv : (J.edgePiece s).F.box.valid := hV.1
  have hwc : IsClosed (J.edgePiece s).F.box.w := w_closed hBv
  have hva : (J.edgePiece s).F.box.v ⊆ (J.edgePiece s).F.box.area := image_mono fun _ h => h.1
  have ap := N11_4Sdc.near_apart J.e (-(20 * J.L))
  rw [neg_neg] at ap
  have harea' : ∀ z ∈ (J.edgePiece s).F.box.area, z ∈ J.e.near (-(20 * J.L)) := fun z hz => by
    rw [hbox] at hz
    exact N10_9Fin.near_mono (by linarith) (N11_4.band_near J.e (show J.L / 2 < J.L by linarith) (O.area hz))
  have harea : ∀ z ∈ (J.edgePiece s).F.box.area, z ∉ (oth J.e).near (20 * J.L) := fun z hz h1 => disjoint_left.1 ap (harea' z hz) h1
  set Φ : ℝ → Sph := N1_1J.joinF q m with hΦd
  have hΦc : Continuous Φ := N1_1J.continuous_joinF link
  have hΦ : ContinuousOn Φ unitInterval := hΦc.continuousOn
  have hΦ0 : ∀ s : ℝ, s ≤ 1 / 2 → Φ s = q.run (2 * s) := fun s hs => ite_eq_left hs
  have hΦ1 : ∀ s : ℝ, 1 / 2 ≤ s → Φ s = m.run (2 * s - 1) := by
    intro s hs
    rcases lt_or_eq_of_le hs with hlt | rfl
    · exact ite_eq_right (not_le.2 hlt)
    · rw [hΦ0 _ le_rfl, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
      exact link
  have h12 : (1 / 2 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
  have em : seg Φ (1 / 2) 1 = m := by
    refine Eq.trans ?_ (N42_1Fin.ofFun_run m)
    refine N5_2.ofFun_congr fun s hs => ?_
    rw [hΦ1 _ (by linarith [hs.1])]
    congr 1; ring
  have ej : q.join m = seg Φ 0 1 := by rw [seg_all]; rfl
  set H : ℝ → Sph := fun s => dil (Φ s) with hHd
  have hH : ContinuousOn H unitInterval := hdilc.comp_continuousOn hΦ
  have hmap : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, zoomEnd J.e h (seg Φ a b) = seg H a b :=
    fun a ha b hb => N11_1FinFin.map_path (N11_3Fin.seg_cont hΦ ha hb) hdilc.continuousOn
  have eback : zoomEnd J.e h (q.join m).rev = seg H 1 0 := by
    rw [ej, seg_rev hΦ I0 I1, hmap 1 I1 0 I0]
  have emr : zoomEnd J.e h m.rev = seg H 1 (1 / 2) := by
    conv_lhs => rw [← em]
    rw [seg_rev hΦ h12 I1, hmap 1 I1 _ h12]
  have ezm : zoomEnd J.e h m = seg H (1 / 2) 1 := by
    conv_lhs => rw [← em]
    rw [hmap _ h12 1 I1]
  have hHfar : ∀ s ∈ Icc (0 : ℝ) (1 / 2), H s ∈ (oth J.e).near (20 * J.L) := fun s hs => far _ (by
    rw [hΦ0 s hs.2]
    exact ⟨2 * s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩)
  have hH1 : H 1 = (zoomEnd J.e h m).finish := by rw [ezm, (seg_ends hH h12 I1).2]
  have hH1a : H 1 ∈ (J.edgePiece s).F.box.area := hva (hH1 ▸ hv)
  have hcr' : (seg H 1 (1 / 2)).through (J.edgePiece s).F.box.w ∈ (J.edgePiece s).F.K := emr ▸ hcr
  have hcross := hV.2.2.2.2.2.2.2.1 _ hcr'
  have hmeet : ∃ s' ∈ Icc (1 / 2 : ℝ) 1, H s' ∈ (J.edgePiece s).F.box.w := by
    obtain ⟨y₁, hy₁, -, -, e⟩ := seg_through hH I1 h12 hwc
    have hmem : 1 + (1 / 2 - 1) * y₁ ∈ unitInterval := N11_3Fin.mid_mem I1 h12 hy₁
    have hf := hcross.2.2.1
    rw [e, (seg_ends hH I1 hmem).2] at hf
    exact ⟨_, ⟨by linarith [hy₁.2], by linarith [hy₁.1]⟩, hf⟩
  obtain ⟨x₁, hx₁, hx₁w, hthm, hthb⟩ := through_back hH hwc hmeet
  have hx₁m : 1 - x₁ / 2 ∈ unitInterval := ⟨by linarith [hx₁.2], by linarith [hx₁.1]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eback]
    refine startIn_back hH (emr ▸ hcen) fun s hs h1 => ?_
    have ap' := N11_4Sdc.near_apart J.e (-(15 * J.L))
    rw [neg_neg] at ap'
    exact disjoint_left.1 ap' h1 (N10_9Fin.near_mono (by linarith) (hHfar s hs))
  · rw [eback, hthb, ← hthm]
    exact hcr'
  · rw [eback]
    rintro z ⟨hq, hqv⟩
    rw [N11_3Fin.seg_trace hH I1 I0, uIcc_of_ge zero_le_one] at hq
    obtain ⟨s', hs, rfl⟩ := hq
    rw [(seg_ends hH I1 I0).1]
    rcases le_or_gt s' (1 / 2) with hs2 | hs2
    · exact absurd (hHfar s' ⟨hs.1, hs2⟩) (harea _ (hva hqv))
    have hqz : H s' ∈ (zoomEnd J.e h m).trace := by
      rw [ezm, N11_3Fin.seg_trace hH h12 I1, uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
      exact ⟨s', ⟨hs2.le, hs.2⟩, rfl⟩
    rw [hH1]
    exact hf ⟨hqz, hqv⟩
  · rw [eback]
    have e1 : (J.edgePiece s).F.box.fromW (seg H 1 0) = (seg H 1 0).after (seg H 1 (1 - x₁ / 2)) := by
      show (seg H 1 0).after ((seg H 1 0).through (J.edgePiece s).F.box.w) = _
      rw [hthb]
    have e2 : (J.edgePiece s).F.box.fromW (zoomEnd J.e h m.rev) = (seg H 1 (1 / 2)).after (seg H 1 (1 - x₁ / 2)) := by
      rw [emr]
      show (seg H 1 (1 / 2)).after ((seg H 1 (1 / 2)).through (J.edgePiece s).F.box.w) = _
      rw [hthm]
    rw [e1, after_back hH hx₁, ← e2]
    refine Disjoint.union_left (Set.disjoint_left.2 ?_) hct
    rintro _ ⟨s', hs, rfl⟩ ⟨w, hw, e⟩
    exact harea _ (e ▸ mem_image_of_mem _ hw.1) (hHfar s' hs)
  · have hW := level_closed J.e (-(20 * J.L))
    have hmeet' : ∃ s' ∈ Icc (1 / 2 : ℝ) 1, H s' ∈ extendedLevel J.e (-(20 * J.L)) := by
      by_contra hn
      push Not at hn
      have hP : IsPreconnected (H '' Icc (1 / 2) 1) := isPreconnected_Icc.image _ (hH.mono (Icc_subset_Icc_left (by norm_num)))
      have hcov : H '' Icc (1 / 2) 1 ⊆ J.e.near (-(20 * J.L)) ∪ (oth J.e).near (20 * J.L) := by
        rintro _ ⟨s', hs', rfl⟩
        rcases N11_4Sdc.near_cover J.e (-(20 * J.L)) (H s') with h2 | h2 | h2
        · exact Or.inl h2
        · rw [neg_neg] at h2; exact Or.inr h2
        · exact absurd h2 (hn s' hs')
      obtain ⟨z, -, h1, h2⟩ := hP _ _ (N10_9Fin.isOpen_near _ _) (N10_9Fin.isOpen_near _ _) hcov
        ⟨_, mem_image_of_mem _ ⟨by norm_num, le_rfl⟩, harea' _ hH1a⟩ ⟨_, mem_image_of_mem _ ⟨le_rfl, by norm_num⟩, hHfar _ ⟨by norm_num, le_rfl⟩⟩
      exact disjoint_left.1 ap h1 h2
    obtain ⟨x₂, -, -, t1, t2⟩ := through_back hH hW hmeet'
    show (zoomEnd J.e h (q.join m).rev).through _ = (zoomEnd J.e h m.rev).through _
    rw [eback, emr, t1, t2]
  · have hτ : (seg H 1 (1 - x₁ / 2)).start = H 1 := (seg_ends hH I1 hx₁m).1
    have hτc : N11_4R.Crosses (J.edgePiece s).F.box (seg H 1 (1 - x₁ / 2)) := hthm ▸ hcross
    have hz1 : H 1 ∈ (J.edgePiece s).F.box.F '' {z ∈ EndBox.strip | z.re ∈ Icc 0 2} := by
      refine hτc.2.2.2 ?_
      rw [← hτ]
      exact ⟨0, I0, rfl⟩
    obtain ⟨r, hr, -, -, hreg⟩ := (ok.models.edgeInner J.h s al).fixed
    change r ∈ Ioo (5 / 2 : ℝ) 4 at hr
    change (J.edgePiece s).F.fixed.region = (J.edgePiece s).F.box.F '' {z : ℂ | z.re ∈ Ioo (-1) r ∧ |z.im| < 2} at hreg
    have hfg : (J.edgePiece s).F.fixed.good := hV.2.2.2.2.2.2.2.2.1
    refine ⟨(J.edgePiece s).F.fixed.region, IGBlueprint.Lib.N11_4.isOpen_image_uniform hfg.2.1 hfg.2.2 Subset.rfl N17_2Far.isOpen_half, ?_, ?_⟩
    · rw [hreg]
      refine image_mono ?_
      rintro w ⟨hw, hw2⟩
      refine ⟨⟨by linarith [hw.1], by linarith [hw.2, hr.2]⟩, by linarith⟩
    · rw [← hH1, hreg]
      refine image_mono ?_ hz1
      rintro w ⟨hw, hw2⟩
      exact ⟨⟨by linarith [hw2.1], by linarith [hw2.2, hr.1]⟩, by linarith [hw.2]⟩

end IGBlueprint.Lib.N11_4Sdo
