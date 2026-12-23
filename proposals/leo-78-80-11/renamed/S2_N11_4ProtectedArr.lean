import IGBlueprint.Lib.S2_N11_4ProtectedMid
import IGBlueprint.Lib.S2_N11_4ProtectedArrCurve
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.S2_N11_4MiddleTest

/-!
# `ArrPiece`: the arrival chord after a departure and a recorded middle

`arr_of_two`: all clauses of the arrival chord follow from the clauses of the middle chord, the
recorded arc, and the facts of the gate (`Gate`) at the first hit of `v` of the arrival box.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4ProtectedStroke

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Protected IGBlueprint.Lib.N11_4Gate
open IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.LiftedFuture IGBlueprint.Lib.N16_1Fin
open IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Arr
open InteractingSLE InteractingSLE.MartChar.RealFlow

/-- A boundary point of the new chart which no ray holds has no weight beyond the image of the tip. -/
theorem cum_off_ray {w : Word} (hord : w.ordered) {c : Stage} (hc : c ∈ GoodSt) (hm : c ∈ wordM w) {t : ℝ≥0}
    (ht : 0 < t) (s : Side) {u : ℝ} (hu : u ∈ s.ray)
    (hv : segChart (c.segment t) (realPt u) ∉ closure s.physicalRay) : (c.reword w t).cum s |u| = 0 := by
  have hn : ¬ (rightImg (fun r => s.sign * c.toDrive.realDriver r) 0 t -
      s.sign * c.toDrive.realDriver t ≤ s.sign * u) :=
    fun h => hv (N11_4GateGeom.bank_beyond hc ht s u h)
  refine cum_none fun a ha => ?_
  have hW := realDriver_cont hc.2.2.1.1
  have hW0 := realDriver_zero' hc.2.2.2
  have ht0 := NNReal.coe_nonneg t
  have hWt : c.toDrive.realDriver t = c.W t := by
    show c.W (t : ℝ).toNNReal = c.W t
    rw [Real.toNNReal_coe]
  obtain ⟨hL, hR'⟩ := N11_4GateGeom.force_all hc hm t
  have habs : |u| = s.sign * u := by
    have h9 : 0 < s.sign * u := hu
    cases s
    · have e : Side.left.sign = -1 := rfl
      rw [e, neg_one_mul] at h9 ⊢
      exact abs_of_neg (by linarith)
    · have e : Side.right.sign = 1 := rfl
      rw [e, one_mul] at h9 ⊢
      exact abs_of_pos h9
  rw [habs]
  refine (not_le.1 hn).trans_le ?_
  cases s
  · have e : Side.left.sign = -1 := rfl
    simp only [e, neg_one_mul]
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 ha
    have hai : a.1 = (c.reword w t).xL i := by rw [← hi]; rfl
    have h1' := rightImg_mono_index (w := fun r => -c.toDrive.realDriver r) hW.neg ht0
      (show (0 : ℝ) ≤ -w.xL (Fin.cast N15_1M.length_left_rw i) from neg_nonneg.2 (hord.2.1 _))
    have hle := le_rightImg (w := fun r => -c.toDrive.realDriver r) hW.neg 0 ht0
    have h2 : a.1 = -rightImg (fun r => -c.toDrive.realDriver r)
        (-w.xL (Fin.cast N15_1M.length_left_rw i)) t - c.W t := by
      rw [hai]
      refine (N15_1M.xL_rw i).trans ?_
      rw [hL]
    rw [h2, ← hWt, abs_of_nonpos (by linarith)]
    linarith
  · have e : Side.right.sign = 1 := rfl
    simp only [e, one_mul]
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 ha
    have haj : a.1 = (c.reword w t).xR j := by rw [← hj]; rfl
    have h1' := rightImg_mono_index (w := c.toDrive.realDriver) hW ht0
      (show (0 : ℝ) ≤ w.xR (Fin.cast N15_1M.length_right_rw j) from hord.2.2.2 _)
    have hle := le_rightImg (w := c.toDrive.realDriver) hW 0 ht0
    have h2 : a.1 = rightImg c.toDrive.realDriver (w.xR (Fin.cast N15_1M.length_right_rw j)) t - c.W t := by
      rw [haj]
      refine (N15_1M.xR_rw j).trans ?_
      rw [hR']
    rw [h2, ← hWt, abs_of_nonneg (by linarith)]
    linarith

/-- What the arrival chord needs of the gate at the first hit `z` of `Z`. -/
structure Gate (k : ℝ) (g : ChordData) (Z : Set Sph) (z : Curve) : Prop where
  good : (gateData k g Z z).good
  bounded : ∀ (N : ℕ) (B : ℝ), g.bounded N B → (gateData k g Z z).bounded N B
  stage : StageOf g.w (gateBack k g Z z)
  img : N14_4.mapOnTrace (closure half) g.f (gateBack k g Z z) = z
  sub : (gateBack k g Z z).trace ⊆ closure half
  launch : (gateData k g Z z).launch = z.finish
  goal : (gateData k g Z z).goal = g.goal
  finish : z.finish ∈ Z
  first : z.trace ∩ Z ⊆ {z.finish}

/-- A curve up to its first hit of `Z` meets `Z` at its end only. -/
theorem through_first (c : Curve) {Z : Set Sph} (hZ : IsClosed Z) :
    (c.through Z).trace ∩ Z ⊆ {(c.through Z).finish} := by
  obtain ⟨x, hx, h1, -, h3⟩ := seg_through (N11_3Fin.run_cont c) I0 I1 hZ
  have e : c.through Z = seg c.run 0 x := by
    refine (congrArg (fun d : Curve => d.through Z) (seg_run c)).trans (h3.trans ?_)
    rw [sub_zero, one_mul, zero_add]
  rw [e, N11_3Fin.seg_trace (N11_3Fin.run_cont c) I0 hx, (seg_ends (N11_3Fin.run_cont c) I0 hx).2, uIcc_of_le hx.1]
  rintro q ⟨⟨y, hy, rfl⟩, hq⟩
  rcases lt_or_eq_of_le hy.2 with hlt | rfl
  · have := h1 y ⟨hy.1, hy.2.trans hx.2⟩ hlt
    rw [sub_zero, one_mul, zero_add] at this
    exact absurd hq this
  · exact rfl

/-- A simple chord from the tip, in the half plane, which meets the path at its start only and enters the domain, runs
in the domain. -/
theorem arc_run_mem {J₀ J₁ : Junction} {x : MidChord} (hxc : x.c = rayC) {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ}
    {N₀ : ℕ} {B₀ : ℝ} (hx : x.OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀) {m : Curve} (hms : m.Simple) (hm0 : m.start = x.d.launch)
    (hmh : m.trace ⊆ half) (hmy : ∀ q ∈ m.trace, q ∈ x.P.trace → q = x.d.launch)
    (hmU : (m.trace ∩ x.d.region).Nonempty) : ∀ s ∈ Ioc (0 : ℝ) 1, m.run s ∈ x.d.region := by
  have hUsub : x.d.region ⊆ half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace) := by
    obtain ⟨q, -, e⟩ := hx.region
    rw [e]
    exact connectedComponentIn_subset _ _
  have hrays : ∀ q ∈ half, q ∉ ⋃ t, (x.c t).trace := by
    intro q hq hmem
    obtain ⟨t, ht⟩ := mem_iUnion.1 hmem
    rw [hxc] at ht
    exact Set.disjoint_left.1 (rayC_off_half t) ht hq
  have hlaunchy : x.d.launch ∈ x.P.trace := by
    rw [hx.tip]
    exact ⟨1, I1, rfl⟩
  have hmne : ∀ s ∈ unitInterval, s ≠ 0 → m.run s ≠ x.d.launch := by
    intro s hs hs0 e
    exact hs0 (hms hs I0 (e.trans hm0.symm))
  have hS : IsPreconnected (m.run '' Ioc 0 1) :=
    isPreconnected_Ioc.image _ ((N11_3Fin.run_cont m).mono Ioc_subset_Icc_self)
  have hSA : m.run '' Ioc 0 1 ⊆ half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace) := by
    rintro _ ⟨s, hs, rfl⟩
    have hsI : s ∈ unitInterval := Ioc_subset_Icc_self hs
    have hq : m.run s ∈ m.trace := ⟨s, hsI, rfl⟩
    refine ⟨hmh hq, fun hc => ?_⟩
    rcases hc with hc | hc
    · exact hrays _ (hmh hq) hc
    · exact hmne s hsI hs.1.ne' (hmy _ hq hc)
  obtain ⟨q₀, ⟨s₀, hs₀, rfl⟩, hq₀⟩ := hmU
  have hs₀0 : s₀ ≠ 0 := by
    intro e
    subst e
    have e2 : m.run 0 = x.d.launch := hm0
    rw [e2] at hq₀
    exact (hUsub hq₀).2 (Or.inr hlaunchy)
  have hs₀' : s₀ ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne hs₀.1 (Ne.symm hs₀0), hs₀.2⟩
  obtain ⟨q, -, e⟩ := hx.region
  have h1 := hS.subset_connectedComponentIn (mem_image_of_mem _ hs₀') hSA
  rw [e] at hq₀
  rw [connectedComponentIn_eq hq₀] at e
  rw [e]
  exact fun s hs => h1 (mem_image_of_mem _ hs)

/-- **The arrival chord from the middle chord, the recorded arc and the gate.** -/
theorem arr_of_two (k : ℝ) {J₀ J₁ : Junction} (hE : MidChord.Ends J₀ J₁) (hbot : J₀.e = .bottom)
    (htop : J₁.e = .top) {x : MidChord} (hxc : x.c = rayC) {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ}
    {B₀ : ℝ} (hx : x.OK J₀ J₁ .free r₀ r₁ ρ N₀ B₀) (hys : x.P.Simple) (hy0 : x.P.start ∉ half)
    {R : ℝ} (hR : ∀ q ∈ x.P.trace, ∃ z : ℂ, q = pt z ∧ ‖z‖ ≤ R)
    (hfar : R < Real.exp (x.height₁ J₁ .free - 20 * J₁.L))
    {m : Curve} (hms : m.Simple) (hm0 : m.start = x.d.launch) (hmh : m.trace ⊆ half)
    (hmy : ∀ q ∈ m.trace, q ∈ x.P.trace → q = x.d.launch) (hmU : (m.trace ∩ x.d.region).Nonempty)
    (hcen : startIn (J₁.box .free).K J₁.e (20 * J₁.L) (15 * J₁.L)
      (zoomEnd J₁.e (x.height₁ J₁ .free) m.rev))
    (hcr : (zoomEnd J₁.e (x.height₁ J₁ .free) m.rev).through (J₁.box .free).F.box.w ∈ (J₁.box .free).F.K)
    (hct : Disjoint ((J₁.box .free).F.box.fromW (zoomEnd J₁.e (x.height₁ J₁ .free) m.rev)).trace
      ((J₁.box .free).F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2}))
    (G : Gate k (zoomData J₁.e (x.height₁ J₁ .free) x.d) (J₁.box .free).F.box.v
      (zoomEnd J₁.e (x.height₁ J₁ .free) m)) :
    ArrChord.OK J₁ .free ⟨x.D₁, zoomData J₁.e (-(x.height₁ J₁ .free))
        (gateData k (zoomData J₁.e (x.height₁ J₁ .free) x.d) (J₁.box .free).F.box.v
          (zoomEnd J₁.e (x.height₁ J₁ .free) m)), x.c, x.P.join m⟩ r₁ N₀ B₀ ∧
      J₁.nearSlit (x.height₁ J₁ .free) (x.P.join m) = J₁.nearSlit (x.height₁ J₁ .free) m := by
  set h : ℝ := x.height₁ J₁ .free with hh
  have hsign : J₁.e.sign = 1 := by rw [htop]; rfl
  set dil : SphereMap := dilation (Real.exp (-(J₁.e.sign * h))) with hdil
  have hdilc : Continuous dil := cont_zoom J₁.e h
  have hdili : Function.Injective dil := inj_zoom J₁.e h
  have hL : 0 < J₁.L := hE.ok₁.pos
  -- the box
  have hV : N11_4R.boxValid (J₁.box .free).F J₁.N J₁.H := (hE.ok₁.models.midBox J₁.i).valid
  have hbox : (J₁.box .free).F.box = (J₁.A.mid J₁.i).B := (hE.ok₁.models.midBox J₁.i).box
  have hBv : (J₁.box .free).F.box.valid := hV.1
  have hvc : IsClosed (J₁.box .free).F.box.v := v_closed hBv
  have hwc : IsClosed (J₁.box .free).F.box.w := w_closed hBv
  have hva : (J₁.box .free).F.box.v ⊆ (J₁.box .free).F.box.area := image_mono fun _ h => h.1
  have hah : (J₁.box .free).F.box.area ⊆ half := hBv.2.2
  have harea : ∀ q ∈ (J₁.box .free).F.box.area, ¬ low (-(20 * J₁.L)) q := by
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
  have hΦ0 : ∀ s : ℝ, s ≤ 1 / 2 → Φ s = x.P.run (2 * s) := fun s hs => if_pos hs
  have hΦ1 : ∀ s : ℝ, 1 / 2 ≤ s → Φ s = m.run (2 * s - 1) := by
    intro s hs
    rcases lt_or_eq_of_le hs with hlt | rfl
    · exact if_neg (not_le.2 hlt)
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
  have hψ : Extended x.d.f half x.d.region := hx.good.2.1
  have hψU : x.d.region ⊆ half := hx.good.2.2
  have hbij : BijOn x.d.f half x.d.region := hψ.1.2.2.1
  have hgo : ∀ U ⊆ half, IsOpen U → IsOpen (x.d.f '' U) := fun U h1 h2 => isOpen_image_uniform hψ hψU h1 h2
  have hUsub : x.d.region ⊆ half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace) := by
    obtain ⟨q, -, e⟩ := hx.region
    rw [e]
    exact connectedComponentIn_subset _ _
  have hrays : ∀ q ∈ half, q ∉ ⋃ t, (x.c t).trace := by
    intro q hq hmem
    obtain ⟨t, ht⟩ := mem_iUnion.1 hmem
    rw [hxc] at ht
    exact Set.disjoint_left.1 (rayC_off_half t) ht hq
  have hlaunchy : x.d.launch ∈ x.P.trace := by
    rw [hx.tip]
    exact ⟨1, I1, rfl⟩
  have hmne : ∀ s ∈ unitInterval, s ≠ 0 → m.run s ≠ x.d.launch := by
    intro s hs hs0 e
    exact hs0 (hms hs I0 (e.trans hm0.symm))
  have hmU' : ∀ s ∈ Ioc (0 : ℝ) 1, m.run s ∈ x.d.region := arc_run_mem hxc hx hms hm0 hmh hmy hmU
  have hmfin : m.finish ∈ half := hmh ⟨1, I1, rfl⟩
  have hmfy : m.finish ∉ x.P.trace := fun hc =>
    hmne 1 I1 one_ne_zero (hmy _ ⟨1, I1, rfl⟩ hc)
  -- the gate
  set y' : Curve := gateBack k (zoomData J₁.e h x.d) (J₁.box .free).F.box.v (zoomEnd J₁.e h m) with hy'
  obtain ⟨a, t, ha, haw, ht, hw₂, hya⟩ := G.stage
  rw [← hy'] at hw₂ hya
  have haw' : a ∈ wordM x.d.w := haw
  have hw₂' : segWord x.d.w y' = a.reword x.d.w t := hw₂
  obtain ⟨V, hVc, hV2⟩ := segChart_chord ha ht
  rw [← hya] at hVc hV2
  have hψ'pole : segChart y' pole = pole := hV2.2.2
  have hψ'0 : segChart y' (pt 0) = y'.finish := hV2.2.1
  have hψ'bij : BijOn (segChart y') half V := hV2.1.1.2.2.1
  have hVsub : V ⊆ half := by
    obtain ⟨q, -, e⟩ := hVc
    rw [e]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hsub : y'.trace ⊆ closure half := G.sub
  have himg : zoomEnd J₁.e h m = y'.map (dil ∘ x.d.f) := by
    refine Eq.trans ?_ (N14_4.mapOnTrace_apply hsub)
    exact G.img.symm
  have hcomp : ContinuousOn (dil ∘ x.d.f) y'.trace := (hdilc.comp_continuousOn hψ.2).mono hsub
  have hmtr : m.trace = x.d.f '' y'.trace := by
    have e1 : (zoomEnd J₁.e h m).trace = dil '' m.trace :=
      N62_6Fin.trace_map' hdilc.continuousOn
    rw [himg, N62_6Fin.trace_map' hcomp, image_comp] at e1
    exact (image_injective.2 hdili e1).symm
  have hmf : m.finish = x.d.f y'.finish := by
    have e1 : (zoomEnd J₁.e h m).finish = dil m.finish := N62_6Fin.finish_map' hdilc.continuousOn
    rw [himg, N62_6Fin.finish_map' hcomp] at e1
    exact (hdili e1).symm
  have hbdry : ∀ p ∈ y'.trace, p ∉ half → x.d.f p = x.d.launch := by
    intro p hp hph
    have hqm : x.d.f p ∈ m.trace := by rw [hmtr]; exact mem_image_of_mem _ hp
    by_contra hne
    have hqU : x.d.f p ∈ x.d.region := by
      obtain ⟨s, hs, e⟩ := hqm
      have hs0 : s ≠ 0 := by
        intro e0
        rw [e0] at e
        exact hne (e.symm.trans hm0)
      rw [← e]
      exact hmU' s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩
    rw [← hbij.image_eq] at hqU
    exact not_mem_image_of_boundary hψ.2 hbij.injOn hgo (hsub hp) hph hqU
  -- the new chart
  set dA : ChordData := zoomData J₁.e (-h)
    (gateData k (zoomData J₁.e h x.d) (J₁.box .free).F.box.v (zoomEnd J₁.e h m)) with hdA
  have hcancel : ∀ q, dilation (Real.exp (-(J₁.e.sign * -h))) (dil q) = q := by
    intro q
    rw [hdil, dil_dil, ← Real.exp_add, show -(J₁.e.sign * -h) + -(J₁.e.sign * h) = 0 by ring,
      Real.exp_zero, dil_one]
  have hdAf : ∀ q, dA.f q = x.d.f (segChart y' q) := fun q => hcancel _
  have hdAw : dA.w = a.reword x.d.w t := hw₂'
  have hzoomf : ∀ q, (gateData k (zoomData J₁.e h x.d) (J₁.box .free).F.box.v (zoomEnd J₁.e h m)).f q =
      dil (x.d.f (segChart y' q)) := fun q => rfl
  have hzm : zoomData J₁.e h dA =
      gateData k (zoomData J₁.e h x.d) (J₁.box .free).F.box.v (zoomEnd J₁.e h m) := zoomData_cancel _ _ _
  have hdAlaunch : dA.launch = m.finish := by
    show dA.f (pt 0) = m.finish
    rw [hdAf, hψ'0, hmf]
  have hdApole : dA.f pole = x.d.goal := by
    rw [hdAf, hψ'pole]
    rfl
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
  have hH1v : H 1 ∈ (J₁.box .free).F.box.v := hH1 ▸ G.finish
  have hH1a : H 1 ∈ (J₁.box .free).F.box.area := hva hH1v
  have hH12 : low (-(20 * J₁.L)) (H (1 / 2)) := hHfar _ ⟨by norm_num, le_rfl⟩
  have hcr' : (seg H 1 (1 / 2)).through (J₁.box .free).F.box.w ∈ (J₁.box .free).F.K := emr ▸ hcr
  have hcross := hV.2.2.2.2.2.2.2.1 _ hcr'
  have hmeet : ∃ s ∈ Icc (1 / 2 : ℝ) 1, H s ∈ (J₁.box .free).F.box.w := by
    obtain ⟨y₁, hy₁, -, -, e⟩ := seg_through hH I1 h12 hwc
    have hmem : 1 + (1 / 2 - 1) * y₁ ∈ unitInterval := N11_3Fin.mid_mem I1 h12 hy₁
    have hf := hcross.2.2.1
    rw [e, (seg_ends hH I1 hmem).2] at hf
    exact ⟨_, ⟨by linarith [hy₁.2], by linarith [hy₁.1]⟩, hf⟩
  obtain ⟨x₁, hx₁, hx₁w, hthm, hthb⟩ := through_back hH hwc hmeet
  have hx₁m : 1 - x₁ / 2 ∈ unitInterval := ⟨by linarith [hx₁.2], by linarith [hx₁.1]⟩
  have hback : (⟨x.D₁, dA, x.c, x.P.join m⟩ : ArrChord).back J₁ .free = seg H 1 0 := eback
  have hzoomed : (⟨x.D₁, dA, x.c, x.P.join m⟩ : ArrChord).zoomed J₁ .free =
      gateData k (zoomData J₁.e h x.d) (J₁.box .free).F.box.v (zoomEnd J₁.e h m) := hzm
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
  case flanks =>
    intro s
    show (x.c s).trace ∩ J₁.e.near (h - 20 * J₁.L) ⊆ closure s.physicalRay
    rw [hxc]
    exact inter_subset_left.trans (rayC_sub_closure s)
  case region =>
    show IsComp (half \ ((⋃ t, (x.c t).trace) ∪ (x.P.join m).trace)) (dA.f '' half)
    have e1 : dA.f = x.d.f ∘ segChart y' := funext hdAf
    have hA : IsComp (half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace)) (x.d.f '' half) := by
      rw [hbij.image_eq]; exact hx.region
    have hB : IsComp (half \ y'.trace) (segChart y' '' half) := by
      rw [hψ'bij.image_eq]; exact hVc
    have := isComp_comp hψ.2 hbij.injOn hgo hA (fun q hq => hVsub (hψ'bij.mapsTo hq)) hB hsub
    rw [e1, hjtr, ← union_assoc, hmtr]
    exact this
  case banks =>
    intro s
    have eside : arriveSide J₁.e s = s := by rw [arriveSide, if_pos htop]
    show dA.f '' s.physicalRay ⊆ (x.c (arriveSide J₁.e s)).trace ∪ (x.P.join m).trace
    rw [eside, hjtr]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    rw [hdAf]
    by_cases hp : segChart y' (realPt u) ∈ y'.trace
    · exact Or.inr (Or.inr (hmtr ▸ mem_image_of_mem _ hp))
    have hp' : segChart (a.segment t) (realPt u) ∉ (a.segment t).trace := hya ▸ hp
    obtain ⟨x₀, hx₀, e, -⟩ := N11_4GateGeom.bank_reading hx.good.1.1 ha haw' ht s (v := u) hu hp'
    rw [← hya] at e
    have hb := hx.banks s ⟨realPt x₀, ⟨x₀, hx₀, rfl⟩, rfl⟩
    have edep : departSide J₀.e s = s := by rw [departSide, if_pos hbot]
    rw [edep] at hb
    rw [e]
    exact hb.imp_right Or.inl
  case meets =>
    rw [hzoomed]
    have hτ : (seg H 1 (1 - x₁ / 2)).start = H 1 := (seg_ends hH I1 hx₁m).1
    have hτc : N11_4R.Crosses (J₁.box .free).F.box (seg H 1 (1 - x₁ / 2)) := hthm ▸ hcross
    have hz1 : H 1 ∈ (J₁.box .free).F.box.F '' {z ∈ EndBox.strip | z.re ∈ Icc 0 2} := by
      refine hτc.2.2.2 ?_
      rw [← hτ]
      exact ⟨0, I0, rfl⟩
    obtain ⟨r, hr, -, -, hreg⟩ := (hE.ok₁.models.midInner J₁.i).fixed
    change r ∈ Ioo (5 / 2 : ℝ) 4 at hr
    change (J₁.box .free).F.fixed.region = (J₁.box .free).F.box.F '' {z : ℂ | z.re ∈ Ioo (-1) r ∧ |z.im| < 2}
      at hreg
    have hfg : (J₁.box .free).F.fixed.good := hV.2.2.2.2.2.2.2.2.1
    have hfo : IsOpen (J₁.box .free).F.fixed.region :=
      isOpen_image_uniform hfg.2.1 hfg.2.2 Subset.rfl N17_2Far.isOpen_half
    have hzf : H 1 ∈ (J₁.box .free).F.fixed.region := by
      rw [hreg]
      refine image_mono ?_ hz1
      rintro w ⟨hw, hw2⟩
      exact ⟨⟨by linarith [hw2.1], by linarith [hw2.2, hr.1]⟩, by linarith [hw.2]⟩
    have hfa : (J₁.box .free).F.fixed.region ⊆ (J₁.box .free).F.box.area := by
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
    rw [hdAf, hdAw, hjtr]
    constructor
    · intro hn
      have hp : segChart y' (realPt u) ∉ y'.trace := fun hc =>
        hn (Or.inr (hmtr ▸ mem_image_of_mem _ hc))
      have hp' : segChart (a.segment t) (realPt u) ∉ (a.segment t).trace := hya ▸ hp
      obtain ⟨x₀, hx₀, e, ec⟩ := N11_4GateGeom.bank_reading hx.good.1.1 ha haw' ht s (v := u) hu hp'
      rw [← hya] at e
      rw [ec]
      refine hx.readings₁ s x₀ hx₀ ?_
      show dil (x.d.f (realPt x₀)) ∈ J₁.e.near (-(20 * J₁.L))
      rw [← e]
      exact hnear
    · intro hn
      by_cases hcl : segChart y' (realPt u) ∈ closure s.physicalRay
      swap
      · exact cum_off_ray hx.good.1.1 ha haw' ht s hu (hya ▸ hcl)
      by_cases hp : segChart y' (realPt u) ∈ y'.trace
      · have hph : segChart y' (realPt u) ∉ half := by
          rcases N14_1.closure_physicalRay s hcl with e | ⟨x₂, -, e⟩
          · rw [e]; exact N15_1.pole_notMem_half
          · rw [← e]; exact N15_1.pt_notMem_half (z := (x₂ : ℂ)) (by simp)
        rw [hbdry _ hp hph] at hnear
        exact absurd hnear (hfarn _ (hyfar _ hlaunchy) _ le_rfl)
      have hp' : segChart (a.segment t) (realPt u) ∉ (a.segment t).trace := hya ▸ hp
      obtain ⟨x₀, hx₀, e, ec⟩ := N11_4GateGeom.bank_reading hx.good.1.1 ha haw' ht s (v := u) hu hp'
      rw [← hya] at e
      rw [ec]
      refine hx.off_flanks s x₀ hx₀ ?_
      rw [← e]
      exact hn
  case clean =>
    rw [hzoomed]
    intro u hu hu0
    rw [hzoomf]
    change u ∈ dA.w.marks at hu
    rw [hdAw] at hu
    have hlfar : dil x.d.launch ∉ J₁.e.near (-(20 * J₁.L)) := hfarn _ (hyfar _ hlaunchy) _ le_rfl
    have hoff : segChart y' (realPt u) ∉ half := by
      rw [hya]
      exact N11_4GateGeom.mark_off_half hx.good.1.1 ha haw' ht hu hu0
    have hbm : segChart y' (realPt u) ∈ y'.trace ∨
        ∃ m₀ ∈ x.d.w.marks, segChart y' (realPt u) = realPt m₀ := by
      rw [hya]
      exact N11_4GateGeom.bank_marks hx.good.1.1 ha haw' ht hu hu0
    rcases hbm with hp | ⟨m₀, hm₀, e⟩
    · rw [hbdry _ hp hoff]
      exact hlfar
    rw [e]
    by_cases h0 : m₀ = 0
    · have : x.d.f (realPt m₀) = x.d.launch := by
        rw [h0]
        show x.d.f (pt ((0 : ℝ) : ℂ)) = x.d.f (pt 0)
        rw [Complex.ofReal_zero]
      rw [this]
      exact hlfar
    exact hx.clean₁ m₀ hm₀ h0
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
    exact fun hc => hrays _ hmfin (mem_iUnion.2 ⟨s, hc⟩)
  case faroff =>
    show dA.f pole ∉ (x.P.join m).trace
    rw [hdApole, hgoalpole, hjtr]
    rintro (hc | hc)
    · obtain ⟨w, e, -⟩ := hR _ hc
      exact N15_1.pt_ne_pole w e.symm
    · exact N15_1.pole_notMem_half (hmh hc)
  case center =>
    rw [hback]
    have e1 : (J₁.box .free).F.box.fromW (seg H 1 0) = (seg H 1 0).after (seg H 1 (1 - x₁ / 2)) := by
      show (seg H 1 0).after ((seg H 1 0).through (J₁.box .free).F.box.w) = _
      rw [hthb]
    have e2 : (J₁.box .free).F.box.fromW (zoomEnd J₁.e h m.rev) =
        (seg H 1 (1 / 2)).after (seg H 1 (1 - x₁ / 2)) := by
      rw [emr]
      show (seg H 1 (1 / 2)).after ((seg H 1 (1 / 2)).through (J₁.box .free).F.box.w) = _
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

end IGBlueprint.Lib.N11_4ProtectedStroke

end
