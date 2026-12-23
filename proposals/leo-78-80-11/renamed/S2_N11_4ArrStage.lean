import IGBlueprint.Lib.S2_N11_4StageChart
import IGBlueprint.Lib.S2_N11_4Stop
import IGBlueprint.Lib.N4_5E

/-!
# Node 11.4: the arrival frame at the stopping stage of a stroke

The clauses of `ArrChord.OK` proved one by one at a running stage and at the stopping stage of a
walk at its box fit together.  What is asked here of the stage is what the construction of the walk
has to give: the flanks, the pocket and its banks, the wall in the window of the end, and that the
path drawn so far stops at its first hit of `v`.
-/

open Set Filter Topology MeasureTheory
open scoped unitInterval

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N4_5 IGBlueprint.Lib.SphereTopology

/-- A chart of a region off `pole` stays one after a dilation. -/
theorem extended_dil {a : ℝ} (ha : 0 < a) {f : SphereMap} {V : Region} (hf : Extended f half V)
    (hV : V ⊆ half) : Extended (dilation a ∘ f) half (dilation a '' V) := by
  obtain ⟨⟨hRh, hRU, hbij, hcont, hdiff⟩, hcl⟩ := hf
  set Θ := Lib.N14_2.dilationHomeo ha
  change Extended (Θ ∘ f) half (Θ '' V)
  refine ⟨⟨hRh, ⟨Θ.isOpenMap _ hRU.1, hRU.2.image _ Θ.continuous.continuousOn⟩,
    Θ.injective.injOn.bijOn_image.comp hbij, Θ.continuous.comp_continuousOn hcont, ?_⟩,
    Θ.continuous.comp_continuousOn hcl⟩
  intro z hz _
  have hne : ∀ z', pt z' ∈ half → f (pt z') ≠ pole := fun z' hz' he => by
    obtain ⟨w, -, e⟩ := hV (hbij.mapsTo hz')
    exact OnePoint.coe_ne_infty w (e.trans he)
  have hpw := pt_value' (hne z hz)
  have hΘ : DifferentiableAt ℂ (value ∘ Θ ∘ pt) (localCoord f z) := by
    have : (value ∘ Θ ∘ pt) = fun z => (a : ℂ) * z := rfl
    rw [this]
    exact differentiableAt_id.const_mul _
  refine (hΘ.comp z (hdiff z hz (hne z hz))).congr_of_eventuallyEq ?_
  have hzH : z ∈ QuantumZipper.H := mem_H_of_pt hz
  filter_upwards [QuantumZipper.isOpen_H.mem_nhds hzH] with z' hz'
  show value (Θ (f (pt z'))) = value (Θ (pt (value (f (pt z')))))
  rw [pt_value' (hne z' (pt_mem_half hz'))]

/-- A good chord stays good in the coordinates of a box. -/
theorem zoom_good {d : ChordData} (h : d.good) (e : End) (H : ℝ) : (zoomData e H d).good := by
  have ha := Real.exp_pos (-(e.sign * H))
  have hr : (zoomData e H d).region = dilation (Real.exp (-(e.sign * H))) '' d.region := by
    change (dilation _ ∘ d.f) '' half = dilation _ '' (d.f '' half)
    exact image_comp _ _ _
  refine ⟨h.1, ?_, ?_⟩
  · rw [hr]
    exact extended_dil ha h.2.1 h.2.2
  · rw [hr]
    exact (image_mono h.2.2).trans (Lib.PocketExist.image_dil_half ha).subset

/-- A region whose closure holds the tip of the path drawn so far meets the area of the box: the
tip is where the outer tube of the walk begins. -/
theorem meets_tip {A : ArcLabel} {e : End} {N : ℕ} {H : ℝ} {F : BoxData}
    (hF : LabelBox A e N H F) (hI : Inner F) {c : Curve} (hu : A.uses e false c) {Ω : Set Sph}
    (hc : (centralPart A e c).start ∈ closure Ω) : (Ω ∩ F.box.area).Nonempty := by
  have hB : A.B.valid := hF.box ▸ hF.valid.1
  set a := e.outward c with ha
  have hz := N11_3Fin.run_cont a
  obtain ⟨T, τ, k, -, -⟩ := N11_3Fin.exists_cut hB a
  have hτ : τ ∈ unitInterval := ⟨k.σ_mem.1, k.σ_mem.2.trans k.T_mem.2⟩
  have hf : A.B.fromV a = N11_3Fin.seg a.run τ 1 := by
    unfold EndBox.fromV
    rw [k.toV]
    have h := N11_3Fin.seg_after (F := a.run) hz N11_3Fin.I0 N11_3Fin.I1 hτ
    rw [← N11_3Fin.seg_run a, show (0 : ℝ) + (1 - 0) * τ = τ by ring] at h
    exact h
  have hstart : ((A.B.toV a).rev).start = (centralPart A e c).start := by
    change _ = (A.B.fromV a).start
    rw [k.toV, N11_3Fin.seg_rev hz N11_3Fin.I0 hτ, (N11_3Fin.seg_ends hz hτ N11_3Fin.I0).1, hf,
      (N11_3Fin.seg_ends hz hτ N11_3Fin.I1).1]
  have hfol : F.outer.follows (A.B.toV a).rev := by
    rw [hF.outer]
    exact hu.2.2
  have hout := hF.valid.2.2.1
  have h0 : ((A.B.toV a).rev).start ∈ F.outer.patch 0 := by
    obtain ⟨t, ⟨t0, t1, tm⟩, ht⟩ := hfol
    have hmono : ∀ i j, i ≤ j → j ≤ F.outer.n → t i ≤ t j := by
      intro i j hij
      induction hij with
      | refl => exact fun _ => le_rfl
      | step _ ih => exact fun hj => (ih (Nat.le_of_succ_le hj)).trans (tm _ hj)
    have ht1 : t 1 ∈ unitInterval :=
      ⟨t0 ▸ hmono 0 1 zero_le_one hout.1, t1 ▸ hmono 1 _ hout.1 le_rfl⟩
    have h := ht 0 hout.1
    rw [t0] at h
    refine h ?_
    set y := (A.B.toV a).rev
    change y.run 0 ∈ (N11_3Fin.seg y.run 0 (t 1)).trace
    rw [N11_3Fin.seg_trace (N11_3Fin.run_cont y) N11_3Fin.I0 ht1]
    exact ⟨0, left_mem_uIcc, rfl⟩
  obtain ⟨q, hqo, hq⟩ := mem_closure_iff.1 (hstart ▸ hc) _ (hout.2 0 hout.1) h0
  obtain ⟨z, hz', e'⟩ := hI.start (subset_closure hqo)
  exact ⟨q, hq, z, hz'.1, e'⟩

/-- The label, the compact set and the central condition of the box of a shape. -/
theorem box_data {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) :
    LabelBox (J.box κ).X J.e J.N J.H (J.box κ).F ∧ Inner (J.box κ).F ∧
      ∀ c, Uses (J.box κ).X J.e c →
        startIn (J.box κ).K J.e (20 * J.L) (15 * J.L) (centralPart (J.box κ).X J.e c) := by
  cases κ with
  | walk s =>
    exact ⟨hJ.models.edgeBox _ s hκ, hJ.models.edgeInner _ s hκ,
      fun c hc => hJ.central.edgeArc _ s hκ c hc⟩
  | redraw => exact ⟨hJ.models.midBox _, hJ.models.midInner _, fun c hc => hJ.central.midArc _ c hc⟩
  | free => exact ⟨hJ.models.midBox _, hJ.models.midInner _, fun c hc => hJ.central.midArc _ c hc⟩

/-- **The arrival frame at a stopping stage of a stroke.** -/
theorem arr_ok_of_stroke {J : Junction} (hJ : J.OK) (he : J.e = .top) {κ : Shape}
    (hκ : J.allows κ) {w : Curve} (hw : Uses (J.box κ).X J.e w)
    {k : ℝ} (hk : 0 < k) {s : Side} {u : Wall} {h : HField} {c : Cursor}
    (hc : St k s u h c) (hr : c.w.ready) {φ : SphereMap} {V : Region} {cf : Side → Curve}
    (hφ : Extended φ half V) (hV : V ⊆ half) (hpole : φ pole = pole)
    (hA : IsComp (half \ ⋃ t, (cf t).trace) V) (D : ℝ) {N₀ : ℕ} {B₀ : ℝ}
    (hbd : (strokeData φ c).bounded N₀ B₀)
    (hflank : ∀ t, J.flankOK (J.flank κ t) t D (D + (J.box κ).off) (cf t))
    (hbank : ∀ t, bank φ t ⊆ (cf (arriveSide J.e t)).trace)
    (hstop : zoomEnd J.e (D + (J.box κ).off) (strokePath φ c).rev =
      centralPart (J.box κ).X J.e w)
    {r : Side → ℝ}
    (hwall : ∀ y ∈ s.ray, dilation (Real.exp (-(J.e.sign * (D + (J.box κ).off))))
      (φ (realPt y)) ∈ J.e.near (-(20 * J.L)) → u.val |y| = r s + 2)
    (hopp : r s.opp = avoid k)
    (hpath : ∀ q ∈ c.past.trace, dilation (Real.exp (-(J.e.sign * (D + (J.box κ).off)))) (φ q) ∉
      J.e.near (-(20 * J.L)))
    (hPs : (strokePath φ c).Simple) (hP0 : (strokePath φ c).start ∉ half)
    (hPtip : ∀ t, (strokePath φ c).finish ∉ (cf t).trace)
    (hPfar : (tidyData φ c).f pole ∉ (strokePath φ c).trace) :
    ArrChord.OK J κ ⟨D, tidyData φ c, cf, strokePath φ c⟩ r N₀ B₀ := by
  obtain ⟨hL, hI, hcen⟩ := box_data hJ hκ
  obtain ⟨hgood, -, hlaunch, hgoal, hreg, hbk, -⟩ := tidy_chord hk hc hr hφ hV hpole hA
  have hst := stop_clauses hL hw.1 hw.2.1 hw.2.2 (hcen w hw)
  rw [← hstop] at hst
  set H := D + (J.box κ).off with hH
  set a := Real.exp (-(J.e.sign * H)) with haa
  have ha : 0 < a := Real.exp_pos _
  -- the tip in the coordinates of the box
  have htip : (zoomData J.e H (tidyData φ c)).launch = (zoomEnd J.e H (strokePath φ c).rev).start := by
    change dilation a ((tidyData φ c).launch) = (zoomEnd J.e H (strokePath φ c).rev).start
    rw [hlaunch]
    exact (start_map_rev ha (strokePath φ c)).symm
  have hcl : (tidyData φ c).good := hgood
  have hmeet : ((zoomData J.e H (tidyData φ c)).region ∩ (J.box κ).F.box.area).Nonempty := by
    refine meets_tip hL hI hw.2.2 ?_
    rw [← hstop, ← htip]
    exact image_closure_of_launch (zoom_good hcl J.e H)
  have hF : IsClosed (⋃ t, (cf t).trace) := by
    have e : (⋃ t, (cf t).trace) = (cf .left).trace ∪ (cf .right).trace := by
      refine Subset.antisymm (iUnion_subset fun t => ?_)
        (union_subset (subset_iUnion (fun t => (cf t).trace) _) (subset_iUnion (fun t => (cf t).trace) _))
      cases t
      exacts [subset_union_left, subset_union_right]
    rw [e]
    exact (Lib.N19_2.isCompact_trace _).isClosed.union (Lib.N19_2.isCompact_trace _).isClosed
  have hF' : ∀ t, bank φ t ⊆ ⋃ t, (cf t).trace := fun t =>
    (hbank t).trans (subset_iUnion (fun t => (cf t).trace) _)
  have hcenter : Disjoint ((J.box κ).F.box.fromW (zoomEnd J.e H (strokePath φ c).rev)).trace
      ((J.box κ).F.box.F '' {q ∈ EndBox.frame | q.re ≤ 3/2 ∧ |q.im| ≤ 2}) := by
    have hp : (J.box κ).X.B.passes (J.e.outward w) := hw.2.2.1
    have hB : (J.box κ).X.B.valid := hL.box ▸ hL.valid.1
    rw [hstop, hL.box]
    unfold centralPart
    rw [fromW_fromV hB hp]
    exact hp.2.2.1.2
  refine
    { good := zoom_good hcl J.e H
      bounded := tidy_bounded hc.ord hbd
      tip := hlaunch
      launch := htip ▸ hst.1
      goal := ?_
      central := hst.2.1
      crossing := hst.2.2.1
      first := hst.2.2.2.1
      flanks := hflank
      region := hreg
      banks := fun t => (hbk t).trans (union_subset_union_left _ (hbank t))
      meets := hmeet
      readings := tidy_zoom_readings hk hc hφ.2 J H hwall hopp hF hF'
      clean := tidy_clean hk hc hφ.2 J H hwall hpath
      path_simple := hPs
      path_base := hP0
      tip_off := hPtip
      far_off := hPfar
      center := hcenter }
  change dilation a ((tidyData φ c).goal) = J.e.turn (pt 0)
  rw [hgoal, he, Lib.PocketExist.dilation_pole]
  exact N17_2Ends.exchange_pt_zero.symm

end IGBlueprint.Lib.N11_4
