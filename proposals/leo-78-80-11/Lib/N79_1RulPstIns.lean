import IGBlueprint.Lib.N79_1RulPstInsGeo
import IGBlueprint.Lib.N79_1RulPstValTip
import IGBlueprint.Lib.N79_1RulPstStp
import IGBlueprint.Lib.N79_1RulPstWlk
import IGBlueprint.Lib.N79_1RulPstSet
import IGBlueprint.Lib.N79_1RulFin

/-!
# `InsideTwo` (part of `ValueStep`, node 79.1)

The piece of the path has its places on the moving line in the right order (`placed`), and the exterior of the path, read in the disk, is off the held line
(`Neat`) and off the moving line (`mem_off`, `before`): a common point of the window has two lifts which differ by whole turns; the gap meets none of its copies, so
the lifts are equal; before the entrance the moving line is not in the disk, and after it the moving line is the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N79_1RulPstVal

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul N79_1RulMov N79_1RulPst N79_1RulHld N79_1RulWtr N79_1RulWll
open IGBlueprint.Lib.N79_1Rul.Law (line off Neat)
open IGBlueprint.Lib.N79_1Rul.Rai (look)
open IGBlueprint.Lib.N79_1RulWst (runTo)
open IGBlueprint.Lib.N79_1PosSta (E map_facts maps_window)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N60_4Fin (part_finish part_tr)

namespace Ins

variable {p : PairParameters} {I : AnnularCut} {second : Bool} {h : Fld I.window} {A L : Curve} {D : Chamber} {X : HalfPath} {t : ℝ≥0}

theorem mem_offTwo {A C : Curve} {x : ℂ} (h1 : x ∈ points (off I A)) (h2 : x ∈ points (off I C)) : x ∈ points (offTwo I A C) :=
  (sub_offTwo ((off I A).isOpen.inter (off I C).isOpen) A C).2 ⟨inter_subset_left, inter_subset_right⟩ ⟨h1, h2⟩

/-- A point of the strip is read off a curve in the strip and on the inner edge if it has no lift on the curve. -/
theorem mem_off (hI : I.marked) {C : Curve} (hC : C.trace ⊆ I.strip ∪ I.base) {w : ℂ} (hw : w ∈ I.openStrip)
    (h : ∀ x ∈ C.trace, I.logPoint (value x) ≠ I.logPoint w) : look I w ∈ points (off I C) := by
  have hM : 0 < I.modulus := hI.2.2.2.1
  have hcont : ContinuousOn (I.logPoint ∘ value) C.trace := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ : ∃ z : ℂ, z.re ∈ Icc 0 I.modulus ∧ pt z = x := by
      rcases hC hx with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
      · exact ⟨z, ⟨hz.1.le, hz.2.le⟩, e⟩
      · have hz : z.re = 0 := hz
        exact ⟨z, by rw [hz]; exact ⟨le_rfl, hM.le⟩, e⟩
    refine ContinuousWithinAt.comp (t := {w | w.re ∈ Icc 0 I.modulus}) ((N80_3Fin.Grw.cont_log hI) z hz)
      (N74_1Full.continuousAt_value' _).continuousWithinAt ?_
    intro x hx
    rcases hC hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact ⟨hy.1.le, hy.2.le⟩
    · have hy : y.re = 0 := hy
      show y.re ∈ Icc 0 I.modulus; rw [hy]; exact ⟨le_rfl, hM.le⟩
  have h2 : IsClosed ((I.logPoint ∘ value) '' C.trace) :=
    ((N9_8.isClosed_trace C).isCompact.image_of_continuousOn hcont).isClosed
  have h1 : IsOpen (points I.window ∩ pt ⁻¹' ((I.logPoint ∘ value) '' C.trace)ᶜ) :=
    I.window.isOpen.inter (h2.isOpen_compl.preimage OnePoint.continuous_coe)
  have h3 : points I.window ∩ pt ⁻¹' ((I.logPoint ∘ value) '' C.trace)ᶜ ⊆ pt ⁻¹' (I.region \ (I.logPoint ∘ value) '' C.trace) := fun z hz =>
    ⟨interior_subset (s := pt ⁻¹' I.region) hz.1, hz.2⟩
  refine interior_maximal h3 h1 ⟨maps_window hI hw, ?_⟩
  rintro ⟨x, hx, e⟩
  exact h x hx (e.trans (N79_1Rul.Ray.pt_look hI hw))

/-- The disk in the plane. -/
theorem disk_point (hD : D ∈ I.disks A second) {z : ℂ} (hz : z ∈ H) : pt (localCoord D.chart z) = D.chart (pt z) ∧
    pt (localCoord D.chart z) ∈ D.U ∧ localCoord D.chart z ∈ I.openStrip ∧ localCoord D.chart z ∈ I.gap A second := by
  have h1 : D.chart (pt z) ∈ D.U := (chart_strip hD.2.1).1.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  obtain ⟨w, hw, e⟩ := hD.2.2.1 h1
  have h2 : localCoord D.chart z = w := by show value (D.chart (pt z)) = w; rw [← e]; rfl
  exact ⟨by rw [h2, e], by rw [h2, e]; exact h1, (N79_1Rul.disk_map hD).2 hz, h2 ▸ hw⟩

/-- The rest of an initial piece which goes beyond the entrance. -/
theorem onward_piece (hL : L.Simple) (he : D.enter ∈ L.trace) {r : ℝ} (h1 : D.first L < r) (h2 : r ≤ 1) :
    onward D (L.part 0 r) = L.part (D.first L) r := by
  obtain ⟨h0, h5⟩ : D.first L ∈ Icc (0 : ℝ) 1 ∧ L.run (D.first L) = D.enter := N17_2Step.firstTime_spec he
  have hr0 : 0 < r := h0.1.trans_lt h1
  have hr : r ∈ Icc (0 : ℝ) 1 := ⟨hr0.le, h2⟩
  have hd : D.first L / r ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg h0.1 hr0.le, (div_le_one hr0).2 h1.le⟩
  have e : r * (D.first L / r) = D.first L := mul_div_cancel₀ _ hr0.ne'
  have h3 : D.first (L.part 0 r) = D.first L / r := by
    have h4 : (L.part 0 r).run (D.first L / r) = D.enter := by rw [N48_3Fin.part_run L hr hd, e, h5]
    show (L.part 0 r).firstTime {D.enter} = _
    rw [← h4]
    exact first_eq (N4_5B.simple_part hL le_rfl hr0 h2) hd
  unfold onward
  rw [h3, N50_2Fin.TailE.part_part L hr hd ⟨zero_le_one, le_rfl⟩, e, mul_one]

/-- The path up to a time in the chart. -/
theorem chart_run (hm : D.marked) (hX : X.valid) (s : ℝ≥0) : ((runTo X s).map D.chart).finish = D.chart (pt (X.η s)) ∧ ((runTo X s).map D.chart).trace = D.chart '' (pt '' X.track s) := by
  have hh : (runTo X s).trace ⊆ closure half := by
    rw [runTo_trace hX]; rintro _ ⟨_, ⟨u, -, rfl⟩, rfl⟩; exact pt_half hX u
  obtain ⟨-, a2, a3⟩ := N7_4Fin.map_facts' ((chart_cont hm).mono hh)
  exact ⟨a2.trans (congrArg D.chart (runTo_finish hX s)), by rw [a3, runTo_trace hX]⟩

/-- **The places of the path on the line.** -/
theorem placed (hm : D.marked) (hL : L.Simple) (hX : X.valid) (hi : Function.Injective X.η) {f r : ℝ} (h0 : 0 ≤ f) (hf : f < r) (hr : r ≤ 1)
    (e : L.part f r = (runTo X t).map D.chart) : 0 < t ∧ ∃ σ, Placed L D X t r σ := by
  have ht : 0 < t := by
    refine pos_iff_ne_zero.2 fun h => ?_
    subst h
    have h1 : ∀ x ∈ Icc f r, L.run x = D.chart (pt (X.η 0)) := fun x hx => by
      have h2 : L.run x ∈ (L.part f r).trace := by rw [part_tr L h0 hf.le hr]; exact ⟨x, hx, rfl⟩
      rw [e, (chart_run hm hX 0).2] at h2
      obtain ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, h3⟩ := h2
      rw [← h3, le_antisymm hs.2 hs.1]
    have h2 := (h1 f ⟨le_rfl, hf.le⟩).trans (h1 r ⟨hf.le, le_rfl⟩).symm
    exact hf.ne (hL ⟨h0, hf.le.trans hr⟩ ⟨h0.trans hf.le, hr⟩ h2)
  refine ⟨ht, ?_⟩
  obtain ⟨ρ, W⟩ := walk_coe hL h0 hf hr (chart_cont hm) (chart_inj hm) hX hi ht e
  refine ⟨ρ, fun s hs => ⟨⟨?_, W.upper s (ENNReal.coe_lt_coe.2 hs.2)⟩, ?_⟩, fun s hs u hu hsu => W.mono s u hsu (ENNReal.coe_le_coe.2 hu.2.le)⟩
  · have := W.mono 0 s hs.1 (ENNReal.coe_le_coe.2 hs.2.le)
    rw [W.zero] at this; exact h0.trans_lt this
  · rw [← part_finish L f (ρ s), W.part s (ENNReal.coe_le_coe.2 hs.2.le), (chart_run hm hX s).1]

/-- A walk up to a level is not in the disk before the entrance. -/
theorem before (hc : Clean p I second A h) {n : ℕ} (hn : 1 / ((n : ℝ) + 1) < I.modulus) (hD : D ∈ complete I A second ∨ IsLast I A second D)
    (hL : Comes p I second D n h L) {s : ℝ} (hs : 0 ≤ s) (hsf : s < D.first L) : L.run s ∉ D.U := by
  have hH := high_of_comes hc hn hL
  obtain ⟨-, -, f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := hc
  obtain ⟨M, r, hr, b1, -, b3, b4⟩ := hH ρ S.two.ρM
  obtain ⟨c1, -, c3, c4⟩ := piece_times b1.1 hr b4 hL.2.2.2.1 hL.2.2.2.2
  rw [c4 s ⟨hs, hsf.le.trans c1.2.le⟩]
  exact before_disk S b1 b3 hD (mul_nonneg hr.1.le hs) (by rw [c3]; exact mul_lt_mul_of_pos_left hsf hr.1)

/-- **One field.** -/
theorem inside_of (hI : I.marked) (hc : Clean p I second A h) (hN : Neat I A second) {a Y₀ : ℝ} (P : Arm A a I.modulus Y₀)
    (hb : Below (ext A) (deck 1 ∘ ext A)) {n i : ℕ} (hn : 1 / ((n : ℝ) + 1) < I.modulus) (hR : Reach p I second n h L)
    (hD : D ∈ complete I A second ∨ IsLast I A second D) (hC : L.through (ball i) ∈ Live I D n i) (hX : X.valid) (hi : Function.Injective X.η)
    (e : onward D (L.through (ball i)) = (runTo X t).map D.chart) :
    0 < t ∧ (∃ σ, Placed L D X t (L.firstTime (ball i)) σ) ∧ ∀ z ∈ X.exterior t, place I D z ∈ points (offTwo I A (L.through (ball i))) := by
  have hD' : D ∈ I.disks A second := hD.elim (fun h => h.1) fun h => h.1
  have hm : D.marked := hD'.2.1
  have hL : L.Simple := hR.1.1
  obtain ⟨h1, h2, -⟩ := hC
  have hr := first_mem L (ball i)
  have htr := through_trace L (ball i)
  have hS : L.through (ball i) = L.part 0 (L.firstTime (ball i)) := rfl
  rw [through_finish] at h2
  set r := L.firstTime (ball i)
  have heL : D.enter ∈ L.trace := by
    rw [htr] at h1; obtain ⟨u, hu, hu'⟩ := h1; exact ⟨u, ⟨hu.1, hu.2.trans hr.2⟩, hu'⟩
  obtain ⟨f0, f1⟩ : D.first L ∈ Icc (0 : ℝ) 1 ∧ L.run (D.first L) = D.enter := N17_2Step.firstTime_spec heL
  have hfr : D.first L < r := by
    rw [htr] at h1; obtain ⟨u, hu, hu'⟩ := h1
    have h6 : u = D.first L := hL ⟨hu.1, hu.2.trans hr.2⟩ f0 (hu'.trans f1.symm)
    refine lt_of_le_of_ne (h6 ▸ hu.2) fun h7 => h2 ?_
    rw [← h7]; exact f1
  have hfin : L.finish ≠ D.enter := fun h => by
    have h3 : (1 : ℝ) = D.first L := hL ⟨zero_le_one, le_rfl⟩ f0 (h.trans f1.symm)
    linarith [hr.2]
  rw [hS, onward_piece hL heL hfr hr.2] at e
  obtain ⟨g1, g2⟩ := placed hm hL hX hi f0.1 hfr hr.2 e
  refine ⟨g1, g2, fun z hz => ?_⟩
  have hzE : z ∈ H \ N29_4Fin.Kf X t := (N29_4Fin.ext_eq hX t).subset hz
  obtain ⟨d1, d2, d3, d4⟩ := disk_point hD' hzE.1
  set w := localCoord D.chart z with hw
  have hLs : L.trace ⊆ I.strip ∪ I.base := hR.1.2.2.2.1
  refine mem_offTwo (x := look I w) ?_ (mem_off hI (fun x hx => ?_) d3 fun x hx hxe => ?_)
  · obtain ⟨y, -, h3⟩ := (hN.1 D hD').2
    have h4 : look I w ∈ Law.seat I D := ⟨w, d2, rfl⟩
    rw [h3] at h4
    exact connectedComponentIn_subset _ _ h4
  · rw [htr] at hx; obtain ⟨u, hu, rfl⟩ := hx; exact hLs ⟨u, ⟨hu.1, hu.2.trans hr.2⟩, rfl⟩
  · rw [htr] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    have huL : L.run u ∈ L.trace := ⟨u, ⟨hu.1, hu.2.trans hr.2⟩, rfl⟩
    have hv : pt (value (L.run u)) = L.run u := by rcases hLs huL with ⟨y, -, h3⟩ | ⟨y, -, h3⟩ <;> rw [← h3] <;> rfl
    set v := value (L.run u)
    have h3 : I.logPoint v ∈ I.region := by
      rw [hxe, ← N79_1Rul.Ray.pt_look hI d3]; exact interior_subset (s := pt ⁻¹' I.region) (maps_window hI d3)
    have h4 : v ∈ I.openStrip := N79_1Rul.Loc.strip_of_region hI h3
    obtain ⟨j, hj⟩ := (map_facts hI).2.1 w d3 v h4 (congrArg value hxe.symm)
    have hj' : v = deck j w := by rw [hj]; simp only [deck, fullTurn]; push_cast; ring
    have h5 : v ∈ closure (I.gap A second) := by
      have h6 := ((hc.2.1 L hR.1).1.2.2 huL).1
      rw [← hv] at h6; exact closure_pt.1 h6
    have h6 : v = w := by rw [hj'] at h5 ⊢; exact gap_deck P hb d4 h5
    have h7 : L.run u = D.chart (pt z) := by rw [← hv, h6, d1]
    rcases lt_or_ge u (D.first L) with h8 | h8
    · exact before hc hn hD ⟨hR.1, hR.2.1, hR.2.2, heL, hfin⟩ hu.1 h8 (by rw [h7, ← d1]; exact d2)
    · have h9 : L.run u ∈ (L.part (D.first L) r).trace := by rw [part_tr L f0.1 hfr.le hr.2]; exact ⟨u, ⟨h8, hu.2⟩, rfl⟩
      rw [e, (chart_run hm hX t).2] at h9
      obtain ⟨_, ⟨y, hy, rfl⟩, h10⟩ := h9
      have h11 : pt y = pt z := by
        refine chart_inj hm ?_ (subset_closure ⟨z, hzE.1, rfl⟩) (h10.trans h7)
        obtain ⟨s, -, rfl⟩ := hy; exact pt_half hX s
      exact N29_8Fin.exterior_track hzE (OnePoint.coe_injective h11 ▸ hy)

end Ins

/-- **Part 6 of `ValueStep`.** The piece of the path has its places on the moving line in the right order, and the exterior of the path, read in the
disk, is off both lines. -/
theorem insideTwo : InsideTwo := by
  intro p hp hL I hI hs hm second n i hn
  filter_upwards [clean_ae N79_1.stayStep N79_1.copyMeetStep (thinStep_of_near N79_1RulCal.calNear) hp hL hI hs hm,
    N79_1.neatStep p hp hL I hI hs hm second, held_graph hI (hL I hI hs) (receiveStep I hI _),
    N79_1RulNul.copyStep_of_meet N79_1.copyMeetStep p hp hL I hI hs hm second] with h h1 h2 h3 h4
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := h3
  intro A L C hR D hD hC X t hX hi e
  exact Ins.inside_of hI h1 h2 (arm_of hI.2.2.2.1 a1 a2 a3 a4 a5) ⟨h4.1, h4.2.1⟩ hn hR hD hC hX hi e

end IGBlueprint.Lib.N79_1RulPstVal
