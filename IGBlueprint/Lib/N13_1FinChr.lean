import IGBlueprint.Lib.N13_1FinCts
import IGBlueprint.Lib.N42_1FinFlowP

/-!
# Node 13.1: the law of the remaining chord in a slit chart

`Slit.of_chart`: every chart of the slit half-plane is a slit chart with its own places. `rem`: the chart image of
the chord of the cut word; `rem_eq`: it does not depend on the slit chart. `slit_loc`: the force points of a
stopped stage are the places of the marks in its chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_2Fin IGBlueprint.Lib.N9_4Fin
open IGBlueprint.Lib.N17_2Chart (mem_half aff aff_pt pole_mem pt_zero_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {a : Curve} {f g h : SphereMap} {r r' : Side → ℝ → ℝ}

theorem chart_congr {U : Region} {x y : Sph} (hf : ChordChart f U x y) (e : EqOn g f (closure half)) :
    ChordChart g U x y := by
  obtain ⟨⟨⟨h1, h2, h3, h4, h8⟩, h5⟩, h6, h7⟩ := hf
  have hc := h5.congr e
  have eh : EqOn g f half := e.mono subset_closure
  refine ⟨⟨⟨h1, h2, h3.congr eh.symm, hc.mono subset_closure, fun z hz hne => ?_⟩, hc⟩,
    (e pt_zero_mem).trans h6, (e pole_mem).trans h7⟩
  rw [eh hz] at hne
  refine (h8 z hz hne).congr_of_eventuallyEq ?_
  filter_upwards [N1_1.isOpen_H.mem_nhds (mem_half.1 hz)] with w hw
  exact congrArg value (eh (mem_half.2 hw))

theorem Slit.congr (hs : Slit a h r) (e : EqOn g h (closure half)) : Slit a g r where
  chart := chart_congr hs.chart e
  pol p hp h1 := hs.pol p hp ((e hp).symm.trans h1)
  tip p hp h1 := hs.tip p hp ((e hp).symm.trans h1)
  pos := hs.pos
  mono := hs.mono
  val s m hm := (e (realPt_mem _)).trans (hs.val s m hm)
  bank s x hx h1 := by rw [e (realPt_mem _)]; exact hs.bank s x hx h1
  all := hs.all

theorem Slit.unique (ha : Stub a) (hs : Slit a h r) (hg : ChordChart g (half \ a.trace) a.finish pole) :
    ∃ α : ℝ, 0 < α ∧ EqOn g (h ∘ aff α 0) (closure half) := by
  refine (hs.fine ha).unique ?_
  rw [hs.chart.2.1, hs.chart.2.2, hs.chart.1.1.2.2.1.image_eq]
  exact hg

/-- **Every chart of the slit half-plane is a slit chart.** -/
theorem Slit.of_chart (ha : Stub a) (hg : ChordChart g (half \ a.trace) a.finish pole) : ∃ r, Slit a g r := by
  obtain ⟨h, r, hs⟩ := exists_slit ha
  obtain ⟨α, hα, e⟩ := hs.unique ha hg
  exact ⟨_, (hs.scale hα).congr e⟩

theorem Slit.places (ha : Stub a) (hs : Slit a h r) (hs' : Slit a h r') {s : Side} {m : ℝ} (hm : 0 ≤ m) :
    r s m = r' s m :=
  hs'.real_inv ha (hs.pos s m hm) hm (hs.val s m hm)

/-- The word after a cut. -/
def cutD {S : Shp} (σ : Vals S) (hs : Slit a h r) : Word := tl (cutS S r hs.pos hs.mono) (cutW σ)

/-- **The law of the remaining chord.** -/
def rem (k : ℝ) {S : Shp} (σ : Vals S) (hs : Slit a h r) : Measure Curve := inChart h (chordal k (cutD σ hs))

theorem rem_eq {k : ℝ} (hk : 0 < k) {S : Shp} (σ : Vals S) (ha : Stub a) (hs : Slit a h r) (hs' : Slit a g r') :
    rem k σ hs' = rem k σ hs := by
  obtain ⟨α, hα, e⟩ := hs.unique ha hs'.chart
  have h1 : ∀ s m, 0 ≤ m → r' s m = α⁻¹ * r s m := fun s m hm =>
    hs'.places ha ((hs.scale hα).congr e) hm
  have hαi := inv_pos.2 hα
  have hw : cutD σ hs' = N61_1.wdil α⁻¹ (cutD σ hs) := by
    unfold cutD tl N61_1.wdil
    rw [List.map_ofFn, List.map_ofFn]
    refine congrArg₂ Word.mk (congrArg List.ofFn (funext fun j => ?_)) (congrArg List.ofFn (funext fun j => ?_)) <;>
    · refine Prod.ext ?_ rfl
      show Side.sign _ * r' _ _ = α⁻¹ * (Side.sign _ * r _ _)
      rw [h1 _ _ (abs_nonneg _)]; ring
  have ho : (cutD σ hs).ordered := tl_ordered _ _
  have hd : ∀ β : ℝ, 0 < β → ContinuousOn (dilation β) (closure half) := fun β hβ => by
    rw [N17_2Chart.dilation_eq]; exact (N7_3Fin.Emb.aff hβ 0).cont
  have m1 := N14_1.aemeasurable_map_chordal hk ho (hd _ hαi)
  have hgc : ContinuousOn g (closure half) := hs'.chart.1.2
  have ho' : (cutD σ hs').ordered := tl_ordered _ _
  have m2 := N14_1.aemeasurable_map_chordal hk ho' hgc
  unfold rem inChart
  rw [hw] at m2 ⊢
  rw [N61_1.chordal_wdil' hk ho hαi] at m2 ⊢
  rw [AEMeasurable.map_map_of_aemeasurable m2 m1]
  refine Measure.map_congr ?_
  filter_upwards [N3_2.ae_trace hk ho] with x hx
  show (x.map (dilation α⁻¹)).map g = x.map h
  rw [N17_2Chart.dilation_eq, map_aff_map hx hαi hgc]
  refine N17_2Chart.map_congr hx fun p hp => ?_
  rw [Function.comp_apply, e ((N7_3Fin.Emb.aff hαi 0).maps hp), Function.comp_apply]
  exact congrArg h (congrFun (aff_inv' hα.ne') p)

/-! ### The force points of a stopped stage -/

open IGBlueprint.Lib.N6_4Fin (Al img cut_of) in
open IGBlueprint.Lib.N7_3Fin (loc) in
open IGBlueprint.Lib.StrongMarkov in
/-- **The force points are the places of the marks.** -/
theorem slit_loc {b : Stage} (hb : b ∈ GoodSt) {t : ℝ≥0} (ht : 0 < t) (ha : Stub (b.segment t))
    (hs : Slit (b.segment t) (b.zipChart t) r) (s : Side) {m : ℝ} (hm : 0 ≤ s.sign * m) :
    loc s b.toDrive.realDriver t m = s.sign * r s |m| := by
  set W := b.toDrive.realDriver
  have hcut := cut_of hb ht
  have hd := hcut.drv
  have htr := trace_segment hb ht
  have h0A : (0 : ℂ) ∈ b.η '' Icc 0 t := ⟨0, ⟨le_rfl, bot_le⟩, hb.1.1.1⟩
  have hv := fun {s : Side} {x : ℝ} (hx : x ∈ s.ray) => hcut.real_val h0A hs.chart.2.2 (hs.fine ha).maps
    (fun x hx hx' z₀ hz₀ => LiftedFuture.zipChart_ne hb ht hx hx' hz₀)
    (fun x hx he => LiftedFuture.eq_pole hb ht hx he) hx
  have sg : ∀ x : ℝ, s.sign * (s.sign * x) = x := fun x => by rw [← mul_assoc, sign_sq, one_mul]
  -- the places of positive points are the images
  have key : ∀ y : ℝ, 0 < y → Al W t (s.sign * y) ∧ img W t (s.sign * y) = s.sign * r s y := fun y hy => by
    rcases hv (s := s) (x := s.sign * r s y) (by show 0 < s.sign * (s.sign * r s y); rw [sg]; exact hs.pos s y hy.le) with
      ⟨z, hz, e⟩ | ⟨z, hz, e, h1, h2⟩
    · exfalso
      rw [hs.val s y hy.le] at e
      have h1 : realPt (s.sign * y) ∈ (b.segment t).trace := by rw [htr, e]; exact ⟨z, hz, rfl⟩
      rcases ha.kor h1 with h2 | h2 | h2
      · have h3 : s.sign * y = 0 := by simpa [realPt, pt] using h2
        exact (mul_pos_iff_of_pos_left (by nlinarith [sign_sq s] : 0 < s.sign * s.sign)).2 hy |>.ne'
          (by rw [mul_assoc, h3, mul_zero])
      · exact OnePoint.coe_ne_infty _ h2
      · exact real_half _ h2
    · rw [hs.val s y hy.le] at e
      have h3 : s.sign * y = z := Complex.ofReal_injective (OnePoint.coe_injective e)
      rw [h3]; exact ⟨h1, h2⟩
  rcases hm.eq_or_lt with h0 | h0
  · have hm0 : m = 0 := by
      rcases mul_eq_zero.1 h0.symm with h3 | h3
      · exact absurd h3 (sign_ne s)
      · exact h3
    subst hm0
    rw [abs_zero]
    set L := s.sign * loc s W t 0 with hL
    have up : ∀ y, 0 < y → L ≤ r s y := fun y hy => by
      obtain ⟨h1, h2⟩ := key y hy
      have := (hd.order (s := s) (m := 0) (z := s.sign * y) (by rw [sg]; exact hy) h1
        (by intro h; exact mul_ne_zero (sign_ne s) hy.ne' h.symm)).2 (by rw [sg, mul_zero]; exact hy)
      rwa [h2, sg] at this
    have lo : r s 0 ≤ L := by
      by_contra hlt
      obtain ⟨z, h1, h2, h3⟩ := hd.surj (s := s) (m := 0) (y := s.sign * r s 0) (by simp)
        (by rw [sg]; exact not_le.1 hlt)
      rw [mul_zero] at h1
      have h4 := (key (s.sign * z) h1).2
      rw [sg, h3] at h4
      have h5 : r s 0 = r s (s.sign * z) := mul_left_cancel₀ (sign_ne s) h4
      exact h1.ne ((hs.mono s).injOn self_mem_Ici h1.le h5)
    have hi : L ≤ r s 0 := by
      by_contra hlt
      have hlt := not_le.1 hlt
      obtain ⟨m, hm, e⟩ := hs.all s ((r s 0 + L) / 2) (by linarith)
      rcases hm.eq_or_lt with h1 | h1
      · rw [← h1] at e; linarith
      · have := up m h1; linarith
    rw [← le_antisymm hi lo, hL, sg]
  · obtain ⟨e1, e2⟩ := ray_abs h0.le
    have h1 : (0:ℝ) < |m| := by rw [e2] ; exact h0
    obtain ⟨h2, h3⟩ := key |m| h1
    rw [e1] at h2 h3
    rw [hd.loc_self h0 h2, h3]

end IGBlueprint.Lib.N13_1Fin
