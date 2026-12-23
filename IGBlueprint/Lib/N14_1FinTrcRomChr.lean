import IGBlueprint.Lib.N14_1FinTrcRomSlt
import IGBlueprint.Lib.N14_1FinTrcFwdDom
import IGBlueprint.Lib.N14_1FinTrcTrfArc
import IGBlueprint.Lib.N11_3FinAft
import IGBlueprint.Lib.N10_7FinRay
import IGBlueprint.Lib.N14_1Cum

/-!
# Node 14.1, room at a tip: the chart of an inward chord after a part of its path

`slt_of`: the chart `f ∘ zip` is the chart of the region behind the slit (`Slt`). `inS_dom`: an inward chord gives a `Dom`.
`mark_off`, `mark_le`: the images of the marks in the new chart are off the box at the tip and nearer than the points of a low level.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcRom
open IGBlueprint IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N14_1FinTrc (InS Cur)
open IGBlueprint.Lib.N10_7Fin (Zp zp_stage zip_val rim_zip mem_seg alive_beyond)
open IGBlueprint.Lib.N6_4Fin (Al img cut_of)
open IGBlueprint.Lib.N7_3Fin (loc Drv)
open IGBlueprint.Lib.StrongMarkov (GoodSt)
open QuantumZipper (H)

attribute [-instance] curveTopology

variable {s : Side} {X : Curve} {d : ChordData} {f : SphereMap} {a : Stage} {t : ℝ≥0}

/-- An inward chord. -/
theorem inS_dom (hX : Cur s X) (h : InS s X d) : Dom s X d.f := by
  have hh : halfChord X ∧ X.Simple ∧ Disjoint X.openTrace s.physicalRay := by
    cases s
    · exact ⟨hX.chord, hX.simple, hX.off⟩
    · exact ⟨hX.chord, hX.simple, hX.off⟩
  exact ⟨h.strip, h.up, h.ray, h.crv, hh.1.1, hh.1.2.1, hh.1.2.2, hh.2.1, hh.2.2⟩

theorem drv_of (ha : a ∈ GoodSt) (ht : 0 < t) : Drv a.toDrive.realDriver t := by
  have h := cut_of ha ht
  exact ⟨h.cont, h.zero, h.pos⟩

/-- **The values on a ray**: points of the slit, or images of alive points. -/
theorem ray_val (ha : a ∈ GoodSt) (ht : 0 < t) {i : Side} {x : ℝ} (hx : x ∈ i.ray) : a.zipChart t (realPt x) ∈ (a.segment t).trace ∨
    ∃ y ∈ i.ray, a.zipChart t (realPt x) = realPt y ∧ Al a.toDrive.realDriver t y ∧ img a.toDrive.realDriver t y = x := by
  obtain ⟨U, -, ⟨-, h0, hinf⟩⟩ := StrongMarkov.zipChart_chord ha.2.2.1 ha.2.2.2 ha.1 ha.2.1 ht
  have hZ := (zp_stage (a := a) ⟨ha.1, ha.2.2.1.1, ha.2.2.2⟩ ht (by rw [ha.2.1]; exact ENNReal.coe_lt_top)).1
  rcases (cut_of ha ht).real_val ⟨0, ⟨le_rfl, bot_le⟩, ha.1.1.1⟩ hinf hZ.maps
      (fun x hx hx' z₀ hz₀ => LiftedFuture.zipChart_ne ha ht hx hx' hz₀) (fun x hx he => LiftedFuture.eq_pole ha ht hx he) hx with ⟨z, ⟨r, hr, e⟩, he⟩ | h
  · left; rw [he, mem_seg ha.1]; exact ⟨r, hr.2, congrArg pt e⟩
  · exact .inr h

/-- The order of the levels on the wall. -/
theorem low_real_mono {r r' h : ℝ} (hr : r ≠ 0) (h1 : |r'| ≤ |r|) (hl : low h (realPt r)) : low h (realPt r') := by
  by_cases h0 : r' = 0
  · exact .inl (by rw [h0]; exact realPt_zero)
  rcases hl with e | ⟨-, e⟩
  · rw [← realPt_zero] at e; exact absurd (realPt_inj e) hr
  · refine .inr ⟨OnePoint.coe_ne_infty _, lt_of_le_of_lt ?_ e⟩
    show Real.log ‖(r' : ℂ)‖ ≤ Real.log ‖(r : ℂ)‖
    rw [Complex.norm_real, Complex.norm_real]
    exact Real.log_le_log (abs_pos.2 h0) h1

theorem ray_abs {i : Side} {x : ℝ} (h : x ∈ i.ray) : |x| = i.sign * x := by
  cases i <;> simp only [Side.ray, Side.sign, mem_ofPred_eq] at h ⊢
  · rw [abs_of_neg (by linarith)]; ring
  · rw [abs_of_pos (by linarith)]; ring

/-- The points of the wall in the chart of the region. -/
theorem _root_.IGBlueprint.Lib.N14_1FinTrcFwd.Dom.wall_pt (hD : Dom s X f) {y : ℝ} (hy : y ∈ s.opp.ray) : ∃ r ∈ s.ray, f (realPt y) = realPt r := by
  have : f (realPt y) ∈ s.physicalRay := hD.ray ▸ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  obtain ⟨r, hr, e⟩ := this
  exact ⟨r, hr, e.symm⟩

/-- Points of the ray further from the start have lower images. -/
theorem _root_.IGBlueprint.Lib.N14_1FinTrcFwd.Dom.low_far (hD : Dom s X f) {y y' h : ℝ} (hy : y ∈ s.opp.ray) (hy' : y' ∈ s.opp.ray) (hle : |y| ≤ |y'|) (hl : low h (f (realPt y))) :
    low h (f (realPt y')) := by
  obtain ⟨r, hr, e⟩ := hD.wall_pt hy
  obtain ⟨r', hr', e'⟩ := hD.wall_pt hy'
  rw [e] at hl; rw [e']
  exact low_real_mono (ray_ne hr) (hD.wall_order hy hy' e e' hle) hl

/-- **The chart behind a slit.** -/
theorem slt_of (hD : Dom s X f) (ha : a ∈ GoodSt) (ht : 0 < t) (hi : Function.Injective a.η) (hτ : f (pt (a.η t)) ∈ half)
    (hτX : f (pt (a.η t)) ∉ X.trace) : Slt (f ∘ a.zipChart t) s.opp s X.trace (f '' (a.segment t).trace) (f (pt (a.η t))) := by
  obtain ⟨hZ, z0, z1, z2, -, z4⟩ := zp_stage (a := a) ⟨ha.1, ha.2.2.1.1, ha.2.2.2⟩ ht (by rw [ha.2.1]; exact ENNReal.coe_lt_top)
  obtain ⟨U, ⟨v, -, hU⟩, hch⟩ := StrongMarkov.zipChart_chord ha.2.2.1 ha.2.2.2 ha.1 ha.2.1 ht
  have hc := hD.cht
  have hmaps : ∀ p ∈ closure half, a.zipChart t p ∈ closure half := fun p hp => hZ.maps hp
  have htr : (a.segment t).trace ⊆ closure half := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := (mem_seg ha.1).1 hp
    exact closed_pt ((cut_of ha ht).up _ ⟨r, ⟨zero_le, hr⟩, rfl⟩)
  have hno : ∀ p ∈ half, a.zipChart t p ∉ (a.segment t).trace := fun p hp h => by
    have h1 : a.zipChart t p ∈ U := hch.1.1.2.2.1.mapsTo hp
    rw [hU] at h1
    exact (connectedComponentIn_subset _ _ h1).2 h
  have hηh : pt (a.η t) ∈ half := by
    rcases half_cases (closed_pt ((cut_of ha ht).up _ ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩)) with h1 | h1 | ⟨x, h1⟩
    · exact h1
    · exact absurd h1 (OnePoint.coe_ne_infty _)
    · exfalso
      rcases ray_or x s with rfl | hx | hx
      · rw [h1, realPt_zero, hD.f0] at hτ; exact pole_not hτ
      · refine hτX (open_sub X ?_); rw [h1, ← hD.crv]; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      · obtain ⟨r, -, e⟩ := hD.wall_pt hx
        rw [h1, e] at hτ; exact real_not r hτ
  have hS : ∀ p ∈ closure half, f p ∈ f '' (a.segment t).trace → p ∈ (a.segment t).trace := fun p hp ⟨q, hq, e⟩ =>
    hc.inj (htr hq) hp e ▸ hq
  refine ⟨N10_4Fin.zp_comp hc hZ, congrArg f z0, fun p hp e => ?_, by show f (a.zipChart t pole) = _; rw [z1, hD.f1], fun p hp e => ?_,
    fun p hp h => hno p hp (hS _ (hmaps _ (subset_closure hp)) h), fun p hp => hD.miss ⟨_, hZ.up hp, rfl⟩, fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · exact z4 (fun r hr e => hr.ne (hi e)) (N17_2Chart.mem_half.1 hηh) p hp (hc.inj (hmaps p hp) (subset_closure hηh) e)
  · exact z2 p hp (hc.inj (hmaps p hp) N1_1.pole_mem_closure_half (Eq.trans e hD.f1.symm))
  · rcases zip_val ha ht hx with h | ⟨y, hy, h⟩
    · exact .inl ⟨_, h, rfl⟩
    · right; show f _ ∈ _; rw [h, ← hD.ray]; exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  · rcases zip_val ha ht hx with h | ⟨y, hy, h⟩
    · exact .inl ⟨_, h, rfl⟩
    · right; show f _ ∈ _; rw [h]; refine open_sub X ?_
      rw [← hD.crv]; rw [N9_3Fin.opp_opp] at hy; exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  · rintro q hq ⟨b, hb, hbS⟩
    have hq' := hq
    rw [← hD.ray] at hq'
    obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hq'
    have h1 := ray_abs hy
    have hy0 : 0 < s.opp.sign * y := hy
    have hsg : s.opp.sign * (s.opp.sign * y) = y := by cases s <;> simp [Side.sign, Side.opp]
    obtain ⟨q, hq, e⟩ := rim_zip ha ht s.opp hy0 fun x hx hm => by
      have hx' : s.opp.sign * x ∈ s.opp.ray := by
        show 0 < s.opp.sign * (s.opp.sign * x)
        have : s.opp.sign * (s.opp.sign * x) = x := by cases s <;> simp [Side.sign, Side.opp]
        rw [this]; exact hy0.trans_le hx
      refine hbS _ ⟨_, hm, rfl⟩ (hD.low_far hy hx' ?_ hb)
      rw [h1, ray_abs hx']
      have : s.opp.sign * (s.opp.sign * x) = x := by cases s <;> simp [Side.sign, Side.opp]
      rw [this]; exact hx
    rw [hsg] at e
    rcases hq with rfl | rfl | ⟨x, hx, rfl⟩
    · rw [z0] at e; rw [e] at hηh; exact absurd hηh (real_not y)
    · rw [z1] at e; exact absurd e.symm (OnePoint.coe_ne_infty _)
    · exact ⟨x, hx, congrArg f e⟩
  · intro x hx hn x' hxx h hl
    have hcut := cut_of ha ht
    have hdr := drv_of ha ht
    rcases ray_val ha ht hx with h1 | ⟨y, hy, e, hal, him⟩
    · exact absurd ⟨_, h1, rfl⟩ hn
    rcases hxx.eq_or_lt with h2 | h2
    · have : x = x' := mul_left_cancel₀ (by cases s <;> simp [Side.sign, Side.opp]) h2
      rwa [← this]
    obtain ⟨z, hz, hz1, hz2⟩ := hdr.surj (s := s.opp) (m := y) (y := x') (le_of_lt hy) (by rw [hdr.loc_self hy hal, him]; exact h2)
    have hz' : z ∈ s.opp.ray := show 0 < s.opp.sign * z from lt_trans (show 0 < s.opp.sign * y from hy) hz
    have e2 := hcut.zip hz1
    rw [hz2] at e2
    show low h (f (a.zipChart t (realPt x')))
    rw [e2]
    refine hD.low_far hy hz' ?_ (by rw [← e]; exact hl)
    rw [ray_abs hy, ray_abs hz']; exact hz.le

/-! ### The marks -/

/-- The word after a part of the path. -/
theorem after_side (ho : d.w.ordered) (ha : a ∈ GoodSt) (i : Side) :
    (d.after a t).w.atSide i = (d.w.atSide i).map fun p => (loc i a.toDrive.realDriver t p.1, p.2) := by
  have key : ∀ p ∈ d.w.atSide i, a.imageOf i p.1 t - a.W t = loc i a.toDrive.realDriver t p.1 := fun p hp => by
    have hW : a.toDrive.realDriver t = a.W t := by show a.W (t : ℝ).toNNReal = _; rw [Real.toNNReal_coe]
    cases i
    · obtain ⟨j, hj⟩ := List.get_of_mem hp
      have h3 := ho.2.1 j
      have h4 : d.w.xL j = p.1 := congrArg Prod.fst hj
      rw [h4] at h3
      rw [N11_3Fin.image_left ha h3]; show _ = -_ - _; rw [hW]; rfl
    · obtain ⟨j, hj⟩ := List.get_of_mem hp
      have h3 := ho.2.2.2 j
      have h4 : d.w.xR j = p.1 := congrArg Prod.fst hj
      rw [h4] at h3
      rw [N11_3Fin.image_right ha h3]; show _ = _ - _; rw [hW]; rfl
  have e : (d.after a t).w.atSide i = (d.w.atSide i).map fun p => (a.imageOf i p.1 t - a.W t, p.2) := by cases i <;> rfl
  rw [e]
  exact List.map_congr_left fun p hp => by rw [key p hp]

theorem mark_sign (ho : d.w.ordered) {i : Side} {m : ℝ × ℝ} (hm : m ∈ d.w.atSide i) : 0 ≤ i.sign * m.1 := by
  cases i
  · obtain ⟨j, hj⟩ := List.get_of_mem hm
    have h3 := ho.2.1 j
    have h4 : d.w.xL j = m.1 := congrArg Prod.fst hj
    rw [h4] at h3; simp only [Side.sign]; linarith
  · obtain ⟨j, hj⟩ := List.get_of_mem hm
    have h3 := ho.2.2.2 j
    have h4 : d.w.xR j = m.1 := congrArg Prod.fst hj
    rw [h4] at h3; simp only [Side.sign]; linarith

/-- **The marks are not in the open region**: they are limits of points of the wall. -/
theorem mark_off (hD : Dom s X f) (ha : a ∈ GoodSt) (ht : 0 < t) {m : ℝ} (hm : 0 ≤ s.opp.sign * m) :
    f (a.zipChart t (realPt (loc s.opp a.toDrive.realDriver t m))) ∉ half := by
  intro hh
  have hZ := (zp_stage (a := a) ⟨ha.1, ha.2.2.1.1, ha.2.2.2⟩ ht (by rw [ha.2.1]; exact ENNReal.coe_lt_top)).1
  have hzp := N10_4Fin.zp_comp hD.cht hZ
  set x₀ := loc s.opp a.toDrive.realDriver t m
  have hdr := drv_of ha ht
  have hc : Continuous fun e : ℝ => realPt (x₀ + s.opp.sign * e) :=
    OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
  have h1 : Tendsto (fun e : ℝ => realPt (x₀ + s.opp.sign * e)) (𝓝[>] 0) (𝓝[closure half] realPt x₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun e => real_closed _⟩
    have := hc.tendsto 0
    simp only [mul_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hO : IsOpen half := (OnePoint.isOpenMap_coe _ N1_1.isOpen_H)
  have h2 := ((hzp.cont _ (real_closed x₀)).tendsto.comp h1).eventually (hO.mem_nhds hh)
  obtain ⟨e, he, he0⟩ := (h2.and self_mem_nhdsWithin).exists
  have hsq : s.opp.sign * s.opp.sign = 1 := by cases s <;> simp [Side.sign, Side.opp]
  obtain ⟨z, hz, hz1, hz2⟩ := hdr.surj (s := s.opp) (m := m) (y := x₀ + s.opp.sign * e) hm (by
    show s.opp.sign * x₀ < _
    have : (0 : ℝ) < e := he0
    rw [mul_add, ← mul_assoc, hsq]; linarith)
  have e2 := (cut_of ha ht).zip hz1
  rw [hz2] at e2
  obtain ⟨r, -, e3⟩ := hD.wall_pt (y := z) (show 0 < s.opp.sign * z from lt_of_le_of_lt hm hz)
  have he : f (a.zipChart t (realPt (x₀ + s.opp.sign * e))) ∈ half := he
  rw [e2, e3] at he
  exact real_not r he

theorem loc_sign (ha : a ∈ GoodSt) (ht : 0 < t) {i : Side} {m : ℝ} (hm : 0 ≤ i.sign * m) : 0 ≤ i.sign * loc i a.toDrive.realDriver t m := by
  by_contra hn
  rw [not_le] at hn
  have hdr := drv_of ha ht
  set x₀ := loc i a.toDrive.realDriver t m
  obtain ⟨z, hz, hz1, hz2⟩ := hdr.surj (s := i) (m := m) (y := x₀ / 2) hm (by show i.sign * x₀ < _; linarith)
  have hy : x₀ / 2 ∈ i.opp.ray := by
    show 0 < i.opp.sign * (x₀ / 2)
    cases i <;> simp only [Side.sign, Side.opp] at hn ⊢ <;> linarith
  have e2 := (cut_of ha ht).zip hz1
  rw [hz2] at e2
  rcases ray_val ha ht hy with h1 | ⟨y, hy', e, -, -⟩
  · rw [e2, mem_seg ha.1] at h1
    obtain ⟨r, hr, e⟩ := h1
    exact (cut_of ha ht).hit z ⟨r, ⟨zero_le, hr⟩, OnePoint.coe_injective e⟩ hz1
  · have e3 : z = y := realPt_inj (e2.symm.trans e)
    have h3 : 0 < i.opp.sign * y := hy'
    rw [← e3] at h3
    have h4 := lt_of_le_of_lt hm hz
    cases i <;> simp only [Side.sign, Side.opp] at h3 h4 <;> linarith

/-- **The marks are nearer than the points of a low level.** -/
theorem mark_le (hD : Dom s X f) (ha : a ∈ GoodSt) (ht : 0 < t) {m x b : ℝ} (hm : 0 ≤ s.opp.sign * m) (hm' : m = 0 ∨ high b (f (realPt m)))
    (hx : x ∈ s.opp.ray) (hxS : f (a.zipChart t (realPt x)) ∉ f '' (a.segment t).trace) (hl : low b (f (a.zipChart t (realPt x)))) :
    |loc s.opp a.toDrive.realDriver t m| ≤ |x| := by
  have h0 := loc_sign ha ht hm
  have hdr := drv_of ha ht
  rcases ray_val ha ht hx with h1 | ⟨y, hy, e, hal, him⟩
  · exact absurd ⟨_, h1, rfl⟩ hxS
  rw [e] at hl
  have hlt : s.opp.sign * m < s.opp.sign * y := by
    rcases hm' with rfl | hm'
    · rw [mul_zero]; exact hy
    · by_contra hn
      rw [not_lt] at hn
      have hmr : m ∈ s.opp.ray := lt_of_lt_of_le (show 0 < s.opp.sign * y from hy) hn
      exact N10_8Fin.high_not_low hm' (hD.low_far hy hmr (by rw [ray_abs hy, ray_abs hmr]; exact hn) hl)
  have h2 := (hdr.order (m := m) (show 0 < s.opp.sign * y from hy) hal (fun e => hlt.ne (by rw [e]))).2 hlt
  rw [him] at h2
  have h3 : |loc s.opp a.toDrive.realDriver t m| = s.opp.sign * loc s.opp a.toDrive.realDriver t m := by
    rw [← abs_of_nonneg h0, abs_mul]; cases s <;> simp [Side.sign, Side.opp]
  rw [h3, ray_abs hx]; exact h2

end IGBlueprint.Lib.N14_1FinTrcRom
