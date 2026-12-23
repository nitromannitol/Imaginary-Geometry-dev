import IGBlueprint.Lib.N14_1FinTrcFwdLwa
import IGBlueprint.Lib.N14_1FinTrcRomRec

/-!
# The next stop after the record

* `Nxt`: the path `y` up to the first visit of the level `-b`: its record up to `v` is good, the part after `v` is in the region of the test, the end is in `S`.
* `nxt_of_follows`: a path whose rest follows the tube of the room has this property. `rest_of_nxt`: if the rest after the stop is low, the test is passed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N14_1FinTrcRom IGBlueprint.Lib.N11_3Fin

attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {Q : Tst} {y c : Curve} {b h : ℝ} {S : Region} {A : Set Curve}

/-- The part of the box beyond the line `re = 1 / 2`. -/
def Bbx (Q : Tst) : Set Sph := Q.E.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re}

theorem bbx_closed (hQ : Q.ok) : IsClosed (Bbx Q) :=
  ((frame_compact.of_isClosed_subset (frame_compact.isClosed.inter (isClosed_le continuous_const Complex.continuous_re)) (fun _ hz => hz.1)).image_of_continuousOn
    (hQ.box.1.mono fun _ hz => hz.1)).isClosed

/-- **The path up to the next stop.** -/
structure Nxt (Q : Tst) (A : Set Curve) (S : Region) (y : Curve) : Prop where
  rec' : RecE Q (y.through Q.E.v)
  mem : (y.through Q.E.v).rev ∈ A
  in' : (y.after (y.through Q.E.v)).trace ⊆ Q.U
  off : (y.after (y.through Q.E.v)).trace ⊆ (Bbx Q)ᶜ
  fin : y.finish ∈ S

theorem meas_nxt (hQ : Q.ok) (hA : MeasurableSet A) (hS : IsOpen S) : MeasurableSet {y : Curve | Nxt Q A S y} := by
  have hv := v_closed hQ.box
  have mT : Measurable fun c : Curve => c.through Q.E.v := N37_3.measurable_through hv
  have mF := meas_after hv
  have a1 := (meas_recE hQ).preimage mT
  have a2 := hA.preimage (N12_1Fin.measurable_rev.comp mT)
  have a3 := (measurableSet_in hQ.opU).preimage mF
  have a4 := (measurableSet_in (bbx_closed hQ).isOpen_compl).preimage mF
  have a5 : MeasurableSet {c : Curve | c.finish ∈ S} := by
    have := (meas_finish hS.isClosed_compl).compl
    convert this using 1
    ext c; simp
  convert a1.inter (a2.inter (a3.inter (a4.inter a5))) using 1
  ext y
  exact ⟨fun h => ⟨h.rec', h.mem, h.in', h.off, h.fin⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- A path from the high part to the low part visits the level. -/
theorem visits {F : ℝ → Sph} (hF : ContinuousOn F I) {x : ℝ} (hx : x ∈ I) (h0 : high h (F 0)) (h1 : low h (F x)) : ∃ r ∈ Icc 0 x, F r ∈ atLevel h := by
  by_contra hn
  push Not at hn
  have hsub : Icc 0 x ⊆ I := Icc_subset_Icc_right hx.2
  have hc : IsPreconnected (F '' Icc 0 x) := isPreconnected_Icc.image _ (hF.mono hsub)
  obtain ⟨p, -, p1, p2⟩ := hc {p | high h p} {p | low h p} (N14_1.isOpen_high h) (N14_1.isOpen_low h) (by
    rintro _ ⟨r, hr, rfl⟩
    by_contra h2
    exact hn r hr ⟨fun h3 => h2 (.inl h3), fun h3 => h2 (.inr h3)⟩) ⟨_, ⟨0, ⟨le_rfl, hx.1⟩, rfl⟩, h0⟩ ⟨_, ⟨x, ⟨hx.1, le_rfl⟩, rfl⟩, h1⟩
  exact N10_8Fin.high_not_low p1 p2

theorem level_closed (h : ℝ) : IsClosed (atLevel h) :=
  (N14_1.isOpen_high h).isClosed_compl.inter (N14_1.isOpen_low h).isClosed_compl

/-- **A path whose rest follows the tube.** -/
theorem nxt_of_follows (hQ : Q.ok) {T : Tube} (hR : ∀ p, p ∈ Q.R ∨ p ∈ Q.E.area → high (-b) p) (hs : c.start = pole)
    (hT : ∀ c, T.follows c → ∃ t ∈ Icc (0 : ℝ) 1, low (-b) (c.run t) ∧ ∀ u ∈ Icc 0 t, c.run u ∈ Q.U ∧ c.run u ∈ S ∧ c.run u ∉ Bbx Q)
    (h1 : RecE Q (c.through Q.E.v)) (h2 : (c.through Q.E.v).rev ∈ A) (h3 : T.follows (c.after (c.through Q.E.v))) :
    (c.through (atLevel (-b))).finish ∈ atLevel (-b) ∧ Nxt Q A S (c.through (atLevel (-b))) := by
  have hz := run_cont c
  have hv := v_closed hQ.box
  obtain ⟨x, hx, a1, a2, e1, e2⟩ := through_seg c hv
  obtain ⟨x₂, hx₂, b1, b2, d1, d2⟩ := through_seg c (level_closed (-b))
  have hxv : c.run x ∈ Q.E.v := by have := h1.fin; rwa [e1, (seg_ends hz i0 hx).2] at this
  -- before the record is complete, the path is high
  have hi : ∀ r ∈ Icc 0 x, high (-b) (c.run r) := fun r hr => by
    have h4 : c.run r ∈ (c.through Q.E.v).trace := by rw [e1, seg_trace hz i0 hx, uIcc_of_le hx.1]; exact ⟨r, hr, rfl⟩
    refine hR _ ((rec_off (recV_of hQ h1) h4).imp_right ?_)
    rintro ⟨z, hz, e⟩; exact ⟨z, hz.1, e⟩
  obtain ⟨t, ht, t1, t2⟩ := hT _ h3
  rw [e2] at t1 t2
  obtain ⟨φ, g1, g2, g3, g4, g4', g5, g6⟩ := N11_1FinFin.clock_exists (seg_cont hz hx i1)
  have g6 : ∀ r ∈ I, (seg c.run x 1).run (φ r) = c.run (x + (1 - x) * r) := g6
  obtain ⟨r₀, hr₀, rfl⟩ := g5 t ht
  set τ := x + (1 - x) * r₀ with hτ
  have hτx : x ≤ τ := by nlinarith [hx.2, hr₀.1]
  have hτ1 : τ ≤ 1 := by nlinarith [hx.2, hr₀.2]
  rw [g6 _ hr₀] at t1
  have t2 : ∀ r ∈ Icc x τ, c.run r ∈ Q.U ∧ c.run r ∈ S ∧ c.run r ∉ Bbx Q := fun r hr => by
    rcases hx.2.eq_or_lt with h4 | h4
    · have : r = x + (1 - x) * 0 := by rw [h4] at hr; have := hr.2.trans hτ1; linarith [hr.1]
      rw [this, ← g6 0 i0]
      exact t2 _ ⟨(g3 i0).1, g1 i0 hr₀ hr₀.1⟩
    · have h5 : 0 < 1 - x := by linarith
      have h6 : (r - x) / (1 - x) ≤ r₀ := by rw [div_le_iff₀ h5]; linarith [hr.2]
      have h7 : (r - x) / (1 - x) ∈ I := ⟨div_nonneg (by linarith [hr.1]) h5.le, h6.trans hr₀.2⟩
      have h8 := t2 (φ ((r - x) / (1 - x))) ⟨(g3 h7).1, g1 h7 hr₀ h6⟩
      rwa [g6 _ h7, mul_div_cancel₀ _ h5.ne', add_sub_cancel] at h8
  have h0 : high (-b) (c.run 0) := hi 0 ⟨le_rfl, hx.1⟩
  obtain ⟨r, hr, hrl⟩ := visits hz (x := τ) ⟨hx.1.trans hτx, hτ1⟩ h0 t1
  have hx₂r : x₂ ≤ r := by
    by_contra h4
    exact b1 r ⟨hr.1, hr.2.trans hτ1⟩ (not_le.1 h4) hrl
  have hfin : c.run x₂ ∈ atLevel (-b) := by
    rcases hx₂.2.eq_or_lt with h4 | h4
    · rw [h4] at hx₂r ⊢
      rwa [le_antisymm hx₂r (hr.2.trans hτ1)]
    · exact b2 h4
  have hxx : x ≤ x₂ := by
    by_contra h4
    exact hfin.1 (hi x₂ ⟨hx₂.1, (not_le.1 h4).le⟩)
  have hx0 : 0 < x₂ := lt_of_le_of_ne hx₂.1 fun h4 => hfin.1 (h4 ▸ h0)
  have hq : x / x₂ ∈ I := ⟨div_nonneg hx.1 hx0.le, (div_le_one hx0).2 hxx⟩
  have eq : (0 : ℝ) + (x₂ - 0) * (x / x₂) = x := by rw [sub_zero, zero_add, mul_div_cancel₀ _ hx0.ne']
  have k1 : (seg c.run 0 x₂).through Q.E.v = seg c.run 0 x := by
    have := seg_through_eq hz i0 hx₂ hv hq (fun q hq1 hq2 => ?_) (by rw [eq]; exact hxv)
    · rwa [eq] at this
    · refine a1 _ ⟨by nlinarith [hq1.1], by nlinarith [hq1.2, hx₂.2]⟩ ?_
      rw [lt_div_iff₀ hx0] at hq2; linarith
  have k2 : (seg c.run 0 x₂).after (seg c.run 0 x) = seg c.run x x₂ := by
    have := seg_after hz i0 hx₂ hq
    rwa [eq] at this
  have k3 : ∀ p ∈ (seg c.run x x₂).trace, p ∈ Q.U ∧ p ∈ S ∧ p ∉ Bbx Q := by
    rw [seg_trace hz hx hx₂, uIcc_of_le hxx]
    rintro _ ⟨q, hq, rfl⟩
    exact t2 q ⟨hq.1, hq.2.trans (hx₂r.trans hr.2)⟩
  rw [d1]
  refine ⟨by rw [(seg_ends hz i0 hx₂).2]; exact hfin, ?_, ?_, ?_, ?_, ?_⟩
  · rw [k1, ← e1]; exact h1
  · rw [k1, ← e1]; exact h2
  · rw [k1, k2]; exact fun p hp => (k3 p hp).1
  · rw [k1, k2]; exact fun p hp => (k3 p hp).2.2
  · rw [(seg_ends hz i0 hx₂).2]; exact (t2 x₂ ⟨hxx, hx₂r.trans hr.2⟩).2.1

/-- **If the rest after the stop is low, the test is passed.** -/
theorem rest_of_nxt (hQ : Q.ok) {Z : Set Sph} (hZ : IsClosed Z) (hN : Nxt Q A S (c.through Z))
    (h : ∀ p ∈ (c.after (c.through Z)).trace, p ∈ Q.U ∧ p ∉ Bbx Q) : c ∈ ev Q A ∧ RestE Q (c.after (c.through Q.E.v)) := by
  have hz := run_cont c
  have hv := v_closed hQ.box
  obtain ⟨x₂, hx₂, -, -, d1, d2⟩ := through_seg c hZ
  obtain ⟨u, hu, a1, -, a3⟩ := seg_through hz i0 hx₂ hv
  simp only [sub_zero, zero_add] at a1 a3
  have hxu : x₂ * u ≤ x₂ := mul_le_of_le_one_right hx₂.1 hu.2
  have hx : x₂ * u ∈ I := ⟨mul_nonneg hx₂.1 hu.1, hxu.trans hx₂.2⟩
  obtain ⟨n1, n2, n3, n4, -⟩ := hN
  have hf := n1.fin
  rw [d1, a3, (seg_ends hz i0 hx).2] at hf
  have e1 : c.through Q.E.v = seg c.run 0 (x₂ * u) := by
    have := seg_through_eq hz i0 i1 hv hx (fun q hq1 hq2 => ?_) (by simpa using hf)
    · rw [← seg_run] at this; simpa using this
    · rw [zero_add, sub_zero, one_mul]
      rcases hx₂.1.eq_or_lt with h0 | h0
      · rw [← h0, zero_mul] at hq2; exact absurd hq1.1 (not_le.2 hq2)
      · have h1 := a1 (q / x₂) ⟨div_nonneg hq1.1 h0.le, by rw [div_le_one h0]; exact hq2.le.trans hxu⟩ (by rw [div_lt_iff₀ h0]; linarith)
        rwa [mul_div_cancel₀ _ h0.ne'] at h1
  have e2 : c.after (c.through Q.E.v) = seg c.run (x₂ * u) 1 := by
    rw [e1]
    have := seg_after hz i0 i1 hx
    rw [← seg_run] at this
    simpa using this
  have e3 : (c.through Z).through Q.E.v = c.through Q.E.v := by rw [d1, a3, e1]
  have e4 : (c.through Z).after ((c.through Z).through Q.E.v) = seg c.run (x₂ * u) x₂ := by
    rw [d1, a3]
    have := seg_after hz i0 hx₂ hu
    simpa using this
  rw [e4] at n3 n4
  rw [e3] at n1 n2
  refine ⟨⟨n1, n2⟩, fun p hp => ?_⟩
  rw [e2, seg_trace hz hx i1, uIcc_of_le hx.2] at hp
  obtain ⟨r, hr, rfl⟩ := hp
  rcases le_total r x₂ with h1 | h1
  · have h2 : c.run r ∈ (seg c.run (x₂ * u) x₂).trace := by rw [seg_trace hz hx hx₂, uIcc_of_le hxu]; exact ⟨r, ⟨hr.1, h1⟩, rfl⟩
    exact ⟨n3 h2, n4 h2⟩
  · refine h _ ?_
    rw [d2, seg_trace hz hx₂ i1, uIcc_of_le hx₂.2]
    exact ⟨r, ⟨h1, hr.2⟩, rfl⟩

end IGBlueprint.Lib.N14_1FinTrcFwd
