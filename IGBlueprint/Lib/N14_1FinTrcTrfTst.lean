import IGBlueprint.Lib.N14_1FinTrcTrfRst
import IGBlueprint.Lib.N14_1FinTrcBweAsm
import IGBlueprint.Lib.N14_1FinTrcRfiTst
import IGBlueprint.Lib.CurveMeasCore

/-!
# The test of a chord as a condition on its lower part and one on its upper part

`good_iff`, `rec_eq`: the test and the record are read from the lower part `toW c` and the upper part `fromW c`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N14_1FinTrcInn

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {Q : Tst} {c : Curve}

/-- What is used of the times of a chord which passes the line `v` and then `w`. -/
structure Tim (E : EndBox) (c : Curve) : Prop where
  stop : (E.toW c).finish ∈ E.w
  recW : E.fromW (E.fromV c) = E.fromW c
  recC : (E.fromV c).through E.w = E.crossing c
  glue : (E.crossing c).join (E.fromW c) = E.fromV c

theorem tim_of_cross {E : EndBox} (hE : E.valid) {S T : ℝ} (h : Cross E c.run S T) : Tim E c := by
  have hz := run_cont c
  have hS : S ∈ I := ⟨h.S0, h.ST.trans h.T1⟩
  have hT : T ∈ I := ⟨h.S0.trans h.ST, h.T1⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.pieces hE hz le_rfl h.S0 h.T1 le_rfl
  obtain ⟨b1, b2, b3, b4, b5⟩ := h.pieces hE hz h.S0 le_rfl h.T1 le_rfl
  rw [← seg_run] at a1 a2 a3 a4 a5
  obtain ⟨x, hx, ex, -⟩ := lin_mem' (a := S) (b := 1) (s := T) ⟨h.ST, h.T1⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [a1, (seg_ends hz I0 hT).2]; exact h.w
  · rw [a5, b4, a4]
  · rw [a5]; exact b1.trans a2.symm
  · rw [a2, a4, a5]; exact seg_join hz hS I1 hx ex

theorem cross_of_ext {E : EndBox} (hE : E.valid) (h1 : (E.toW c).finish ∈ E.w) (h2 : (E.toV c).finish ∈ E.v) :
    ∃ S T, Cross E c.run S T := by
  have hz := run_cont c
  obtain ⟨T, hT, a1, a2, a3, -⟩ := through_seg c (w_closed hE)
  have e1 : E.toW c = seg c.run 0 T := a3
  rw [e1, (seg_ends hz I0 hT).2] at h1
  obtain ⟨y, hy, b1, b2, b3⟩ := seg_through hz hT I0 (v_closed hE)
  have hσ : T + (0 - T) * y ∈ Icc 0 T := ⟨by nlinarith [hT.1, hy.2], by nlinarith [hT.1, hy.1]⟩
  have hσI : T + (0 - T) * y ∈ I := ⟨hσ.1, hσ.2.trans hT.2⟩
  have key : ∀ s ∈ I, T + (0 - T) * y < s → s ≤ T → c.run s ∉ E.v := fun s hs h2 h3 => by
    obtain ⟨u, hu, e, -⟩ := lin_mem (show s ∈ Icc 0 T from ⟨hs.1, h3⟩)
    have := b1 u hu (by
      by_contra h4
      have := not_lt.1 h4
      nlinarith [hT.1])
    rwa [← e] at this
  refine ⟨T + (0 - T) * y, T, hσ.1, hσ.2, hT.2, h1, fun s hs => a1 s ⟨hs.1, hs.2.le.trans hT.2⟩ hs.2, ?_,
    fun s hs => key s ⟨hσ.1.trans hs.1.le, hs.2.trans hT.2⟩ hs.1 hs.2⟩
  have e4 : (E.toW c).rev.through E.v = seg c.run T (T + (0 - T) * y) := by rw [e1, seg_rev hz I0 hT, b3]
  have e5 : E.toV c = seg c.run 0 (T + (0 - T) * y) := by
    unfold EndBox.toV EndBox.crossing
    rw [e4, seg_rev hz hT hσI, seg_rev hz hσI hT, e1, seg_rev hz I0 hT, seg_after hz hT I0 hy, seg_rev hz hσI I0]
  rwa [e5, (seg_ends hz I0 hσI).2] at h2

theorem good_iff (hQ : Q.ok) : Q.good c ↔ LowG Q (Q.E.toW c) ∧ UppG Q (Q.E.fromW c) := by
  constructor
  · rintro ⟨h, h'⟩
    have h0 := h
    rw [seg_run c] at h0
    obtain ⟨S, T, hc⟩ := exists_cross hQ.box (N17_2Window.continuous_run c) h0
    have ht := tim_of_cross hQ.box hc
    rw [ht.recW] at h'
    exact ⟨⟨ht.stop, h.ext, h.out, h.mid, h.tameV, h.tameW⟩, h.inn, h.off, h'⟩
  · rintro ⟨h, h'⟩
    obtain ⟨S, T, hc⟩ := cross_of_ext hQ.box h.stop h.ext.1
    have ht := tim_of_cross hQ.box hc
    refine ⟨⟨h.ext, h.out, h.mid, h'.inn, h'.off, h.tameV, h.tameW⟩, ?_⟩
    rw [ht.recW]; exact h'.rcd

theorem good_tim (hQ : Q.ok) (h : LowG Q (Q.E.toW c)) : Tim Q.E c := by
  obtain ⟨S, T, hc⟩ := cross_of_ext hQ.box h.stop h.ext.1
  exact tim_of_cross hQ.box hc

/-! ### Measurability -/

theorem meas_crs (hQ : Q.ok) : Measurable (crs Q.E) :=
  meas_rev.comp ((N37_3.measurable_through (v_closed hQ.box)).comp meas_rev)

theorem pre_eq (hQ : Q.ok) (ℓ : Curve) : pre Q.E ℓ = (ℓ.rev.after (ℓ.rev.through Q.E.v)).rev := by
  unfold pre crs; rw [N6_5Fin.rev_rev]

theorem meas_pre (hQ : Q.ok) : Measurable (pre Q.E) := by
  rw [show pre Q.E = fun z => _ from funext (pre_eq hQ)]
  exact meas_rev.comp (meas_rest meas_rev (v_closed hQ.box))

theorem meas_low (hQ : Q.ok) : MeasurableSet {ℓ : Curve | LowG Q ℓ} := by
  have hc := meas_crs hQ
  have a1 := (meas_finish (w_closed hQ.box))
  have a2 := (meas_exterior hQ.box).preimage (meas_pre hQ)
  have a3 := (measurableSet_in hQ.opU).preimage (meas_pre hQ)
  have a4 := (measurableSet_tame hQ.box (1 / 4) (3 / 8)).preimage hc
  have a5 := (measurableSet_tame hQ.box (7 / 4) (15 / 8)).preimage hc
  convert a1.inter (a2.inter (a3.inter (a4.inter a5))) using 1
  ext ℓ
  constructor
  · intro h
    have h : LowG Q ℓ := h
    exact ⟨h.stop, h.ext, h.out, ⟨h.mid, h.tameV⟩, h.mid, h.tameW⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4.1, h4.2, h5.2⟩

theorem meas_upp (hQ : Q.ok) : MeasurableSet {u : Curve | UppG Q u} := by
  have fc : IsClosed EndBox.frame := frame_compact.isClosed
  have cl : ∀ S : Set ℂ, S ⊆ EndBox.frame → IsClosed S → IsClosed (Q.E.F '' S) := fun S h1 h2 =>
    (((frame_compact.of_isClosed_subset h2 h1)).image_of_continuousOn (hQ.box.1.mono h1)).isClosed
  have a1 : MeasurableSet {u : Curve | Q.E.center u} :=
    (meas_start (w_closed hQ.box)).inter (N19_1Rep.meas_miss
      (cl {z ∈ EndBox.frame | z.re ≤ 3 / 2 ∧ |z.im| ≤ 2} (fun z hz => hz.1) (fc.inter ((isClosed_le Complex.continuous_re
        continuous_const).inter (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)))))
  convert a1.inter ((N19_1Rep.meas_miss (v_closed hQ.box)).inter (measurableSet_in hQ.opR)) using 1
  ext u
  constructor
  · intro h
    have h : UppG Q u := h
    exact ⟨h.inn, h.off, h.rcd⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, h3⟩

end IGBlueprint.Lib.N14_1FinTrc
