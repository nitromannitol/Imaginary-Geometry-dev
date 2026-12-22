import IGBlueprint.Lib.N77_3FinFirstStp
import IGBlueprint.Lib.N6_5Closed
import IGBlueprint.Lib.N9_1FinFour

/-!
# Node 77.3, first clause: the chord with two weights at the origin

`supp_rev`: the reversal keeps the support. `supp_adj`: the chord of the word `(l; r)` is close to each path in the open
half-plane with positive probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real ENNReal

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ}

theorem ends_near (a : Curve) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ C : Curve, (changeEnds a).fd C < δ → a.fd (changeEnds C) < ε := by
  have h1 : Continuous changeEnds :=
    (N17_2Chart.continuous_mapCurve N17_2Rev.continuous_exchange).comp N17_2Rev.continuous_rev
  obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 (h1.continuousAt (x := changeEnds a)) ε hε
  refine ⟨δ, hδ, fun C h3 => ?_⟩
  have h4 := h2 (x := C) (by rw [dist_comm]; exact h3)
  rw [dist_comm, N6_5Fin.changeEnds_invol] at h4
  exact h4

theorem tilt_pos (hk : ordinary k) {v : Word} (hv : v.legal) (l : Marks) :
    ∀ᵐ c ∂chordal k v, 0 < sideTilt k l c := by
  have h1 : ∀ᵐ c ∂chordal k v, ∀ i : Fin l.length, (l.get i).1 ≠ 0 → realPt (-((l.get i).1)⁻¹) ∉ c.trace := by
    refine ae_all_iff.2 fun i => ?_
    by_cases h : (l.get i).1 = 0
    · exact .of_forall fun c h' => absurd h h'
    · exact (N14_2.ordinary_polar hk hv (neg_ne_zero.2 (inv_ne_zero h))).mono fun c hc _ => hc
  filter_upwards [h1, N5_3Fin.legal_good hk hv] with c h2 h3
  refine Finset.prod_pos fun i _ => ?_
  by_cases h : (l.get i).1 = 0
  · simp only [h, ite_true]; exact one_pos
  · simp only [h, ite_false]
    exact Real.rpow_pos_of_pos (N6_5Fin.sideD_pos h3 (h2 i h)) _

/-- **The support under reversal.** -/
theorem supp_rev (hk4 : flowing k) {w : Word} (hw : w.legal) (h : w.atMostOne) (H : Supp k w.check) : Supp k w := by
  have hk : ordinary k := ⟨hk4.1, hk4.2.le⟩
  intro a ha ε hε
  obtain ⟨hi, -, -, htilt⟩ := N6_5Fin.Closed.n6_5 k w hk4 hw h
  have hv := N7_1K.legal_check hw
  obtain ⟨δ, hδ, h1⟩ := ends_near a hε
  intro hnull
  refine H _ (N9_4Fin.middle_ends ha) δ hδ (measure_mono_null (t := changeEnds ⁻¹' {C | a.fd C < ε})
    (fun C hC => h1 C hC) ?_)
  set E : Set Curve := {C | a.fd C < ε} with hE
  have hEm : MeasurableSet E := (isOpen_lt (continuous_const.dist continuous_id) continuous_const).measurableSet
  have hx := N17_2Rev.measurable_changeEnds
  have h2 : reverseLaw (chordal k w) (changeEnds ⁻¹' E) = 0 := by
    show ((chordal k w).map changeEnds) _ = 0
    rw [Measure.map_apply hx (hx hEm)]
    refine (congrArg _ ?_).trans hnull
    ext C
    show a.fd (changeEnds (changeEnds C)) < ε ↔ a.fd C < ε
    rw [N6_5Fin.changeEnds_invol]
  rw [htilt, normalize, Measure.smul_apply, smul_eq_mul] at h2
  have hP := StageLaw.isProbabilityMeasure_chordal hk.1 hv.1
  have hfin : weight (chordal k w.check) (powers k w) univ ≠ ⊤ := by
    rw [weight, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (Integrable.lintegral_lt_top hi).ne
  have h3 := (mul_eq_zero.1 h2).resolve_left (ENNReal.inv_ne_zero.2 hfin)
  refine withDensity_absolutelyContinuous' (f := fun x => ENNReal.ofReal (powers k w x))
    hi.1.aemeasurable.ennreal_ofReal ?_ h3
  filter_upwards [tilt_pos hk hv w.right, tilt_pos hk hv w.left] with c c1 c2
  exact (ENNReal.ofReal_pos.2 (mul_pos c1 c2)).ne'

theorem total_check (w : Word) (t : Side) : w.check.total t.opp = w.cum t 0 := by
  have e : w.check.atSide t.opp = w.checkSide t := by cases t <;> rfl
  rw [total_list, e, N14_1.cum_list', Word.checkSide, List.map_cons, List.sum_cons, total_list, List.map_map,
    List.map_reverse, List.sum_reverse]
  simp only [abs_nonpos_iff]
  induction w.atSide t with
  | nil => simp
  | cons m l ih =>
    by_cases h : m.1 = 0
    · simp only [List.map_cons, List.sum_cons, h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        not_false_eq_true, List.filter_cons_of_neg, ite_true]
      linarith
    · simp only [List.map_cons, List.sum_cons, h, ne_eq, not_false_eq_true, decide_true, List.filter_cons_of_pos,
        ite_false, Function.comp_apply]
      linarith

theorem one_of_snd {w : Word} {b : Side → ℝ} (h : ∀ s, (w.atSide s).map Prod.snd = [b s]) : w.atMostOne := by
  intro s x hx y hy
  obtain ⟨m, hm, -⟩ := List.map_eq_singleton_iff.1 (h s)
  obtain ⟨⟨c, hc⟩, -⟩ := hx
  obtain ⟨⟨d, hd⟩, -⟩ := hy
  rw [hm, List.mem_singleton] at hc hd
  exact congrArg Prod.fst (hc.trans hd.symm)

/-- **The support for the word `(l; r)`.** -/
theorem supp_adj (hk4 : flowing k) {l r : ℝ} (hl : -2 < l) (hr : -2 < r) :
    Supp k (.adjacent l r) := by
  have hk : ordinary k := ⟨hk4.1, hk4.2.le⟩
  have hw : (Word.adjacent l r).legal := N7_1.legal_adj hl hr
  refine supp_step hk hw fun v hv hv0 hvw => ?_
  have h1 : v.atMostOne := one_of_snd (b := fun s => s.select l r) fun s => by rw [hvw]; cases s <;> rfl
  refine supp_rev hk4 hv h1 (supp_step hk (N7_1K.legal_check hv) fun u hu hu0 huw => ?_)
  refine supp_tot hk hk.2 hu hu0 fun s => ?_
  have h2 := total_check v s.opp
  rw [N9_4Fin.opp_opp', hv0] at h2
  rw [total_list, huw, ← total_list, h2]

end IGBlueprint.Lib.N77_3Fin.Sup
