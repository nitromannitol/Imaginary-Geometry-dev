import IGBlueprint.Lib.N36_2FinCrv
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.PathMeasurable

/-!
# Node 36.2, step `OrderStep`

The law `nu A` of the first time of a random point of the half-plane has no atoms and charges each interval, so its distribution function
is a homeomorphism of the unit interval. For almost every `v` its value at the time of `v` is the area of the points before `v`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint

/-- A finite measure with the null sets of the area. -/
def fin : Measure ℂ := HA.toFinite

instance : IsFiniteMeasure fin := by unfold fin; infer_instance

theorem fin_ac : fin ≪ HA := by unfold fin; exact toFinite_absolutelyContinuous _

theorem ac_fin : HA ≪ fin := by unfold fin; exact absolutelyContinuous_toFinite _

theorem measH : MeasurableSet H := (isOpen_lt continuous_const Complex.continuous_im).measurableSet

theorem fin_pos {O : Set ℂ} (hO : IsOpen O) (hH : O ⊆ H) (hn : O.Nonempty) : 0 < fin O := by
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have h1 : HA O = 0 := ac_fin h0
  rw [Measure.restrict_apply hO.measurableSet, inter_eq_left.2 hH] at h1
  exact (hO.measure_pos volume hn).ne' h1

theorem ae_fin {p : ℂ → Prop} (h : ∀ᵐ v ∂HA, p v) : ∀ᵐ v ∂fin, p v := fin_ac.ae_le h

theorem ae_fin_H : ∀ᵐ v ∂fin, v ∈ H := ae_fin (ae_restrict_mem measH)

/-- The first time of a point. -/
def tau (A : Curve) (w : ℂ) : ℝ := A.firstTime {pt w}

theorem meas_pair (A : Curve) : Measurable fun w : ℂ => (A, pt w) := Measurable.prodMk measurable_const PathMeasurable.measurable_pt

theorem meas_tau' (A : Curve) : Measurable ((fun z : Curve × Sph => z.1.firstTime {z.2}) ∘ fun w : ℂ => (A, pt w)) :=
  Measurable.comp N14_1.measurable_firstTime_point (meas_pair A)

theorem meas_tau (A : Curve) : Measurable (tau A) := meas_tau' A

variable {A B : Curve}

theorem tau_mem (hA : A.trace = closure half) {w : ℂ} (hw : w ∈ H) : tau A w ∈ A.times (pt w) := by
  have h1 : pt w ∈ A.trace := by rw [hA]; exact subset_closure ⟨w, hw, rfl⟩
  obtain ⟨t, ht, he⟩ := h1
  have hc : IsClosed (A.times (pt w)) := by
    have : A.times (pt w) = unitInterval ∩ A.run ⁻¹' {pt w} := rfl
    rw [this]; exact isClosed_Icc.inter (isClosed_singleton.preimage (cont A))
  have hb : BddBelow (A.times (pt w)) := ⟨0, fun s hs => hs.1.1⟩
  have h2 := hc.csInf_mem ⟨t, ht, he⟩ hb
  have e : tau A w = sInf (A.times (pt w)) := by
    show sInf (insert 1 (A.times (pt w))) = _
    rw [csInf_insert hb ⟨t, ht, he⟩]
    exact inf_eq_right.2 h2.1.2
  rw [e]; exact h2

/-- The law of the first time of a point. -/
def nu (A : Curve) : Measure ℝ := fin.map (tau A)

instance : IsFiniteMeasure (nu A) := by unfold nu; infer_instance

theorem nu_atom (hA : A.trace = closure half) (t : ℝ) : nu A {t} = 0 := by
  unfold nu
  rw [Measure.map_apply (meas_tau A) (measurableSet_singleton t)]
  have h1 : ∀ᵐ w ∂fin, w ≠ value (A.run t) := by
    refine ae_fin ((Measure.restrict_le_self.absolutelyContinuous).ae_le ?_)
    exact measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := (volume : Measure ℂ)) (value (A.run t)))
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [h1, ae_fin_H] with w h2 h3 h4
  have h5 := (tau_mem hA h3).2
  rw [mem_singleton_iff.1 h4] at h5
  exact h2 (by rw [h5]; rfl)

theorem nu_noAtoms (hA : A.trace = closure half) : NullSingletonClass (nu A) := ⟨nu_atom hA⟩

/-- The distribution function. -/
def cd (A : Curve) (t : ℝ) : ℝ := (nu A).real (Ioc 0 t)

theorem cd_cont (hA : A.trace = closure half) : ContinuousOn (cd A) unitInterval := by
  have := nu_noAtoms hA
  have h1 : Continuous fun b => ∫ x in (0 : ℝ)..b, (1 : ℝ) ∂nu A :=
    intervalIntegral.continuous_primitive (fun a b => intervalIntegrable_const) 0
  refine h1.continuousOn.congr fun t ht => ?_
  show cd A t = ∫ x in (0 : ℝ)..t, (1 : ℝ) ∂nu A
  rw [intervalIntegral.integral_of_le ht.1]
  simp [cd]

theorem cd_pos (hA : A.trace = closure half) (h : Sparse A) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    0 < nu A (Ioc s t) := by
  have hm : (s+t)/2 ∈ unitInterval := ⟨by linarith, by linarith⟩
  obtain ⟨r, ⟨v, hv, hr⟩, hd⟩ := Metric.mem_closure_iff.1 (h.2 hm) ((t-s)/4) (by linarith)
  obtain ⟨O, hO, hvO, hOH, hn⟩ := near hv hr (show 0 < (t-s)/4 by linarith)
  refine (fin_pos hO hOH ⟨v, hvO⟩).trans_le ?_
  unfold nu
  rw [Measure.map_apply (meas_tau A) measurableSet_Ioc]
  refine measure_mono fun w hw => ?_
  have h1 := abs_lt.1 (hn w hw _ (tau_mem hA (hOH hw)))
  rw [Real.dist_eq] at hd
  have h2 := abs_lt.1 hd
  exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

theorem cd_mono (hA : A.trace = closure half) (h : Sparse A) : StrictMonoOn (cd A) unitInterval := by
  intro s hs t ht hst
  have e : Ioc 0 t = Ioc 0 s ∪ Ioc s t := (Ioc_union_Ioc_eq_Ioc hs.1 hst.le).symm
  unfold cd
  rw [e, measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
  have := ENNReal.toReal_pos (cd_pos hA h hs.1 hst ht.2).ne' (measure_ne_top _ _)
  show _ < _ + (nu A (Ioc s t)).toReal
  linarith

theorem cd_zero : cd A 0 = 0 := by simp [cd]

theorem cd_one (hA : A.trace = closure half) : cd A 1 = fin.real univ := by
  have := nu_noAtoms hA
  unfold cd nu Measure.real
  rw [Measure.map_apply (meas_tau A) measurableSet_Ioc]
  congr 1
  refine measure_congr ?_
  have h0 : ∀ᵐ w ∂fin, tau A w ≠ 0 := by
    have := nu_atom hA 0
    unfold nu at this
    rw [Measure.map_apply (meas_tau A) (measurableSet_singleton _)] at this
    exact measure_eq_zero_iff_ae_notMem.1 this
  filter_upwards [h0, ae_fin_H] with w h1 h2
  have h3 := (tau_mem hA h2).1
  exact propext ⟨fun _ => trivial, fun _ => ⟨lt_of_le_of_ne h3.1 (Ne.symm h1), h3.2⟩⟩

/-- The distribution function as an isomorphism of ordered sets. -/
def iso (hA : A.trace = closure half) (h : Sparse A) : unitInterval ≃o Icc (0 : ℝ) (fin.real univ) := by
  have hm : ∀ t : unitInterval, cd A t ∈ Icc (0 : ℝ) (fin.real univ) := fun t => by
    rw [← cd_zero (A := A), ← cd_one hA]
    exact ⟨(cd_mono hA h).monotoneOn unitInterval.zero_mem t.2 t.2.1, (cd_mono hA h).monotoneOn t.2 unitInterval.one_mem t.2.2⟩
  refine StrictMono.orderIsoOfSurjective (fun t : unitInterval => (⟨cd A t, hm t⟩ : Icc (0 : ℝ) (fin.real univ)))
    (fun s t hst => (cd_mono hA h) s.2 t.2 hst) fun y => ?_
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc (zero_le_one' ℝ) (cd_cont hA) (by rw [cd_zero, cd_one hA]; exact y.2)
  exact ⟨⟨t, ht⟩, Subtype.ext e⟩

theorem iso_apply (hA : A.trace = closure half) (h : Sparse A) (t : unitInterval) : (iso hA h t : ℝ) = cd A t := rfl

/-- At the time of `v` the distribution function is the area of the points before `v`. -/
theorem cd_tau (hA : A.trace = closure half) (v : ℂ) :
    cd A (tau A v) = fin.real {w | Prior A w v} := by
  unfold cd nu Measure.real
  rw [Measure.map_apply (meas_tau A) measurableSet_Ioc]
  congr 1
  refine measure_congr ?_
  have h0 : ∀ᵐ w ∂fin, tau A w ≠ 0 := by
    have := nu_atom hA 0
    unfold nu at this
    rw [Measure.map_apply (meas_tau A) (measurableSet_singleton _)] at this
    exact measure_eq_zero_iff_ae_notMem.1 this
  have h1 : ∀ᵐ w ∂fin, tau A w ≠ tau A v := by
    have := nu_atom hA (tau A v)
    unfold nu at this
    rw [Measure.map_apply (meas_tau A) (measurableSet_singleton _)] at this
    exact measure_eq_zero_iff_ae_notMem.1 this
  filter_upwards [h0, h1, ae_fin_H] with w h1 h2 h3
  have h4 := (tau_mem hA h3).1
  refine propext ⟨fun h => lt_of_le_of_ne h.2 h2, fun h => ⟨lt_of_le_of_ne h4.1 (Ne.symm h1), le_of_lt h⟩⟩

/-- **The order of almost every pair of points determines the curve.** -/
theorem orderStep : OrderStep := by
  intro A B hA hB sA sB h
  set e : unitInterval ≃o unitInterval := (iso hA sA).trans (iso hB sB).symm with he
  have key : ∀ᵐ v ∂HA, ∀ t : unitInterval, A.times (pt v) = {(t : ℝ)} → A.rep t = B.rep (e t) := by
    filter_upwards [Measure.ae_ae_of_ae_prod h, sA.1, sB.1] with v h1 h2 h3 t ht
    have e1 : cd A (tau A v) = cd B (tau B v) := by
      rw [cd_tau hA, cd_tau hB]
      unfold Measure.real
      congr 1
      refine measure_congr ?_
      filter_upwards [ae_fin h1] with w hw using propext hw
    have e2 : tau A v = t := first_eq ht
    obtain ⟨m1, m2⟩ := first_mem h3
    have e3 : e t = ⟨tau B v, m1⟩ := by
      rw [he, OrderIso.trans_apply, OrderIso.symm_apply_eq]
      refine Subtype.ext ?_
      rw [iso_apply, iso_apply, ← e2]
      exact e1
    rw [e3, ← N1_2.run_eq_rep, ← N1_2.run_eq_rep]
    have h5 : (t : ℝ) ∈ A.times (pt v) := by rw [ht]; rfl
    rw [h5.2]
    exact m2.symm
  have hd : Dense {t : unitInterval | A.rep t = B.rep (e t)} := fun t => Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨r, ⟨v, hv, hr⟩, hd⟩ := Metric.mem_closure_iff.1 (sA.2 t.2) (ε/2) (by positivity)
    obtain ⟨O, hO, hvO, hOH, hn⟩ := near hv hr (half_pos hε)
    have h0 : ∃ᵐ w ∂HA, w ∈ O := by
      refine frequently_ae_iff.2 ?_
      show HA O ≠ 0
      rw [Measure.restrict_apply hO.measurableSet, inter_eq_left.2 hOH]
      exact (hO.measure_pos volume ⟨v, hvO⟩).ne'
    obtain ⟨w, hw, h1, h2⟩ := (h0.and_eventually (key.and sA.1)).exists
    obtain ⟨m1, m2⟩ := first_mem h2
    refine ⟨⟨_, m1⟩, h1 ⟨_, m1⟩ (times_of_once h2), ?_⟩
    have h3 := hn w hw _ ⟨m1, m2⟩
    calc dist t ⟨_, m1⟩ = dist (t : ℝ) (A.firstTime {pt w}) := rfl
      _ ≤ dist (t : ℝ) r + dist r (A.firstTime {pt w}) := dist_triangle _ _ _
      _ < ε/2 + ε/2 := add_lt_add hd (by rw [dist_comm]; exact h3)
      _ = ε := by ring
  have hc : IsClosed {t : unitInterval | A.rep t = B.rep (e t)} := isClosed_eq A.rep.continuous (B.rep.continuous.comp e.continuous)
  have hall : ∀ t : unitInterval, A.rep t = B.rep (e t) := fun t => by
    have := hd.closure_eq
    rw [hc.closure_eq] at this
    exact (this ▸ mem_univ t : t ∈ {t : unitInterval | A.rep t = B.rep (e t)})
  have h2 : A.rep = B.rep.comp ⟨e, e.continuous⟩ := ContinuousMap.ext hall
  rw [← CurveMeas.ofRaw_rep A, ← CurveMeas.ofRaw_rep B, h2]
  exact Quot.sound (N5_2.matchCost_comp_zero _ e.continuous e.monotone (map_bot e) (map_top e))

end IGBlueprint.Lib.N36_2Fin
