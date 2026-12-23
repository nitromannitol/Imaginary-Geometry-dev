import IGBlueprint.Lib.N49_1FinNul
import IGBlueprint.Lib.N36_2FinOrd
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.CurvePartClock

/-!
# Node 49.1: the order determines a path in a chart

The proof of `OrderStep` of 36.2 for paths `α` in the sphere and the points `pt (φ v)`, where `φ` is injective on the half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_1Fin

open IGBlueprint.Lib.N36_2Fin (HA fin ae_fin ae_fin_H ac_fin fin_pos)

local notation "I" => unitInterval

/-- `α` is at `pt (φ v)` only at the time `t`. -/
def At1 (α : ℝ → Sph) (φ : ℂ → ℂ) (v : ℂ) (t : ℝ) : Prop := t ∈ I ∧ α t = pt (φ v) ∧ ∀ s ∈ I, α s = pt (φ v) → s = t

structure Vis (α : ℝ → Sph) (φ : ℂ → ℂ) : Prop where
  cont : Continuous α
  meas : Measurable φ
  crd : Crd φ
  all : ∀ v ∈ H, ∃ t ∈ I, α t = pt (φ v)
  once : ∀ᵐ v ∂HA, ∃ t, At1 α φ v t
  dense : I ⊆ closure {t | ∃ v ∈ H, At1 α φ v t}

variable {α β : ℝ → Sph} {φ : ℂ → ℂ}

/-- The first time. -/
def ta (α : ℝ → Sph) (φ : ℂ → ℂ) (v : ℂ) : ℝ := sInf (insert 1 {t ∈ I | α t = pt (φ v)})

theorem ta_eq {v : ℂ} {t : ℝ} (h : At1 α φ v t) : ta α φ v = t := by
  have e : {t ∈ I | α t = pt (φ v)} = {t} := Set.eq_singleton_iff_unique_mem.2 ⟨⟨h.1, h.2.1⟩, fun s hs => h.2.2 s hs.1 hs.2⟩
  unfold ta
  rw [e, csInf_insert ⟨t, fun s hs => (mem_singleton_iff.1 hs).ge⟩ (singleton_nonempty t), csInf_singleton]
  exact inf_eq_right.2 h.1.2

namespace Vis

variable (h : Vis α φ)
include h

theorem ta_mem {v : ℂ} (hv : v ∈ H) : ta α φ v ∈ I ∧ α (ta α φ v) = pt (φ v) := by
  obtain ⟨t, ht, he⟩ := h.all v hv
  have hc : IsClosed {t ∈ I | α t = pt (φ v)} := isClosed_Icc.inter (isClosed_singleton.preimage h.cont)
  have hb : BddBelow {t ∈ I | α t = pt (φ v)} := ⟨0, fun s hs => hs.1.1⟩
  have h2 := hc.csInf_mem ⟨t, ht, he⟩ hb
  have e : ta α φ v = sInf {t ∈ I | α t = pt (φ v)} := by
    unfold ta
    rw [csInf_insert hb ⟨t, ht, he⟩]
    exact inf_eq_right.2 h2.1.2
  rw [e]; exact h2

theorem ta_meas : Measurable (ta α φ) := by
  have : BorelSpace Sph := ⟨rfl⟩
  have hb : ∀ v, BddBelow (insert (1:ℝ) {t ∈ I | α t = pt (φ v)}) := fun v => ⟨0, by rintro s (rfl | hs); exacts [zero_le_one, hs.1.1]⟩
  refine measurable_of_Iic fun c => ?_
  rcases le_or_gt 1 c with hc | hc
  · have : ta α φ ⁻¹' Iic c = univ := eq_univ_of_forall fun v => (csInf_le (hb v) (mem_insert _ _)).trans hc
    rw [this]; exact MeasurableSet.univ
  have e : ta α φ ⁻¹' Iic c = (fun v => pt (φ v)) ⁻¹' (α '' Icc 0 c) := by
    ext v
    constructor
    · intro hv
      have hcl : IsClosed (insert (1:ℝ) {t ∈ I | α t = pt (φ v)}) := by
        rw [insert_eq]; exact isClosed_singleton.union (isClosed_Icc.inter (isClosed_singleton.preimage h.cont))
      have h2 := hcl.csInf_mem ⟨1, mem_insert _ _⟩ (hb v)
      have hv' : ta α φ v ≤ c := hv
      rcases h2 with h3 | h3
      · exact absurd (h3 ▸ hv' : (1:ℝ) ≤ c) (not_le.2 hc)
      · exact ⟨_, ⟨h3.1.1, hv'⟩, h3.2⟩
    · rintro ⟨s, hs, e⟩
      exact (csInf_le (hb v) (mem_insert_of_mem _ ⟨⟨hs.1, hs.2.trans hc.le⟩, e⟩)).trans hs.2
  rw [e]
  exact (PathMeasurable.measurable_pt.comp h.meas) (isCompact_Icc.image h.cont).isClosed.measurableSet

/-- **Near a point which is visited once.** -/
theorem near {v : ℂ} {t ε : ℝ} (hv : v ∈ H) (ht : At1 α φ v t) (hε : 0 < ε) :
    ∃ O : Set ℂ, IsOpen O ∧ v ∈ O ∧ O ⊆ H ∧ ∀ w ∈ O, ∀ s ∈ I, α s = pt (φ w) → |s - t| < ε := by
  set C : Set ℝ := I ∩ {r | ε ≤ |r - t|}
  have hCc : IsCompact C := isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
  have h1 : IsClosed (α '' C) := (hCc.image h.cont).isClosed
  have hv1 : pt (φ v) ∉ α '' C := by
    rintro ⟨r, ⟨hr, hr2⟩, e⟩
    rw [ht.2.2 r hr e] at hr2
    simp only [mem_ofPred_eq, sub_self, abs_zero] at hr2
    linarith
  have h2 : ContinuousOn (fun w => pt (φ w)) H := OnePoint.continuous_coe.comp_continuousOn h.crd.diff.continuousOn
  refine ⟨H ∩ (fun w => pt (φ w)) ⁻¹' (α '' C)ᶜ, h2.isOpen_inter_preimage openH h1.isOpen_compl, ⟨hv, hv1⟩, inter_subset_left, ?_⟩
  intro w hw s hs e
  by_contra hh
  exact hw.2 ⟨s, ⟨hs, not_lt.1 hh⟩, e⟩

/-- The law of the first time. -/
theorem law_atom (t : ℝ) : (fin.map (ta α φ)) {t} = 0 := by
  rw [Measure.map_apply h.ta_meas (measurableSet_singleton t)]
  have h1 : ∀ᵐ w ∂HA, pt (φ w) ≠ α t := by
    rw [ae_restrict_iff' openH.measurableSet]
    have hs : {w | ¬(w ∈ H → pt (φ w) ≠ α t)}.Subsingleton := by
      intro a ha b hb
      simp only [mem_ofPred_eq, not_forall, not_not] at ha hb
      obtain ⟨a1, a2⟩ := ha
      obtain ⟨b1, b2⟩ := hb
      exact h.crd.inj a1 b1 (pt_inj (a2.trans b2.symm))
    exact hs.measure_zero volume
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [ae_fin h1, ae_fin_H] with w h2 h3 h4
  have h5 := (h.ta_mem h3).2
  rw [mem_singleton_iff.1 h4] at h5
  exact h2 h5.symm

end Vis

/-- The distribution function of the first time. -/
def dd (α : ℝ → Sph) (φ : ℂ → ℂ) (t : ℝ) : ℝ := (fin.map (ta α φ)).real (Ioc 0 t)

namespace Vis

variable (h : Vis α φ)
include h

theorem dd_cont : ContinuousOn (dd α φ) I := by
  have : NullSingletonClass (fin.map (ta α φ)) := ⟨h.law_atom⟩
  have h1 : Continuous fun b => ∫ x in (0 : ℝ)..b, (1 : ℝ) ∂(fin.map (ta α φ)) :=
    intervalIntegral.continuous_primitive (fun a b => intervalIntegrable_const) 0
  refine h1.continuousOn.congr fun t ht => ?_
  show dd α φ t = ∫ x in (0 : ℝ)..t, (1 : ℝ) ∂(fin.map (ta α φ))
  rw [intervalIntegral.integral_of_le ht.1]
  simp [dd]

theorem dd_pos {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) : 0 < (fin.map (ta α φ)) (Ioc s t) := by
  have hm : (s+t)/2 ∈ I := ⟨by linarith, by linarith⟩
  obtain ⟨r, ⟨v, hv, hr⟩, hd⟩ := Metric.mem_closure_iff.1 (h.dense hm) ((t-s)/4) (by linarith)
  obtain ⟨O, hO, hvO, hOH, hn⟩ := h.near hv hr (show 0 < (t-s)/4 by linarith)
  refine (fin_pos hO hOH ⟨v, hvO⟩).trans_le ?_
  rw [Measure.map_apply h.ta_meas measurableSet_Ioc]
  refine measure_mono fun w hw => ?_
  have h1 := abs_lt.1 (hn w hw _ (h.ta_mem (hOH hw)).1 (h.ta_mem (hOH hw)).2)
  rw [Real.dist_eq] at hd
  have h2 := abs_lt.1 hd
  exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

theorem dd_mono : StrictMonoOn (dd α φ) I := by
  intro s hs t ht hst
  have e : Ioc 0 t = Ioc 0 s ∪ Ioc s t := (Ioc_union_Ioc_eq_Ioc hs.1 hst.le).symm
  unfold dd
  rw [e, measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
  have := ENNReal.toReal_pos (h.dd_pos hs.1 hst ht.2).ne' (measure_ne_top _ _)
  show _ < _ + ((fin.map (ta α φ)) (Ioc s t)).toReal
  linarith

theorem ta_ne (t : ℝ) : ∀ᵐ w ∂fin, ta α φ w ≠ t := by
  have := h.law_atom t
  rw [Measure.map_apply h.ta_meas (measurableSet_singleton _)] at this
  exact measure_eq_zero_iff_ae_notMem.1 this

theorem dd_one : dd α φ 1 = fin.real univ := by
  unfold dd Measure.real
  rw [Measure.map_apply h.ta_meas measurableSet_Ioc]
  congr 1
  refine measure_congr ?_
  filter_upwards [h.ta_ne 0, ae_fin_H] with w h1 h2
  have h3 := (h.ta_mem h2).1
  exact propext ⟨fun _ => trivial, fun _ => ⟨lt_of_le_of_ne h3.1 (Ne.symm h1), h3.2⟩⟩

omit h in
theorem dd_zero : dd α φ 0 = 0 := by simp [dd]

/-- The distribution function as an isomorphism. -/
def iso : I ≃o Icc (0 : ℝ) (fin.real univ) := by
  have hm : ∀ t : I, dd α φ t ∈ Icc (0 : ℝ) (fin.real univ) := fun t => by
    rw [← dd_zero (α := α) (φ := φ), ← h.dd_one]
    exact ⟨h.dd_mono.monotoneOn unitInterval.zero_mem t.2 t.2.1, h.dd_mono.monotoneOn t.2 unitInterval.one_mem t.2.2⟩
  refine StrictMono.orderIsoOfSurjective (fun t : I => (⟨dd α φ t, hm t⟩ : Icc (0 : ℝ) (fin.real univ)))
    (fun s t hst => h.dd_mono s.2 t.2 hst) fun y => ?_
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc (zero_le_one' ℝ) h.dd_cont (by rw [dd_zero, h.dd_one]; exact y.2)
  exact ⟨⟨t, ht⟩, Subtype.ext e⟩

theorem iso_apply (t : I) : (h.iso t : ℝ) = dd α φ t := rfl

theorem dd_ta (v : ℂ) : dd α φ (ta α φ v) = fin.real {w | ta α φ w < ta α φ v} := by
  unfold dd Measure.real
  rw [Measure.map_apply h.ta_meas measurableSet_Ioc]
  congr 1
  refine measure_congr ?_
  filter_upwards [h.ta_ne 0, h.ta_ne (ta α φ v), ae_fin_H] with w h1 h2 h3
  have h4 := (h.ta_mem h3).1
  exact propext ⟨fun h => lt_of_le_of_ne h.2 h2, fun h => ⟨lt_of_le_of_ne h4.1 (Ne.symm h1), le_of_lt h⟩⟩

end Vis

/-- **The order of almost every pair of points determines the path.** -/
theorem order_raw (hα : Vis α φ) (hβ : Vis β φ) (h : ∀ᵐ p ∂HA.prod HA, ta α φ p.2 < ta α φ p.1 ↔ ta β φ p.2 < ta β φ p.1) :
    Curve.ofFun α = Curve.ofFun β := by
  set e : I ≃o I := hα.iso.trans hβ.iso.symm with he
  have key : ∀ᵐ v ∂HA, ∀ t : I, At1 α φ v t → α t = β (e t) := by
    filter_upwards [Measure.ae_ae_of_ae_prod h, hβ.once, ae_restrict_mem openH.measurableSet] with v h1 h3 hv t ht
    have e1 : dd α φ (ta α φ v) = dd β φ (ta β φ v) := by
      rw [hα.dd_ta, hβ.dd_ta]
      unfold Measure.real
      congr 1
      refine measure_congr ?_
      filter_upwards [ae_fin h1] with w hw using propext hw
    have e2 : ta α φ v = t := ta_eq ht
    obtain ⟨m1, m2⟩ := hβ.ta_mem hv
    have e3 : e t = ⟨ta β φ v, m1⟩ := by
      rw [he, OrderIso.trans_apply, OrderIso.symm_apply_eq]
      refine Subtype.ext ?_
      rw [Vis.iso_apply, Vis.iso_apply, ← e2]
      exact e1
    rw [e3, ht.2.1]; exact m2.symm
  have hd : Dense {t : I | α t = β (e t)} := fun t => Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨r, ⟨v, hv, hr⟩, hd⟩ := Metric.mem_closure_iff.1 (hα.dense t.2) (ε/2) (by positivity)
    obtain ⟨O, hO, hvO, hOH, hn⟩ := hα.near hv hr (half_pos hε)
    have h0 : ∃ᵐ w ∂HA, w ∈ O := by
      refine frequently_ae_iff.2 ?_
      show HA O ≠ 0
      rw [Measure.restrict_apply hO.measurableSet, inter_eq_left.2 hOH]
      exact (hO.measure_pos volume ⟨v, hvO⟩).ne'
    obtain ⟨w, hw, h1, s, h2⟩ := (h0.and_eventually (key.and hα.once)).exists
    refine ⟨⟨s, h2.1⟩, h1 ⟨s, h2.1⟩ h2, ?_⟩
    have h3 := hn w hw _ h2.1 h2.2.1
    calc dist t ⟨s, h2.1⟩ = dist (t : ℝ) s := rfl
      _ ≤ dist (t : ℝ) r + dist r s := dist_triangle _ _ _
      _ < ε/2 + ε/2 := add_lt_add hd (by rw [dist_comm]; exact h3)
      _ = ε := by ring
  let a : RawCurve := ⟨fun t : I => α t, hα.cont.comp continuous_subtype_val⟩
  let b : RawCurve := ⟨fun t : I => β t, hβ.cont.comp continuous_subtype_val⟩
  have hc : IsClosed {t : I | α t = β (e t)} := isClosed_eq a.continuous (b.continuous.comp e.continuous)
  have h2 : a = b.comp ⟨e, e.continuous⟩ := ContinuousMap.ext fun t => by
    have := hd.closure_eq
    rw [hc.closure_eq] at this
    exact (this ▸ mem_univ t : t ∈ {t : I | α t = β (e t)})
  rw [N17_2Chart.ofFun_eq (p := a) fun _ => rfl, N17_2Chart.ofFun_eq (p := b) fun _ => rfl, h2]
  exact Quot.sound (N5_2.matchCost_comp_zero _ e.continuous e.monotone (map_bot e) (map_top e))

end IGBlueprint.Lib.N49_1Fin
