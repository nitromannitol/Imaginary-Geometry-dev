import IGBlueprint.Lib.N36_2FinFubPrs
import IGBlueprint.Lib.N36_2FinLaw

/-!
# Node 36.2, step `FubStep`: from the marks to almost every pair of points

`exists_list2`: a list with the point `z` and two given points.
`chosen`: in the chosen disk which contains `w`, for almost every field, the order of almost every pair of points is given by the rule and
almost every point is visited once. `fubStep`: each scaled disk has the contour and the field of a chosen disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites Open34_3 Open34_4 exists_sites)
open IGBlueprint.Lib.N32_3Fin (ctr Smp id_law)
open IGBlueprint.Lib.N34_5FinPrj (chartAt_pt points_window)
open _root_.IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)

namespace Fub

/-- **A list with the given point and two more points**, and the samples. -/
theorem exists_list2 {k : ℝ} (hk : flowing k) {z : ℂ} {L R : PlaneField → Ray} (h : Two k z L R) (a b : ℂ) :
    ∃ (q : ℕ → ℂ) (L' R' : ℕ → PlaneField → Ray) (i m : ℕ), Sites q a ∧ (∀ i, Two k (q i) (L' i) (R' i)) ∧ q i = z ∧ q m = b ∧
      L' i = L ∧ R' i = R := by
  obtain ⟨q, hq, hr⟩ := exists_sites (fun n => if n = 0 then z else b) a
  obtain ⟨i, hi⟩ := hr 0
  obtain ⟨m, hm⟩ := hr 1
  have hi : q i = z := hi
  have hm : q m = b := hm
  choose A B hAB using fun j => exists_two hk (q j)
  refine ⟨q, fun j => if j = i then L else A j, fun j => if j = i then R else B j, i, m, hq, fun j => ?_, hi, hm, ite_eq_left rfl,
    ite_eq_left rfl⟩
  by_cases hj : j = i
  · subst hj
    simp only [ite_true, hi]
    exact h
  · simp only [hj, ite_false]
    exact hAB j

variable {K : ℝ} {z w : ℂ} {L R : PlaneField → Ray}

/-- The chosen disk at a field. -/
abbrev ld (K : ℝ) (z w : ℂ) (L R : PlaneField → Ray) (h : PlaneField) : Lens := dsa (dual K) z w (L h) (R h)

/-- What is used of the chosen disk at one field. -/
structure Gd (K : ℝ) (z w : ℂ) (L R : PlaneField → Ray) (c : PlaneField → Window × SphereMap × ℝ) (f : PlaneField → HField)
    (a : PlaneField → Curve) (h : PlaneField) : Prop where
  fit : Fit (dual K) (L h) (R h) (ld K z w L R h)
  inj : InjOn (ld K z w L R h).project H
  code : (ld K z w L R h).chartCode = c h
  fld : N36_2Fin.fld (dual K) z L (ld K z w L R h) h = f h
  trv : N36_2Fin.trv (dual K) z (ld K z w L R h) h = a h

/-- **Almost every pair of points in the chosen disk.** -/
theorem chosen (hB : BlockStep) (h3 : Open34_3) (h4 : Open34_4) (hK : 4 < K) (hR : RuleAt K) (T : Two (dual K) z L R) (w : ℂ) :
    ∀ᵐ h ∂lawR (dual K) z w, Sorted K (trv (dual K) z (ld K z w L R h) h) (fld (dual K) z L (ld K z w L R h) h) ∧
      ∀ᵐ v ∂HA, Once (trv (dual K) z (ld K z w L R h) h) v := by
  have hK0 : 0 < K := by linarith
  have hk := flw hK
  have hP := isProb_plaw (good hk)
  have i0 : IsFiniteMeasure (lawR (dual K) z w) := by unfold lawR; infer_instance
  have i1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  have C := cel_of h3 h4 hk T w
  obtain ⟨-, ⟨hBF, T₀, hT₀, hTe⟩, -⟩ := cell_law h3 h4 hk T w
  have ma : AEMeasurable (fun h => trv (dual K) z (ld K z w L R h) h) (lawR (dual K) z w) := (hT₀.comp_aemeasurable hBF).congr hTe
  have mf : AEMeasurable (fun h => fld (dual K) z L (ld K z w L R h) h) (lawR (dual K) z w) :=
    N34_5FinDsk.meas_neg.comp_aemeasurable C.given.2.1
  have mc := C.code
  set c := mc.mk _ with hc
  set f := mf.mk _ with hf
  set a := ma.mk _ with ha
  have hcm : Measurable c := mc.measurable_mk
  have hfm : Measurable f := mf.measurable_mk
  have ham : Measurable a := ma.measurable_mk
  -- the good fields
  have hGd : ∀ᵐ h ∂lawR (dual K) z w, Gd K z w L R c f a h := by
    obtain ⟨q, L', R', i, S, T', rfl, rfl, rfl⟩ := exists_list hk T
    filter_upwards [ae_restrict_of_ae (geo_ae h3 h4 hk S T'), ae_restrict_mem₀ (inR_null hk T w), mc.ae_eq_mk, mf.ae_eq_mk, ma.ae_eq_mk]
      with h g1 g2 g3 g4 g5
    have g6 := (disk_ex (i := i) (L := (L' · h)) (R := (R' · h)) g1 g2).1
    exact ⟨g6, (prj_bij (i := i) (L := (L' · h)) (R := (R' · h)) g1 g6).injOn, g3, g4, g5⟩
  set G : Set PlaneField := (toMeasurable (lawR (dual K) z w) {h | ¬ Gd K z w L R c f a h})ᶜ with hG
  have hGm : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hG1 : ∀ h ∈ G, Gd K z w L R c f a h := fun h hh => by
    by_contra h'; exact hh (subset_toMeasurable _ _ h')
  have hG2 : ∀ᵐ h ∂lawR (dual K) z w, h ∈ G := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [measure_toMeasurable]; exact hGd
  -- the coordinates
  have hdf : ∀ h ∈ G, DifferentiableOn ℂ (prj (ld K z w L R h) z) H := fun h hh => (prj_diff (fit_valid (hG1 h hh).fit)).add_const _
  have hij : ∀ h ∈ G, InjOn (prj (ld K z w L R h) z) H := fun h hh x hx y hy e => (hG1 h hh).inj hx hy (add_right_cancel e)
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_crd hGm (κ := fun h => prj (ld K z w L R h) z) (fun h hh => (hdf h hh).continuousOn)
    (κ' := fun h y => value (rdc z (c h) (pt y)))
    (fun y => (N1_1.measurable_value).comp ((meas_rdc z (pt y)).comp hcm)) (fun h hh y hy => by
      show value (rdc z (c h) (pt y)) = _
      rw [← (hG1 h hh).code, rdc_code _ z (subset_closure ⟨y, hy, rfl⟩), chartAt_pt (fit_valid (hG1 h hh).fit) z hy]; rfl)
  have hAt : ∀ h ∈ G, ∀ y ∈ H, ∀ u, Φ (y, h) = u → At (ld K z w L R h) z u y := fun h hh y hy u e => by
    refine ⟨hy, ?_⟩
    rw [chartAt_pt (fit_valid (hG1 h hh).fit) z hy, ← e, hΦe h hh y hy]; rfl
  have hq1 : ∀ h ∈ G, Measure.QuasiMeasurePreserving (fun y => Φ (y, h)) HA (volume : Measure ℂ) := fun h hh =>
    qmp_chart (hdf h hh) (hij h hh) (hΦ.comp measurable_prodMk_right) fun y hy => hΦe h hh y hy
  have hi1 : ∀ h ∈ G, InjOn (fun y => Φ (y, h)) H := fun h hh x hx y hy e => hij h hh hx hy (by
    have e : Φ (x, h) = Φ (y, h) := e
    rwa [hΦe h hh x hx, hΦe h hh y hy] at e)
  have i2 : SFinite (lawR (dual K) z w) := inferInstance
  have h5 := pairs_ae hK0 hΦ ham hfm hGm hG2 hi1 hq1 (P := lawR (dual K) z w) (fun u => ?_) (fun v hv => ?_) (fun u b hne => ?_)
  · filter_upwards [h5, hG2] with h k1 hh
    rw [(hG1 h hh).trv, (hG1 h hh).fld]
    exact k1
  · obtain ⟨q, L', R', i, m, S, T', rfl, -, rfl, rfl⟩ := exists_list2 hk T u u
    obtain ⟨m, hm⟩ := S.mem
    filter_upwards [ae_restrict_of_ae (geo_ae h3 h4 hk S T')] with h g1 hh y hy e
    have g2 := (hB _ _ _ _ _ _ hk S g1 i _ (hG1 h hh).fit).2.2.1 m y (by rw [hm]; exact hAt h hh y hy u e)
    rw [← (hG1 h hh).trv]; exact g2.2.1
  · filter_upwards [ae_restrict_of_ae (ae_fit h3 h4 hK T (cts_ae hK hv)), hG2] with h g1 hh
    rw [← (hG1 h hh).fld]; exact g1 _ (hG1 h hh).fit
  · obtain ⟨q, L', R', i, m, S, T', rfl, rfl, rfl, rfl⟩ := exists_list2 hk T u b
    filter_upwards [ae_restrict_of_ae (hR u q L' R' S T')] with h g1 hh y hy e1 e2
    have g2 := g1 i m _ y.1 y.2 (hG1 h hh).fit (hAt h hh _ hy.1 _ e1) (hAt h hh _ hy.2 _ e2) (Ne.symm hne)
    rw [← (hG1 h hh).trv, ← (hG1 h hh).fld]
    exact g2

end Fub

/-- **From the marks to almost every pair of points.** -/
theorem fubStep : FubStep := by
  intro hB h3 h4 K hK hR z L R T
  have hk := flw hK
  have h1 : ∀ᵐ h ∂plaw (sd (dual K)), ∀ n : ℕ, h ∈ inR (dual K) z (denseSeq ℂ n) → _ := ae_all_iff.2 fun n =>
    (ae_restrict_iff'₀ (inR_null hk T _)).1 (Fub.chosen hB h3 h4 hK hR T (denseSeq ℂ n))
  obtain ⟨q, L', R', i, S, T', rfl, rfl, rfl⟩ := exists_list hk T
  filter_upwards [h1, geo_ae h3 h4 hk S T'] with h g1 G l hl
  obtain ⟨n, hn, hw⟩ := exists_dsa (i := i) (L := (L' · h)) (R := (R' · h)) G hl
  have hd := (disk_ex (i := i) (L := (L' · h)) (R := (R' · h)) G hn).1
  have e1 : fld (dual K) (q i) (L' i) l h = fld (dual K) (q i) (L' i) (Fub.ld K (q i) (denseSeq ℂ n) (L' i) (R' i) h) h :=
    congrArg (fun T : HField => -T) (uns_same (i := i) (L := (L' · h)) (R := (R' · h)) hk G hl hd hw (wallSection (dual K) (L' i) id h))
  have e2 : trv (dual K) (q i) l h = trv (dual K) (q i) (Fub.ld K (q i) (denseSeq ℂ n) (L' i) (R' i) h) h :=
    trv_move (i := i) (L := (L' · h)) (R := (R' · h)) G hl hd hw _
  obtain ⟨k1, k2⟩ := g1 n hn
  obtain ⟨-, -, b1, -, -, b4⟩ := hB _ _ _ _ _ _ hk S G i l hl
  refine ⟨by rw [e1, e2]; exact k1, by rw [e2]; exact k2, b4.trans (closure_mono ?_)⟩
  rintro t ⟨m, y, hy, ht⟩
  have h5 := times_of_once (b1 m y hy).2.1
  refine ⟨y, hy.1, ?_⟩
  have ht' : t ∈ (l.traversalOf (q i) ((ctr (dual K) h).side (q i) .right)).times (pt y) := ht
  rw [h5, mem_singleton_iff] at ht'
  rw [ht']; exact h5

end IGBlueprint.Lib.N36_2Fin
