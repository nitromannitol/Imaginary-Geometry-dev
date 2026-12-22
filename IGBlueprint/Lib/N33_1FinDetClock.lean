import IGBlueprint.Lib.N33_1FinDetFair

/-!
# Node 33.1: existence and uniqueness of the area clock

`clockStep`: the curve on the inverse of its area clock (`clk`) is an area clock, and it is the only one, since every
area clock reads the curve on a monotone change of time which is the area of the past.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N33_1FinDet

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N33_1Fin

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-! ### The area of a window -/

/-- The area of the window, on the sphere. -/
def winM (U : Window) : Measure Sph := (volume.restrict (points U)).map pt

theorem emb_pt : MeasurableEmbedding pt := OnePoint.isOpenEmbedding_coe.measurableEmbedding

theorem winM_apply (U : Window) (S : Set Sph) : winM U S = volume (points U ∩ pt ⁻¹' S) := by
  unfold winM
  rw [emb_pt.map_apply, Measure.restrict_apply' (s := points U) U.isOpen.measurableSet, inter_comm]

theorem winM_real (U : Window) : (winM U).real univ = areaLength U := by
  rw [measureReal_def, winM_apply, preimage_univ, inter_univ]; rfl

instance (U : Window) : NullSingletonClass (winM U) := ⟨fun x => by
  rw [winM_apply]
  refine (Set.Subsingleton.measure_zero (fun a ha b hb => ?_) _)
  exact OnePoint.coe_injective (show pt a = pt b from ha.2.trans hb.2.symm)⟩

theorem finite_winM {U : Window} (hU : Bornology.IsBounded (points U)) : IsFiniteMeasure (winM U) :=
  ⟨by rw [winM_apply]; exact (measure_mono inter_subset_left).trans_lt hU.measure_lt_top⟩

theorem fair_of {U : Window} {c : Curve} (h1 : onSphere U ⊆ c.trace) (h2 : Grows U c) : Fair (winM U) c := by
  refine ⟨by rw [winM_apply]; exact h2.1, fun a b ha hab hb => by rw [winM_apply]; exact h2.2 a b ha hab hb, ?_⟩
  rw [winM_apply, show points U ∩ pt ⁻¹' c.traceᶜ = ∅ from ?_, measure_empty]
  exact eq_empty_of_forall_notMem fun z hz => hz.2 (h1 ⟨z, hz.1, rfl⟩)

/-! ### The clock -/

section Clk

variable {ν : Measure Sph} [IsFiniteMeasure ν] [NullSingletonClass ν] {c : Curve}

/-- The clock as an order isomorphism. -/
def Fair.iso (h : Fair ν c) : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (big ν c) h.strictMono h.surjective

theorem Fair.iso_apply (h : Fair ν c) (t : ℝ) : h.iso t = big ν c t := rfl

/-- The curve on the clock of its measure. -/
def Fair.clk (h : Fair ν c) (t : ℝ) : Sph := c.run (h.iso.symm t)

theorem Fair.clk_big (h : Fair ν c) (t : ℝ) : h.clk (big ν c t) = c.run t := by
  unfold Fair.clk; rw [← h.iso_apply, OrderIso.symm_apply_apply]

theorem run_low (c : Curve) {t : ℝ} (ht : t ≤ 0) : c.run t = c.start := by
  unfold Curve.start; rw [N17_2Window.run_eq, N17_2Window.run_eq, projIcc_of_le_left _ ht, projIcc_of_le_left _ le_rfl]

theorem run_high (c : Curve) {t : ℝ} (ht : 1 ≤ t) : c.run t = c.finish := by
  unfold Curve.finish; rw [N17_2Window.run_eq, N17_2Window.run_eq, projIcc_of_right_le _ ht, projIcc_of_right_le _ le_rfl]

theorem Fair.iso_mem (h : Fair ν c) {t : ℝ} (ht : t ∈ Icc 0 (ν.real univ)) : h.iso.symm t ∈ I := by
  have h0 : h.iso 0 = 0 := big_low le_rfl
  have h1 : h.iso 1 = ν.real univ := by rw [h.iso_apply, big_high h le_rfl]; ring
  exact ⟨h.iso.le_symm_apply.2 (h0.trans_le ht.1), h.iso.symm_apply_le.2 (ht.2.trans_eq h1.symm)⟩

theorem Fair.clk_low (h : Fair ν c) {t : ℝ} (ht : t ≤ 0) : h.clk t = c.start :=
  run_low c (h.iso.symm_apply_le.2 (ht.trans_eq (big_low le_rfl).symm))

theorem Fair.clk_high (h : Fair ν c) {t : ℝ} (ht : ν.real univ ≤ t) : h.clk t = c.finish :=
  run_high c (h.iso.le_symm_apply.2 (by rw [h.iso_apply, big_high h le_rfl]; linarith))

theorem Fair.clk_cont (h : Fair ν c) : Continuous h.clk :=
  (N17_2Window.continuous_run c).comp h.iso.symm.continuous

theorem Fair.clk_area (h : Fair ν c) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ ν.real univ) :
    ν.real (h.clk '' Icc s t) = t - s := by
  have e : h.clk '' Icc s t = c.run '' Icc (h.iso.symm s) (h.iso.symm t) := by
    show (c.run ∘ h.iso.symm) '' _ = _
    rw [image_comp, OrderIso.image_Icc]
  have h1 := h.iso_mem ⟨hs, hst.trans ht⟩
  have h2 := h.iso_mem ⟨hs.trans hst, ht⟩
  rw [e, h.add h1.1 (h.iso.symm.monotone hst) h2.2, ← big_mem h1, ← big_mem h2, ← h.iso_apply, ← h.iso_apply,
    OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]

theorem Fair.clk_curve (h : Fair ν c) (hT : 0 < ν.real univ) : Curve.ofFun (fun u => h.clk (ν.real univ * u)) = c := by
  have hin : ∀ u : I, ν.real univ * u ∈ Icc 0 (ν.real univ) := fun u =>
    ⟨mul_nonneg hT.le u.2.1, mul_le_of_le_one_right hT.le u.2.2⟩
  let p : RawCurve := ⟨fun u => h.clk (ν.real univ * u), h.clk_cont.comp (by fun_prop)⟩
  have e1 : Curve.ofFun (fun u => h.clk (ν.real univ * u)) = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw fun u => rfl
  rw [e1, ← N17_2Chart.ofRaw_rep c]
  refine N6_3.ofRaw_comp_mono (ψ := fun u => ⟨h.iso.symm (ν.real univ * u), h.iso_mem (hin u)⟩) ?_ ?_ ?_ ?_ fun u => ?_
  · exact (h.iso.symm.continuous.comp (by fun_prop)).subtype_mk _
  · intro u v huv
    exact Subtype.coe_le_coe.1 (h.iso.symm.monotone (mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 huv) hT.le))
  · refine Subtype.ext ?_
    show h.iso.symm (ν.real univ * (0 : ℝ)) = 0
    rw [mul_zero, OrderIso.symm_apply_eq]; exact (big_low le_rfl).symm
  · refine Subtype.ext ?_
    show h.iso.symm (ν.real univ * (1 : ℝ)) = 1
    rw [mul_one, OrderIso.symm_apply_eq, h.iso_apply, big_high h le_rfl]; ring
  · exact N17_2Chart.run_coe c ⟨_, h.iso_mem (hin u)⟩

/-- Every clock with the area property is `clk`. -/
theorem Fair.clk_unique (h : Fair ν c) (hT : 0 < ν.real univ) {b : ℝ → Sph} (hb : Continuous b)
    (hc : Curve.ofFun (fun u => b (ν.real univ * u)) = c)
    (ha : ∀ t, 0 ≤ t → t ≤ ν.real univ → ν.real (b '' Icc 0 t) = t) {t : ℝ} (ht : t ∈ Icc 0 (ν.real univ)) : b t = h.clk t := by
  set T := ν.real univ
  obtain ⟨φ, hφ⟩ := N17_3Fin.clocked_fun (q := fun u => b (T * u)) (hb.comp (by fun_prop)).continuousOn
  rw [hc] at hφ
  have h0 : φ 0 = 0 := by
    obtain ⟨u, hu, he⟩ := hφ.surj (show (0 : ℝ) ∈ I from ⟨le_rfl, zero_le_one⟩)
    exact le_antisymm ((hφ.mono ⟨le_rfl, zero_le_one⟩ hu hu.1).trans he.le) (hφ.maps ⟨le_rfl, zero_le_one⟩).1
  have hu : t / T ∈ I := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).2 ht.2⟩
  have hTu : T * (t / T) = t := mul_div_cancel₀ _ hT.ne'
  have e1 : c.run '' Icc 0 (φ (t / T)) = b '' Icc 0 t := by
    have h1 := hφ.image ⟨le_rfl, zero_le_one⟩ hu hu.1
    have h2 := hφ.image' ⟨le_rfl, zero_le_one⟩ hu
    rw [h0] at h1 h2
    rw [subset_antisymm h1 h2]
    show (b ∘ fun u => T * u) '' _ = _
    rw [image_comp, image_mul_left_Icc hT.le hu.1, mul_zero, hTu]
  have e2 : ar ν c (φ (t / T)) = t := by unfold ar; rw [e1]; exact ha t ht.1 ht.2
  have e3 : h.iso.symm t = φ (t / T) := by
    rw [OrderIso.symm_apply_eq, h.iso_apply, big_mem (hφ.maps hu), e2]
  have e4 := hφ.run (t / T) hu
  simp only [hTu] at e4
  rw [← e4]; unfold Fair.clk; rw [e3]

end Clk

theorem areaLength_pos {U : Window} (hU : Bornology.IsBounded (points U)) (hne : (points U).Nonempty) : 0 < areaLength U :=
  ENNReal.toReal_pos (U.isOpen.measure_pos volume hne).ne' hU.measure_lt_top.ne

theorem area_iff {U : Window} (hU : Bornology.IsBounded (points U)) {S : Set Sph} {r : ℝ} (hr : 0 ≤ r) :
    volume (points U ∩ pt ⁻¹' S) = ENNReal.ofReal r ↔ (winM U).real S = r := by
  have := finite_winM hU
  rw [← winM_apply, measureReal_def]
  constructor
  · intro h; rw [h, ENNReal.toReal_ofReal hr]
  · intro h; rw [← h, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem clk_areaClock {U : Window} (hU : Bornology.IsBounded (points U)) (hne : (points U).Nonempty) {c : Curve}
    [IsFiniteMeasure (winM U)] (h : Fair (winM U) c) : areaClock U c h.clk := by
  have hT := areaLength_pos hU hne
  have e := winM_real U
  refine ⟨h.clk_cont, fun t ht => h.clk_low ht, fun t ht => h.clk_high (e.trans_le ht), ?_, fun s t hs hst ht => ?_⟩
  · have := h.clk_curve (e.symm ▸ hT); rwa [e] at this
  · rw [area_iff hU (sub_nonneg.2 hst)]; exact h.clk_area hs hst (ht.trans_eq e.symm)

theorem areaClock_eq {U : Window} (hU : Bornology.IsBounded (points U)) (hne : (points U).Nonempty) {c : Curve}
    [IsFiniteMeasure (winM U)] (h : Fair (winM U) c) {b : ℝ → Sph} (hb : areaClock U c b) : b = h.clk := by
  have hT := areaLength_pos hU hne
  have e := winM_real U
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  funext t
  rcases le_total t 0 with ht | ht
  · rw [h2 t ht, h.clk_low ht]
  rcases le_total (areaLength U) t with ht' | ht'
  · rw [h3 t ht', h.clk_high (e.trans_le ht')]
  refine h.clk_unique (e.symm ▸ hT) h1 (by rw [e]; exact h4) (fun s hs hs' => ?_) ⟨ht, ht'.trans_eq e.symm⟩
  have := h5 0 s le_rfl hs (hs'.trans_eq e)
  rwa [area_iff hU (by linarith), sub_zero] at this

/-- The area parametrization is the clock. -/
theorem areaPath_eq {U : Window} (hU : Bornology.IsBounded (points U)) (hne : (points U).Nonempty) {c : Curve}
    [IsFiniteMeasure (winM U)] (h : Fair (winM U) c) : areaPath U c = h.clk :=
  areaClock_eq hU hne h (Classical.epsilon_spec ⟨_, clk_areaClock hU hne h⟩)

/-- **Step 9: the area clock.** -/
theorem _root_.IGBlueprint.Lib.N33_1Fin.clockStep : ClockStep := by
  intro U hU hne c hc hg
  have := finite_winM hU
  have h := fair_of hc hg
  exact ⟨h.clk, clk_areaClock hU hne h, fun b hb => areaClock_eq hU hne h hb⟩

end IGBlueprint.Lib.N33_1FinDet
