import IGBlueprint.Lib.N78_MxdPul
import IGBlueprint.Lib.N78_MxdFol
import IGBlueprint.Lib.N78_MhqFin
import IGBlueprint.Lib.N78_MvcPar

/-!
# Node 78.1, `corr_cell`: `flowMean` after the change of the target

`stopLaw`: the law of the stopped line. `target_mean`: for words whose heights correspond under `z ↦ z/(z+1)`, the stopped lines have one law in the two
coordinates, and almost surely their means `flowMean` are one function in the two coordinates.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N78_Mxd

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N15_8Fin (Turned mv tw)

variable {k : ℝ} {w v : Word} {S : Set Sph}

/-- The law of the line of the word `w` stopped at `S`. -/
def stopLaw (k : ℝ) (w : Word) (S : Set Sph) : Measure Curve := (paired k w).map fun x => x.1.through S

theorem stopLaw_eq (hk : flowing k) (hw : w.ready) (hS : IsClosed S) : stopLaw k w S = (w.field k).map (stp k w S) := by
  have hG := N47_3Fin.graph_spec hk.1 hw.1
  unfold stopLaw
  rw [N78_Mst.paired_eq hk.1 hw.1 hG]
  exact Measure.map_map (g := fun x : Curve × HField => x.1.through S) (f := fun h : HField => (graphPath k w h, h))
    ((N37_3.measurable_through hS).comp measurable_fst) (hG.1.prodMk measurable_id)

theorem stopLaw_chord (hk : flowing k) (hw : w.ready) (hS : IsClosed S) : stopLaw k w S = (chordal k w).map fun c => c.through S := by
  rw [← N15_6.paired_fst hk.1 hw.1, Measure.map_map (N37_3.measurable_through hS) measurable_fst]
  rfl

/-- The stopped line has area zero. -/
theorem ae_thin (hk : flowing k) (hw : w.ready) (hS : IsClosed S) :
    ∀ᵐ c ∂stopLaw k w S, ∀ᵐ z ∂volume.restrict QuantumZipper.H, z ∈ H ∧ z ∉ c.finiteTrace := by
  have hP : IsProbabilityMeasure (paired k w) := N4_1.isProbabilityMeasure_paired hk.1 hw.1
  have hT : Measurable fun x : Curve × HField => x.1.through S := (N37_3.measurable_through hS).comp measurable_fst
  have hP' : IsProbabilityMeasure (stopLaw k w S) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 hP
  have hH : MeasurableSet QuantumZipper.H := QuantumZipper.isOpen_H.measurableSet
  refine N78_Mhq.off_swap _ _ ?_
  filter_upwards [ae_restrict_mem hH] with z hz
  have hms : MeasurableSet {c : Curve | z ∈ (N4_5K.offTr c : Set ℂ)} := (measurable_id.prodMk measurable_const) N78_Kmv.measurable_off
  unfold stopLaw
  rw [ae_map_iff hT.aemeasurable hms]
  exact (N78_Mhq.ae_off (S := S) hk hw hz).mono fun x hx => ⟨hz, hx⟩

/-- The comparison of two means at almost every point is a measurable condition on the curve. -/
theorem meas_rel (hk : flowing k) (w v : Word) {T : SphereMap} (hT : Continuous T) {m : ℂ → ℂ} (hm : Measurable m) {b : ℂ → ℝ} (hb : Measurable b) :
    MeasurableSet {c : Curve | ∀ᵐ z ∂volume.restrict QuantumZipper.H, flowMean k v c z = flowMean k w (c.map T) (m z) + b z} := by
  have hTm : Measurable fun c : Curve => c.map T := N61_1.measurable_cmap hT
  have hF := N78_Kme.flowMeas k hk.1 hk.2
  have h1 : Measurable fun p : Curve × ℂ => flowMean k v p.1 p.2 := hF.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  have h2 : Measurable fun p : Curve × ℂ => flowMean k w (p.1.map T) (m p.2) + b p.2 :=
    (hF.comp (measurable_const.prodMk ((hTm.comp measurable_fst).prodMk (hm.comp measurable_snd)))).add (hb.comp measurable_snd)
  have h3 : MeasurableSet {p : Curve × ℂ | ¬ flowMean k v p.1 p.2 = flowMean k w (p.1.map T) (m p.2) + b p.2} := (measurableSet_eq_fun h1 h2).compl
  have h4 := measurable_measure_prodMk_left (ν := volume.restrict QuantumZipper.H) h3
  exact h4 (measurableSet_singleton 0)

/-! ### Two words of one pair -/

theorem graph_same (h : paired k w = paired k v) : graphPath k w = graphPath k v := by unfold graphPath FieldGraph; rw [h]

/-- **Two words with the same law of the pair** have the same mean along the stopped line. -/
theorem same_word (hk : flowing k) (hw : w.ready) (hv : v.ready) (h : paired k w = paired k v) (hS : IsClosed S) :
    ∀ᵐ g ∂w.field k, EqOn (flowMean k v (stp k w S g)) (flowMean k w (stp k w S g)) (H \ (stp k w S g).finiteTrace) := by
  have hf : w.field k = v.field k := by rw [← N37_3.paired_snd hk.1 hw.1, h, N37_3.paired_snd hk.1 hv.1]
  have hs : stp k w S = stp k v S := by unfold stp; rw [graph_same h]
  have f1 := stp_facts hk hw hS
  have f2 := stp_facts hk hv hS
  have c2 := fun φ => stop_cond hk hv hS φ
  rw [← hf, ← hs] at f2
  simp only [← hf, ← hs] at c2
  have key : ∀ φ : HTest, ∀ᵐ g ∂w.field k, regular hWin (flowMean k v (stp k w S g)) φ = regular hWin (flowMean k w (stp k w S g)) φ := fun φ =>
    (c2 φ).symm.trans (stop_cond hk hw hS φ)
  filter_upwards [ae_all_iff.2 fun n : ℕ => ae_all_iff.2 fun i : ℕ => key (N78_Kmn.bmp n (TopologicalSpace.denseSeq ℂ i)), f1, f2] with g a b c
  refine N78_Kmv.eq_of_bumps (QuantumZipper.isOpen_H.sdiff (ChartChoice.isClosed_finiteTrace _)) sdiff_subset
    (fun z hz => (c.2 z hz).1.continuousAt.continuousWithinAt) (fun z hz => (b.2 z hz).1.continuousAt.continuousWithinAt) fun n i _ => ?_
  rw [← N25_2.regular_apply c.1, ← N25_2.regular_apply b.1]
  exact a n i

/-! ### The change of the target -/

theorem mv_eq {z : ℂ} (hz : z ∈ H) : z + 1 ≠ 0 ∧ N16_1Fin.mob 1 (pt z) = pt (mv 1 1 z) := by
  have h : z + ((1 : ℝ) : ℂ) ≠ 0 := N15_8Fin.add_ne hz
  have h' : 1 + ((1 : ℝ) : ℂ) * z ≠ 0 := by rwa [Complex.ofReal_one, one_mul, add_comm, ← Complex.ofReal_one]
  refine ⟨by rwa [Complex.ofReal_one] at h, ?_⟩
  rw [mob_pt h']
  congr 1
  unfold N15_8Fin.mv
  rw [Complex.ofReal_one, one_mul]
  rw [Complex.ofReal_one, one_mul] at h'
  have h2 : z + 1 ≠ 0 := by rwa [add_comm]
  field_simp; ring

/-- The point `z` is off the curve exactly when its image is off the image. -/
theorem mv_off {c : Curve} {z : ℂ} (hz : z ∈ H) (h : z ∉ c.finiteTrace) : mv 1 1 z ∉ (c.map (N16_1Fin.mob 1)).finiteTrace := fun h' => by
  have h' : pt (mv 1 1 z) ∈ (c.map (N16_1Fin.mob 1)).trace := h'
  rw [trace_map' (N16_1Fin.continuous_mob 1), ← (mv_eq hz).2, (mob_inj 1).mem_set_image] at h'
  exact h h'

theorem mv_conf : SupercriticalConformalCovariance.IsConformalBijection (mv 1 1) H H :=
  ⟨N15_8Fin.differentiableOn_mv, fun _ hz => N15_8Fin.mv_mem hz, N15_8Fin.injOn_mv, N15_8Fin.image_mv.ge⟩

/-- The measurable map of curves under `z ↦ z/(z+1)`. -/
theorem meas_map {T : SphereMap} (hT : Continuous T) : Measurable fun c : Curve => c.map T := N61_1.measurable_cmap hT

/-- **The change of the target** for words in normal form. -/
theorem turned_mean (hk : flowing k) (hw : w.ready) (hv : v.ready) (h : Turned k w v) (hS : IsClosed S) (hp : pole ∈ S) (h0 : pt 0 ∉ S)
    (hfar : ∀ t : ℝ, 1 ≤ t → realPt t ∈ S) (hbad : ∀ (s : Side) (r : ℝ), 0 ≤ r → w.cum s r ≤ -2 → realPt (s.sign * r) ∈ S) :
    ∀ᵐ g ∂w.field k, stp k w S g = (stp k v (N16_1Fin.mob 1 ⁻¹' S) (N15_8Fin.through 1 1 (chi k) g)).map (N16_1Fin.mob 1) ∧
      EqOn (flowMean k v (stp k v (N16_1Fin.mob 1 ⁻¹' S) (N15_8Fin.through 1 1 (chi k) g)))
        (fun z => flowMean k w (stp k w S g) (mv 1 1 z) + 2 * chi k * (z + 1).arg)
        (H \ (stp k v (N16_1Fin.mob 1 ⁻¹' S) (N15_8Fin.through 1 1 (chi k) g)).finiteTrace) := by
  have hc := N16_1Fin.continuous_mob 1
  have hc' := N16_1Fin.continuous_mob (-1)
  have p := turned_path hk hw hv h hS hp h0 hfar hbad
  have hβ : ContinuousOn (fun z => -chi k * tw 1 z) H := continuousOn_const.mul N15_8Fin.continuousOn_tw
  have m := pull_mean hk hw hv mv_conf hβ (Θ := N15_8Fin.through 1 1 (chi k)) (N15_8Fin.measurable_through _) (fun _ => rfl) (N15_8Fin.turned_law h)
    hS (hS.preimage hc) (meas_map hc) (meas_map hc') p (p.mono fun g hg => by
      show _ = (stp k w S g).map _
      rw [show stp k w S g = _ from hg, map_cancel hc hc' (mob_inv 1)]; rfl)
    (p.mono fun g hg z hz h' => by rw [show stp k w S g = _ from hg]; exact mv_off hz h')
  filter_upwards [p, m] with g a b
  refine ⟨a, fun z hz => ?_⟩
  rw [b hz]
  simp only [N15_8Fin.tw, Complex.ofReal_one]
  ring

/-- **The change of the target**, for words whose heights correspond off a countable set. -/
theorem target_mean (hk : flowing k) (hw : w.ready) (hv : v.ready) {B : Set ℝ} (hB : B.Countable)
    (hd : ∀ x ∉ B, v.heights k x = w.heights k (1 - (x + 1)⁻¹) + if x < -1 then 2 * π * chi k else 0)
    (hS : IsClosed S) (hp : pole ∈ S) (h0 : pt 0 ∉ S)
    (hfar : ∀ t : ℝ, 1 ≤ t → realPt t ∈ S) (hbad : ∀ (s : Side) (r : ℝ), 0 ≤ r → w.cum s r ≤ -2 → realPt (s.sign * r) ∈ S) :
    stopLaw k w S = (stopLaw k v (N16_1Fin.mob 1 ⁻¹' S)).map (fun c => c.map (N16_1Fin.mob 1)) ∧
    ∀ᵐ c ∂stopLaw k v (N16_1Fin.mob 1 ⁻¹' S), ∀ᵐ z ∂volume.restrict QuantumZipper.H,
      flowMean k v c z = flowMean k w (c.map (N16_1Fin.mob 1)) (mv 1 1 z) + 2 * chi k * (z + 1).arg := by
  obtain ⟨w₁, v₁, hw₁, hv₁, hT, -, hcum⟩ := QTurn.turned_of hw hv hB hd
  have hs₁ : (∀ s r, w₁.cum s r = w.cum s r) := hcum
  have pw : paired k w₁ = paired k w :=
    N33_1FinBd.paired_eq_of_heights hk.1 hw₁.1 hw.1 finite_empty fun y _ => by rw [N14_1.heights_eq_of_cum hw₁.1 hw.1 fun s r _ => hcum s r]
  have pv : paired k v₁ = paired k v := by
    have h1 : ∀ x ∉ B ∪ v₁.marks, v₁.heights k x = v.heights k x := fun x hx => by
      rw [mem_union, not_or] at hx
      rw [(hT.data x hx.2).2.2, hd x hx.1, N14_1.heights_eq_of_cum hw₁.1 hw.1 fun s r _ => hcum s r]
    refine N33_1FinBd.paired_eq_of_heights hk.1 hv₁.1 hv.1 finite_empty fun y _ => ?_
    rw [N14_1.heights_eq_of_cum hv₁.1 hv.1 fun s r hr =>
      QAbs.cum_of_heights hk.1 hv₁.1 hv.1 (hB.union (N7_1H.finite_marks v₁).countable) h1 s hr]
  have hc := N16_1Fin.continuous_mob 1
  have hS' : IsClosed (N16_1Fin.mob 1 ⁻¹' S) := hS.preimage hc
  have hΘ : Measurable (N15_8Fin.through 1 1 (chi k)) := N15_8Fin.measurable_through _
  have hlaw := N15_8Fin.turned_law hT
  have key := turned_mean hk hw₁ hv₁ hT hS hp h0 hfar fun s r hr h => hbad s r hr (hcum s r ▸ h)
  have hQ : Measurable fun g => stp k v₁ (N16_1Fin.mob 1 ⁻¹' S) (N15_8Fin.through 1 1 (chi k) g) := (stp_meas hk hv₁ hS').comp hΘ
  have eQ : stopLaw k v (N16_1Fin.mob 1 ⁻¹' S) = (w₁.field k).map fun g => stp k v₁ (N16_1Fin.mob 1 ⁻¹' S) (N15_8Fin.through 1 1 (chi k) g) := by
    have : stopLaw k v (N16_1Fin.mob 1 ⁻¹' S) = stopLaw k v₁ (N16_1Fin.mob 1 ⁻¹' S) := by unfold stopLaw; rw [pv]
    rw [this, stopLaw_eq hk hv₁ hS', ← hlaw, Measure.map_map (stp_meas hk hv₁ hS') hΘ]
    rfl
  have eP : stopLaw k w S = (w₁.field k).map (stp k w₁ S) := by
    have : stopLaw k w S = stopLaw k w₁ S := by unfold stopLaw; rw [pw]
    rw [this, stopLaw_eq hk hw₁ hS]
  constructor
  · rw [eP, eQ, Measure.map_map (meas_map hc) hQ]
    exact Measure.map_congr (key.mono fun g hg => hg.1)
  have thin := ae_thin hk hv hS'
  have mR := meas_rel hk w v hc (m := mv 1 1) (by unfold N15_8Fin.mv; fun_prop) (b := fun z => 2 * chi k * (z + 1).arg)
    (measurable_const.mul (Complex.measurable_arg.comp (measurable_id.add_const 1)))
  rw [eQ] at thin ⊢
  refine (ae_map_iff hQ.aemeasurable mR).2 ?_
  have e2 : ∀ᵐ g ∂w₁.field k, _ := ae_of_ae_map hΘ.aemeasurable (by rw [hlaw]; exact same_word hk hv₁ hv pv hS')
  filter_upwards [key, ae_of_ae_map hQ.aemeasurable thin, e2, same_word hk hw₁ hw pw hS] with g a b c d
  filter_upwards [b] with z hz
  rw [c hz, a.2 hz, ← a.1]
  have h1 : mv 1 1 z ∈ H \ (stp k w₁ S g).finiteTrace := ⟨N15_8Fin.mv_mem hz.1, by rw [a.1]; exact mv_off hz.1 hz.2⟩
  rw [d h1]

end IGBlueprint.Lib.N78_Mxd
