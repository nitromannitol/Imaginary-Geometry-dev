import IGBlueprint.Lib.N8_2FinFar
import IGBlueprint.Lib.N8_2FinGerm
import IGBlueprint.Lib.N8_2FinOsc
import IGBlueprint.Lib.N8_2FinMk
import IGBlueprint.Lib.N8_3FinAgree
import IGBlueprint.Lib.N8_3FinGlue

/-!
# Node 8.2: means of functionals of the driver at small times for words that agree near the root

`transfer`: let `w` be ready and `v` legal with the same cumulatives below `X`. Up to a small time and
while the driver is small, the means of a functional of the driver under the two stage laws are close.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint
open IGBlueprint.Lib.N6_1 IGBlueprint.Lib.N8_2Cmp
open IGBlueprint.Lib.N8_1Fin (rdr rdr_spec)
open IGBlueprint.Lib.N8_3Fin (cut farSet measurable_cut agree_of_cut fiber_coupling)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem outB_eq (R : ℝ) : outB R = farSet R := by
  ext p
  induction p using OnePoint.rec with
  | infty => exact ⟨fun _ => N8_3Fin.pole_mem_farSet R, fun _ => .inl rfl⟩
  | coe z =>
    refine Iff.trans ?_ (N8_3Fin.pt_mem_farSet (R := R) (z := z)).symm
    exact ⟨fun h => h.resolve_left (OnePoint.coe_ne_infty z), fun h => .inr h⟩

/-- The error of the comparison. -/
def terr (k S : ℝ) (R X : ℝ) : ℝ≥0∞ := ENNReal.ofReal √(Real.exp (2 * (S * R / X) ^ 2 / k) - 1)

variable {k : ℝ} {w v : Word} {R X : ℝ}

theorem cut_close (hk : 0 < k) (hw : w.ready) (hv : v.ready) (hR : 0 < R) (hX : 10 * R ≤ X)
    (hc : ∀ s r, 0 ≤ r → r < X → w.cum s r = v.cum s r) {A : Set Curve} (hA : MeasurableSet A) :
    chordal k v (cut R ⁻¹' A) ≤ chordal k w (cut R ⁻¹' A) + terr k (massTot w v) R X := by
  have hcm := far_cmp hk hw hv hR hX hc
  rw [outB_eq] at hcm
  have h1 := tv_stopA_le hk hcm
  have : IsProbabilityMeasure (chordal k w) := StageLaw.isProbabilityMeasure_chordal hk hw.1
  have : IsProbabilityMeasure (chordal k v) := StageLaw.isProbabilityMeasure_chordal hk hv.1
  have e : ∀ u, stopA (farSet R) k u A = chordal k u (cut R ⁻¹' A) := fun u =>
    Measure.map_apply (measurable_cut R) hA
  have : IsFiniteMeasure (stopA (farSet R) k w) := by unfold stopA; infer_instance
  have : IsFiniteMeasure (stopA (farSet R) k v) := by unfold stopA; infer_instance
  have h2 := (N25_2.le_tv (μ := stopA (farSet R) k w) (ν := stopA (farSet R) k v) hA).trans h1
  rw [e, e] at h2
  have h3 := (abs_le.1 h2).1
  rw [← ENNReal.ofReal_toReal (measure_ne_top (chordal k v) _),
    ← ENNReal.ofReal_toReal (measure_ne_top (chordal k w) _), terr, ← ENNReal.ofReal_add
      ENNReal.toReal_nonneg (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The stages whose driver is at most `r₀` up to `t`. -/
def Sm (r₀ : ℝ) (t : ℝ≥0) : Set Stage := {a | oA t 1 a.W ≤ r₀}

theorem measurableSet_sm (r₀ : ℝ) (t : ℝ≥0) : MeasurableSet (Sm r₀ t) :=
  measurableSet_le (measurable_oA.comp measurable_drvOf) measurable_const

theorem sm_bound {r₀ : ℝ} (hr : r₀ < 1) {t : ℝ≥0} {a : Stage} (ha : Continuous a.W) (h : a ∈ Sm r₀ t) :
    ∀ u ≤ t, |a.W u| ≤ r₀ := fun u hu => by
  have h1 := (le_oA (h := 1) ha hu).trans h
  rw [one_mul] at h1
  unfold m1 at h1
  exact (min_le_iff.1 h1).resolve_left (not_le.2 hr)

theorem sm_of {r₀ : ℝ} {t : ℝ≥0} {a b : Stage} (h : ∀ u ≤ t, a.W u = b.W u) (ha : a ∈ Sm r₀ t) :
    b ∈ Sm r₀ t := by
  have e : oA t 1 b.W = oA t 1 a.W := by
    unfold oA
    congr 1
    funext n
    rw [h _ (min_le_right _ _)]
  show oA t 1 b.W ≤ r₀
  rw [e]
  exact ha

/-- **Transfer of means at small times.** -/
theorem transfer (hk : ordinary k) (hw : w.ready) (hv : v.legal) (hR : 0 < R) (hX : 10 * R ≤ X)
    (hc : ∀ s r, 0 ≤ r → r < X → w.cum s r = v.cum s r) {t : ℝ≥0} {r₀ : ℝ} (hr1 : r₀ < 1)
    (hrR : 24 * r₀ + 8 * √t < R) {G : Pth → ℝ≥0∞} (hG : Measurable G) {C : ℝ≥0∞} (hC : ∀ x, G x ≤ C)
    (hGt : ∀ x x', Continuous x → Continuous x' → (∀ u ≤ t, x u = x' u) → G x = G x') :
    (∫⁻ a in {a | (t : ℝ≥0∞) < a.life} ∩ Sm r₀ t, G a.W ∂stageLaw k w ≤ ∫⁻ a, G a.W ∂stageLaw k v +
      C * (terr k (massTot w v) R X + stageLaw k v (Sm r₀ t)ᶜ)) ∧
    (∫⁻ a, G a.W ∂stageLaw k v ≤ ∫⁻ a in {a | (t : ℝ≥0∞) < a.life} ∩ Sm r₀ t, G a.W ∂stageLaw k w +
      C * (terr k (massTot w v) R X + stageLaw k v (Sm r₀ t)ᶜ)) ∧
    stageLaw k w ({a | (t : ℝ≥0∞) < a.life} ∩ Sm r₀ t)ᶜ ≤
      terr k (massTot w v) R X + stageLaw k v (Sm r₀ t)ᶜ := by
  have hv' : v.ready := N42_1Fin.ready_iff.2 ⟨hv.1, fun s => by
    have := hv.2 s 0 le_rfl
    simpa using this⟩
  have : IsProbabilityMeasure (chordal k w) := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  have : IsProbabilityMeasure (chordal k v) := StageLaw.isProbabilityMeasure_chordal hk.1 hv.1
  obtain ⟨hRw, hlw, hfw, -⟩ := rdr_spec hk hw
  obtain ⟨hRv, hlv, hfv, -⟩ := rdr_spec hk hv'
  have hdiag : MeasurableSet {p : Curve × Curve | p.1 = p.2} := isClosed_diagonal.measurableSet
  obtain ⟨J, hJ1, hJ2, hJ⟩ := fiber_coupling (chordal k v) (chordal k w) (measurable_cut R)
    (measurable_cut R) hdiag fun A hA => cut_close hk.1 hw hv' hR hX hc hA
  set A : Set Stage := {a | (t : ℝ≥0∞) < a.life} ∩ Sm r₀ t with hA
  have hAm : MeasurableSet A := (measurableSet_late t).inter (measurableSet_sm r₀ t)
  set B : Set (Curve × Curve) := {p | cut R p.1 ≠ cut R p.2} ∪ {p | rdr k v p.1 ∉ Sm r₀ t} with hB
  have hBm : MeasurableSet B :=
    (((measurable_cut R).prodMap (measurable_cut R)) hdiag).compl.union
      ((hRv.comp measurable_fst) (measurableSet_sm r₀ t)).compl
  have hJB : J B ≤ terr k (massTot w v) R X + stageLaw k v (Sm r₀ t)ᶜ := by
    refine (measure_union_le _ _).trans (add_le_add hJ (le_of_eq ?_))
    rw [← hlv, Measure.map_apply hRv (measurableSet_sm r₀ t).compl, ← hJ1,
      Measure.map_apply measurable_fst (hRv (measurableSet_sm r₀ t).compl)]
    rfl
  -- the two stages agree off the bad set
  have hlegal := ae_cW hk hv
  rw [← hlv] at hlegal
  have key : ∀ᵐ p ∂J, p ∉ B → rdr k w p.2 ∈ A ∧ G (rdr k w p.2).W = G (rdr k v p.1).W := by
    have a1 := ae_of_ae_map measurable_fst.aemeasurable (hJ1.symm ▸ (hfv.and
      (ae_of_ae_map hRv.aemeasurable hlegal)))
    have a2 := ae_of_ae_map measurable_snd.aemeasurable (hJ2.symm ▸ hfw)
    filter_upwards [a1, a2] with p ⟨⟨h1, h2⟩, h3⟩ ⟨h4, h5⟩ hp
    rw [hB, mem_union, not_or] at hp
    have h6 : cut R p.1 = cut R p.2 := not_not.1 hp.1
    have h7 : rdr k v p.1 ∈ Sm r₀ t := not_not.1 hp.2
    have h8 := sm_bound hr1 h2.frozen.1 h7
    obtain ⟨h9, h10⟩ := agree_of_cut h2.gen h3.1 h2.frozen.1 h2.zero h5.gen h5.frozen.1 h5.zero (R := R)
      (by rw [h1, h4]; exact h6) (T := t) fun u hu => by
        refine (N5_4.norm_eta_le h2.gen h2.frozen.1 h2.zero (t := t) ?_ h8 hu).trans_lt hrR
        rw [h3.1]; exact ENNReal.coe_lt_top
    exact ⟨⟨h9, sm_of (fun u hu => (h10 u hu).2) h7⟩,
      hGt _ _ h5.frozen.1 h2.frozen.1 fun u hu => ((h10 u hu).2).symm⟩
  have hG1 : Measurable fun a : Stage => G a.W := hG.comp measurable_drvOf
  have hG2 : Measurable (A.indicator fun a : Stage => G a.W) := hG1.indicator hAm
  have hGv : Measurable fun p : Curve × Curve => G (rdr k v p.1).W :=
    (hG.comp measurable_drvOf).comp (hRv.comp measurable_fst)
  have hGw : Measurable fun p : Curve × Curve => A.indicator (fun a => G a.W) (rdr k w p.2) :=
    ((hG.comp measurable_drvOf).indicator hAm).comp (hRw.comp measurable_snd)
  have iv : ∫⁻ a, G a.W ∂stageLaw k v = ∫⁻ p, G (rdr k v p.1).W ∂J := by
    rw [← hlv, lintegral_map hG1 hRv, ← hJ1]
    exact lintegral_map (hG1.comp hRv) measurable_fst
  have iw : ∫⁻ a in A, G a.W ∂stageLaw k w = ∫⁻ p, A.indicator (fun a => G a.W) (rdr k w p.2) ∂J := by
    rw [← lintegral_indicator hAm, ← hlw, lintegral_map hG2 hRw,
      ← hJ2]
    exact lintegral_map (hG2.comp hRw) measurable_snd
  have hCB : ∫⁻ p, B.indicator (fun _ => C) p ∂J ≤
      C * (terr k (massTot w v) R X + stageLaw k v (Sm r₀ t)ᶜ) :=
    (lintegral_indicator_const_le _ _).trans (by gcongr)
  refine ⟨?_, ?_, ?_⟩
  · rw [iv, iw]
    refine le_trans ?_ (add_le_add le_rfl hCB)
    rw [← lintegral_add_left hGv]
    refine lintegral_mono_ae ?_
    filter_upwards [key] with p hp
    by_cases hpB : p ∈ B
    · rw [indicator_of_mem hpB]
      refine le_add_left ?_
      by_cases h : rdr k w p.2 ∈ A
      · rw [indicator_of_mem h]; exact hC _
      · rw [indicator_of_notMem h]; exact zero_le
    · obtain ⟨h1, h2⟩ := hp hpB
      rw [indicator_of_mem h1, h2]
      exact le_self_add
  · rw [iv, iw]
    refine le_trans ?_ (add_le_add le_rfl hCB)
    rw [← lintegral_add_left hGw]
    refine lintegral_mono_ae ?_
    filter_upwards [key] with p hp
    by_cases hpB : p ∈ B
    · rw [indicator_of_mem hpB]
      exact le_add_left (hC _)
    · obtain ⟨h1, h2⟩ := hp hpB
      rw [indicator_of_mem h1, h2]
      exact le_self_add
  · refine le_trans ?_ hJB
    rw [← hlw, Measure.map_apply hRw hAm.compl, ← hJ2, Measure.map_apply measurable_snd (hRw hAm.compl)]
    refine measure_mono_ae ?_
    filter_upwards [key] with p hp hpA
    by_contra hpB
    exact hpA (hp hpB).1

end IGBlueprint.Lib.N8_2Fin
