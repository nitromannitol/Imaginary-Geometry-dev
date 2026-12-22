import IGBlueprint.Lib.N11_3FinMea
import IGBlueprint.Lib.N11_3FinDis
import IGBlueprint.Lib.N22_1FinPost

/-! # Node 11.3: the law of a path from the law of its records -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_3Fin

open IGBlueprint

variable {D : BoxData} {N n : ℕ} {H k δ B : ℝ}

theorem law_prob (hk : ordinary k) {d : ChordData} (hd : d.good) : IsProbabilityMeasure (d.law k) := by
  have := StageLaw.isProbabilityMeasure_chordal hk.1 hd.1.1
  have h1 : AEMeasurable (fun c : Curve => c.map d.f) (chordal k d.w) :=
    N17_2Chart.aemeasurable_map N11_1FinFin.half_compact hd.2.1.2 (ae_trace_half hk hd.1)
  exact (Measure.isProbabilityMeasure_map_iff h1).2 inferInstance

theorem start_arcs (hD : D.valid N H) (d : ChordData) :
    ((d.law k).restrict D.startEvent).map D.box.toW = arcs k d D.box.w {c | D.front c} :=
  (Measure.restrict_map (meas_toW hD.1) (front_arcs hD).meas).symm

/-- **The restoration.** -/
theorem restores_of (hk : ordinary k) (hD : D.valid N H) (A : Comparison 1) (hA : A.before.d.good) {ν : Measure BoxRecord}
    (hν : ν.map BoxData.frontOf = arcs k A.before.d D.box.w {c | D.front c}) : D.restores k A ν := by
  have := law_prob hk hA
  have hE := hD.1
  set μ := A.before.d.law k with hμ
  have h1 := start_arcs (k := k) hD A.before.d
  refine ⟨hν.trans h1.symm, condDistrib D.box.fromW D.box.toW μ,
    N22_1Fin.given_condDistrib (meas_toW hE).aemeasurable (meas_fromW hE).aemeasurable, ?_⟩
  set K : Kernel Curve Curve := condDistrib D.box.fromW D.box.toW μ with hK
  have hj : (μ.map D.box.toW) ⊗ₘ K = μ.map fun z => (D.box.toW z, D.box.fromW z) :=
    compProd_map_condDistrib (meas_toW hE).aemeasurable (meas_fromW hE).aemeasurable
  have hjm : Measurable fun p : Curve × Curve => p.1.join p.2 := CurveMeas.measurable_join
  have hjy : ∀ y : Curve, Measurable fun e : Curve => y.join e := fun y => hjm.comp measurable_prodMk_left
  set φ : Curve → Measure Curve := fun y => (K y).map y.join with hφ
  have hφm : Measurable φ := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have e : (fun y => φ y s) = fun y => K y (Prod.mk y ⁻¹' ((fun p : Curve × Curve => p.1.join p.2) ⁻¹' s)) :=
      funext fun y => Measure.map_apply (hjy y) hs
    rw [e]
    exact Kernel.measurable_kernel_prodMk_left (hjm hs)
  have hΦ := (front_arcs hD).meas
  have e1 : ν.bind (fun x => (K (BoxData.frontOf x)).map (BoxData.frontOf x).join) = (ν.map BoxData.frontOf).bind φ := by
    refine Measure.ext fun s hs => ?_
    show (ν.bind (φ ∘ BoxData.frontOf)) s = _
    rw [Measure.bind_apply hs hφm.aemeasurable, Measure.bind_apply hs (hφm.comp meas_frontOf).aemeasurable,
      lintegral_map (f := fun y => φ y s) ((Measure.measurable_coe hs).comp hφm) meas_frontOf]
    rfl
  show μ.restrict D.startEvent = _
  refine Eq.trans ?_ e1.symm
  rw [hν, arcs]
  refine Measure.ext fun s hs => ?_
  rw [Measure.bind_apply hs hφm.aemeasurable]
  have hS : MeasurableSet ((fun p : Curve × Curve => p.1.join p.2) ⁻¹' s ∩ ({c | D.front c} ×ˢ univ)) :=
    (hjm hs).inter (hΦ.prod MeasurableSet.univ)
  have e2 : ((μ.map D.box.toW) ⊗ₘ K) ((fun p : Curve × Curve => p.1.join p.2) ⁻¹' s ∩ ({c | D.front c} ×ˢ univ)) =
      ∫⁻ y in {c | D.front c}, φ y s ∂(μ.map D.box.toW) := by
    rw [Measure.compProd_apply hS, ← lintegral_indicator hΦ]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ {c | D.front c}
    · rw [indicator_of_mem hy, hφ]
      beta_reduce
      rw [Measure.map_apply (hjy y) hs]
      congr 1
      ext e
      exact ⟨fun h => h.1, fun h => ⟨h, hy, mem_univ _⟩⟩
    · rw [indicator_of_notMem hy]
      convert measure_empty (μ := K y)
      ext e
      exact ⟨fun h => hy h.2.1, fun h => h.elim⟩
  refine Eq.trans ?_ e2
  rw [hj, Measure.map_apply ((meas_toW hE).prodMk (meas_fromW hE)) hS, Measure.restrict_apply hs]
  congr 1
  ext z
  constructor
  · rintro ⟨h2, h3⟩
    refine ⟨?_, h3, mem_univ _⟩
    show (D.box.toW z).join (D.box.fromW z) ∈ s
    rw [toW_join hE]; exact h2
  · rintro ⟨h2, h3, -⟩
    refine ⟨?_, h3⟩
    have : (D.box.toW z).join (D.box.fromW z) ∈ s := h2
    rwa [toW_join hE] at this

end IGBlueprint.Lib.N11_3Fin
