import IGBlueprint.Lib.N24_2FinIter
import IGBlueprint.Lib.N24_2FinInit
import IGBlueprint.Lib.N21_1Final

/-!
# Node 24.2: radial identification by filled-hull data

`n24_2_of` has the exact conclusion of the frozen `IGBlueprint.n24_2`. Its only hypothesis is the
exact statement of node 24.1. The equal mixture of a surviving coupling and of the disk kernel has
the property `Core`, so one Borel function of the field gives the path under both laws; the field
marginals agree, hence so do the laws.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_2Fin

open IGBlueprint

/-- A law carried by the graph of `f` is the image of its field marginal. -/
theorem eq_of_graph {J : Measure DiskPair} {f : DiskField → Radial} (hf : Measurable f)
    (h : ∀ᵐ x ∂J, x.1 = f x.2) : J = (J.map Prod.snd).map fun k => (f k, k) := by
  have h1 : (J.map Prod.snd).map (fun k => (f k, k)) = J.map fun x => (f x.2, x.2) :=
    Measure.map_map (hf.prodMk measurable_id) measurable_snd
  rw [h1]
  calc J = J.map id := Measure.map_id.symm
    _ = J.map fun x => (f x.2, x.2) := Measure.map_congr (by
        filter_upwards [h] with x hx
        exact Prod.ext hx rfl)

/-- **Node 24.2, from node 24.1.** -/
theorem n24_2_of
    (h24_1 : (∀ p : Seed, p.good → PlaneWindows p) ∧
      ∀ (q b C : ℝ) (o : Opening), 0 < q → o.valid →
        o.graph q b C (diskK q b C o.a) ∧
        ∀ J, DiskSurvival q b C o.a J → o.graph q b C J)
    (q b C : ℝ) (a : CircleWord) (hq : 0 < q) (ha : a.legal)
    (J : Measure DiskPair) (hJ : DiskSurvival q b C a J) :
    Recovers J Prod.snd Prod.fst ∧ J = diskK q b C a := by
  have h24 : GraphClause := fun q b C o h1 h2 => (h24_1.2 q b C o h1 h2).2
  have hL : DiskKernels q b C (diskK q b C) :=
    Classical.epsilon_spec (p := DiskKernels q b C) (N21_1Final.n21_1 q b C hq).2
  have hpJ : IsProbabilityMeasure J := hJ.1
  have hpK : IsProbabilityMeasure (diskK q b C a) := hL.1.2 a ha.1
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls ha
  have hg := (ae_rg (μ := b / Real.sqrt q) hq hε hcl).mono fun r hr => hr.gp
  have hcJ := core_survival hq ha.1 hL hg hJ
  have hcK := core_disk hq ha.1 hL hg
  obtain ⟨f, hf, hfe⟩ := recovers_of_core h24 hq hL ha (hcJ.half hcK)
  have h2 : (2⁻¹ : ℝ≥0∞) ≠ 0 := by simp
  obtain ⟨h3, h4⟩ := ae_add_measure_iff.1 hfe
  have hfJ : ∀ᵐ x ∂J, x.1 = f x.2 := (Measure.ae_ennreal_smul_measure_iff h2).1 h3
  have hfK : ∀ᵐ x ∂diskK q b C a, x.1 = f x.2 := (Measure.ae_ennreal_smul_measure_iff h2).1 h4
  refine ⟨⟨measurable_snd.aemeasurable, f, hf, hfJ.mono fun x hx => hx.symm⟩, ?_⟩
  rw [eq_of_graph hf hfJ, eq_of_graph hf hfK, hcJ.snd]

end IGBlueprint.Lib.N24_2Fin
