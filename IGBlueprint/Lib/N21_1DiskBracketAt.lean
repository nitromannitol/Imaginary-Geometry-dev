import IGBlueprint.Lib.N21_1DiskGlobalCov

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- Almost every radial sample satisfies the global tested Green
identity simultaneously at all live times and for all signed tests. -/
theorem ae_radial_tested_green {q μ : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.ordered) :
    ∀ᵐ r ∂radial q μ a,∀ t : ℝ≥0,(t:ℝ≥0∞)<r.life → ∀ φ ψ : DiskTest,
      IntervalIntegrable (fun v : ℝ => against (r.poisson v.toNNReal) φ*against (r.poisson v.toNNReal) ψ) volume 0 t ∧
        ∫ v in (0:ℝ)..t,against (r.poisson v.toNNReal) φ*against (r.poisson v.toNNReal) ψ =
          greenCov D φ ψ-greenCov (r.residual t) φ ψ := by
  by_cases hk : a.killed
  · filter_upwards [(radial_clauses_killed (μ := μ) hq ha hk).2.2.2] with r hr t ht
    rw [hr.2.2 hk] at ht
    exact (not_lt_bot ht).elim
  · filter_upwards [ae_radial_live_cuts hq ha hk,ae_radialValidityEvent hq ha] with r hr hcert
    exact fun t ht φ ψ => radial_tested_green_of_certificate hr.1 hcert t ht φ ψ

/-- The bracket clause of the frozen DiskKernels specification is
independent of the second marginal: it holds at every record stop of
every joint law carrying the actual radial first marginal. -/
theorem disk_field_bracket_at_stop {q μ : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.ordered)
    {P : Measure DiskPair} (hP : P.map Prod.fst=radial q μ a)
    {τ : Radial → ℝ≥0} (hτ : RecordStop (radial q μ a) Radial.past τ) (φ ψ : DiskTest) :
    ∀ᵐ x ∂P.restrict {x : DiskPair | (τ x.1:ℝ≥0∞)<x.1.life},
      (∫ t in (0:ℝ)..((τ x.1:ℝ≥0∞).toReal),against (x.1.poisson t.toNNReal) φ*against (x.1.poisson t.toNNReal) ψ)=
        greenCov (points dWin) φ ψ-greenCov (x.1.residual (τ x.1)) φ ψ := by
  have h := ae_radial_tested_green (μ := μ) hq ha
  have h' := ae_of_ae_map (μ := P) measurable_fst.aemeasurable (hP.symm ▸ h)
  have hτm' : AEMeasurable τ (P.map Prod.fst) := hP.symm ▸ hτ.1
  have hτm : AEMeasurable (fun x : DiskPair => τ x.1) P := hτm'.comp_aemeasurable measurable_fst.aemeasurable
  have hS : NullMeasurableSet {x : DiskPair | (τ x.1:ℝ≥0∞)<x.1.life} P :=
    nullMeasurableSet_lt (measurable_coe_nnreal_ennreal.comp_aemeasurable hτm)
      (IGBlueprint.Lib.OneUnique.measurable_life.comp measurable_fst).aemeasurable
  filter_upwards [ae_restrict_of_ae h',ae_restrict_mem₀ hS] with x hx hl
  rw [ENNReal.coe_toReal,points_diskWin]
  exact (hx (τ x.1) hl φ ψ).2

end IGBlueprint.Lib.N21_1Pair
