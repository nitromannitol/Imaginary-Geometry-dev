import IGBlueprint.Lib.N40_2RepStaD
import IGBlueprint.Lib.N31_1FinC2
import IGBlueprint.Lib.N22_1FinLift

/-!
# Node 37.4, `OrbitStep`: the disc field given the stopped ray

`exists_fib`: a conditional law of the plane field given the ray stopped at the time `s`. For almost every stopped ray, each set of full measure
for the disc field with the word of the ray contains a disc field which has the class of the recharted plane field and gives the inward path.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N40_2Rep (Choice dlaw fieldLaw dlaw_coupling redD measurable_redD exists_restart record_word)
open IGBlueprint.Lib.N22_1Fin (lift)
open IGBlueprint.Lib.N29_1 (ExteriorRecord)

/-- A code of a radial path in a standard Borel space. -/
abbrev Cod : Type := (ℚ → ℝ) × (ℕ → ℚ → ℝ) × ℝ≥0∞ × ℝ

open Classical in
def codR (d : Radial) : Cod :=
  (fun q => d.W (q : ℝ).toNNReal, fun i q => d.V i (q : ℝ).toNNReal, d.life, if d ∈ N21_3.Cset then 1 else 0)

theorem measurable_codR : Measurable codR := by
  classical
  exact (Measurable.of_eval fun q => N21_2Fin.measurable_radW _).prodMk ((Measurable.of_eval fun i => Measurable.of_eval fun q =>
    N21_2Fin.measurable_radV i _).prodMk (N21_2Fin.measurable_radlife.prodMk
      (Measurable.ite N21_3.measurableSet_Cset measurable_const measurable_const)))

theorem codR_inj {d d' : Radial} (hd : d ∈ N21_3.Cset) (h : codR d = codR d') : d = d' := by
  classical
  have h1 : (if d ∈ N21_3.Cset then (1 : ℝ) else 0) = if d' ∈ N21_3.Cset then 1 else 0 := congrArg (·.2.2.2) h
  have hd' : d' ∈ N21_3.Cset := by
    by_contra h2
    rw [ite_eq_left hd, ite_eq_right h2] at h1
    exact one_ne_zero h1
  exact N40_2Rep.eq_of_radEq ⟨hd, hd', congrArg (·.2.2.1) h, fun q => congrFun (congrArg (·.1) h) q,
    fun i q => congrFun (congrFun (congrArg (·.2.1) h) i) q⟩

theorem measurable_rayRec (ρ s : ℝ) : Measurable fun x : PlaneRay => x.record ρ s := by
  have hU := N22_1Fin.measurable_rayU
  have hX := N22_1Fin.measurable_rayX
  have hw : Measurable fun x : PlaneRay => x.w s := (N22_1Fin.measurable_fracTurn.comp (hU s)).neg
  refine measurable_const.prodMk (Measurable.prodMk (Measurable.of_eval fun t => ?_) ?_)
  · exact ((N21_2.continuous_cis.measurable.comp (hU _)).prodMk ((hX _).prodMk (N22_1Fin.measurable_rayη _)))
  · exact (N20_0.measurable_reciprocalWord ρ).comp (hw.prodMk (hw.sub (hX s)))

/-- **The conditional law of a reading given a variable which has the same information.** -/
theorem fib_law {Ω R A T : Type} [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSpace A] [MeasurableSpace T] {P : Measure Ω}
    [IsProbabilityMeasure P] {rc : Ω → R} {a : Ω → A} {D : Ω → T} (hrc : AEMeasurable rc P) (ha : AEMeasurable a P) (hD : AEMeasurable D P)
    {κ : Kernel R T} [IsMarkovKernel κ] (h : P.map (fun ω => (rc ω, D ω)) = P.map rc ⊗ₘ κ) {φ : R → A} (hφ : Measurable φ) {ψ : A → R}
    (hψ : Measurable ψ) (h1 : ∀ᵐ ω ∂P, a ω = φ (rc ω)) (h2 : ∀ᵐ ω ∂P, ψ (a ω) = rc ω) :
    P.map (fun ω => (a ω, D ω)) = P.map a ⊗ₘ (κ.comap ψ hψ) := by
  have : IsProbabilityMeasure (P.map a) := (Measure.isProbabilityMeasure_map_iff ha).2 inferInstance
  have : IsProbabilityMeasure (P.map rc) := (Measure.isProbabilityMeasure_map_iff hrc).2 inferInstance
  have : IsProbabilityMeasure (P.map fun ω => (a ω, D ω)) := (Measure.isProbabilityMeasure_map_iff (ha.prodMk hD)).2 inferInstance
  refine Measure.ext_prod fun {S B} hS hB => ?_
  have e1 : (P.map fun ω => (a ω, D ω)) (S ×ˢ B) = (P.map fun ω => (rc ω, D ω)) ((φ ⁻¹' S) ×ˢ B) := by
    rw [Measure.map_apply_of_aemeasurable (ha.prodMk hD) (hS.prod hB), Measure.map_apply_of_aemeasurable (hrc.prodMk hD) ((hφ hS).prod hB)]
    refine measure_congr (h1.mono fun ω h => propext ?_)
    show (a ω ∈ S ∧ D ω ∈ B) ↔ (φ (rc ω) ∈ S ∧ D ω ∈ B)
    rw [h]
  have hm : Measurable fun x => (κ.comap ψ hψ) x B := (κ.comap _ hψ).measurable_coe hB
  rw [e1, h, Measure.compProd_apply_prod (hφ hS) hB, Measure.compProd_apply_prod hS hB, ← lintegral_indicator (hφ hS),
    ← lintegral_indicator hS, lintegral_map' ((κ.measurable_coe hB).indicator (hφ hS)).aemeasurable hrc,
    lintegral_map' (hm.indicator hS).aemeasurable ha]
  refine lintegral_congr_ae ?_
  filter_upwards [h1, h2] with ω k1 k2
  have h3 : rc ω ∈ φ ⁻¹' S ↔ a ω ∈ S := by rw [mem_preimage, k1]
  by_cases hs : a ω ∈ S
  · rw [indicator_of_mem hs, indicator_of_mem (h3.2 hs), Kernel.comap_apply, k2]
  · rw [indicator_of_notMem hs, indicator_of_notMem fun h => hs (h3.1 h)]

theorem lift_record {ρ s : ℝ} (e : PlaneRay) : ((lift 0 s e).absolute s).record ρ s = e.record ρ s := by
  have hU (n : ℤ) (u : ℝ) : cis (u + n * fullTurn) = cis u := N26_1Fin.cis_add_turns _ _
  have hf (n : ℤ) (u : ℝ) : fracTurn (u + n * fullTurn) = fracTurn u := by unfold fracTurn; rw [hU]
  have h1 : ((lift 0 s e).absolute s).past s = e.past s := by
    funext t
    show (cis (e.U (min s (min t s)) + _ * fullTurn), e.X (min s (min t s)), e.η (min s (min t s))) = _
    rw [hU, min_eq_right (min_le_right t s)]; rfl
  have h2 : ((lift 0 s e).absolute s).initial ρ s = e.initial ρ s := by
    show CircleWord.reciprocal (-fracTurn (e.U (min s s) + _ * fullTurn)) (-fracTurn (e.U (min s s) + _ * fullTurn) - e.X (min s s)) ρ = _
    rw [hf, min_self]; rfl
  unfold PlaneRay.record; rw [h1, h2]

end IGBlueprint.Lib.N37_4Fin
