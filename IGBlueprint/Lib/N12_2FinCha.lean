import IGBlueprint.Lib.N12_2FinDefs
import IGBlueprint.Lib.N13_4FinCha
import IGBlueprint.Lib.N9_4FinStat

/-!
# Node 12.2: the stationary chain

`row_law`: the law of a row of a strip chain; `walks_row`: its walks are measurable.
`chainStep`: the step `ChainStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N13_4Fin
open IGBlueprint.Lib.N9_4Fin (isMiddle_iff)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile} {ν : Measure Curve}

/-- Two pairs with the same first law and the same conditional law have the same law. -/
theorem pair_unique {Ω Ω' X Y : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y]
    {P : Measure Ω} {P' : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure P'] {F : Ω → X} {G : Ω → Y} {F' : Ω' → X} {G' : Ω' → Y}
    {K K' : X → Measure Y} (h : Given P F G K) (h' : Given P' F' G' K') (hF : P.map F = P'.map F') (hK : ∀ᵐ x ∂P.map F, K x = K' x) :
    P.map (fun ω => (F ω, G ω)) = P'.map fun ω => (F' ω, G' ω) := by
  obtain ⟨κ, hκ, h1, h2⟩ := N1_1.map_pair_eq_compProd h
  obtain ⟨κ', hκ', h1', h2'⟩ := N1_1.map_pair_eq_compProd h'
  rw [h2, h2', ← hF]
  refine Measure.compProd_congr ?_
  rw [← hF] at h1'
  filter_upwards [h1, h1', hK] with x a b c
  rw [a, b, c]

theorem measurable_past (j : ℤ) : Measurable fun X : Chain => X.past j :=
  (measurable_fst.comp (measurable_pi_apply j)).prodMk (measurable_pi_iff.2 fun _ => measurable_pi_apply _)

theorem measurable_current (j : ℤ) : Measurable fun X : Chain => X.current j :=
  (measurable_pi_apply j).prodMk (measurable_pi_iff.2 fun _ => measurable_pi_apply _)

theorem measurable_old (j : ℤ) : Measurable fun X : Chain => X.old j := measurable_fst.comp (measurable_pi_apply j)

/-- The law of a row. -/
theorem row_law {P : Measure Chain} (hP : StripChain p k P) {F : Kernel Curve (HField × HField)} [IsMarkovKernel F]
    (hF : ∀ M, Middle M → F M = p.freshFields k M) (j : ℤ) : P.map (fun X => X j) = P.map (fun X => X.old j) ⊗ₘ F := by
  have hp := hP.1
  obtain ⟨-, hm, h1, -⟩ := hP.2 j
  have c1 : CL P (fun X => X.past j) (fun X => (X j).2) (F.comap Prod.fst measurable_fst) :=
    cl_of_given h1 (hm.mono fun X hX => (hF _ hX).symm)
  have c2 := (c1.coarsen (K' := F) (g := Prod.fst) measurable_fst (.of_forall fun X => rfl)).given
  obtain ⟨κ, hκ, e1, e2⟩ := N1_1.map_pair_eq_compProd c2
  exact e2.trans (Measure.compProd_congr e1)

theorem walks_row (hk : ordinary k) (hp : p.valid) {P : Measure Chain} (hP : StripChain p k P) (j : ℤ) :
    AEMeasurable (fun X : Chain => (X j).walks p k) P := by
  have := hP.1
  obtain ⟨F, hFm, hF⟩ := exists_fresh hk hp
  have h1 := row_law hP hF j
  have h2 : IsProbabilityMeasure (P.map fun X => X.old j) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_old j).aemeasurable).2 this
  have h3 := walks_aem hk hp hF ((ae_map_iff (measurable_old j).aemeasurable N9_4Fin.measurableSet_middle).2 (hP.2 j).2.1)
  rw [← h1] at h3
  exact h3.comp_measurable (measurable_pi_apply j)

theorem upd_aem (hk : ordinary k) (hp : p.valid) {P : Measure Chain} (hP : StripChain p k P) : AEMeasurable (Sys.upd k p) P :=
  (measurable_old 0).aemeasurable.prodMk ((walks_row hk hp hP 0).prodMk (measurable_old 1).aemeasurable)

/-- **The step `ChainStep`.** -/
theorem chainStep (hk : ordinary k) (hp : p.valid) (hw : p.one = none) : ChainStep k p := by
  intro ν A hA hs
  obtain ⟨P, hP, h0⟩ := exists_chain hk hp hw ⟨A, hA, hs⟩
  have hu := upd_aem hk hp hP
  refine ⟨P, hP, hu, ?_⟩
  have := hP.1
  obtain ⟨hAp, hJo, hm0, hG1, hG2⟩ := hA
  have hνp : IsProbabilityMeasure ν := by
    rw [← hJo]; exact (Measure.isProbabilityMeasure_map_iff hG1.1).2 hAp
  have hmid : ∀ᵐ M ∂ν, Middle M := hm0.mono fun M h => (isMiddle_iff hw).1 h
  obtain ⟨F, hFm, hF⟩ := exists_fresh hk hp
  have hW := walks_aem hk hp hF hmid
  have e1 := pair_eq hk hp hw hF hmid hJo hG1
  have e2 := row_law hP hF 0
  rw [h0] at e2
  have m1 : AEMeasurable (fun r : StripRow => (r.1, r.walks p k)) (P.map fun X => X 0) := by
    rw [e2]; exact measurable_fst.aemeasurable.prodMk hW
  have m2 := m1.comp_measurable (measurable_pi_apply (0 : ℤ))
  have e3 : P.map (fun X : Chain => (X.old 0, (X 0).walks p k)) = A.map fun u => (u.old, u.draws) := by
    rw [e1, ← e2]
    exact (AEMeasurable.map_map_of_aemeasurable m1 (measurable_pi_apply 0).aemeasurable).symm
  -- the redraw
  obtain ⟨-, -, -, h4⟩ := hP.2 0
  have c1 : Given P (fun X : Chain => (X.old 0, (X 0).walks p k)) (fun X => X.old 1) (fun z => p.redraw k (shields z.2)) := by
    refine ⟨m2, (measurable_old 1).aemeasurable, ?_, ?_, fun S B hS hB => ?_⟩
    · have := hG2.2.2.1; rwa [← e3] at this
    · have := hG2.2.2.2.1; rwa [← e3] at this
    · have hW3 : AEMeasurable (fun r : StripRow => (r.1, r.walks p k)) (P.map fun X => X 0) := m1
      set φ := hW3.mk _
      have mφ : Measurable φ := hW3.measurable_mk
      have e4 : ∀ᵐ X ∂P, (X.old 0, (X 0).walks p k) = φ (X 0) := ae_of_ae_map (measurable_pi_apply (0 : ℤ)).aemeasurable hW3.ae_eq_mk
      have h6 := h4.2.2.2.2 {z | φ z.1 ∈ S} B (mφ.comp measurable_fst hS) hB
      have e5 : P {X | (X.old 0, (X 0).walks p k) ∈ S ∧ X.old 1 ∈ B} = P {X | X.current 0 ∈ {z | φ z.1 ∈ S} ∧ X.old (0 + 1) ∈ B} := by
        refine measure_congr ?_
        filter_upwards [e4] with X hX
        show ((X.old 0, (X 0).walks p k) ∈ S ∧ X.old 1 ∈ B) = (φ (X 0) ∈ S ∧ X.old (0 + 1) ∈ B)
        rw [hX, zero_add]
      rw [e5, h6]
      refine Measure.restrict_congr_set ?_ ▸ rfl
      filter_upwards [e4] with X hX
      show ((X.old 0, (X 0).walks p k) ∈ S) = (φ (X 0) ∈ S)
      rw [hX]
  have e6 := pair_unique c1 hG2 e3 (.of_forall fun _ => rfl)
  have mT : Measurable fun z : (Curve × Walks) × Curve => (z.1.1, z.1.2, z.2) := by fun_prop
  have e7 := congrArg (Measure.map fun z : (Curve × Walks) × Curve => (z.1.1, z.1.2, z.2)) e6
  have m3 : AEMeasurable (fun X : Chain => ((X.old 0, (X 0).walks p k), X.old 1)) P := m2.prodMk (measurable_old 1).aemeasurable
  rw [AEMeasurable.map_map_of_aemeasurable mT.aemeasurable m3,
    AEMeasurable.map_map_of_aemeasurable mT.aemeasurable (hG2.1.prodMk hG2.2.1)] at e7
  exact e7.trans Measure.map_id

end IGBlueprint.Lib.N12_2Fin
