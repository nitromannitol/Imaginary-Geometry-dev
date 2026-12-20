import IGBlueprint.Lib.N22_1SigmaPathLaw
import IGBlueprint.Lib.N20_0Noise

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint QuantumZipper.RS RadTransfer

/-- The centered absolute Brownian path law is uniquely determined by
Lebesgue initial intensity and independent Brownian future at all
sufficiently early cuts. -/
theorem completed_center_path_law {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} {base : ℝ} {W : Measure CPath} [IsProbabilityMeasure W]
    {C : ℝ→Ω→ℝ} {D : ℝ→Ξ→ℝ}
    (hC : ∀ t,Measurable (C t)) (hD : ∀ t,Measurable (D t))
    (hCutP : ∀ s : ℝ,s ≤ base→∃ H : Ω→CPath,Measurable H ∧
      P.map (fun x=>(C s x,H x))=volume.prod W ∧
      ∀ᵐ x∂P,∀ u : ℝ≥0,C (s+u) x=C s x+canonBM0 u (H x))
    (hCutQ : ∀ s : ℝ,s ≤ base→∃ H : Ξ→CPath,Measurable H ∧
      Q.map (fun x=>(D s x,H x))=volume.prod W ∧
      ∀ᵐ x∂Q,∀ u : ℝ≥0,D (s+u) x=D s x+canonBM0 u (H x)) :
    P.map (fun x t=>C t x)=Q.map (fun x t=>D t x) := by
  let A (x : Ω) (t : ℝ) := C t x
  let B (x : Ξ) (t : ℝ) := D t x
  have hA : Measurable A := Measurable.of_eval hC
  have hB : Measurable B := Measurable.of_eval hD
  have hMarg : (P.map A).map (fun f=>f base)=volume := by
    obtain ⟨H,hH,hLaw,_⟩ := hCutP base le_rfl
    have h := congrArg (fun m : Measure (ℝ×CPath)=>m.map Prod.fst) hLaw
    rw [Measure.map_map measurable_fst ((hC base).prodMk hH),Measure.map_fst_prod,measure_univ,one_smul] at h
    rw [Measure.map_map (measurable_pi_apply base) hA]
    exact h
  haveI : SigmaFinite ((P.map A).map (fun f=>f base)) := hMarg.symm ▸ inferInstance
  apply sigmaFinite_path_measure_eq base
  intro I
  classical
  let s := (insert base I).min' (Finset.insert_nonempty _ _)
  have hs : s≤base := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hst (t : I) : s≤t.1 := Finset.min'_le _ _ (Finset.mem_insert_of_mem t.2)
  let R (z : ℝ×CPath) (t : I) := z.1+canonBM0 (t.1-s).toNNReal z.2
  have hR : Measurable R := Measurable.of_eval fun t=>
    measurable_fst.add ((measurable_canonBM0 _).comp measurable_snd)
  obtain ⟨HP,hHP,hPLaw,hPae⟩ := hCutP s hs
  obtain ⟨HQ,hHQ,hQLaw,hQae⟩ := hCutQ s hs
  have hPread : I.restrict∘A=ᵐ[P] R∘(fun x=>(C s x,HP x)) := by
    filter_upwards [hPae] with x hx
    funext t
    have he : s+(((t.1-s).toNNReal:ℝ≥0):ℝ)=t.1 := by
      rw [Real.coe_toNNReal _ (sub_nonneg.2 (hst t))]
      ring
    have hh := hx (t.1-s).toNNReal
    rw [he] at hh
    exact hh
  have hQread : I.restrict∘B=ᵐ[Q] R∘(fun x=>(D s x,HQ x)) := by
    filter_upwards [hQae] with x hx
    funext t
    have he : s+(((t.1-s).toNNReal:ℝ≥0):ℝ)=t.1 := by
      rw [Real.coe_toNNReal _ (sub_nonneg.2 (hst t))]
      ring
    have hh := hx (t.1-s).toNNReal
    rw [he] at hh
    exact hh
  have hI : Measurable (I.restrict : (ℝ→ℝ)→(I→ℝ)) :=
    Measurable.of_eval fun t=>measurable_pi_apply t.1
  rw [Measure.map_map hI hA,Measure.map_map hI hB,Measure.map_congr hPread,
    Measure.map_congr hQread,←Measure.map_map hR ((hC s).prodMk hHP),
    ←Measure.map_map hR ((hD s).prodMk hHQ),hPLaw,hQLaw]

end IGBlueprint.Lib.N22_1
