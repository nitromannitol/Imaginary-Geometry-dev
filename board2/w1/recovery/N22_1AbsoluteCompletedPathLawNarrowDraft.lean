import IGBlueprint.Lib.N22_1SigmaPathLaw
import IGBlueprint.Lib.N22_1StationaryGapKernel

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N20_0 OneRad OneLaw RadTransfer RMk QuantumZipper.RS

attribute [local irreducible] gapPath gapLaw

/-- The actual completed center and gap paths have one common
sigma-finite law once each early deterministic cut has the same joint
initial-coordinate and future Wiener law. -/
theorem absolute_completed_path_law {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} {q ρ μ c₀ base : ℝ} (hq : 0<q) (hρ : -2<ρ)
    {W : Measure CPath}
    {C X : ℝ→Ω→ℝ} {D Y : ℝ→Ξ→ℝ}
    (hC : ∀ s,Measurable (C s)) (hX : ∀ s,Measurable (X s))
    (hD : ∀ s,Measurable (D s)) (hY : ∀ s,Measurable (Y s))
    (hCutP : ∀ s : ℝ,s ≤ base→∃ H : Ω→CPath,Measurable H ∧
      P.map (fun x=>((C s x,X s x),H x))=(volume.prod (gapLaw q ρ μ)).prod W ∧
      ∀ᵐ x∂P,∀ u : ℝ≥0,C (s+u) x=C s x+c₀*canonBM0 u (H x) ∧
        X (s+u) x=gapPath q ρ μ (X s x) canonBM0 (H x) u)
    (hCutQ : ∀ s : ℝ,s ≤ base→∃ H : Ξ→CPath,Measurable H ∧
      Q.map (fun x=>((D s x,Y s x),H x))=(volume.prod (gapLaw q ρ μ)).prod W ∧
      ∀ᵐ x∂Q,∀ u : ℝ≥0,D (s+u) x=D s x+c₀*canonBM0 u (H x) ∧
        Y (s+u) x=gapPath q ρ μ (Y s x) canonBM0 (H x) u)
    [IsProbabilityMeasure W] :
    P.map (fun x t=>(C t x,X t x))=Q.map (fun x t=>(D t x,Y t x)) := by
  letI : IsProbabilityMeasure (gapLaw q ρ μ) := (gapLaw_probability hq hρ).1
  let A (x : Ω) (t : ℝ) := (C t x,X t x)
  let B (x : Ξ) (t : ℝ) := (D t x,Y t x)
  have hA : Measurable A := Measurable.of_eval fun t=>(hC t).prodMk (hX t)
  have hB : Measurable B := Measurable.of_eval fun t=>(hD t).prodMk (hY t)
  have hMarg : (P.map A).map (fun f=>f base)=volume.prod (gapLaw q ρ μ) := by
    obtain ⟨H,hH,hLaw,_⟩ := hCutP base le_rfl
    have h := congrArg (fun m : Measure ((ℝ×ℝ)×CPath)=>m.map Prod.fst) hLaw
    rw [Measure.map_map measurable_fst ((hC base).prodMk (hX base) |>.prodMk hH),
      Measure.map_fst_prod] at h
    simp only [measure_univ,one_smul] at h
    rw [Measure.map_map (measurable_pi_apply base) hA]
    exact h
  haveI : SigmaFinite ((P.map A).map (fun f=>f base)) := hMarg.symm ▸ inferInstance
  apply sigmaFinite_path_measure_eq base
  intro I
  classical
  let s := (insert base I).min' (Finset.insert_nonempty _ _)
  have hs : s ≤ base := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hst (t : I) : s≤t.1 := Finset.min'_le _ _ (Finset.mem_insert_of_mem t.2)
  let R (z : (ℝ×ℝ)×CPath) (t : I) :=
    (z.1.1+c₀*canonBM0 (t.1-s).toNNReal z.2,
      gapPath q ρ μ z.1.2 canonBM0 z.2 (t.1-s).toNNReal)
  have hR : Measurable R := by
    apply Measurable.of_eval
    intro t
    let d := (t.1-s).toNNReal
    let f (z : ℝ×CPath) := gapPath q ρ μ z.1 canonBM0 z.2 d
    have hf : Measurable f := measurable_gapPath2 (μ:=μ) (q:=q)
      measurable_canonBM0 continuous_canonBM0 hq hρ d
    have hcoord : Measurable (fun z : (ℝ×ℝ)×CPath=> (z.1.2,z.2)) :=
      measurable_fst.snd.prodMk measurable_snd
    have hcenter : Measurable (fun z : (ℝ×ℝ)×CPath=>z.1.1+c₀*canonBM0 d z.2) :=
      measurable_fst.fst.add (((measurable_canonBM0 d).comp measurable_snd).const_mul c₀)
    exact hcenter.prodMk (hf.comp hcoord)
  obtain ⟨HP,hHP,hPLaw,hPae⟩ := hCutP s hs
  obtain ⟨HQ,hHQ,hQLaw,hQae⟩ := hCutQ s hs
  have hPread : I.restrict∘A=ᵐ[P] R∘(fun x=>((C s x,X s x),HP x)) := by
    filter_upwards [hPae] with x hx
    funext t
    have he : s+(((t.1-s).toNNReal:ℝ≥0):ℝ)=t.1 := by
      rw [Real.coe_toNNReal _ (sub_nonneg.2 (hst t))]
      ring
    have hh := hx (t.1-s).toNNReal
    rw [he] at hh
    exact Prod.ext hh.1 hh.2
  have hQread : I.restrict∘B=ᵐ[Q] R∘(fun x=>((D s x,Y s x),HQ x)) := by
    filter_upwards [hQae] with x hx
    funext t
    have he : s+(((t.1-s).toNNReal:ℝ≥0):ℝ)=t.1 := by
      rw [Real.coe_toNNReal _ (sub_nonneg.2 (hst t))]
      ring
    have hh := hx (t.1-s).toNNReal
    rw [he] at hh
    exact Prod.ext hh.1 hh.2
  have hI : Measurable (I.restrict : (ℝ→ℝ×ℝ)→(I→ℝ×ℝ)) :=
    Measurable.of_eval fun t=>measurable_pi_apply t.1
  rw [Measure.map_map hI hA,Measure.map_map hI hB,Measure.map_congr hPread,
    Measure.map_congr hQread,←Measure.map_map hR (((hC s).prodMk (hX s)).prodMk hHP),
    ←Measure.map_map hR (((hD s).prodMk (hY s)).prodMk hHQ),hPLaw,hQLaw]

end IGBlueprint.Lib.N22_1
