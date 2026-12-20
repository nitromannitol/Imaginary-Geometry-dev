import IGBlueprint.Lib.N22_1StationaryAbsoluteGap
import IGBlueprint.Lib.N22_1CanonicalGapUnique
import IGBlueprint.Lib.N22_1SigmaGoodGap

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N20_0 OneRad OneLaw RadTransfer RMk QuantumZipper.RS

/-- Independent early Brownian restarts of an actual good gap force
the stationary initial pair and determine the entire future gap. -/
theorem completed_stationary_restart {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [SigmaFinite P] {q ρ μ base : ℝ} (hq : 0<q) (hρ : -2<ρ)
    {W : Measure CPath} [IsProbabilityMeasure W] (hW : IsBrownianReal canonBM0 W)
    (hW0 : ∀ᵐ w∂W,w.1 0=0)
    {C X : ℝ→Ω→ℝ} (hC : ∀ s,Measurable (C s)) (hX : ∀ s,Measurable (X s))
    (hVol : ∀ s : ℝ,s ≤ base→P.map (C s)=volume)
    (hCut : ∀ s : ℝ,s ≤ base→∃ H : Ω→CPath,Measurable H ∧
      P.map (fun x=>((C s x,X s x),H x))=(P.map (fun x=>(C s x,X s x))).prod W ∧
      ∀ᵐ x∂P, (∀ u : ℝ≥0,C (s+u) x=C s x+canonBM0 u (H x)) ∧
        GoodGap q ρ μ (X s x) (fun u=>canonBM0 u (H x)) (fun u=>X (s+u) x)) :
    ∀ s : ℝ,s ≤ base→∃ H : Ω→CPath,Measurable H ∧
      P.map (fun x=>((C s x,X s x),H x))=(volume.prod (gapLaw q ρ μ)).prod W ∧
      ∀ᵐ x∂P,∀ u : ℝ≥0,C (s+u) x=C s x+canonBM0 u (H x) ∧
        X (s+u) x=gapPath q ρ μ (X s x) canonBM0 (H x) u := by
  intro s hs
  have hStationary : P.map (fun x=>(C s x,X s x))=volume.prod (gapLaw q ρ μ) := by
    apply stationary_absolute_gap hq hρ hW hW0 (hC s) (hX s) (hVol s hs) 1
    intro d
    let a := s-(d:ℝ)
    have ha : a ≤ base := (sub_le_self _ d.2).trans hs
    obtain ⟨H,hH,hLaw,hGood⟩ := hCut a ha
    have hPair : P.map (fun x=>(C a x,H x))=volume.prod W := by
      let f : (ℝ×ℝ)×CPath→ℝ×CPath := Prod.map Prod.fst id
      have hf : Measurable f := measurable_fst.fst.prodMk measurable_snd
      have hh := congrArg (fun m : Measure ((ℝ×ℝ)×CPath)=>m.map f) hLaw
      rw [Measure.map_map hf (((hC a).prodMk (hX a)).prodMk hH),show f=Prod.map Prod.fst id from rfl,←Measure.map_prod_map _ _ measurable_fst measurable_id,
        Measure.map_id,Measure.map_map measurable_fst ((hC a).prodMk (hX a))] at hh
      change P.map (fun x=>(C a x,H x))=(P.map (C a)).prod W at hh
      rw [hVol a ha] at hh
      exact hh
    refine ⟨C a,H,fun x u=>X (a+u) x,hC a,hH,hPair,?_,?_⟩
    · filter_upwards [hGood] with x hx
      have h := hx.1 d
      rw [show a+(d:ℝ)=s by dsimp [a];ring] at h
      simpa only [one_mul] using h
    · filter_upwards [hGood] with x hx
      refine ⟨?_,?_⟩
      · simpa only [NNReal.coe_zero,add_zero] using hx.2
      · rw [show a+(d:ℝ)=s by dsimp [a];ring]
  obtain ⟨H,hH,hLaw,hGood⟩ := hCut s hs
  have hProd : P.map (fun x=>(X s x,H x))=(P.map (X s)).prod W := by
    let f : (ℝ×ℝ)×CPath→ℝ×CPath := Prod.map Prod.snd id
    have hf : Measurable f := measurable_fst.snd.prodMk measurable_snd
    have hh := congrArg (fun m : Measure ((ℝ×ℝ)×CPath)=>m.map f) hLaw
    rw [Measure.map_map hf (((hC s).prodMk (hX s)).prodMk hH),
      show f=Prod.map Prod.snd id from rfl,←Measure.map_prod_map _ _ measurable_snd measurable_id,Measure.map_id,
      Measure.map_map measurable_snd ((hC s).prodMk (hX s))] at hh
    exact hh
  have hRange : ∀ᵐ x∂P,X s x∈Icc 0 (2*π) := by
    filter_upwards [hGood] with x hx
    simpa only [NNReal.coe_zero,add_zero] using hx.2.2.1 0
  have hCanon := ae_goodGap_of_product (μ:=μ) hq hρ (hX s) hH hProd hRange hW
  refine ⟨H,hH,hLaw.trans (congrArg (fun m : Measure (ℝ×ℝ)=>m.prod W) hStationary),?_⟩
  filter_upwards [hGood,hCanon] with x hx hy
  intro u
  exact ⟨hx.1 u,congrFun (canonical_gap_unique hρ hx.2 hy) u⟩

end IGBlueprint.Lib.N22_1
