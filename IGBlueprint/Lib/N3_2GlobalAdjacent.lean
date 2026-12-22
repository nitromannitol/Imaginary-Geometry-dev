import InteractingSLE.Spec.Sec7.Lemma71Joint
import IGBlueprint.Lib.N3_2GeneratedPath
import InteractingSLE.Spec.Sec7.Aux122DisintEvol

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open QuantumZipper (H fwdHull zeroGFFTestCov)
open LQGMetric (DistOn TestOn)
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE InteractingSLE.Sec7 InteractingSLE.Sec7.Lemma71J

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓖 : Filtration ℝ≥0 mΩ} [𝓖.IsRightContinuous] {κ rL rR : ℝ} {γ : Ω → ℝ → ℂ} {W : ℝ≥0 → Ω → ℝ}
  {T : Ω → ℝ≥0∞} {h : Ω → DistOn upperHalfPlaneOpens} {c : Ω → Chart} {a k : ℝ}

/-- The ordinary adjacent two-seed driver has infinite lifetime
under its actual chart characteristic functions, for every two
legal adjacent weights. -/
theorem exists_global_adjacent_chart (hκ : 0 < κ) (hL : -2 < rL) (hR : -2 < rR)
    (hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[𝓖 0] s)
    (hγ : ∀ᵐ ω ∂P, ContinuousOn (γ ω) (Ici 0) ∧ InjOn (γ ω) (Ici 0) ∧ MapsTo (γ ω) (Ici 0) QuantumZipper.Hbar ∧
      γ ω 0 = 0 ∧ Tendsto (fun t => ‖γ ω t‖) atTop atTop ∧
      interior {u ∈ Ici (0 : ℝ) | 0 < u ∧ (γ ω u).im = 0} = ∅)
    (hW0 : ∀ ω, W 0 ω = 0) (hc : ∀ ω, ContinuousOn (fun t => W t ω) {t : ℝ≥0 | (t : ℝ≥0∞) < T ω})
    (hWa : AdaptedBefore 𝓖 T W)
    (hK : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → ∃ s : ℝ≥0, (s : ℝ≥0∞) < T ω ∧
      fwdHull (fun s : ℝ => W s.toNNReal ω) s = fillH (γ ω '' Icc 0 t))
    (hh : Measurable h) (hcc : ∀ ω, (c ω).IsConformal)
    (hdom : ∀ z, MeasurableSet[𝓖 0] {ω | z ∈ (c ω).dom})
    (hfwd : ∀ z, Measurable[𝓖 0] ({ω | z ∈ (c ω).dom}.indicator fun ω => (c ω).1 z))
    (hliftm : ∀ z, Measurable[𝓖 0] ({ω | z ∈ (c ω).dom}.indicator fun ω => (c ω).2.2 z))
    (hliftc : ∀ ω, ContinuousOn (c ω).2.2 (c ω).dom)
    (hcf : Coupling.MartMeans2.IsChartCouplingCharFun κ (fun _ : Fin 1 => rL)
      (fun _ : Fin 1 => rR) P 𝓖 W (MartChar.geomL W LP.twoSeedXL) (MartChar.geomR W LP.twoSeedXR)
      T c a k h) :
    ∃ (W' : ℝ≥0 → Ω → ℝ) (G : Set Ω), MeasurableSet[𝓖 0] G ∧ (∀ᵐ ω ∂P, ω ∈ G) ∧
      (∀ ω ∈ G, T ω = ⊤ ∧ ∀ t, W' t ω = W t ω) ∧
      (∀ ω, W' 0 ω = 0) ∧ (∀ ω, Continuous fun t => W' t ω) ∧ StronglyAdapted 𝓖 W' ∧
      (∀ᵐ ω ∂P, ∀ t, 0 ≤ t → ∃ s, 0 ≤ s ∧
        fwdHull (fun s : ℝ => W' s.toNNReal ω) s = fillH (γ ω '' Icc 0 t)) ∧
      Coupling.MartMeans2.IsChartCouplingCharFun κ (fun _ : Fin 1 => rL)
        (fun _ : Fin 1 => rR) P 𝓖 W' (MartChar.geomL W' LP.twoSeedXL)
        (MartChar.geomR W' LP.twoSeedXR) (fun _ => ⊤) c a k h := by
  classical
  have hunb : ∀ᵐ ω ∂P, T ω ≠ ⊤ → ∀ C : ℝ, ∃ s : ℝ≥0, (s : ℝ≥0∞) < T ω ∧ C < |W s ω| := by
    filter_upwards [hγ, hK] with ω hγω hKω
    obtain ⟨hγc, -, hγH, hγ0, hγinf, hγR⟩ := hγω
    exact Lemma71B.unbounded_of_fwdHull_eq (hc ω) hγc hγH hγ0 hγinf hγR hKω
  have hm := Lemma71C.hasMartingaleMeansBefore_of_isChartTransport
    (h' := fun ω => Chart.chartTransport (hcc ω) 1 a k (h ω)) hcc hdom hfwd hliftm hliftc hh hnull hW0 hc hWa
    hunb hcf fun ω => Chart.isChartTransport_chartTransport (hcc ω)
      (Chart.locallyIntegrableOn_of_continuousOn ((hcc ω).continuousOn_lift_inv (hliftc ω))) 1 a k (h ω)
  have hT := Lemma71B.ae_eq_top_of_hasMartingaleMeansBefore hκ hL hR hm hW0 hc hWa hnull hunb
  -- the good event `G`, in `𝓖₀`, on which `T = ⊤`
  set Bad := {ω | ¬ T ω = ⊤} with hBad
  have hBad0 : P Bad = 0 := ae_iff.1 hT
  set G := (toMeasurable P Bad)ᶜ with hGdef
  have hG : MeasurableSet[𝓖 0] G :=
    (hnull _ (measurableSet_toMeasurable P Bad) (by rw [measure_toMeasurable]; exact hBad0)).compl
  have hGt : ∀ t, MeasurableSet[𝓖 t] G := fun t => 𝓖.mono zero_le _ hG
  have hTG : ∀ ω ∈ G, T ω = ⊤ := fun ω hω => by
    by_contra h
    exact hω (subset_toMeasurable P Bad h)
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    have hGc : P Gᶜ = 0 := by rw [hGdef, compl_compl, measure_toMeasurable]; exact hBad0
    rw [ae_iff]
    simpa only [compl_def] using hGc
  set W' : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ G then W t ω else 0 with hW'def
  have hW'G : ∀ ω ∈ G, ∀ t, W' t ω = W t ω := fun ω hω t => by simp only [hW'def, hω, ↓reduceIte]
  have hW'n : ∀ ω ∉ G, ∀ t, W' t ω = 0 := fun ω hω t => by simp only [hW'def, hω, ↓reduceIte]
  have hW'0 : ∀ ω, W' 0 ω = 0 := fun ω => by
    by_cases hω : ω ∈ G
    · rw [hW'G ω hω, hW0]
    · exact hW'n ω hω 0
  have hW'c : ∀ ω, Continuous fun t => W' t ω := fun ω => by
    by_cases hω : ω ∈ G
    · have heq : (fun t => W' t ω) = fun t => W t ω := funext (hW'G ω hω)
      rw [heq]
      have hcu := hc ω
      have huniv : {t : ℝ≥0 | (t : ℝ≥0∞) < T ω} = univ := by
        ext t
        simp [hTG ω hω]
      rw [huniv] at hcu
      exact continuousOn_univ.1 hcu
    · have heq : (fun t => W' t ω) = fun _ => (0 : ℝ) := funext (hW'n ω hω)
      rw [heq]
      exact continuous_const
  have hW'a : StronglyAdapted 𝓖 W' := fun t => by
    have heq : (fun ω => W' t ω) = G.indicator (Girsanov.killed T W t) := funext fun ω => by
      by_cases hω : ω ∈ G
      · rw [hW'G ω hω, indicator_of_mem hω,
          Girsanov.killed_of_lt (by rw [hTG ω hω]; exact ENNReal.coe_lt_top)]
      · rw [hW'n ω hω, indicator_of_notMem hω]
    show StronglyMeasurable[𝓖 t] fun ω => W' t ω
    rw [heq]
    exact ((Girsanov.measurable_killed hWa t).indicator (hGt t)).stronglyMeasurable
  have hpath : ∀ ω ∈ G, (fun s : ℝ => W' s.toNNReal ω) = fun s : ℝ => W s.toNNReal ω :=
    fun ω hω => funext fun s => hW'G ω hω _
  have hgeomL : ∀ ω ∈ G, ∀ i t, MartChar.geomL W' LP.twoSeedXL i t ω = MartChar.geomL W LP.twoSeedXL i t ω :=
    fun ω hω i t => by
      have : Bessel.realPath (fun t ω => -W' t ω) ω = Bessel.realPath (fun t ω => -W t ω) ω :=
        funext fun s => by simp only [Bessel.realPath, hW'G ω hω]
      simp only [MartChar.geomL, this]
  have hgeomR : ∀ ω ∈ G, ∀ i t, MartChar.geomR W' LP.twoSeedXR i t ω = MartChar.geomR W LP.twoSeedXR i t ω :=
    fun ω hω i t => by
      have : Bessel.realPath W' ω = Bessel.realPath W ω :=
        funext fun s => by simp only [Bessel.realPath, hW'G ω hω]
      simp only [MartChar.geomR, this]
  refine ⟨W', G, hG, hGae, fun ω hω => ⟨hTG ω hω, hW'G ω hω⟩, hW'0, hW'c, hW'a, ?_, ?_⟩
  · filter_upwards [hK, hGae] with ω hKω hω t ht
    obtain ⟨s, -, hs⟩ := hKω t ht
    refine ⟨s, s.coe_nonneg, ?_⟩
    rw [hpath ω hω]
    exact hs
  -- the chart clause for the global driver
  intro τ hτ hlt u' hu' φ
  set ρL : Fin 1 → ℝ := fun _ => rL with hρL
  set ρR : Fin 1 → ℝ := fun _ => rR with hρR
  set u : Ω → ℂ → ℝ := fun ω => if ω ∈ G then u' ω else
    MartChar.meanExt κ ρL ρR (W ((τ ω).untopD 0) ω) (fun i => MartChar.geomL W LP.twoSeedXL i ((τ ω).untopD 0) ω)
      (fun i => MartChar.geomR W LP.twoSeedXR i ((τ ω).untopD 0) ω) with hudef
  have hu : ∀ ω, IsBoundedHarmonicExtension
      (forceBoundaryData κ ρL ρR
        (fun i => MartChar.geomL W LP.twoSeedXL i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)
        (fun i => MartChar.geomR W LP.twoSeedXR i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω))
      (forceJumpSet (fun i => MartChar.geomL W LP.twoSeedXL i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)
        (fun i => MartChar.geomR W LP.twoSeedXR i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)) (u ω) := by
    intro ω
    by_cases hω : ω ∈ G
    · have h1 := hu' ω
      simp only [hgeomL ω hω, hgeomR ω hω, hW'G ω hω] at h1
      simp only [hudef, hω, ↓reduceIte]
      exact h1
    · simp only [hudef, hω, ↓reduceIte]
      exact MartChar.isBoundedHarmonicExtension_meanExt κ ρL ρR _ _ _
  have hltT : ∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < T ω := by
    filter_upwards [hlt, hGae] with ω h1 hω
    rw [hTG ω hω]
    exact h1
  have hold := hcf τ hτ hltT u hu φ
  filter_upwards [hold, hGae] with ω hω hωG hsub
  rw [hpath ω hωG] at hsub ⊢
  have huω : u ω = u' ω := by simp only [hudef, hωG, ↓reduceIte]
  rw [hω hsub, huω]

/-- Once the actual branch clock is global, the same chart
characteristics give integrated evolution in the full initial-history
filtration. No independence from the initial holder is assumed here. -/
theorem integrated_adjacent_of_chart {W' : ℝ≥0→Ω→ℝ}
    (hκ : 0<κ) (hL : -2<rL) (hR : -2<rR)
    (hW0 : ∀ ω,W' 0 ω=0) (hWc : ∀ ω,Continuous (fun t=>W' t ω))
    (hWa : StronglyAdapted 𝓖 W')
    (hh : Measurable h) (hc : ∀ ω,(c ω).IsConformal)
    (hdom : ∀ z,MeasurableSet[𝓖 0] {ω|z∈(c ω).dom})
    (hfwd : ∀ z,Measurable[𝓖 0] ({ω|z∈(c ω).dom}.indicator fun ω=>(c ω).1 z))
    (hliftm : ∀ z,Measurable[𝓖 0] ({ω|z∈(c ω).dom}.indicator fun ω=>(c ω).2.2 z))
    (hliftc : ∀ ω,ContinuousOn (c ω).2.2 (c ω).dom)
    (hcf : Coupling.MartMeans2.IsChartCouplingCharFun κ (fun _ : Fin 1=>rL) (fun _ : Fin 1=>rR)
      P 𝓖 W' (MartChar.geomL W' LP.twoSeedXL) (MartChar.geomR W' LP.twoSeedXR)
      (fun _=>⊤) c a k h) :
    ∃ B : ℝ≥0→Ω→ℝ,IsIntegratedSLEEvolution κ LP.twoSeedXL LP.twoSeedXR
      (fun _ : Fin 1=>rL) (fun _ : Fin 1=>rR) P 𝓖 W'
      (MartChar.geomL W' LP.twoSeedXL) (MartChar.geomR W' LP.twoSeedXR) B (fun _=>⊤) := by
  have ht : ∀ ω,IsChartTransport (c ω) 1 a k (h ω) (Chart.chartTransport (hc ω) 1 a k (h ω)) :=
    fun ω=>Chart.isChartTransport_chartTransport (hc ω)
      (Chart.locallyIntegrableOn_of_continuousOn ((hc ω).continuousOn_lift_inv (hliftc ω))) 1 a k (h ω)
  have hmart := Coupling.MartMeans2.hasTwoSeedMartingaleMeans_of_isChartTransport hc hdom hfwd hliftm hliftc hh
    hW0 hWc hWa hcf ht
  have hE := MartChar.isIntegratedSLEEvolution_geom_of_couplingMean
    (ρL:=fun _ : Fin 1=>rL) (ρR:=fun _ : Fin 1=>rR)
    hκ Lemma71.isOrderedForceWord_twoSeed hW0 hWc hWa hmart
  have hζ : (fun ω=>MartChar.thresholdTime (fun _ : Fin 1=>rL) (fun _ : Fin 1=>rR)
      (fun t=>W' t ω) (fun i t=>MartChar.geomL W' LP.twoSeedXL i t ω)
      (fun j t=>MartChar.geomR W' LP.twoSeedXR j t ω))=(fun _=>⊤) := by
    funext ω
    exact Lemma71.thresholdTime_eq_top_of_fin_one hL hR _ _ _
  rw [hζ] at hE
  exact ⟨_,hE⟩

/-- The same actual integrated driving law is a random-word evolution
over any initially measurable holder record, with constant adjacent
marks. This gives the native disintegration input on the original space. -/
theorem adjacent_evolution_over_holder {E : MeasurableSpace Ω} (hE : E≤𝓖 0)
    {W' : ℝ≥0→Ω→ℝ} {B : ℝ≥0→Ω→ℝ}
    (h : IsIntegratedSLEEvolution κ LP.twoSeedXL LP.twoSeedXR
      (fun _ : Fin 1=>rL) (fun _ : Fin 1=>rR) P 𝓖 W'
      (MartChar.geomL W' LP.twoSeedXL) (MartChar.geomR W' LP.twoSeedXR) B (fun _=>⊤)) :
    @Aux122Disint.IsRandomWordEvolution Ω mΩ κ 1 1 P E univ (fun _=>LP.twoSeedXL) (fun _=>LP.twoSeedXR)
      (fun _ : Fin 1=>rL) (fun _ : Fin 1=>rR) 𝓖 W'
      (MartChar.geomL W' LP.twoSeedXL) (MartChar.geomR W' LP.twoSeedXR) B (fun _=>⊤) := by
  exact ⟨hE,MeasurableSet.univ,measurable_const,measurable_const,h.1,h.2.1,h.2.2.1,h.2.2.2.1,
    h.2.2.2.2.mono fun _ hp _=>hp⟩

end IGBlueprint.Lib.N3_2
