import IGBlueprint.Lib.N24_3ActualGroundEnergy
import IGBlueprint.Lib.N24_3GroundedTransfer
import IGBlueprint.Lib.N30_2EnergyHarmonic

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3 N20_0
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

/-- Actual marked physical coordinate transport preserves the
grounded regular mean on every surviving compact test. This is the
unconditional samplewise mean-strip identity needed by the raw
proper exit prescription, at every corresponding retained cut. -/
theorem actual_grounded_transport {e y : PlaneRay} {T : ℝ} {σ : ℝ≃oℝ}
    (he : e.geometricTo T) (hy : y.geometricTo (σ T)) (hec : e∈planeCont) (hyc : y∈planeCont)
    {c : InteriorChart} (hc : c.good) (W : ℂ≃ₜℂ) (hW0 : W 0=0)
    {O : Set ℂ} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOconn : IsPreconnected (pt '' O)ᶜ) (hOU : O⊆points c.U) (hWF : EqOn W c.f O)
    (hKO : ∀ s≤T,e.trace s⊆O) (htrace : ∀ s≤T,W '' e.trace s=y.trace (σ s))
    {A C : ℝ→ℂ→ℂ} (hAC : PhysicalChartHistory e y T σ W c O A C)
    (hMarks : ∀ s≤T,(y.U (σ s),y.X (σ s))=
      imageMark (fun x=>x+closedArgument
        (relativeArgument e y s (σ s) W (totalChartArgument c) (A s)) (cis x)) (e.U s) (e.X s))
    {k : ℝ} (hk : flowing k) {m : ℂ→ℝ} (hm : properData c.U m) :
    ∀ s≤T,∀ M : Fld c.U,e.grounded (Seed.flow k 0 0) m s M →
      y.grounded (Seed.flow k 0 0) (c.imageMean k m) (σ s) (c.write k M) := by
  intro s hs M hM
  let t := σ s
  let p := Seed.flow k 0 0
  have he' := N30_1PastGeometry.geometricTo_mono he hs
  have hy' := N30_1PastGeometry.geometricTo_mono hy (σ.monotone hs)
  have hKO' (u : ℝ) (hu : u≤ s) := hKO u (hu.trans hs)
  have htrace' (u : ℝ) (hu : u≤ s) := htrace u (hu.trans hs)
  have hMarks' (u : ℝ) (hu : u≤ s) := hMarks u (hu.trans hs)
  have hAC' : PhysicalChartHistory e y s σ W c O A C :=
    ⟨fun u hu=>hAC.contA u (hu.trans hs),fun u hu=>hAC.contB u (hu.trans hs),
      fun u hu=>hAC.bijA u (hu.trans hs),fun u hu=>hAC.bijB u (hu.trans hs),
      fun u hu=>hAC.inv u (hu.trans hs),fun u hu=>hAC.chart u (hu.trans hs),
      fun u hu=>hAC.reverseChart u (hu.trans hs),fun u hu=>hAC.unit u (hu.trans hs),
      fun u hu=>hAC.collar u (hu.trans hs)⟩
  have hK := compact_trace_of_continuous_prefix he.1 he.2.2.1 hs
  have hK' := compact_trace_of_continuous_prefix hy.1 hy.2.2.1 (σ.monotone hs)
  have hKU := (hKO s hs).trans hOU
  have hImage : c.f '' e.trace s=y.trace t := by
    rw [←htrace s hs]
    exact image_congr (fun z hz=>(hWF (hKO s hs hz)).symm)
  have hK'V : y.trace t⊆points c.V := by rw [←hImage];exact (image_mono hKU).trans (chart_bijections hc).1.2.mapsTo.image_subset
  have hV : ZBAdmissible c.V := (image_properData hc hm k).1.2
  let D₀ : Window := ⟨points c.V\y.trace t,c.V.isOpen.sdiff hK'.isClosed⟩
  have hD₀ : points D₀=points c.V\y.trace t := rfl
  have hDV : D₀≤ c.V := diff_subset
  have hD := InteractingSLE.GFF.zbAdmissible_mono hDV hV
  have hDne : (points D₀).Nonempty := by
    by_contra hn
    have hEq : points c.V=y.trace t := subset_antisymm (fun z hz=>by
      by_contra h;exact hn ⟨z,hz,h⟩) hK'V
    have hcl : IsClopen (points c.V) := ⟨by rw [hEq];exact hK'.isClosed,c.V.isOpen⟩
    have hall := (isClopen_iff.1 hcl).resolve_left (by rw [hEq];exact Set.nonempty_iff_ne_empty.1 ⟨0,zero_mem_trace y t⟩)
    exact scDomain_ne_top hc.2.1 (SetLike.ext' hall)
  have hSurv : c.g '' points D₀=points c.U\e.trace s := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      have hz := (chart_bijections hc).2.2.mapsTo hw.1
      refine ⟨hz,?_⟩
      intro h
      exact hw.2 (hImage ▸ ⟨_,h,hc.2.2.2.2.2.1.2 hw.1⟩)
    · intro hz
      refine ⟨c.f z,⟨(chart_bijections hc).1.2.mapsTo hz.1,?_⟩,hc.2.2.2.2.2.1.1 hz.1⟩
      rw [←hImage]
      rintro ⟨w,hw,heq⟩
      exact hz.2 ((chart_bijections hc).1.2.injOn (hKU hw) hz.1 heq ▸ hw)
  have hyB := (actual_transported_banks he' hy' hec hyc hc W hW0 hO hOc hOconn hOU hWF
    hKO' htrace' hAC' hMarks' hk.1 hM.1).1
  refine ⟨hyB,?_⟩
  intro ψ' hψ' φ hφ
  obtain ⟨ψ,hψ,hψEq⟩ := pull_plateau_through_chart hc hKU hImage hψ'
  obtain ⟨v,hv⟩ := actual_grounded_difference_energy he' hy' hec hyc hc W hW0 hO hOc hOconn
    hOU hWF hKO' htrace' hAC' hMarks' hk.1 hM.1 hψ hψ' hψEq hD₀ hD hDne
  have hEnergy := N30_2EnergyHarmonic.EnergyRep.congr hv (q:=fun z=>ψ (c.g z)*(e.mean p s (c.g z)-m (c.g z))-
      ψ' z*(y.mean p t z-c.imageMean k m z)) (fun z hz=>by
        beta_reduce
        rw [hψEq z hz.1]
        unfold InteriorChart.imageMean
        ring)
  exact grounded_transfer_from_energy hc hm.2.2.2.2 hM hyB hK.isClosed hK'.isClosed hKU hK'V
    hψ hψ' hV hD₀ hDne hSurv hEnergy φ hφ

end IGBlueprint.Lib.N24_3
