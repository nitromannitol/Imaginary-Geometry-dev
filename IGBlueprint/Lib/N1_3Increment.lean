import IGBlueprint.Lib.N1_1PhysicalTail
import IGBlueprint.Lib.N1_1Life

/-! With the mark at the target the conditional law in the chart is
unchanged. The chart-dependent scale acts on the capacity time as its square. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_3
open IGBlueprint N1_1 N1_1.GapCutoff InteractingSLE InteractingSLE.Sec7.Lemma71C
  InteractingSLE.Sec7.PocketTraversal InteractingSLE.YuanCharacterisation

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

variable {E : Set Curve} {Φ : Curve → ℝ≥0∞} {μ : Measure Curve}

theorem target_goodD (hdil : ∀ a, 0 < a → inChart (dilation a) μ = μ)
    (hr : RestartU μ (fun _ _ ν => ν = μ)) : ∀ᵐ c ∂μ, GoodD c := by
  haveI : IsProbabilityMeasure μ := hr.1
  have hg := (ae_driven' hr (fun _ _ _ he => he.symm ▸ ae_good hr)).mono
    fun _ h => And.intro h.1 h.2.2
  filter_upwards [hg,ae_capLife_top_of_dil hdil hg] with c hc hl
  exact ⟨hc.1,hc.2,hl⟩

theorem driver_on_tail (hg : ∀ c ∈ E, GoodD c)
    (he : ∀ c ∈ E, ∀ v ∈ unitInterval, Φ (c.part 0 v) = capU c v)
    {u v : ℝ≥0} (hu : 0 < u) (huv : u ≤ v)
    {a : Curve} {U : Region} {f : SphereMap} (hf : ChordChart f U a.finish pole)
    {α : ℝ≥0} (hα : 0 < α) {b : ℝ}
    (hab : ∀ w : ℂ, 0 ≤ w.im → f (pt w) = pt (invExt (Kx a) ((α : ℂ) * w + b)))
    {d : Curve} (hd : d ∈ E) (hp : (a,d.map f) ∈ goodPairs (passStop Φ u) E) :
    let c := N1_1J.joinC (a,d.map f)
    WE E c v - WE E c u = α * WE E d ((v-u)/α^2) := by
  intro c
  obtain ⟨hc,hl,ha,htail⟩ := goodPairs_spec (capacity_cutAt hg he hu) hp
  obtain ⟨τ,hτ,hcτ,hL,-⟩ := capacity_cutAt hg he hu _ hc hl
  have hτI : τ ∈ unitInterval := ⟨hτ.1.le,hτ.2.le⟩
  have ha' : a = c.part 0 τ := ha.symm.trans hcτ
  have he' : c.part τ 1 = d.map f := by
    rw [← after_part c hτI hL, ← hcτ]
    exact htail
  have hpass : passT Φ u c = τ := by
    have h := congrArg Lc (show c.part 0 (passT Φ u c) = c.part 0 τ from hcτ)
    rw [Lc_part c (passT_mem c),Lc_part c hτI] at h
    exact mul_right_cancel₀ hL.ne' h
  have hcap : capClock (cf c) (τ / (1-τ)) = u := by
    rw [← hpass]
    exact (capacity_pass hg he hc u).2.1
  rw [ha'] at hab hf
  obtain ⟨hgc,hcd,hcl⟩ := hg c hc
  obtain ⟨hgd,hdd,hdl⟩ := hg d hd
  have hap : 0 < (α : ℝ) := hα
  obtain ⟨-,hw⟩ := tail_link hgc.1 hgc.2.2 hcd hcl hτ.1 hτ.2 hgd.1 hgd.2.2 hdd hdl
    hap hab hf.2.2 hf.1.2 he'
  have hh := hw (((v-u)/α^2 : ℝ≥0) : ℝ) (NNReal.coe_nonneg _)
  rw [hcap,show (u : ℝ) + (α : ℝ)^2 * (((v-u)/α^2 : ℝ≥0) : ℝ) = v by
    rw [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_sub huv,
      mul_div_cancel₀ _ (pow_ne_zero 2 hap.ne')]; ring] at hh
  rw [WE_eq hc hcd hcl, WE_eq hd hdd hdl, ← drvR_eq v, ← drvR_eq u]
  exact ((div_eq_iff hap.ne').mp hh.symm).trans (mul_comm _ _)

theorem dilation_read (hdil : ∀ a, 0 < a → inChart (dilation a) μ = μ)
    (hE : MeasurableSet E) (hg : ∀ c ∈ E, GoodD c) (ha : ∀ᵐ c ∂μ, c ∈ E)
    {α : ℝ≥0} (hα : 0 < α) (t : ℝ≥0) :
    μ.map (fun c => (α : ℝ) * WE E c (t / α^2)) = μ.map (fun c => WE E c t) := by
  let D := fun c : Curve => c.map (dilation α)
  have hm : AEMeasurable D μ := N17_2Chart.aemeasurable_map isCompact_univ
    (continuous_dilation' (NNReal.coe_pos.mpr hα).ne').continuousOn
    (Eventually.of_forall fun c => subset_univ _)
  have hD : μ.map D = μ := hdil _ hα
  have hD' : ∀ᵐ c ∂μ, D c ∈ E := ae_of_ae_map hm (p := fun c => c ∈ E) (hD.symm ▸ ha)
  have hw := measurable_WE_at hE (fun c h => (hg c h).2.1) t
  calc
    _ = μ.map ((fun c => WE E c t) ∘ D) := by
      apply Measure.map_congr
      filter_upwards [ha,hD'] with c hc hd
      exact (WE_map_dilation hα hc (hg c hc) hd (hg _ hd) t).symm
    _ = _ := by rw [← AEMeasurable.map_map_of_aemeasurable hw.aemeasurable hm,hD]

end IGBlueprint.Lib.N1_3
