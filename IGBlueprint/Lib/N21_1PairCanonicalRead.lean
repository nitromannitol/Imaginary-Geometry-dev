import IGBlueprint.Lib.N21_1PairCodeCouple

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (PCode enc)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ}

/-- On the canonical Brownian code law, the entire radial solution code
has a measurable reading, and each stopped reading is measurable from
the corresponding stopped Brownian code almost everywhere. -/
theorem exists_canonical_radial_read {q μ : ℝ} (hq : 0 < q) {a : CircleWord}
    {B : ℝ≥0 → Ω → ℝ} {X : Ω → Radial}
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω=0)
    (hX : Adapted F (fun t ω => (X ω).past t)) (hXm : Measurable X)
    (hs : ∀ᵐ ω ∂P, (X ω).solves q μ a (B · ω)) :
    let b (ω : Ω) := enc (B · ω)
    let μB := P.map b
    ∃ g : PCode → RadialCode, Measurable g ∧ (∀ᵐ ω ∂P, g (b ω)=encodeRadial (X ω)) ∧
      ∀ t : ℝ≥0, ∃ f : PCode → RadialCode, Measurable f ∧
        ∀ᵐ c ∂μB, stopRadialCode t (g c)=f (stopAngleCode t c) := by
  let b (ω : Ω) := enc (B · ω)
  let x (ω : Ω) := encodeRadial (X ω)
  let μB := P.map b
  let κ := condDistrib x b P
  let Q := copyLaw μB κ
  let g := radialKernelRead κ
  have hb : Measurable b := IGBlueprint.Lib.OneStrong.measurable_enc.comp (Measurable.of_eval
    fun t => (hB.2.1 t).mono (F.le t) le_rfl)
  have hx : Measurable x := measurable_encodeRadial.comp hXm
  letI : IsProbabilityMeasure μB := by dsimp [μB]; infer_instance
  letI : IsProbabilityMeasure Q := copyLaw_probability μB κ
  have hXc : ∀ᵐ ω ∂P, Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i) :=
    hs.mono fun ω hω => ⟨hω.1.1,hω.1.2.1⟩
  have hcopy : ∀ᵐ p ∂Q, p.2.1=p.2.2 := coupled_radial_codes_equal hq hB hBc hB0 hX hXm hs
  have hdirac : ∀ᵐ c ∂μB, ∃ r, κ c=Measure.dirac r := by
    have hm : MeasurableSet {p : RadialCopies | p.2.1=p.2.2} :=
      measurableSet_eq_fun measurable_snd.fst measurable_snd.snd
    have hh := (Measure.ae_compProd_iff (μ := μB) (κ := κ ×ₖ κ) hm).1 hcopy
    filter_upwards [hh] with c hc
    rw [Kernel.prod_apply] at hc
    exact exists_dirac_of_independent_equal hc
  have hread : ∀ᵐ c ∂μB, ∀ᵐ r ∂κ c, g c=r := by
    filter_upwards [hdirac] with c hc
    obtain ⟨r,hr⟩ := hc
    rw [hr,ae_dirac_eq]
    exact Filter.eventually_pure.2 (radialKernelRead_dirac hr)
  have hg : Measurable g := measurable_radialKernelRead κ
  have hmeas : MeasurableSet {p : RadialExperimentCode | g p.1=p.2} :=
    measurableSet_eq_fun (hg.comp measurable_fst) measurable_snd
  have hJ := (Measure.ae_compProd_iff (μ := μB) (κ := κ) hmeas).2 hread
  rw [compProd_map_condDistrib hb.aemeasurable hx.aemeasurable] at hJ
  have hreadOrig := (ae_map_iff (hb.prodMk hx).aemeasurable hmeas).1 hJ
  refine ⟨g,hg,hreadOrig,fun t => ?_⟩
  let u (ω : Ω) := enc (fun s => B (min t s) ω)
  let y (ω : Ω) := encodePast (X ω) t
  let η := condDistrib y u P
  let f := radialKernelRead η
  have hf : Measurable f := measurable_radialKernelRead η
  have hκ : κ.map (stopRadialCode t) =ᵐ[μB] η.comap (stopAngleCode t) (measurable_stopAngleCode t) :=
    radialCode_condDistrib_past hB hBc hX hXm hXc t
  refine ⟨f,hf,?_⟩
  filter_upwards [hdirac,hκ] with c hc hkc
  obtain ⟨r,hr⟩ := hc
  have hη : η (stopAngleCode t c)=Measure.dirac (stopRadialCode t r) := by
    rw [Kernel.map_apply _ (measurable_stopRadialCode t),Kernel.comap_apply,hr,Measure.map_dirac' (measurable_stopRadialCode t)] at hkc
    exact hkc.symm
  change stopRadialCode t (radialKernelRead κ c)=radialKernelRead η (stopAngleCode t c)
  rw [radialKernelRead_dirac hr,radialKernelRead_dirac hη]

end IGBlueprint.Lib.N21_1Pair
