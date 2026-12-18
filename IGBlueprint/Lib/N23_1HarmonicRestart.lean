import IGBlueprint.Lib.N23_1FutureVisit

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib.SphereTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The driver event that almost every angular boundary observation
misses every future visit in the observed past chart. -/
def harmonicAvoid (F : CutRecord × ℂ → Sph) : Set (CutRecord × Angle) :=
  {b | ∀ᵐ θ ∂volume.restrict (Icc (0 : ℝ) fullTurn), (b,θ) ∉ futureHit F}

theorem measurableSet_harmonicAvoid {F : CutRecord × ℂ → Sph} (hF : Measurable F) :
    MeasurableSet (harmonicAvoid F) := by
  have he : harmonicAvoid F =
      {b | (volume.restrict (Icc (0 : ℝ) fullTurn)) ((fun θ => (b,θ)) ⁻¹' futureHit F) = 0} := by
    ext b
    exact measure_eq_zero_iff_ae_notMem.symm
  rw [he]
  exact measurableSet_eq_fun (measurable_measure_prodMk_left (measurableSet_futureHit hF))
    measurable_const

/-- At a fixed generated past, a fresh radial word almost surely
avoids angular-almost-every old boundary value. Here the observer
angle and the independent continuation are interchanged by Fubini
on the Borel compact-hit tests. -/
theorem ae_harmonicAvoid_one {F : CutRecord × ℂ → Sph} (hF : Measurable F)
    {a : PlaneRay} {ρ s q μ : ℝ} (hg : a.generated)
    (hread : ∀ z ∈ closure D, F (a.record ρ s,z) = a.inv s (pt z))
    (hn : a.η s ≠ 0) (hq : flowing q) (hρ : -2 < ρ) {x : ℝ}
    (hx : x ∈ Icc 0 (2*π)) :
    ∀ᵐ r ∂OneRadial q ρ μ (a.w s) x, (a.record ρ s,r.W) ∈ harmonicAvoid F := by
  have hf : Extended (a.inv s) disc (a.domain s) := (N24_5Ray.atTip_of_generated hg s).1.1
  have h0 : pt 0 ∉ a.domain s := fun h =>
    (connectedComponentIn_subset _ _ h) (mem_image_of_mem pt (mem_insert _ _))
  have htip : pt (a.η s) ∉ a.domain s := fun h =>
    (connectedComponentIn_subset _ _ h) (mem_image_of_mem pt (mem_insert_of_mem _ ⟨s,mem_Iic.2 le_rfl,rfl⟩))
  have hne : pt 0 ≠ pt (a.η s) := fun h => hn (OnePoint.coe_injective h).symm
  have hav := ae_boundary_finite_access hf h0 htip hne (a.w s)
  let ν := volume.restrict (Icc (0 : ℝ) fullTurn)
  let L := OneRadial q ρ μ (a.w s) x
  letI : IsProbabilityMeasure L := N20_1G.prob hρ hx
  have hcond : ∀ᵐ θ ∂ν, ∀ᵐ r ∂L, ((a.record ρ s,r.W),θ) ∉ futureHit F := by
    filter_upwards [hav] with θ hθ
    have hp := SectorSeparation.bdry_notMem hf θ
    have hp0 : a.inv s (cpt (a.w s)) ≠ a.inv s (cpt θ) := Ne.symm hθ.2
    filter_upwards [ae_chart_avoids_finite_access hf hp hθ.1 hq hρ hx hp0,
      N20_1G.good (μ := μ) (w := a.w s) hq.1 hρ hx] with r hr hgood
    intro h
    obtain ⟨t,ht⟩ := (futureHit_iff hg hread hgood.2.2.1 hgood.2.1 hgood.1 θ).1 h
    exact hr t ht
  have hp : MeasurableSet {b : ℝ × Radial | ((a.record ρ s,b.2.W),b.1) ∉ futureHit F} :=
    ((measurable_const.prodMk (N20_1R.measurable_W.comp measurable_snd)).prodMk measurable_fst)
      (measurableSet_futureHit hF).compl
  exact (Measure.ae_ae_comm hp).1 hcond

/-- Exact reciprocal driver-law equality transfers the same Borel
angular avoidance event to the literal restart word. -/
theorem ae_harmonicAvoid_recip {F : CutRecord × ℂ → Sph} (hF : Measurable F)
    {a : PlaneRay} {ρ s q μ : ℝ} (hg : a.generated)
    (hread : ∀ z ∈ closure D, F (a.record ρ s,z) = a.inv s (pt z))
    (hn : a.η s ≠ 0) (hq : flowing q) (hρ : -2 < ρ)
    (hx : a.v s+2*π-a.w s ∈ Icc 0 (2*π)) :
    ∀ᵐ r ∂radial q μ (a.initial ρ s), (a.record ρ s,r.W) ∈ harmonicAvoid F := by
  let A : Set Angle := (fun W => (a.record ρ s,W)) ⁻¹' harmonicAvoid F
  have hAm : MeasurableSet A := measurable_prodMk_left (measurableSet_harmonicAvoid hF)
  have h1 : ∀ᵐ W ∂(OneRadial q ρ μ (a.w s) (a.v s+2*π-a.w s)).map Radial.W, W ∈ A :=
    (ae_map_iff N20_1R.measurable_W.aemeasurable hAm).2 (ae_harmonicAvoid_one hF hg hread hn hq hρ hx)
  rw [← N20_1R.REC q ρ μ (a.w s) (a.v s) hρ hx] at h1
  exact ae_of_ae_map N20_1R.measurable_W.aemeasurable h1

/-- A Borel conditional property may be checked on almost every
actual observed sample, without requiring measurability of the given
kernel at exceptional records. -/
theorem ae_of_given_on_samples {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P]
    {R : Ω → X} {Yobs : Ω → Y} {K : X → Measure Y} (hG : Given P R Yobs K)
    {E : Set (X × Y)} (hE : MeasurableSet E)
    (h : ∀ᵐ a ∂P, ∀ᵐ r ∂K (R a), (R a,r) ∈ E) :
    ∀ᵐ a ∂P, (R a,Yobs a) ∈ E := by
  obtain ⟨κ,hκ,hκK,hlaw⟩ := N1_1.map_pair_eq_compProd hG
  have hsec : ∀ᵐ a ∂P, (κ (R a)) ((fun r => (R a,r)) ⁻¹' Eᶜ) = 0 := by
    have hκrec := ae_of_ae_map hG.1 hκK
    filter_upwards [hκrec,h] with a ha he
    rw [ha]
    apply measure_eq_zero_iff_ae_notMem.2
    exact he.mono fun r hr hh => hh hr
  have hm : MeasurableSet {b : X | (κ b) ((fun r => (b,r)) ⁻¹' Eᶜ) = 0} :=
    measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left hE.compl) measurable_const
  have hmap := (ae_map_iff hG.1 hm).2 hsec
  have hKae : ∀ᵐ b ∂P.map R, ∀ᵐ r ∂K b, (b,r) ∈ E := by
    filter_upwards [hmap,hκK] with b hb he
    rw [← he]
    have hh := measure_eq_zero_iff_ae_notMem.1 hb
    exact hh.mono fun r hr => not_not.1 hr
  exact N1_1.ae_of_given hG hE hKae

/-- The whole-plane conditional restart law transfers the angular
avoidance to the actual inward path at a deterministic capacity.
The argument uses a measurable kernel version only on the law of the
literal past record. -/
theorem ae_plane_harmonicAvoid {q ρ μ : ℝ} (hq : flowing q) (hρ : -2 < ρ)
    {P : Measure PlaneRay} (hP : PlaneLaw q ρ μ P)
    (hn : ∀ᵐ a ∂P, ∀ t : ℝ, a.η t ≠ 0) (s : ℝ) :
    ∀ᵐ a ∂P, ∀ᵐ θ ∂volume.restrict (Icc (0 : ℝ) fullTurn),
      ∀ t : ℝ≥0, pt (a.η (s+t)) ≠ a.inv s (cpt θ) := by
  letI := hP.1
  obtain ⟨F,hF,hread⟩ := exists_record_chart s
  let E : Set (CutRecord × Radial) := (fun b => (b.1,b.2.W)) ⁻¹' harmonicAvoid F
  have hE : MeasurableSet E := (measurable_fst.prodMk (N20_1R.measurable_W.comp measurable_snd))
    (measurableSet_harmonicAvoid hF)
  let R : PlaneRay → CutRecord := fun a => a.record ρ s
  let K : CutRecord → Measure Radial := fun b => radial q (-μ) b.2.2
  have hG : Given P R (fun a => a.inward s) K := (hP.2.2 s).2.2
  have hcond : ∀ᵐ a ∂P, ∀ᵐ r ∂K (R a), (R a,r) ∈ E := by
    filter_upwards [hP.2.1,hn] with a hg hna
    have hX := ((hg.1 s).2.2.2 s le_rfl).1
    have hx : a.v s+2*π-a.w s ∈ Icc 0 (2*π) := by
      unfold PlaneRay.v
      unfold fullTurn at hX
      constructor <;> linarith [hX.1,hX.2]
    exact ae_harmonicAvoid_recip hF hg.1 (hread a hg.1 ρ) (hna s) hq hρ hx
  have hactual := ae_of_given_on_samples hG hE hcond
  filter_upwards [hactual,hP.2.1] with a ha hg
  obtain ⟨hc,hv,hl⟩ := N29_1.inward_good_at hg.1 s
  have hA : (a.record ρ s,(a.inward s).W) ∈ harmonicAvoid F := ha
  filter_upwards [hA] with θ hθ
  intro t ht
  have hstep := ((hg.1 (s+(t : ℝ))).2.2.2 s
    (by linarith [t.2])).2.2.2 t le_rfl
  exact hθ ((futureHit_iff hg.1 (hread a hg.1 ρ) hc hv hl θ).2 ⟨t,hstep.2.1.trans ht⟩)

end IGBlueprint.Lib.N23_1
