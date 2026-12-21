import IGBlueprint.Lib.N3_2PocketTower
import IGBlueprint.Lib.N4_1CorrA
import InteractingSLE.Spec.Supplement.WalkSideAssembly

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE QuantumZipper LQGMetric
open IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5K IGBlueprint.Lib.N4_5ZQ IGBlueprint.Lib.N4_5ZR
open InteractingSLE.Theorem14.WalkSide

/-- The complete physical point mean is harmonic in the pocket, including
the calibrated winding correction. -/
theorem harmonicOnNhd_pointMean {k : ℝ} {w : Word} {p : Pocket} {c : Curve}
    (hp : p.ofChord c) {m : ℂ→ℝ} (hm : PointMean k w p m) :
    InnerProductSpace.HarmonicOnNhd m (points p.dom) := by
  obtain ⟨u,hu,he⟩ := hm
  have hc := pc_conformal hp
  have hcal : p.calibrated := by obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := hp; exact h
  have ha := N4_1.harmonicOnNhd_lift QuantumZipper.isOpen_H (pocket_facts hp).1 hcal.1
  have hsum : InnerProductSpace.HarmonicOnNhd (fun w=>u w+chi k*p.arg w) QuantumZipper.H :=
    fun z hz=>(hu.1 z hz).add ((ha z hz).const_smul (c:=chi k))
  rw [←coe_pc_dom hp]
  intro z hz
  have hAn := hc.differentiableOn_fwd.analyticAt ((pc p).dom.isOpen.mem_nhds hz)
  have hcomp := N4_1.harmonicAt_comp (hsum _ (hc.fwd_mem hz)) hAn
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 hcomp
  filter_upwards [(pc p).dom.isOpen.mem_nhds hz] with x hx
  have H := he _ (hc.fwd_mem hx)
  change m ((pc p).2.1 ((pc p).1 x)) = _ at H
  rw [hc.inv_fwd hx] at H
  exact H.symm

/-- The same physical point mean describes the harmonic representative
of the actual history-marked Gaussian conditional decomposition at once
on every eligible pocket. -/
theorem actual_marked_pointMean {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready)
    {C : Ω→Curve} {f g : Ω→HField} (hC : Measurable C) (hf : Measurable f)
    (hp : PathOf k w P f C) {𝒦 : MeasurableSpace Ω} (h𝒦 : 𝒦 ≤ mΩ)
    (hC𝒦 : Measurable[𝒦] C) (hg : Measurable[𝒦] g)
    (hG : @IsCondZeroBoundaryGFF Ω mΩ P 𝒦 (fun ω=>(offTr (C ω):Set ℂ)) (fun ω=>f ω-g ω)) :
    ∀ᵐ ω ∂P,∀ m : ℂ→ℝ,InnerProductSpace.HarmonicOnNhd m (offTr (C ω)) →
      (∀ φ : HTest,tsupport φ⊆(offTr (C ω):Set ℂ) → g ω φ=∫ z,m z*φ z) →
      ∀ p : Pocket,p.eligible w (C ω) → PointMean k w p m := by
  letI : MeasurableSpace Ω := mΩ
  letI : IsProbabilityMeasure (paired k w) := isProb_paired hk hw
  obtain ⟨M,hMm,hMp,hmean,hχ⟩ := actual_observable_pocket_kernel hk hw
  have hClaw : P.map C=(paired k w).map Prod.fst := by
    rw [←hp.2,Measure.map_map measurable_fst (hC.prodMk hf)]; rfl
  have hm := ae_of_ae_map hC.aemeasurable (hClaw.symm ▸ hMp)
  have hme : ∀ i : ℚ×ℚ×ℚ,∀ᵐ ω ∂P,∀ p : Pocket,p.eligible w (C ω) →
      tsupport (ratBump i)⊆points p.dom → g ω (ratBump i)=∫ z,M (C ω) z*ratBump i z := by
    intro i
    filter_upwards [actual_chord_mean_under_marks hk hw hC hf hp h𝒦 hC𝒦 hg hG (ratBump i),
      ae_of_ae_map hC.aemeasurable (hClaw.symm ▸ hmean (ratBump i))] with ω h1 h2 p hp hs
    exact h1.trans (h2 p hp hs)
  filter_upwards [hm,ae_all_iff.2 hme] with ω hm he m hmH hmD p hp
  have hsub : points p.dom⊆(offTr (C ω):Set ℂ) := pocket_sub_offTr hp.1
  have hMP := hm.2 p hp
  have heq := eqOn_of_ratBump p.dom.isOpen (hsub.trans sdiff_subset) (hmH.mono hsub)
    (harmonicOnNhd_pointMean hp.1 hMP) (fun i hi=>(hmD _ (hi.trans hsub)).symm.trans (he i p hp hi))
  obtain ⟨u,hu,hmean⟩ := hMP
  refine ⟨u,hu,fun z hz=>?_⟩
  have hzP : localCoord p.chart z∈points p.dom := by rw [←(pocket_facts hp.1).2.2.2.1]; exact mem_image_of_mem _ hz
  exact (heq hzP).trans (hmean z hz)

open LocalSets WholeField
open SupercriticalConformalCovariance.GM24 (smoothDist smoothDist_apply)

/-- The actual marked holder mean, after restoring the background mean,
has the single-line boundary values in every eligible holder pocket. -/
theorem actual_holder_germ_pointMean {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready)
    {C : Ω→Curve} {f : Ω→HField} (hC : Measurable C) (hf : Measurable f)
    (hp : PathOf k w P f C) {u₀ : ℂ→ℝ} (hu₀ : InnerProductSpace.HarmonicOnNhd u₀ QuantumZipper.H)
    (hzero : IsZeroBoundaryGFF upperHalfPlaneOpens (centredField f u₀) P)
    {A : Ω→Set ℂ} (hA : Measurable[mΩ,hittingSigma] A)
    {ℋ : MeasurableSpace Ω} (hℋ : ℋ ≤ mΩ) (hCℋ : Measurable[ℋ] C)
    (hmark : @IsHistoryAvoidanceLocal Ω ℋ mΩ A (centredField f u₀) P)
    (hAc : ∀ᵐ ω ∂P,A ω= (C ω).finiteTrace∩QuantumZipper.H) :
    ∃ g : Ω→HField,Measurable[germSigma A (centredField f u₀)] g ∧
      @IsCondZeroBoundaryGFF Ω mΩ P (germSigma A (centredField f u₀) ⊔ ℋ)
        (fun ω=>QuantumZipper.H\A ω) (fun ω=>centredField f u₀ ω-g ω) ∧
      (∀ᵐ ω ∂P,IsHarmonicDistOn (g ω) (QuantumZipper.H\A ω)) ∧
      (∀ᵐ ω ∂P,∀ v : ℂ→ℝ,InnerProductSpace.HarmonicOnNhd v (QuantumZipper.H\A ω) →
        (∀ φ : HTest,tsupport φ⊆QuantumZipper.H\A ω → g ω φ=∫ z,v z*φ z) →
        ∀ p : Pocket,p.eligible w (C ω) → PointMean k w p (fun z=>v z+u₀ z)) := by
  letI : MeasurableSpace Ω := mΩ
  let H₀ := centredField f u₀
  have he : ∀ᵐ ω ∂P,QuantumZipper.H\A ω=(offTr (C ω):Set ℂ) := by
    filter_upwards [hAc] with ω hω
    rw [hω,coe_offTr]
    ext z; simp only [mem_diff,mem_inter_iff]; tauto
  have hAc' : ∀ᵐ ω ∂P,A ω⊆QuantumZipper.H ∧ IsOpen (QuantumZipper.H\A ω) := by
    filter_upwards [hAc,he] with ω h1 h2
    exact ⟨by rw [h1]; exact inter_subset_right, by rw [h2]; exact (offTr (C ω)).isOpen⟩
  obtain ⟨g,hgm,hgH,hgG⟩ := Sec7.Lemma72C.exists_germLaw_of_isHistoryAvoidanceLocal hzero hA hℋ hmark hAc'
  let 𝒦 := germSigma A H₀ ⊔ ℋ
  letI : MeasurableSpace Ω := mΩ
  have h𝒦 : 𝒦 ≤ mΩ := sup_le (germSigma_le hA hzero.measurable) hℋ
  let g' : Ω→HField := fun ω=>g ω+smoothDist upperHalfPlaneOpens u₀
  have hg'm : Measurable[𝒦] g' := (measurable_add_dist _).comp (hgm.mono le_sup_left le_rfl)
  have hg'G : IsCondZeroBoundaryGFF P 𝒦 (fun ω=>(offTr (C ω):Set ℂ)) (fun ω=>f ω-g' ω) := by
    intro φ
    have H := hgG φ
    have hEq : (fun ω=>centredField f u₀ ω-g ω)=(fun ω=>f ω-g' ω) := by
      funext ω; dsimp [centredField,g']; abel
    rw [hEq] at H
    filter_upwards [H,he] with ω h1 h2
    simpa only [h2] using h1
  have hPt := actual_marked_pointMean hk hw hC hf hp h𝒦 (hCℋ.mono le_sup_right le_rfl) hg'm hg'G
  refine ⟨g,hgm,hgG,hgH,?_⟩
  filter_upwards [hPt,he] with ω hP hE v hv hrep
  have hv' : InnerProductSpace.HarmonicOnNhd (fun z=>v z+u₀ z) (offTr (C ω)) := by
    rw [←hE]
    exact fun z hz=>(hv z hz).add (hu₀ z hz.1)
  refine hP _ hv' (fun φ hφ=>?_)
  rw [←hE] at hφ
  have hc : ContinuousOn u₀ (upperHalfPlaneOpens:Set ℂ) := fun z hz=>(hu₀ z hz).1.continuousAt.continuousWithinAt
  have hir (a : ℂ→ℝ) (ha : ContinuousOn a (tsupport φ)) :
      Integrable (fun z=>a z*φ z) := by
    have hi : IntegrableOn (fun z=>a z*φ z) (tsupport φ) :=
      (ha.mul φ.continuous.continuousOn).integrableOn_compact φ.hasCompactSupport
    apply (integrableOn_iff_integrable_of_support_subset ?_).1 hi
    exact fun z hz=>by by_contra hn; exact hz (by change a z*φ z=0; rw [image_eq_zero_of_notMem_tsupport hn,mul_zero])
  change (g ω+smoothDist upperHalfPlaneOpens u₀) φ=_
  rw [add_apply,hrep _ hφ, smoothDist_apply hc]
  simp only [add_mul]
  rw [integral_add (hir v (hv.continuousOn.mono hφ))
    (hir u₀ (hc.mono φ.tsupport_subset))]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun z=>mul_comm _ _

end IGBlueprint.Lib.N3_2
