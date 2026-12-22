import IGBlueprint.S24Coordinate
import IGBlueprint.Lib.N27_5SitesBase
import IGBlueprint.Lib.N27_1Fields
import IGBlueprint.Lib.N24_3LocalLaw
import IGBlueprint.Lib.N5_3EquivalentInput
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N27_1CorridorPlace
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N21_2FieldSequence

/-!
# The local exit kernels of two interior charts correspond under the chart map
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1 N25_2 N21_2 N21_3 N20_0 InteractingSLE.GFF

attribute [-instance] IGBlueprint.curveTopology

section General

variable {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z]

theorem given_map_right {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (h : Given P F G K) {φ : Y → Z} (hφ : Measurable φ) :
    Given P F (fun ω => φ (G ω)) (fun x => (K x).map φ) := by
  refine ⟨h.1, hφ.comp_aemeasurable h.2.1,
    (Measure.measurable_map φ hφ).comp_aemeasurable h.2.2.1, ?_, fun A B hA hB => ?_⟩
  · filter_upwards [h.2.2.2.1] with x hx
    haveI := hx
    exact (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 inferInstance
  · refine (h.2.2.2.2 A (φ ⁻¹' B) hA (hφ hB)).trans (lintegral_congr fun ω => ?_)
    rw [Measure.map_apply hφ hB]

theorem given_comp_base {P : Measure Ω} {q : Ω → Z} (hq : Measurable q) {F : Z → X} {G : Z → Y}
    (hF : Measurable F) (hG : Measurable G) {K : X → Measure Y} :
    Given (P.map q) F G K ↔ Given P (fun ω => F (q ω)) (fun ω => G (q ω)) K := by
  have hmap : (P.map q).map F = P.map (fun ω => F (q ω)) := Measure.map_map hF hq
  have key : ∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
      AEMeasurable K (P.map (fun ω => F (q ω))) →
      (P.map q) {z | F z ∈ A ∧ G z ∈ B} = P {ω | F (q ω) ∈ A ∧ G (q ω) ∈ B} ∧
      ∫⁻ z in F ⁻¹' A, K (F z) B ∂P.map q =
        ∫⁻ ω in (fun ω => F (q ω)) ⁻¹' A, K (F (q ω)) B ∂P := by
    intro A B hA hB hK
    refine ⟨?_, ?_⟩
    · show (P.map q) (F ⁻¹' A ∩ G ⁻¹' B) = _
      rw [Measure.map_apply hq ((hF hA).inter (hG hB))]; rfl
    · rw [← hmap] at hK
      have h1 : AEMeasurable (fun z => K (F z) B) (P.map q) :=
        (Measure.measurable_coe hB).comp_aemeasurable (hK.comp_measurable hF)
      rw [Measure.restrict_map hq (hF hA), lintegral_map' _ hq.aemeasurable]
      · rfl
      · rw [← Measure.restrict_map hq (hF hA)]
        exact h1.mono_measure Measure.restrict_le_self
  constructor
  · intro h
    have hK : AEMeasurable K (P.map (fun ω => F (q ω))) := hmap ▸ h.2.2.1
    refine ⟨(hF.comp hq).aemeasurable, (hG.comp hq).aemeasurable, hK, hmap ▸ h.2.2.2.1,
      fun A B hA hB => ?_⟩
    obtain ⟨e1, e2⟩ := key A B hA hB hK
    rw [← e1, ← e2]
    exact h.2.2.2.2 A B hA hB
  · intro h
    have hK : AEMeasurable K ((P.map q).map F) := by rw [hmap]; exact h.2.2.1
    refine ⟨hF.aemeasurable, hG.aemeasurable, hK, by rw [hmap]; exact h.2.2.2.1,
      fun A B hA hB => ?_⟩
    obtain ⟨e1, e2⟩ := key A B hA hB h.2.2.1
    rw [e1, e2]
    exact h.2.2.2.2 A B hA hB

/-- Change the observed variable along almost surely inverse maps, and the read variable
almost surely. -/
theorem given_recode {P : Measure Ω} {F : Ω → X} {F' : Ω → Z} {G G' : Ω → Y} {K : X → Measure Y}
    (h : Given P F G K) {e : X → Z} {i : Z → X} (he : Measurable e) (hi : Measurable i)
    (hF' : AEMeasurable F' P) (h1 : ∀ᵐ ω ∂P, F' ω = e (F ω)) (h2 : ∀ᵐ ω ∂P, i (F' ω) = F ω)
    (hG : ∀ᵐ ω ∂P, G' ω = G ω) : Given P F' G' (fun z => K (i z)) := by
  have hmap : (P.map F').map i = P.map F := by
    rw [AEMeasurable.map_map_of_aemeasurable hi.aemeasurable hF']
    exact Measure.map_congr h2
  have hK : AEMeasurable K ((P.map F').map i) := by rw [hmap]; exact h.2.2.1
  refine ⟨hF', h.2.1.congr (hG.mono fun ω hω => hω.symm), hK.comp_measurable hi, ?_,
    fun A B hA hB => ?_⟩
  · have hp := h.2.2.2.1
    rw [← hmap] at hp
    exact ae_of_ae_map hi.aemeasurable hp
  · have hs1 : {ω | F' ω ∈ A ∧ G' ω ∈ B} =ᵐ[P] {ω | F ω ∈ e ⁻¹' A ∧ G ω ∈ B} := by
      filter_upwards [h1, hG] with ω a b
      change (F' ω ∈ A ∧ G' ω ∈ B) = (e (F ω) ∈ A ∧ G ω ∈ B)
      rw [a, b]
    have hs2 : F' ⁻¹' A =ᵐ[P] F ⁻¹' (e ⁻¹' A) := by
      filter_upwards [h1] with ω a
      change (F' ω ∈ A) = (e (F ω) ∈ A)
      rw [a]
    rw [measure_congr hs1, h.2.2.2.2 (e ⁻¹' A) B (he hA) hB, Measure.restrict_congr_set hs2]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [h2] with ω a
    rw [a]

/-- A set carrying the second variable carries almost every conditional law. -/
theorem given_ae_mem {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (h : Given P F G K) (hK : Measurable K) {S : Set Y} (hS : MeasurableSet S)
    (hae : ∀ᵐ ω ∂P, G ω ∈ S) : ∀ᵐ x ∂P.map F, ∀ᵐ y ∂K x, y ∈ S := by
  have h0 : ∫⁻ ω, K (F ω) Sᶜ ∂P = 0 := by
    have := h.2.2.2.2 univ Sᶜ MeasurableSet.univ hS.compl
    rw [preimage_univ, Measure.restrict_univ] at this
    rw [← this]
    exact measure_mono_null (fun ω hω => hω.2) (ae_iff.1 hae)
  have hm : Measurable (fun x => K x Sᶜ) := (Measure.measurable_coe hS.compl).comp hK
  have h1 : ∫⁻ x, K x Sᶜ ∂P.map F = 0 := by rw [lintegral_map' hm.aemeasurable h.1]; exact h0
  filter_upwards [(lintegral_eq_zero_iff hm).1 h1] with x hx
  exact ae_iff.2 hx

end General

theorem pathAt_eq_exitPath {e : PlaneRay} (he : e ∈ PrefixRegular) (B : Window) :
    pathAt B e = e.exitPath B := by
  have h : planeContinuous e = e := if_pos he.1
  unfold pathAt
  rw [h, prefixRead_eq he]
  rfl

theorem prescription_reg {p : Seed} {U B : Window} {m : ℂ → ℝ} {J : Measure (ExitPair U)}
    (hJ : ExitPrescription p m B J) :
    ∀ᵐ x ∂J, x.1 ∈ planeCont ∧ pathAt B x.1 = x.1.exitPath B := by
  filter_upwards [N22_1.exit_continuous hJ, hJ.2.1] with x hc hx
  exact ⟨hc, pathAt_eq_exitPath (N22_1.prefixRegular_of_cont hc hx.2.1.1.1) B⟩

/-- A measurable curve map which is the chart on every curve in the closed source window. -/
theorem exists_curve_chart {c : InteriorChart} (hc : c.good) {B : Window}
    (hB : exitWindow B c.U) :
    ∃ M : Curve → Curve, Measurable M ∧
      ∀ y : Curve, y.trace ⊆ pt '' closure (points B) → M y = y.map (atInfinity c.f) := by
  let K := pt '' closure (points B)
  have hK : IsCompact K := hB.2.2.1.image OnePoint.continuous_coe
  have hcont : ContinuousOn (atInfinity c.f) K := by
    apply (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff).2
    change ContinuousOn (pt ∘ c.f) (closure (points B))
    exact OnePoint.continuous_coe.comp_continuousOn
      ((N24_3.chart_bijections hc).1.1.continuousOn.mono hB.2.2.2)
  have hT : MeasurableSet {y : Curve | y.trace ⊆ K} :=
    (N17_2Chart.isClosed_traceIn hK.isClosed).measurableSet
  refine ⟨{y : Curve | y.trace ⊆ K}.piecewise (fun y => y.map (atInfinity c.f)) id,
    (N17_2Chart.continuousOn_map hK hcont).measurable_piecewise continuousOn_id hT, fun y hy => ?_⟩
  exact piecewise_eq_of_mem _ _ _ hy

/-- The inverse of the change of chart on fields. -/
theorem write_left_inverse {c : InteriorChart} (hc : c.good) (k : ℝ) :
    ∃ i : Fld c.V → Fld c.U, Measurable i ∧ Measurable (c.write k) ∧
      ∀ h : Fld c.U, i (c.write k h) = h := by
  obtain ⟨hf, hg⟩ := N24_3.chart_bijections hc
  have hinv := hc.2.2.2.2.2.1
  have hlift := hc.2.2.2.2.2.2
  let a' : ℂ → ℝ := fun w => -c.a (c.f w)
  have ha' : ContinuousOn a' (points c.U) :=
    (hlift.1.comp hf.1.continuousOn hf.2.mapsTo).neg
  refine ⟨coordField c.U c.f a' (chi k), N27_1.CorridorPlace.measurable_coordField (chi k) hf.1 hf.2.injOn
    hf.2.mapsTo ha', N27_1.CorridorPlace.measurable_coordField (chi k) hg.1 hg.2.injOn hg.2.mapsTo hlift.1,
    fun h => ?_⟩
  have hcomp := N14_1.coordField_comp_on (U := c.U) (V := c.V) (W := c.U) (f := c.g) (g := c.f)
    (j := id) (a := c.a) (b := a') (c := fun _ => 0) (chi k) hg.1 hg.2.injOn hg.2.mapsTo hlift.1
    hf.1 hf.2.injOn hf.2.mapsTo ha' (fun w hw => hinv.1 hw)
    (fun w _ => by simp [a']) h
  unfold InteriorChart.write
  rw [hcomp]
  have h0 : (fun _ : ℂ => -chi k * (0 : ℝ)) = fun _ => 0 := by funext z; simp
  unfold coordField
  rw [h0, N21_2.pullAdd_id_restrict le_rfl]
  exact N21_2.restrictField_self h

/-- The local exit kernels of the two charts correspond: the exit law read from the written
field is the chart image of the exit law read from the source field. -/
theorem chart_exit_kernel {c : InteriorChart} (hc : c.good) {k : ℝ} (hk : flowing k)
    {m : ℂ → ℝ} (hm : properData c.U m) {B As At : Window} (hB : exitWindow B c.U)
    (κs : Kernel (Fld As) PlaneRay) [IsMarkovKernel κs]
    (κt : Kernel (Fld At) PlaneRay) [IsMarkovKernel κt]
    (hs : Given (exitJoint (Seed.flow k 0 0) m B c.U) Prod.snd Prod.fst
      (fun h => κs (restrictDist As h)))
    (ht : Given (exitJoint (Seed.flow k 0 0) (c.imageMean k m) (c.image B) c.V) Prod.snd Prod.fst
      (fun h => κt (restrictDist At h))) :
    ∃ M : Curve → Curve, Measurable M ∧
      (∀ y : Curve, y.trace ⊆ pt '' closure (points B) → M y = y.map (atInfinity c.f)) ∧
      ∀ᵐ h ∂gffLaw c.U m,
        (∀ᵐ e ∂κs (restrictDist As h), (pathAt B e).trace ⊆ pt '' closure (points B)) ∧
        (κt (restrictDist At (c.write k h))).map (pathAt (c.image B))
          = (κs (restrictDist As h)).map (fun e => M (pathAt B e)) := by
  set p := Seed.flow k 0 0 with hpdef
  have hp : p.good := PlaneTurn.flow_good hk
  have h22 : N27_1.H22 := fun p U m hp hU => IGBlueprint.n22_1 p U m hp hU
  have hmV := N24_3.image_properData hc hm k
  have hBi := N24_3.image_exitWindow hc hB
  set J := exitJoint p m B c.U with hJdef
  set L := exitJoint p (c.imageMean k m) (c.image B) c.V with hLdef
  have hJp : ExitPrescription p m B J := N27_1.exitJoint_spec h22 hp hm hB
  have hLp : ExitPrescription p (c.imageMean k m) (c.image B) L :=
    N27_1.exitJoint_spec h22 hp hmV hBi
  have hml : LocallyIntegrableOn m (points c.U) :=
    (N25_2.continuousOn_of_harmonic hm.2.2.2.2).locallyIntegrableOn c.U.isOpen.measurableSet
  have hmlV : LocallyIntegrableOn (c.imageMean k m) (points c.V) :=
    (N25_2.continuousOn_of_harmonic hmV.2.2.2.2).locallyIntegrableOn c.V.isOpen.measurableSet
  have hJf : J.map Prod.snd = gffLaw c.U m := N27_1.exitJoint_field h22 hp hm hB hml
  have hLf : L.map Prod.snd = gffLaw c.V (c.imageMean k m) :=
    N27_1.exitJoint_field h22 hp hmV hBi hmlV
  haveI : IsProbabilityMeasure (gffLaw c.U m) := N25_2.isProbabilityMeasure_gffLaw hm.1.2 hml
  haveI : IsProbabilityMeasure (gffLaw c.V (c.imageMean k m)) :=
    N25_2.isProbabilityMeasure_gffLaw hmV.1.2 hmlV
  haveI : IsProbabilityMeasure J := ⟨by
    have := congrArg (fun μ : Measure (Fld c.U) => μ univ) hJf
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ] at this
    exact this.trans measure_univ⟩
  haveI : IsProbabilityMeasure L := ⟨by
    have := congrArg (fun μ : Measure (Fld c.V) => μ univ) hLf
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ] at this
    exact this.trans measure_univ⟩
  obtain ⟨M, hM, hMc⟩ := exists_curve_chart hc hB
  obtain ⟨i, hi, hw, hiw⟩ := write_left_inverse hc k
  obtain ⟨P, hPm, hae, -, -⟩ := (((IGBlueprint.n24_3 c k m hk hc hm) B hB).1)
  have hfst : P.map Prod.fst = J := hPm.1
  have hsnd : P.map Prod.snd = L := hPm.2
  haveI : IsFiniteMeasure P := ⟨by
    have := congrArg (fun μ : Measure (ExitPair c.U) => μ univ) hfst
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at this
    rw [this]; exact measure_lt_top _ _⟩
  -- the exit paths lie in the closed source window
  have htr : ∀ᵐ x ∂J, (pathAt B x.1).trace ⊆ pt '' closure (points B) := by
    have hex := N24_3.exit_path_compact_trace hJp hB
    filter_upwards [hex, prescription_reg hJp] with x h1 h2
    rw [h2.2]
    exact h1
  have hpm : Measurable (fun x : ExitPair c.U => pathAt B x.1) :=
    (measurable_pathAt B).comp measurable_fst
  have hT : MeasurableSet {e : PlaneRay | (pathAt B e).trace ⊆ pt '' closure (points B)} :=
    (measurable_pathAt B) (N17_2Chart.isClosed_traceIn
      (hB.2.2.1.image OnePoint.continuous_coe).isClosed).measurableSet
  have hκs : Measurable (fun h : Fld c.U => κs (restrictDist As h)) :=
    κs.measurable.comp (measurable_restrictDist As)
  have h1 := given_ae_mem hs hκs hT htr
  rw [hJf] at h1
  -- the conditional law of the image path, from the source side
  have hMp : Measurable (fun e : PlaneRay => M (pathAt B e)) := hM.comp (measurable_pathAt B)
  have G1 := given_map_right hs hMp
  rw [← hfst, given_comp_base measurable_fst (F := Prod.snd)
    (G := fun x : ExitPair c.U => M (pathAt B x.1)) measurable_snd (hMp.comp measurable_fst)] at G1
  have hJP : ∀ᵐ z ∂P, z.1.1 ∈ planeCont ∧ pathAt B z.1.1 = z.1.1.exitPath B := by
    have h := prescription_reg hJp
    rw [← hfst] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hLP : ∀ᵐ z ∂P, z.2.1 ∈ planeCont ∧
      pathAt (c.image B) z.2.1 = z.2.1.exitPath (c.image B) := by
    have h := prescription_reg hLp
    rw [← hsnd] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  have htrP : ∀ᵐ z ∂P, (pathAt B z.1.1).trace ⊆ pt '' closure (points B) := by
    have h := htr
    rw [← hfst] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have G2 := given_recode (F' := fun z : ExitPair c.U × ExitPair c.V => z.2.2)
    (G' := fun z => pathAt (c.image B) z.2.1) G1 hw hi
    (measurable_snd.comp measurable_snd).aemeasurable (hae.mono fun z hz => hz.1)
    (hae.mono fun z hz => by rw [hz.1, hiw]) (by
      filter_upwards [hae, hJP, hLP, htrP] with z hz h1 h2 h3
      rw [h2.2, hz.2, ← h1.2, hMc _ h3])
  rw [← given_comp_base measurable_snd (F := Prod.snd)
    (G := fun x : ExitPair c.V => pathAt (c.image B) x.1) measurable_snd
    ((measurable_pathAt (c.image B)).comp measurable_fst), hsnd] at G2
  have G3 := given_map_right ht (measurable_pathAt (c.image B))
  have he := N5_3.given_kernel_unique G2 G3
  rw [hLf] at he
  have hmap : gffLaw c.V (c.imageMean k m) = (gffLaw c.U m).map (c.write k) := by
    rw [← hLf, ← hsnd, ← hJf, ← hfst,
      Measure.map_map measurable_snd measurable_snd,
      Measure.map_map measurable_snd measurable_fst,
      Measure.map_map hw (measurable_snd.comp measurable_fst)]
    exact Measure.map_congr (hae.mono fun z hz => hz.1)
  rw [hmap] at he
  have h2 := ae_of_ae_map hw.aemeasurable he
  refine ⟨M, hM, hMc, ?_⟩
  filter_upwards [h1, h2] with h a b
  refine ⟨a, ?_⟩
  rw [hiw] at b
  exact b.symm

end IGBlueprint.Lib.N27_5
