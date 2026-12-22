import IGBlueprint.Lib.N29_8NameGround
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N42_1WordField
import InteractingSLE.WangWu.ReverseContactMartFilt2Markov

/-! Node 29.8: the field of a named lens is a Gaussian field on the event that the name is present.
The event is read on the ground ray as a set of rays `S`, and the field as a map `Φ` of the ground
ray and the field of the ground copy.  The conditional field clause, averaged over `S`, gives the
law of the named field. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N29_8

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal

lemma coneHeights_valid (p : Seed) (d : ℝ) : (coneHeights p d).valid := by
  intro y hy
  have hy0 : y ≠ 0 := fun h => hy (by simp [coneHeights, h])
  rcases lt_or_gt_of_ne hy0 with h | h
  · filter_upwards [Iio_mem_nhds h] with z hz
    show (if z < 0 then _ else _) = (if y < 0 then _ else _)
    rw [if_pos (mem_Iio.1 hz), if_pos h]
  · filter_upwards [Ioi_mem_nhds h] with z hz
    show (if z < 0 then _ else _) = (if y < 0 then _ else _)
    rw [if_neg (not_lt.2 (le_of_lt (mem_Ioi.1 hz))), if_neg (not_lt.2 h.le)]

lemma coneHeights_locallyIntegrable (p : Seed) (d : ℝ) :
    LocallyIntegrableOn (coneHeights p d).mean (points hWin) := by
  have hm := N42_1WordField.steps_mean_spec (coneHeights_valid p d)
  exact ContinuousOn.locallyIntegrableOn
    (fun z hz => (hm.1 z hz).1.continuousAt.continuousWithinAt)
    QuantumZipper.isOpen_H.measurableSet

/-- A measurable field with the law of the half-plane field with mean `m` is such a field. -/
lemma gff_of_map_gffLaw {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {Y : Ω → HField} (hY : Measurable Y) {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin))
    (hlaw : Q.map Y = gffLaw hWin m) : GFF Q Y m := by
  have hadm : LQGMetric.ZBAdmissible hWin := LQGMetric.zbAdmissible_of_subset_H subset_rfl
  obtain ⟨-, -, hZ⟩ := (N25_2.gff_iff hm).1 (N25_2.gff_gffLaw hadm hm)
  have hs := N25_2.measurable_sub_fld (W := hWin) (regular hWin m)
  refine (N25_2.gff_iff hm).2 ⟨inferInstance, hY, ?_⟩
  refine InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq hZ (hs.comp hY) ?_
  have e1 : Q.map (fun ω => Y ω - regular hWin m)
      = (Q.map Y).map (fun T => T - regular hWin m) := (Measure.map_map hs hY).symm
  rw [e1, hlaw]
  rfl

/-- The named field is a Gaussian field with the cone mean on the event that the name is present,
when the event and the field are read on the ground ray and its field. -/
theorem gff_of_ground {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    [IsFiniteMeasure P] {θ0 θ1 : ℝ} {G : Ω → Ray} {F : Ω → PlaneField}
    (hf : Conditional P G F (LensFields p θ0 θ1))
    {E : Set Ω} (hne : P E ≠ 0) {Y : Ω → HField} (hY : Measurable Y)
    (S : Set Ray) (hS : MeasurableSet S) (hES : ∀ᵐ x ∂P, x ∈ E ↔ G x ∈ S)
    (Φ : Ray × PlaneField → HField) (hΦ : Measurable Φ)
    (hae : ∀ᵐ x ∂P, x ∈ E → (∃ l : Lens, l.based p θ0 (G x) ∧
      ∀ f, Φ (G x, f) = l.field p θ1 f) ∧ Y x = Φ (G x, F x)) :
    GFF (normalize (P.restrict E)) Y (coneHeights p ((θ1 - θ0)*p.σ)).mean := by
  obtain ⟨K, ⟨hGm, hFm, hKm, hKp, hrect⟩, hLF⟩ := hf
  have hΩ : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hne (by rw [Set.eq_empty_of_isEmpty E, measure_empty])
  obtain ⟨x0⟩ := hΩ
  set m := (coneHeights p ((θ1 - θ0)*p.σ)).mean with hm_def
  have hm : LocallyIntegrableOn m (points hWin) := coneHeights_locallyIntegrable _ _
  have hadm : LQGMetric.ZBAdmissible hWin := LQGMetric.zbAdmissible_of_subset_H subset_rfl
  have hlawP : IsProbabilityMeasure (gffLaw hWin m) := (N25_2.gff_gffLaw hadm hm).1
  set μ := P.map G with hμ
  set K0 := hKm.mk K with hK0
  have hK0m : Measurable K0 := hKm.measurable_mk
  set T : Set Ray := {a | K0 a univ = 1} with hT
  have hTm : MeasurableSet T :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hK0m) (measurableSet_singleton 1)
  classical
  let κ : Kernel Ray PlaneField :=
    ⟨fun a => if a ∈ T then K0 a else Measure.dirac (F x0),
      Measurable.ite hTm hK0m measurable_const⟩
  have hκ : IsMarkovKernel κ := by
    refine ⟨fun a => ?_⟩
    show IsProbabilityMeasure (if a ∈ T then K0 a else Measure.dirac (F x0))
    split_ifs with h
    · exact ⟨h⟩
    · infer_instance
  have hκK : ∀ᵐ x ∂P, κ (G x) = K (G x) := by
    have h1 : ∀ᵐ a ∂μ, κ a = K a := by
      filter_upwards [hKm.ae_eq_mk, hKp] with a ha hp
      have hmem : a ∈ T := by
        show K0 a univ = 1
        rw [hK0, ← ha]
        exact hp.measure_univ
      show (if a ∈ T then K0 a else Measure.dirac (F x0)) = K a
      rw [if_pos hmem, hK0, ← ha]
    exact ae_of_ae_map hGm h1
  have hjoint : P.map (fun x => (G x, F x)) = μ ⊗ₘ κ := by
    refine Measure.ext_prod (fun {s} {t} hs ht => ?_)
    rw [Measure.map_apply_of_aemeasurable (hGm.prodMk hFm) (hs.prod ht),
      Measure.compProd_apply_prod hs ht, hμ, Measure.restrict_map_of_aemeasurable hGm hs,
      lintegral_map' (κ.measurable_coe ht).aemeasurable hGm.restrict]
    show P {ω | G ω ∈ s ∧ F ω ∈ t} = _
    rw [hrect s t hs ht]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hκK] with x hx
    rw [hx]
  have hfield : ∀ B : Set HField, MeasurableSet B → P (E ∩ Y ⁻¹' B) = gffLaw hWin m B * P E := by
    intro B hB
    set C : Set (Ray × PlaneField) := (S ×ˢ univ) ∩ Φ ⁻¹' B with hC
    have hCm : MeasurableSet C := (hS.prod MeasurableSet.univ).inter (hΦ hB)
    have h1 : P (E ∩ Y ⁻¹' B) = P ((fun x => (G x, F x)) ⁻¹' C) := by
      refine measure_congr ?_
      filter_upwards [hES, hae] with x h1 h2
      refine propext ⟨fun hx => ?_, fun hx => ?_⟩
      · have h3 := (h2 hx.1).2
        refine ⟨⟨h1.1 hx.1, mem_univ _⟩, ?_⟩
        show Φ (G x, F x) ∈ B
        rw [← h3]
        exact hx.2
      · have hE : x ∈ E := h1.2 hx.1.1
        refine ⟨hE, ?_⟩
        show Y x ∈ B
        rw [(h2 hE).2]
        exact hx.2
    have h2 : ∀ᵐ a ∂μ, a ∈ S → κ a (Prod.mk a ⁻¹' (Φ ⁻¹' B)) = gffLaw hWin m B := by
      have hmeas : MeasurableSet
          {a | a ∈ S → κ a (Prod.mk a ⁻¹' (Φ ⁻¹' B)) = gffLaw hWin m B} :=
        MeasurableSet.imp hS
          ((Kernel.measurable_kernel_prodMk_left (κ := κ) (hΦ hB))
            (measurableSet_singleton (gffLaw hWin m B)))
      rw [hμ, ae_map_iff hGm hmeas]
      filter_upwards [hES, hae, ae_of_ae_map hGm hLF, hκK] with x h1 h2 h3 h4 hxS
      obtain ⟨l, hl, hΦl⟩ := (h2 (h1.2 hxS)).1
      have h5 := h3.1 l hl
      have h6 : Prod.mk (G x) ⁻¹' (Φ ⁻¹' B) = l.field p θ1 ⁻¹' B := by
        ext f
        show Φ (G x, f) ∈ B ↔ l.field p θ1 f ∈ B
        rw [hΦl f]
      rw [h4, h6, ← Measure.map_apply_of_aemeasurable h5.1 hB, h5.2]
      rfl
    have h3 : (μ ⊗ₘ κ) C = gffLaw hWin m B * μ S := by
      rw [Measure.compProd_apply hCm]
      have h4 : (fun a => κ a (Prod.mk a ⁻¹' C))
          =ᵐ[μ] S.indicator (fun _ => gffLaw hWin m B) := by
        filter_upwards [h2] with a ha
        by_cases haS : a ∈ S
        · rw [indicator_of_mem haS, ← ha haS]
          congr 1
          ext f
          simp [hC, haS]
        · rw [indicator_of_notMem haS]
          have : Prod.mk a ⁻¹' C = ∅ := by
            ext f
            simp [hC, haS]
          rw [this, measure_empty]
      rw [lintegral_congr_ae h4, lintegral_indicator_const hS]
    have h4 : μ S = P E := by
      rw [hμ, Measure.map_apply_of_aemeasurable hGm hS]
      refine measure_congr ?_
      filter_upwards [hES] with x hx
      exact propext hx.symm
    rw [h1, ← Measure.map_apply_of_aemeasurable (hGm.prodMk hFm) hCm, hjoint, h3, h4]
  have hQ : IsProbabilityMeasure (normalize (P.restrict E)) := by
    refine ⟨?_⟩
    rw [normalize, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hne (measure_ne_top P E)
  refine gff_of_map_gffLaw hY hm (Measure.ext fun B hB => ?_)
  rw [Measure.map_apply hY hB, normalize, Measure.smul_apply, Measure.restrict_apply_univ,
    Measure.restrict_apply (hY hB), inter_comm, hfield B hB, smul_eq_mul, mul_comm (gffLaw hWin m B),
    ← mul_assoc, ENNReal.inv_mul_cancel hne (measure_ne_top P E), one_mul]

end IGBlueprint.Lib.N29_8
