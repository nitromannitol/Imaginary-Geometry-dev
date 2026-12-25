import MoT.S09FB
import MoT.S08S1
import MoT.S04L5

/-!
# Pieces 9f1 and 9f, part C: the lists are Borel functions of field and ray (piece 9f1)

* `exists_reading`: a Borel function `Φ` of field and ray which is, for almost every ray and EVERY field, the chain of the components (8.S1 and 9h).
* `Fit`: ray and field are good and all components have a radius with half the area. Then the list `𝓛_ε` is a Borel function of the chain
  (`Fit.list`), for all additive constants (`Fit.shift`).
* `fit_inward`, `fit_cone`: this holds almost surely for the common experiment (given the ray, by freezing) and for the cone (by Fubini).
* `gap_reads`: piece 9f1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09F

open Anc Anc6 Anc7 Anc8 Sk09 S08K4 S09D2

variable {γ w : ℝ} {a : PlaneRay}

/-! ## The inward curve is measurable -/

section Curves

attribute [local instance] Lib.CurveBorel.sphMetric Lib.CurveBorel.sph_secondCountable Lib.CurveMeas.sph_borel
attribute [-instance] IGBlueprint.curveTopology

theorem measurable_turn : Measurable fun A : Curve => (A.map invert).rev :=
  Lib.N17_2Rev.continuous_rev.measurable.comp (Lib.N17_2Chart.continuous_mapCurve Lib.SphereTopology.continuous_invert).measurable

theorem measurable_rev' : Measurable Curve.rev := Lib.N17_2Rev.continuous_rev.measurable

theorem measurable_inv' : Measurable fun A : Curve => A.map invert :=
  (Lib.N17_2Chart.continuous_mapCurve Lib.SphereTopology.continuous_invert).measurable

end Curves

theorem consts (hγ : γ ∈ Ioo 0 2) : 0 < γ ^ 2 ∧ γ ^ 2 < 4 := ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩

theorem prob_ray (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) : IsProbabilityMeasure (wpLaw (γ ^ 2) (w - 2) 0) :=
  (Lib.N73_1Fin.wp_law (ρ := w - 2) 0 (consts hγ).1 (by linarith)).1

theorem law_inward (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) : HasLawOn (wpLaw (γ ^ 2) (w - 2) 0) inwardCurve (zipperOrientedLaw γ w) := by
  have hpath : AEMeasurable PlaneRay.path (wpLaw (γ ^ 2) (w - 2) 0) :=
    Lib.N73_1Fin.aemeasurable_path ((Lib.N73_1Fin.wp_good (ρ := w - 2) 0 (consts hγ) (by linarith)).mono fun _ h => h.1)
  refine ⟨measurable_turn.comp_aemeasurable hpath, ?_⟩
  unfold zipperOrientedLaw thinInwardLaw wpTrace
  rw [Measure.map_map measurable_rev' measurable_inv', AEMeasurable.map_map_of_aemeasurable (measurable_rev'.comp measurable_inv').aemeasurable hpath]
  rfl

/-! ## The chain of the components is a Borel function of field and ray -/

/-- `Φ` reads the chain of the components of the ray `a`, for every field. -/
def Reads (γ : ℝ) (Φ : PlaneField × PlaneRay → Chain (Bead γ)) (a : PlaneRay) : Prop :=
  ∀ (h : PlaneField) (R : RawChain (Bead γ)), Lists SlitGap.before (fun g : SlitGap a => Bead.of γ (gapField γ h g)) R → Φ (h, a) = Chain.mk R

theorem exists_reading (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    ∃ Φ : PlaneField × PlaneRay → Chain (Bead γ), Measurable Φ ∧ ∀ᵐ a ∂wpLaw (γ ^ 2) (w - 2) 0, Reads γ Φ a := by
  obtain ⟨k0, k4⟩ := consts hγ
  have hJ := law_inward hγ hw
  obtain ⟨E, -, -, -, h1, h2⟩ := S08S1.exists_measurable_list γ (S08S1.ae_onceDense_oriented hγ hw)
  refine ⟨_, (measurable_plainBeads γ).comp (h1.comp (measurable_fst.prodMk (hJ.1.measurable_mk.comp measurable_snd))), ?_⟩
  filter_upwards [ray_ae k0 k4 hw hw', ae_of_ae_map hJ.1 (hJ.2 ▸ h2), hJ.1.ae_eq_mk] with a A hE hJa h R hR
  obtain ⟨τ, c⟩ := A.clock
  obtain ⟨S, hS, hC⟩ := exists_chain A fun g => Bead.of γ (gapField γ h g)
  rw [← hC.2 R hR, ← S09H.thin_chain A.geom c A.once γ h _ hC, (S13C0.coneCut_chain (γ := γ) (h, fun _ => inwardCurve a) A.once).2 _ (hE h)]
  simp only [Function.comp_apply, ← hJa]

/-! ## Good samples -/

/-- Ray and field are good, and all components have a radius with half the area. -/
structure Fit (γ : ℝ) (a : PlaneRay) (h : PlaneField) : Prop where
  ray : Ray a
  amb : Amb γ h
  has : ∀ g : SlitGap a, Has γ (gapField γ h g)

/-- The same for all additive constants. -/
theorem Fit.shift (hγ : γ ∈ Ioo 0 2) {h : PlaneField} (H : Fit γ a h) (t : ℝ) : Fit γ a (shift h t) := by
  refine ⟨H.ray, H.amb.shift hγ t, fun g => ?_⟩
  have h1 := field_exists (γ := γ) H.ray h g
  exact has_congr (bead_same H.ray (field_shift h1 t) (field_exists H.ray _ g)) (has_shift hγ (field_ok hγ H.ray H.amb h1).1.good (H.has g) t)

theorem Fit.ok (hγ : γ ∈ Ioo 0 2) {h : PlaneField} (H : Fit γ a h) (g : SlitGap a) : BeadOk γ (gapField γ h g) :=
  (field_ok hγ H.ray H.amb (field_exists H.ray h g)).1

/-- **The list `𝓛_ε` is a Borel function of the chain.** -/
theorem Fit.list (hγ : γ ∈ Ioo 0 2) {h : PlaneField} (H : Fit γ a h) {Φ : PlaneField × PlaneRay → Chain (Bead γ)} (hΦ : Reads γ Φ a) (ε : ℝ) :
    slitBig γ ε a h = lst γ ε (Φ (h, a)) := by
  obtain ⟨R, hR, -⟩ := exists_chain H.ray fun g => Bead.of γ (gapField γ h g)
  rw [hΦ h R hR]
  exact list_eq (ord_gap a) id Function.injective_id (fun g => rule_of_good hγ (H.ok hγ g).good) H.has (fun g _ => ⟨g, rfl⟩) hR

/-- The last clause of `Fit`, read from the chain. -/
theorem has_iff (A : Ray a) {Φ : PlaneField × PlaneRay → Chain (Bead γ)} (hΦ : Reads γ Φ a) (h : PlaneField) :
    chainAll (BHas γ) (Φ (h, a)) ↔ ∀ g : SlitGap a, Has γ (gapField γ h g) := by
  obtain ⟨R, hR, -⟩ := exists_chain A fun g => Bead.of γ (gapField γ h g)
  rw [hΦ h R hR, chainAll_mk]
  obtain ⟨e, h1, -⟩ := hR
  refine ⟨fun H g => ?_, fun H i => ?_⟩
  · have h3 := H (e.symm g)
    rw [show Ent.obj (e.symm g) = _ from h1 (e.symm g), e.apply_symm_apply] at h3
    exact h3
  · rw [show Ent.obj i = _ from h1 i]
    exact H (e i)

theorem measurableSet_all {Φ : PlaneField × PlaneRay → Chain (Bead γ)} (hΦ : Measurable Φ) : MeasurableSet {p | chainAll (BHas γ) (Φ p)} :=
  hΦ (measurableSet_chainAll (measurableSet_bHas γ))

/-! ## The two experiments -/

theorem mean_cont (γ w : ℝ) : ContinuousOn (planeMean γ w) (points deletedPlane) :=
  continuousOn_const.mul fun _ hz => (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 (mem_del.1 hz))).continuousWithinAt

theorem mean_loc (γ w : ℝ) : LocallyIntegrableOn (planeMean γ w) (points (⊤ : Window)) :=
  (QuantumZipper.K3.locallyIntegrable_log_norm.smul (-(Q γ - w / (2 * γ)))).locallyIntegrableOn _

/-- A free field plus the mean is of the class on the punctured plane. -/
theorem loc_free_mean (γ w : ℝ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} (hm : AEMeasurable h P)
    (F : S03F1.IsFree ⊤ S03F1.kerC P fun ω => h ω - regular ⊤ (planeMean γ w)) : LocGFF deletedPlane ((P.map h).map (restrictField deletedPlane)) := by
  have hP := F.prob
  have m1 : AEMeasurable (fun ω => restrictField deletedPlane (h ω - regular ⊤ (planeMean γ w))) P := meas_rest.comp_aemeasurable F.meas
  have L := S03S2.loc_rest (V := deletedPlane) le_top (S03S2.loc_free S03F1.Flat.plane F)
  rw [AEMeasurable.map_map_of_aemeasurable meas_rest.aemeasurable F.meas] at L
  have L2 := ((S03S2.closed (V := deletedPlane) (μ := 0) 1).1 Ω _ P _ (fun _ => planeMean γ w) inferInstance m1 fun _ => measurable_const).1 (fun _ => mean_cont γ w) L
  rw [AEMeasurable.map_map_of_aemeasurable meas_rest.aemeasurable hm]
  convert L2 using 2
  funext ω
  show restrictField deletedPlane (h ω) = _
  rw [← S03S2.rest_reg (V := deletedPlane) le_top (mean_loc γ w), ← S03S2.rest_add le_top, sub_add_cancel]

theorem loc_cone (γ w : ℝ) : LocGFF deletedPlane ((coneField γ w).map (restrictField deletedPlane)) := by
  rw [← S04L5.off_eq]; exact (S03S2.marked_cone γ w).1

/-- **The common experiment is good.** -/
theorem fit_inward (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {a : Ω → PlaneRay} {h : Ω → PlaneField} (E : InwardPair γ w P a h) : ∀ᵐ ω ∂P, Fit γ (a ω) (h ω) := by
  have hm : AEMeasurable h P := by simpa using E.field.meas
  obtain ⟨Φ, mΦ, hΦ⟩ := exists_reading hγ hw hw'
  have pull : ∀ {p : PlaneRay → Prop}, (∀ᵐ a ∂wpLaw (γ ^ 2) (w - 2) 0, p a) → ∀ᵐ ω ∂P, p (a ω) := fun hp =>
    ae_of_ae_map E.meas.aemeasurable (E.law ▸ hp)
  have hray := pull (ray_ae (consts hγ).1 (consts hγ).2 hw hw')
  have hread := pull hΦ
  have L := loc_free_mean γ w hm (free_of_given E.field (mean_loc γ w))
  have hB : MeasurableSet[(MeasurableSpace.comap a inferInstance).prod inferInstance]
      {q : Ω × PlaneField | chainAll (BHas γ) (Φ (q.2, a q.1))} :=
    ((@measurable_snd Ω PlaneField (MeasurableSpace.comap a inferInstance) _).prodMk
      ((comap_measurable a).comp (@measurable_fst Ω PlaneField (MeasurableSpace.comap a inferInstance) _))) (measurableSet_all mΦ)
  have h1 := S05M6.freeze_ae E.field S03F1.Flat.plane.model.ker (ae_of_all _ fun _ _ => mean_loc γ w) hB (by
    filter_upwards [hray, hread] with ω k1 k2 _ ν hν
    have L' := loc_free_mean γ w (h := fun y : PlaneField => y) aemeasurable_id hν
    rw [Measure.map_id'] at L'
    exact (has_loc hγ k1 L').mono fun y hy => (has_iff k1 k2 y).2 hy)
  filter_upwards [hray, hread, h1, ae_of_ae_map hm (amb_of_loc hγ L)] with ω k1 k2 k3 k4
  exact ⟨k1, k4, (has_iff k1 k2 _).1 (k3 (mem_univ ω))⟩

/-- **The cone with an independent ray is good.** -/
theorem fit_cone (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) : ∀ᵐ p ∂coneRay γ w, Fit γ p.2 p.1 := by
  have := prob_ray hγ hw
  obtain ⟨Φ, mΦ, hΦ⟩ := exists_reading hγ hw hw'
  have up : ∀ {q : PlaneRay → Prop}, (∀ᵐ a ∂wpLaw (γ ^ 2) (w - 2) 0, q a) → ∀ᵐ p ∂coneRay γ w, q p.2 := fun h => by
    unfold coneRay; exact Measure.quasiMeasurePreserving_snd.ae h
  have hray := ray_ae (consts hγ).1 (consts hγ).2 hw hw'
  have h1 : ∀ᵐ p ∂(wpLaw (γ ^ 2) (w - 2) 0).prod (coneField γ w), chainAll (BHas γ) (Φ (p.2, p.1)) := by
    refine (Measure.ae_prod_iff_ae_ae (p := fun p : PlaneRay × PlaneField => chainAll (BHas γ) (Φ (p.2, p.1)))
      (measurable_swap (measurableSet_all mΦ))).2 ?_
    filter_upwards [hray, hΦ] with a k1 k2
    exact (has_loc hγ k1 (loc_cone γ w)).mono fun y hy => (has_iff k1 k2 y).2 hy
  have h2 : ∀ᵐ p ∂coneRay γ w, chainAll (BHas γ) (Φ p) :=
    (Measure.measurePreserving_swap (μ := coneField γ w) (ν := wpLaw (γ ^ 2) (w - 2) 0)).quasiMeasurePreserving.ae h1
  have h3 : ∀ᵐ p ∂coneRay γ w, Amb γ p.1 := by
    unfold coneRay; exact Measure.quasiMeasurePreserving_fst.ae (amb_of_loc hγ (loc_cone γ w))
  filter_upwards [up hray, up hΦ, h2, h3] with p k1 k2 k3 k4
  exact ⟨k1, k4, (has_iff k1 k2 _).1 k3⟩

/-! ## 9f1 -/

theorem reads_of_fit (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {a : Ω → PlaneRay} {h : Ω → PlaneField} (hq : ∀ {p : PlaneRay → Prop}, (∀ᵐ a ∂wpLaw (γ ^ 2) (w - 2) 0, p a) → ∀ᵐ ω ∂P, p (a ω))
    (H : ∀ᵐ ω ∂P, Fit γ (a ω) (h ω)) : GapReads γ P a h := by
  obtain ⟨Φ, mΦ, hΦ⟩ := exists_reading hγ hw hw'
  refine ⟨fun ε _ => ⟨fun p => lst γ ε (Φ (p.2, p.1)), (measurable_lst γ ε).comp (mΦ.comp measurable_swap), ?_⟩, ?_⟩
  · filter_upwards [H, hq hΦ] with ω k1 k2 t using (k1.shift hγ t).list hγ k2 ε
  · filter_upwards [H] with ω k1 g
    exact ⟨field_exists k1.ray _ g, fun f hf => bead_same k1.ray hf (field_exists k1.ray _ g)⟩

/-- **9f1, the lists of the slit plane are Borel** and do not depend on the charts, for the common experiment with any additive constant, and for the
cone. -/
theorem gap_reads {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {a : Ω → PlaneRay} {h : Ω → PlaneField}, InwardPair γ w P a h →
      GapReads γ P a h) ∧
    GapReads γ (coneRay γ w) Prod.snd Prod.fst := by
  have := prob_ray hγ hw
  refine ⟨fun E => reads_of_fit hγ hw hw' (fun hp => ae_of_ae_map E.meas.aemeasurable (E.law ▸ hp)) (fit_inward hγ hw hw' E),
    reads_of_fit hγ hw hw' (fun hp => ?_) (fit_cone hγ hw hw')⟩
  unfold coneRay; exact Measure.quasiMeasurePreserving_snd.ae hp

end MoT.S09F
