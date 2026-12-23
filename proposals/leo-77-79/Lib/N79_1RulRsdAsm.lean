import IGBlueprint.Lib.N79_1RulRsdFib
import IGBlueprint.Lib.N79_1RulGau

/-!
# Node 79.1, `SidesStep`: from the record of the ray to the heights of the mean

`cond_label`: the conditional law of the field given a label `Z` which contains the window and the mean. `sides_of_split`: if `N` is the mean of the field
off the ray `R`, given `R` and `N`, and almost every field has the heights at its ray, then almost every mean has them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N79_1Rul.Rsd

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1Rul.Ray
open IGBlueprint.Lib.N79_1Rul.Gro (ringW ringField ring_meas ringW_sub)

attribute [local instance] LQGMetric.standardBorelSpace_distOn

/-- **The field given a label.** As `Egz.cond_law`, for a label which contains the window and the mean. -/
theorem cond_label {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {U : Window}
    (hU : LQGMetric.ZBAdmissible U) {m : ℂ → ℝ} {h M : Ω → Fld U} {A : Ω → Window} {Z : Ω → X} (hZm : Measurable Z) (hh : AEMeasurable h P)
    (hA : ∀ x, A x ≤ U) (hs : SplitMean (.proper U m) P (readSigma P Z) h A M) :
    ∀ᵐ x ∂P, Harmonic (points (A x)) (hvalue (M x)) ∧ (condDistrib h Z P (Z x)).map (restrictField (A x)) = gffLaw (A x) (hvalue (M x)) := by
  obtain ⟨-, -, -, hG⟩ := N27_3K1.green_of_split (N21_3.readSigma_le P _) hh hs
  have hne : Nonempty (Fld U) := ⟨0⟩
  have hlaw := N22_1.greenGiven_condDistrib_full hU hh hZm (A := fun x => points (A x)) (ae_of_all _ fun x => ⟨(A x).isOpen, hA x⟩) hG
  filter_upwards [hlaw, hs.2.2.2.1] with x h1 h2
  obtain ⟨ν, hν, hZ, hc⟩ := h1
  obtain ⟨g, hg, hgr⟩ := h2
  have hval : ∀ z ∈ points (A x), hvalue (M x) z = g z := fun z hz => N26_2.hvalue_eq (A x).isOpen (hA x) hg hgr hz
  have hharm : Harmonic (points (A x)) (hvalue (M x)) := fun z hz =>
    (InnerProductSpace.harmonicAt_congr_nhds (Filter.eventuallyEq_of_mem ((A x).isOpen.mem_nhds hz) hval)).2 (hg z hz)
  have hrep : Represents (M x) (points (A x)) (hvalue (M x)) := fun φ hφ => by
    refine (hgr φ hφ).trans (integral_congr_ae (ae_of_all _ fun z => ?_))
    show g z * φ z = hvalue (M x) z * φ z
    by_cases hz : z ∈ points (A x)
    · rw [hval z hz]
    · rw [image_eq_zero_of_notMem_tsupport fun ht => hz (hφ ht), mul_zero, mul_zero]
  have hwin : win (points (A x)) = A x := TopologicalSpace.Opens.ext (A x).isOpen.interior_eq
  have hZ' : InteractingSLE.GFF.IsZBGFFExtOn (A x) U id ν := Eq.mp (congrArg (fun D => InteractingSLE.GFF.IsZBGFFExtOn D U id ν) hwin) hZ
  have hfin := N22_1.ambient_restrict_gffLaw (P := ν) (hA x) (InteractingSLE.GFF.zbAdmissible_mono (hA x) hU) hZ' hharm hrep
  refine ⟨hharm, ?_⟩
  rw [hc, Measure.map_map (N2_3R.measurable_restrictField (hA x)) (N25_2.measurable_add_fld _), ← hfin]
  refine congrArg (fun F => ν.map F) ?_
  funext T
  exact N25_2.restrictField_eq (hA x) _

/-- Under the conditional law a function of the field which is read from the label is constant. -/
theorem cond_const {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {C : Type} [MeasurableSpace C] [StandardBorelSpace C]
    [StandardBorelSpace Y] [Nonempty Y] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → X} {h : Ω → Y} (hZ : Measurable Z) (hh : AEMeasurable h P)
    {f : X → C} (hf : Measurable f) {R : Y → C} (hR : Measurable R) (e : ∀ᵐ x ∂P, R (h x) = f (Z x)) :
    ∀ᵐ x ∂P, ∀ᵐ y ∂condDistrib h Z P (Z x), R y = f (Z x) := by
  have h1 : MeasurableSet {q : X × Y | R q.2 = f q.1} := measurableSet_eq_fun (hR.comp measurable_snd) (hf.comp measurable_fst)
  have h2 : ∀ᵐ q ∂(P.map Z) ⊗ₘ condDistrib h Z P, R q.2 = f q.1 := by
    rw [compProd_map_condDistrib hZ.aemeasurable hh]
    exact (ae_map_iff (hZ.aemeasurable.prodMk hh) h1).2 e
  exact ae_of_ae_map hZ.aemeasurable (Measure.ae_ae_of_ae_compProd h2)

variable {p : PairParameters} {I : AnnularCut} {s : Bool}

/-- **The heights of the mean off the ray.** -/
theorem sides_of_split (hp : p.good) (hI : I.marked) {R : Fld I.window → Curve} {N : Fld I.window → Fld I.window} (hRm : AEMeasurable R (I.gaussian p))
    (hNm : AEMeasurable N (I.gaussian p))
    (hs : SplitMean (bg p I) (I.gaussian p) (readSigma (I.gaussian p) fun h => (R h, N h)) (fun h => h) (fun h => off I (R h)) N)
    (hw : ∀ᵐ h ∂I.gaussian p, (R h).trace ⊆ I.strip ∧ Wall p I s (R h) h) : ∀ᵐ h ∂I.gaussian p, Sides p I s (R h) (hvalue (N h)) := by
  have hP : IsProbabilityMeasure (I.gaussian p) := gaussStep p I hp hI
  have hne : Nonempty (Fld I.window) := ⟨0⟩
  have hZ := hRm.prodMk hNm
  set Z := hZ.mk _ with hZd
  have hZm : Measurable Z := hZ.measurable_mk
  have hs' : SplitMean (bg p I) (I.gaussian p) (readSigma (I.gaussian p) Z) (fun h => h) (fun h => off I (R h)) N := by
    rw [hZd, ← N42_1Fin.readSigma_congr hZ.ae_eq_mk]; exact hs
  have hlaw := cond_label (N79_1PosSta.greenian_window hI).2 hZm aemeasurable_id (fun h => off_le I (R h)) hs'
  have hgv := N22_1Fin.given_condDistrib (P := I.gaussian p) hZm.aemeasurable (aemeasurable_id (μ := I.gaussian p))
  have hid : (I.gaussian p).map id = I.gaussian p := Measure.map_id
  -- the ray is known
  have hcst := cond_const (P := I.gaussian p) (h := id) hZm aemeasurable_id measurable_fst hRm.measurable_mk (by
    filter_upwards [hRm.ae_eq_mk, hZ.ae_eq_mk] with h h1 h2
    show hRm.mk R h = (Z h).1
    rw [← h1, hZd, ← h2])
  have hcst' := ae_of_ae_map hZm.aemeasurable (Edg.given_ae hgv (T := fun h => R h = hRm.mk R h) (by rw [hid]; exact hRm.ae_eq_mk))
  have hw' := ae_of_ae_map hZm.aemeasurable (Edg.given_ae hgv (T := fun h => Wall p I s (R h) h) (by rw [hid]; exact hw.mono fun h h1 => h1.2))
  -- the weight
  obtain ⟨W, hW, hW1, hW2⟩ := Gro.exists_weight (Gro.ring_green hI) ((ringW_sub I).trans ball_subset_closedBall)
  have hr := ring_meas p hI
  have h1 : ∫⁻ h, W (ringField p I (id h)) ∂I.gaussian p < ⊤ := by
    show ∫⁻ h, W (ringField p I h) ∂I.gaussian p < ⊤
    rw [← lintegral_map hW hr, Gro.ring_law p hI]
    exact hW1
  filter_upwards [hlaw, hcst, hcst', hw', hw, hZ.ae_eq_mk, ae_of_ae_map hZm.aemeasurable (Gro.given_fin hgv (hW.comp hr) h1)] with h a1 a2 a3 a4 a5 a6 a7
  obtain ⟨b1, b2⟩ := a1
  have hRZ : (Z h).1 = R h := by rw [hZd, ← a6]
  have hκ := a7.1
  refine sides_of_fibre hI a5.1 b1 ?_ hκ b2 ?_
  · exact hW2 _ ((Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 hκ) (by rw [lintegral_map hW hr]; exact a7.2) _ _ (Egz.ringOf_le I _)
      (Egz.ringOf_adm I _) (Egz.rest_harm hI (off_le I _) b1) (Egz.ring_part hI (off_le I _) b1 b2)
  · filter_upwards [a2, a3, a4] with k k1 k2 k3
    rwa [k2, k1, hRZ] at k3

end IGBlueprint.Lib.N79_1Rul.Rsd
