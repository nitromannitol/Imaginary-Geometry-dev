import MoT.S03S2G

/-!
# 3.S2, part H: fields with a marked point at `0`: the lateral field on `ℂ`, cones, spheres

`marked_latC`: the lateral field is the pinned field, which is a GFF through `0`, minus its radial part. `marked_prod`: an independent
radial addition keeps the class.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03S2
open MoT.Anc

/-- What `MarkedGFF ![0]` says at the mark. -/
def Near (μ : Measure PlaneField) : Prop :=
  ∃ r > 0, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fld (ballW 0 r)) (u : Ω → ℂ → ℝ),
    GFF P Z (fun _ => 0) ∧ (∀ ω, ContinuousOn (u ω) (Metric.ball 0 r \ range ![0])) ∧
    (∀ ω, LocallyIntegrableOn (u ω) (Metric.ball 0 r)) ∧
    AEMeasurable (fun ω => Z ω + regular (ballW 0 r) (u ω)) P ∧
    μ.map (restrictField (ballW 0 r)) ≪ P.map fun ω => Z ω + regular (ballW 0 r) (u ω)

theorem marked_iff {μ : Measure PlaneField} :
    MarkedGFF ![0] μ ↔ LocGFF (offMarks ![0]) (μ.map (restrictField (offMarks ![0]))) ∧ Near μ :=
  ⟨fun h => ⟨h.1, h.2 0⟩, fun h => ⟨h.1, fun i => by fin_cases i; exact h.2⟩⟩

theorem range_zero : range (![0] : Fin 1 → ℂ) = {0} := by simp

theorem points_off : points (offMarks (![0] : Fin 1 → ℂ)) = {0}ᶜ := by
  have : IsOpen ((range (![0] : Fin 1 → ℂ))ᶜ) := by rw [range_zero]; exact isOpen_compl_singleton
  exact this.interior_eq.trans (by rw [range_zero])

theorem ball_off {r : ℝ} : Metric.ball (0 : ℂ) r \ range ![0] ⊆ {0}ᶜ := by
  rw [range_zero]; exact fun z hz => hz.2

theorem loc_rest {U V : Window} (h : V ≤ U) {μ : Measure (Fld U)} (H : LocGFF U μ) : LocGFF V (μ.map (restrictField V)) := by
  have := locGFF_chg 1 (conf_incl h) H
  rwa [show chg 1 V id = restrictField (U := U) V from funext fun k => chg_incl 1 h k] at this

theorem meas_sum {S : Type} [MeasurableSpace S] {h : S → PlaneField} (mh : Measurable h) {u : S → ℂ → ℝ}
    (mu : Measurable fun p : S × ℂ => u p.1 p.2) (lu : ∀ s, LocallyIntegrable (u s)) :
    Measurable fun s => h s + regular ⊤ (u s) :=
  meas_add mh (meas_reg mu fun s => (lu s).locallyIntegrableOn _)

/-- Off the mark. -/
theorem off_add {S : Type} [MeasurableSpace S] {P : Measure S} [SFinite P] {h : S → PlaneField} (mh : Measurable h) {u : S → ℂ → ℝ}
    (mu : Measurable fun p : S × ℂ => u p.1 p.2) (lu : ∀ s, LocallyIntegrable (u s)) (cu : ∀ s, ContinuousOn (u s) {0}ᶜ)
    (H : LocGFF (offMarks ![0]) ((P.map h).map (restrictField (offMarks ![0])))) :
    LocGFF (offMarks ![0]) ((P.map fun s => h s + regular ⊤ (u s)).map (restrictField (offMarks ![0]))) := by
  have hle : offMarks (![0] : Fin 1 → ℂ) ≤ ⊤ := le_top
  have hr := Lib.N2_3R.measurable_restrictField hle
  rw [Measure.map_map hr mh] at H
  rw [Measure.map_map hr (meas_sum mh mu lu)]
  have h1 := locGFF_add (hr.comp mh).aemeasurable (fun z => mu.comp (measurable_id.prodMk measurable_const))
    (Eventually.of_forall fun s => by rw [points_off]; exact cu s) H
  convert h1 using 2
  funext s
  show restrictField _ (h s + regular ⊤ (u s)) = _
  rw [rest_add hle, rest_reg hle ((lu s).locallyIntegrableOn _)]
  rfl

/-! ## The lateral field on the plane -/

theorem lat_plane : ∃ R : PlaneField → C(ℝ, ℝ), Measurable R ∧ (∀ k, LocallyIntegrable fun z : ℂ => R k (Real.log ‖z‖)) ∧
    gaussField ⊤ latC = (gaussField ⊤ (S03F1.pinKer S03F1.kerC S03F1.circ)).map
      fun k => k + regular ⊤ fun z => -(R k (Real.log ‖z‖)) := by
  obtain ⟨R, mR, h⟩ := S03F3.radial_plane
  obtain ⟨⟨h1, h2⟩, -⟩ := h (free_pinned .plane S03F1.circ_pin.1).1
  have : IsProbabilityMeasure (S03F3.radLaw 1) := (S03F3.radLaw_spec zero_le_one).1
  have h3 := congrArg (Measure.map Prod.snd) h2
  have h4 := congrArg (Measure.map Prod.fst) h2
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable h1, Measure.map_snd_prod, measure_univ, one_smul] at h3
  rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h1, Measure.map_fst_prod, measure_univ, one_smul] at h4
  have h5 := S03F3.radFld_loc.2 zero_le_one
  rw [← h4] at h5
  obtain ⟨G, hG, mG, hG0⟩ := ae_iff_exists_measurableSet_conull (ae_of_ae_map mR.aemeasurable h5)
  refine ⟨fun k => if k ∈ G then R k else 0, Measurable.ite mG mR measurable_const, fun k => ?_, ?_⟩
  · by_cases hk : k ∈ G
    · simp only [hk, ↓reduceIte]; exact hG k hk
    · simp only [hk, ↓reduceIte]; exact locallyIntegrable_zero
  · rw [← h3]
    refine Measure.map_congr ?_
    filter_upwards [hG0] with k hk
    simp only [hk, ↓reduceIte]
    rw [reg_neg ((hG k hk).locallyIntegrableOn _)]
    exact sub_eq_add_neg _ _

theorem marked_latC : MarkedGFF ![0] (gaussField ⊤ latC) := by
  obtain ⟨R, mR, lR, h⟩ := lat_plane
  have hf := (free_pinned .plane S03F1.circ_pin.1).2
  have mu : Measurable fun p : PlaneField × ℂ => -(R p.1 (Real.log ‖p.2‖)) :=
    ((continuous_eval : Continuous fun p : C(ℝ, ℝ) × ℝ => p.1 p.2).measurable.comp
      ((mR.comp measurable_fst).prodMk (Real.measurable_log.comp (measurable_norm.comp measurable_snd)))).neg
  have lu : ∀ k, LocallyIntegrable fun z : ℂ => -(R k (Real.log ‖z‖)) := fun k => (lR k).neg
  have cu : ∀ k, ContinuousOn (fun z : ℂ => -(R k (Real.log ‖z‖))) {0}ᶜ := fun k => (log_cont (R k)).neg
  rw [h, marked_iff]
  refine ⟨off_add (h := fun k => k) measurable_id mu lu cu ?_, ?_⟩
  · rw [show (fun k : PlaneField => k) = id from rfl, Measure.map_id]
    exact loc_rest le_top (loc_pinned .plane S03F1.circ_pin.1)
  · have hle : ballW 0 1 ≤ ⊤ := le_top
    have hs : ∃ (Z : PlaneField → Fld (ballW 0 1)) (u : PlaneField → ℂ → ℝ),
        LQGMetric.IsZeroBoundaryGFF (ballW 0 1) Z (gaussField ⊤ (S03F1.pinKer S03F1.kerC S03F1.circ)) ∧
        (∀ k, ∃ g, ∃ c : ℝ, ((S03F2.Cell.disk 0 1).Harm g ∨ g = fun _ => 0) ∧ u k = fun z => g z + c) ∧
        ∀ᵐ k ∂gaussField ⊤ (S03F1.pinKer S03F1.kerC S03F1.circ),
          restrictField (ballW 0 1) k = Z k + regular (ballW 0 1) (u k) := split_cell .plane hf (.disk 0 1) hle hle
    obtain ⟨Z, u, h1, h2, h3⟩ := hs
    have hr := Lib.N2_3R.measurable_restrictField hle
    have ms := meas_sum (h := fun k => k) measurable_id mu lu
    have c1 : ∀ k, ContinuousOn (u k) (Metric.ball 0 1) := fun k => by
      obtain ⟨g, c, hg, he⟩ := h2 k
      rw [he]
      refine ContinuousOn.add ?_ continuousOn_const
      rcases hg with hg | rfl
      · exact fun w hw => (hg w hw).1.continuousAt.continuousWithinAt
      · exact continuousOn_const
    have l1 : ∀ k, LocallyIntegrableOn (u k) (points (ballW 0 1)) := fun k => loc_cont (c1 k)
    have l2 : ∀ k, LocallyIntegrableOn (fun z : ℂ => -(R k (Real.log ‖z‖))) (points (ballW 0 1)) :=
      fun k => (lu k).locallyIntegrableOn _
    have he : (fun k => restrictField (ballW 0 1) (k + regular ⊤ fun z => -(R k (Real.log ‖z‖))))
        =ᵐ[gaussField ⊤ (S03F1.pinKer S03F1.kerC S03F1.circ)]
        fun k => Z k + regular (ballW 0 1) fun z => u k z + -(R k (Real.log ‖z‖)) := by
      filter_upwards [h3] with k hk
      rw [rest_add hle, rest_reg hle ((lu k).locallyIntegrableOn _), hk, reg_add (l1 k) (l2 k), add_assoc]
    refine ⟨1, one_pos, PlaneField, _, _, Z, fun k z => u k z + -(R k (Real.log ‖z‖)), gff_iff_zb.2 ⟨hf.prob, h1⟩,
      fun k => ((c1 k).mono sdiff_subset).add ((cu k).mono ball_off), fun k => (l1 k).add (l2 k),
      (hr.comp ms).aemeasurable.congr he, ?_⟩
    rw [Measure.map_map hr ms]
    exact Measure.absolutelyContinuous_of_eq (Measure.map_congr he)

/-! ## Independent radial additions -/

theorem near_prod {S : Type} [MeasurableSpace S] {A : Measure S} [SFinite A] {ν : Measure PlaneField} [SFinite ν] (H : Near ν)
    {u : S → ℂ → ℝ} (mu : Measurable fun p : S × ℂ => u p.1 p.2) (lu : ∀ s, LocallyIntegrable (u s))
    (cu : ∀ s, ContinuousOn (u s) {0}ᶜ) : Near ((A.prod ν).map fun p => p.2 + regular ⊤ (u p.1)) := by
  obtain ⟨r, hr0, Ω, _, P, Z, w, hZ, hc, hl, hm, hac⟩ := H
  rcases eq_zero_or_neZero A with h0 | h0
  · refine ⟨r, hr0, Ω, _, P, Z, w, hZ, hc, hl, hm, ?_⟩
    rw [h0, Measure.zero_prod, Measure.map_zero, Measure.map_zero]
    exact Measure.AbsolutelyContinuous.zero _
  have hP := (gff_iff_zb.1 hZ).1
  have hle : ballW 0 r ≤ ⊤ := le_top
  have hr := Lib.N2_3R.measurable_restrictField hle
  have lu' : ∀ s, LocallyIntegrableOn (u s) (points (ballW 0 r)) := fun s => (lu s).locallyIntegrableOn _
  have mF : Measurable fun p : S × Fld (ballW 0 r) => p.2 + regular (ballW 0 r) (u p.1) :=
    meas_add measurable_snd ((meas_reg mu lu').comp measurable_fst)
  have ms : Measurable fun p : S × PlaneField => p.2 + regular ⊤ (u p.1) :=
    meas_sum (u := fun p : S × PlaneField => u p.1) measurable_snd
      (mu.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) fun p => lu p.1
  have hq : MeasurePreserving Prod.snd (A.toFinite.prod P) P := measurePreserving_snd
  have hm' : AEMeasurable (fun p : S × Ω => (p.1, Z p.2 + regular (ballW 0 r) (w p.2))) (A.toFinite.prod P) :=
    measurable_fst.aemeasurable.prodMk (hm.comp_quasiMeasurePreserving hq.quasiMeasurePreserving)
  have e : (fun p : S × Ω => Z p.2 + regular (ballW 0 r) fun z => w p.2 z + u p.1 z) =
      fun p => (Z p.2 + regular (ballW 0 r) (w p.2)) + regular (ballW 0 r) (u p.1) := by
    funext p
    rw [reg_add (hl p.2) (lu' p.1), add_assoc]
  have hprod : A.toFinite.prod (P.map fun ω => Z ω + regular (ballW 0 r) (w ω)) =
      (A.toFinite.prod P).map fun p => (p.1, Z p.2 + regular (ballW 0 r) (w p.2)) := by
    obtain ⟨g, mg, hg⟩ := hm
    rw [Measure.map_congr hg]
    have h1 := Measure.map_prod_map A.toFinite P measurable_id mg
    rw [Measure.map_id] at h1
    rw [h1]
    refine Measure.map_congr ?_
    filter_upwards [hq.quasiMeasurePreserving.ae hg] with p hp
    show (p.1, g p.2) = _
    rw [← hp]
  refine ⟨r, hr0, S × Ω, _, A.toFinite.prod P, fun p => Z p.2, fun p z => w p.2 z + u p.1 z, gff_ext hq hZ,
    fun p => (hc p.2).add ((cu p.1).mono ball_off), fun p => (hl p.2).add (lu' p.1), ?_, ?_⟩
  · rw [e]; exact mF.comp_aemeasurable hm'
  · have h1 : ((A.prod ν).map fun p => p.2 + regular ⊤ (u p.1)).map (restrictField (ballW 0 r)) =
        (A.prod (ν.map (restrictField (ballW 0 r)))).map fun p => p.2 + regular (ballW 0 r) (u p.1) := by
      have h2 := Measure.map_prod_map A ν measurable_id hr
      rw [Measure.map_id] at h2
      rw [h2, Measure.map_map hr ms, Measure.map_map mF (measurable_id.prodMap hr)]
      congr 1
      funext p
      show restrictField _ (p.2 + regular ⊤ (u p.1)) = _
      rw [rest_add hle, rest_reg hle ((lu p.1).locallyIntegrableOn _)]
      rfl
    have h3 : (A.toFinite.prod P).map (fun p => Z p.2 + regular (ballW 0 r) fun z => w p.2 z + u p.1 z) =
        (A.toFinite.prod (P.map fun ω => Z ω + regular (ballW 0 r) (w ω))).map fun p => p.2 + regular (ballW 0 r) (u p.1) := by
      rw [hprod, AEMeasurable.map_map_of_aemeasurable mF.aemeasurable hm', e]
      rfl
    rw [h1, h3]
    exact ((absolutelyContinuous_toFinite A).prod hac).map mF

/-- An independent addition, given on any sample space `P'`. -/
theorem marked_prod {S : Type} [MeasurableSpace S] {A : Measure S} [SFinite A] {ν : Measure PlaneField} [SFinite ν] (H : MarkedGFF ![0] ν)
    {u : S → ℂ → ℝ} (mu : Measurable fun p : S × ℂ => u p.1 p.2) (hu : ∀ᵐ s ∂A, LocallyIntegrable (u s) ∧ ContinuousOn (u s) {0}ᶜ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {q : Ω → S × PlaneField} (hq : MeasurePreserving q P (A.prod ν)) :
    MarkedGFF ![0] (P.map fun ω => (q ω).2 + regular ⊤ (u (q ω).1)) := by
  obtain ⟨G, hG, mG, hG0⟩ := ae_iff_exists_measurableSet_conull hu
  let v : S → ℂ → ℝ := fun s z => if s ∈ G then u s z else 0
  have mv : Measurable fun p : S × ℂ => v p.1 p.2 := Measurable.ite (measurable_fst mG) mu measurable_const
  have hv : ∀ s, LocallyIntegrable (v s) ∧ ContinuousOn (v s) {0}ᶜ := fun s => by
    by_cases hs : s ∈ G
    · simp only [v, hs, ↓reduceIte]; exact hG s hs
    · simp only [v, hs, ↓reduceIte]; exact ⟨locallyIntegrable_zero, continuousOn_const⟩
  have mv' : Measurable fun p : (S × PlaneField) × ℂ => v p.1.1 p.2 :=
    mv.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have ms : Measurable fun p : S × PlaneField => p.2 + regular ⊤ (v p.1) :=
    meas_sum (u := fun p : S × PlaneField => v p.1) measurable_snd mv' fun p => (hv p.1).1
  have e : P.map (fun ω => (q ω).2 + regular ⊤ (u (q ω).1)) = (A.prod ν).map fun p => p.2 + regular ⊤ (v p.1) := by
    rw [← hq.map_eq, Measure.map_map ms hq.measurable]
    refine Measure.map_congr ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst.comp hq.quasiMeasurePreserving).ae hG0] with ω hω
    have hω' : (q ω).1 ∈ G := hω
    simp only [Function.comp_apply, v, hω', ↓reduceIte]
  rw [marked_iff] at H
  rw [e, marked_iff]
  refine ⟨off_add (h := Prod.snd) (u := fun p : S × PlaneField => v p.1) measurable_snd mv' (fun p => (hv p.1).1) (fun p => (hv p.1).2) ?_,
    near_prod H.2 mv (fun s => (hv s).1) fun s => (hv s).2⟩
  exact loc_mono H.1 (Measure.quasiMeasurePreserving_snd.absolutelyContinuous.map (Lib.N2_3R.measurable_restrictField le_top))

/-! ## Cones and spheres -/

theorem meas_logn {S : Type} [MeasurableSpace S] : Measurable fun p : S × ℂ => Real.log ‖p.2‖ :=
  Real.measurable_log.comp (measurable_norm.comp measurable_snd)

theorem loc_logn (q : ℝ) : LocallyIntegrable fun z : ℂ => q * Real.log ‖z‖ := QuantumZipper.K3.locallyIntegrable_log_norm.smul q

theorem marked_cone (γ W : ℝ) : MarkedGFF ![0] (coneField γ W) := by
  refine marked_prod (A := twoSided) (u := fun b z => firstHit 1 (coneDrift γ W) b (Real.log ‖z‖) - Q γ * Real.log ‖z‖)
    marked_latC ?_ ?_ (MeasurePreserving.id _)
  · exact ((measurable_firstHit 1 _).comp (measurable_fst.prodMk meas_logn)).sub (meas_logn.const_mul _)
  · exact good_ae.mono fun b hb => ⟨(loc_first hb _ _).sub (loc_logn _), rad_cont (cont_first hb _ _) _⟩

theorem marked_sphere (γ W : ℝ) : MarkedGFF ![0] (sphereField γ W) := by
  have hq : MeasurePreserving (fun p : (TwoSided × PlaneField) × ℝ => ((p.1.1, p.2), p.1.2))
      ((fieldSample ⊤ latC).prod (maxInt 1 (coneDrift γ W)))
      ((twoSided.prod (maxInt 1 (coneDrift γ W))).prod (gaussField ⊤ latC)) :=
    ((measurePreserving_prodAssoc twoSided (maxInt 1 (coneDrift γ W)) (gaussField ⊤ latC)).symm _).comp
      (((MeasurePreserving.id twoSided).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc twoSided (gaussField ⊤ latC) (maxInt 1 (coneDrift γ W))))
  refine marked_prod (A := twoSided.prod (maxInt 1 (coneDrift γ W)))
    (u := fun s z => s.2 + hat 1 (coneDrift γ W) s.1 (Real.log ‖z‖) - Q γ * Real.log ‖z‖) marked_latC ?_ ?_ hq
  · exact ((measurable_snd.comp measurable_fst).add
      ((measurable_hat 1 _).comp ((measurable_fst.comp measurable_fst).prodMk meas_logn))).sub (meas_logn.const_mul _)
  · exact (Measure.quasiMeasurePreserving_fst.ae good_ae).mono fun s hs =>
      ⟨((locallyIntegrable_const _).add (loc_hat hs _ _)).sub (loc_logn _),
        rad_cont (X := fun x => s.2 + hat 1 (coneDrift γ W) s.1 x) (continuous_const.add (cont_hat hs _ _)) _⟩

end MoT.S03S2
