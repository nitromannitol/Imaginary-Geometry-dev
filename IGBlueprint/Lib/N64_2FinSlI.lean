import IGBlueprint.Lib.N64_2FinSlG

/-!
# Node 64.2: measurability in the code of the cell

The field in the cell (`meas_actR`), the dilated chord (`meas_dilJ`), the event that the piece of the branch is the chord of the field
(`meas_draw`) are measurable in the code, the scale and the field. `through_law`: an event which holds almost surely under almost every
conditional law holds almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2Fin.Pie IGBlueprint.Lib.N47_2FinLaw
open IGBlueprint.Lib.N27_5FinLR (mapOn mapOn_eq)
open IGBlueprint.Lib.N29_8Plane (Hs ext0 ext0_eq)

variable {K : ℝ} {v w : Word} {e : Sph} {g : HField} {u τ : ℂ}

/-- The field in the cell with the scale `ρ`. -/
def actR (K : ℝ) (c : Cod) (ρ : ℝ) (h : HField) : HField :=
  signedIn (dual K) (coordField hWin (fun z => c.f (ρ * z)) (fun z => c.ar (ρ * z)) (chi (dual K)) h)

theorem actR_one (c : Cod) (h : HField) : actR K c 1 h = c.act K h := by
  unfold actR Cod.act; simp

variable {Ω : Type} [MeasurableSpace Ω] {c : Ω → Cod} {ρ : Ω → ℝ} {p : Word × ℝ} {L R : Ω → Curve} {n : Ω → ℕ}

theorem meas_actR (hc : Measurable c) (hρ : Measurable ρ) (h0 : ∀ ω, 0 < ρ ω) (h : ∀ ω, Rel K p (L ω) (R ω) (n ω) (c ω)) :
    Measurable fun z : Ω × HField => actR K (c z.1) (ρ z.1) z.2 := by
  have hm : ∀ z ∈ H, ∀ ω, (ρ ω : ℂ) * z ∈ H := fun z hz ω => dil_memH (h0 ω) hz
  have mz : ∀ z : ℂ, Measurable fun ω => (ρ ω : ℂ) * z := fun z => (Complex.measurable_ofReal.comp hρ).mul_const z
  have q1 : ∀ ω, DifferentiableOn ℂ (fun z => (c ω).f (ρ ω * z)) H := fun ω =>
    (h ω).hol.comp ((differentiable_id.const_mul _).differentiableOn) fun z hz => hm z hz ω
  have q2 : ∀ ω, InjOn (fun z => (c ω).f (ρ ω * z)) H := fun ω z hz z' hz' e1 => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (h0 ω).ne')
    ((h ω).geom.ginj (subset_closure (hm z hz ω)) (subset_closure (hm z' hz' ω)) e1)
  have q3 : ∀ ω, MapsTo (fun z => (c ω).f (ρ ω * z)) H H := fun ω z hz => (h ω).up _ (hm z hz ω)
  have q4 : ∀ z ∈ H, Measurable fun ω => (c ω).f (ρ ω * z) := fun z hz => by
    have e1 : (fun ω => (c ω).f (ρ ω * z)) = fun ω => (c ω).1.2 (ret (ρ ω * z)) := funext fun ω => cf_ret (subset_closure (hm z hz ω))
    rw [e1]; exact meas_ev hc (mz z)
  have q5 : ∀ ω, ContinuousOn (fun z => -chi (dual K) * (c ω).ar (ρ ω * z)) H := fun ω =>
    continuousOn_const.mul ((c ω).ar_cont.comp (continuous_const.mul continuous_id).continuousOn fun z hz => hm z hz ω)
  have q6 : ∀ z ∈ H, Measurable fun ω => -chi (dual K) * (c ω).ar (ρ ω * z) := fun z hz => by
    have e1 : (fun ω => (c ω).ar (ρ ω * z)) = fun ω => (c ω).2.1.2 (⟨ρ ω * z, hm z hz ω⟩ : Hs) := funext fun ω => ext0_eq _ (hm z hz ω)
    have h2 : Continuous fun q : C(Hs, ℝ) × Hs => q.1 q.2 := continuous_eval
    have h4 : Measurable fun ω => (⟨ρ ω * z, hm z hz ω⟩ : Hs) := (mz z).subtype_mk
    have h3 : Measurable fun ω => (c ω).ar (ρ ω * z) := by
      rw [e1]
      exact h2.measurable.comp (hc.snd.fst.snd.prodMk h4)
    exact h3.const_mul _
  have h1 := N29_2.measurable_pullAdd_chartFamily (Ω := Ω) (U := hWin) (V := hWin) (fun ω z => (c ω).f (ρ ω * z))
    (fun ω z => -chi (dual K) * (c ω).ar (ρ ω * z)) q1 q2 q3 q4 q5 q6
  have h2 : Measurable fun z : Ω × HField => (z.2, z.1) := measurable_snd.prodMk measurable_fst
  have h3 := (meas_signed (dual K)).comp (h1.comp h2)
  exact h3

section
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] IGBlueprint.curveTopology

theorem dil_cl {a : ℝ} (ha : 0 < a) : MapsTo (dilation a) (closure half) (closure half) := fun x hx => by
  rcases N7_3Fin.closed_cases hx with ⟨z, hz, rfl⟩ | rfl | ⟨t, rfl⟩
  · exact subset_closure ⟨_, dil_memH ha hz, rfl⟩
  · exact N1_1.pole_mem_closure_half
  · exact pt_cl (dil_mem ha (real_cl t))

/-- **The dilated curve is jointly measurable.** -/
theorem meas_dilJ (hρ : Measurable ρ) (h0 : ∀ ω, 0 < ρ ω) {J : Ω → Curve} (hJ : Measurable J) :
    Measurable fun ω => mapOn (dilation (ρ ω)⁻¹) (closure half) (J ω) := by
  classical
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hcd : ∀ ω, Continuous (dilation (ρ ω)⁻¹) := fun ω => N17_2Rev.continuous_dilation (inv_pos.2 (h0 ω))
  have : CompactSpace Cp := isCompact_iff_compactSpace.1 hK
  let F : Ω → C(Cp, Sph) := fun ω => ⟨fun z => dilation (ρ ω)⁻¹ z, (hcd ω).comp continuous_subtype_val⟩
  have hF : Measurable F := by
    refine ContinuousMap.measurable_iff_eval.2 fun z => ?_
    obtain ⟨x, hx⟩ := z
    show Measurable fun ω => dilation (ρ ω)⁻¹ x
    induction x using OnePoint.rec with
    | infty => exact measurable_const
    | coe z => exact OnePoint.continuous_coe.measurable.comp ((Complex.measurable_ofReal.comp hρ.inv).mul_const z)
  have hS : MeasurableSet {ω | (J ω).trace ⊆ closure half} := meas_half.preimage hJ
  have h2 := (CurveBorel.continuous_ofRaw.measurable.comp (N4_6RandomMap.measurable_rawImage hK ⟨pt 0, N9_8.realPt_mem_closure_half 0⟩)).comp
    (hF.prodMk hJ)
  have h3 := @Measurable.ite Ω Curve _ _ _ _ _ (fun _ => Classical.propDecidable _) hS h2 hJ
  convert h3 using 2 with ω
  unfold mapOn
  split_ifs with h
  · exact (N4_6RandomMap.rawImage_eq hK (hcd ω).continuousOn (fun z => rfl) h).symm
  · rfl

end

/-- What is needed for the piece of the branch, in a measurable form. -/
def Draw (K : ℝ) (p : Word × ℝ) (v' : Word) (c : Cod) (ρ : ℝ) (h : HField) : Prop :=
  Drm K p c h ∧ (jointGraph ((K, v'), actR K c ρ h)).trace ⊆ closure half ∧
    jointGraph ((K, c.v), c.act K h) = mapOn (dilation ρ⁻¹) (closure half) (jointGraph ((K, v'), actR K c ρ h))

theorem Draw.out {v' : Word} {c : Cod} {r : ℝ} {h : HField} (hr : 0 < r) (hd : Draw K p v' c r h) :
    Drn K p c h ∧ (jointGraph ((K, v'), actR K c r h)).trace ⊆ closure half ∧
      jointGraph ((K, c.v), c.act K h) = (jointGraph ((K, v'), actR K c r h)).map (dilation r⁻¹) := by
  obtain ⟨h1, h2, h3⟩ := hd
  rw [mapOn_eq h2] at h3
  refine ⟨?_, h2, h3⟩
  have h4 : (jointGraph ((K, c.v), c.act K h)).trace ⊆ closure half := by
    rw [h3, N19_2.trace_map_eq h2 (N17_2Rev.continuous_dilation (inv_pos.2 hr)).continuousOn]
    exact image_subset_iff.2 fun x hx => dil_cl (inv_pos.2 hr) (h2 hx)
  unfold Drm at h1; rw [mapOn_eq h4] at h1; exact h1

theorem meas_draw (hK : 4 < K) {v' : Ω → Word} (hv : Measurable v') (hc : Measurable c) (hρ : Measurable ρ) (h0 : ∀ ω, 0 < ρ ω)
    (h : ∀ ω, Rel K p (L ω) (R ω) (n ω) (c ω)) : MeasurableSet {z : Ω × HField | Draw K p (v' z.1) (c z.1) (ρ z.1) z.2} := by
  have hc' : Measurable fun z : Ω × HField => c z.1 := hc.comp measurable_fst
  have m1 : Measurable fun z : Ω × HField => (c z.1).act K z.2 := by
    have := meas_actR hc (ρ := fun _ => 1) measurable_const (fun _ => one_pos) h
    simpa only [actR_one] using this
  have m2 := meas_actR hc hρ h0 h
  have m3 : Measurable fun z : Ω × HField => jointGraph ((K, (c z.1).v), (c z.1).act K z.2) :=
    Wal.jointGraph_spec.1.comp ((measurable_const.prodMk hc'.snd.snd.fst).prodMk m1)
  have m4 : Measurable fun z : Ω × HField => jointGraph ((K, v' z.1), actR K (c z.1) (ρ z.1) z.2) :=
    Wal.jointGraph_spec.1.comp ((measurable_const.prodMk (hv.comp measurable_fst)).prodMk m2)
  refine MeasurableSet.inter (measurableSet_eq_fun ?_ ?_) (MeasurableSet.inter (meas_half.preimage m4) (measurableSet_eq_fun m3 ?_))
  · exact meas_between (meas_outF hK (p := fun _ : Ω => p) measurable_const) (meas_csp hc' _) (meas_csp hc' _)
  · exact meas_mapF hc' m3
  · exact meas_dilJ (hρ.comp measurable_fst) (fun z => h0 z.1) m4

/-- **An event which is almost sure under almost every conditional law is almost sure.** -/
theorem through_law {Ω S : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → S} (hV : Measurable V) {T : Set Ω} (hT : NullMeasurableSet T P)
    (h : ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condDistrib id V P (V ω₀), ω ∈ T) : ∀ᵐ ω ∂P, ω ∈ T := by
  obtain ⟨M, hM, hMm, hMe⟩ := hT.compl.exists_measurable_subset_ae_eq
  have h1 : P M = 0 := by
    have h2 : (condDistrib id V P ∘ₘ P.map V) M = P M := by
      rw [condDistrib_comp_map hV.aemeasurable aemeasurable_id, Measure.map_id]
    rw [← h2, Measure.bind_apply hMm (Kernel.measurable _).aemeasurable, lintegral_map (Kernel.measurable_coe _ hMm) hV]
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
    filter_upwards [h] with ω h3
    exact measure_mono_null (fun x hx => hM hx) (ae_iff.1 h3)
  exact ae_iff.2 ((measure_congr hMe).symm.trans h1)

/-! ### The gap of a point between the walks -/

theorem Typ.gap_of (h : Typ K w e g) {n : ℕ} {c : Cod} (hB : Btw (two K w e g).1 (two K w e g).2 n)
    (hc : Rel K (base K (wordAt K w e)) (two K w e g).1 (two K w e g).2 n c) : c.cham ∈ gaps (TargetFrame.mk K w e g).walks := by
  obtain ⟨V, hV, hn⟩ := hB
  have ho := h.ord
  obtain ⟨C, ⟨hC, hU⟩, -⟩ := ho.2.2.2.2.2.2.1 V hV
  rw [cham_eq h.ord hc hC (hU ▸ mem_image_of_mem _ hn)]; exact hC

/-- **The field in the cell as a function of the code.** -/
theorem Cel.fldR {y : Pk} {b : Steps} (h : Cel K w e u τ g y b) :
    (TargetFrame.mk K w e g).gapField (cel y b) = actR K y.2.1 (rho y) (outF K e g) := by
  have hc := h.rel'
  show signedIn (dual K) (coordField hWin (localCoord ((cel y b).chart Complex.I)) (cel y b).arg (chi (dual K)) (outF K e g)) = _
  unfold actR coordField
  congr 1
  refine N4_6FieldRead.pullAdd_congr_on _ (fun z hz => ?_) fun z hz => ?_
  · refine (h.stq.cell_loc hc (rho_pos y) (subset_closure hz)).trans ?_
    unfold Gx; rw [loc_id, root_d₀]
    show _ + ((0 : ℝ) : ℂ) = _
    rw [Complex.ofReal_zero, add_zero]; rfl
  · show -chi (dual K) * _ = -chi (dual K) * _
    congr 1
    exact (Stq.cell_arg hc wide_d₀ (rho_pos y) hz).trans (zero_add _)

end IGBlueprint.Lib.N64_2Fin
