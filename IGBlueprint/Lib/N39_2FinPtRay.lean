import IGBlueprint.Lib.N39_2FinPtArc
import IGBlueprint.Lib.N28_1FinPolar
import IGBlueprint.Lib.N29_1RadialInterior
import IGBlueprint.Lib.N28_1FinRadGood

/-!
# The continuation at a fixed time

Under the law of the whole-plane ray the continuation at a fixed time stays inside after every rational restart
(`ae_stays_inward`). By the restart rule the same holds under the conditional radial law of almost every past
(`ae_cond_stays`), and there the domains are the disc without the tips (`ae_cond_dom`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N39_2Fin
open IGBlueprint IGBlueprint.Lib RadSew N23_1Fin N23_1 N28_1Fin N29_1

variable {q ρ μ : ℝ} {P : Measure PlaneRay}

theorem gap_mem {a : PlaneRay} (ha : a.generated) (s : ℝ) : a.v s + 2 * π - a.w s ∈ Icc 0 (2 * π) := by
  obtain ⟨-, -, -, hs⟩ := ha s
  have hX := (hs s le_rfl).1
  unfold PlaneRay.v
  unfold fullTurn at hX
  constructor <;> linarith [hX.1, hX.2]

/-- The conditional law of a Borel event of the driver. -/
theorem cond_eq (hρ : -2 < ρ) {a : PlaneRay} (ha : a.generated) (s : ℝ) {S : Set Angle} (hS : MeasurableSet S) :
    radial q (-μ) (a.record ρ s).2.2 (Radial.W ⁻¹' S) =
      OneRadial q ρ (-μ) (a.w s) (a.v s + 2 * π - a.w s) (Radial.W ⁻¹' S) := by
  have hm := N20_1R.measurable_W
  change radial q (-μ) (CircleWord.reciprocal (a.w s) (a.v s) ρ) (Radial.W ⁻¹' S) = _
  rw [← Measure.map_apply hm hS, N20_1R.REC q ρ (-μ) (a.w s) (a.v s) hρ (gap_mem ha s), Measure.map_apply hm hS]

theorem inward_law (hP : PlaneLaw q ρ μ P) (s : ℝ) {S : Set Angle} (hS : MeasurableSet S) :
    P {a | (a.inward s).W ∈ S} = ∫⁻ a, radial q (-μ) (a.record ρ s).2.2 (Radial.W ⁻¹' S) ∂P := by
  obtain ⟨-, -, -, -, hK⟩ := (hP.2.2 s).2.2
  have h1 := hK univ (Radial.W ⁻¹' S) MeasurableSet.univ (N20_1R.measurable_W hS)
  rw [preimage_univ, Measure.restrict_univ] at h1
  rw [← h1]
  congr 1
  ext a
  simp

/-- A property of every one-force radial driver holds for the continuation at a fixed time. -/
theorem ae_inward_at (hρ : -2 < ρ) (hP : PlaneLaw q ρ μ P) {S : Set Angle} (hS : MeasurableSet S)
    (hr : ∀ w x, x ∈ Icc (0 : ℝ) (2 * π) → ∀ᵐ r ∂OneRadial q ρ (-μ) w x, r.W ∈ S) (s : ℝ) :
    ∀ᵐ a ∂P, (a.inward s).W ∈ S := by
  have h1 : P {a | (a.inward s).W ∈ Sᶜ} = 0 := by
    rw [inward_law hP s hS.compl, lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
    filter_upwards [hP.2.1] with a ha
    rw [cond_eq hρ ha.1 s hS.compl]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hr (a.w s) _ (gap_mem ha.1 s)] with r h2 h3 using h3 h2
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with a ha
  by_contra hn
  exact ha hn

/-- A property of the continuation holds under the conditional law. -/
theorem ae_cond (hρ : -2 < ρ) (hP : PlaneLaw q ρ μ P) {S : Set Angle} (hS : MeasurableSet S) (s : ℝ)
    (h : ∀ᵐ a ∂P, (a.inward s).W ∈ S) :
    ∀ᵐ a ∂P, ∀ᵐ r ∂OneRadial q ρ (-μ) (a.w s) (a.v s + 2 * π - a.w s), r.W ∈ S := by
  have h1 : P {a | (a.inward s).W ∈ Sᶜ} = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (h.mono fun a ha hn => hn ha)
  rw [inward_law hP s hS.compl] at h1
  obtain ⟨hF, -, hK, -, -⟩ := (hP.2.2 s).2.2
  have hm : AEMeasurable (fun a : PlaneRay => radial q (-μ) (a.record ρ s).2.2 (Radial.W ⁻¹' Sᶜ)) P :=
    (Measure.measurable_coe (N20_1R.measurable_W hS.compl)).comp_aemeasurable (hK.comp_aemeasurable hF)
  filter_upwards [(lintegral_eq_zero_iff' hm).1 h1, hP.2.1] with a ha hg
  have h2 : radial q (-μ) (a.record ρ s).2.2 (Radial.W ⁻¹' Sᶜ) = 0 := ha
  rw [cond_eq hρ hg.1 s hS.compl] at h2
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with r hr
  by_contra hn
  exact hr hn

/-- The Borel form of `Stays`. -/
def StayEvent : Set Angle := {W | ∀ u : ℚ, shiftW W (u : ℝ).toNNReal ∈ InteriorDriverEvent}

theorem measurableSet_stayEvent : MeasurableSet StayEvent := by
  have h : StayEvent = ⋂ u : ℚ, (fun W : Angle => shiftW W (u : ℝ).toNNReal) ⁻¹' InteriorDriverEvent := by
    ext W; simp [StayEvent]
  rw [h]
  exact MeasurableSet.iInter fun u =>
    (Measurable.of_eval fun t => measurable_pi_apply _ : Measurable fun W : Angle => shiftW W (u : ℝ).toNNReal)
      measurableSet_interiorDriverEvent

theorem valid_bare {W : Angle} (hA : AllGen W) : (⟨W, fun _ _ => 0, ⊤⟩ : Radial).valid :=
  ⟨hA.tip0.continuousOn, fun t _ => hA.gen0 t⟩

theorem mem_interior_iff {W : Angle} (hA : AllGen W) :
    W ∈ InteriorDriverEvent ↔ ∀ t : ℝ≥0, 0 < t → radialTip W t ∈ D :=
  ⟨fun h => interior_of_mem_interiorDriverEvent (r := ⟨W, fun _ _ => 0, ⊤⟩) hA.cont (valid_bare hA) rfl h,
    fun h => mem_interiorDriverEvent (r := ⟨W, fun _ _ => 0, ⊤⟩) hA.cont (valid_bare hA) rfl h⟩

theorem mem_stay_iff {W : Angle} (hA : AllGen W) : W ∈ StayEvent ↔ Stays W :=
  forall_congr' fun _ => mem_interior_iff (allGen_shift hA _)

theorem ae_stays_inward (hq : 0 < q) (hq4 : q ≤ 4) (hρ : -2 < ρ) (hav : avoid q ≤ ρ) (hP : PlaneLaw q ρ μ P) (s : ℝ) :
    ∀ᵐ a ∂P, (a.inward s).W ∈ StayEvent := by
  have h1 : ∀ᵐ a ∂P, ∀ u : ℚ, (a.inward (s + (u : ℝ).toNNReal)).W ∈ InteriorDriverEvent := by
    refine ae_all_iff.2 fun u => ae_inward_at hρ hP measurableSet_interiorDriverEvent (fun w x hx => ?_) _
    filter_upwards [ae_radial_interior (μ := -μ) (w := w) hq hq4 hρ hav hx, ae_allGen (μ := -μ) (w := w) hq hρ hx]
      with r h1 h2
    exact (mem_interior_iff h2).2 h1
  filter_upwards [h1, hP.2.1] with a ha hg u
  have hA := inward_allGen hg.1 s
  have hA' := inward_allGen hg.1 (s + (u : ℝ).toNNReal)
  rw [mem_interior_iff (allGen_shift hA _)]
  obtain ⟨k, hk⟩ := shift_inward a s (u : ℝ).toNNReal
  have h2 : ∀ t, cis (shiftW (a.inward s).W (u : ℝ).toNNReal t) = cis ((a.inward (s + (u : ℝ).toNNReal)).W t) := by
    intro t
    rw [hk, cis_add_turn]
  rw [(N20_0.radial_geometry_of_cis h2).2.2.2]
  exact (mem_interior_iff hA').1 (ha u)

/-- **The domains under the conditional law.** -/
theorem ae_cond_dom (hq : 0 < q) (hq4 : q ≤ 4) (hρ : -2 < ρ) (hav : avoid q ≤ ρ) (hP : PlaneLaw q ρ μ P) (s : ℝ) :
    ∀ᵐ a ∂P, ∀ᵐ r ∂OneRadial q ρ (-μ) (a.w s) (a.v s + 2 * π - a.w s),
      AllGen r.W ∧ ∀ t, radialDomain r.W t = D \ radialTip r.W '' Icc 0 t := by
  filter_upwards [ae_cond hρ hP measurableSet_stayEvent s (ae_stays_inward hq hq4 hρ hav hP s), hP.2.1] with a ha hg
  filter_upwards [ha, ae_allGen (μ := -μ) (w := a.w s) hq hρ (gap_mem hg.1 s)] with r h1 hA
  refine ⟨hA, dom_eq hA ((mem_stay_iff hA).1 h1) ?_⟩
  have h2 := radialCoverTip_exp hA.cont (hA.gen0 0)
  rw [radialCoverTip_zero hA.cont (hA.gen0 0)] at h2
  rw [← h2, ← N23_1Fin.cis_eq_exp]
  exact cis_mem_circle _

end IGBlueprint.Lib.N39_2Fin
