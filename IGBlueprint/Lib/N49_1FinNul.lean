import IGBlueprint.Lib.N49_1FinDefs
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-!
# Node 49.1: null sets under the chart of a cut

`ae_chart`: a chart of the half-plane pulls null sets back to null sets. `ae_chart2`: the same for pairs. `given_ac`: a property which holds
almost surely for the kernel holds almost surely for the observation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_1Fin

open IGBlueprint.Lib.N36_2Fin (HA J)

theorem openH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

/-- The coordinates of a chart into the half-plane. -/
structure Crd (φ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ φ H
  inj : InjOn φ H
  maps : MapsTo φ H H

theorem pt_inj {a b : ℂ} (h : pt a = pt b) : a = b := OnePoint.coe_injective h

theorem crd_eq {f : SphereMap} {U : Region} (hf : Extended f half U) (hU : U ⊆ half) {z : ℂ} (hz : z ∈ H) :
    f (pt z) = pt (localCoord f z) ∧ localCoord f z ∈ H := by
  obtain ⟨y, hy, e⟩ := hU (hf.1.2.2.1.mapsTo ⟨z, hz, rfl⟩)
  have h1 : localCoord f z = y := by show value (f (pt z)) = y; rw [← e]; rfl
  exact ⟨by rw [h1, e], h1 ▸ hy⟩

theorem crd_of {f : SphereMap} {U : Region} (hf : Extended f half U) (hU : U ⊆ half) : Crd (localCoord f) := by
  refine ⟨fun z hz => ?_, fun a ha b hb h => ?_, fun z hz => (crd_eq hf hU hz).2⟩
  · exact (hf.1.2.2.2.2 z ⟨z, hz, rfl⟩ (by rw [(crd_eq hf hU hz).1]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt
  · exact pt_inj (hf.1.2.2.1.injOn ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (by rw [(crd_eq hf hU ha).1, (crd_eq hf hU hb).1, h]))

variable {φ : ℂ → ℂ}

theorem null_pre (h : Crd φ) {N : Set ℂ} (hN : volume N = 0) : volume (H ∩ φ ⁻¹' N) = 0 := by
  set e := QuantumZipper.CA.univalentOPH openH h.diff h.inj
  have hs := QuantumZipper.CA.differentiableOn_univalentOPH_symm openH h.diff h.inj
  have h1 : volume (e.symm '' (N ∩ φ '' H)) = 0 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((hs.restrictScalars ℝ).mono inter_subset_right) (measure_mono_null inter_subset_left hN)
  have h2 : H ∩ φ ⁻¹' N ⊆ e.symm '' (N ∩ φ '' H) := fun z hz => ⟨φ z, ⟨hz.2, z, hz.1, rfl⟩,
    QuantumZipper.CA.univalentOPH_symm_apply_apply openH h.diff h.inj hz.1⟩
  exact measure_mono_null h2 h1

theorem ae_chart (h : Crd φ) {p : ℂ → Prop} (hp : ∀ᵐ v ∂HA, p v) : ∀ᵐ z ∂HA, p (φ z) := by
  rw [ae_restrict_iff' openH.measurableSet] at hp ⊢
  have h1 := null_pre h (ae_iff.1 hp)
  refine measure_mono_null (fun z hz => ?_) h1
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at hz
  obtain ⟨h2, h3⟩ := hz
  exact ⟨h2, fun h4 => h3 (h4 (h.maps h2))⟩

theorem qmp (h : Crd φ) {ψ : ℂ → ℂ} (hψ : Measurable ψ) (e : ∀ z ∈ H, ψ z = φ z) : Measure.QuasiMeasurePreserving ψ HA HA := by
  refine ⟨hψ, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply hψ hs]
  have h1 : ∀ᵐ v ∂HA, v ∉ s := measure_eq_zero_iff_ae_notMem.1 h0
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [ae_chart h h1, ae_restrict_mem openH.measurableSet] with z h2 h3
  show ψ z ∉ s
  rw [e z h3]; exact h2

theorem exists_meas (h : Crd φ) : ∃ ψ : ℂ → ℂ, Measurable ψ ∧ ∀ z ∈ H, ψ z = φ z :=
  ⟨H.piecewise φ fun _ => 0, h.diff.continuousOn.measurable_piecewise continuousOn_const openH.measurableSet,
    fun _ hz => piecewise_eq_of_mem _ _ _ hz⟩

theorem qmp2 {a b : ℂ → ℂ} (ha : Measure.QuasiMeasurePreserving a HA HA) (hb : Measure.QuasiMeasurePreserving b HA HA) :
    Measure.QuasiMeasurePreserving (Prod.map a b) (HA.prod HA) (HA.prod HA) := by
  refine ⟨ha.1.prodMap hb.1, ?_⟩
  rw [← Measure.map_prod_map _ _ ha.1 hb.1]
  exact ha.2.prod hb.2

/-- Both points move. -/
theorem ae_chart2 (h : Crd φ) {p : ℂ × ℂ → Prop} (hp : ∀ᵐ v ∂HA.prod HA, p v) : ∀ᵐ z ∂HA.prod HA, p (φ z.1, φ z.2) := by
  obtain ⟨ψ, hψ, e⟩ := exists_meas h
  have h1 := (qmp2 (qmp h hψ e) (qmp h hψ e)).ae hp
  have h2 : ∀ᵐ z ∂HA.prod HA, z.1 ∈ H ∧ z.2 ∈ H := (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem openH.measurableSet)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem openH.measurableSet))
  filter_upwards [h1, h2] with z h3 h4
  have h5 : p (ψ z.1, ψ z.2) := h3
  rwa [e _ h4.1, e _ h4.2] at h5

/-- The first point moves. -/
theorem ae_chart1 (h : Crd φ) {p : ℂ × ℂ → Prop} (hp : ∀ᵐ v ∂HA.prod HA, p v) : ∀ᵐ z ∂HA.prod HA, p (φ z.1, z.2) := by
  obtain ⟨ψ, hψ, e⟩ := exists_meas h
  have h1 := (qmp2 (qmp h hψ e) (Measure.QuasiMeasurePreserving.id HA)).ae hp
  have h2 : ∀ᵐ z ∂HA.prod HA, z.1 ∈ H := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem openH.measurableSet)
  filter_upwards [h1, h2] with z h3 h4
  have h5 : p (ψ z.1, z.2) := h3
  rwa [e _ h4] at h5

theorem given_ac {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {F : Ω → X} {G : Ω → Y}
    {ν : Measure Y} (h : Given P F G fun _ => ν) {p : Y → Prop} (hp : ∀ᵐ y ∂ν, p y) : ∀ᵐ ω ∂P, p (G ω) := by
  obtain ⟨-, hG, -, -, h5⟩ := h
  set N := toMeasurable ν {y | ¬ p y}
  have h0 : ν N = 0 := by rw [measure_toMeasurable]; exact hp
  have h6 := h5 univ N MeasurableSet.univ (measurableSet_toMeasurable _ _)
  rw [show (fun ω => (fun _ : X => ν) (F ω) N) = fun _ => 0 from funext fun _ => h0, lintegral_zero] at h6
  refine measure_mono_null (fun ω hω => ?_) h6
  exact ⟨mem_univ _, subset_toMeasurable _ _ hω⟩

end IGBlueprint.Lib.N49_1Fin
