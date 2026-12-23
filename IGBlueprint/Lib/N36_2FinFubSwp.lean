import IGBlueprint.Lib.N36_2FinScl
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-!
# Node 36.2, step `FubStep`: the theorem of Fubini for points in random coordinates

`swap`: a property of `x` and `h` which holds for almost every fixed image `Φ (x, h)` and almost every `h` holds for almost every `h` and
almost every `x`. The image of the bad set is measurable by the theorem of Lusin and Souslin. `qmp_chart`: a chart of the half-plane pulls
null sets back to null sets. `ne_ae`: almost every pair of points is not on the diagonal.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin.Fub

open IGBlueprint IGBlueprint.Lib

theorem swap {X Y Ω : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [SFinite P] {μ : Measure X} {ν : Measure Y} [SFinite ν] {Φ : X × Ω → Y} (hΦ : Measurable Φ)
    {S : Set X} (hS : MeasurableSet S) (hSμ : ∀ᵐ x ∂μ, x ∈ S) {G : Set Ω} (hG : MeasurableSet G) (hGP : ∀ᵐ h ∂P, h ∈ G)
    (hi : ∀ h ∈ G, InjOn (fun x => Φ (x, h)) S) (hq : ∀ h ∈ G, ∀ p : Y → Prop, (∀ᵐ y ∂ν, p y) → ∀ᵐ x ∂μ, p (Φ (x, h)))
    {E : Set (X × Ω)} (hE : MeasurableSet E)
    (H : ∀ᵐ y ∂ν, ∀ᵐ h ∂P, h ∈ G → ∀ x ∈ S, Φ (x, h) = y → (x, h) ∉ E) : ∀ᵐ h ∂P, ∀ᵐ x ∂μ, (x, h) ∉ E := by
  set E' : Set (X × Ω) := E ∩ S ×ˢ G with hE'
  have hE'm : MeasurableSet E' := hE.inter (hS.prod hG)
  set Λ : X × Ω → Y × Ω := fun p => (Φ p, p.2) with hΛ
  have hΛm : Measurable Λ := hΦ.prodMk measurable_snd
  have hinj : InjOn Λ E' := by
    rintro ⟨x, h⟩ ⟨-, hx, hh⟩ ⟨x', h'⟩ ⟨-, hx', -⟩ e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have e2 : h = h' := e2
    subst e2
    exact congrArg (fun y => (y, h)) (hi h hh hx hx' e1)
  have hI : MeasurableSet (Λ '' E') := hE'm.image_of_measurable_injOn hΛm hinj
  have h1 : ∀ᵐ y ∂ν, ∀ᵐ h ∂P, (y, h) ∉ Λ '' E' := by
    filter_upwards [H] with y hy
    filter_upwards [hy] with h hh
    rintro ⟨⟨x, h'⟩, ⟨h2, h3, h4⟩, e⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have e2 : h' = h := e2
    subst e2
    exact hh h4 x h3 e1 h2
  have h2 : ∀ᵐ h ∂P, ∀ᵐ y ∂ν, (y, h) ∉ Λ '' E' := (Measure.ae_ae_comm (p := fun y h => (y, h) ∉ Λ '' E') hI.compl).1 h1
  filter_upwards [h2, hGP] with h h3 h4
  filter_upwards [hq h h4 _ h3, hSμ] with x h5 h6 h7
  exact h5 ⟨(x, h), ⟨h7, h6, h4⟩, rfl⟩

/-- **A chart of the half-plane pulls null sets back to null sets.** -/
theorem qmp_chart {φ ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ H) (hi : InjOn φ H) (hψ : Measurable ψ) (e : ∀ z ∈ H, ψ z = φ z) :
    Measure.QuasiMeasurePreserving ψ HA (volume : Measure ℂ) := by
  have hO : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  refine ⟨hψ, Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_⟩
  rw [Measure.map_apply hψ hN, Measure.restrict_apply (hψ hN)]
  have hs := QuantumZipper.CA.differentiableOn_univalentOPH_symm hO hd hi
  have h1 : volume ((QuantumZipper.CA.univalentOPH hO hd hi).symm '' (N ∩ φ '' H)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((hs.restrictScalars ℝ).mono inter_subset_right) (measure_mono_null inter_subset_left h0)
  refine measure_mono_null (fun z hz => ?_) h1
  have h2 : ψ z ∈ N := hz.1
  rw [e z hz.2] at h2
  exact ⟨φ z, ⟨h2, z, hz.2, rfl⟩, QuantumZipper.CA.univalentOPH_symm_apply_apply hO hd hi hz.2⟩

/-- Almost every pair is off the diagonal. -/
theorem ne_ae : ∀ᵐ p ∂(volume : Measure ℂ).prod (volume : Measure ℂ), p.1 ≠ p.2 := by
  refine measure_mono_null (t := diagonal ℂ) (fun p hp => not_not.1 hp) ?_
  rw [Measure.measure_prod_null measurableSet_diagonal]
  refine ae_of_all _ fun x => ?_
  have : Prod.mk x ⁻¹' diagonal ℂ = {x} := by ext y; exact eq_comm
  show volume (Prod.mk x ⁻¹' diagonal ℂ) = 0
  rw [this]; exact measure_singleton x

theorem HA_mem : ∀ᵐ v ∂HA, v ∈ H := ae_restrict_mem measH

theorem HA_mem2 : ∀ᵐ p ∂HA.prod HA, p ∈ H ×ˢ H := (Measure.quasiMeasurePreserving_fst.ae HA_mem).and (Measure.quasiMeasurePreserving_snd.ae HA_mem)

end IGBlueprint.Lib.N36_2Fin.Fub
