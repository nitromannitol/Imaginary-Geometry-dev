import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-! Board-only, Mathlib-only check of the measure-theoretic core of
IGBlueprint/Lib/N23_1ExitTransfer.lean, with the IGBlueprint objects replaced
by abstract parameters:
  R  ↔ PlaneRay,  F ↔ Fld U,  C ↔ PlaneCode,  S ↔ N20_0.planeCont,
  enc/dec ↔ encodePlane/decodePlane,  key ↔ PlaneRay.η,  stop ↔ exitRay V,
  μ ↔ p.rayLaw.
`scratch_ae_map_pred_standard` mirrors the existing N21_2.ae_map_pred_standard
(same statement and proof) and is NOT to be committed. Nothing here is a claim
about IGBlueprint; the actual module is verified separately after the cache refresh. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter

namespace C1Scratch

theorem scratch_ae_map_pred_standard {Ω X : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] [MeasurableSpace X] [MeasurableEq X] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → X} (hf : Measurable f) {p : X → Prop} (h : ∀ᵐ ω ∂P, p (f ω)) :
    ∀ᵐ x ∂P.map f, p x := by
  let E := (toMeasurable P {ω | ¬p (f ω)})ᶜ
  have hE : MeasurableSet E := (measurableSet_toMeasurable _ _).compl
  have hfull : ∀ᵐ ω ∂P, ω ∈ E := by
    rw [ae_iff, show {ω | ω ∉ E} = toMeasurable P {ω | ¬p (f ω)} by ext; simp [E],
      measure_toMeasurable]
    exact ae_iff.1 h
  let κ := condDistrib id f P
  let R : Set (X × Ω) := {z | z.2 ∈ E ∧ f z.2 = z.1}
  have hR : MeasurableSet R :=
    (measurable_snd hE).inter (measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst)
  have hAE : ∀ᵐ z ∂P.map f ⊗ₘ κ, z ∈ R := by
    rw [show P.map f ⊗ₘ κ = P.map (fun ω => (f ω, ω)) from
      compProd_map_condDistrib hf.aemeasurable measurable_id.aemeasurable]
    exact (ae_map_iff (hf.prodMk measurable_id).aemeasurable hR).2 (hfull.mono fun ω hw => ⟨hw, rfl⟩)
  filter_upwards [(Measure.ae_compProd_iff hR).1 hAE] with x hx
  obtain ⟨ω, hω, hfω⟩ := hx.exists
  rw [← hfω]
  by_contra hn
  exact hω (subset_toMeasurable P _ hn)

variable {R F C Y : Type} [MeasurableSpace R] [MeasurableSpace F] [MeasurableSpace C]
  [StandardBorelSpace C] [StandardBorelSpace F]

/-- Generic form of `ae_map_exitPair_standard`. -/
theorem descent {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {enc : R → C} {dec : C → R}
    (henc : Measurable enc) {S : Set R} (hS : MeasurableSet S) (hde : ∀ e ∈ S, dec (enc e) = e)
    {Φ : Ω → R × F} (hΦ : Measurable Φ) (hc : ∀ᵐ ω ∂P, (Φ ω).1 ∈ S)
    {A : R × F → Prop} (hA : ∀ᵐ ω ∂P, A (Φ ω)) : ∀ᵐ x ∂P.map Φ, A x := by
  let E : R × F → C × F := fun x => (enc x.1, x.2)
  let D : C × F → R × F := fun c => (dec c.1, c.2)
  have hE : Measurable E := (henc.comp measurable_fst).prodMk measurable_snd
  have hDE : ∀ x : R × F, x.1 ∈ S → D (E x) = x := fun x hx => Prod.ext (hde _ hx) rfl
  letI : StandardBorelSpace (C × F) := StandardBorelSpace.prod
  have h1 : ∀ᵐ ω ∂P, A (D ((E ∘ Φ) ω)) := by
    filter_upwards [hA, hc] with ω hω hcω
    change A (D (E (Φ ω)))
    rw [hDE _ hcω]
    exact hω
  have h2 := scratch_ae_map_pred_standard (P := P) (f := E ∘ Φ) (p := fun c => A (D c))
    (hE.comp hΦ) h1
  rw [← Measure.map_map hE hΦ] at h2
  have h3 := ae_of_ae_map hE.aemeasurable h2
  have h4 : ∀ᵐ x ∂P.map Φ, x.1 ∈ S :=
    (ae_map_iff hΦ.aemeasurable (hS.preimage measurable_fst)).2 hc
  filter_upwards [h3, h4] with x hx hcx
  change A (D (E x)) at hx
  rwa [hDE x hcx] at hx

/-- Generic form of `StoppedPlaneRep`. -/
def Rep (μ : Measure R) (S : Set R) (key : R → Y) (stop : R → R) (K : Measure (R × F)) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nonempty Ω)
    (P : Measure Ω) (_ : IsProbabilityMeasure P) (Φ : Ω → R × F) (g : Ω → R),
    AEMeasurable Φ P ∧ AEMeasurable g P ∧ K ≪ P.map Φ ∧ P.map g ≪ μ ∧
    ∀ᵐ ω ∂P, (Φ ω).1 ∈ S ∧ key (Φ ω).1 = key (stop (g ω))

/-- Generic form of `StoppedPlaneRep.of_sfinite`. -/
theorem Rep.of_sfinite {μ : Measure R} {S : Set R} {key : R → Y} {stop : R → R}
    {K : Measure (R × F)} {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (ν : Measure Ω) [SFinite ν] [NeZero ν] {Φ : Ω → R × F} {g : Ω → R}
    (hΦ : Measurable Φ) (hg : Measurable g) (hK : K ≪ ν.map Φ) (hgν : ν.map g ≪ μ)
    (hη : ∀ᵐ ω ∂ν, (Φ ω).1 ∈ S ∧ key (Φ ω).1 = key (stop (g ω))) :
    Rep μ S key stop K :=
  ⟨Ω, inferInstance, inferInstance, inferInstance, ν.toFinite, inferInstance, Φ, g,
    hΦ.aemeasurable, hg.aemeasurable,
    hK.trans ((absolutelyContinuous_toFinite ν).map hΦ),
    ((toFinite_absolutelyContinuous ν).map hg).trans hgν,
    (toFinite_absolutelyContinuous ν).ae_le hη⟩

/-- Generic form of `StoppedPlaneRep.of_exists_sfinite`. -/
theorem Rep.of_exists_sfinite {μ : Measure R} {S : Set R} {key : R → Y} {stop : R → R}
    {K : Measure (R × F)}
    (h : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nonempty Ω)
      (ν : Measure Ω) (_ : SFinite ν) (_ : NeZero ν) (Φ : Ω → R × F) (g : Ω → R),
      Measurable Φ ∧ Measurable g ∧ K ≪ ν.map Φ ∧ ν.map g ≪ μ ∧
      ∀ᵐ ω ∂ν, (Φ ω).1 ∈ S ∧ key (Φ ω).1 = key (stop (g ω))) :
    Rep μ S key stop K := by
  obtain ⟨Ω, i₁, i₂, i₃, ν, i₄, i₅, Φ, g, hΦ, hg, hK, hgν, hη⟩ := h
  exact Rep.of_sfinite ν hΦ hg hK hgν hη

/-- Generic form of `StoppedPlaneRep.ae`. -/
theorem Rep.ae {μ : Measure R} {S : Set R} {key : R → Y} {stop : R → R}
    {K : Measure (R × F)} {enc : R → C} {dec : C → R} (henc : Measurable enc)
    (hS : MeasurableSet S) (hde : ∀ e ∈ S, dec (enc e) = e)
    (hK : Rep μ S key stop K) {A : R → Prop}
    (hA : ∀ e e' : R, key e = key e' → A e → A e')
    (hlaw : ∀ᵐ e ∂μ, A (stop e)) : ∀ᵐ x ∂K, A x.1 := by
  obtain ⟨Ω, i₁, i₂, i₃, P, i₄, Φ, g, hΦ, hg, hKP, hgP, hη⟩ := hK
  have hg' : ∀ᵐ ω ∂P, A (stop (g ω)) := ae_of_ae_map hg (hgP.ae_le hlaw)
  have hmap : P.map Φ = P.map (hΦ.mk Φ) := Measure.map_congr hΦ.ae_eq_mk
  have hc : ∀ᵐ ω ∂P, (hΦ.mk Φ ω).1 ∈ S := by
    filter_upwards [hη, hΦ.ae_eq_mk] with ω h he
    rw [← he]
    exact h.1
  have hA' : ∀ᵐ ω ∂P, A (hΦ.mk Φ ω).1 := by
    filter_upwards [hη, hΦ.ae_eq_mk, hg'] with ω h he hω
    rw [← he]
    exact hA _ _ h.2.symm hω
  have h := descent henc hS hde hΦ.measurable_mk hc (A := fun x => A x.1) hA'
  rw [← hmap] at h
  exact hKP.ae_le h

end C1Scratch

#print axioms C1Scratch.descent
#print axioms C1Scratch.Rep.of_exists_sfinite
#print axioms C1Scratch.Rep.ae
