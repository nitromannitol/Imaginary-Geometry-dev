import IGBlueprint.Lib.N25_5BankChartInverse
import IGBlueprint.Lib.N4_6FieldRandom
import LQGMetric.Field.StandardBorelRange
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Actual field transport through a chart observed only modulo null
sets. Work on the good fibers and extend the resulting measurable map
from the subtype by Doob–Dynkin. The extension therefore agrees for
all ambient distributions on one full-measure set. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open IGBlueprint LQGMetric

namespace IGBlueprint.Lib.N25_5BankRandomPull

/-- A conformal pullback defined on a subset of the observed parameters
has a jointly measurable version on all parameters. The subset need not
itself be an event of the observation sigma algebra. -/
theorem exists_pullback_on {Ω : Type} [MeasurableSpace Ω] {U V : Window}
    {S : Set Ω} {f : Ω → ℂ → ℂ} {E : Set (Ω × ℂ)} {I : Ω × ℂ → ℂ}
    (hE : MeasurableSet E) (hI : Measurable I)
    (hd : ∀ ω ∈ S, DifferentiableOn ℂ (f ω) (points V))
    (hi : ∀ ω ∈ S, InjOn (f ω) (points V))
    (hm : ∀ ω ∈ S, MapsTo (f ω) (points V) (points U))
    (he : ∀ ω ∈ S, ∀ z, (ω,z) ∈ E ↔ z ∈ f ω '' points V)
    (hinv : ∀ ω ∈ S, ∀ z ∈ points V, I (ω,f ω z) = z) :
    ∃ R : Ω × Fld U → Fld V, Measurable R ∧
      ∀ ω ∈ S, ∀ T : Fld U, R (ω,T) = pullAdd V (f ω) (fun _ => 0) T := by
  let F (ω : S) := f ω.1
  let J (ω : S) (z : ℂ) := I (ω.1,z)
  have hJ (z : ℂ) : Measurable (fun ω : S => J ω z) :=
    hI.comp (measurable_subtype_coe.prodMk measurable_const)
  have hD (z : ℂ) : MeasurableSet {ω : S | z ∈ F ω '' points V} := by
    have h : {ω : S | z ∈ F ω '' points V} = (fun ω : S => (ω.1,z)) ⁻¹' E := by
      ext ω
      exact (he ω.1 ω.2 z).symm
    rw [h]
    exact hE.preimage (measurable_subtype_coe.prodMk measurable_const)
  have hP : Measurable (fun p : S × Fld U => pullAdd V (F p.1) (fun _ => 0) p.2) :=
    N4_6FieldRandom.measurable_pullAdd_family (fun ω => hd ω.1 ω.2) (fun ω => hi ω.1 ω.2)
      (fun ω => hm ω.1 ω.2) (fun _ => continuousOn_const) (fun ω z hz => hinv ω.1 ω.2 z hz)
      hD hJ measurable_const
  let B : Set (Ω × Fld U) := {p | p.1 ∈ S}
  let L (p : B) : S × Fld U := (⟨p.1.1,p.2⟩,p.1.2)
  have hL : Measurable L :=
    ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk (measurable_snd.comp measurable_subtype_coe)
  let c (p : B) := pullAdd V (f p.1.1) (fun _ => 0) p.1.2
  have hc : Measurable c := hP.comp hL
  obtain ⟨R,hR,hRc⟩ := hc.exists_eq_measurable_comp (f := fun p : B => p.1)
  refine ⟨R,hR,fun ω hω T => ?_⟩
  exact (congrFun hRc (⟨(ω,T),hω⟩ : B)).symm

/-- Observed conformal charts admit a jointly observation-measurable actual
field pullback, on one full-measure set for every distribution. -/
theorem exists_recorded_pullback {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {G : MeasurableSpace Ω} {f : Ω → ℂ → ℂ} (hf : letI := mΩ; Recorded P G f)
    {U V : Window} (hc : ∀ᵐ ω ∂P, DifferentiableOn ℂ (f ω) (points V) ∧
      InjOn (f ω) (points V) ∧ MapsTo (f ω) (points V) (points U)) :
    ∃ R : Ω × Fld U → Fld V, Measurable[(G.prod inferInstance)] R ∧
      ∀ᵐ ω ∂P, ∀ T : Fld U, R (ω,T) = pullAdd V (f ω) (fun _ => 0) T := by
  letI := mΩ
  obtain ⟨E,hE,I,hI,hEI⟩ := N25_5BankChartInverse.exists_recorded_chart_inverse hf
    (hc.mono fun _ h => ⟨h.1.continuousOn,h.2.1⟩)
  let S : Set Ω := {ω | (DifferentiableOn ℂ (f ω) (points V) ∧ InjOn (f ω) (points V) ∧
    MapsTo (f ω) (points V) (points U)) ∧ (∀ z, (ω,z) ∈ E ↔ z ∈ f ω '' points V) ∧
      ∀ z ∈ points V, I (ω,f ω z) = z}
  have hS : ∀ᵐ ω ∂P, ω ∈ S := hc.and hEI
  have hex : ∃ R : Ω × Fld U → Fld V, Measurable[(G.prod inferInstance)] R ∧
      ∀ ω ∈ S, ∀ T : Fld U, R (ω,T) = pullAdd V (f ω) (fun _ => 0) T := by
    letI := G
    exact exists_pullback_on hE hI (fun ω hω => hω.1.1) (fun ω hω => hω.1.2.1)
      (fun ω hω => hω.1.2.2) (fun ω hω => hω.2.1) (fun ω hω => hω.2.2)
  obtain ⟨R,hR,he⟩ := hex
  exact ⟨R,hR,hS.mono (fun ω hω => he ω hω)⟩

end IGBlueprint.Lib.N25_5BankRandomPull
