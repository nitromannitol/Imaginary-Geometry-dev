import IGBlueprint.Lib.N46_2FinDefs
import IGBlueprint.Lib.N42_1FinRead
import IGBlueprint.Lib.N4_1Proj

/-!
# Node 46.2: the assembly

`corrected_of`: the corrected statement from the steps. `versioned_of_corrected`: the frozen test for a
measurable version of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint

theorem null_pre {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {h : Ω → X} (hh : AEMeasurable h P)
    {E : Set X} (hE : NullMeasurableSet E (P.map h)) : NullMeasurableSet (h ⁻¹' E) P := by
  have h1 : Measure.QuasiMeasurePreserving (hh.mk h) P (P.map h) :=
    ⟨hh.measurable_mk, by rw [← Measure.map_congr hh.ae_eq_mk]⟩
  refine (hE.preimage h1).congr ?_
  filter_upwards [hh.ae_eq_mk] with x hx
  exact propext (iff_of_eq (congrArg (· ∈ E) hx.symm))

/-- **The assembly.** -/
theorem corrected_of (h1 : AreaStep) (h2 : SightStep) (h3 : TestStep) (h4 : MeanStep) (h6 : RecordStep)
    (h7 : CarryStep) (h8 : DiskStep) : Corrected := by
  intro Ω _ K p P d hp ha ht
  obtain ⟨S, hS, hR⟩ := h2 K p P d hp ha ht
  have hg : p.good := hp.2.2.1
  refine ⟨ha.2.2.2.2.2.2.mono fun x hx => h1 _ _ ha.2.2.2.2.1 hx, fun i => ?_⟩
  obtain ⟨M, hM, hM'⟩ := h4 p hg S hS i
  obtain ⟨a1, a2⟩ := h3 p hg S hS i
  obtain ⟨b1, b2, N, b3, b4⟩ := h7 p P d hg ha.2.1 S hS hR i M a1 a2 hM hM'
  have hv : NullMeasurableSet (d.visited i) P := by
    refine (null_pre ha.2.1.1 (E := S.E i) (by rw [ha.2.1.2]; exact hS.event i)).congr ?_
    filter_upwards [hR] with x hx
    exact propext (hx i).1.symm
  refine ⟨b1, h6 K p P d hp ha ht S hS hR i, b2, N, b3, ?_⟩
  filter_upwards [b4, (ae_restrict_iff'₀ hv).2 (ha.2.2.2.2.2.2.mono fun x hx hv => h8 _ _ ha.2.2.2.2.1 ha.2.2.2.2.2.1 hx i hv)] with x a b
  exact ⟨a.1, b, a.2⟩

/-- Two sigma fields which agree up to null sets have the same conditional expectations. -/
theorem condExp_same {Ω : Type} {J J' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (hJ : J ≤ J') (hJ' : J' ≤ mΩ) (hs : ∀ s, MeasurableSet[J'] s → Known P J s) {f : Ω → ℂ} (hf : Integrable f P) :
    P[f | J] =ᵐ[P] P[f | J'] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq hJ' hf (fun s _ _ => integrable_condExp.integrableOn) (fun s h _ => ?_)
    (stronglyMeasurable_condExp.mono hJ).aestronglyMeasurable
  obtain ⟨t, ht, he⟩ := hs s h
  have h1 : s =ᵐ[P] t := eventuallyEqSet_iff.2 he
  rw [setIntegral_congr_set h1, setIntegral_congr_set h1, setIntegral_condExp (hJ.trans hJ') hf ht]

/-- Sets of a join, one factor of which is known up to null sets. -/
theorem known_sup {Ω : Type} {G J₁ J₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    (hs : ∀ s, MeasurableSet[J₂] s → Known P J₁ s) (s : Set Ω) (h : MeasurableSet[G ⊔ J₂] s) : Known P (G ⊔ J₁) s := by
  let C : MeasurableSpace Ω :=
    { MeasurableSet' := fun A => Known P (G ⊔ J₁) A
      measurableSet_empty := ⟨∅, @MeasurableSet.empty Ω (G ⊔ J₁), .of_forall fun _ => Iff.rfl⟩
      measurableSet_compl := fun A ⟨E, hE, he⟩ => ⟨Eᶜ, hE.compl, he.mono fun x hx => not_congr hx⟩
      measurableSet_iUnion := fun A hA => by
        choose E hE he using hA
        refine ⟨⋃ i, E i, MeasurableSet.iUnion hE, (ae_all_iff.2 he).mono fun x hx => ?_⟩
        simp only [mem_iUnion]
        exact exists_congr hx }
  have h1 : G ⊔ J₂ ≤ C := sup_le (fun A hA => ⟨A, (le_sup_left : G ≤ G ⊔ J₁) _ hA, .of_forall fun _ => Iff.rfl⟩)
    fun A hA => by
      obtain ⟨E, hE, he⟩ := hs A hA
      exact ⟨E, (le_sup_right : J₁ ≤ G ⊔ J₁) _ hE, he⟩
  exact h1 s h

theorem test_int {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → PlaneField}
    (hX : AEMeasurable X P) {n : ℕ} (v : Fin n → PlaneTest) (u : Fin n → ℝ) :
    Integrable (fun ω => cis (∑ i, u i * coefficients v 0 (X ω) i)) P := by
  have h1 : Measurable fun h : PlaneField => cis (∑ i, u i * coefficients v 0 h i) := by
    refine (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).measurable.comp
      (Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp (N4_1.measurable_coefficients v 0)).const_mul _)
  exact Integrable.of_bound (h1.comp_aemeasurable hX).aestronglyMeasurable 1
    (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)

/-- The corrected test gives the frozen test for every measurable version. -/
theorem version_of_test {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (hG : G ≤ mΩ) {h X : Ω → PlaneField} {A : Ω → Set ℂ} (ht : ProjTest G P h 0 A) (hX : Measurable X) (he : X =ᵐ[P] h) :
    ProjectionTest P G X 0 A := by
  intro n v hv u
  dsimp only
  have hr : Measurable (remainder v 0 ∘ X) := (N4_1.measurable_remainder v 0).comp hX
  have e1 : readSigma P (remainder v 0 ∘ h) = readSigma P (remainder v 0 ∘ X) :=
    N42_1Fin.readSigma_congr (he.mono fun x hx => by simp only [Function.comp_apply, hx])
  have h1 : G ⊔ observed (remainder v 0 ∘ X) ≤ G ⊔ readSigma P (remainder v 0 ∘ X) := sup_le_sup_left (fun s hs => by
    obtain ⟨B, hB, rfl⟩ := hs
    exact N42_1Fin.mem_readSigma.2 ⟨hr hB, _, ⟨B, hB, rfl⟩, .of_forall fun _ => Iff.rfl⟩) G
  have h2 : G ⊔ readSigma P (remainder v 0 ∘ X) ≤ mΩ := sup_le hG (N42_1Fin.readSigma_le _)
  have h3 := condExp_same h1 h2 (known_sup fun s hs => (N42_1Fin.mem_readSigma.1 hs).2) (test_int hX.aemeasurable v u)
  have h4 := ht n v hv u
  rw [e1] at h4
  have h5 : P[fun ω => cis (∑ i, u i * coefficients v 0 (h ω) i) | G ⊔ readSigma P (remainder v 0 ∘ X)] =ᵐ[P]
      P[fun ω => cis (∑ i, u i * coefficients v 0 (X ω) i) | G ⊔ readSigma P (remainder v 0 ∘ X)] :=
    condExp_congr_ae (he.mono fun x hx => by simp only [hx])
  filter_upwards [h3, h4, h5] with x a b c hx
  rw [a, ← c]
  exact b hx

theorem versioned_of_corrected (h : Corrected) : Versioned := by
  intro Ω _ K p P d hp ha ht
  have := ha.1
  obtain ⟨h1, h2⟩ := h K p P d hp ha ht
  refine ⟨h1, fun i => ?_⟩
  obtain ⟨a, b, c, e⟩ := h2 i
  have : IsFiniteMeasure (d.event P i) := by unfold ConeVisits.event; infer_instance
  exact ⟨a, b, ⟨a.mk _, a.measurable_mk, a.ae_eq_mk.symm, version_of_test (N42_1Fin.readSigma_le _) c a.measurable_mk
    a.ae_eq_mk.symm⟩, e⟩

end IGBlueprint.Lib.N46_2Fin
