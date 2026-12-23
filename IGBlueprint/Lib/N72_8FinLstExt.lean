import IGBlueprint.Lib.N72_8FinFrhAc
import IGBlueprint.Lib.N69_3FinJhl
import IGBlueprint.Lib.N77_1FinKerJoint

/-!
# Node 72.8, `LandStage`: a held stage from a field which is known in a window

`exists_ext`: `h₀` is a random field in the window `N`. There is a finite measure `P` for the sample with a field `g` of the word `W`, such that `g` agrees with `h₀` in
`N`, and the stage of `g` is held. It is there for almost every sample with `h₀ ∉ B`, where `B` is a null set for the word. No independence is needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Lst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_3Fin (heldS)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The stage of a field with the law of the word, up to null sets, is held. -/
theorem held_const {k : ℝ} (hk : flowing k) {W : Word} (hW : W.ready) {P : Measure (Ω × HField)} [IsFiniteMeasure P] (h : P.map Prod.snd ≪ W.field k) :
    heldLaw k P fun y => heldS k (W, 0) y.2 := by
  have m1 : Measurable fun g : HField => (((W, 0), (sampleStage (k, W, g), g)) : Frh.Bas × (Stage × HField)) := measurable_const.prodMk (Frh.meas_smp k W)
  refine Frh.Hld.held hk (β := Measure.dirac (W, 0)) ⟨(m1.comp measurable_snd).aemeasurable, ae_of_all _ fun _ => hW, ?_⟩
  have e1 : P.map (fun y => Frh.dat (heldS k (W, 0) y.2)) = (P.map Prod.snd).map fun g => (((W, 0), (sampleStage (k, W, g), g)) : Frh.Bas × (Stage × HField)) :=
    (Measure.map_map m1 measurable_snd).symm
  rw [e1]
  refine (h.map m1).trans (Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_)
  rw [Measure.dirac_compProd_apply hA] at h0
  rw [Measure.map_apply m1 hA]
  have e2 : Frh.stg k (W, 0) = (W.field k).map fun g => (sampleStage (k, W, g), g) := rfl
  rw [e2, Measure.map_apply (Frh.meas_smp k W) (measurable_prodMk_left hA)] at h0
  exact h0

theorem exists_ext {k : ℝ} (hk : flowing k) {W : Word} (hW : W.ready) (N : Window) (hπ : Measurable (restrictField N : HField → Fld N))
    {M : Measure Ω} [IsFiniteMeasure M] {h₀ : Ω → Fld N} (hh : AEMeasurable h₀ M) :
    ∃ (P : Measure (Ω × HField)) (B : Set (Fld N)), IsFiniteMeasure P ∧ P.map Prod.fst ≪ M ∧ P.map Prod.snd ≪ W.field k ∧
      heldLaw k P (fun y => heldS k (W, 0) y.2) ∧ MeasurableSet B ∧ (∀ᵐ g ∂W.field k, restrictField N g ∉ B) ∧
      ∀ G : Set (Ω × HField), (∀ᵐ y ∂P, y ∈ G) → ∀ᵐ x ∂M, h₀ x ∉ B → ∃ g, (x, g) ∈ G ∧ restrictField N g = h₀ x := by
  have hp : IsProbabilityMeasure (W.field k) := N7_1F.isProb_word k W
  set μ := W.field k with hμ
  set ν := μ.map (restrictField N : HField → Fld N) with hν
  set κ : Kernel (Fld N) HField := condDistrib id (restrictField N : HField → Fld N) μ with hκ
  have m2 : Measurable fun g : HField => (restrictField N g, g) := hπ.prodMk measurable_id
  have hj : ν ⊗ₘ κ = μ.map fun g => (restrictField N g, g) := compProd_map_condDistrib hπ.aemeasurable aemeasurable_id
  set h₁ := hh.mk h₀ with hh₁
  have m1 : Measurable h₁ := hh.measurable_mk
  obtain ⟨S, hS, hS1, hS2⟩ := Measure.mutuallySingular_singularPart (M.map h₁) ν
  set E := h₁ ⁻¹' S with hE
  have mE : MeasurableSet E := m1 hS
  have hac : (M.restrict E).map h₁ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [Measure.map_apply m1 hA, Measure.restrict_apply (m1 hA)]
    have e1 : M (h₁ ⁻¹' A ∩ E) = (M.map h₁) (A ∩ S) := (Measure.map_apply m1 (hA.inter hS)).symm
    rw [e1, Measure.haveLebesgueDecomposition_add (M.map h₁) ν, Measure.add_apply]
    rw [measure_mono_null inter_subset_right hS1, zero_add]
    exact withDensity_absolutelyContinuous _ _ (measure_mono_null inter_subset_left h0)
  set η : Kernel Ω HField := κ.comap h₁ m1 with hη
  have hsnd : ∀ A : Set HField, MeasurableSet A → μ A = 0 → ∀ᵐ x ∂M.restrict E, η x A = 0 := fun A hA h0 => by
    have h2 : (ν ⊗ₘ κ) (univ ×ˢ A) = 0 := by
      rw [hj, Measure.map_apply m2 (MeasurableSet.univ.prod hA)]
      exact measure_mono_null (fun g hg => hg.2) h0
    rw [Measure.compProd_apply (MeasurableSet.univ.prod hA), lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (MeasurableSet.univ.prod hA))] at h2
    have h3 : ∀ᵐ y ∂ν, κ y A = 0 := h2.mono fun y hy => by simpa using hy
    exact ae_of_ae_map m1.aemeasurable (hac.ae_le h3)
  have hsup : ∀ᵐ x ∂M.restrict E, ∀ᵐ g ∂η x, restrictField N g = h₁ x := by
    have mD : MeasurableSet {q : Fld N × HField | restrictField N q.2 = q.1} := measurableSet_eq_fun (hπ.comp measurable_snd) measurable_fst
    have h2 : ∀ᵐ q ∂ν ⊗ₘ κ, restrictField N q.2 = q.1 := by
      rw [hj]; exact (ae_map_iff m2.aemeasurable mD).2 (ae_of_all _ fun _ => rfl)
    exact ae_of_ae_map m1.aemeasurable (hac.ae_le (Measure.ae_ae_of_ae_compProd h2))
  have a2 : ((M.restrict E) ⊗ₘ η).map Prod.snd ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [Measure.map_apply measurable_snd hA, Measure.compProd_apply (measurable_snd hA)]
    rw [lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (measurable_snd hA))]
    exact hsnd A hA h0
  refine ⟨(M.restrict E) ⊗ₘ η, Sᶜ, inferInstance, ?_, a2, held_const hk hW a2, hS.compl, ?_, fun G hG => ?_⟩
  · have : ((M.restrict E) ⊗ₘ η).map Prod.fst = M.restrict E := Measure.fst_compProd _ _
    rw [this]; exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  · exact (ae_map_iff (p := fun y => y ∉ Sᶜ) hπ.aemeasurable hS.compl.compl).1 (measure_mono_null (fun y hy => not_not.1 hy) hS2)
  · have h2 := (ae_restrict_iff' mE).1 ((Measure.ae_ae_of_ae_compProd hG).and hsup)
    filter_upwards [h2, hh.ae_eq_mk] with x a b hx
    rw [mem_compl_iff, not_not, b] at hx
    obtain ⟨g, h3, h4⟩ := ((a hx).1.and (a hx).2).exists
    exact ⟨g, h3, h4.trans b.symm⟩

end IGBlueprint.Lib.N72_8Fin.Lst
