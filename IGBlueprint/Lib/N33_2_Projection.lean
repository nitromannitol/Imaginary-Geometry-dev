import IGBlueprint.Lib.N33_2_StoppedIntegral

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 33.2, task 07: the projection test at the stopped past. -/

namespace IGBlueprint.Lib.N33_2

theorem Projection {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]
    (U : Window) (P : Measure Ω) [IsProbabilityMeasure P] (e : Visits Ω Y) (he : e.valid U P)
    (F : Filtration ℝ≥0 mΩ) (hf : e.usual P F) (S : Ω → ℝ≥0∞)
    (hs : IsStoppingTime F S) (hl : ∀ᵐ x ∂P, S x < e.T x) (m : ℂ → ℝ) (h : Ω → Fld U)
    (hh : GFF P h m) (ht : e.tested P h m)
    (hr : Recorded P hs.measurableSpace (e.atTime S)) :
    ProjectionTest P hs.measurableSpace h m (points ∘ e.atTime S) := by
  intro n v hv u J Y
  have hJd : J = hs.measurableSpace ⊔ observed (remainder v m ∘ h) := rfl
  letI : MeasurableSpace Ω := mΩ
  have hhm : Measurable h := hh.2.1
  have hRm : Measurable (remainder v m ∘ h) := (N4_1.measurable_remainder v m).comp hhm
  have hGle : hs.measurableSpace ≤ mΩ := hs.measurableSpace_le
  have hJle : J ≤ mΩ := sup_le hGle hRm.comap_le
  set c := charGaussian 0 (∑ i, (u i)^2) with hc
  set K : Set ℂ := ⋃ i, tsupport (v i : ℂ → ℝ) with hKdef
  have hK : IsCompact K := isCompact_supports v
  obtain ⟨C, hC, hCae⟩ := hr.2 _ (CompactWindow K hK)
  have hCm : MeasurableSet C := hGle _ hC
  have hYi : Integrable Y P := integrable_character hhm m v u P
  have hfi : Integrable (fun x => Y x - c) P := hYi.sub (integrable_const c)
  set g : Ω → ℂ := C.indicator (fun x => Y x - c) with hg
  have hgi : Integrable g P := hfi.indicator hCm
  have hrect : ∀ D : Set Ω, MeasurableSet[hs.measurableSpace] D → ∀ A : Set (Fld U),
      MeasurableSet A → ∫ x in D ∩ (remainder v m ∘ h) ⁻¹' A, g x ∂P = 0 := by
    intro D hD A hA
    have hDm : MeasurableSet D := hGle _ hD
    have hRA : MeasurableSet (D ∩ (remainder v m ∘ h) ⁻¹' A) := hDm.inter (hA.preimage hRm)
    rw [hg, setIntegral_indicator hCm]
    have hset : (D ∩ (remainder v m ∘ h) ⁻¹' A ∩ C : Set Ω) =ᵐ[P]
        ({x | x ∈ D ∧ remainder v m (h x) ∈ A ∧
          (∀ i, tsupport (v i) ⊆ points (e.atTime S x))} : Set Ω) := by
      refine eventuallyEq_set.2 (hCae.mono fun x hx => ?_)
      have hx' : K ⊆ points (e.atTime S x) ↔ x ∈ C := hx
      simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, Function.comp_apply]
      rw [← hx', hKdef, iUnion_subset_iff, and_assoc]
    rw [setIntegral_congr_set hset]
    exact StoppedIntegral U P e he F hf S hs hl m h hh ht n v hv u D hD A hA
  have htot : ∫ x, g x ∂P = 0 := by
    have := hrect univ MeasurableSet.univ univ MeasurableSet.univ
    simpa using this
  have hall : ∀ s, MeasurableSet[J] s → ∫ x in s, g x ∂P = 0 := by
    let R : Set (Set Ω) := {s | ∃ D, MeasurableSet[hs.measurableSpace] D ∧
      ∃ A : Set (Fld U), MeasurableSet A ∧ s = D ∩ (remainder v m ∘ h) ⁻¹' A}
    have hgen : J = MeasurableSpace.generateFrom R := by
      refine le_antisymm (sup_le (fun D hD => ?_) fun s hsA => ?_)
        (MeasurableSpace.generateFrom_le ?_)
      · exact MeasurableSpace.measurableSet_generateFrom
          ⟨D, hD, univ, MeasurableSet.univ, by simp⟩
      · obtain ⟨A, hA, rfl⟩ := hsA
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨univ, MeasurableSet.univ, A, hA, by simp⟩
      · rintro _ ⟨D, hD, A, hA, rfl⟩
        exact MeasurableSet.inter ((le_sup_left : hs.measurableSpace ≤ J) _ hD)
          ((le_sup_right : observed (remainder v m ∘ h) ≤ J) _ ⟨A, hA, rfl⟩)
    have hpi : IsPiSystem R := by
      rintro _ ⟨D, hD, A, hA, rfl⟩ _ ⟨D', hD', A', hA', rfl⟩ -
      refine ⟨D ∩ D', hD.inter hD', A ∩ A', hA.inter hA', ?_⟩
      rw [preimage_inter]
      exact inter_inter_inter_comm _ _ _ _
    intro s hsJ
    refine MeasurableSpace.induction_on_inter (m := J)
      (C := fun s _ => ∫ x in s, g x ∂P = 0) hgen hpi (by simp) ?_ ?_ ?_ s hsJ
    · rintro _ ⟨D, hD, A, hA, rfl⟩
      exact hrect D hD A hA
    · intro t htm ih
      have := integral_add_compl (hJle _ htm) hgi
      rw [ih, htot, zero_add] at this
      exact this
    · intro f hdisj hfm ih
      rw [integral_iUnion (fun i => hJle _ (hfm i)) hdisj hgi.integrableOn]
      simp [ih]
  have h0 : (0 : Ω → ℂ) =ᵐ[P] P[g|J] :=
    ae_eq_condExp_of_forall_setIntegral_eq hJle hgi (fun _ _ _ => integrableOn_zero)
      (fun s hsJ _ => by rw [hall s hsJ]; simp) aestronglyMeasurable_zero
  have hCJ : MeasurableSet[J] C := (le_sup_left : hs.measurableSpace ≤ J) _ hC
  have h1 : P[g|J] =ᵐ[P] C.indicator (P[fun x => Y x - c|J]) := condExp_indicator hfi hCJ
  have h2 : P[fun x => Y x - c|J] =ᵐ[P] fun x => (P[Y|J]) x - c := by
    refine (condExp_sub hYi (integrable_const c) J).trans (.of_forall fun x => ?_)
    simp only [Pi.sub_apply, condExp_const hJle]
  filter_upwards [h0, h1, h2, hCae] with x a b d hx hsupp
  have hx' : K ⊆ points (e.atTime S x) ↔ x ∈ C := hx
  have hxC : x ∈ C := hx'.1 (by rw [hKdef]; exact iUnion_subset hsupp)
  rw [b, indicator_of_mem hxC, d] at a
  exact sub_eq_zero.1 a.symm

end IGBlueprint.Lib.N33_2
