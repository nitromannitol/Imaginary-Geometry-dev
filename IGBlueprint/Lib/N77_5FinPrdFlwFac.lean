import IGBlueprint.Lib.N77_5FinPrdMix

/-!
# 77.5, the law given the first path: a common factor

`factor`: two random variables which are the same set function of two families with the same law are the same MEASURABLE function of
these families. No measurability of the set function is needed. `indep_rest`: one variable of an independent family and the others.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N77_5FinPrd.Flw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd

variable {Ω Ω' E F : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Ω'] [StandardBorelSpace Ω'] [MeasurableSpace E]
  [MeasurableEq E] [MeasurableSpace F] [StandardBorelSpace F] [Nonempty F] {M : Measure Ω} {M' : Measure Ω'}
  [IsProbabilityMeasure M] [IsProbabilityMeasure M']

/-- The measurable case, with the values of the two conditional laws given `T = t`. -/
theorem factor_meas {T : Ω → E} {T' : Ω' → E} {q : Ω → F} {q' : Ω' → F} (hT : Measurable T) (hT' : Measurable T') (hq : Measurable q)
    (hq' : Measurable q') (hl : M.map T = M'.map T') {G : Ω → Prop} {G' : Ω' → Prop} (hG : ∀ᵐ ω ∂M, G ω) (hG' : ∀ᵐ ω ∂M', G' ω)
    (h : ∀ ω, G ω → ∀ ω', G' ω' → T ω = T' ω' → q ω = q' ω') :
    ∃ g : E → F, Measurable g ∧ (∀ᵐ ω ∂M, q ω = g (T ω)) ∧ ∀ᵐ ω ∂M', q' ω = g (T' ω) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure M
  have : Nonempty Ω' := nonempty_of_isProbabilityMeasure M'
  obtain ⟨e, he⟩ := MeasureTheory.exists_measurableEmbedding_real F
  set ρ := condDistrib id T M
  set ρ' := condDistrib id T' M'
  have k : (M.map T) ⊗ₘ ρ = M.map fun ω => (T ω, ω) := compProd_map_condDistrib hT.aemeasurable aemeasurable_id
  have k' : (M'.map T') ⊗ₘ ρ' = M'.map fun ω => (T' ω, ω) := compProd_map_condDistrib hT'.aemeasurable aemeasurable_id
  have a1 := ae_fibre hT.aemeasurable k (Q := fun t ω => T ω = t ∧ G ω) (hG.mono fun ω h => ⟨rfl, h⟩)
  have a2 := ae_fibre hT'.aemeasurable k' (Q := fun t ω => T' ω = t ∧ G' ω) (hG'.mono fun ω h => ⟨rfl, h⟩)
  rw [← hl] at a2
  set f : E → ℝ := fun t => ∫ ω, e (q ω) ∂ρ t
  have hf : Measurable f := (StronglyMeasurable.integral_kernel_prod_right' (κ := ρ) (f := fun z : E × Ω => e (q z.2))
    (he.measurable.comp (hq.comp measurable_snd)).stronglyMeasurable).measurable
  have hg : Measurable (he.invFun ∘ f) := he.measurable_invFun.comp hf
  have key : ∀ᵐ t ∂M.map T, (∀ᵐ ω ∂ρ t, q ω = (he.invFun ∘ f) t) ∧ ∀ᵐ ω ∂ρ' t, q' ω = (he.invFun ∘ f) t := by
    filter_upwards [a1, a2] with t b1 b2
    obtain ⟨ω₀, c1, c2⟩ := b1.exists
    obtain ⟨ω₁, d1, d2⟩ := b2.exists
    have b3 : ∀ᵐ ω ∂ρ t, q ω = q' ω₁ := b1.mono fun ω hω => h ω hω.2 ω₁ d2 (hω.1.trans d1.symm)
    have b4 : (he.invFun ∘ f) t = q' ω₁ := by
      have : f t = e (q' ω₁) := by
        show ∫ ω, e (q ω) ∂ρ t = _
        rw [integral_congr_ae (g := fun _ => e (q' ω₁)) (b3.mono fun ω hω => by simp only [hω])]
        simp
      rw [Function.comp_apply, this, he.leftInverse_invFun]
    rw [b4]
    refine ⟨b3, b2.mono fun ω hω => ?_⟩
    rw [← h ω₀ c2 ω hω.2 (c1.trans hω.1.symm), h ω₀ c2 ω₁ d2 (c1.trans d1.symm)]
  refine ⟨he.invFun ∘ f, hg, ?_, ?_⟩
  · have m : MeasurableSet {z : E × Ω | q z.2 = (he.invFun ∘ f) z.1} :=
      measurableSet_eq_fun (hq.comp measurable_snd) (hg.comp measurable_fst)
    have := (Measure.ae_compProd_iff (κ := ρ) m).2 (key.mono fun t ht => ht.1)
    rw [k] at this
    exact ae_of_ae_map (hT.prodMk measurable_id).aemeasurable this
  · have m : MeasurableSet {z : E × Ω' | q' z.2 = (he.invFun ∘ f) z.1} :=
      measurableSet_eq_fun (hq'.comp measurable_snd) (hg.comp measurable_fst)
    rw [hl] at key
    have := (Measure.ae_compProd_iff (κ := ρ') m).2 (key.mono fun t ht => ht.2)
    rw [k'] at this
    exact ae_of_ae_map (hT'.prodMk measurable_id).aemeasurable this

/-- **The common factor.** -/
theorem factor {T : Ω → E} {T' : Ω' → E} {q : Ω → F} {q' : Ω' → F} (hT : AEMeasurable T M) (hT' : AEMeasurable T' M')
    (hq : AEMeasurable q M) (hq' : AEMeasurable q' M') (hl : M.map T = M'.map T') {G : Ω → Prop} {G' : Ω' → Prop} (hG : ∀ᵐ ω ∂M, G ω)
    (hG' : ∀ᵐ ω ∂M', G' ω) (h : ∀ ω, G ω → ∀ ω', G' ω' → T ω = T' ω' → q ω = q' ω') :
    ∃ g : E → F, Measurable g ∧ (∀ᵐ ω ∂M, q ω = g (T ω)) ∧ ∀ᵐ ω ∂M', q' ω = g (T' ω) := by
  obtain ⟨g, hg, h1, h2⟩ := factor_meas (M := M) (M' := M') hT.measurable_mk hT'.measurable_mk hq.measurable_mk hq'.measurable_mk
    (by rw [← Measure.map_congr hT.ae_eq_mk, ← Measure.map_congr hT'.ae_eq_mk, hl])
    (G := fun ω => G ω ∧ T ω = hT.mk T ω ∧ q ω = hq.mk q ω) (G' := fun ω => G' ω ∧ T' ω = hT'.mk T' ω ∧ q' ω = hq'.mk q' ω)
    (hG.and (hT.ae_eq_mk.and hq.ae_eq_mk)) (hG'.and (hT'.ae_eq_mk.and hq'.ae_eq_mk))
    fun ω a ω' b e => by
      rw [← a.2.2, ← b.2.2]
      exact h ω a.1 ω' b.1 (by rw [a.2.1, b.2.1, e])
  refine ⟨g, hg, ?_, ?_⟩
  · filter_upwards [h1, hT.ae_eq_mk, hq.ae_eq_mk] with ω a b c
    rw [c, a, b]
  · filter_upwards [h2, hT'.ae_eq_mk, hq'.ae_eq_mk] with ω a b c
    rw [c, a, b]

/-- **One variable and the rest.** -/
theorem indep_rest {Ω ι C : Type} [MeasurableSpace Ω] [Countable ι] [MeasurableSpace C] {M : Measure Ω} {X : ι → Ω → C} (h : iIndepFun X M)
    (hX : ∀ i, AEMeasurable (X i) M) {i₀ : ι} {S : Set ι} (hi : i₀ ∉ S) : IndepFun (X i₀) (fun ω (i : S) => X i ω) M := by
  have h' : iIndepFun (fun i => (hX i).mk (X i)) M := h.congr fun i => (hX i).ae_eq_mk
  have key : IndepFun ((hX i₀).mk (X i₀)) (fun ω (i : S) => (hX i).mk (X i) ω) M := by
    have h1 := indep_iSup_of_disjoint (fun i => (hX i).measurable_mk.comap_le) h'.iIndep (S := {i₀}) (T := S) (disjoint_singleton_left.2 hi)
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h1 ?_) ?_
    · unfold MeasurableSpace.pi
      rw [MeasurableSpace.comap_iSup]
      refine iSup_le fun i => ?_
      rw [MeasurableSpace.comap_comp]
      exact le_iSup₂_of_le (i : ι) i.2 le_rfl
    · exact le_iSup₂_of_le i₀ rfl le_rfl
  refine key.congr (hX i₀).ae_eq_mk.symm ?_
  filter_upwards [ae_all_iff.2 fun i : S => (hX i).ae_eq_mk] with ω hω
  funext i
  exact (hω i).symm

/-- Independence of a countable family from the finite injective subfamilies. -/
theorem indep_of_fin {Ω ι C : Type} [MeasurableSpace Ω] [MeasurableSpace C] {M : Measure Ω} {X : ι → Ω → C}
    (h : ∀ (n : ℕ) (J : Fin n → ι), Function.Injective J → iIndepFun (fun i => X (J i)) M) : iIndepFun X M := by
  refine iIndepFun_iff_finset.2 fun s => ?_
  have h1 := h s.card (fun i => s.equivFin.symm i) (Subtype.val_injective.comp s.equivFin.symm.injective)
  exact iIndepFun.of_precomp (g := s.equivFin.symm) s.equivFin.symm.surjective h1

end IGBlueprint.Lib.N77_5FinPrd.Flw
