import IGBlueprint.Lib.N4_1Cut

/-! The first edge visit or finite terminal lifetime of a generated
reference trace is a positive finite closed record in the cap. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint InteractingSLE QuantumZipper

theorem relative_cap_stay {C E : Set ℂ} (hC : IsClosed C)
    (hloc : ∀ z∈C, z∉E → ∃ ε>0, ball z ε∩Hbar⊆C)
    {η : ℝ≥0 → ℂ} (hc : Continuous η) (h0 : η 0∈C) (hH : ∀ t, η t∈Hbar)
    {T : ℝ≥0} (hbefore : ∀ t<T, η t∉E) : ∀ t≤T, η t∈C := by
  let U := ⋃₀ {V : Set ℂ | IsOpen V ∧ V∩Hbar⊆C}
  have hU : IsOpen U := isOpen_sUnion fun V hV => hV.1
  have hUC : U∩Hbar⊆C := by
    rintro z ⟨⟨V,hV,hz⟩,hzH⟩
    exact hV.2 ⟨hz,hzH⟩
  let S := η '' Ico 0 T
  have hS : IsPreconnected S := isPreconnected_Ico.image _ hc.continuousOn
  have hsub : S⊆U∪Cᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    by_cases h : η t∈C
    · obtain ⟨ε,hε,hb⟩ := hloc _ h (hbefore _ ht.2)
      exact Or.inl ⟨ball (η t) ε,⟨isOpen_ball,hb⟩,mem_ball_self hε⟩
    · exact Or.inr h
  have hd : S∩(U∩Cᶜ)=∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    rintro _ ⟨⟨t,ht,rfl⟩,hu,hnot⟩
    exact hnot (hUC ⟨hu,hH t⟩)
  intro t ht
  rcases eq_or_lt_of_le (bot_le : (0:ℝ≥0)≤T) with hT|hT
  · rw [← hT] at ht
    rwa [le_antisymm ht bot_le]
  have hSC : S⊆C := by
    rcases (isPreconnected_iff_subset_of_disjoint.1 hS) U Cᶜ hU hC.isOpen_compl hsub hd with h|h
    · rintro _ ⟨u,hu,rfl⟩
      exact hUC ⟨h ⟨u,hu,rfl⟩,hH u⟩
    · exact (h ⟨0,⟨bot_le,hT⟩,rfl⟩ h0).elim
  rcases eq_or_lt_of_le ht with he|hlt
  · have hcl : T∈closure (Ico (0:ℝ≥0) T) := by rw [closure_Ico (show (0:ℝ≥0)≠T from hT.ne)]; exact ⟨bot_le,le_rfl⟩
    exact he ▸ closure_minimal hSC hC (image_closure_subset_closure_image hc ⟨T,hcl,rfl⟩)
  · exact hSC ⟨t,⟨bot_le,hlt⟩,rfl⟩

theorem finite_reference_cap_stop {C E : Set ℂ} (hC : IsCompact C) (hE : IsClosed E)
    (h0 : (0:ℂ)∈C) (h0E : (0:ℂ)∉E)
    (hloc : ∀ z∈C, z∉E → ∃ ε>0, ball z ε∩Hbar⊆C)
    {b : Stage} (hb : b.generated) (hpos : 0<b.life) :
    ∃ T : ℝ≥0, 0<T ∧ (T:ℝ≥0∞)≤b.life ∧ (∀ t<T, b.η t∉E) ∧
      ((T:ℝ≥0∞)=b.life ∨ b.η T∈E) ∧ b.η '' Icc 0 T⊆C := by
  have hηc := N4_3Start.eta_continuous hb
  have hη0 : b.η 0∈C := hb.1.1.symm ▸ h0
  have hη0E : b.η 0∉E := hb.1.1.symm ▸ h0E
  have hηH : ∀ t, b.η t∈Hbar := fun t => im_nonneg hb t
  have hstay {T : ℝ≥0} (hbefore : ∀ t<T, b.η t∉E) : b.η '' Icc 0 T⊆C := by
    rintro _ ⟨t,ht,rfl⟩
    exact relative_cap_stay hC.isClosed hloc hηc hη0 hηH hbefore t ht.2
  let Z := {t : ℝ≥0 | b.η t∈E}
  have hZ : IsClosed Z := hE.preimage hηc
  by_cases he : ∃ t : ℝ≥0, (t:ℝ≥0∞)<b.life ∧ b.η t∈E
  · obtain ⟨t,ht,hmem⟩ := he
    let T := sInf Z
    have hZne : Z.Nonempty := ⟨t,hmem⟩
    have hT : T∈Z := hZ.csInf_mem hZne (OrderBot.bddBelow Z)
    have hmin (u : ℝ≥0) (hu : u∈Z) : T≤u := csInf_le (OrderBot.bddBelow Z) hu
    have hTpos : 0<T := pos_iff_ne_zero.2 (fun h => hη0E (h ▸ hT))
    have hTl : (T:ℝ≥0∞)≤b.life := (ENNReal.coe_le_coe.2 (hmin t hmem)).trans ht.le
    have hb' : ∀ u<T, b.η u∉E := fun u hu hE => hu.not_ge (hmin u hE)
    exact ⟨T,hTpos,hTl,hb',Or.inr hT,hstay hb'⟩
  · push_neg at he
    have hl : b.life≠⊤ := by
      intro ht
      have hall (t : ℝ≥0) : b.η t∈C := by
        have h := hstay (T := t) (fun u _ => he u (ht ▸ ENNReal.coe_lt_top))
        exact h ⟨t,⟨bot_le,le_rfl⟩,rfl⟩
      have hlim := hb.2.2.2 ht
      have hclosed : IsClosed (pt '' C) := (hC.image OnePoint.continuous_coe).isClosed
      have hp := hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall fun t => ⟨b.η t,hall t,rfl⟩)
      obtain ⟨z,hz,hp⟩ := hp
      exact OnePoint.coe_ne_infty z hp
    let T := b.life.toNNReal
    have hT : 0<T := ENNReal.toNNReal_pos hpos.ne' hl
    have hTl : (T:ℝ≥0∞)=b.life := ENNReal.coe_toNNReal hl
    have hb' : ∀ u<T, b.η u∉E := fun u hu => he u (hTl ▸ ENNReal.coe_lt_coe.2 hu)
    exact ⟨T,hT,hTl.le,hb',Or.inl hTl,hstay hb'⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.finite_reference_cap_stop
