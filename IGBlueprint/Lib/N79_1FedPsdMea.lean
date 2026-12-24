import IGBlueprint.Lib.N79_1FedPsdPts

/-!
# `PathSide` of node 79.1: almost surely given the wall

`Wallwise.pull`: the property goes over to a space with a map whose law is absolutely continuous. `Wallwise.of_fine`: from a finer condition to the wall; here
each single set `S k` has to be an event, but nothing is asked jointly in `k`. `both_walls`: two walls which are equal can be used together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N79_1FedPsd

variable {Ω Ω' X Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace Ω'] [StandardBorelSpace Ω'] [Nonempty Ω']
  [MeasurableSpace X] [MeasurableSpace Y]

/-- **Change of the space.** -/
theorem Wallwise.pull {P' : Measure Ω'} [IsFiniteMeasure P'] {K : Ω' → X} {S : X → Ω' → Prop} (h : Wallwise P' K S) {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → Ω'} (hf : Measurable f) (hP : P.map f ≪ P') : Wallwise P (fun ω => K (f ω)) fun k ω => S k (f ω) := by
  have hK : AEMeasurable K (P.map f) := h.1.mono_ac hP
  have hKf : AEMeasurable (fun ω => K (f ω)) P := hK.comp_measurable hf
  refine ⟨hKf, ?_⟩
  have e1 : (P.map f).map (fun ω' => (K ω', id ω')) = (P.map fun ω => K (f ω)) ⊗ₘ (condDistrib id (fun ω => K (f ω)) P).map f := by
    rw [AEMeasurable.map_map_of_aemeasurable (hK.prodMk aemeasurable_id) hf.aemeasurable]
    have h1 := compProd_map_condDistrib (μ := P) (X := fun ω => K (f ω)) (Y := id) hKf aemeasurable_id
    rw [Measure.compProd_map hf, h1, AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hKf.prodMk aemeasurable_id)]
    rfl
  have e2 : P'.map (fun ω' => (K ω', id ω')) = P'.map K ⊗ₘ condDistrib id K P' := (compProd_map_condDistrib h.1 aemeasurable_id).symm
  have h3 : (P.map fun ω => K (f ω)) ⊗ₘ (condDistrib id (fun ω => K (f ω)) P).map f ≪ P'.map K ⊗ₘ condDistrib id K P' := by
    rw [← e1, ← e2]
    have h4 := h.1.prodMk (aemeasurable_id (μ := P'))
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [Measure.map_apply_of_aemeasurable (hK.prodMk aemeasurable_id) hA]
    rw [Measure.map_apply_of_aemeasurable h4 hA] at h0
    exact hP h0
  have : IsMarkovKernel ((condDistrib id (fun ω => K (f ω)) P).map f) := Kernel.IsMarkovKernel.map _ hf
  have h5 := h3.kernel_of_compProd
  have h6 : (P.map fun ω => K (f ω)) ≪ P'.map K := Measure.absolutelyContinuous_of_compProd h3
  filter_upwards [h5, h6.ae_le h.2] with k k1 k2
  rw [Kernel.map_apply _ hf] at k1
  exact ae_of_ae_map hf.aemeasurable (k1.ae_le k2)

/-- **From a finer condition to the wall.** -/
theorem Wallwise.of_fine [StandardBorelSpace Y] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → Y} {g : Y → X} (hF : Measurable F) (hg : Measurable g)
    {S : X → Ω → Prop} (hS : ∀ k (μ : Measure Ω) [IsFiniteMeasure μ], NullMeasurableSet {ω | S k ω} μ)
    (h : ∀ᵐ z ∂P.map F, ∀ᵐ ω ∂condDistrib id F P z, S (g z) ω) (hX : MeasurableSet {z : X × X | z.1 = z.2}) : Wallwise P (fun ω => g (F ω)) S := by
  have hgF : Measurable fun ω => g (F ω) := hg.comp hF
  refine ⟨hgF.aemeasurable, ?_⟩
  set ρ := condDistrib F (fun ω => g (F ω)) P with hρ
  set κ := condDistrib id F P with hκ
  -- the law of the fine variable given the wall
  have j1 : (P.map fun ω => g (F ω)) ⊗ₘ ρ = P.map fun ω => (g (F ω), F ω) := compProd_map_condDistrib hgF.aemeasurable hF.aemeasurable
  have j2 : P.map F ⊗ₘ κ = P.map fun ω => (F ω, id ω) := compProd_map_condDistrib hF.aemeasurable aemeasurable_id
  -- the conditional law given the wall is the mixture
  have hmix : ∀ᵐ k ∂P.map (fun ω => g (F ω)), condDistrib id (fun ω => g (F ω)) P k = (κ ∘ₖ ρ) k := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hgF.aemeasurable aemeasurable_id ?_
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.compProd_apply_prod hA hB, Measure.map_apply (hgF.prodMk measurable_id) (hA.prod hB)]
    have h1 : ∫⁻ k in A, (κ ∘ₖ ρ) k B ∂P.map (fun ω => g (F ω)) = ∫⁻ z, A.indicator 1 z.1 * κ z.2 B ∂((P.map fun ω => g (F ω)) ⊗ₘ ρ) := by
      rw [Measure.lintegral_compProd (by
        exact ((measurable_one.indicator hA).comp measurable_fst).mul ((κ.measurable_coe hB).comp measurable_snd)), ← lintegral_indicator hA]
      refine lintegral_congr fun k => ?_
      by_cases hk : k ∈ A
      · simp only [indicator_of_mem hk, Pi.one_apply, one_mul]; exact Kernel.comp_apply' _ _ _ hB
      · simp [indicator_of_notMem hk]
    have h2 : ∫⁻ z, A.indicator 1 z.1 * κ z.2 B ∂((P.map fun ω => g (F ω)) ⊗ₘ ρ) = ∫⁻ z in g ⁻¹' A, κ z B ∂P.map F := by
      have hm : Measurable fun z : X × Y => A.indicator (1 : X → ℝ≥0∞) z.1 * κ z.2 B :=
        ((measurable_one.indicator hA).comp measurable_fst).mul ((κ.measurable_coe hB).comp measurable_snd)
      rw [j1, lintegral_map hm (hgF.prodMk hF),
        ← lintegral_indicator (hg hA), lintegral_map ((κ.measurable_coe hB).indicator (hg hA)) hF]
      refine lintegral_congr fun ω => ?_
      by_cases hk : g (F ω) ∈ A
      · rw [indicator_of_mem (show F ω ∈ g ⁻¹' A from hk)]; simp [indicator_of_mem hk]
      · rw [indicator_of_notMem (show F ω ∉ g ⁻¹' A from hk)]; simp [indicator_of_notMem hk]
    rw [h1, h2, ← Measure.compProd_apply_prod (hg hA) hB, j2, Measure.map_apply (hF.prodMk measurable_id) ((hg hA).prod hB)]
    rfl
  -- the fine variable has the given wall, and is good
  have h7 : ∀ᵐ k ∂P.map (fun ω => g (F ω)), ∀ᵐ z ∂ρ k, k = g z ∧ ∀ᵐ ω ∂κ z, S (g z) ω := by
    refine Measure.ae_ae_of_ae_compProd (p := fun q : X × Y => q.1 = g q.2 ∧ ∀ᵐ ω ∂κ q.2, S (g q.2) ω) ?_
    rw [j1]
    have a1 : ∀ᵐ q ∂P.map fun ω => (g (F ω), F ω), q.1 = g q.2 := by
      refine (ae_map_iff (hgF.prodMk hF).aemeasurable (hX.preimage (measurable_fst.prodMk (hg.comp measurable_snd)))).2 (.of_forall fun ω => rfl)
    have a2 : ∀ᵐ q ∂P.map fun ω => (g (F ω), F ω), ∀ᵐ ω ∂κ q.2, S (g q.2) ω := by
      have h8 : P.map F = (P.map fun ω => (g (F ω), F ω)).map Prod.snd := by rw [Measure.map_map measurable_snd (hgF.prodMk hF)]; rfl
      rw [h8] at h
      exact ae_of_ae_map measurable_snd.aemeasurable h
    exact a1.and a2
  filter_upwards [hmix, h7] with k k1 k2
  rw [k1, Kernel.comp_apply]
  obtain ⟨T, hT, hTm, hTe⟩ := (hS k (Measure.bind (ρ k) κ)).exists_measurable_subset_ae_eq
  have h0 : ∀ᵐ ω ∂Measure.bind (ρ k) κ, S k ω → ω ∈ T := hTe.mono fun ω hω hs => hω.mpr hs
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h0)
  have h9 : ∀ᵐ z ∂ρ k, κ z N = 0 := (lintegral_eq_zero_iff (κ.measurable_coe hNm)).1 (by rwa [← Measure.bind_apply hNm κ.aemeasurable])
  have h10 : Measure.bind (ρ k) κ Tᶜ = 0 := by
    rw [Measure.bind_apply hTm.compl κ.aemeasurable]
    refine (lintegral_eq_zero_iff (κ.measurable_coe hTm.compl)).2 ?_
    filter_upwards [h9, k2] with z z1 ⟨z2, z3⟩
    have h11 : ∀ᵐ ω ∂κ z, ω ∈ T := by
      filter_upwards [z3, measure_eq_zero_iff_ae_notMem.1 z1] with ω w1 w2
      by_contra hn
      exact w2 (hN fun h => hn (h (z2 ▸ w1)))
    exact h11
  exact (measure_eq_zero_iff_ae_notMem.1 h10).mono fun ω hω => hT (not_not.1 hω)

/-- **Two equal walls can be used together.** -/
theorem both_walls {P : Measure Ω} [IsFiniteMeasure P] {K₁ K₂ : Ω → X} {S₁ S₂ : X → Ω → Prop} (h₁ : Wallwise P K₁ S₁) (h₂ : Wallwise P K₂ S₂)
    (hX : MeasurableSet {z : X × X | z.1 = z.2}) {N : Set Ω} (hN : NullMeasurableSet N P)
    (h : ∀ k ω, K₁ ω = k → K₂ ω = k → S₁ k ω → S₂ k ω → ω ∈ N) : ∀ᵐ ω ∂P, K₁ ω = K₂ ω → ω ∈ N := by
  set G : Set Ω := {ω | K₁ ω = K₂ ω} with hG
  have hGm : NullMeasurableSet G P := (h₁.1.prodMk h₂.1).nullMeasurable hX
  have hac : (P.restrict G).map id ≪ P := by rw [Measure.map_id]; exact Measure.restrict_le_self.absolutelyContinuous
  have a₁ := h₁.pull measurable_id hac
  have a₂ := h₂.pull measurable_id hac
  have he : K₁ =ᵐ[P.restrict G] K₂ := ae_restrict_mem₀ hGm
  have hP : ∀ᵐ ω ∂P.restrict G, ω ∈ N := by
    obtain ⟨m1, b1⟩ := a₁
    obtain ⟨m2, b2⟩ := a₂
    simp only [id_eq] at m1 b1 m2 b2
    have e1 : (P.restrict G).map K₁ = (P.restrict G).map K₂ := Measure.map_congr he
    have j1 : (P.restrict G).map K₁ ⊗ₘ condDistrib id K₁ (P.restrict G) = (P.restrict G).map fun ω => (K₁ ω, id ω) := compProd_map_condDistrib m1 aemeasurable_id
    have j2 : (P.restrict G).map K₂ ⊗ₘ condDistrib id K₂ (P.restrict G) = (P.restrict G).map fun ω => (K₂ ω, id ω) := compProd_map_condDistrib m2 aemeasurable_id
    have e2 : ∀ᵐ k ∂(P.restrict G).map K₁, condDistrib id K₁ (P.restrict G) k = condDistrib id K₂ (P.restrict G) k := by
      refine condDistrib_ae_eq_of_measure_eq_compProd m1 aemeasurable_id ?_
      rw [e1, j2]
      exact Measure.map_congr (he.mono fun ω hω => by show (K₁ ω, id ω) = (K₂ ω, id ω); rw [hω])
    have e3 : ∀ᵐ k ∂(P.restrict G).map K₁, ∀ᵐ ω ∂condDistrib id K₁ (P.restrict G) k, k = K₁ ω ∧ K₁ ω = K₂ ω := by
      refine Measure.ae_ae_of_ae_compProd (p := fun q : X × Ω => q.1 = K₁ q.2 ∧ K₁ q.2 = K₂ q.2) ?_
      rw [j1]
      have h5 : ∀ᵐ q ∂(P.restrict G).map fun ω => (K₁ ω, id ω), q.1 = (h₁.1.mk K₁) q.2 :=
        (ae_map_iff (m1.prodMk aemeasurable_id) (hX.preimage (measurable_fst.prodMk (h₁.1.measurable_mk.comp measurable_snd)))).2
          (ae_restrict_of_ae h₁.1.ae_eq_mk)
      have h6 : ((P.restrict G).map fun ω => (K₁ ω, id ω)).map Prod.snd = P.restrict G := by
        rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (m1.prodMk aemeasurable_id)]; exact Measure.map_id
      have h7 : ∀ᵐ ω ∂((P.restrict G).map fun ω => (K₁ ω, id ω)).map Prod.snd, K₁ ω = h₁.1.mk K₁ ω ∧ K₁ ω = K₂ ω := by
        rw [h6]; exact (ae_restrict_of_ae h₁.1.ae_eq_mk).and he
      filter_upwards [h5, ae_of_ae_map measurable_snd.aemeasurable h7] with q q1 q2
      exact ⟨q1.trans q2.1.symm, q2.2⟩
    rw [← e1] at b2
    have b3 : ∀ᵐ k ∂(P.restrict G).map K₁, ∀ᵐ ω ∂condDistrib id K₁ (P.restrict G) k, ω ∈ N := by
      filter_upwards [b1, b2, e2, e3] with k k1 k2 k3 k4
      rw [← k3] at k2
      filter_upwards [k1, k2, k4] with ω w1 w2 w3
      exact h k ω w3.1.symm (w3.2 ▸ w3.1.symm) w1 w2
    have hN' : NullMeasurableSet {q : X × Ω | q.2 ∈ N} ((P.restrict G).map K₁ ⊗ₘ condDistrib id K₁ (P.restrict G)) := by
      rw [j1]
      refine (hN.mono_ac ?_).preimage (f := Prod.snd) ⟨measurable_snd, Measure.AbsolutelyContinuous.rfl⟩
      rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (m1.prodMk aemeasurable_id)]
      exact hac
    obtain ⟨T, hT, hTm, hTe⟩ := hN'.exists_measurable_subset_ae_eq
    have b4 := (Measure.ae_ae_of_ae_compProd (hTe.mono fun q hq (hs : q.2 ∈ N) => (hq.mpr hs : q ∈ T))).and b3
    have b5 : ∀ᵐ q ∂(P.restrict G).map K₁ ⊗ₘ condDistrib id K₁ (P.restrict G), q ∈ T := by
      refine (Measure.ae_compProd_iff hTm).2 ?_
      filter_upwards [b4] with k ⟨k1, k2⟩
      filter_upwards [k1, k2] with ω w1 w2 using w1 w2
    rw [j1] at b5
    exact (ae_of_ae_map (m1.prodMk aemeasurable_id) b5).mono fun ω hω => hT hω
  exact (ae_restrict_iff'₀ hGm).1 hP

end IGBlueprint.Lib.N79_1FedPsd
