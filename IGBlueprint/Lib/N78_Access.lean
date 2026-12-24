import Mathlib

/-!
Lifting a path through a ring map which is continuous on the closed annulus, when the path may touch
the inner boundary. The path is read at a dense set of times off the boundary; local connectedness
of the domain along the path and fibres without arcs give a continuous lift (lem:singlestub).
-/

set_option autoImplicit false

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Access


/-- A path which is read densely in the open ring lifts to the closed ring. -/
theorem closed_lift {A B : Set ℂ} {X : Type*} [TopologicalSpace X] [T2Space X] {G : ℂ → X}
    (hB : IsCompact B) (hAB : A ⊆ B) (hGc : ContinuousOn G B)
    (hopen : ∀ W, IsOpen W → W ⊆ A → IsOpen (G '' W)) (hA : IsOpen A) (hGinj : InjOn G A)
    {γ : ℝ → X} (hγ : ContinuousOn γ (Icc 0 1)) {Z : Set ℝ} (hZ : Z ⊆ Icc 0 1)
    (hd : Icc (0:ℝ) 1 ⊆ closure Z) (hZG : ∀ t ∈ Z, γ t ∈ G '' A)
    (hfib : ∀ u ∈ Icc (0:ℝ) 1, IsTotallyDisconnected {z | z ∈ B ∧ G z = γ u})
    (hLC : ∀ u ∈ Icc (0:ℝ) 1, ∀ N ∈ 𝓝 (γ u), ∃ C ⊆ N ∩ G '' A, IsPreconnected C ∧
      ∀ᶠ t in 𝓝[Z] u, γ t ∈ C) :
    ∃ q : ℝ → ℂ, ContinuousOn q (Icc 0 1) ∧ (∀ u ∈ Icc (0:ℝ) 1, q u ∈ B ∧ G (q u) = γ u) ∧
      ∀ t ∈ Z, q t ∈ A := by
  classical
  set q₀ : ℝ → ℂ := fun t => Function.invFunOn G A (γ t) with hq₀
  have h0 : ∀ t ∈ Z, q₀ t ∈ A ∧ G (q₀ t) = γ t := fun t ht =>
    Function.invFunOn_pos (show ∃ a ∈ A, G a = γ t from hZG t ht)
  have hne : ∀ u ∈ Icc (0:ℝ) 1, (𝓝[Z] u).NeBot := fun u hu =>
    mem_closure_iff_nhdsWithin_neBot.1 (hd hu)
  have hmapB : ∀ u : ℝ, ∀ᶠ t in 𝓝[Z] u, q₀ t ∈ B := fun u =>
    eventually_mem_nhdsWithin.mono fun t ht => hAB (h0 t ht).1
  have htγ : ∀ u ∈ Icc (0:ℝ) 1, Tendsto γ (𝓝[Z] u) (𝓝 (γ u)) := fun u hu =>
    (hγ u hu).mono_left (nhdsWithin_mono _ hZ)
  have hcl : ∀ u ∈ Icc (0:ℝ) 1, ∀ p, MapClusterPt p (𝓝[Z] u) q₀ → p ∈ B ∧ G p = γ u := by
    intro u hu p hp
    have hpB : p ∈ B := hB.isClosed.mem_of_frequently_of_tendsto
      (b := 𝓝 p ⊓ map q₀ (𝓝[Z] u)) (f := id)
      (by
        have : (𝓝 p ⊓ map q₀ (𝓝[Z] u)).NeBot := hp
        exact (Filter.Eventually.filter_mono inf_le_right
          (show ∀ᶠ z in map q₀ (𝓝[Z] u), z ∈ B from hmapB u)).frequently)
      (tendsto_id'.2 inf_le_left)
    refine ⟨hpB, ?_⟩
    have : (𝓝 p ⊓ map q₀ (𝓝[Z] u)).NeBot := hp
    have h1 : Tendsto G (𝓝 p ⊓ map q₀ (𝓝[Z] u)) (𝓝 (G p)) := by
      refine (hGc p hpB).mono_left (le_inf inf_le_left (inf_le_right.trans ?_))
      exact le_principal_iff.2 (hmapB u)
    have h2 : Tendsto G (𝓝 p ⊓ map q₀ (𝓝[Z] u)) (𝓝 (γ u)) := by
      refine Tendsto.mono_left ?_ inf_le_right
      rw [tendsto_map'_iff]
      refine (htγ u hu).congr' (eventually_mem_nhdsWithin.mono fun t ht => ?_)
      exact (h0 t ht).2.symm
    exact tendsto_nhds_unique h1 h2
  have hlim : ∀ u ∈ Icc (0:ℝ) 1, ∃ p, Tendsto q₀ (𝓝[Z] u) (𝓝 p) := by
    intro u hu
    have := hne u hu
    have hB' : map q₀ (𝓝[Z] u) ≤ 𝓟 B := le_principal_iff.2 (hmapB u)
    obtain ⟨p₁, -, hp₁⟩ := hB.exists_mapClusterPt hB'
    refine ⟨p₁, hB.tendsto_nhds_of_unique_mapClusterPt (hmapB u) fun p₂ _ hp₂ => ?_⟩
    by_contra h12
    set F : Set ℂ := {z | z ∈ B ∧ G z = γ u} with hF
    have hFc : IsCompact F := by
      have : IsClosed F :=
        hGc.preimage_isClosed_of_isClosed hB.isClosed (isClosed_singleton (x := γ u))
      exact hB.of_isClosed_subset this fun z hz => hz.1
    have h1F : p₁ ∈ F := hcl u hu p₁ hp₁
    have h2F : p₂ ∈ F := hcl u hu p₂ hp₂
    have : CompactSpace F := isCompact_iff_compactSpace.1 hFc
    have : TotallyDisconnectedSpace F :=
      totallyDisconnectedSpace_subtype_iff.2 (hfib u hu)
    obtain ⟨U, hU, h1U, h2U⟩ := exists_isClopen_of_totally_separated
      (show (⟨p₁, h1F⟩ : F) ≠ ⟨p₂, h2F⟩ from fun h => h12 (congrArg Subtype.val h).symm)
    have hF1 : IsCompact (Subtype.val '' U) := hU.1.isCompact.image continuous_subtype_val
    have hF2 : IsCompact (Subtype.val '' Uᶜ) :=
      hU.compl.1.isCompact.image continuous_subtype_val
    obtain ⟨O₁, O₂, hO₁, hO₂, hs1, hs2, hdis⟩ := SeparatedNhds.of_isCompact_isCompact hF1 hF2
      (disjoint_image_of_injective Subtype.val_injective disjoint_compl_right)
    have hK : IsCompact (G '' (B \ (O₁ ∪ O₂))) :=
      (hB.diff (hO₁.union hO₂)).image_of_continuousOn (hGc.mono sdiff_subset)
    have hγK : γ u ∉ G '' (B \ (O₁ ∪ O₂)) := by
      rintro ⟨z, ⟨hzB, hzO⟩, hz⟩
      apply hzO
      by_cases h : (⟨z, hzB, hz⟩ : F) ∈ U
      · exact Or.inl (hs1 ⟨_, h, rfl⟩)
      · exact Or.inr (hs2 ⟨_, h, rfl⟩)
    obtain ⟨C, hC, hCc, hCt⟩ := hLC u hu _ (hK.isClosed.isOpen_compl.mem_nhds hγK)
    have hV1 : IsOpen (G '' (A ∩ O₁)) := hopen _ (hA.inter hO₁) inter_subset_left
    have hV2 : IsOpen (G '' (A ∩ O₂)) := hopen _ (hA.inter hO₂) inter_subset_left
    have hsub : C ⊆ G '' (A ∩ O₁) ∪ G '' (A ∩ O₂) := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := (hC hw).2
      have : z ∈ O₁ ∪ O₂ := by
        by_contra h
        exact (hC hw).1 ⟨z, ⟨hAB hz, h⟩, rfl⟩
      rcases this with h | h
      · exact Or.inl ⟨z, ⟨hz, h⟩, rfl⟩
      · exact Or.inr ⟨z, ⟨hz, h⟩, rfl⟩
    have hmeet : ∀ p (O : Set ℂ), IsOpen O → p ∈ O → MapClusterPt p (𝓝[Z] u) q₀ →
        (C ∩ G '' (A ∩ O)).Nonempty := by
      intro p O hO hpO hp
      obtain ⟨t, htO, htC, htZ⟩ := ((mapClusterPt_iff_frequently.1 hp O (hO.mem_nhds hpO)).and_eventually
        (hCt.and eventually_mem_nhdsWithin)).exists
      exact ⟨γ t, htC, q₀ t, ⟨(h0 t htZ).1, htO⟩, (h0 t htZ).2⟩
    have m1 := hmeet p₁ O₁ hO₁ (hs1 ⟨_, h1U, rfl⟩) hp₁
    have m2 := hmeet p₂ O₂ hO₂ (hs2 ⟨_, h2U, rfl⟩) hp₂
    obtain ⟨w, -, ⟨a, ha, e1⟩, ⟨b, hb, e2⟩⟩ := hCc _ _ hV1 hV2 hsub m1 m2
    have : a = b := hGinj ha.1 hb.1 (e1.trans e2.symm)
    exact hdis.le_bot ⟨ha.2, this ▸ hb.2⟩
  choose! q hq using hlim
  have hqZ : ∀ t ∈ Z, q t = q₀ t := by
    intro t ht
    have h1 : Tendsto q₀ (pure t) (𝓝 (q t)) := (hq t (hZ ht)).mono_left (pure_le_nhdsWithin ht)
    exact (tendsto_nhds_unique (tendsto_pure_nhds q₀ t) h1).symm
  have hqF : ∀ u ∈ Icc (0:ℝ) 1, q u ∈ B ∧ G (q u) = γ u := by
    intro u hu
    have := hne u hu
    exact hcl u hu _ (hq u hu).mapClusterPt
  refine ⟨q, fun u hu => ?_, hqF, fun t ht => (hqZ t ht) ▸ (h0 t ht).1⟩
  refine (closed_nhds_basis (q u)).tendsto_right_iff.2 fun V ⟨hV, hVc⟩ => ?_
  have h1 : ∀ᶠ t in 𝓝[Z] u, q₀ t ∈ V := (hq u hu) hV
  obtain ⟨W, hW, huW, h2⟩ := mem_nhdsWithin.1 h1
  refine mem_nhdsWithin.2 ⟨W, hW, huW, fun v hv => ?_⟩
  have := hne v hv.2
  refine hVc.mem_of_tendsto (hq v hv.2) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hv.1), eventually_mem_nhdsWithin]
    with t htW htZ
  exact h2 ⟨htW, htZ⟩

end IGBlueprint.Lib.N78_Access
