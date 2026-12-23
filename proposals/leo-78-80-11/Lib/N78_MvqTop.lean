import IGBlueprint.Lib.N78_MvaRef

/-!
# Node 78.1, `CornerStep`: limits at the boundary

`lim_of_fibre`: a lift through a map with finite fibre has a limit. `lim_of_inj`: the same where the map is injective on a compact set.
`lim_im`: a bounded lift of a boundary point tends to the real line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Mvq

open IGBlueprint IGBlueprint.Lib

/-- **A lift through a map with finite fibre has a limit.** -/
theorem lim_of_fibre {K : Set Sph} (hK : IsCompact K) {f : Sph → Sph} (hf : ContinuousOn f K) {p : Sph} (hfin : {w | w ∈ K ∧ f w = p}.Finite)
    {μ : ℂ → Sph} (hμ : ContinuousOn μ H) (hm : MapsTo μ H K) {x : ℝ} (hl : Tendsto (fun u => f (μ u)) (𝓝[H] (x : ℂ)) (𝓝 p)) :
    ∃ w ∈ K, f w = p ∧ Tendsto μ (𝓝[H] (x : ℂ)) (𝓝 w) := by
  have hnb := N78_Mva.bot_real' x
  have hKcl := hK.isClosed
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (𝓝[H] (x : ℂ))
  have hUH : ∀ᶠ u in (U : Filter ℂ), u ∈ H := hU self_mem_nhdsWithin
  obtain ⟨w, hw, hUw⟩ := hK.ultrafilter_le_nhds (U.map μ) (le_principal_iff.2 (hUH.mono fun u hu => hm hu))
  have hUw' : Tendsto μ (U : Filter ℂ) (𝓝 w) := hUw
  have hfw : f w = p := tendsto_nhds_unique ((hf w hw).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hUw', hUH.mono fun u hu => hm hu⟩)) (hl.mono_left hU)
  refine ⟨w, hw, hfw, fun O hO => ?_⟩
  -- a neighbourhood whose boundary misses the fibre
  have hS : IsClosed ({v | v ∈ K ∧ f v = p} \ {w}) := (hfin.subset sdiff_subset).isClosed
  obtain ⟨C, hC, hCc, hCs⟩ := exists_mem_nhds_isClosed_subset (inter_mem hO (hS.isOpen_compl.mem_nhds fun h => h.2 rfl))
  have hint : w ∈ interior C := mem_interior_iff_mem_nhds.2 hC
  have hcl : closure (interior C) ⊆ C := closure_minimal interior_subset hCc
  set B := frontier (interior C) ∩ K with hB
  have hBc : IsClosed (f '' B) := ((hK.inter_left isClosed_frontier).image_of_continuousOn (hf.mono inter_subset_right)).isClosed
  have hpB : p ∉ f '' B := by
    rintro ⟨v, ⟨hv, hvK⟩, hvp⟩
    rw [isOpen_interior.frontier_eq] at hv
    exact (hCs (hcl hv.1)).2 ⟨⟨hvK, hvp⟩, fun h => hv.2 (h ▸ hint)⟩
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 (hl.eventually (hBc.isOpen_compl.mem_nhds hpB))
  have hP : IsPreconnected (μ '' (ball (x : ℂ) ε ∩ H)) :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _ (hμ.mono inter_subset_right)
  have hcov : μ '' (ball (x : ℂ) ε ∩ H) ⊆ interior C ∪ (closure (interior C))ᶜ := by
    rintro _ ⟨u, hu, rfl⟩
    by_contra h
    rw [mem_union, not_or, notMem_compl_iff] at h
    exact hεs hu ⟨μ u, ⟨by rw [isOpen_interior.frontier_eq]; exact ⟨h.2, h.1⟩, hm hu.2⟩, rfl⟩
  have hne : (μ '' (ball (x : ℂ) ε ∩ H) ∩ interior C).Nonempty := by
    obtain ⟨u, h1, h2⟩ := ((hUw'.eventually (isOpen_interior.mem_nhds hint)).and
      (hU (inter_mem_nhdsWithin H (ball_mem_nhds (x : ℂ) hε)))).exists
    exact ⟨μ u, ⟨u, ⟨h2.2, h2.1⟩, rfl⟩, h1⟩
  have hsub := hP.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) hcov hne
  refine mem_map.2 ?_
  filter_upwards [inter_mem_nhdsWithin H (ball_mem_nhds (x : ℂ) hε)] with u hu
  exact (hCs (interior_subset (hsub ⟨u, ⟨hu.2, hu.1⟩, rfl⟩))).1

/-- A lift into a compact set on which the map is injective has a limit. -/
theorem lim_of_inj {K : Set ℂ} (hK : IsCompact K) {f : ℂ → ℂ} (hf : ContinuousOn f K) (hi : InjOn f K) {μ : ℂ → ℂ} {l : Filter ℂ} [l.NeBot] {p : ℂ}
    (hm : ∀ᶠ u in l, μ u ∈ K) (hl : Tendsto (fun u => f (μ u)) l (𝓝 p)) : ∃ w ∈ K, f w = p ∧ Tendsto μ l (𝓝 w) := by
  have key : ∀ U : Ultrafilter ℂ, (U : Filter ℂ) ≤ l → ∃ w ∈ K, f w = p ∧ Tendsto μ (U : Filter ℂ) (𝓝 w) := fun U hU => by
    obtain ⟨w, hw, hUw⟩ := hK.ultrafilter_le_nhds (U.map μ) (le_principal_iff.2 (hU hm))
    exact ⟨w, hw, tendsto_nhds_unique ((hf w hw).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hUw, hU hm⟩)) (hl.mono_left hU), hUw⟩
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le l
  obtain ⟨w, hw, hwp, -⟩ := key U hU
  refine ⟨w, hw, hwp, (tendsto_iff_ultrafilter _ _ _).2 fun V hV => ?_⟩
  obtain ⟨w', hw', hwp', h⟩ := key V hV
  rwa [hi hw hw' (hwp.trans hwp'.symm)]

/-- A bounded lift of a point outside tends to the real line. -/
theorem lim_im {K V : Set ℂ} (hK : IsCompact K) (hK0 : ∀ z ∈ K, 0 ≤ z.im) {f : ℂ → ℂ} (hf : ContinuousOn f H) (hV : MapsTo f H V) {μ : ℂ → ℂ}
    {l : Filter ℂ} {p : ℂ} (hp : p ∉ V) (hm : ∀ᶠ u in l, μ u ∈ K) (hl : Tendsto (fun u => f (μ u)) l (𝓝 p)) :
    Tendsto (fun u => (μ u).im) l (𝓝 0) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
  obtain ⟨w, hw, hUw⟩ := hK.ultrafilter_le_nhds (U.map μ) (le_principal_iff.2 (hU hm))
  have hUw' : Tendsto μ (U : Filter ℂ) (𝓝 w) := hUw
  have h0 : w.im = 0 := by
    by_contra h
    have hwH : w ∈ H := lt_of_le_of_ne (hK0 w hw) (Ne.symm h)
    have h1 := tendsto_nhds_unique (((hf.continuousAt (QuantumZipper.isOpen_H.mem_nhds hwH)).tendsto).comp hUw') (hl.mono_left hU)
    exact hp (h1 ▸ hV hwH)
  exact h0 ▸ (Complex.continuous_im.tendsto w).comp hUw'

end IGBlueprint.Lib.N78_Mvq
