import IGBlueprint.Lib.N4_6Zip

/-! Node 6.4, interior tips. Boundary limits of a half-plane valued map
from a fibre condition. If the composition with a Loewner inverse boundary
extension converges to a value outside the image of the open half-plane,
and the map is locally bounded, then the map itself converges to a real
point. The cluster set of a map along a filter with preconnected image
basis is preconnected, and the inverse extension has subsingleton
preconnected fibres. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N6_4

open InteractingSLE

/-- The cluster set of a map is preconnected when the filter has arbitrarily
small sets with preconnected image and the map eventually stays in a
compact set. -/
theorem isPreconnected_clusterSet {α β : Type*} [TopologicalSpace β] [T2Space β]
    {l : Filter α} {g : α → β} {K : Set β} (hK : IsCompact K) (hgK : ∀ᶠ x in l, g x ∈ K)
    (hpc : ∀ s ∈ l, ∃ s' ∈ l, s' ⊆ s ∧ IsPreconnected (g '' s')) :
    IsPreconnected {y | MapClusterPt y l g} := by
  set S := {y | MapClusterPt y l g}
  have hSK : S ⊆ K := fun y hy =>
    hK.isClosed.closure_subset ((show MapClusterPt y l g from hy).clusterPt.mem_closure_of_mem K
      (Filter.mem_map.2 hgK))
  have hSc : IsClosed S := isClosed_setOfPred_clusterPt (f := map g l)
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hcov ⟨a,haS,hat⟩ ⟨b,hbS,hbt'⟩
  by_contra hne
  have hdis : Disjoint (S ∩ t) (S ∩ t') := by
    rw [Set.disjoint_iff]
    rintro y ⟨⟨hyS,hyt⟩,⟨-,hyt'⟩⟩
    exact hne ⟨y,hyS,hyt,hyt'⟩
  have hA : IsCompact (S ∩ t) := (hK.of_isClosed_subset hSc hSK).inter_right ht
  have hB : IsCompact (S ∩ t') := (hK.of_isClosed_subset hSc hSK).inter_right ht'
  obtain ⟨U,V,hU,hV,hAU,hBV,hUV⟩ := SeparatedNhds.of_isCompact_isCompact hA hB hdis
  have hev : ∀ᶠ x in l, g x ∈ U ∪ V := by
    by_contra hfr
    rw [not_eventually] at hfr
    have hfr' : ∃ᶠ x in l, g x ∈ K ∩ (U ∪ V)ᶜ :=
      (hfr.and_eventually hgK).mono fun x hx => ⟨hx.2,hx.1⟩
    obtain ⟨y,hy,hyc⟩ := (hK.inter_right (hU.union hV).isClosed_compl).exists_mapClusterPt_of_frequently hfr'
    rcases hcov (show y ∈ S from hyc) with hyt | hyt'
    · exact hy.2 (Or.inl (hAU ⟨hyc,hyt⟩))
    · exact hy.2 (Or.inr (hBV ⟨hyc,hyt'⟩))
  obtain ⟨s',hs',hss',hpre⟩ := hpc {x | g x ∈ U ∪ V} hev
  have hmeet {c : β} (hc : MapClusterPt c l g) {O : Set β} (hO : IsOpen O) (hcO : c ∈ O) :
      (g '' s' ∩ O).Nonempty := by
    obtain ⟨x,hx,hxO⟩ := ((mapClusterPt_iff_frequently.1 hc O (hO.mem_nhds hcO)).and_eventually
      (show ∀ᶠ x in l, x ∈ s' from hs')).exists
    exact ⟨g x,⟨x,hxO,rfl⟩,hx⟩
  have hsub : g '' s' ⊆ U ∪ V := by
    rintro _ ⟨x,hx,rfl⟩
    exact hss' hx
  obtain ⟨z,-,hzU,hzV⟩ := hpre U V hU hV hsub (hmeet (c := a) haS hU (hAU ⟨haS,hat⟩))
    (hmeet (c := b) hbS hV (hBV ⟨hbS,hbt'⟩))
  exact Set.disjoint_left.1 hUV hzU hzV

/-- **Real boundary limit from a Loewner fibre condition.** -/
theorem exists_real_limit_of_fibre {F g : ℂ → ℂ} (hFd : DifferentiableOn ℂ F QuantumZipper.H)
    (hFc : ContinuousOn F QuantumZipper.Hbar) (hFi : InjOn F QuantumZipper.H)
    (hFR : ∀ x : ℂ, x.im = 0 → F x ∉ F '' QuantumZipper.H)
    {u : ℝ} {r : ℝ} (hr : 0 < r)
    (hgc : ContinuousOn g (ball (u : ℂ) r ∩ QuantumZipper.H))
    (hgH : MapsTo g (ball (u : ℂ) r ∩ QuantumZipper.H) QuantumZipper.H)
    {R : ℝ} (hgb : ∀ z ∈ ball (u : ℂ) r ∩ QuantumZipper.H, ‖g z‖ ≤ R)
    {c : ℂ} (hc : c ∉ F '' QuantumZipper.H)
    (hlim : Tendsto (F ∘ g) (𝓝[QuantumZipper.H] (u : ℂ)) (𝓝 c)) :
    ∃ x : ℝ, Tendsto g (𝓝[QuantumZipper.H] (u : ℂ)) (𝓝 (x : ℂ)) := by
  let l := 𝓝[QuantumZipper.H] (u : ℂ)
  have : l.NeBot := IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot u
  let K := closedBall (0 : ℂ) R ∩ QuantumZipper.Hbar
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right QuantumZipper.isClosed_Hbar
  have hball : ball (u : ℂ) r ∩ QuantumZipper.H ∈ l :=
    Filter.inter_mem (nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hr))) self_mem_nhdsWithin
  have hgK : ∀ᶠ z in l, g z ∈ K := by
    filter_upwards [hball] with z hz
    exact ⟨mem_closedBall_zero_iff.2 (hgb z hz),le_of_lt (show 0 < (g z).im from hgH hz)⟩
  have hpc : ∀ s ∈ l, ∃ s' ∈ l, s' ⊆ s ∧ IsPreconnected (g '' s') := by
    intro s hs
    obtain ⟨ε,hε,hεs⟩ := Metric.mem_nhdsWithin_iff.1 hs
    let δ := min ε r
    have hδ : 0 < δ := lt_min hε hr
    refine ⟨ball (u : ℂ) δ ∩ QuantumZipper.H,
      Filter.inter_mem (nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ)))
        self_mem_nhdsWithin,
      (inter_subset_inter (ball_subset_ball (min_le_left _ _)) subset_rfl).trans hεs,?_⟩
    have hconv : IsPreconnected (ball (u : ℂ) δ ∩ QuantumZipper.H) :=
      ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
    exact hconv.image _ (hgc.mono (inter_subset_inter (ball_subset_ball (min_le_right _ _)) subset_rfl))
  have hS := isPreconnected_clusterSet hK hgK hpc
  set S := {y | MapClusterPt y l g}
  have hSK : S ⊆ K := fun y hy =>
    hK.isClosed.closure_subset ((show MapClusterPt y l g from hy).clusterPt.mem_closure_of_mem K
      (Filter.mem_map.2 hgK))
  have hFS : ∀ y ∈ S, F y = c := by
    intro y hy
    have hyH : y ∈ QuantumZipper.Hbar := (hSK hy).2
    have hcl : MapClusterPt (F y) l (F ∘ g) := by
      refine MapClusterPt.tendsto_comp' (f := F) ?_ (show MapClusterPt y l g from hy)
      refine (hFc y hyH).tendsto.mono_left ?_
      refine le_inf inf_le_left ?_
      exact inf_le_right.trans (le_principal_iff.2 (Filter.mem_map.2 (hgK.mono fun z hz => hz.2)))
    exact eq_of_nhds_neBot (hcl.clusterPt.mono hlim)
  have hsub := subsingleton_of_isPreconnected_of_forall_eq hFd hFc hFi hFR hS
    (fun y hy => (hSK hy).2) hFS
  obtain ⟨y,-,hy⟩ := hK.exists_mapClusterPt (f := l) (u := g)
    (le_principal_iff.2 (Filter.mem_map.2 hgK))
  have hlimy : Tendsto g l (𝓝 y) :=
    hK.tendsto_nhds_of_unique_mapClusterPt hgK fun x _ hx =>
      hsub (show x ∈ S from hx) (show y ∈ S from hy)
  have hyim : y.im = 0 := by
    have hyH : 0 ≤ y.im := (hSK (show y ∈ S from hy)).2
    refine le_antisymm (not_lt.1 fun hpos => hc ?_) hyH
    rw [← hFS y hy]
    exact ⟨y,hpos,rfl⟩
  refine ⟨y.re,?_⟩
  have hye : (y.re : ℂ) = y := Complex.ext (by simp) (by simp [hyim])
  rw [hye]
  exact hlimy

end IGBlueprint.Lib.N6_4
