import IGBlueprint.Lib.N11_4LineValues
import IGBlueprint.Lib.N46_2FinMeaC
import IGBlueprint.Lib.N77_3FinFac
import MoT.S16C5B
import MoT.S31T

/-!
# 15.B52, part A: gluing over the closed half-plane

* `isComp_line`: a component of the half-plane off a compact set is a component of the complement of that set and the line.
* `glue_on`: the gluing lemma `S16C5.continuous_glue` on a set of the sphere.
* `near_line`: near a point of the closed half-plane off a closed set, the half-plane lies in one component.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint
open scoped Classical

namespace MoT.S15B52

theorem isOpen_half : IsOpen half := Lib.N1_2.isRegion_half.1

theorem half_front {z : Sph} (h : z ∈ half) : z ∉ frontier half := fun h' => by
  rw [isOpen_half.frontier_eq] at h'; exact h'.2 h

theorem front_real (x : ℝ) : realPt x ∈ frontier half := by
  rw [isOpen_half.frontier_eq]; exact Lib.N4_5B.realPt_mem_frontier _

/-! ## The line and a path together -/

/-- The boundary of the half-plane in the sphere is the image of the circle. -/
theorem front_range : ∃ f : OnePoint ℝ → Sph, Continuous f ∧ range f = frontier half := by
  let r : OnePoint ℝ → Sph := OnePoint.map ((↑) : ℝ → ℂ)
  refine ⟨r, OnePoint.continuous_map Complex.continuous_ofReal
    (by simpa only [Filter.coclosedCompact_eq_cocompact] using
      Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact), Subset.antisymm ?_ fun z hz => ?_⟩
  · rintro _ ⟨t, rfl⟩
    induction t using OnePoint.rec with
    | infty =>
      rw [isOpen_half.frontier_eq]
      exact ⟨S16C5.pole_mem, Lib.N1_1.pole_not_mem_half⟩
    | coe t => exact front_real t
  · rw [isOpen_half.frontier_eq] at hz
    rcases Lib.N11_4F.boundary_cases hz.1 hz.2 with rfl | rfl | ⟨s, y, -, rfl⟩
    · exact ⟨((0 : ℝ) : OnePoint ℝ), congrArg pt Complex.ofReal_zero⟩
    · exact ⟨OnePoint.infty, rfl⟩
    · exact ⟨(y : OnePoint ℝ), rfl⟩

theorem locConn_ennreal : LocallyConnectedSpace ENNReal := by
  have : LocallyConnectedSpace (Icc (0 : ℝ) 1) := (isQuotientMap_projIcc (h := zero_le_one' ℝ)).isCoinducing.locallyConnectedSpace
  exact ENNReal.orderIsoUnitIntervalBirational.toHomeomorph.isOpenEmbedding.locallyConnectedSpace

/-- A compact locally connected set, together with the line, is compact and locally connected. -/
theorem line_union {P : Region} (hP : IsCompact P) (hl : LocallyConnectedSpace P) :
    IsCompact (P ∪ frontier half) ∧ LocallyConnectedSpace ↥(P ∪ frontier half) := by
  refine ⟨hP.union isClosed_frontier.isCompact, ?_⟩
  obtain ⟨r, hr, hr'⟩ := front_range
  have := InteractingSLE.locallyConnectedSpace_onePoint_real
  have := isCompact_iff_compactSpace.1 hP
  have := S31T.locallyConnectedSpace_sum (X := P) (Y := OnePoint ℝ)
  have h1 := S31T.locallyConnectedSpace_range_sph ((continuous_subtype_val (p := fun x => x ∈ P)).sumElim hr)
  rwa [Sum.elim_range, Subtype.range_coe, hr'] at h1

/-- A path on a compact interval of times or of lengths. -/
theorem path_conn {X : Type} [TopologicalSpace X] {A : Set X} (hA : IsCompact A) (hl : LocallyConnectedSpace A) {η : X → Sph}
    (h : ContinuousOn η A) : LocallyConnectedSpace (η '' A) := by
  have := isCompact_iff_compactSpace.1 hA
  have h1 := S31T.locallyConnectedSpace_range_sph (continuousOn_iff_continuous_domRestrict.1 h)
  rwa [range_domRestrict] at h1

theorem conn_ennreal {a b : ENNReal} (hab : a ≤ b) : LocallyConnectedSpace (Icc a b) := by
  have := locConn_ennreal
  exact (isQuotientMap_projIcc (h := hab)).isCoinducing.locallyConnectedSpace

theorem conn_unit : LocallyConnectedSpace unitInterval :=
  (isQuotientMap_projIcc (h := zero_le_one' ℝ)).isCoinducing.locallyConnectedSpace

theorem isComp_line {P U : Region} (hU : IsComp (half \ P) U) : IsComp (P ∪ frontier half)ᶜ U := by
  obtain ⟨z, hz, rfl⟩ := hU
  have hsub : half \ P ⊆ (P ∪ frontier half)ᶜ := fun w hw h => h.elim hw.2 (half_front hw.1)
  refine ⟨z, hsub hz, Subset.antisymm (connectedComponentIn_mono z hsub) ?_⟩
  have hzC := mem_connectedComponentIn (hsub hz)
  have hC := connectedComponentIn_subset (P ∪ frontier half)ᶜ z
  have hH : connectedComponentIn (P ∪ frontier half)ᶜ z ⊆ half := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (v := (closure half)ᶜ) isOpen_half isClosed_closure.isOpen_compl
      (Set.disjoint_left.2 fun w h1 h2 => h2 (subset_closure h1)) (fun w hw => ?_) ⟨z, hzC, hz.1⟩
    by_cases h : w ∈ closure half
    · refine .inl (by_contra fun h' => hC hw (.inr ?_))
      rw [isOpen_half.frontier_eq]; exact ⟨h, h'⟩
    · exact .inr h
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hzC fun w hw => ⟨hH hw, fun h => hC hw (.inl h)⟩

/-- The components of the half-plane off a compact locally connected set shrink. -/
theorem small_comps {P : Region} (hP : IsCompact P) (hl : LocallyConnectedSpace P) {ε : ℝ} (hε : 0 < ε) :
    {U | IsComp (half \ P) U ∧ ε < sDiam U}.Finite := by
  obtain ⟨h1, h2⟩ := line_union hP hl
  exact (S31T.finite_large_comps h1 hε).subset fun U hU => ⟨isComp_line hU.1, hU.2⟩

/-! ## The half-plane near a point -/

/-- Near a point of the closed half-plane off a closed set `T` which contains `∞`, the half-plane lies in one component. -/
theorem near_line {T : Region} (hT : IsClosed T) (hp : pole ∈ T) {z : Sph} (hz : z ∈ closure half) (hzT : z ∉ T) :
    ∃ U, IsComp (half \ T) U ∧ z ∈ closure U ∧ ∀ᶠ y in 𝓝 z, y ∈ half → y ∈ U := by
  induction z using OnePoint.rec with
  | infty => exact absurd hp hzT
  | coe ζ =>
    change pt ζ ∈ closure half at hz
    change pt ζ ∉ T at hzT
    have hO : IsOpen (pt ⁻¹' Tᶜ) := hT.isOpen_compl.preimage OnePoint.continuous_coe
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO ζ hzT
    have hN : pt '' Metric.ball ζ ε ∈ 𝓝 (pt ζ) :=
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨ζ, Metric.mem_ball_self hε, rfl⟩
    have hW : IsPreconnected (pt '' (Metric.ball ζ ε ∩ H)) :=
      ((convex_ball ζ ε).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
    have hWA : pt '' (Metric.ball ζ ε ∩ H) ⊆ half \ T := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw.2, rfl⟩, hb hw.1⟩
    have hmem : ∀ y ∈ pt '' Metric.ball ζ ε, y ∈ half → y ∈ pt '' (Metric.ball ζ ε ∩ H) := by
      rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
      obtain rfl : w' = w := OnePoint.coe_injective e
      exact ⟨w', ⟨hw, hw'⟩, rfl⟩
    obtain ⟨y, hy, hyh⟩ := mem_closure_iff_nhds.1 hz _ hN
    have hyW := hmem y hy hyh
    have hev : ∀ᶠ y' in 𝓝 (pt ζ), y' ∈ half → y' ∈ connectedComponentIn (half \ T) y := by
      filter_upwards [hN] with y' hy' hh
      exact hW.subset_connectedComponentIn hyW hWA (hmem y' hy' hh)
    refine ⟨_, ⟨y, hWA hyW, rfl⟩, ?_, hev⟩
    refine mem_closure_iff_nhds.2 fun O hO' => ?_
    obtain ⟨x, hx, hxh⟩ := mem_closure_iff_nhds.1 hz _ (inter_mem hO' hev)
    exact ⟨x, hx.1, hx.2 hxh⟩

/-! ## Gluing -/

attribute [local instance] Lib.CurveBorel.sphMetric

theorem dist_le_closure {G : SphereMap} (hG : ContinuousOn G (closure half)) {v w : Sph} (hv : v ∈ closure half) (hw : w ∈ closure half) :
    dist (G v) (G w) ≤ sDiam (G '' half) := by
  have : (𝓝[half] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hv
  have h1 : Tendsto G (𝓝[half] v) (𝓝 (G v)) := (hG v hv).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
  refine le_of_tendsto (h1.dist tendsto_const_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact S16C5.dist_le_sDiam hG hy hw

/-- **Gluing along a compact seam, on a set `K`** (`S16C5.continuous_glue` with any index set, and with `K` instead of the sphere). -/
theorem glue_on {ι : Type} {K : Region} {c p : ℝ → Sph} (hc : ContinuousOn c unitInterval) (hp : ContinuousOn p unitInterval) {I : Set ι}
    {F G : ι → SphereMap} (hF : ∀ m ∈ I, ContinuousOn (F m) (closure half)) (hG : ∀ m ∈ I, ContinuousOn (G m) (closure half))
    (hcov : ∀ z ∈ K, z ∈ c '' unitInterval ∨ ∃ m ∈ I, z ∈ F m '' closure half) (hb : ∀ m ∈ I, F m (pt 0) ∈ c '' unitInterval)
    (hFs : ∀ ε > 0, {m | m ∈ I ∧ ε < sDiam (F m '' half)}.Finite) (hGs : ∀ ε > 0, {m | m ∈ I ∧ ε < sDiam (G m '' half)}.Finite)
    {Φ : SphereMap} (h1 : ∀ t ∈ unitInterval, Φ (c t) = p t) (h2 : ∀ m ∈ I, ∀ w ∈ closure half, Φ (F m w) = G m w) :
    ContinuousOn Φ K := by
  intro z _
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun V hVK => ?_
  have hV : ↑V ≤ 𝓝 z := hVK.trans nhdsWithin_le_nhds
  have hK : ∀ᶠ y in (V : Filter Sph), y ∈ K := hVK self_mem_nhdsWithin
  have key : ∀ W : Ultrafilter Sph, ↑W ≤ 𝓝 z → c '' unitInterval ∈ W → Tendsto Φ W (𝓝 (Φ z)) := fun W hW hT =>
    S16C5.tendsto_of_compact isCompact_Icc hc hp h1 hW hT
  by_cases hT : c '' unitInterval ∈ V
  · exact key V hV hT
  by_cases hM : ∃ m ∈ I, F m '' closure half ∈ V
  · obtain ⟨m, hm, h⟩ := hM
    exact S16C5.tendsto_of_compact isClosed_closure.isCompact (hF m hm) (hG m hm) (h2 m hm) hV h
  push Not at hM
  let e : Sph → Sph := fun y => if h : ∃ m ∈ I, y ∈ F m '' closure half then F h.choose (pt 0) else y
  have he : ∀ y ∈ K, y ∉ c '' unitInterval → ∃ m ∈ I, y ∈ F m '' closure half ∧ e y = F m (pt 0) := fun y hyK hy => by
    have h := (hcov y hyK).resolve_left hy
    exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2, by simp only [e, dite_eq_left h]⟩
  have hoff : ∀ᶠ y in (V : Filter Sph), y ∉ c '' unitInterval := Ultrafilter.compl_mem_iff_notMem.2 hT
  have hfin : ∀ S : Set ι, S.Finite → S ⊆ I → ∀ᶠ y in (V : Filter Sph), ∀ m ∈ S, y ∉ F m '' closure half := fun S hS hSI =>
    (eventually_all_finite hS).2 fun m hm => Ultrafilter.compl_mem_iff_notMem.2 (hM m (hSI hm))
  have hsmall : ∀ ε > 0, ∀ᶠ y in (V : Filter Sph), dist y (e y) ≤ ε ∧ dist (Φ y) (Φ (e y)) ≤ ε := fun ε hε => by
    filter_upwards [hK, hoff, hfin _ (hFs ε hε) fun m hm => hm.1, hfin _ (hGs ε hε) fun m hm => hm.1] with y hyK hy hy1 hy2
    obtain ⟨m, hm, ⟨w, hw, rfl⟩, hem⟩ := he y hyK hy
    have e1 : sDiam (F m '' half) ≤ ε := not_lt.1 fun h => hy1 m ⟨hm, h⟩ (mem_image_of_mem _ hw)
    have e2 : sDiam (G m '' half) ≤ ε := not_lt.1 fun h => hy2 m ⟨hm, h⟩ (mem_image_of_mem _ hw)
    rw [hem, h2 m hm _ hw, h2 m hm _ S16C5.zero_mem]
    exact ⟨(dist_le_closure (hF m hm) hw S16C5.zero_mem).trans e1, (dist_le_closure (hG m hm) hw S16C5.zero_mem).trans e2⟩
  have d1 : Tendsto (fun y => dist y (e y)) V (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hsmall (ε / 2) (half_pos hε)] with y hy
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg]; linarith [hy.1]
  have d2 : Tendsto (fun y => dist (Φ y) (Φ (e y))) V (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hsmall (ε / 2) (half_pos hε)] with y hy
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg]; linarith [hy.2]
  have hez : Tendsto e V (𝓝 z) := (tendsto_iff_of_dist d1).1 hV
  refine (tendsto_iff_of_dist d2).2 (key (V.map e) hez ?_)
  show ∀ᶠ y in (V : Filter Sph), e y ∈ c '' unitInterval
  filter_upwards [hK, hoff] with y hyK hy
  obtain ⟨m, hm, -, h⟩ := he y hyK hy
  rw [h]; exact hb m hm

end MoT.S15B52
