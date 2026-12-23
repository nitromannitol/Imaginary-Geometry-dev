import IGBlueprint.Lib.N30_1FinKoebeBoundaryLimit

/-!
# `GoalBoundary` of node 30.1 from `GoalReflect`

A conformal map from a circular domain onto a bounded domain `A` extends continuously to the
closure, if every complementary component of `A` has a chart which does. Every boundary point lies
on the unit circle or on one of the inner circles; a collar of the circle is parametrized by
`ζ ↦ ζ⁻¹` or by `ζ ↦ a + r ζ`, `1 < |ζ| < q`, and `bdry_limit` gives the limit there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N30_1FinKoebe

open IGBlueprint

/-- Near a closed disc a disjoint closed set is not met. -/
theorem bdry_inner {a : ℂ} {r : ℝ} (hr : 0 < r) {T : Set ℂ} (hT : IsClosed T)
    (hd : Disjoint (closedBall a r) T) : ∃ s > 1, ∀ ζ : ℂ, ‖ζ‖ < s → a + r * ζ ∉ T := by
  obtain ⟨δ, hδ, h⟩ := (isCompact_closedBall a r).exists_thickening_subset_open hT.isOpen_compl
    hd.subset_compl_right
  refine ⟨1 + δ / r, by linarith [div_pos hδ hr], fun ζ hζ => h ?_⟩
  rw [thickening_closedBall hδ hr.le, mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real,
    Real.norm_of_nonneg hr.le]
  have := mul_lt_mul_of_pos_left hζ hr
  rw [mul_add, mul_one, mul_div_cancel₀ _ hr.ne'] at this
  linarith

/-- Near the unit circle a compact subset of the disc is not met. -/
theorem bdry_outer {P : Set ℂ} (hP : IsCompact P) (hPD : P ⊆ D) :
    ∃ s > 1, ∀ ζ : ℂ, 0 < ‖ζ‖ → ‖ζ‖ < s → ζ⁻¹ ∉ P := by
  obtain ⟨ρ, ⟨h0, h1⟩, h⟩ := exists_pos_lt_subset_ball one_pos hP.isClosed hPD
  refine ⟨ρ⁻¹, (one_lt_inv₀ h0).2 h1, fun ζ hζ0 hζ hm => ?_⟩
  have h2 := mem_ball_zero_iff.1 (h hm)
  rw [norm_inv] at h2
  exact absurd ((lt_inv_comm₀ hζ0 h0).1 hζ) (not_lt.2 h2.le)

/-- The limit at a boundary point which has a parametrized collar. -/
theorem bdry_param (hR : GoalReflect) {O A : Set ℂ} {φ : ℂ → ℂ} (hO : IsOpen O) (hA : IsOpen A)
    (hφ : DifferentiableOn ℂ φ O) (hb : BijOn φ O A)
    (hG : ∀ C ∈ componentsOf (pt '' A)ᶜ, ∃ G : SphereMap, Extended G disc Cᶜ)
    {q : ℝ} (hq : 1 < q) {m n : ℂ → ℂ} (hmO : MapsTo m (Ann 1 q) O)
    (hmd : DifferentiableOn ℂ m (Ann 1 q)) (hmi : InjOn m (Ann 1 q))
    (hmp : ∀ P, IsCompact P → P ⊆ O → ∃ s > 1, ∀ ζ ∈ Ann 1 q, ‖ζ‖ < s → m ζ ∉ P)
    {x y : ℂ} (hy : ‖y‖ = 1) (hn : Tendsto n (𝓝[O] x) (𝓝[Ann 1 q] y))
    (hmn : ∀ᶠ z in 𝓝[O] x, m (n z) = z) : ∃ w, Tendsto (pt ∘ φ) (𝓝[O] x) (𝓝 w) := by
  let e := QuantumZipper.CA.univalentOPH hO hφ hb.injOn
  have ht : e.target = A := hb.image_eq
  obtain ⟨w, hw⟩ := bdry_limit hR hA hG hq (hφ.comp hmd hmO) (hb.injOn.comp hmi hmO)
    (hb.mapsTo.comp hmO) (fun Q hQ hQA => by
      have hQt : Q ⊆ e.target := ht.symm ▸ hQA
      obtain ⟨s, hs, h⟩ := hmp (e.symm '' Q) (hQ.image_of_continuousOn (e.symm.continuousOn.mono hQt))
        (by rintro _ ⟨z, hz, rfl⟩; exact e.map_target (hQt hz))
      exact ⟨s, hs, fun ζ hζ hζs hm => h ζ hζ hζs ⟨_, hm, e.left_inv (hmO hζ)⟩⟩) hy
  refine ⟨w, (hw.comp hn).congr' ?_⟩
  filter_upwards [hmn] with z hz
  simp only [Function.comp_apply, hz]

theorem bdry_isOpen_circular {O : Set ℂ} (hO : circularDomain O) : IsOpen O := by
  obtain ⟨l, a, r, -, -, rfl⟩ := hO
  exact isOpen_ball.sdiff (isClosed_iUnion_of_finite fun i => isClosed_closedBall)

/-- Limits exist at every point of the closure. -/
theorem bdry_limits (hR : GoalReflect) {O A : Set ℂ} {φ : ℂ → ℂ} (hO : circularDomain O)
    (hA : IsOpen A) (hφ : DifferentiableOn ℂ φ O) (hb : BijOn φ O A)
    (hG : ∀ C ∈ componentsOf (pt '' A)ᶜ, ∃ G : SphereMap, Extended G disc Cᶜ)
    {x : ℂ} (hx : x ∈ closure O) : ∃ w, Tendsto (pt ∘ φ) (𝓝[O] x) (𝓝 w) := by
  have hOo := bdry_isOpen_circular hO
  by_cases hxO : x ∈ O
  · exact ⟨_, (OnePoint.continuous_coe.tendsto _).comp (hφ.continuousOn x hxO)⟩
  obtain ⟨l, a, r, hK, hdis, rfl⟩ := hO
  dsimp only at hK hdis hOo hφ hb hx hxO ⊢
  set O : Set ℂ := D \ ⋃ i, closedBall (a i) (r i) with hOdef
  by_cases hxD : x ∈ D
  · -- an inner circle
    obtain ⟨i, hi⟩ : ∃ i, x ∈ closedBall (a i) (r i) := by
      by_contra h
      exact hxO ⟨hxD, fun h' => h (mem_iUnion.1 h')⟩
    have hr := (hK i).1
    have hrc : (r i : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    have hxi : ‖x - a i‖ = r i := by
      refine le_antisymm (mem_closedBall_iff_norm.1 hi) (not_lt.1 fun h => ?_)
      obtain ⟨z, hz, hzO⟩ := mem_closure_iff.1 hx _ isOpen_ball (mem_ball_iff_norm.2 h)
      exact hzO.2 (mem_iUnion.2 ⟨i, ball_subset_closedBall hz⟩)
    have hT : IsClosed (Dᶜ ∪ ⋃ j : {j // j ≠ i}, closedBall (a j) (r j)) :=
      isOpen_ball.isClosed_compl.union (isClosed_iUnion_of_finite fun j => isClosed_closedBall)
    obtain ⟨q, hq, hqT⟩ := bdry_inner hr hT (by
      rw [disjoint_left]
      rintro z hz (h | h)
      · exact h ((hK i).2 hz)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact (hdis j i j.2).le_bot ⟨hj, hz⟩)
    have hnorm : ∀ ζ : ℂ, ‖a i + r i * ζ - a i‖ = r i * ‖ζ‖ := fun ζ => by
      rw [add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hr.le]
    have hcont : Tendsto (fun z => (z - a i) / r i) (𝓝 x) (𝓝 ((x - a i) / r i)) :=
      ((continuous_id.sub continuous_const).div_const _).tendsto x
    have hndiv : ∀ z : ℂ, ‖(z - a i) / r i‖ = ‖z - a i‖ / r i := fun z => by
      rw [norm_div, norm_real, Real.norm_of_nonneg hr.le]
    have hy : ‖(x - a i) / r i‖ = 1 := by rw [hndiv, hxi, div_self hr.ne']
    refine bdry_param hR hOo hA hφ hb hG hq (m := fun ζ => a i + r i * ζ)
      (n := fun z => (z - a i) / r i) ?_ ?_ ?_ ?_ hy ?_ ?_
    · intro ζ hζ
      have h := hqT ζ hζ.2
      refine ⟨not_not.1 fun h' => h (Or.inl h'), fun h' => ?_⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 h'
      by_cases hji : j = i
      · subst hji
        have h1 := mem_closedBall_iff_norm.1 hj
        rw [hnorm] at h1
        nlinarith [hζ.1]
      · exact h (Or.inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩))
    · exact ((differentiable_id.const_mul _).const_add _).differentiableOn
    · intro ζ _ ξ _ h
      exact mul_left_cancel₀ hrc (add_left_cancel h)
    · intro P hP hPO
      obtain ⟨s, hs, h⟩ := bdry_inner hr hP.isClosed (disjoint_left.2 fun z hz hzP =>
        (hPO hzP).2 (mem_iUnion.2 ⟨i, hz⟩))
      exact ⟨s, hs, fun ζ _ hζ => h ζ hζ⟩
    · refine tendsto_nhdsWithin_iff.2 ⟨hcont.mono_left nhdsWithin_le_nhds, ?_⟩
      have h1 : ∀ᶠ z in 𝓝 x, ‖(z - a i) / r i‖ < q :=
        hcont.norm.eventually (gt_mem_nhds (by rw [hy]; exact hq))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with z hz hzq
      refine ⟨?_, hzq⟩
      rw [hndiv, one_lt_div hr]
      exact not_le.1 fun h => hz.2 (mem_iUnion.2 ⟨i, mem_closedBall_iff_norm.2 h⟩)
    · refine Eventually.of_forall fun z => ?_
      rw [mul_div_cancel₀ _ hrc, add_sub_cancel]
  · -- the unit circle
    have hx1 : ‖x‖ = 1 := by
      refine le_antisymm ?_ (not_lt.1 fun h => hxD (mem_ball_zero_iff.2 h))
      exact mem_closedBall_zero_iff.1 (closure_ball_subset_closedBall
        (closure_mono sdiff_subset hx))
    have hx0 : x ≠ 0 := norm_pos_iff.1 (by rw [hx1]; exact one_pos)
    obtain ⟨q, hq, hqT⟩ := bdry_outer
      (isCompact_iUnion fun i => isCompact_closedBall (a i) (r i)) (iUnion_subset fun i => (hK i).2)
    have hy : ‖x⁻¹‖ = 1 := by rw [norm_inv, hx1, inv_one]
    refine bdry_param hR hOo hA hφ hb hG hq (m := fun ζ => ζ⁻¹) (n := fun z => z⁻¹)
      ?_ ?_ ?_ ?_ hy ?_ ?_
    · intro ζ hζ
      refine ⟨mem_ball_zero_iff.2 ?_, hqT ζ (one_pos.trans hζ.1) hζ.2⟩
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ hζ.1
    · intro ζ hζ
      exact (differentiableAt_inv (norm_pos_iff.1 (one_pos.trans hζ.1))).differentiableWithinAt
    · exact fun ζ _ ξ _ h => inv_injective h
    · intro P hP hPO
      obtain ⟨s, hs, h⟩ := bdry_outer hP (hPO.trans sdiff_subset)
      exact ⟨s, hs, fun ζ hζ hζs => h ζ (one_pos.trans hζ.1) hζs⟩
    · have hcont : Tendsto (fun z : ℂ => z⁻¹) (𝓝 x) (𝓝 x⁻¹) := (continuousAt_inv₀ hx0).tendsto
      refine tendsto_nhdsWithin_iff.2 ⟨hcont.mono_left nhdsWithin_le_nhds, ?_⟩
      have h1 : ∀ᶠ z : ℂ in 𝓝 x, ‖z⁻¹‖ < q :=
        hcont.norm.eventually (gt_mem_nhds (by rw [hy]; exact hq))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1,
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds hx0)] with z hz hzq hz0
      refine ⟨?_, hzq⟩
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.2 hz0)).2 (mem_ball_zero_iff.1 hz.1)
    · exact Eventually.of_forall fun z => inv_inv z

/-- **Boundary extension** of a conformal map from a circular domain. -/
theorem goalBoundary : GoalReflect → GoalBoundary := by
  intro hR O A φ hO hA hAc hAk hφ hb hG
  have hOo := bdry_isOpen_circular hO
  have hOk : IsCompact (closure O) := by
    obtain ⟨l, a, r, -, -, rfl⟩ := hO
    exact (isBounded_ball.subset sdiff_subset).isCompact_closure
  let e := QuantumZipper.CA.univalentOPH hOo hφ hb.injOn
  have hOc : IsConnected O := by
    have h : e.symm '' A = O := by
      have h1 := e.symm.image_source_eq_target
      have h2 : e.target = A := hb.image_eq
      rw [e.symm_source, h2, e.symm_target] at h1
      exact h1
    rw [← h]
    refine hAc.image _ (e.symm.continuousOn.mono ?_)
    exact (hb.image_eq : e.target = A).ge
  let f : SphereMap := fun p => pt (φ (value p))
  have hlim : ∀ p ∈ closure (pt '' O), ∃ w, Tendsto f (𝓝[pt '' O] p) (𝓝 w) := by
    rw [N30_1Chart.closure_pt_image hOk]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw⟩ := bdry_limits hR hO hA hφ hb hG hx
    refine ⟨w, ?_⟩
    have h : map pt (𝓝[O] x) = 𝓝[pt '' O] (pt x) :=
      OnePoint.isOpenEmbedding_coe.isEmbedding.map_nhdsWithin_eq O x
    rw [← h, tendsto_map'_iff]
    exact hw
  have hcont : ContinuousOn (extendFrom (pt '' O) f) (closure (pt '' O)) :=
    continuousOn_extendFrom subset_rfl hlim
  have heq : ∀ x ∈ O, extendFrom (pt '' O) f (pt x) = pt (φ x) := by
    intro x hx
    refine extendFrom_eq (subset_closure (mem_image_of_mem pt hx)) ?_
    have h : map pt (𝓝[O] x) = 𝓝[pt '' O] (pt x) :=
      OnePoint.isOpenEmbedding_coe.isEmbedding.map_nhdsWithin_eq O x
    rw [← h, tendsto_map'_iff]
    exact (OnePoint.continuous_coe.tendsto _).comp (hφ.continuousOn x hx)
  refine ⟨extendFrom (pt '' O) f, ⟨⟨OnePoint.isOpenMap_coe _ hOo,
    hOc.image _ OnePoint.continuous_coe.continuousOn⟩, ⟨OnePoint.isOpenMap_coe _ hA,
    hAc.image _ OnePoint.continuous_coe.continuousOn⟩, ⟨?_, ?_, ?_⟩, hcont.mono subset_closure, ?_⟩,
    hcont⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [heq x hx]
    exact mem_image_of_mem pt (hb.mapsTo hx)
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    rw [heq x hx, heq y hy] at h
    rw [hb.injOn hx hy (OnePoint.coe_injective h)]
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hb.surjOn hw
    exact ⟨pt x, mem_image_of_mem pt hx, heq x hx⟩
  · rintro z ⟨x, hx, hxz⟩ -
    obtain rfl : x = z := OnePoint.coe_injective hxz
    refine (hφ.differentiableAt (hOo.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [hOo.mem_nhds hx] with y hy
    change value (extendFrom (pt '' O) f (pt y)) = φ y
    rw [heq y hy]
    rfl

end IGBlueprint.Lib.N30_1FinKoebe
