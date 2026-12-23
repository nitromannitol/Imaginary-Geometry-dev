import IGBlueprint.Lib.N36_2FinLnk
import IGBlueprint.Lib.N17_2Rev

/-!
# Node 48.3: a chart of a component up to the boundary

`near_conn`: small connected neighbourhoods in the half-plane. `ext_fib`: a continuous map `T` of the half-plane, whose composition with a map `f` with
countable fibers extends to the boundary, extends to the boundary: the set of limits at a point is connected and is in a fiber.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric

theorem exch_half {x : Sph} (hx : x ∈ half) : exchange x ∈ half := N17_2Raw.mapsTo_exchange_half hx

/-- Small connected neighbourhoods in the half-plane at a point of the plane. -/
theorem near_fin (z : ℂ) {S : Set Sph} (hS : S ∈ 𝓝[half] (pt z)) : ∃ S' ⊆ S, S' ∈ 𝓝[half] (pt z) ∧ IsPreconnected S' := by
  obtain ⟨N, hN, hNS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hS
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hN)
  refine ⟨pt '' (Metric.ball z r ∩ H), ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩; exact hNS ⟨hb hw.1, ⟨w, hw.2, rfl⟩⟩
  · refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨pt '' Metric.ball z r,
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨z, Metric.mem_ball_self hr, rfl⟩, ?_⟩
    rintro _ ⟨⟨w, hw, rfl⟩, ⟨v, hv, e⟩⟩
    exact ⟨w, ⟨hw, OnePoint.coe_injective e ▸ hv⟩, rfl⟩
  · exact ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _ OnePoint.continuous_coe.continuousOn

theorem near_conn (p : Sph) {S : Set Sph} (hS : S ∈ 𝓝[half] p) : ∃ S' ⊆ S, S' ∈ 𝓝[half] p ∧ IsPreconnected S' := by
  induction p using OnePoint.rec with
  | coe z => exact near_fin z hS
  | infty =>
    have hc : Continuous exchange := N17_2Rev.continuous_exchange
    have e0 : exchange (pt 0) = pole := N17_2Ends.exchange_pt_zero
    have e1 : exchange pole = pt 0 := N17_2Ends.exchange_pole
    have t0 : Tendsto exchange (𝓝[half] (pt 0)) (𝓝[half] pole) := by
      have := (hc.tendsto (pt 0)).inf (tendsto_principal_principal.2 fun x (hx : x ∈ half) => exch_half hx)
      rwa [e0] at this
    have t1 : Tendsto exchange (𝓝[half] pole) (𝓝[half] (pt 0)) := by
      have := (hc.tendsto pole).inf (tendsto_principal_principal.2 fun x (hx : x ∈ half) => exch_half hx)
      rwa [e1] at this
    obtain ⟨S', h1, h2, h3⟩ := near_fin 0 (t0 hS)
    refine ⟨exchange '' S', by rintro _ ⟨x, hx, rfl⟩; exact h1 hx, ?_, h3.image _ hc.continuousOn⟩
    refine mem_of_superset (t1 h2) fun x hx => ⟨exchange x, hx, N3_2.exchange_exchange x⟩

/-- **The limit at a point of the closed half-plane.** -/
theorem lim_fib {T f ψ : SphereMap} (hT : ContinuousOn T half) (hm : MapsTo T half (closure half)) (hf : ContinuousOn f (closure half))
    (hψ : ContinuousOn ψ (closure half)) (h : ∀ p ∈ half, f (T p) = ψ p) (hc : ∀ p, {x ∈ closure half | f x = p}.Countable) {p : Sph}
    (hp : p ∈ closure half) : ∃ y, Tendsto T (𝓝[half] p) (𝓝 y) := by
  have hne : NeBot (𝓝[half] p) := mem_closure_iff_nhdsWithin_neBot.1 hp
  have hcl : IsClosed (closure half) := isClosed_closure
  have hev : ∀ᶠ y in map T (𝓝[half] p), y ∈ closure half := by
    filter_upwards [image_mem_map (self_mem_nhdsWithin : half ∈ 𝓝[half] p)] with y hy
    obtain ⟨x, hx, rfl⟩ := hy; exact hm hx
  -- the cluster points are in one fiber
  have hC : {y | ClusterPt y (map T (𝓝[half] p))} ⊆ {x ∈ closure half | f x = ψ p} := fun y hy => by
    have hy1 : y ∈ closure half := by
      by_contra hn
      obtain ⟨x, hx, hx'⟩ := clusterPt_iff_nonempty.1 hy (hcl.isOpen_compl.mem_nhds hn) hev
      exact hx hx'
    refine ⟨hy1, ?_⟩
    have h1 : Tendsto (fun x => f (T x)) (𝓝[half] p) (𝓝 (ψ p)) :=
      ((hψ p hp).tendsto.mono_left (nhdsWithin_mono _ subset_closure)).congr' (by
        filter_upwards [self_mem_nhdsWithin] with x hx using (h x hx).symm)
    have h2 : (𝓝 y ⊓ map T (𝓝[half] p)).NeBot := hy
    have h3 : Tendsto f (𝓝 y ⊓ map T (𝓝[half] p)) (𝓝 (f y)) := by
      refine (hf y hy1).tendsto.mono_left (le_inf inf_le_left (le_principal_iff.2 ?_))
      exact mem_inf_of_right hev
    have h4 : Tendsto f (𝓝 y ⊓ map T (𝓝[half] p)) (𝓝 (ψ p)) := (tendsto_map'_iff.2 h1).mono_left inf_le_right
    exact tendsto_nhds_unique h3 h4
  obtain ⟨y, hy⟩ : ∃ y, ClusterPt y (map T (𝓝[half] p)) := exists_clusterPt_of_compactSpace _
  refine ⟨y, le_nhds_of_unique_clusterPt fun y' hy' => ?_⟩
  by_contra hyy
  -- a sphere which contains no cluster point
  have hd : 0 < dist y' y := dist_pos.2 hyy
  have hcnt : ((fun x => dist x y) '' {y | ClusterPt y (map T (𝓝[half] p))}).Countable := ((hc _).mono hC).image _
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ : (Ioo 0 (dist y' y) \ ((fun x => dist x y) '' {y | ClusterPt y (map T (𝓝[half] p))})).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hn
    exact (Cardinal.Real.Ioo_countable_iff.1 (hcnt.mono hn)).not_gt hd
  have hfr : ∃ᶠ x in map T (𝓝[half] p), x ∈ Metric.sphere y r := by
    intro hev'
    obtain ⟨S, h1, h2, h3⟩ := near_conn p (inter_mem (mem_map.1 hev') self_mem_nhdsWithin)
    have hcon := h3.image T (hT.mono fun x hx => (h1 hx).2)
    obtain ⟨u, hu, hu'⟩ := clusterPt_iff_nonempty.1 hy (Metric.ball_mem_nhds y hr0) (image_mem_map h2)
    have ho : {x | r < dist x y} ∈ 𝓝 y' := (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hr1
    obtain ⟨v, hv, hv'⟩ := clusterPt_iff_nonempty.1 hy' ho (image_mem_map h2)
    obtain ⟨w, ⟨x, hx, rfl⟩, hw⟩ := hcon.intermediate_value hu' hv' (continuous_id.dist continuous_const).continuousOn
      ⟨(Metric.mem_ball.1 hu).le, hv.le⟩
    exact (h1 hx).1 hw
  obtain ⟨w, hw, hw'⟩ := (isCompact_sphere y r).exists_clusterPt_of_frequently hfr
  exact hr ⟨w, hw', hw⟩

/-- **The extension to the boundary.** -/
theorem ext_fib {T f ψ : SphereMap} (hT : ContinuousOn T half) (hm : MapsTo T half (closure half)) (hf : ContinuousOn f (closure half))
    (hψ : ContinuousOn ψ (closure half)) (h : ∀ p ∈ half, f (T p) = ψ p) (hc : ∀ p, {x ∈ closure half | f x = p}.Countable) :
    ContinuousOn (extendFrom half T) (closure half) ∧ EqOn (extendFrom half T) T half ∧ MapsTo (extendFrom half T) (closure half) (closure half) ∧
      ∀ p ∈ closure half, f (extendFrom half T p) = ψ p := by
  have h1 : ContinuousOn (extendFrom half T) (closure half) := continuousOn_extendFrom subset_rfl fun p hp => lim_fib hT hm hf hψ h hc hp
  have h2 : EqOn (extendFrom half T) T half := fun p hp => extendFrom_eq (subset_closure hp) (hT p hp)
  have h3 : MapsTo (extendFrom half T) (closure half) (closure half) := fun p hp => by
    have hne : NeBot (𝓝[half] p) := mem_closure_iff_nhdsWithin_neBot.1 hp
    refine isClosed_closure.mem_of_tendsto ((h1 p hp).tendsto.mono_left (nhdsWithin_mono _ subset_closure)) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [h2 hx]; exact hm hx
  refine ⟨h1, h2, h3, fun p hp => ?_⟩
  have hne : NeBot (𝓝[half] p) := mem_closure_iff_nhdsWithin_neBot.1 hp
  have h4 : ContinuousOn (fun x => f (extendFrom half T x)) (closure half) := hf.comp h1 h3
  refine tendsto_nhds_unique ((h4 p hp).tendsto.mono_left (nhdsWithin_mono _ subset_closure))
    (((hψ p hp).tendsto.mono_left (nhdsWithin_mono _ subset_closure)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [h2 hx, h x hx]

end IGBlueprint.Lib.N48_3Fin
