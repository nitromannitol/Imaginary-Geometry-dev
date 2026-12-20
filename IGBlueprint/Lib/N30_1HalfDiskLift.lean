import IGBlueprint.Lib.N30_1ChartLift
import Mathlib.Topology.ExtendFrom

/-! A regularly retained old bank has a uniquely determined inverse
limit along its entire incident half-disk. Hence a traversal which
touches the bank from that incident side lifts continuously there,
even if its interior visit times accumulate through many intervals. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N30_1HalfDiskLift

/-- A known chart approach through a genuine incident half-disk
identifies the inverse limit on the whole half-disk. -/
theorem tendsto_inverse_halfDisk {A O : Set ℂ} {f g : ℂ → ℂ} {x : ℂ}
    (hK : IsCompact (closure O)) (hx : x ∈ closure O)
    (hf : ContinuousOn f (closure O)) (hfO : MapsTo f O A)
    (hg : ContinuousOn g A) (hgO : MapsTo g A O)
    (hfg : EqOn (f ∘ g) id A) (hgf : EqOn (g ∘ f) id O)
    (hfin : (closure O ∩ f ⁻¹' {f x}).Finite)
    (E : ℂ ≃ₜ ℂ) (hE0 : E 0 = f x) (hEside : E '' (H ∩ D) ⊆ A)
    (hEapp : ∀ᶠ z in 𝓝[O] x, f z ∈ E '' (H ∩ D)) :
    Tendsto (g ∘ E) (𝓝[H ∩ D] 0) (𝓝 x) := by
  let S := H ∩ D
  have : NeBot (𝓝[O] x) := mem_closure_iff_nhdsWithin_neBot.1 hx
  have hback : Tendsto (E.symm ∘ f) (𝓝[O] x) (𝓝[S] 0) := by
    have hnear := E.symm.continuous.continuousAt.tendsto.comp ((hf x hx).mono subset_closure).tendsto
    rw [← hE0,E.symm_apply_apply] at hnear
    rw [nhdsWithin]
    refine le_inf hnear (le_principal_iff.2 (mem_map.2 ?_))
    filter_upwards [hEapp] with z hz
    obtain ⟨u,hu,he⟩ := hz
    change E.symm (f z) ∈ S
    rwa [← he,E.symm_apply_apply]
  have : NeBot (𝓝[S] (0 : ℂ)) := hback.neBot
  have hEm : MapsTo E S A := fun z hz => hEside (mem_image_of_mem E hz)
  have hq : ContinuousOn (g ∘ E) S := hg.comp E.continuous.continuousOn hEm
  have hqK : MapsTo (g ∘ E) S (closure O) := (hgO.comp hEm).mono_right subset_closure
  have hlim : Tendsto (f ∘ (g ∘ E)) (𝓝[S] 0) (𝓝 (f x)) := by
    have h : Tendsto E (𝓝[S] 0) (𝓝 (E 0)) := E.continuous.continuousAt.continuousWithinAt.tendsto
    rw [hE0] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hfg (hEm hz)).symm
  obtain ⟨y,hy,he,ht⟩ := N30_1Lift.tendsto_lift_of_connected_basis hK
    (mem_of_superset self_mem_nhdsWithin hqK) hf hlim hfin (by
      intro U hU
      obtain ⟨r,hr,hsub⟩ := Metric.nhdsWithin_basis_ball.mem_iff.1 hU
      have hS : Convex ℝ S := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
      exact ⟨ball 0 r ∩ S,Metric.nhdsWithin_basis_ball.mem_iff.2 ⟨r,hr,subset_rfl⟩,
        hsub,((convex_ball _ _).inter hS).isPreconnected.image _ (hq.mono inter_subset_right)⟩)
  have hident : ((g ∘ E) ∘ (E.symm ∘ f)) =ᶠ[𝓝[O] x] id := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    change g (E (E.symm (f z))) = z
    rw [E.apply_symm_apply]
    exact hgf hz
  have hyx : y = x := tendsto_nhds_unique ((ht.comp hback).congr' hident) nhdsWithin_le_nhds
  exact hyx ▸ ht

/-- The inverse lift of a traversal converges at a regular tangency
when its nearby interior visits approach through the retained side. -/
theorem tendsto_lift_of_retained_side {X : Type*} {l : Filter X} {w : X → ℂ}
    {g : ℂ → ℂ} {x : ℂ} (E : ℂ ≃ₜ ℂ)
    (h : Tendsto (g ∘ E) (𝓝[H ∩ D] 0) (𝓝 x))
    (hlim : Tendsto w l (𝓝 (E 0))) (hside : ∀ᶠ t in l, w t ∈ E '' (H ∩ D)) :
    Tendsto (g ∘ w) l (𝓝 x) := by
  have hback : Tendsto (E.symm ∘ w) l (𝓝[H ∩ D] 0) := by
    have hnear := E.symm.continuous.continuousAt.tendsto.comp hlim
    rw [E.symm_apply_apply] at hnear
    rw [nhdsWithin]
    refine le_inf hnear (le_principal_iff.2 (mem_map.2 ?_))
    filter_upwards [hside] with t ht
    obtain ⟨u,hu,he⟩ := ht
    change E.symm (w t) ∈ H ∩ D
    rwa [← he,E.symm_apply_apply]
  have heq : ((g ∘ E) ∘ (E.symm ∘ w)) = g ∘ w := by
    funext t
    change g (E (E.symm (w t))) = g (w t)
    rw [E.apply_symm_apply]
  rw [← heq]
  exact h.comp hback

/-- Matching inverse limits on the closure of the visit times give
a continuous extended lift with the same projected traversal.
Injectivity of the traversal is preserved. -/
theorem exists_lift_on_subset_closure {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [RegularSpace Y] [TopologicalSpace Z] [T2Space Z]
    {K : Set Y} {T B : Set X} {v : X → Y} {f : Y → Z} {w : X → Z}
    (hB : B ⊆ closure T) (hK : IsClosed K) (hv : MapsTo v T K) (hvc : ContinuousOn v T) (hf : ContinuousOn f K)
    (hw : ContinuousOn w (closure T)) (hEq : EqOn (f ∘ v) w T)
    (hlim : ∀ t ∈ B, ∃ y, Tendsto v (𝓝[T] t) (𝓝 y))
    (hwi : InjOn w B) :
    ∃ u : X → Y, ContinuousOn u B ∧ MapsTo u B K ∧
      EqOn (f ∘ u) w B ∧ InjOn u B ∧ EqOn u v T := by
  let u := extendFrom T v
  have hu : ContinuousOn u B := continuousOn_extendFrom hB hlim
  have hlim' (t : X) (ht : t ∈ B) : Tendsto v (𝓝[T] t) (𝓝 (u t)) :=
    tendsto_extendFrom (hlim t ht)
  have huK (t : X) (ht : t ∈ B) : u t ∈ K := by
    have : NeBot (𝓝[T] t) := mem_closure_iff_nhdsWithin_neBot.1 (hB ht)
    exact hK.mem_of_tendsto (hlim' t ht) (mem_of_superset self_mem_nhdsWithin hv)
  have he (t : X) (ht : t ∈ B) : f (u t) = w t := by
    have : NeBot (𝓝[T] t) := mem_closure_iff_nhdsWithin_neBot.1 (hB ht)
    have hvt : Tendsto v (𝓝[T] t) (𝓝[K] (u t)) := by
      rw [nhdsWithin]
      exact le_inf (hlim' t ht) (le_principal_iff.2 (mem_map.2 (mem_of_superset self_mem_nhdsWithin hv)))
    have h1 := (hf (u t) (huK t ht)).tendsto.comp hvt
    have h2 := ((hw t (hB ht)).mono subset_closure).tendsto
    exact tendsto_nhds_unique (h1.congr' (mem_of_superset self_mem_nhdsWithin hEq)) h2
  exact ⟨u,hu,huK,he,fun t ht t' ht' h => hwi ht ht' ((he t ht).symm.trans ((congrArg f h).trans (he t' ht'))),extendFrom_extends hvc⟩

/-- Matching inverse limits on the closure of the visit times give
a continuous extended lift with the same projected traversal.
Injectivity of the traversal is preserved. -/
theorem exists_closed_lift {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [RegularSpace Y] [TopologicalSpace Z] [T2Space Z]
    {K : Set Y} {T : Set X} {v : X → Y} {f : Y → Z} {w : X → Z}
    (hK : IsClosed K) (hv : MapsTo v T K) (hvc : ContinuousOn v T) (hf : ContinuousOn f K)
    (hw : ContinuousOn w (closure T)) (hEq : EqOn (f ∘ v) w T)
    (hlim : ∀ t ∈ closure T, ∃ y, Tendsto v (𝓝[T] t) (𝓝 y))
    (hwi : InjOn w (closure T)) :
    ∃ u : X → Y, ContinuousOn u (closure T) ∧ MapsTo u (closure T) K ∧
      EqOn (f ∘ u) w (closure T) ∧ InjOn u (closure T) ∧ EqOn u v T := by
  exact exists_lift_on_subset_closure subset_rfl hK hv hvc hf hw hEq hlim hwi

/-- The inverse of a chart extends to a continuous injective map on
the closure of an entire retained physical half-disk. Each projected
fiber is finite, and the inverse lift has connected images of local
half-disk neighborhoods. -/
theorem exists_inverse_closed_halfDisk {A O : Set ℂ} {f g : ℂ → ℂ}
    (hK : IsCompact (closure O)) (hf : ContinuousOn f (closure O))
    (hg : ContinuousOn g A) (hgO : MapsTo g A O) (hfg : EqOn (f ∘ g) id A)
    (E : ℂ ≃ₜ ℂ) (hEside : E '' (H ∩ D) ⊆ A)
    (hfin : ∀ t ∈ closure (H ∩ D), (closure O ∩ f ⁻¹' {E t}).Finite) :
    ∃ u : ℂ → ℂ, ContinuousOn u (closure (H ∩ D)) ∧
      MapsTo u (closure (H ∩ D)) (closure O) ∧
      EqOn (f ∘ u) E (closure (H ∩ D)) ∧ InjOn u (closure (H ∩ D)) ∧
      EqOn u (g ∘ E) (H ∩ D) := by
  let S := H ∩ D
  let v := g ∘ E
  have hEm : MapsTo E S A := fun z hz => hEside (mem_image_of_mem E hz)
  have hvc : ContinuousOn v S := hg.comp E.continuous.continuousOn hEm
  have hvK : MapsTo v S (closure O) := (hgO.comp hEm).mono_right subset_closure
  have hEq : EqOn (f ∘ v) E S := fun t ht => hfg (hEm ht)
  refine exists_closed_lift isClosed_closure hvK hvc hf E.continuous.continuousOn hEq ?_ E.injective.injOn
  intro t ht
  have : NeBot (𝓝[S] t) := mem_closure_iff_nhdsWithin_neBot.1 ht
  have hlim : Tendsto (f ∘ v) (𝓝[S] t) (𝓝 (E t)) :=
    E.continuous.continuousAt.continuousWithinAt.tendsto.congr'
      (Filter.EventuallyEq.symm (mem_of_superset self_mem_nhdsWithin hEq))
  obtain ⟨y,hy,he,hyLim⟩ := N30_1Lift.tendsto_lift_of_connected_basis hK
    (mem_of_superset self_mem_nhdsWithin hvK) hf hlim (hfin t ht) (by
      intro U hU
      obtain ⟨r,hr,hsub⟩ := Metric.nhdsWithin_basis_ball.mem_iff.1 hU
      have hS : Convex ℝ S := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
      exact ⟨ball t r ∩ S,Metric.nhdsWithin_basis_ball.mem_iff.2 ⟨r,hr,subset_rfl⟩,
        hsub,((convex_ball _ _).inter hS).isPreconnected.image _ (hvc.mono inter_subset_right)⟩)
  exact ⟨y,hyLim⟩


end IGBlueprint.Lib.N30_1HalfDiskLift
