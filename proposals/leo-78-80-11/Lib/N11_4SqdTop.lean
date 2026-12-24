import IGBlueprint.Lib.N11_4SqdCut

/-! # Node 11.4, the middle of a walk: the chart of the new chord in the chart of the old one

`Top`: `h` is the chart of the new chord read in the chart of the old one. It is a chart of `cutPart`, injective up to the line. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw

variable {far : Bool} {N : ℕ} {B δ : ℝ} {g : ℂ → Sph} {E : Comparison 1} {L : ℂ → Sph} {h : SphereMap}

/-- `h` is the chart of the new chord, read in the chart of the old one. -/
structure Top (E : Comparison 1) (L : ℂ → Sph) (h : SphereMap) : Prop where
  pic : EqOn (E.before.d.f ∘ h) E.alt.d.f (closure half)
  ext : Extended h half (cutPart E L)
  inj : InjOn h (closure half)
  core : EqOn (h ∘ E.alt.core) E.before.core (closure half)

/-- The bounds of the core. -/
theorem core_facts (hv : Comparison.validW E N B δ) (t : Bool) : ContinuousOn (E.A t).core (closure half) ∧ MapsTo (E.A t).core half half ∧
    MapsTo (E.A t).core (closure half) (closure half) ∧ InjOn (E.A t).core (closure half) ∧ (E.A t).core (pt 0) = pt 0 ∧ Extended (E.A t).core half (E.A t).common := by
  have hP := hv.2.2.2.1 t
  obtain ⟨-, -, -, -, ⟨⟨h1, h2, -⟩, h3⟩, -, -⟩ := id hP
  have hh := common_subset_half hP
  exact ⟨h1.2, fun z hz => hh ⟨z, hz, rfl⟩, fun z hz => closure_mono hh (core_mapsTo_closure hP hz), h3, h2, h1⟩

theorem inj_f (hv : Comparison.validW E N B δ) (t : Bool) : InjOn (E.A t).d.f half := (hv.2.2.2.1 t).1.2.1.1.2.2.1.injOn

/-- **The points of the boundary, the pole included, are mapped off the domain.** -/
theorem bdry_out {f : SphereMap} {U : Region} (hf : Extended f half U) (hU : U ⊆ half) {u : Sph} (hu : u ∈ closure half) (hn : u ∉ half) : f u ∉ U := by
  have hp : pole ∉ U := fun k => N17_2Comp.pole_not_mem_half (hU k)
  intro k
  induction u using OnePoint.rec with
  | infty =>
    have e : exchange (realPt 0) = pole := by simp [exchange, invert, realPt, pt, pole, dilation, atInfinity]
    have h1 := (N16_1Fin.mob_exchange).pre hf
    refine N14_2Fin.boundary_notMem hp h1 (x := 0) (fun k' => hp ?_) ?_
    · rw [← k', Function.comp_apply, e]; exact k
    · rw [Function.comp_apply, e]; exact k
  | coe z =>
    have h3 : z.im = 0 := le_antisymm (not_lt.1 fun k' => hn ⟨z, k', rfl⟩) (N1_1.mem_closure_half hu)
    have hz : (z : Sph) = realPt z.re := congrArg pt (Complex.ext (by simp) (by simp [h3]) : z = ((z.re : ℝ) : ℂ))
    rw [hz] at k
    exact N14_2Fin.boundary_notMem hp hf (fun k' => hp (k' ▸ k)) k

theorem zero_cl : pt 0 ∈ closure half := N11_4.zero_mem_closure_half
theorem pole_cl : pole ∈ closure half := N4_5.pole_mem_closure_half

section
variable (hv : Comparison.validW E N B δ) (hs : Shut far δ g E) (hL : Low E g L)
include hv hs hL

theorem Low.region_eq : E.alt.d.region = E.before.d.f '' cutPart E L := by
  rw [hs.region, cutPart, image_union, show E.before.d.f '' E.before.common = _ from hs.front false, image_image]
  congr 1
  exact image_congr fun p hp => (hL.pic (rect_sub_long hp)).symm

theorem Low.exists_top : ∃ h, Top E L h := by
  have hd : E.before.d.good := (hv.2.2.2.1 false).1
  have hd' : E.alt.d.good := (hv.2.2.2.1 true).1
  have hreg := hL.region_eq hv hs
  have hle : E.alt.d.region ⊆ E.before.d.region := by rw [hreg]; exact image_mono (hL.cut_half hv hs)
  have hm : ∀ z ∈ half, E.alt.d.f z ∈ E.before.d.region := fun z hz => hle ⟨z, hz, rfl⟩
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := chart_change hd.2.1 hd.2.2 (g := E.alt.d.f) hd'.2.1.2 (fun z hz => hd'.2.1.1.2.2.2.2 z hz.1 fun k =>
    N17_2Comp.pole_not_mem_half (k ▸ hd.2.2 hz.2)) (S := closure half) Subset.rfl fun q _ => by filter_upwards [self_mem_nhdsWithin] with z hz using hm z hz
  have e1 : half ∩ E.alt.d.f ⁻¹' E.before.d.region = half := inter_eq_left.2 hm
  have e2 : closure half ∪ half = closure half := union_eq_left.2 subset_closure
  rw [e1, e2] at h1 h2
  rw [e1] at h3 h5
  have i0 := inj_f hv false
  have i1 := inj_f hv true
  have img : φ '' half = cutPart E L := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      have k : E.alt.d.f z ∈ E.before.d.f '' cutPart E L := hreg ▸ (⟨z, hz, rfl⟩ : E.alt.d.f z ∈ E.alt.d.region)
      obtain ⟨u, hu, e⟩ := k
      rw [← i0 (hL.cut_half hv hs hu) (h3 hz) (e.trans (h2 (subset_closure hz)).symm)]; exact hu
    · intro u hu
      have k : E.before.d.f u ∈ E.alt.d.region := hreg ▸ mem_image_of_mem _ hu
      obtain ⟨z, hz, e⟩ := k
      exact ⟨z, hz, i0 (h3 hz) (hL.cut_half hv hs hu) ((h2 (subset_closure hz)).trans e)⟩
  have ij : InjOn φ half := fun z hz w hw e => i1 hz hw (by
    rw [show (E.A true).d.f z = _ from (h2 (subset_closure hz)).symm, show (E.A true).d.f w = _ from (h2 (subset_closure hw)).symm]
    exact congrArg E.before.d.f e)
  have hext : Extended φ half (cutPart E L) :=
    ⟨⟨hd'.2.1.1.1, ⟨hL.cut_open hv hs, ⟨_, Or.inl (hL.front_mem hv hs)⟩, hL.cut_conn hv hs⟩, img ▸ ij.bijOn_image, h1.mono subset_closure, fun z hz _ => h5 z hz⟩, h1⟩
  obtain ⟨c0, m0, n0, -, -, -⟩ := core_facts hv false
  obtain ⟨c1, m1, n1, -, -, -⟩ := core_facts hv true
  refine ⟨φ, h2, hext, fun u hu v hv' e => ?_, ?_⟩
  · have k : φ u ∈ closure (cutPart E L) := img ▸ h1.image_closure ⟨u, hu, rfl⟩
    exact fibre_unique_of_local hext (hL.cut_half hv hs) (hL.cut_local hv hs k) hu hv' rfl e.symm
  · refine EqOn.of_subset_closure (s := half) (fun z hz => ?_) (h1.comp c1 n1) c0 subset_closure Subset.rfl
    refine i0 (h3 (m1 hz)) (m0 hz) ?_
    exact (h2 (subset_closure (m1 hz))).trans (hv.2.2.1.1 (subset_closure hz)).symm

end

section
variable (hv : Comparison.validW E N B δ) (hs : Shut far δ g E) (hL : Low E g L) (hT : Top E L h)

theorem Top.image (hT : Top E L h) : h '' half = cutPart E L := hT.ext.1.2.2.1.image_eq

theorem Top.closed (hT : Top E L h) {u : Sph} (hu : u ∈ closure half) : h u ∈ closure (cutPart E L) := hT.image ▸ hT.ext.2.image_closure ⟨u, hu, rfl⟩

theorem Top.in_half (hT : Top E L h) {u : Sph} (hu : u ∈ closure half) (hh : h u ∈ cutPart E L) : u ∈ half := by
  rw [← hT.image] at hh
  obtain ⟨w, hw, e⟩ := hh
  rwa [← hT.inj (subset_closure hw) hu e]

include hv hT

theorem Top.zero : h (pt 0) = pt 0 := by
  have := hT.core zero_cl
  rwa [Function.comp_apply, show E.alt.core (pt 0) = _ from (core_facts hv true).2.2.2.2.1, show E.before.core (pt 0) = _ from (core_facts hv false).2.2.2.2.1] at this

include hs

theorem Top.near (hf : far = false) : h pole = pole := by
  have := hT.core pole_cl
  rwa [Function.comp_apply, (hs.goal hf).1, (hs.goal hf).2] at this

include hL

theorem Top.away (hf : far = true) : h pole = L ⟨4, 1/2⟩ := by
  have hp : (⟨4, 1/2⟩ : ℂ) ∈ Inn := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  have e : E.before.d.f (h pole) = E.before.d.f (L ⟨4, 1/2⟩) := ((hT.pic pole_cl).trans (hs.cap hf)).trans (hL.pic hp.1).symm
  have hd : E.before.d.good := (hv.2.2.2.1 false).1
  have hh : h pole ∈ closure half := closure_mono (hL.cut_half hv hs) (hT.closed pole_cl)
  refine inj_f hv false ?_ (hL.maps hp) e
  by_contra k
  exact bdry_out hd.2.1 hd.2.2 hh k (e ▸ mem_image_of_mem _ (hL.maps hp))

theorem Top.unit (hc : Canon far g E) : ∃ p : ℂ, ‖p‖ = 1 ∧ 0 < p.im ∧ h (pt p) = L rCenter := by
  obtain ⟨p, h1, h2, h3⟩ := hc.chart
  have hp : pt p ∈ half := ⟨p, h2, rfl⟩
  refine ⟨p, h1, h2, inj_f hv false (hL.cut_half hv hs (hT.image ▸ mem_image_of_mem h hp)) (hL.maps (rect_inn N11_4Scw.rCenter_rect)) ?_⟩
  exact ((hT.pic (subset_closure hp)).trans h3).trans (hL.pic (rect_sub_long N11_4Scw.rCenter_rect)).symm

omit hT
theorem Low.unit (hc : Canon far g E) : ∃ p : ℂ, ‖p‖ = 1 ∧ 0 < p.im ∧ E.before.core (pt p) = L ⟨-1, 1/2⟩ := by
  obtain ⟨p, h1, h2, h3⟩ := hc.core
  refine ⟨p, h1, h2, inj_f hv false ((core_facts hv false).2.1 ⟨p, h2, rfl⟩) (common_half hv (hL.front_mem hv hs)) ?_⟩
  exact h3.trans (hL.pic ⟨by norm_num, by norm_num⟩).symm

end

end IGBlueprint.Lib.N11_4Sqd
