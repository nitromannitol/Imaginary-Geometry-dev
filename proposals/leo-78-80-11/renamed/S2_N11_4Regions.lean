import IGBlueprint.Lib.S2_N11_4Access
import IGBlueprint.Lib.N14_2FinReturn

/-!
# Node 11.4: the regions of the two chords, from the image of the fit domain

`Regions d Q` asks that the chart of the alternative chord stays in the region of the chord near the
fit domain, is injective there, and sends its boundary points outside. Here the alternative region is
a component of the complement of a closed set `K`, the region of the chord a component of the
complement of `T`, and all three clauses follow from how the image of the fit domain lies with
respect to `K` and `T`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint
namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R

variable {n N : ℕ} {B δ : ℝ} {Q : Partition n}

/-- The common part, its closure and the gates with their rails form a connected set. -/
theorem fitDom_preconnected (hQ : Partition.validW Q N B δ) : IsPreconnected (fitDom Q) := by
  obtain ⟨-, -, hcl, -, -, ⟨z0, -, hc⟩, hside⟩ := hQ
  have hcom : IsPreconnected (closure Q.common) := by
    rw [hc]
    exact isPreconnected_connectedComponentIn.closure
  have hm : (-1 + I / 2 : ℂ) ∈ rect := by
    refine ⟨by norm_num, by norm_num, by norm_num⟩
  have hmc : ∀ i, Q.gate i (-1 + I / 2) ∈ closure Q.common := fun i =>
    subset_closure ((hside i _ hm).2 (by norm_num))
  have hconv : Convex ℝ withRails := by
    have e : withRails = {z : ℂ | -4 < z.re} ∩ {z : ℂ | z.re < 4} ∩
        ({z : ℂ | 0 ≤ z.im} ∩ {z : ℂ | z.im ≤ 1}) := by
      ext z
      simp [withRails, abs_lt, and_assoc]
    rw [e]
    exact ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter
      ((convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _))
  have hgp : ∀ i, IsPreconnected (closure Q.common ∪ Q.gate i '' withRails) := fun i =>
    hcom.union _ (hmc i) (mem_image_of_mem _ (rect_subset_withRails hm))
      (hconv.isPreconnected.image _ (hcl i).1)
  have e : fitDom Q = closure Q.common ∪ ⋃ i, (closure Q.common ∪ Q.gate i '' withRails) := by
    rw [fitDom]
    ext z
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (h | ⟨i, h⟩)
      exacts [Or.inl h, Or.inr ⟨i, Or.inr h⟩]
    · rintro (h | ⟨i, h | h⟩)
      exacts [Or.inl h, Or.inl h, Or.inr ⟨i, h⟩]
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i0⟩⟩
  · rw [e, iUnion_of_empty, union_empty]
    exact hcom
  have e' : fitDom Q = ⋃ i, (closure Q.common ∪ Q.gate i '' withRails) := by
    rw [e]
    refine union_eq_self_of_subset_left ?_
    exact subset_union_left.trans
      (subset_iUnion (fun i => closure Q.common ∪ Q.gate i '' withRails) i0)
  rw [e']
  refine isPreconnected_iUnion ?_ hgp
  exact ⟨_, mem_iInter.2 fun i => Or.inl (hmc i0)⟩

/-- Preconnected neighbourhoods inside the half plane, chosen over a preconnected part of its
closure, have a preconnected union. -/
theorem preconnected_collar {E : Set Sph} (hE : IsPreconnected E) (hEc : E ⊆ closure half)
    (W : Sph → Set Sph) (hW : ∀ q ∈ E, W q ∈ 𝓝[half] q) (hWc : ∀ q ∈ E, IsPreconnected (W q))
    (hWh : ∀ q ∈ E, W q ⊆ half) : IsPreconnected (⋃ q ∈ E, W q) := by
  set S := ⋃ q ∈ E, W q with hS
  have hsub : ∀ q ∈ E, W q ⊆ S := fun q hq => subset_biUnion_of_mem (u := W) hq
  have hne : ∀ q ∈ E, (W q).Nonempty := fun q hq => by
    have : (𝓝[half] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hEc hq)
    exact Filter.nonempty_of_mem (hW q hq)
  let P : Sph → Sph → Prop := fun x y => x ∈ E ∧ y ∈ E ∧
    ∀ a ∈ W x, ∀ b ∈ W y, b ∈ connectedComponentIn S a
  have key : ∀ x ∈ E, ∀ y ∈ E, (W x ∩ W y).Nonempty → P x y := by
    rintro x hx y hy ⟨c, hcx, hcy⟩
    refine ⟨hx, hy, fun a ha b hb => ?_⟩
    have h1 : IsPreconnected (W x ∪ W y) := (hWc x hx).union c hcx hcy (hWc y hy)
    exact h1.subset_connectedComponentIn (Or.inl ha) (union_subset (hsub x hx) (hsub y hy))
      (Or.inr hb)
  have hP : ∀ x ∈ E, ∀ y ∈ E, P x y := by
    intro x hx y hy
    refine hE.induction₂ P (fun x hx => ?_) (fun x y z _ _ _ h1 h2 => ?_) (fun x y _ _ h => ?_) hx hy
    · obtain ⟨O, hO, hxO, hOW⟩ := mem_nhdsWithin.1 (hW x hx)
      filter_upwards [inter_mem_nhdsWithin E (hO.mem_nhds hxO)] with y ⟨hy, hyO⟩
      refine key x hx y hy ?_
      have : (𝓝[half] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hEc hy)
      obtain ⟨c, hc1, hc2, hc3⟩ := Filter.nonempty_of_mem
        (inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hyO) : O ∈ 𝓝[half] y)
          (inter_mem (hW y hy) self_mem_nhdsWithin))
      exact ⟨c, hOW ⟨hc1, hc3⟩, hc2⟩
    · refine ⟨h1.1, h2.2.1, fun a ha c hc => ?_⟩
      obtain ⟨b, hb⟩ := hne y h1.2.1
      have h3 := h1.2.2 a ha b hb
      rw [connectedComponentIn_eq h3]
      exact h2.2.2 b hb c hc
    · refine ⟨h.2.1, h.1, fun a ha b hb => ?_⟩
      have h3 := h.2.2 b hb a ha
      rw [← connectedComponentIn_eq h3]
      exact mem_connectedComponentIn (hsub x h.1 hb)
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  obtain ⟨x, hx, hax⟩ := mem_iUnion₂.1 ha
  obtain ⟨y, hy, hby⟩ := mem_iUnion₂.1 hb
  exact ⟨connectedComponentIn S a, connectedComponentIn_subset _ _,
    mem_connectedComponentIn ha, (hP x hx y hy).2.2 a hax b hby,
    isPreconnected_connectedComponentIn⟩

/-- A boundary point of the half plane is not sent into a region cut out inside it. -/
theorem boundary_mem_cut {f : SphereMap} {K : Set Sph} {U : Region} (hK : IsClosed K)
    (hhK : halfᶜ ⊆ K) (hU : IsComp Kᶜ U) (hf : Extended f half U) (hpole : f pole ∈ K)
    {q : Sph} (hq : q ∈ closure half) (hqh : q ∉ half) : f q ∈ K := by
  induction q using OnePoint.rec with
  | infty => exact hpole
  | coe w =>
    have h0 : w.im = 0 := by
      refine le_antisymm (not_lt.1 fun h => hqh (mem_image_of_mem pt h)) ?_
      exact im_nonneg_of_mem_closure_half hq
    have e : pt w = realPt w.re := by
      show pt w = pt (w.re : ℂ)
      exact congrArg pt (Complex.ext rfl (by rw [ofReal_im, h0]))
    change pt w ∈ closure half at hq
    change f (pt w) ∈ K
    rw [e] at hq ⊢
    by_cases hp : f (realPt w.re) = pole
    · rw [hp]
      refine hhK ?_
      rintro ⟨y, -, e'⟩
      exact OnePoint.coe_ne_infty y e'
    obtain ⟨z0, -, hUc⟩ := hU
    have hUK : U ⊆ Kᶜ := hUc ▸ connectedComponentIn_subset _ _
    have hUpole : pole ∉ U := fun h => hUK h (hhK (by
      rintro ⟨y, -, e'⟩
      exact OnePoint.coe_ne_infty y e'))
    have hnot := N14_2Fin.boundary_notMem hUpole hf hp
    have hcl : f (realPt w.re) ∈ closure U := by
      have h1 := (hf.2 _ hq).mono (subset_closure (s := half))
      have h2 := h1.mem_closure_image hq
      rwa [hf.1.2.2.1.image_eq] at h2
    by_contra hfK
    apply hnot
    -- a point of the closure of a component which is off `K` belongs to the component
    have hloc : LocallyConnectedSpace Sph := inferInstance
    have hopen : IsOpen (connectedComponentIn Kᶜ (f (realPt w.re))) :=
      hK.isOpen_compl.connectedComponentIn
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hcl _ hopen (mem_connectedComponentIn hfK)
    have e1 := connectedComponentIn_eq hy1
    rw [hUc] at hy2 ⊢
    have e2 := connectedComponentIn_eq hy2
    rw [e2, ← e1]
    exact mem_connectedComponentIn hfK

/-- **The regions of the two chords** from the position of the image of the fit domain. -/
theorem regions_of_image {d : ChordData} (hQ : Partition.validW Q N B δ) (hQg : Q.d.good)
    {K T : Set Sph} (hK : IsClosed K) (hT : IsClosed T) (hhK : halfᶜ ⊆ K) (hhT : halfᶜ ⊆ T)
    (hΩ : IsComp Kᶜ Q.d.region) (hD : IsComp Tᶜ d.region) (hpole : Q.d.f pole ∈ K)
    (hmeet : ∃ q ∈ fitDom Q, Q.d.f q ∈ d.region)
    (hfar : ∀ q ∈ fitDom Q, Q.d.f q ∉ closure (T \ K))
    (hon : ∀ q ∈ fitDom Q, Q.d.f q ∈ K → Q.d.f q ∈ T ∧ IsPreconnected (K \ {Q.d.f q}))
    (hl : LocalAt d.region d.launch) : Regions d Q := by
  have hf : Extended Q.d.f half Q.d.region := hQg.2.1
  have hEc : fitDom Q ⊆ closure half := fitDom_subset_closure hQ
  have hΩK : Q.d.region ⊆ Kᶜ := by
    obtain ⟨z0, -, h⟩ := hΩ
    exact h ▸ connectedComponentIn_subset _ _
  have hDo : IsOpen d.region := by
    obtain ⟨z0, -, h⟩ := hD
    exact h ▸ hT.isOpen_compl.connectedComponentIn
  have hhalf : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H
  have hW : ∀ q ∈ fitDom Q, ∃ W ∈ 𝓝[half] q, IsPreconnected W ∧ W ⊆ half ∧
      ∀ z ∈ W, Q.d.f z ∉ T ∧ (Q.d.f q ∈ d.region → Q.d.f z ∈ d.region) := by
    intro q hq
    have hc : Tendsto Q.d.f (𝓝[half] q) (𝓝 (Q.d.f q)) :=
      (hf.2 q (hEc hq)).mono subset_closure
    have h1 : ∀ᶠ z in 𝓝[half] q, Q.d.f z ∉ T := by
      filter_upwards [hc (isClosed_closure.isOpen_compl.mem_nhds (hfar q hq)),
        self_mem_nhdsWithin] with z hz hzh hzT
      exact hz (subset_closure ⟨hzT, hΩK (hf.1.2.2.1.mapsTo hzh)⟩)
    have h2 : ∀ᶠ z in 𝓝[half] q, Q.d.f q ∈ d.region → Q.d.f z ∈ d.region := by
      by_cases h : Q.d.f q ∈ d.region
      · filter_upwards [hc (hDo.mem_nhds h)] with z hz _
        exact hz
      · exact Eventually.of_forall fun _ h' => absurd h' h
    obtain ⟨W, hWs, hWn, hWc, hWh⟩ := half_local (h1.and h2)
    exact ⟨W, hWn, hWc, hWh, fun z hz => hWs hz⟩
  choose! W hWn hWc hWh hWf using hW
  set S := ⋃ q ∈ fitDom Q, W q with hS
  have hSc : IsPreconnected S :=
    preconnected_collar (fitDom_preconnected hQ) hEc W hWn hWc hWh
  have hSh : S ⊆ half := iUnion₂_subset hWh
  have himg : IsPreconnected (Q.d.f '' S) :=
    hSc.image _ (hf.2.mono (hSh.trans subset_closure))
  have himgT : Q.d.f '' S ⊆ Tᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 hz
    exact (hWf q hq z hzq).1
  have hSD : Q.d.f '' S ⊆ d.region := by
    obtain ⟨q0, hq0, hmem⟩ := hmeet
    have : (𝓝[half] q0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hEc hq0)
    obtain ⟨z1, hz1⟩ := Filter.nonempty_of_mem (hWn q0 hq0)
    have hz1D : Q.d.f z1 ∈ d.region := (hWf q0 hq0 z1 hz1).2 hmem
    have hz1S : z1 ∈ S := mem_iUnion₂.2 ⟨q0, hq0, hz1⟩
    have h := himg.subset_connectedComponentIn (mem_image_of_mem _ hz1S) himgT
    obtain ⟨z0, -, e⟩ := hD
    rw [e] at hz1D ⊢
    rwa [connectedComponentIn_eq hz1D]
  have hbd : ∀ q ∈ fitDom Q, q ∉ half → Q.d.f q ∈ K := fun q hq hqh =>
    boundary_mem_cut hK hhK hΩ hf hpole (hEc hq) hqh
  refine ⟨fun q hq => ?_, fun q1 h1 q2 h2 e => ?_, fun w hw hwh => ?_, hl⟩
  · filter_upwards [hWn q hq] with z hz
    exact hSD (mem_image_of_mem _ (mem_iUnion₂.2 ⟨q, hq, hz⟩))
  · by_cases hp : Q.d.f q1 ∈ K
    · exact preimage_unique hK hΩ hf hp (hon q1 h1 hp).2 (hEc h1) (hEc h2) rfl e.symm
    have hin : ∀ q ∈ fitDom Q, Q.d.f q = Q.d.f q1 → q ∈ half := fun q hq e' => by
      by_contra h
      exact hp (e' ▸ hbd q hq h)
    exact hf.1.2.2.1.injOn (hin q1 h1 rfl) (hin q2 h2 e.symm) e
  · have hwd : w ∈ fitDom Q := Or.inl hw
    have hT' := (hon w hwd (hbd w hwd hwh)).1
    intro h
    obtain ⟨z0, -, e⟩ := hD
    rw [e] at h
    exact connectedComponentIn_subset _ _ h hT'

end Lib.N11_4F
end IGBlueprint
