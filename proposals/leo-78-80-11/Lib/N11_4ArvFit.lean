import IGBlueprint.Lib.S2_N11_4FrameSplit
import IGBlueprint.Lib.S2_N11_4LineValues
import IGBlueprint.Lib.S2_N11_4Orient

/-!
# Node 11.4, the arrival: the change of charts when the path is two-sided

Taken over from `N11_4FrameSplit` and `N11_4LineValues` (team/w3), which cannot be imported beside `S2_N11_4FrameSplit`.
Texts and names unchanged, but `Changes` is `ChangesTwo` here: `N11_4F.Changes` with the two clauses `int`, `diff`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Arv

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F

/-- `N11_4F.Changes` with what is known about the inner part. -/
structure ChangesTwo {n : ℕ} (d : ChordData) (Q : Partition n) (φ : SphereMap) : Prop extends Changes d Q φ where
  int : MapsTo φ (fitInt Q) half
  diff : ∀ z, pt z ∈ fitInt Q → DifferentiableAt ℂ (localCoord φ) z

/-- The regions of the two chords at an arrival. The path drawn so far is two-sided, so neither chart
is injective on its boundary. In place of that, a boundary point of the chord's chart which the
alternative chart also reaches is approached inside the alternative region; the change of charts is
then built in both directions. -/
structure SlitRegions {n : ℕ} (d : ChordData) (Q : Partition n) : Prop where
  near : ∀ q ∈ fitDom Q, ∀ᶠ z in 𝓝[half] q, Q.d.f z ∈ d.region
  back : ∀ q ∈ fitDom Q, ∀ p ∈ closure half, d.f p = Q.d.f q →
    ∀ᶠ z in 𝓝[half] p, d.f z ∈ Q.d.region
  outside : ∀ w ∈ closure Q.common, w ∉ half → Q.d.f w ∉ d.region
  launch : LocalAt d.region d.launch

theorem good_differentiable {d : ChordData} (hd : d.good) {U : Region} :
    ∀ z, pt z ∈ half ∩ d.f ⁻¹' U → DifferentiableAt ℂ (localCoord d.f) z := by
  intro z hz
  refine hd.2.1.1.2.2.2.2 z hz.1 fun h => ?_
  exact N17_2Comp.pole_not_mem_half (h ▸ hd.2.2 (hd.2.1.1.2.2.1.mapsTo hz.1))

/-- The change of charts of an arrival. -/
theorem exists_change_two {n N : ℕ} {B δ : ℝ} {d : ChordData} {Q : Partition n}
    (hQ : Partition.validW Q N B δ) (hd : d.good) (R : SlitRegions d Q) :
    ∃ φ : SphereMap, EqOn (d.f ∘ φ) Q.d.f (fitDom Q) ∧ ContinuousOn φ (fitDom Q) ∧
      InjOn φ (fitDom Q) ∧ MapsTo φ (fitInt Q) half ∧
      (∀ z, pt z ∈ fitInt Q → DifferentiableAt ℂ (localCoord φ) z) ∧
      (∀ w ∈ closure Q.common, w ∉ half → φ w ∉ half) ∧
      MapsTo φ (fitDom Q) (closure half) := by
  have ha : Q.d.good := hQ.1
  have hhalf : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H
  have hEc : fitDom Q ⊆ closure half := fitDom_subset_closure hQ
  obtain ⟨φ, hc, he, hm, hmS, hdf⟩ := chart_change hd.2.1 hd.2.2
    (ha.2.1.2 : ContinuousOn Q.d.f (closure half)) (good_differentiable ha) hEc R.near
  have he' : EqOn (d.f ∘ φ) Q.d.f (fitDom Q) := he.mono subset_union_left
  have hback : ∀ p ∈ φ '' fitDom Q, ∀ᶠ z in 𝓝[half] p, d.f z ∈ Q.d.region := by
    rintro _ ⟨q, hq, rfl⟩
    exact R.back q hq _ (hmS hq) (he' hq)
  obtain ⟨ψ, hc', he'', hm', -, -⟩ := chart_change ha.2.1 ha.2.2
    (hd.2.1.2 : ContinuousOn d.f (closure half)) (good_differentiable hd)
    (show φ '' fitDom Q ⊆ closure half from hmS.image_subset) hback
  have hint : fitInt Q ⊆ half ∩ Q.d.f ⁻¹' d.region := by
    intro q hq
    have hqh := fitInt_subset_half hQ hq
    refine ⟨hqh, ?_⟩
    have h := R.near q (fitInt_subset_fitDom Q hq)
    rw [hhalf.nhdsWithin_eq hqh] at h
    exact h.self_of_nhds
  have hleft : ∀ q ∈ fitDom Q, ψ (φ q) = q := by
    intro q hq
    set V : Set Sph := half ∩ Q.d.f ⁻¹' d.region with hV
    have hid : ∀ z ∈ V, φ z ∈ half ∩ d.f ⁻¹' Q.d.region ∧ ψ (φ z) = z := by
      intro z hz
      have h1 : d.f (φ z) = Q.d.f z := he (Or.inr hz)
      have h2 : φ z ∈ half ∩ d.f ⁻¹' Q.d.region := by
        refine ⟨hm hz, ?_⟩
        show d.f (φ z) ∈ Q.d.region
        rw [h1]
        exact ha.2.1.1.2.2.1.mapsTo hz.1
      refine ⟨h2, ha.2.1.1.2.2.1.injOn (hm' h2) hz.1 ?_⟩
      exact (he'' (Or.inr h2)).trans h1
    have hne : (𝓝[V] q).NeBot := by
      have : (𝓝[half] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hEc hq)
      refine this.mono (le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_))
      filter_upwards [R.near q hq, self_mem_nhdsWithin] with z hz hzh using ⟨hzh, hz⟩
    have t1 : Tendsto φ (𝓝[V] q) (𝓝[φ '' fitDom Q ∪ (half ∩ d.f ⁻¹' Q.d.region)] (φ q)) :=
      tendsto_nhdsWithin_iff.2 ⟨(hc q (Or.inl hq)).mono subset_union_right,
        eventually_nhdsWithin_of_forall fun z hz => Or.inr (hid z hz).1⟩
    have t2 : Tendsto (fun z => ψ (φ z)) (𝓝[V] q) (𝓝 (ψ (φ q))) :=
      (hc' (φ q) (Or.inl (mem_image_of_mem _ hq))).tendsto.comp t1
    have t3 : Tendsto (fun z => ψ (φ z)) (𝓝[V] q) (𝓝 q) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr'
        (eventually_nhdsWithin_of_forall fun z hz => (hid z hz).2.symm)
    exact tendsto_nhds_unique t2 t3
  refine ⟨φ, he', hc.mono subset_union_left, ?_, hm.mono_left hint,
    fun z hz => hdf z (hint hz), ?_, hmS⟩
  · intro x hx y hy h
    rw [← hleft x hx, ← hleft y hy, h]
  · intro w hw hwh h
    have hwd : w ∈ fitDom Q := Or.inl hw
    refine R.outside w hw hwh ?_
    rw [← he' hwd]
    exact hd.2.1.1.2.2.1.mapsTo h

theorem exists_fit_two {n N : ℕ} {B δ : ℝ} {d : ChordData} {Q : Partition n}
    (hQ : Partition.validW Q N B δ) (hd : d.good) (R : SlitRegions d Q)
    (hl : Q.d.launch = d.launch) :
    ∃ φ : SphereMap, ChangesTwo d Q φ ∧ (LineValues d Q φ →
      ((pole ∈ closure Q.common ∧ φ pole = pole) ∨
        ∃ i, Q.inCap i pole ∧ (pull d Q φ).inCap i pole) → Fit d Q φ) := by
  obtain ⟨φ, he, hc, hi, hm, hdf, hb, hcl⟩ := exists_change_two hQ hd R
  have h0c : pt 0 ∈ closure Q.common := by
    have h := core_mapsTo_closure hQ zero_mem_closure_half
    have e : Q.core (pt 0) = pt 0 := hQ.2.2.2.2.1.1.2.1
    rwa [e] at h
  have h0 : φ (pt 0) = pt 0 :=
    change_fixes hd he hcl zero_mem_closure_half (Or.inl h0c) hl R.launch
  exact ⟨φ, ⟨⟨he, hc, hi, hcl, hb⟩, hm, hdf⟩, fun L hp =>
    ⟨he, hc, hi, hm, hdf, hb, h0, L.rail, L.reading, L.railReading, hp⟩⟩

/-- The point of the line to which a change of charts sends `y`, when the image says which side. -/
theorem line_point {n : ℕ} {d : ChordData} {Q : Partition n} {φ : SphereMap}
    (hd : d.good) (hc : ChangesTwo d Q φ) {T : Set Sph} {F : Side → Set Sph} (hDT : d.region ⊆ Tᶜ)
    (hbanks : ∀ s : Side, ∀ u ∈ s.ray, d.f (realPt u) ∈ F s) {s : Side} {y : ℝ}
    (hq : realPt y ∈ fitDom Q) (hT : Q.d.f (realPt y) ∈ T) (hF : Q.d.f (realPt y) ∉ F s.opp)
    (hf0 : Q.d.f (realPt y) ≠ d.f (pt 0)) (hfp : Q.d.f (realPt y) ≠ d.f pole) :
    ∃ x ∈ s.ray, φ (realPt y) = realPt x ∧ d.f (realPt x) = Q.d.f (realPt y) := by
  have he : d.f (φ (realPt y)) = Q.d.f (realPt y) := hc.agree hq
  have hout : φ (realPt y) ∉ half := fun h =>
    hDT (hd.2.1.1.2.2.1.mapsTo h) (he.symm ▸ hT)
  rcases boundary_cases (hc.maps hq) hout with h | h | ⟨s', x, hx, h⟩
  · exact absurd (h ▸ he).symm hf0
  · exact absurd (h ▸ he).symm hfp
  · have hfx : d.f (realPt x) = Q.d.f (realPt y) := h ▸ he
    have hs : s' = s := by
      have h2 := hbanks s' x hx
      rw [hfx] at h2
      cases s <;> cases s' <;> first | rfl | exact absurd h2 hF
    exact ⟨x, hs ▸ hx, h, hfx⟩

/-- The values on the line, when each point of the line in the fit domain has its partner. -/
theorem lineValues_of_key {n N : ℕ} {B δ : ℝ} {d : ChordData} {Q : Partition n} {φ : SphereMap}
    (hQ : Partition.validW Q N B δ) (h0 : φ (pt 0) = pt 0)
    (hpole : pole ∈ closure Q.common → φ pole = pole) {W : Set Sph}
    (hclean : ∀ u ∈ d.w.marks, u ≠ 0 → d.f (realPt u) ∉ W)
    (key : ∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ fitDom Q → Q.d.f (realPt y) ∈ W ∧
      ∃ x ∈ s.ray, φ (realPt y) = realPt x ∧ d.f (realPt x) = Q.d.f (realPt y) ∧
        d.w.cum s |x| = Q.d.w.cum s |y|) :
    LineValues d Q φ := by
  have reading : ∀ q ∈ fitDom Q, q ∉ half → (q = pole → φ pole = pole) →
      d.sameReading Q.d (φ q) q := by
    intro q hq hqh hp
    rcases boundary_cases (fitDom_subset_closure hQ hq) hqh with h | h | ⟨s, y, hy, h⟩
    · exact Or.inr (Or.inl ⟨h ▸ h0, h⟩)
    · exact Or.inl ⟨h ▸ hp h, h⟩
    · rw [h] at hq ⊢
      obtain ⟨-, x, hx, e, -, hr⟩ := key s y hy hq
      exact Or.inr (Or.inr ⟨s, x, hx, y, hy, e, rfl, hr⟩)
  have rails : ∀ i, ∀ z ∈ withRails \ rect, Q.gate i z ∈ fitDom Q ∧
      ∃ s : Side, ∃ y ∈ s.ray, Q.gate i z = realPt y := by
    intro i z hz
    obtain ⟨s, y, hy, e, -⟩ := (hQ.2.2.1 i).2.2.2.1 z hz
    exact ⟨Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hz.1⟩), s, y, hy, e⟩
  refine ⟨fun i z hz => ?_, fun w hw hwh => ?_, fun i z hz => ?_⟩
  · obtain ⟨hq, s, y, hy, e⟩ := rails i z hz
    rw [e] at hq ⊢
    obtain ⟨hW, x, hx, ex, hfx, -⟩ := key s y hy hq
    refine ⟨s, x, hx, ex, fun hm => ?_⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      change 0 < s.sign * 0 at hx
      rw [mul_zero] at hx
      exact lt_irrefl _ hx
    exact hclean x hm hx0 (hfx ▸ hW)
  · exact reading w (Or.inl hw) hwh fun h => hpole (h ▸ hw)
  · obtain ⟨hq, s, y, hy, e⟩ := rails i z hz
    have hne : Q.gate i z ≠ pole := e ▸ OnePoint.coe_ne_infty _
    refine reading _ hq ?_ fun h => absurd h hne
    rw [e]
    rintro ⟨v, hv, e'⟩
    obtain rfl := OnePoint.coe_injective e'
    exact lt_irrefl _ (show ((y : ℂ)).im > 0 from hv)

end Lib.N11_4Arv
end IGBlueprint
