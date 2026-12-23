import IGBlueprint.Lib.N11_4Transfer
import IGBlueprint.Lib.N11_4ChartChange

/-!
# Node 11.4: `Fit` from the regions

The change of charts of `Fit` exists as soon as the chart of the alternative chord carries the part
of the half plane near the common part and the closed gates into the region of the chord. What is
left of `Fit` concerns the values of the change on the line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology SupercriticalConformalCovariance

namespace IGBlueprint
namespace Lib.N11_4

variable {n N : ℕ} {B δ : ℝ} {d : ChordData} {Q : Partition n}

/-- The closed gates and the common part lie in the closed half plane. -/
theorem fitDom_subset_closure (hQ : Partition.validW Q N B δ) : fitDom Q ⊆ closure half := by
  have hcl : rect ⊆ closure rect := subset_closure
  refine union_subset (closure_mono (common_subset_half hQ)) (iUnion_subset fun i => ?_)
  have hc : clearW (Q.gate i) Q.d δ := hQ.2.2.1 i
  have hsub : withRails ⊆ closure rect := by
    intro z hz
    have e : rect = {z : ℂ | |z.re| < 4} ∩ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} := rfl
    rw [mem_closure_iff]
    intro O hO hzO
    have hline : Continuous fun t : ℝ => (⟨z.re, t⟩ : ℂ) := by
      have : (fun t : ℝ => (⟨z.re, t⟩ : ℂ)) = fun t : ℝ => (z.re : ℂ) + (t : ℂ) * Complex.I := by
        funext t
        apply Complex.ext <;> simp
      rw [this]
      fun_prop
    have hz2 : z.im ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact hz.2
    have hzO' : z.im ∈ (fun t : ℝ => (⟨z.re, t⟩ : ℂ)) ⁻¹' O := by
      show (⟨z.re, z.im⟩ : ℂ) ∈ O
      exact hzO
    obtain ⟨t, htO, ht⟩ := mem_closure_iff.1 hz2 _ (hO.preimage hline) hzO'
    exact ⟨⟨z.re, t⟩, htO, hz.1, ht⟩
  rintro x ⟨z, hz, rfl⟩
  have hmap : MapsTo (Q.gate i) rect half := hc.2.2.1
  have hcont : ContinuousOn (Q.gate i) withRails := hc.1
  have h1 : (𝓝[rect] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hsub hz)
  refine mem_closure_of_tendsto
    ((hcont z hz).mono_left (nhdsWithin_mono z rect_subset_withRails)) ?_
  filter_upwards [self_mem_nhdsWithin] with w hw using hmap hw

theorem fitInt_subset_half (hQ : Partition.validW Q N B δ) : fitInt Q ⊆ half :=
  union_subset (common_subset_half hQ) (iUnion_subset fun i => (hQ.2.2.1 i).2.2.1.image_subset)

theorem fitInt_subset_fitDom (Q : Partition n) : fitInt Q ⊆ fitDom Q :=
  union_subset (common_subset_fitDom Q) (iUnion_subset fun i =>
    ((image_mono rect_subset_withRails).trans (subset_iUnion (fun i => Q.gate i '' withRails) i)).trans
      subset_union_right)

/-- **The change of charts of `Fit`**: all of its clauses which do not speak of the values on the
line. -/
theorem exists_change (hQ : Partition.validW Q N B δ) (hd : d.good)
    (hloc : ∀ q ∈ fitDom Q, ∀ᶠ z in 𝓝[half] q, Q.d.f z ∈ d.region)
    (hinj : InjOn Q.d.f (fitDom Q))
    (hbd : ∀ w ∈ closure Q.common, w ∉ half → Q.d.f w ∉ d.region) :
    ∃ φ : SphereMap, EqOn (d.f ∘ φ) Q.d.f (fitDom Q) ∧ ContinuousOn φ (fitDom Q) ∧
      InjOn φ (fitDom Q) ∧ MapsTo φ (fitInt Q) half ∧
      (∀ z, pt z ∈ fitInt Q → DifferentiableAt ℂ (localCoord φ) z) ∧
      (∀ w ∈ closure Q.common, w ∉ half → φ w ∉ half) ∧
      MapsTo φ (fitDom Q) (closure half) := by
  have ha : Q.d.good := hQ.1
  have hhalf : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H
  have hgd : ∀ z, pt z ∈ half ∩ Q.d.f ⁻¹' d.region → DifferentiableAt ℂ (localCoord Q.d.f) z := by
    intro z hz
    refine ha.2.1.1.2.2.2.2 z hz.1 fun h => ?_
    exact N17_2Comp.pole_not_mem_half
      (h ▸ ha.2.2 (ha.2.1.1.2.2.1.mapsTo hz.1))
  obtain ⟨φ, hc, he, hm, hmS, hdf⟩ := chart_change hd.2.1 hd.2.2
    (ha.2.1.2 : ContinuousOn Q.d.f (closure half)) hgd (fitDom_subset_closure hQ) hloc
  have hint : fitInt Q ⊆ half ∩ Q.d.f ⁻¹' d.region := by
    intro q hq
    have hqh := fitInt_subset_half hQ hq
    refine ⟨hqh, ?_⟩
    have h := hloc q (fitInt_subset_fitDom Q hq)
    rw [hhalf.nhdsWithin_eq hqh] at h
    exact h.self_of_nhds
  have he' : EqOn (d.f ∘ φ) Q.d.f (fitDom Q) := he.mono subset_union_left
  refine ⟨φ, he', hc.mono subset_union_left, ?_, hm.mono_left hint,
    fun z hz => hdf z (hint hz), ?_, hmS⟩
  · intro x hx y hy h
    refine hinj hx hy ?_
    rw [← he' hx, ← he' hy]
    show d.f (φ x) = d.f (φ y)
    rw [h]
  · intro w hw hwh h
    have hwd : w ∈ fitDom Q := Or.inl hw
    refine hbd w hw hwh ?_
    rw [← he' hwd]
    exact hd.2.1.1.2.2.1.mapsTo h

/-- The region `U` is locally connected at the point `p`. -/
def LocalAt (U : Region) (p : Sph) : Prop :=
  ∀ s ∈ 𝓝[U] p, ∃ W ⊆ s, W ∈ 𝓝[U] p ∧ IsPreconnected W

theorem zero_mem_closure_half : pt 0 ∈ closure half := by
  have : (0 : ℂ) ∈ closure QuantumZipper.H := by
    rw [show QuantumZipper.H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOf_lt_im]
    show (0 : ℝ) ≤ (0 : ℂ).im
    simp
  exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem pt this)

theorem pole_mem_closure_half : pole ∈ closure half := by
  have ht : Tendsto (fun y : ℝ => pt ((y : ℂ) * Complex.I)) atTop (𝓝 (pole : Sph)) := by
    have h1 : Tendsto (fun y : ℝ => (y : ℂ) * Complex.I) atTop (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_abs_atTop_atTop.congr fun y => ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at h1
    exact OnePoint.tendsto_coe_infty.comp h1
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  refine mem_image_of_mem pt ?_
  show 0 < ((y : ℂ) * Complex.I).im
  simpa using hy

/-- Only one point of the closed half plane goes to a point at which the region of the chord is
locally connected. -/
theorem chord_unique (hd : d.good) {v u : Sph} (hloc : LocalAt d.region (d.f v))
    (hv : v ∈ closure half) (hu : u ∈ closure half) (h : d.f u = d.f v) : u = v :=
  fibre_unique_of_local hd.2.1 hd.2.2 hloc hu hv h rfl

/-- The change of charts fixes a point at which the two charts agree. -/
theorem change_fixes (hd : d.good) {φ : SphereMap} (he : EqOn (d.f ∘ φ) Q.d.f (fitDom Q))
    (hm : MapsTo φ (fitDom Q) (closure half)) {v : Sph} (hv : v ∈ closure half)
    (hvd : v ∈ fitDom Q) (ha : Q.d.f v = d.f v) (hloc : LocalAt d.region (d.f v)) : φ v = v :=
  chord_unique hd hloc hv (hm hvd) ((he hvd).trans ha)

end Lib.N11_4
end IGBlueprint
