import IGBlueprint.Lib.N38_2FinDefs
import IGBlueprint.Lib.N4_2Reflect

/-!
# Node 38.2: a real null set is null in the chart of a side of the arc

Off the ends of the arc the side `V` is a half-disk near each of its real points. There the inverse chart is real on the
real line, so it extends by Schwarz reflection and is differentiable. A differentiable map takes null sets to null sets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N38_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_1Fin (frontier_strip)

attribute [-instance] curveTopology

variable {h : SphereMap} {V : Region} {p q : Sph}

local notation "cl" => closure (half : Set Sph)

/-- The inverse of the chart. -/
def ik (h : SphereMap) : SphereMap := Function.invFunOn h cl

theorem ik_left (hf : StripChart h V p q) {z : Sph} (hz : z ∈ cl) : ik h (h z) = z :=
  hf.2.leftInvOn_invFunOn hz

theorem ik_cont (hf : StripChart h V p q) : ContinuousOn (ik h) (closure V) := by
  rw [(frontier_strip hf).2.1, continuousOn_iff_isClosed]
  intro t ht
  refine ⟨h '' (t ∩ cl), ?_, ?_⟩
  · exact ((N19_1Rep.ccl.inter_left ht).image_of_continuousOn (hf.1.1.2.mono inter_subset_right)).isClosed
  · ext z
    constructor
    · rintro ⟨h1, u, hu, rfl⟩
      rw [mem_preimage, ik_left hf hu] at h1
      exact ⟨⟨u, ⟨h1, hu⟩, rfl⟩, u, hu, rfl⟩
    · rintro ⟨⟨u, ⟨h1, hu⟩, rfl⟩, h2⟩
      exact ⟨by rw [mem_preimage, ik_left hf hu]; exact h1, h2⟩

/-- The inverse chart is holomorphic. -/
theorem ik_holo (hf : StripChart h V p q) (hV : V ⊆ half) {z : ℂ} (hz : pt z ∈ V) :
    DifferentiableAt ℂ (localCoord (ik h)) z := by
  have hb := hf.1.1.1.2.2.1
  have hv : ∀ u ∈ H, pt (localCoord h u) = h (pt u) := fun u hu =>
    N4_5.pt_value' fun e => N17_2Comp.pole_not_mem_half (e ▸ hV (hb.mapsTo (mem_image_of_mem pt hu)))
  have hd : DifferentiableOn ℂ (localCoord h) H := fun u hu =>
    (hf.1.1.1.2.2.2.2 u (mem_image_of_mem pt hu) fun e =>
      N17_2Comp.pole_not_mem_half (e ▸ hV (hb.mapsTo (mem_image_of_mem pt hu)))).differentiableWithinAt
  have hi : InjOn (localCoord h) H := fun a ha b hb' he => by
    have h1 : h (pt a) = h (pt b) := by rw [← hv a ha, ← hv b hb', he]
    exact OnePoint.coe_injective (hb.injOn (mem_image_of_mem pt ha) (mem_image_of_mem pt hb') h1)
  obtain ⟨_, ⟨u, hu, rfl⟩, hu'⟩ := hb.surjOn hz
  have hzu : z = localCoord h u := OnePoint.coe_injective (hu'.symm.trans (hv u hu).symm)
  have hO : IsOpen H := N1_1.isOpen_H
  have h2 := QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn hO hd hi hu
  rw [← hzu] at h2
  refine h2.differentiableAt.congr_of_eventuallyEq ?_
  have hVo : IsOpen (pt ⁻¹' V) := hf.1.1.1.2.1.1.preimage OnePoint.continuous_coe
  filter_upwards [hVo.mem_nhds hz] with s hs
  obtain ⟨_, ⟨r, hr, rfl⟩, hr'⟩ := hb.surjOn hs
  have hsr : s = localCoord h r := OnePoint.coe_injective (hr'.symm.trans (hv r hr).symm)
  rw [hsr, hi.leftInvOn_invFunOn hr]
  show value (ik h (pt (localCoord h r))) = r
  rw [hv r hr, ik_left hf (subset_closure (mem_image_of_mem pt hr))]
  rfl

/-- **The inverse chart is differentiable along the real line.** -/
theorem ik_real (hf : StripChart h V p q) (hV : V ⊆ half) {x t : ℝ} (ht : h (realPt t) = realPt x)
    (hN : ∃ O : Set Sph, IsOpen O ∧ realPt x ∈ O ∧ O ∩ half ⊆ V) :
    DifferentiableAt ℝ (fun r : ℝ => (value (ik h (realPt r))).re) x := by
  obtain ⟨O, hO, hxO, hOV⟩ := hN
  have hcV : closure V = h '' cl := (frontier_strip hf).2.1
  have htc : realPt t ∈ cl := N9_8.realPt_mem_closure_half t
  have hxV : realPt x ∈ closure V := by rw [hcV, ← ht]; exact mem_image_of_mem h htc
  have hkx : ik h (realPt x) = realPt t := by rw [← ht, ik_left hf htc]
  -- the closed half-disk
  have h1 : ∀ z : ℂ, pt z ∈ O → 0 ≤ z.im → pt z ∈ closure V := fun z hz hi =>
    closure_mono hOV (hO.inter_closure ⟨hz, N4_5.pt_mem_closure_half hi⟩)
  have h2 : ∀ᶠ z in 𝓝 (x : ℂ), pt z ∈ closure V → ik h (pt z) ≠ pole := by
    have h3 := (ik_cont hf) _ hxV
    have h4 : ({pole}ᶜ : Set Sph) ∈ 𝓝 (ik h (realPt x)) := by
      rw [hkx]; exact isOpen_compl_singleton.mem_nhds (OnePoint.coe_ne_infty _)
    have h5 := eventually_nhdsWithin_iff.1 (h3.eventually h4)
    exact (OnePoint.continuous_coe.tendsto (x : ℂ)).eventually h5
  obtain ⟨δ, hδ, hB⟩ := Metric.eventually_nhds_iff_ball.1
    (h2.and ((hO.preimage OnePoint.continuous_coe).mem_nhds (show (x : ℂ) ∈ pt ⁻¹' O from hxO)))
  have c1 : ContinuousOn (localCoord (ik h)) (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im}) := by
    rintro z ⟨hz, hi⟩
    obtain ⟨b1, b2⟩ := hB z hz
    have b3 := h1 z b2 hi
    have b4 : ContinuousWithinAt (ik h ∘ pt) (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im}) z :=
      ((ik_cont hf) _ b3).comp OnePoint.continuous_coe.continuousWithinAt fun u hu => h1 u (hB u hu.1).2 hu.2
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := ik h ∘ pt) (WindSwap.continuousAt_value (b1 b3)) b4
  have c2 : DifferentiableOn ℂ (localCoord (ik h)) (ball (x : ℂ) δ ∩ {z | 0 < z.im}) := by
    rintro z ⟨hz, hi⟩
    exact (ik_holo hf hV (hOV ⟨(hB z hz).2, mem_image_of_mem pt hi⟩)).differentiableWithinAt
  have c3 : ∀ z ∈ ball (x : ℂ) δ, z.im = 0 → (localCoord (ik h) z).im = 0 := by
    intro z hz hi
    obtain ⟨b1, b2⟩ := hB z hz
    have b3 := h1 z b2 hi.ge
    have b4 := b1 b3
    rw [hcV] at b3
    obtain ⟨u, hu, hu'⟩ := b3
    have hku : ik h (pt z) = u := by rw [← hu', ik_left hf hu]
    have hun : u ∉ half := fun hn => by
      have h8 := hV (hf.1.1.1.2.2.1.mapsTo hn)
      rw [hu'] at h8
      exact absurd (N15_6P.mem_half_iff.1 h8) (by rw [hi]; exact lt_irrefl _)
    have huf : u ∈ frontier half := N19_1Rep.hopen.frontier_eq ▸ ⟨hu, hun⟩
    show (value (ik h (pt z))).im = 0
    rw [hku] at b4 ⊢
    rcases N17_2Far.frontier_half_cases huf with rfl | ⟨r, hr⟩
    · exact absurd rfl b4
    · rw [show u = realPt r from hr]; exact Complex.ofReal_im r
  obtain ⟨g, g1, g2⟩ := N4_2.reflection (localCoord (ik h)) x δ c1 c2 c3
  have h6 : HasDerivAt g (deriv g x) (x : ℂ) :=
    (g1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ))).hasDerivAt
  refine h6.real_of_complex.differentiableAt.congr_of_eventuallyEq ?_
  have h7 : ∀ᶠ r : ℝ in 𝓝 x, (r : ℂ) ∈ ball (x : ℂ) δ :=
    Complex.continuous_ofReal.continuousAt.eventually (isOpen_ball.mem_nhds (mem_ball_self hδ))
  filter_upwards [h7] with r hr
  rw [g2 r hr (by simp)]
  rfl

/-- **A real null set is null in the chart of a side of the arc.** -/
theorem pullStep : PullStep := by
  intro a y h V p q hf hU hr N hN
  have hV : V ⊆ half := (N15_8Fin.comp_closed hU).1.trans sdiff_subset
  set T : ℝ → ℝ := fun r => (value (ik h (realPt r))).re with hT
  have hTt : ∀ {t x : ℝ}, h (realPt t) = realPt x → T x = t := fun {t x} ht => by
    have h1 : ik h (realPt x) = realPt t := by rw [← ht, ik_left hf (N9_8.realPt_mem_closure_half t)]
    show (value (ik h (realPt x))).re = t
    rw [h1]; exact Complex.ofReal_re t
  set N₁ : Set ℝ := {x ∈ N | (∃ t : ℝ, h (realPt t) = realPt x) ∧ x ≠ 0 ∧ x ≠ y} with hN₁
  have h1 : DifferentiableOn ℝ T N₁ := by
    rintro x ⟨-, ⟨t, ht⟩, h0, h1⟩
    refine (ik_real hf hV ht (N19_1Rep.near_real hU (fun hm => ?_) ?_)).differentiableWithinAt
    · exact (hr x hm).elim h0 h1
    · rw [(frontier_strip hf).2.1, ← ht]
      exact mem_image_of_mem h (N9_8.realPt_mem_closure_half t)
  have h2 : volume (T '' N₁) = 0 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume h1
    (measure_mono_null (fun x hx => hx.1) hN)
  refine measure_mono_null (t := T '' N₁ ∪ {T 0, T y}) ?_ (measure_union_null h2 ((toFinite _).measure_zero _))
  rintro t ⟨x, hx, ht⟩
  by_cases h0 : x = 0
  · exact Or.inr (Or.inl (by rw [← h0]; exact (hTt ht).symm))
  by_cases h3 : x = y
  · exact Or.inr (Or.inr (by rw [← h3]; exact (hTt ht).symm))
  exact Or.inl ⟨x, ⟨hx, ⟨t, ht⟩, h0, h3⟩, hTt ht⟩

end IGBlueprint.Lib.N38_2Fin
