import IGBlueprint.Lib.S2_N11_4FrDCut

/-!
# Node 11.4, the alternative domain: the domain and the hull of the fronts

The domain is the component of the complement of `halfᶜ ∪ K` next to the line. A family of curves in the closed
half plane whose closed union misses the cut, one of which reaches the line, lies in it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint
namespace Lib.N11_4FrD

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N14_1FinTrcInn

variable {B : EndBox} {e : End} {D : ℝ} {c : Curve} {r₀ : ℝ} {K : Set Sph}

/-- The front part of the box, with height `2`. -/
def fore : Set ℂ := {z : ℂ | z.re ∈ Icc (-1) 2 ∧ |z.im| ≤ 2}

theorem fore_sub : fore ⊆ EndBox.frame := fun z hz =>
  ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2]⟩

theorem convex_box (a b : ℝ) (h : ℝ) : Convex ℝ {z : ℂ | z.re ∈ Icc a b ∧ |z.im| ≤ h} := by
  have : {z : ℂ | z.re ∈ Icc a b ∧ |z.im| ≤ h} = Complex.reLm ⁻¹' Icc a b ∩ Complex.imLm ⁻¹' Icc (-h) h := by
    ext w; simp only [mem_ofPred_eq, abs_le, mem_Icc, mem_inter_iff, mem_preimage]; rfl
  rw [this]
  exact ((convex_Icc _ _).linear_preimage _).inter ((convex_Icc _ _).linear_preimage _)

theorem convex_obox (a b : ℝ) (h : ℝ) : Convex ℝ {z : ℂ | z.re ∈ Ioo a b ∧ |z.im| < h} := by
  have : {z : ℂ | z.re ∈ Ioo a b ∧ |z.im| < h} = Complex.reLm ⁻¹' Ioo a b ∩ Complex.imLm ⁻¹' Ioo (-h) h := by
    ext w; simp only [mem_ofPred_eq, abs_lt, mem_Ioo, mem_inter_iff, mem_preimage]; rfl
  rw [this]
  exact ((convex_Ioo _ _).linear_preimage _).inter ((convex_Ioo _ _).linear_preimage _)

/-- The cut misses the front part of the box. -/
theorem fore_off (hB : B.valid) (hBW : B.area ⊆ e.near (-D)) (hK : IsCut B e D c r₀ K) :
    Disjoint (B.F '' fore) K := by
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hk
  rcases hK.kinds _ hk with h | ⟨w, hw, h⟩ | ⟨-, h⟩
  · exact h (hBW ⟨z, fore_sub hz, rfl⟩)
  · have : w = z := hB.2.1 ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, by linarith [hw.2]⟩ (fore_sub hz) h
    subst this
    exact not_lt.2 hz.1.2 hw.1.1
  · exact h ⟨z, ⟨fore_sub hz, hz.1.2, hz.2⟩, rfl⟩

theorem trace_conn (d : Curve) : IsPreconnected d.trace := isPreconnected_Icc.image _ (N11_3Fin.run_cont d)

/-- **The domain, and the closed union `Y` of a family of curves inside it.** -/
theorem exists_domain (hB : B.valid) (hBW : B.area ⊆ e.near (-D)) (hr : r₀ ∈ Ioo (5 / 2 : ℝ) 4)
    (hK : IsCut B e D c r₀ K) {E : Set Curve} (hE : ∀ d ∈ E, d.start ∈ B.F '' fore ∧ d.trace ⊆ closure half)
    (hoff : Disjoint (closure (⋃ d ∈ E, d.trace)) K) {p₀ : Sph} (hp₀ : p₀ ∉ half) (hd : ∃ d ∈ E, p₀ ∈ d.trace) :
    ∃ U, IsComp (halfᶜ ∪ K)ᶜ U ∧ B.F '' {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5} ⊆ U ∧ B.F '' fore ⊆ U ∧
      (∀ p ∈ halfᶜ, p ∈ e.near (-D) → ∀ᶠ q in 𝓝[half] p, q ∈ U) ∧
      closure (⋃ d ∈ E, d.trace) ∩ half ⊆ U := by
  obtain ⟨C, c1, ⟨y, hy⟩, c3, c4⟩ := collar e D hK.closed hK.far hK.low
  have hcl : IsClosed (halfᶜ ∪ K) := N15_3Acc.isClosed_compl_half.union hK.closed
  have hU : IsComp (halfᶜ ∪ K)ᶜ (connectedComponentIn (halfᶜ ∪ K)ᶜ y) := ⟨y, c3 hy, rfl⟩
  have hCU : C ⊆ connectedComponentIn (halfᶜ ∪ K)ᶜ y := c1.subset_connectedComponentIn hy c3
  set U := connectedComponentIn (halfᶜ ∪ K)ᶜ y with hUd
  have hUs : U ⊆ (halfᶜ ∪ K)ᶜ := connectedComponentIn_subset _ _
  have hsh : ∀ p ∈ halfᶜ, p ∉ K → ∀ᶠ q in 𝓝 p, q ∈ half → q ∈ U := fun p hp hk =>
    (c4 p hp (by by_contra h; exact hk (hK.far h))).mono fun q hq h => hCU (hq h)
  have hEo : ∀ d ∈ E, Disjoint d.trace K := fun d hdE =>
    hoff.mono_left ((subset_biUnion_of_mem (u := fun d : Curve => d.trace) hdE).trans subset_closure)
  have h0 : ∀ d : Curve, d.start ∈ d.trace := fun d => mem_image_of_mem _ N11_3Fin.I0
  have hfh : B.F '' fore ⊆ half := (image_mono fore_sub).trans hB.2.2
  -- the box is in the domain
  have hfore : B.F '' fore ⊆ U := by
    obtain ⟨d, hdE, hpd⟩ := hd
    have h1 := along hcl hU hsh (trace_conn d) (hEo d hdE) ⟨p₀, hpd, Or.inl hp₀⟩
    have h2 := h1 ⟨h0 d, hfh (hE d hdE).1⟩
    have h3 := along hcl hU hsh ((convex_box (-1) 2 2).isPreconnected.image _ (hB.1.mono fore_sub))
      (fore_off hB hBW hK) ⟨d.start, (hE d hdE).1, Or.inr h2⟩
    exact fun p hp => h3 ⟨hp, hfh hp⟩
  have hEU : ∀ d ∈ E, d.trace ∩ half ⊆ U := fun d hdE =>
    along hcl hU hsh (trace_conn d) (hEo d hdE) ⟨d.start, h0 d, Or.inr (hfore (hE d hdE).1)⟩
  refine ⟨U, hU, ?_, hfore, ?_, ?_⟩
  · have hRf : {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5} ⊆ EndBox.frame := fun w hw =>
      ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2, hr.2]⟩, by linarith [hw.2]⟩
    have h3 := along hcl hU hsh ((convex_obox (-1) r₀ (8 / 5)).isPreconnected.image _ (hB.1.mono hRf)) hK.free
      ⟨B.F 0, mem_image_of_mem _ ⟨⟨by norm_num, by simp only [zero_re]; linarith [hr.1]⟩, by norm_num⟩,
        Or.inr (hfore (mem_image_of_mem _ ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩))⟩
    exact fun p hp => h3 ⟨hp, hB.2.2 (image_mono hRf hp)⟩
  · intro p hp hpn
    rw [eventually_nhdsWithin_iff]
    exact (c4 p hp hpn).mono fun q hq h => hCU (hq h)
  · rintro p ⟨hp, hph⟩
    have hpA : p ∈ (halfᶜ ∪ K)ᶜ := by
      rintro (k | k)
      exacts [k hph, disjoint_left.1 hoff hp k]
    have ho := hcl.isOpen_compl.connectedComponentIn (x := p)
    obtain ⟨q, hq, hq2⟩ := mem_closure_iff.1 hp _ ho (mem_connectedComponentIn hpA)
    obtain ⟨d, hdE, hqd⟩ := mem_iUnion₂.1 hq2
    have h1 : q ∈ U := hEU d hdE ⟨hqd, by
      by_contra k; exact connectedComponentIn_subset _ _ hq (Or.inl k)⟩
    rw [hUd, connectedComponentIn_eq h1, ← connectedComponentIn_eq hq]
    exact mem_connectedComponentIn hpA

end Lib.N11_4FrD
end IGBlueprint
