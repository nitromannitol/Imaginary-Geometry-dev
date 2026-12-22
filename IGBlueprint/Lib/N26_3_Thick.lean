import IGBlueprint.Lib.N26_3_DiskCore

/-! 26.3: a simply connected proper domain has thick boundary. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem sc_thick {U : Window} (hu : U ≠ ⊤) (hc : scDomain U) : thickBoundary U := by
  obtain ⟨f, hf⟩ := hc
  have hopenU : IsOpen (onSphere U) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ U.isOpen
  set C : Set Sph := (onSphere U)ᶜ with hC
  have hCc : IsClosed C := hopenU.isClosed_compl
  have hCpre : IsPreconnected C := by
    rw [isPreconnected_iff_subset_of_fully_disjoint_closed hCc]
    intro A B hA hB hCAB hAB
    obtain ⟨O, Q, hO, hQ, hAO, hBQ, hOQ⟩ := normal_separation hA hB hAB
    have hKc : IsCompact ((O ∪ Q)ᶜ) := (hO.union hQ).isClosed_compl.isCompact
    have hKs : (O ∪ Q)ᶜ ⊆ onSphere U := by
      intro x hx
      by_contra hxU
      rcases hCAB (show x ∈ C from hxU) with h | h
      · exact hx (Or.inl (hAO h))
      · exact hx (Or.inr (hBQ h))
    obtain ⟨r, hr, hKV, hV⟩ := disk_core hf hKc hKs
    set V := (f ∘ pt) '' Metric.ball 0 r with hVdef
    set F := (f ∘ pt) '' Metric.closedBall 0 r with hFdef
    set J := (f ∘ pt) '' Metric.sphere 0 r with hJdef
    have hmaps : MapsTo pt (Metric.closedBall (0 : ℂ) r) disc := fun z hz =>
      ⟨z, Metric.closedBall_subset_ball hr.2 hz, rfl⟩
    have hcont : ContinuousOn (f ∘ pt) (Metric.closedBall (0 : ℂ) r) :=
      hf.2.2.2.1.comp OnePoint.continuous_coe.continuousOn hmaps
    have hFc : IsClosed F := ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn hcont).isClosed
    have hVU : V ⊆ onSphere U := by
      rintro x ⟨z, hz, rfl⟩
      exact hf.2.2.1.mapsTo (hmaps (Metric.ball_subset_closedBall hz))
    have hVF : V ⊆ F := image_mono Metric.ball_subset_closedBall
    have hFVJ : F ⊆ V ∪ J := by
      rw [hFdef, ← Metric.ball_union_sphere, image_union]
    have hJV : Disjoint J V := by
      rw [disjoint_left]
      rintro x ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
      have hzc : z ∈ Metric.closedBall (0 : ℂ) r := Metric.sphere_subset_closedBall hz
      have hwc : w ∈ Metric.closedBall (0 : ℂ) r := Metric.ball_subset_closedBall hw
      have h1 := hf.2.2.1.injOn (hmaps hwc) (hmaps hzc) he
      have h2 : w = z := OnePoint.coe_injective h1
      rw [h2, Metric.mem_ball] at hw
      rw [Metric.mem_sphere] at hz
      linarith
    have hJOQ : J ⊆ O ∪ Q := by
      intro x hx
      by_contra h
      exact disjoint_left.1 hJV hx (hKV h)
    have hJpre : IsPreconnected J :=
      (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ) r).image _
        (hcont.mono Metric.sphere_subset_closedBall)
    have h0V : f (pt 0) ∈ V := ⟨0, Metric.mem_ball_self hr.1, rfl⟩
    have key : ∀ O' Q' : Set Sph, IsOpen O' → IsOpen Q' → Disjoint O' Q' →
        (∀ x, x ∈ V ∨ x ∈ O' ∨ x ∈ Q') → J ⊆ O' → C ⊆ O' := by
      intro O' Q' hO' hQ' hd hcov hJO
      have hd2 : Disjoint (V ∪ O') (Q' \ F) := by
        rw [disjoint_left]
        rintro x (hx | hx) ⟨hxQ, hxF⟩
        · exact hxF (hVF hx)
        · exact disjoint_left.1 hd hx hxQ
      have hcov2 : (univ : Set Sph) ⊆ (V ∪ O') ∪ (Q' \ F) := by
        intro x _
        by_cases h1 : x ∈ V ∪ O'
        · exact Or.inl h1
        have hxQ : x ∈ Q' := by
          rcases hcov x with h | h | h
          · exact absurd (Or.inl h) h1
          · exact absurd (Or.inr h) h1
          · exact h
        refine Or.inr ⟨hxQ, fun hxF => ?_⟩
        rcases hFVJ hxF with h | h
        · exact h1 (Or.inl h)
        · exact h1 (Or.inr (hJO h))
      have hsub : (univ : Set Sph) ⊆ V ∪ O' := by
        rcases isPreconnected_univ.subset_or_subset (hV.union hO') (hQ'.sdiff hFc) hd2 hcov2 with h | h
        · exact h
        · exact absurd (hVF h0V) (h (mem_univ (f (pt 0)))).2
      intro x hx
      rcases hsub (mem_univ x) with h | h
      · exact absurd (hVU h) hx
      · exact h
    have hcov : ∀ x, x ∈ V ∨ x ∈ O ∨ x ∈ Q := fun x => by
      by_cases h : x ∈ O ∪ Q
      · exact Or.inr h
      · exact Or.inl (hKV h)
    rcases hJpre.subset_or_subset hO hQ hOQ hJOQ with h | h
    · left
      intro x hx
      have hxO := key O Q hO hQ hOQ hcov h hx
      rcases hCAB hx with hA' | hB'
      · exact hA'
      · exact absurd (hBQ hB') (disjoint_left.1 hOQ hxO)
    · right
      intro x hx
      have hxQ := key Q O hQ hO hOQ.symm (fun y => (hcov y).imp id Or.symm) h hx
      rcases hCAB hx with hA' | hB'
      · exact absurd hxQ (disjoint_left.1 hOQ (hAO hA'))
      · exact hB'
  rintro A ⟨z, hz, rfl⟩
  have hsub : C ⊆ connectedComponentIn C z := hCpre.subset_connectedComponentIn hz Subset.rfl
  have hpole : pole ∈ C := by
    rintro ⟨w, _, hw⟩
    exact OnePoint.coe_ne_infty w hw
  have hmiss : ∃ w : ℂ, w ∉ points U := by
    by_contra h
    push Not at h
    exact hu (TopologicalSpace.Opens.ext (eq_univ_of_forall h))
  obtain ⟨w, hw⟩ := hmiss
  have hwC : pt w ∈ C := by
    rintro ⟨v, hv, he⟩
    have h1 : v = w := OnePoint.coe_injective he
    exact hw (h1 ▸ hv)
  exact ⟨pole, hsub hpole, pt w, hsub hwC, (OnePoint.coe_ne_infty w).symm⟩

end IGBlueprint.Lib.N26_3
