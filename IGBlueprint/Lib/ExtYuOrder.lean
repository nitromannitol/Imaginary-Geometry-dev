import IGBlueprint.Lib.ExtYuGeo
import InteractingSLE.Spec.Supplement.S9BOrder
import InteractingSLE.Spec.Supplement.WalkContinuum
import InteractingSLE.Spec.Sec7.Lemma613Geom

/-!
# Order and common arcs of three curves
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtYu

open QuantumZipper (H)
open InteractingSLE (closedLeftSide seedRayClosure HasOrderedProperCompletions)
open InteractingSLE.Supp9B

/-- The order of the pieces gives the order of the complete curves. -/
theorem order_complete {R L : ℝ≥0 → ℂ} (hR : IsProperCurve R) (hL : IsProperCurve L) (hR0 : R 0 = 0) (hL0 : L 0 = 0)
    (h : ∀ a c : ℝ≥0, HasOrderedProperCompletions R a L c) : range L ⊆ closedLeftSide R := by
  rintro _ ⟨c, rfl⟩
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0:ℝ≥0)) (b := c)).image hL.1).isBounded.exists_norm_le
  obtain ⟨a, ha⟩ := eventually_atTop.1 (tendsto_atTop.1 hR.2.2.2 (B + 1))
  obtain ⟨R', L', hR', hL', hord⟩ := h a c
  have e1 : ∀ t ≤ a, R' t = R t := hR'.2.2.2.2
  have e2 : ∀ t ≤ c, L' t = L t := hL'.2.2.2.2
  have hR'0 : R' 0 = 0 := by rw [e1 0 zero_le, hR0]
  have hL'0 : L' 0 = 0 := by rw [e2 0 zero_le, hL0]
  have key := mem_closedLeftSide_of_avoid (t := c) (isProperCurve_of_isProperCompletion hR') hR (by rw [hR'0]; rfl)
    (fun t ht => (e1 t ht).symm) (isProperCurve_of_isProperCompletion hL') (by rw [hL'0]; rfl)
    (by rw [hR'0, hL'0]) hord fun u hu s hs he => by
      rw [e2 u hu] at he
      have h1 := hB _ (mem_image_of_mem L ⟨zero_le, hu⟩)
      have h2 := ha s hs
      rw [he] at h1; linarith
  rwa [e2 c le_rfl] at key

theorem disjoint_sides {M : ℝ≥0 → ℂ} (hM : IsProperCurve M) (h0 : (M 0).im = 0) {z : ℂ} (hz : 0 < z.im)
    (hl : z ∈ leftSide M) (hr : z ∈ rightSide M) : False := by
  obtain ⟨h, -, h1, h2, -⟩ := exists_straightening_sides hM h0
  have hne : z ≠ rightRef M := by
    rintro rfl
    simp [rightRef, h0] at hz
    linarith
  exact lt_asymm (h1 z hl) (h2 z hr hne)

/-- A common point of the outer curves is on the middle one. -/
theorem mem_middle {L M R : ℝ≥0 → ℂ} (hM : IsProperCurve M) (hR : IsProperCurve R)
    (hM0 : M 0 = 0) (hR0 : R 0 = 0) (h1 : range L ⊆ closedLeftSide M)
    (h2 : range M ⊆ closedLeftSide R) {z : ℂ} (hz : 0 < z.im) (hzL : z ∈ range L) (hzR : z ∈ range R) :
    z ∈ range M := by
  have hM0' : (M 0).im = 0 := by rw [hM0]; rfl
  have h3 := range_subset_closedRightSide hR hM (by rw [hR0]; rfl) hM0' (by rw [hR0, hM0]) h2 hzR
  have hray : z ∈ seedRayClosure M → z ∈ range M := by
    rintro (h | h)
    · exact h
    · have := h.2; rw [hM0'] at this; exact absurd hz (not_lt.2 this)
  rcases h1 hzL with h | h
  · rcases h3 with h' | h'
    · exact (disjoint_sides hM hM0' hz h h').elim
    · exact hray h'
  · exact hray h

/-- Two curves that share an arc agree near one of its points. -/
theorem local_agree {R M : ℝ≥0 → ℂ} (hR : IsProperCurve R) (hM : IsProperCurve M) {a b : ℝ≥0} (hab : a < b)
    (h : ∀ t ∈ Ioo a b, R t ∈ range M) :
    ∃ t ∈ Ioo a b, ∃ r > 0, range R ∩ ball (R t) r = range M ∩ ball (R t) r := by
  have cR := InteractingSLE.Theorem14.WalkCont.isClosedEmbedding_of_isProperCurve hR
  have cM := InteractingSLE.Theorem14.WalkCont.isClosedEmbedding_of_isProperCurve hM
  obtain ⟨a', ha1, ha2⟩ := exists_between hab
  obtain ⟨b', hb1, hb2⟩ := exists_between ha2
  obtain ⟨c, hc1, hc2⟩ := exists_between hb1
  have hsub : ∀ t ∈ Icc a' b', R t ∈ range M := fun t ht => h t ⟨ha1.trans_le ht.1, ht.2.trans_lt hb2⟩
  set g : ℝ≥0 → ℝ≥0 := fun t => cM.isEmbedding.injective.hasLeftInverse.choose (R t) with hg
  have hgM : ∀ t ∈ Icc a' b', M (g t) = R t := fun t ht => by
    obtain ⟨s, hs⟩ := hsub t ht
    have := cM.isEmbedding.injective.hasLeftInverse.choose_spec s
    show M (cM.isEmbedding.injective.hasLeftInverse.choose (R t)) = R t
    rw [← hs, this]
  have hgc : ContinuousOn g (Icc a' b') := by
    rw [cM.isEmbedding.isInducing.continuousOn_iff]
    exact hR.1.continuousOn.congr hgM
  have hgi : InjOn g (Icc a' b') := fun x hx y hy he => hR.2.1 (by rw [← hgM x hx, ← hgM y hy, he])
  obtain ⟨lo, hi, h1, h2, h3⟩ := InteractingSLE.Sec7.Lemma613.exists_Ioo_subset_image hc1 hc2 hgc hgi
  have hcI : c ∈ Icc a' b' := ⟨hc1.le, hc2.le⟩
  have o1 : IsOpen (R '' (Ioo a' b')ᶜ)ᶜ := (cR.isClosedMap _ isOpen_Ioo.isClosed_compl).isOpen_compl
  have o2 : IsOpen (M '' (Ioo lo hi)ᶜ)ᶜ := (cM.isClosedMap _ isOpen_Ioo.isClosed_compl).isOpen_compl
  have m1 : R c ∈ (R '' (Ioo a' b')ᶜ)ᶜ := by
    rintro ⟨s, hs, he⟩; exact hs (hR.2.1 he ▸ ⟨hc1, hc2⟩)
  have m2 : R c ∈ (M '' (Ioo lo hi)ᶜ)ᶜ := by
    rintro ⟨s, hs, he⟩; rw [← hgM c hcI] at he; exact hs (hM.2.1 he ▸ ⟨h1, h2⟩)
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (o1.inter o2) _ ⟨m1, m2⟩
  refine ⟨c, ⟨ha1.trans hc1, hc2.trans hb2⟩, r, hr, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨s, rfl⟩, hs⟩
    have : s ∈ Ioo a' b' := by by_contra hn; exact (hb hs).1 ⟨s, hn, rfl⟩
    exact ⟨hsub s ⟨this.1.le, this.2.le⟩, hs⟩
  · rintro _ ⟨⟨s, rfl⟩, hs⟩
    have : s ∈ Ioo lo hi := by by_contra hn; exact (hb hs).2 ⟨s, hn, rfl⟩
    obtain ⟨t, ht, he⟩ := h3 this
    exact ⟨⟨t, by rw [← hgM t ht, he]⟩, hs⟩

end IGBlueprint.Lib.ExtYu
