import IGBlueprint.Lib.N29_4FullDriverLaw
import InteractingSLE.Foundations.Topology.JaniszewskiHalfPlane
import InteractingSLE.Spec.Sec6.DrivingCriterion

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.HalfPlaneSep

/-- Strict growth of a compact filled prefix creates a new relative
boundary point lying outside its earlier filling. -/
theorem new_boundary_of_fill_growth {A B : Set ℂ} (hA : IsCompact A) (hB : IsCompact B)
    (hAB : fillH A ⊂ fillH B) :
    ∃ z ∈ H \ fillH A, z ∈ frontier (H \ fillH B) := by
  have hsub : H \ fillH B ⊆ H \ fillH A := sdiff_subset_sdiff_right hAB.1
  have hnon : (H \ fillH B).Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun h => (not_isBounded_H_diff_fillH hB.isClosed hB.isBounded) (h.symm ▸ Bornology.isBounded_empty)
  by_contra! hno
  have hc : closure (H \ fillH B) ∩ (H \ fillH A) ⊆ H \ fillH B := by
    intro z hz
    by_contra h
    exact hno z hz.2 (by change z ∈ frontier (QuantumZipper.H \ fillH B); rw [(isOpen_H_diff_fillH hB.isBounded).frontier_eq]; exact ⟨hz.1,h⟩)
  have hh := (isPreconnected_H_diff_fillH hA.isClosed hA.isBounded).subset_of_closure_inter_subset
    (isOpen_H_diff_fillH hB.isBounded) (hnon.mono fun z hz => ⟨hsub hz,hz⟩) hc
  apply hAB.2
  intro z hz
  by_contra hh'
  exact (hh ⟨hz.1,hh'⟩).2 hz

/-- Two continuous paths with identical nested filled hulls, at a common
capacity clock, must agree at every physical time of nontrivial local
hull growth. -/
theorem collapse_of_hull_agreement {a : HalfPath} (ha : a.valid) {b : Stage}
    (hb : b.life = ⊤) (hgen : IsGeneratingTrace b.W b.life b.η) (hinf : Tendsto a.cap atTop atTop)
    (hEq : ∀ t, a.exterior t = H \ b.toDrive.hull (a.cap t)) : a.collapse b := by
  refine ⟨hb,hinf,hEq,fun t ht => ?_⟩
  have hηc : Continuous b.η := continuousOn_univ.1 (by simpa [hb] using hgen.2.1)
  have hfill (t : ℝ≥0) : fillH (a.track t) = fillH (b.track (a.cap t)) := by
    have h := hEq t
    rw [exterior_eq_fill ha] at h
    have hg := hgen.2.2 (a.cap t) (by simp [hb])
    have hg' : b.toDrive.hull (a.cap t) = fillH (b.track (a.cap t)) :=
      (fillH_eq_iff_isFilling_of_isClosed (N29_3.isCompact_image hηc _).isBounded (N29_3.isCompact_image hηc _).isClosed (fun z hz => hz.1)).1 hg
    rw [hg'] at h
    ext z
    have hA := fillH_subset_H (a.track t)
    have hB := fillH_subset_H (b.track (a.cap t))
    by_cases hz : z ∈ H
    · have hh := Set.ext_iff.1 h z
      simp only [Set.mem_sdiff,hz,true_and] at hh
      exact not_iff_not.mp hh
    · exact iff_of_false (fun h => hz (hA h)) (fun h => hz (hB h))
  have hnew (s u : ℝ≥0) (hsu : a.cap s < a.cap u) :
      ∃ p ∈ Ioc s u, ∃ v ∈ Ioc (a.cap s) (a.cap u), a.η p = b.η v := by
    have hs : s ≤ u := le_of_not_gt fun h => (not_lt_of_ge ((n29_3 a ha).2.2.2.1 h.le) hsu).elim
    have hK : fillH (a.track s) ⊂ fillH (a.track u) := by
      refine ssubset_iff_subset_ne.2 ⟨fillH_mono (image_mono (Icc_subset_Icc_right hs)),?_⟩
      intro h
      have ha' (t : ℝ≥0) := N29_3.two_mul_eq_hcap ha.1 ((n29_3 a ha).1 t) (prefix_hull ha t)
      have he : (⟨fillH (a.track s),prefix_hull ha s⟩ : HPHull) = ⟨fillH (a.track u),prefix_hull ha u⟩ := by
        exact Subtype.ext h
      have hs' : 2*(a.cap s:ℝ) = HPHull.hcap ⟨fillH (a.track s),prefix_hull ha s⟩ := ha' s
      have hu' : 2*(a.cap u:ℝ) = HPHull.hcap ⟨fillH (a.track u),prefix_hull ha u⟩ := ha' u
      rw [he,←hu'] at hs'
      exact (not_lt_of_ge (by exact_mod_cast (show (a.cap u : ℝ) ≤ a.cap s from by linarith [hs']))) hsu
    obtain ⟨z,hz,hzf⟩ := new_boundary_of_fill_growth (N29_3.isCompact_image ha.1 _) (N29_3.isCompact_image ha.1 _) hK
    have hzA : z ∈ a.track u := by
      rcases frontier_H_diff_fillH_subset (N29_3.isCompact_image ha.1 u).isBounded hzf with h|h
      · exact (ne_of_gt hz.1 h).elim
      · rwa [(N29_3.isCompact_image ha.1 u).isClosed.closure_eq] at h
    have hzB : z ∈ b.track (a.cap u) := by
      change z ∈ frontier (H \ fillH (a.track u)) at hzf
      rw [hfill u] at hzf
      rcases frontier_H_diff_fillH_subset (N29_3.isCompact_image hηc _).isBounded hzf with h|h
      · exact (ne_of_gt hz.1 h).elim
      · rwa [(N29_3.isCompact_image hηc _).isClosed.closure_eq] at h
    obtain ⟨p,hp,rfl⟩ := hzA
    obtain ⟨v,hv,he⟩ := hzB
    refine ⟨p,⟨?_,hp.2⟩,v,⟨?_,hv.2⟩,he.symm⟩
    · by_contra! h
      exact hz.2 (mem_fillH_of_mem_closure hz.1 (subset_closure ⟨p,⟨hp.1,h⟩,rfl⟩))
    · by_contra! h
      apply hz.2
      change a.η p ∈ fillH (a.track s)
      rw [hfill s]
      exact mem_fillH_of_mem_closure hz.1 (subset_closure ⟨v,⟨hv.1,h⟩,he⟩)
  by_cases h0 : t = 0
  · subst t; rw [ha.2.1,(n29_3 a ha).2.1,hgen.1]
  · apply eq_of_dist_eq_zero
    apply le_antisymm _ dist_nonneg
    apply le_of_forall_pos_le_add fun ε hε => ?_
    have hc := (hηc.comp (n29_3 a ha).2.2.1).continuousAt (x := t)
    obtain ⟨δ₁,hδ₁,h₁⟩ := Metric.continuousAt_iff.1 (ha.1.continuousAt (x := t)) (ε/2) (by positivity)
    obtain ⟨δ₂,hδ₂,h₂⟩ := Metric.continuousAt_iff.1 hc (ε/2) (by positivity)
    let δ := min (t:ℝ) (min δ₁ δ₂)/2
    have hδ : 0 < δ := div_pos (lt_min (by exact_mod_cast (pos_iff_ne_zero.2 h0)) (lt_min hδ₁ hδ₂)) two_pos
    have hs : t-δ.toNNReal < t := tsub_lt_self (pos_iff_ne_zero.2 h0) (Real.toNNReal_pos.2 hδ)
    have hu : t < t+δ.toNNReal := lt_add_of_pos_right _ (Real.toNNReal_pos.2 hδ)
    have hcap : a.cap (t-δ.toNNReal) < a.cap (t+δ.toNNReal) := by
      refine lt_of_le_of_ne ((n29_3 a ha).2.2.2.1 (hs.le.trans hu.le)) (fun h => ht ⟨_,_,hs,hu,h⟩)
    obtain ⟨p,hp,v,hv,he⟩ := hnew _ _ hcap
    obtain ⟨r,hr,hrc⟩ := cap_range_Icc ha hv.2
    have hrs : t-δ.toNNReal < r := by
      by_contra! hn
      exact (not_lt_of_ge ((n29_3 a ha).2.2.2.1 hn)) (hrc ▸ hv.1)
    have hdmem (r : ℝ≥0) (hl : t-δ.toNNReal ≤ r) (hh : r ≤ t+δ.toNNReal) : dist r t ≤ δ := by
      rw [NNReal.dist_eq,abs_le]
      have hδt : δ ≤ t := by dsimp [δ]; linarith [min_le_left (t:ℝ) (min δ₁ δ₂)]
      have hδt' : δ.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hδt
      have hl' : (t-δ.toNNReal : ℝ≥0) ≤ r := hl
      have hlow : (t:ℝ)-δ ≤ (r:ℝ) := by
        have hh : ((t-δ.toNNReal : ℝ≥0):ℝ) ≤ (r:ℝ) := by exact_mod_cast hl'
        rw [NNReal.coe_sub hδt',Real.coe_toNNReal _ hδ.le] at hh
        exact hh
      have hhigh : (r:ℝ) ≤ (t:ℝ)+δ := by
        have hh' : (r:ℝ) ≤ ((t+δ.toNNReal : ℝ≥0):ℝ) := by exact_mod_cast hh
        rw [NNReal.coe_add,Real.coe_toNNReal _ hδ.le] at hh'
        exact hh'
      constructor <;> linarith
    have hδ₁' : δ < δ₁ := by dsimp [δ]; linarith [min_le_right (t:ℝ) (min δ₁ δ₂),min_le_left δ₁ δ₂]
    have hδ₂' : δ < δ₂ := by dsimp [δ]; linarith [min_le_right (t:ℝ) (min δ₁ δ₂),min_le_right δ₁ δ₂]
    have hpa := h₁ ((hdmem p hp.1.le hp.2).trans_lt hδ₁')
    have hpb := h₂ ((hdmem r hrs.le hr).trans_lt hδ₂')
    change dist (b.η (a.cap r)) (b.η (a.cap t)) < ε/2 at hpb
    rw [hrc,←he] at hpb
    linarith [dist_triangle (a.η t) (a.η p) (b.η (a.cap t)),dist_comm (a.η t) (a.η p)]

end IGBlueprint.Lib.N29_4
