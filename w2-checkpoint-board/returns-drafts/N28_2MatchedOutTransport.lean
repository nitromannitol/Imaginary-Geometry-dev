import IGBlueprint.Lib.N28_2AgreementTransport

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

namespace LocalClockMatch

/-- A short source interval whose image lies in the interior of the
inverse clock window has an inverse correspondence on the entire
image interval. -/
theorem inverse_maps_interval {k : ℝ} {a A : Passage} {s u r t : ℝ}
    (M : LocalClockMatch k a A s u) (N : LocalClockMatch k A a u s)
    (hmap : MapsTo N.R N.J M.J) (hinv : ∀ y ∈ N.J, M.R (N.R y) = y)
    (hrt : r ≤ t) (hI : Icc r t ⊆ M.J)
    (hNJ : MapsTo M.R (Icc r t) (interior N.J)) :
    (∀ y ∈ Icc (M.R r) (M.R t), N.J ∈ 𝓝 y) ∧
      MapsTo N.R (Icc (M.R r) (M.R t)) (Icc r t) := by
  have hsur := intermediate_value_Icc hrt (M.cont.mono hI)
  refine ⟨?_,?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := hsur hy
    exact mem_interior_iff_mem_nhds.1 (hNJ hz)
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := hsur hy
    have hRJ : M.R z ∈ N.J := interior_subset (hNJ hz)
    have he := M.mono.injOn (hmap hRJ) (hI hz) (hinv _ hRJ)
    exact he.symm ▸ hz

/-- The matched outgoing condition, including the lifted weighted
secants, transfers to both pointed local clock correspondences. -/
theorem matchedOut {k : ℝ} {a b A B : Passage} {s t u v : ℝ}
    (M : LocalClockMatch k a A s u) (N : LocalClockMatch k b B t v)
    (ha : ContinuousOn a.pos a.I) (hb : ContinuousOn b.pos b.I)
    (hA : ContinuousOn A.pos A.I) (hB : ContinuousOn B.pos B.I)
    (hia : OrdConnected a.I) (hib : OrdConnected b.I)
    (hiA : OrdConnected A.I) (hiB : OrdConnected B.I)
    (hsa : a.localArc s) (htb : b.localArc t) (h : a.matchedOut b k s t) : A.matchedOut B k u v := by
  obtain ⟨r,hr,w,hw,hsr,htw,hag⟩ := h
  obtain ⟨M',hMmap,hMinv⟩ := M.symm_exact
  obtain ⟨N',hNmap,hNinv⟩ := N.symm_exact
  have hMR : Tendsto M.R (𝓝 s) (𝓝 u) := by
    rw [← M.center]; exact (M.cont s (mem_of_mem_nhds M.nhds)).continuousAt M.nhds
  have hNR : Tendsto N.R (𝓝 t) (𝓝 v) := by
    rw [← N.center]; exact (N.cont t (mem_of_mem_nhds N.nhds)).continuousAt N.nhds
  have hMJ : M.J ∩ M.R ⁻¹' interior M'.J ∈ 𝓝 s := inter_mem M.nhds
    (hMR (interior_mem_nhds.2 M'.nhds))
  have hNJ : N.J ∩ N.R ⁻¹' interior N'.J ∈ 𝓝 t := inter_mem N.nhds
    (hNR (interior_mem_nhds.2 N'.nhds))
  obtain ⟨δ,hδ,hballM⟩ := Metric.mem_nhds_iff.1 hMJ
  obtain ⟨ε,hε,hballN⟩ := Metric.mem_nhds_iff.1 hNJ
  let d := min δ (r-s)
  let e := min ε (w-t)
  have hd : 0 < d := lt_min hδ (sub_pos.2 hsr)
  have he : 0 < e := lt_min hε (sub_pos.2 htw)
  obtain ⟨x,hx,y,hy,hxI,hyI,heq⟩ := sameOut_short ha hb hia hib hsa htb hd he
    ⟨r,hr,w,hw,hsr,htw,hag.1⟩
  have hxJ : Icc s x ⊆ M.J ∩ M.R ⁻¹' interior M'.J := by
    intro z hz
    apply hballM
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.2 hz.1)]
    exact (sub_lt_iff_lt_add.2 (by linarith [hz.2,hx.2])).trans_le (min_le_left _ _)
  have hyJ : Icc t y ⊆ N.J ∩ N.R ⁻¹' interior N'.J := by
    intro z hz
    apply hballN
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.2 hz.1)]
    exact (sub_lt_iff_lt_add.2 (by linarith [hz.2,hy.2])).trans_le (min_le_left _ _)
  have hxr : x < r := by linarith [hx.2,min_le_right δ (r-s)]
  have hyw : y < w := by linarith [hy.2,min_le_right ε (w-t)]
  have ⟨hMx,hMxMap⟩ := M.inverse_maps_interval M' hMmap hMinv hx.1.le
    (hxJ.trans inter_subset_left) (hxJ.trans inter_subset_right)
  have ⟨hNy,hNyMap⟩ := N.inverse_maps_interval N' hNmap hNinv hy.1.le
    (hyJ.trans inter_subset_left) (hyJ.trans inter_subset_right)
  have hpieceM := M.piece_eq hx.1 (hxJ.trans inter_subset_left) hA hiA
  have hpieceN := N.piece_eq hy.1 (hyJ.trans inter_subset_left) hB hiB
  have hmatch := agreesOn_of_clock_maps M' N' hMx hNy
    (hMxMap.mono_right (Icc_subset_Icc_right hxr.le))
    (hNyMap.mono_right (Icc_subset_Icc_right hyw.le))
    (hpieceM.symm.trans (heq.trans hpieceN)) hag
  rw [M.center,N.center] at hmatch
  refine ⟨M.R x,M.target (hxJ ⟨hx.1.le,le_rfl⟩).1,N.R y,N.target (hyJ ⟨hy.1.le,le_rfl⟩).1,?_,?_,hmatch⟩
  · rw [← M.center]; exact M.mono (mem_of_mem_nhds M.nhds) (hxJ ⟨hx.1.le,le_rfl⟩).1 hx.1
  · rw [← N.center]; exact N.mono (mem_of_mem_nhds N.nhds) (hyJ ⟨hy.1.le,le_rfl⟩).1 hy.1

end LocalClockMatch

end IGBlueprint.Lib.N28_2
