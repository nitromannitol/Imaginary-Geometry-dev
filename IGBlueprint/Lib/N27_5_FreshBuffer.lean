import IGBlueprint.CommonGate

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

theorem fresh_buffer {a : Passage} {s : ℝ} (hs : a.fresh s) :
    ∃ u v : ℝ, u < s ∧ s < v ∧ Icc u v ⊆ a.I ∧
      ContinuousOn a.pos (Icc u v) ∧ InjOn a.pos (Icc u v) ∧
      ∀ r ∈ Icc u v, a.isolatedIn (a.I ∩ Iic v) r := by
  obtain ⟨⟨d, hd, hI, hc, hinj, hl⟩, _, hiso⟩ := hs
  have h1 := hiso (Ioo (s-d) (s+d)) (Ioo_mem_nhds (by linarith) (by linarith))
  have hcs : ContinuousAt a.pos s := hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have h2 : ∀ᶠ r in 𝓝 s, r ∈ Ioo (s-d) (s+d) ∧
      a.pos r ∉ closure (a.pos '' ((a.I ∩ Iic s) \ Ioo (s-d) (s+d))) := by
    have hD : ∀ᶠ r in 𝓝 s, r ∈ Ioo (s-d) (s+d) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    exact hD.and (hcs.eventually (isClosed_closure.isOpen_compl.mem_nhds h1))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h2
  have hmem : ∀ r ∈ Icc (s - ε/2) (s + ε/2), r ∈ Ioo (s-d) (s+d) ∧
      a.pos r ∉ closure (a.pos '' ((a.I ∩ Iic s) \ Ioo (s-d) (s+d))) := by
    intro r hr
    apply hball
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hsub : Icc (s - ε/2) (s + ε/2) ⊆ Icc (s-d) (s+d) := fun r hr =>
    Ioo_subset_Icc_self (hmem r hr).1
  refine ⟨s - ε/2, s + ε/2, by linarith, by linarith, hsub.trans hI, hc.mono hsub,
    hinj.mono hsub, fun r hr => ?_⟩
  obtain ⟨hrd, hrF⟩ := hmem r hr
  have hvd := (hmem (s + ε/2) ⟨by linarith, le_rfl⟩).1
  have hd' : 0 < min (r - (s-d)) (s+d - r) :=
    lt_min (by linarith [hrd.1]) (by linarith [hrd.2])
  have hsm : Icc (r - min (r - (s-d)) (s+d - r)) (r + min (r - (s-d)) (s+d - r)) ⊆
      Icc (s-d) (s+d) := by
    intro w hw
    have h3 := min_le_left (r - (s-d)) (s+d - r)
    have h4 := min_le_right (r - (s-d)) (s+d - r)
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hsec : secantDomain (Icc (r - min (r - (s-d)) (s+d - r))
      (r + min (r - (s-d)) (s+d - r))) ⊆ secantDomain (Icc (s-d) (s+d)) :=
    fun p hp => ⟨hsm hp.1, hsm hp.2.1, hp.2.2⟩
  have hrI : r ∈ a.I := hI (Ioo_subset_Icc_self hrd)
  refine ⟨⟨_, hd', hsm.trans hI, hc.mono hsm, hinj.mono hsm,
    hl.1.mono hsec, fun p hp => hl.2 p (hsec hp)⟩, ⟨hrI, hr.2⟩, fun N hN => ?_⟩
  obtain ⟨N', hN'N, hN'o, hrN'⟩ := _root_.mem_nhds_iff.1 hN
  have hK : IsCompact (a.pos '' (Icc (s-d) (s+d) \ N')) :=
    (isCompact_Icc.diff hN'o).image_of_continuousOn (hc.mono sdiff_subset)
  have hsubset : closure (a.pos '' ((a.I ∩ Iic (s + ε/2)) \ N)) ⊆
      closure (a.pos '' ((a.I ∩ Iic s) \ Ioo (s-d) (s+d))) ∪
        a.pos '' (Icc (s-d) (s+d) \ N') := by
    refine closure_minimal ?_ (isClosed_closure.union hK.isClosed)
    rintro _ ⟨w, ⟨⟨hwI, hwv⟩, hwN⟩, rfl⟩
    by_cases hw : w ∈ Icc (s-d) (s+d)
    · exact Or.inr ⟨w, ⟨hw, fun h => hwN (hN'N h)⟩, rfl⟩
    · have hwv' : w ≤ s + ε/2 := hwv
      have hlt : w < s - d := by
        by_contra h
        exact hw ⟨not_lt.1 h, by linarith [hvd.2]⟩
      refine Or.inl (subset_closure ⟨w, ⟨⟨hwI, show w ≤ s by linarith⟩, fun h => ?_⟩, rfl⟩)
      exact absurd h.1 (by linarith)
  intro h
  rcases hsubset h with h | ⟨w, hw, he⟩
  · exact hrF h
  · have := hinj hw.1 (Ioo_subset_Icc_self hrd) he
    exact hw.2 (this ▸ hrN')
