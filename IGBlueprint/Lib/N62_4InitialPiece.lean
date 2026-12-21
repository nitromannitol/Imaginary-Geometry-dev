import IGBlueprint.Lib.N62_4RetainedPiece

set_option autoImplicit false
noncomputable section
open Set Topology Complex Metric
open scoped NNReal ComplexConjugate
namespace IGBlueprint.Lib.N62_4

/-- Before the first positive real contact the retained initial prefix is
a slit, and its symmetric full compact buffer has only the opening on
the real line. -/
theorem initial_retained_piece {η : ℝ≥0→ℂ} {q : ℝ≥0}
    (hc : Continuous η) (hi : InjOn η (Icc 0 q)) (h0 : η 0=0)
    (hH : ∀ t∈Ioc 0 q,0<(η t).im)
    {O : Set ℂ} (hO : IsOpen O) (hOs : MapsTo conj O O) (hRet : η '' Icc 0 q⊆O) :
    ∃ K : Set ℂ,IsCompact K ∧ IsPreconnected K ∧ IsPreconnected Kᶜ ∧
      MapsTo conj K K ∧ (0:ℂ)∈K ∧ η '' Icc 0 q⊆K ∧
      (∀ y : ℝ,(y:ℂ)∈K → y=0) ∧ K⊆O := by
  have hO0 : (0:ℂ)∈O := hRet ⟨0,⟨le_rfl,by positivity⟩,h0⟩
  have hH' (t : ℝ≥0) (ht : t≤q) : 0≤(η t).im := by
    rcases eq_or_lt_of_le (show (0:ℝ≥0)≤t by positivity) with he|he
    · rw [←he,h0,zero_im]
    · exact (hH t ⟨he,ht⟩).le
  have hReal (t : ℝ≥0) (ht : t≤q) (he : (η t).im=0) : (η t).re∈Icc 0 0 := by
    have ht0 : t=0 := by
      by_contra hn
      exact (ne_of_gt (hH t ⟨pos_iff_ne_zero.mpr hn,ht⟩)) he
    simp [ht0,h0]
  obtain ⟨R,hR,hRO⟩ := Metric.isOpen_iff.mp hO 0 hO0
  have hR' : 0<R/2 := by positivity
  obtain ⟨K,hK,hKc,hKfull,hKs,hK0,hKt,hKr,hKO⟩ :=
    exists_retained_piece (η:=η) (t:=0) (q:=q) (by positivity) hc hi h0 hH'
      (by simp [h0]) hH (l:=0) (r:=0) le_rfl le_rfl hReal
      (Z:=id) differentiableOn_id continuousOn_id (p:=0) (R:=R/2) (O:=O)
      (by rintro z ⟨v,hv,rfl⟩; have hv0 : v=0 := le_antisymm hv.2 hv.1; simp [hv0,h0,hR'.le])
      (by intro y hy; have hy0 : y=0 := le_antisymm hy.2 hy.1; simp [hy0,hR'.le])
      ((closedBall_subset_ball (by linarith)).trans hRO) hRet
  refine ⟨K,hK,hKc,hKfull,hKs,hK0,hKt,
    fun y hy=>le_antisymm (hKr y hy).2 (hKr y hy).1,?_⟩
  intro z hz
  rcases le_or_gt 0 z.im with h|h
  · exact hKO ⟨hz,h⟩
  · have hz' : conj z∈QuantumZipper.Hbar := by
      change 0≤(conj z).im
      rw [conj_im]
      linarith
    simpa using hOs (hKO ⟨hKs hz,hz'⟩)

end IGBlueprint.Lib.N62_4
