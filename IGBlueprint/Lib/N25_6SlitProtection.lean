import IGBlueprint.Lib.N25_6SlitRealBanks

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper

/-- Every nonzero real point has a collar disjoint from the full
compact prefix of a slit whose only real point is its launch. -/
theorem slit_prefix_protected {γ : ℝ→ℂ} {t : ℝ} (ht : 0≤t)
    (hc : ContinuousOn γ (Icc 0 t)) (h0 : γ 0=0)
    (hH : MapsTo γ (Ioc 0 t) H) {x : ℝ} (hx : x≠0) :
    ∃ r>0,Disjoint (ball (x:ℂ) r) (γ '' Icc 0 t) := by
  have hK : IsCompact (γ '' Icc 0 t) := isCompact_Icc.image_of_continuousOn hc
  have hxK : (x:ℂ)∉γ '' Icc 0 t := by
    rintro ⟨u,hu,he⟩
    rcases hu.1.eq_or_lt with h|h
    · rw [←h,h0] at he
      exact hx (Complex.ofReal_eq_zero.1 he.symm)
    · have hmem := hH ⟨h,hu.2⟩
      rw [he] at hmem
      exact absurd (show (0:ℝ)<(x:ℂ).im from hmem) (by simp)
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.1 (hK.isClosed.isOpen_compl.mem_nhds hxK)
  exact ⟨r,hr,Set.disjoint_left.2 fun w hw hk=>hB hw hk⟩

/-- The single chosen protected collar avoids every earlier prefix. -/
theorem slit_prefix_protected_all {γ : ℝ→ℂ} {t : ℝ} (ht : 0≤t)
    (hc : ContinuousOn γ (Icc 0 t)) (h0 : γ 0=0)
    (hH : MapsTo γ (Ioc 0 t) H) {x : ℝ} (hx : x≠0) :
    ∃ r>0,∀ u∈Icc 0 t,Disjoint (ball (x:ℂ) r) (γ '' Ioc 0 u) := by
  obtain ⟨r,hr,hD⟩ := slit_prefix_protected ht hc h0 hH hx
  refine ⟨r,hr,fun u hu=>hD.mono_right (image_mono ?_)⟩
  exact fun v hv=>⟨hv.1.le,hv.2.trans hu.2⟩

end IGBlueprint.Lib.N25_6
