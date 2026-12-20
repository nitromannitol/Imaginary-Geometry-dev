import IGBlueprint.Lib.N4_1ActualLocalChart
import Mathlib.Topology.MetricSpace.Thickening

/-! A positive real derivative along a compact real interval has a
single nearby complex collar with positive real derivative for all
nearby times. Its upper half remains convex and connected. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
namespace IGBlueprint.Lib.N4_1

theorem ambient_positive_collar {J : Set ℝ} {O C : Set ℂ} {t : ℝ}
    (ht : t∈J) (hO : IsOpen O) (hC : IsCompact C) (hCO : C⊆O)
    {d : ℝ → ℂ → ℂ} (hc : ContinuousOn (fun p : ℝ × ℂ => d p.1 p.2) (J ×ˢ O))
    (hp : ∀ z∈C, 0<(d t z).re) :
    ∃ A : Set ℝ, IsOpen A ∧ t∈A ∧ ∃ ε>0, thickening ε C⊆O ∧
      ∀ u∈J∩A, ∀ z∈thickening ε C, 0<(d u z).re := by
  let P := J ×ˢ O
  have hc' : Continuous (fun p : P => (d p.val.1 p.val.2).re) :=
    continuous_re.comp (continuousOn_iff_continuous_domRestrict.1 hc)
  have ho : IsOpen {p : P | 0<(d p.val.1 p.val.2).re} := isOpen_lt continuous_const hc'
  obtain ⟨N,hN,he⟩ := isOpen_induced_iff.1 ho
  have hNcover : ({t}:Set ℝ) ×ˢ C⊆N := by
    rintro ⟨u,z⟩ ⟨hu,hz⟩
    have htu : u=t := hu
    subst u
    have hmem : (⟨(t,z),ht,hCO hz⟩:P)∈{p : P | 0<(d p.val.1 p.val.2).re} := hp z hz
    rw [←he] at hmem
    exact hmem
  obtain ⟨A,B,hAo,hBo,hA,hB,hAB⟩ := generalized_tube_lemma isCompact_singleton hC hN hNcover
  obtain ⟨ε,hε,hεB⟩ := hC.exists_thickening_subset_open (hBo.inter hO) (fun z hz => ⟨hB hz,hCO hz⟩)
  refine ⟨A,hAo,hA (mem_singleton t),ε,hε,hεB.trans inter_subset_right,?_⟩
  intro u hu z hz
  have hmem : (⟨(u,z),hu.1,(hεB hz).2⟩:P)∈Subtype.val ⁻¹' N := hAB ⟨hu.2,(hεB hz).1⟩
  rw [he] at hmem
  exact hmem

end IGBlueprint.Lib.N4_1
