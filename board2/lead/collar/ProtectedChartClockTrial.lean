import IGBlueprint.Lib.N4_1ProtectedChartRegion

/-! The canonical driver value, positive derivative and curvature
are continuous on the entire protected record. The canonical square
derivative integrates to the actual image capacity. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1
variable {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

set_option maxHeartbeats 500000 in
theorem ProtectedChartGeometry.clock_read (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry W T a l r K φ) (hl : l<0) (hr : 0<r) (hra : r<a)
    (hK : IsHPHull K) (hφ : IsMapOut K φ) :
    let F := fun t : ℝ => canonicalChart a K (fun u => W u) t.toNNReal
    let D := fun t => (deriv (F t) (W t)).re
    let E := fun t => (deriv (deriv (F t)) (W t)).re
    ContinuousOn D (Icc 0 (T:ℝ)) ∧ ContinuousOn E (Icc 0 (T:ℝ)) ∧
    ContinuousOn (fun t => (F t (W t)).re) (Icc 0 (T:ℝ)) ∧
    (∀ t∈Icc 0 (T:ℝ), F t (W t)=(p.U (p.s (p.C t)):ℂ) ∧ 0<D t ∧ deriv (F t) (W t)=(D t:ℂ)) ∧
    ∀ t∈Icc 0 (T:ℝ), (∫ u in (0:ℝ)..t,D u^2)=p.s (p.C t) := by
  intro F D E
  obtain ⟨O,hO,hgraph⟩ := p.scaled_region hW hW0 hl hr hra hK hφ (k:=1) one_pos 0
  let g := fun t : ℝ => (t.toNNReal,W t)
  have hg : MapsTo g (Icc 0 (T:ℝ)) O := by
    intro t ht
    have h := hgraph t.toNNReal ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 ht.2⟩
    simpa only [g,Real.coe_toNNReal _ ht.1,div_one] using h
  have hgc : Continuous g := continuous_real_toNNReal.prodMk hW
  have hD : ContinuousOn D (Icc 0 (T:ℝ)) := by
    refine (hO.first.comp hgc.continuousOn hg).congr (fun t ht => ?_)
    have hm : min t.toNNReal T=t.toNNReal := min_eq_left (Real.toNNReal_le_iff_le_coe.2 ht.2)
    simp only [D,F,g,Function.comp_apply,hm,one_mul]
  have hE : ContinuousOn E (Icc 0 (T:ℝ)) := by
    have h := (hO.second.comp hgc.continuousOn hg).mul (continuousOn_const (c := (2:ℝ)))
    refine (show ContinuousOn (fun t => _ * (2:ℝ)) (Icc 0 (T:ℝ)) from h).congr (fun t ht => ?_)
    have hm : min t.toNNReal T=t.toNNReal := min_eq_left (Real.toNNReal_le_iff_le_coe.2 ht.2)
    simp only [E,F,g,Function.comp_apply,hm,one_mul]
    ring
  have hV : ContinuousOn (fun t => (F t (W t)).re) (Icc 0 (T:ℝ)) := by
    refine (hO.value.comp hgc.continuousOn hg).congr (fun t ht => ?_)
    have hm : min t.toNNReal T=t.toNNReal := min_eq_left (Real.toNNReal_le_iff_le_coe.2 ht.2)
    simp only [F,g,Function.comp_apply,hm,one_mul,sub_zero,div_one]
  let A := fun t : ℝ => reflectMapOut (mapOut (obstacle p.V K (p.C t))) ∘ mobC a (fun u => W u) p.vk t
  have hEq : ∀ t∈Icc 0 (T:ℝ), F t=A t := by
    intro t ht
    have he := p.canonical_eq hW hK (Real.toNNReal_le_iff_le_coe.2 ht.2)
    simpa only [F,A,Real.coe_toNNReal _ ht.1] using he
  have hdriver : ∀ t∈Icc 0 (T:ℝ), F t (W t)=(p.U (p.s (p.C t)):ℂ) ∧ 0<D t ∧
      deriv (F t) (W t)=(D t:ℂ) := by
    intro t ht
    dsimp only [D]
    rw [hEq t ht]
    exact p.driver t ht
  refine ⟨hD,hE,hV,hdriver,?_⟩
  have hRate := (p.pull.sep.isSep_of_lt (ENNReal.coe_lt_coe.2 p.hTS)).isRate p.pull.pos
  have hS : ContinuousOn (p.s ∘ p.C) (Icc 0 (T:ℝ)) := p.scont.comp hRate.continuousOn_clk (fun u hu => p.clock_mem hu)
  intro t ht
  have hsub : Icc 0 t⊆Icc 0 (T:ℝ) := Icc_subset_Icc_right ht.2
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hS.mono hsub)
    (fun u hu => by
      have hu' : u∈Ioo 0 (T:ℝ) := ⟨hu.1,hu.2.trans_le ht.2⟩
      change HasDerivAt (p.s ∘ p.C) (D u^2) u
      dsimp only [D]
      rw [hEq u (Ioo_subset_Icc_self hu')]
      exact p.clock u hu')
    ((hD.pow 2).mono hsub |>.intervalIntegrable_of_Icc (μ:=volume) ht.1)
  change (∫ u in (0:ℝ)..t,D u^2)=p.s (p.C t)-p.s (p.C 0) at he
  rw [show p.C 0=0 from clk_zero _,p.szero,sub_zero] at he
  exact he

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.ProtectedChartGeometry.clock_read
