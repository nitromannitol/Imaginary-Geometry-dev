import IGBlueprint.Lib.N4_1ItoDensity

/-! On a short live cell the three compensator densities are
integrated only over that cell. The singular original drift
remains integrable and the temporal velocity is read locally. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

theorem variation_of_live_cell {X M B J L D H : ℝ≥0 → ℝ}
    {f : ℝ≥0 → ℝ → ℝ} {V : ℝ≥0 × ℝ → ℝ} {b : ℝ → ℝ}
    {u v : ℝ≥0} (huv : u≤v) {e : ℝ}
    (hb : IntervalIntegrable b volume u v)
    (hV : IntervalIntegrable (fun r : ℝ => V (r.toNNReal,X v)) volume u v)
    (hJ : IntervalIntegrable (fun r : ℝ => V (r.toNNReal,X r.toNNReal)+D r.toNNReal*b r+H r.toNNReal) volume u v)
    (eB : B v-B u=∫ r in (u:ℝ)..v, b r)
    (eZ : f v (X v)-f u (X v)=∫ r in (u:ℝ)..v, V (r.toNNReal,X v))
    (eJ : J v-J u=∫ r in (u:ℝ)..v, V (r.toNNReal,X r.toNNReal)+D r.toNNReal*b r+H r.toNNReal)
    (eL : L v-L u=∫ r in (u:ℝ)..v, 2+|b r|)
    (hc : CellBounds X M B D H (fun p => V (p.1,X p.2)) e u v) :
    VariationEstimate X M B (fun t => t) D H J L (fun u v => f u (X v)) e u v := by
  refine ⟨hc.1,hc.2.1,hc.2.2.1,?_⟩
  rw [eB,eZ,eJ,eL]
  have hA : (v:ℝ)-u=∫ r in (u:ℝ)..v, (1:ℝ) := by simp
  rw [hA]
  have ht := temporal_remainder (ρ := fun _ => 1) (a := fun _ => 1)
    (NNReal.coe_le_coe.2 huv) intervalIntegrable_const hb intervalIntegrable_const hV hJ
    (e := e) (d := D u) (h := H u) ?_
  · convert ht using 2
    · simp only [abs_one]
      congr 1
      funext r
      ring
  · intro r hr
    have hm : r.toNNReal ∈ Icc u v := by
      rw [mem_Icc,← NNReal.coe_le_coe,← NNReal.coe_le_coe,
        Real.coe_toNNReal _ (u.coe_nonneg.trans hr.1)]
      exact hr
    obtain ⟨h₁,h₂,h₃⟩ := hc.2.2.2 _ hm
    have hh := abs_weighted_three (a := 1) (b := b r) (c := 1) h₁ h₂ h₃
    refine le_trans (le_of_eq ?_) hh
    congr 1
    ring

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.variation_of_live_cell
