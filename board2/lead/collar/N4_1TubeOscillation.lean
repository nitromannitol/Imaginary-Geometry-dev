import IGBlueprint.Lib.N4_1ItoOscillation
import Mathlib.Topology.UniformSpace.HeineCantor

/-! The temporal derivative is sampled only on the protected part
of a moving chart. Uniform continuity on a compact space-time
neighborhood gives the required short-cell oscillations. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

theorem cell_bounds_of_compact_tube {T : ℝ≥0} {X M B D H : ℝ≥0 → ℝ}
    {V : ℝ≥0 × ℝ → ℝ} {P : Set (ℝ≥0 × ℝ)} (hp : IsCompact P)
    (hv : ContinuousOn V P) (hx : UniformContinuous X) (hm : UniformContinuous M)
    (hb : UniformContinuous B) (hd : UniformContinuous D) (hh : UniformContinuous H)
    {a : ℝ} (ha : 0 < a)
    (hP : ∀ u v : ℝ≥0, u≤v → v≤T → (v:ℝ)-u≤a → ∀ t ∈ Icc u v, ∀ x ∈ uIcc (X u) (X v), (t,x)∈P)
    (hgraph : ∀ t ≤ T, (t,X t)∈P) {e : ℝ} (he : 0 < e) :
    ∃ δ > 0, ∀ u v : ℝ≥0, u≤v → v≤T → (v:ℝ)-u≤δ →
      CellBounds X M B D H (fun p => V (p.1,X p.2)) e u v := by
  obtain ⟨r,hr,hr'⟩ := Metric.uniformContinuousOn_iff.1 (hp.uniformContinuousOn_of_continuous hv) e he
  obtain ⟨d,hd',hd''⟩ := Metric.uniformContinuous_iff.1 hx r hr
  obtain ⟨b, hb',hb''⟩ := cell_bounds_of_uniform hx hm hb hd hh
    (uniformContinuous_const : UniformContinuous (fun _ : ℝ≥0 × ℝ≥0 => (0:ℝ))) e he
  let δ := min a (min b (d/2))
  refine ⟨δ,lt_min ha (lt_min hb' (half_pos hd')),?_⟩
  intro u v huv hvT hδ
  have ha' := hδ.trans (min_le_left _ _)
  have hb₀ := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd₀ := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hX,hM,hB,hother⟩ := hb'' u v huv hb₀
  refine ⟨hX,hM,hB,?_⟩
  intro t ht
  obtain ⟨_,hD,hH⟩ := hother t ht
  have h1 : dist v t < d := by
    rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 ht.2))]
    exact ((sub_le_sub_left (NNReal.coe_le_coe.2 ht.1) _).trans hd₀).trans_lt (half_lt_self hd')
  have h2 : dist (t,X v) (t,X t) < r := by
    rw [Prod.dist_eq,dist_self,max_lt_iff]
    exact ⟨hr,hd'' h1⟩
  exact ⟨(by rw [← Real.dist_eq]; exact (hr' _ (hP u v huv hvT ha' t ht (X v) right_mem_uIcc)
    _ (hgraph t (ht.2.trans hvT)) h2).le),hD,hH⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.cell_bounds_of_compact_tube
