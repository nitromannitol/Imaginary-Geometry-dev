import IGBlueprint.Lib.N4_1ItoTaylor
import IGBlueprint.Lib.N4_1TransportAC
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Instances.NNReal.Lemmas

/-! A collection of local open chart regions around the graph
combines into a single open region. All derivative identities
are local and the continuous functions agree on overlaps. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

structure RealChartRegion (T : ℝ≥0) (f d h j : ℝ≥0 → ℝ → ℝ) (V : ℝ≥0 × ℝ → ℝ)
    (O : Set (ℝ≥0 × ℝ)) : Prop where
  opened : IsOpen O
  value : ContinuousOn (fun p => f p.1 p.2) O
  velocity : ContinuousOn V O
  first : ContinuousOn (fun p => d p.1 p.2) O
  second : ContinuousOn (fun p => h p.1 p.2) O
  third : ContinuousOn (fun p => j p.1 p.2) O
  spatial : ∀ p∈O, HasDerivAt (f p.1) (d p.1 p.2) p.2 ∧
    HasDerivAt (d p.1) (2*h p.1 p.2) p.2 ∧ HasDerivAt (h p.1) (j p.1 p.2) p.2
  temporal : ∀ r : ℝ, 0<r → r<T → ∀ x, (r.toNNReal,x)∈O →
    HasDerivAt (fun t : ℝ => f t.toNNReal x) (V (r.toNNReal,x)) r

theorem exists_open_chart_region {T : ℝ≥0} {X : ℝ≥0 → ℝ}
    {f d h j : ℝ≥0 → ℝ → ℝ} {V : ℝ≥0 × ℝ → ℝ}
    (hlocal : ∀ t∈Icc 0 T, ∃ O, (t,X t)∈O ∧ RealChartRegion T f d h j V O) :
    ∃ O, RealChartRegion T f d h j V O ∧ ∀ t∈Icc 0 T, (t,X t)∈O := by
  classical
  let J := Icc (0:ℝ≥0) T
  let A (t : J) := Classical.choose (hlocal t t.2)
  have hA (t : J) := Classical.choose_spec (hlocal t t.2)
  let O := ⋃ t : J, A t
  have ho (t : J) : RealChartRegion T f d h j V (A t) := (hA t).2
  have hopen (t : J) := (ho t).opened
  refine ⟨O,⟨isOpen_iUnion hopen,
    (continuousOn_iUnion_iff_of_isOpen hopen).2 (fun t => (ho t).value),
    (continuousOn_iUnion_iff_of_isOpen hopen).2 (fun t => (ho t).velocity),
    (continuousOn_iUnion_iff_of_isOpen hopen).2 (fun t => (ho t).first),
    (continuousOn_iUnion_iff_of_isOpen hopen).2 (fun t => (ho t).second),
    (continuousOn_iUnion_iff_of_isOpen hopen).2 (fun t => (ho t).third),?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨t,ht⟩ := mem_iUnion.1 hp
    exact (ho t).spatial p ht
  · intro r hr hrT x hx
    obtain ⟨t,ht⟩ := mem_iUnion.1 hx
    exact (ho t).temporal r hr hrT x ht
  · intro t ht
    exact mem_iUnion.2 ⟨⟨t,ht⟩,(hA ⟨t,ht⟩).1⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.exists_open_chart_region

/-! A moving real mark can be differentiated in a local open
space-time region using the continuous first spatial derivative. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 400000 in
theorem chart_region_mark_deriv {T : ℝ≥0} {x : ℝ → ℝ} {f d h j : ℝ≥0 → ℝ → ℝ}
    {V : ℝ≥0 × ℝ → ℝ} {O : Set (ℝ≥0 × ℝ)} (hO : RealChartRegion T f d h j V O)
    {t u : ℝ} (ht : t∈Ioo 0 (T:ℝ)) (hx : HasDerivAt x u t)
    (hgraph : (t.toNNReal,x t)∈O) :
    HasDerivAt (fun r : ℝ => f r.toNNReal (x r))
      (V (t.toNNReal,x t)+d t.toNNReal (x t)*u) t := by
  let A := fun r : ℝ => dslope (f r.toNNReal) (x t) (x r)
  let d₀ := d t.toNNReal (x t)
  refine moving_real_deriv (f := fun r => f r.toNNReal) (hO.temporal t ht.1 ht.2 _ hgraph) hx A ?_ ?_
  · apply Metric.tendsto_nhds.2
    intro ε hε
    let ψ := fun p : ℝ × ℝ => (p.1.toNNReal,p.2)
    have hψ : Continuous ψ := (continuous_real_toNNReal.comp continuous_fst).prodMk continuous_snd
    let O' := ψ ⁻¹' O
    have hO' : IsOpen O' := hO.opened.preimage hψ
    have hp : (t,x t)∈O' := hgraph
    have hd : ContinuousOn (fun p : ℝ × ℝ => d p.1.toNNReal p.2) O' :=
      hO.first.comp hψ.continuousOn (fun _ h => h)
    have hdn := (hd.continuousAt (hO'.mem_nhds hp)) (ball_mem_nhds d₀ (half_pos hε))
    have ho : O'∩{p : ℝ × ℝ | d p.1.toNNReal p.2∈ball d₀ (ε/2)} ∈𝓝 (t,x t) :=
      inter_mem (hO'.mem_nhds hp) hdn
    obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.1 ho
    filter_upwards [ball_mem_nhds t hδ,hx.continuousAt (ball_mem_nhds (x t) hδ)] with r hr hxr
    have hsub (z : ℝ) (hz : z∈uIcc (x t) (x r)) :
        (r.toNNReal,z)∈O ∧ |d r.toNNReal z-d₀|<ε/2 := by
      have h : (r,z)∈ball (t,x t) δ := by
        rw [mem_ball,Prod.dist_eq,max_lt_iff]
        refine ⟨hr,?_⟩
        rw [Real.dist_eq]
        exact (abs_sub_left_of_mem_uIcc hz).trans_lt hxr
      obtain ⟨h₁,h₂⟩ := hδ' h
      exact ⟨h₁,by simpa only [mem_setOf_eq,mem_ball,Real.dist_eq] using h₂⟩
    rw [Real.dist_eq]
    by_cases he : x r=x t
    · rw [show A r = d r.toNNReal (x t) by
        rw [show A r=dslope (f r.toNNReal) (x t) (x r) from rfl,he,dslope_same]
        exact (hO.spatial _ (hsub (x t) left_mem_uIcc).1).1.deriv]
      exact (hsub _ left_mem_uIcc).2.trans (half_lt_self hε)
    · let g := fun z => f r.toNNReal z-d₀*z
      have hh (z : ℝ) (hz : z∈uIcc (x t) (x r)) :
          HasDerivAt g (d r.toNNReal z-d₀) z := by
        have hh : HasDerivAt (fun y : ℝ => d₀*y) d₀ z := by simpa using (hasDerivAt_id' z).const_mul d₀
        exact (hO.spatial _ (hsub z hz).1).1.sub hh
      have hb := abs_diff_slope hh (fun z hz => (hsub z hz).2.le)
      have heq : A r-d₀=(g (x r)-g (x t))/(x r-x t) := by
        rw [show A r=dslope (f r.toNNReal) (x t) (x r) from rfl,dslope_of_ne _ he,slope_def_field]
        dsimp only [g]
        field_simp [sub_ne_zero.2 he]
        ring
      rw [heq,abs_div]
      exact ((div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 he))).2 hb).trans_lt (half_lt_self hε)
  · intro r
    simpa only [smul_eq_mul] using (sub_smul_dslope (f r.toNNReal) (x t) (x r)).symm

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.chart_region_mark_deriv
