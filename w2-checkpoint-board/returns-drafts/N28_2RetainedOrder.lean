import IGBlueprint.Lib.N28_2ActualGap
import IGBlueprint.Lib.N30_1CollarRestriction

set_option autoImplicit false
noncomputable section

open Set Metric
open scoped NNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The old Jordan circle is precisely the boundary image of its
actual reciprocal chart. Both inclusions use the closed chart,
including the single access at the return base. -/
theorem closure_chart_circle {a : PlaneRay} {u s : ℝ}
    (hg : a.geometricTo s) (hc : a.closes u s) :
    a.inv s '' (pt '' circle) = pt '' (a.η '' Icc u s) := by
  have hf : reciprocalDisk (a.trace s) s (a.inv s) := ((hg.2.2.2 s le_rfl).2.1).1
  have hi := closure_chart_injective hg hc
  have hJ := (N30_1RayLoops.closes_jordan (hg.2.2.1.mono fun _ hx => hx.2) hc).1
  have hfr : frontier (a.domain s) = pt '' (a.η '' Icc u s) := by
    rw [hc.2.2.2.2.2,unboundedComp_jordan_frontier hJ]
  rw [← hfr]
  apply subset_antisymm _ (N30_1CollarRestriction.frontier_subset_image_unitCircle_sphere hf.1)
  rintro _ ⟨z,⟨w,hw,rfl⟩,rfl⟩
  have hwcl : pt w∈closure disc := by
    rw [N20_0.closure_disc_eq_image]
    exact mem_image_of_mem _ (by rw [closure_ball _ one_ne_zero]; exact sphere_subset_closedBall hw)
  have hcl : a.inv s '' closure disc = closure (a.domain s) := by
    rw [image_closure_of_isCompact isClosed_closure.isCompact hf.1.2,hf.1.1.2.2.1.image_eq]
  rw [hf.1.1.2.1.1.frontier_eq]
  refine ⟨hcl ▸ mem_image_of_mem _ hwcl,?_⟩
  intro h
  obtain ⟨z,hz,he⟩ := hf.1.1.2.2.1.surjOn h
  have hEq := hi (subset_closure hz) hwcl he
  have hne : pt w∉disc := by
    rintro ⟨v,hv,he'⟩
    have hvw := OnePoint.coe_injective he'
    subst v
    exact (not_lt_of_ge (mem_sphere_zero_iff_norm.1 hw).ge) (mem_ball_zero_iff.1 hv)
  exact hne (hEq ▸ hz)

/-- All later physical visits to the old Jordan circle carry a
single strictly ordered angular coordinate. The old circle is read
in the injective closed reciprocal chart, so the order includes every
physical visit, even when the trace subsequently returns elsewhere. -/
theorem retained_physical_order {a : PlaneRay} {u s t : ℝ}
    (hg : a.geometricTo t) (hclose : a.closes u s) (hst : s<t)
    (hret : a.retained s t) :
    let e := if a.X s=0 then Side.left else Side.right
    let K := a.inv s '' (pt '' circle)
    let E := {v ∈ Ioc s t | pt (a.η v) ∈ K}
    ∃ ε∈Ioo (0:ℝ) fullTurn, ∃ x : ℝ→ℝ, StrictMonoOn x E ∧
      ∀ v∈E,x v∈Ioo 0 (fullTurn-ε) ∧
        pt (a.η v)=a.inv s (pt (cis (a.w s+e.sign*x v))) := by
  intro e K E
  let r := a.inward s
  let d := (t-s).toNNReal
  let C := {v ∈ Ioc 0 d | r.tip v∈circle}
  have hi := closure_chart_injective (N30_1PastGeometry.geometricTo_mono hg hst.le) hclose
  have hD : (d:ℝ)=t-s := Real.coe_toNNReal _ (sub_nonneg.2 hst.le)
  let τ := fun v : ℝ => (v-s).toNNReal
  have hτ (v : ℝ) (hv : v∈E) : (τ v:ℝ)=v-s := Real.coe_toNNReal _ (sub_nonneg.2 hv.1.1.le)
  have hstep (v : ℝ) (hv : v∈E) : r.tip (τ v)∈closure D ∧
      a.inv s (pt (r.tip (τ v)))=pt (a.η v) := by
    have hv' : s+(τ v:ℝ)=v := by rw [hτ v hv]; ring
    have h := (hg.2.2.2 s hst.le).2.2.2 (τ v) (by rw [hv']; exact hv.1.2)
    exact ⟨RadSew.tip_mem_closure h.1,by simpa only [hv'] using h.2.1⟩
  have hmem (v : ℝ) (hv : v∈E) : τ v∈C := by
    obtain ⟨z,⟨w,hw,rfl⟩,he⟩ := hv.2
    obtain ⟨hcl,hEq⟩ := hstep v hv
    have hS₁ : pt (r.tip (τ v))∈closure disc := by
      rw [N20_0.closure_disc_eq_image]; exact mem_image_of_mem _ hcl
    have hS₂ : pt w∈closure disc := by
      rw [N20_0.closure_disc_eq_image]
      exact mem_image_of_mem _ (by rw [closure_ball _ one_ne_zero]; exact sphere_subset_closedBall hw)
    have he' := OnePoint.coe_injective (hi hS₁ hS₂ (hEq.trans he.symm))
    refine ⟨⟨Real.toNNReal_pos.2 (sub_pos.2 hv.1.1),Real.toNNReal_le_toNNReal (sub_le_sub_right hv.1.2 s)⟩,he'.symm ▸ hw⟩
  obtain ⟨ε,hε,hgap,x,hx,hread⟩ := hret
  refine ⟨ε,hε,x ∘ τ,?_,?_⟩
  · intro v hv w hw hvw
    apply hx (hmem v hv) (hmem w hw)
    exact_mod_cast (show (τ v:ℝ)<(τ w:ℝ) by rw [hτ v hv,hτ w hw]; linarith)
  · intro v hv
    obtain ⟨hbound,he⟩ := hread (τ v) (hmem v hv)
    exact ⟨hbound,by rw [← he]; exact (hstep v hv).2.symm⟩

end IGBlueprint.Lib.N28_2
