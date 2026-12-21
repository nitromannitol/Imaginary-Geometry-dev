import IGBlueprint.Lib.N28_2LateInterval
import IGBlueprint.Lib.N28_2ClosureDeck

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The genuine charged-side early hits determine the increasing
old-circle clock, including its orientation. Retain that clock for
the exact logarithmic deck comparison at the two actual visits. -/
theorem increasing_old_circle_clock {a : PlaneRay} {u s : ℝ}
    (hg : a.geometricTo s) (hclose : a.closes u s)
    (hEarly : let e := if a.X s=0 then Side.left else Side.right
      ∀ ε>0, ∃ v∈Ioo u (min s (u+ε)),∃ x∈Ioo 0 ε,
        pt (a.η v)=a.inv s (pt (cis (a.w s+e.sign*x)))) :
    let e := if a.X s=0 then Side.left else Side.right
    ∃ x : ℝ→ℝ,ContinuousOn x (Ioo u s) ∧ BijOn x (Ioo u s) (Ioo 0 fullTurn) ∧
      StrictMonoOn x (Ioo u s) ∧
      ∀ v∈Ioo u s,pt (a.η v)=a.inv s (pt (cis (a.w s+e.sign*x v))) := by
  let e := if a.X s=0 then Side.left else Side.right
  obtain ⟨x,hxc,hxb,hord,hread⟩ := old_circle_clock hg hclose e
  have hi := closure_chart_injective hg hclose
  have hangle {v y : ℝ} (hv : v∈Ioo u s) (hy : y∈Ioo 0 fullTurn)
      (he : pt (a.η v)=a.inv s (pt (cis (a.w s+e.sign*y)))) : x v=y := by
    have hEq := (hread v hv).symm.trans he
    have hcl (t : ℝ) : pt (cis t)∈closure disc := by
      rw [N20_0.closure_disc_eq_image]
      exact mem_image_of_mem _ (by rw [Metric.closure_ball _ one_ne_zero]; exact Metric.sphere_subset_closedBall (SectorSeparation.cis_mem_circle _))
    have hCis := OnePoint.coe_injective (hi (hcl _) (hcl _) hEq)
    have hxB := hxb.mapsTo hv
    have he' : e.sign=1 ∨ e.sign=(-1) := by cases e <;> norm_num [Side.sign]
    have hEq' := SectorSeparation.eq_of_cis_eq hCis
      (by rcases he' with h|h <;> rw [h] <;> unfold fullTurn at hxB hy <;> linarith [hxB.1,hxB.2,hy.1,hy.2])
      (by rcases he' with h|h <;> rw [h] <;> unfold fullTurn at hxB hy <;> linarith [hxB.1,hxB.2,hy.1,hy.2])
    rcases he' with h|h <;> rw [h] at hEq' <;> linarith
  have hmono : StrictMonoOn x (Ioo u s) := by
    rcases hord with h|h
    · exact h
    · exfalso
      let v₀ := (u+s)/2
      have hv₀ : v₀∈Ioo u s := ⟨by dsimp [v₀]; linarith [hclose.1],by dsimp [v₀]; linarith [hclose.1]⟩
      let δ := min (v₀-u) (x v₀)
      have hδ : 0<δ := lt_min (sub_pos.2 hv₀.1) (hxb.mapsTo hv₀).1
      obtain ⟨v,hv,y,hy,he⟩ := hEarly δ hδ
      have hv' : v∈Ioo u s := ⟨hv.1,hv.2.trans_le (min_le_left _ _)⟩
      have hvv : v<v₀ := by linarith [hv.2.trans_le (min_le_right s (u+δ)),min_le_left (v₀-u) (x v₀)]
      have hy' : y∈Ioo 0 fullTurn := ⟨hy.1,hy.2.trans_le ((min_le_right _ _).trans (hxb.mapsTo hv₀).2.le)⟩
      have hxy := hangle hv' hy' he
      have hh := h hv' hv₀ hvv
      linarith [hy.2,min_le_right (v₀-u) (x v₀)]
  exact ⟨x,hxc,hxb,hmono,hread⟩

end IGBlueprint.Lib.N28_2
