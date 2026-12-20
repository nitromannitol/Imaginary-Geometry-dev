import IGBlueprint.Lib.N5_2FiniteExtension
import IGBlueprint.Lib.N5_2RayGeometry
import IGBlueprint.Lib.N5_3GeneralPaste

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N5_2
open IGBlueprint

/-- A pocket of an outward real completion with both endpoints on the
actual prefix is a pocket of the finite curve itself. The chart and
both physical banks are identical. -/
theorem pocket_of_prefix {c d : Curve} {τ : ℝ} (hτ : τ∈Ioo (0:ℝ) 1)
    (hpre : d.part 0 τ=c) (hsub : c.trace⊆d.trace)
    (hadd : d.trace\c.trace⊆{pole}∪realPt '' (univ : Set ℝ))
    {p : Pocket} (hp : p.ofChord d) (hclose : p.last≤τ) :
    ∃ q : Pocket,q.ofChord c ∧ q.base=p.base ∧ q.chart=p.chart ∧ q.side=p.side ∧ q.first=p.first/τ ∧ q.last=p.last/τ := by
  let q : Pocket := {p with first:=p.first/τ,last:=p.last/τ}
  have hτI : τ∈unitInterval := ⟨hτ.1.le,hτ.2.le⟩
  have hq0 : 0≤q.first := div_nonneg hp.1 hτ.1.le
  have hql : q.first<q.last := (div_lt_div_iff_of_pos_right hτ.1).2 hp.2.1
  have hq1 : q.last≤1 := (div_le_one hτ.1).2 hclose
  have hrun (r : ℝ) (hr : r∈unitInterval) : c.run r=d.run (τ*r) := by
    rw [←hpre,normalized_prefix_run hτI hr]
  have hfirst : c.run q.first=d.run p.first := by
    rw [hrun _ ⟨hq0,hql.le.trans hq1⟩]
    change d.run (τ*(p.first/τ))=d.run p.first
    congr 1
    field_simp [hτ.1.ne']
  have hlast : c.run q.last=d.run p.last := by
    rw [hrun _ ⟨hq0.trans hql.le,hq1⟩]
    change d.run (τ*(p.last/τ))=d.run p.last
    congr 1
    field_simp [hτ.1.ne']
  have hArc : q.arc c=p.arc d := by
    unfold Pocket.arc
    rw [N4_5B.part_eq c q.first q.last,N4_5B.part_eq d p.first p.last]
    congr 1
    ext r
    change c.run (q.first+(q.last-q.first)*(r:ℝ))=d.run (p.first+(p.last-p.first)*(r:ℝ))
    rw [hrun _ ⟨by nlinarith [r.2.1],by nlinarith [r.2.2]⟩]
    change d.run (τ*(p.first/τ+(p.last/τ-p.first/τ)*(r:ℝ)))=_
    congr 1
    field_simp [hτ.1.ne']
  have hH : H\c.finiteTrace=H\d.finiteTrace := by
    ext z
    constructor
    · rintro ⟨hz,hzc⟩
      refine ⟨hz,fun hd=>?_⟩
      have he := hadd (show pt z∈d.trace\c.trace from ⟨hd,hzc⟩)
      rcases he with h|⟨x,_,he⟩
      · exact OnePoint.coe_ne_infty z h
      · have h := OnePoint.coe_injective he
        rw [←h] at hz
        change 0<(x:ℂ).im at hz
        simp at hz
    · exact fun hz=>⟨hz.1,fun hc=>hz.2 (hsub hc)⟩
  refine ⟨q,⟨hq0,hql,hq1,?_,?_,hp.2.2.2.2.2.1,?_,?_,?_,hp.2.2.2.2.2.2.2.2.2⟩,rfl,rfl,rfl,rfl,rfl⟩
  · change IsComp (H\c.finiteTrace) (points p.dom)
    rw [hH]
    exact hp.2.2.2.1
  · change StripChart p.chart (onSphere p.dom) (c.run q.first) (c.run q.last)
    rw [hfirst,hlast]
    exact hp.2.2.2.2.1
  · exact hp.2.2.2.2.2.2.1.mono_right hsub
  · rw [hArc]
    exact hp.2.2.2.2.2.2.2.1
  · rw [hArc]
    exact hp.2.2.2.2.2.2.2.2.1

end IGBlueprint.Lib.N5_2
