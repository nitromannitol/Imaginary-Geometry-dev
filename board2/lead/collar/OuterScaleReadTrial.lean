import IGBlueprint.Lib.N4_1CommonInitialOuter
import IGBlueprint.Lib.N4_1FlatL
import IGBlueprint.Lib.N4_1ProtectedChartInitial
import IGBlueprint.Lib.N4_1RecordControlVector
import IGBlueprint.Lib.N4_1CanonicalChartPrefix

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex QuantumZipper InteractingSLE IGBlueprint ConformalImage Zhan.Retarget
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

/-- The scale fixed by the protected inner record is the same scale
on the entire outer cap. -/
theorem common_initial_outer_scale {N : Nest} {A B : Launch} (hN : N.valid) (hA : A.valid N) (hB : B.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    {φ ψ : ℂ → ℂ}
    (hE : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    (hF : IsHPHull (H \ Sec7.targetChange (B.wall x) '' (localCoord B.embed '' points N.outer.inside)))
    (hφ : IsMapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ)
    (hψ : IsMapOut (H \ Sec7.targetChange (B.wall x) '' (localCoord B.embed '' points N.outer.inside)) ψ)
    {c : ℝ} (hc : 0<c)
    (hinner : ∀ z∈closure (points N.inner.inside), targetInitialChart (B.wall x) ψ (localCoord B.embed z)=
      (c:ℂ)*targetInitialChart (A.wall x) φ (localCoord A.embed z)) :
    ∀ z∈points N.outer.inside, targetInitialChart (B.wall x) ψ (localCoord B.embed z)=
      (c:ℂ)*targetInitialChart (A.wall x) φ (localCoord A.embed z) := by
  obtain ⟨c',hc',_,he⟩ := common_initial_chart_outer hN hA hB hx hL hLi hRi hRx hE hF hφ hψ
  obtain ⟨z,hz⟩ := nonempty_points_cap hN.1
  have hzO := inner_subset_outer hN hz
  have ha := right_anchor_wall_pos hN hA hx
  have hzH := (embed_pt hA hzO).2
  have htz : Sec7.targetChange (A.wall x) (localCoord A.embed z)∈H\
      (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) :=
    ⟨Sec7.targetChange_mem_H ha hzH,fun h => h.2 ⟨_,⟨z,hzO,rfl⟩,rfl⟩⟩
  have hzH' : targetInitialChart (A.wall x) φ (localCoord A.embed z)∈H := by
    unfold targetInitialChart
    rw [reflectMapOut_of_pos φ htz.1]
    change 0<(φ (Sec7.targetChange (A.wall x) (localCoord A.embed z))-((reflectMapOut φ 0).re:ℂ)).im
    rw [sub_im,ofReal_im,sub_zero]
    exact hφ.1.2.mapsTo htz
  have hnonzero : targetInitialChart (A.wall x) φ (localCoord A.embed z)≠0 := by
    intro he
    rw [he] at hzH'
    exact (not_lt_of_ge (show (0:ℂ).im≤0 from by simp)) hzH'
  have hcc : (c':ℂ)=(c:ℂ) :=
    mul_right_cancel₀ hnonzero ((he z hzO).symm.trans (hinner z (subset_closure hz)))
  have hcc' : c'=c := ofReal_injective hcc
  simpa only [hcc'] using he

/-- The chart's actual driver-center normalization equals its original
map-out real value at the root. -/
theorem record_image_center_zero {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ} {K : Set ℂ}
    (hW : Continuous W) (hW0 : W 0=0)
    (p : ProtectedChartGeometry W T a l r K (mapOut K)) (hK : IsHPHull K) :
    recordImageValue a K (fun _ => 0) 0=(reflectMapOut (mapOut K) 0).re := by
  unfold recordImageValue
  have h0 : (fun t : ℝ≥0 => W t) 0=0 := by simpa using hW0
  rw [←canonicalChart_at_zero (a:=a) (K:=K) (w:=fun t : ℝ≥0 => W t) h0]
  have h := p.initial_value hW hK (show (0:ℝ)≠a from p.pull.pos.ne)
  simp only [ofReal_zero,Sec7.targetChangeReal,zero_div] at h
  exact congrArg Complex.re h

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.common_initial_outer_scale
#print axioms IGBlueprint.Lib.N4_1.record_image_center_zero
