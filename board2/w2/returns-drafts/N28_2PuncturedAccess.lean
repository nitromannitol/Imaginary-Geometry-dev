import IGBlueprint.Lib.N30_1InteriorSlit
import IGBlueprint.Lib.N28_2InsideSlit

set_option autoImplicit false
noncomputable section

open Set Topology Metric

namespace IGBlueprint.Lib.N28_2

/-- An open connected planar region remains connected after a
single point is removed. In particular the short incoming slit
access in the old Jordan interior may also avoid the conic seed. -/
theorem connected_open_diff_point {U : Set ℂ} (hUo : IsOpen U) (hUc : IsConnected U) (p : ℂ) :
    IsConnected (U \ {p}) := by
  by_cases hp : p∈U
  · obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.1 hUo p hp
    let E := U \ {p}
    let B := ball p r \ {p}
    let S := {z : ℂ | 0<‖z‖ ∧ ‖z‖<1}
    let F := fun z : ℂ => p+(r:ℂ)*z
    have hEq : F '' S=B := by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        refine ⟨?_,?_⟩
        · rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
          exact mul_lt_of_lt_one_right hr hw.2
        · intro h
          have he : p+(r:ℂ)*w=p+0 := by simpa using h
          have hzero : (r:ℂ)*w=0 := add_left_cancel he
          exact (mul_ne_zero (by exact_mod_cast hr.ne') (norm_pos_iff.1 hw.1)) hzero
      · intro hz
        let w := (z-p)/(r:ℂ)
        refine ⟨w,⟨?_,?_⟩,?_⟩
        · exact norm_pos_iff.2 (div_ne_zero (sub_ne_zero.2 (fun he => hz.2 he)) (by exact_mod_cast hr.ne'))
        · rw [show w=(z-p)/(r:ℂ) from rfl,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,div_lt_one hr]
          simpa [mem_ball,dist_eq_norm] using hz.1
        · dsimp [F,w]
          field_simp [show (r:ℂ)≠0 by exact_mod_cast hr.ne']
          ring
    have hB : IsConnected B := hEq ▸ (N30_1InteriorSlit.isConnected_round_collar (show (0:ℝ)≤0 from le_rfl) (by norm_num : (0:ℝ)<1)).image F
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn)
    have hBE : B⊆E := fun z hz => ⟨hrU hz.1,hz.2⟩
    obtain ⟨x,hx⟩ := hB.nonempty
    let C := connectedComponentIn E x
    have hxE := hBE hx
    have hBC : B⊆C := hB.isPreconnected.subset_connectedComponentIn hx hBE
    have hEo : IsOpen E := hUo.sdiff isClosed_singleton
    have hCo : IsOpen C := hEo.connectedComponentIn
    have hCU : C⊆U := (connectedComponentIn_subset _ _).trans sdiff_subset
    have hAOpen : IsOpen (C ∪ {p}) := by
      rw [show C ∪ {p}=C ∪ ball p r from by
        ext z
        constructor
        · rintro (hz|hz)
          · exact Or.inl hz
          · exact Or.inr (mem_singleton_iff.1 hz ▸ mem_ball_self hr)
        · rintro (hz|hz)
          · exact Or.inl hz
          · by_cases hzp : z=p
            · exact Or.inr hzp
            · exact Or.inl (hBC ⟨hz,hzp⟩)]
      exact hCo.union isOpen_ball
    let D := ⋃ y ∈ E \ C, connectedComponentIn E y
    have hDo : IsOpen D := isOpen_iUnion fun _ => isOpen_iUnion fun _ => hEo.connectedComponentIn
    have hDdis : Disjoint (C ∪ {p}) D := by
      apply disjoint_left.2
      intro z hz hzD
      obtain ⟨y,hy,hzy⟩ := mem_iUnion₂.1 hzD
      rcases hz with hz|hz
      · have hsame : connectedComponentIn E y=C := (connectedComponentIn_eq hzy).trans (connectedComponentIn_eq hz).symm
        exact hy.2 (hsame ▸ mem_connectedComponentIn hy.1)
      · have hE' := connectedComponentIn_subset _ _ hzy
        exact hE'.2 hz
    have hcover : U⊆(C∪{p})∪D := by
      intro y hy
      by_cases h : y=p
      · exact Or.inl (Or.inr h)
      · have hyE : y∈E := ⟨hy,h⟩
        by_cases h' : y∈C
        · exact Or.inl (Or.inl h')
        · exact Or.inr (mem_iUnion₂.2 ⟨y,⟨hyE,h'⟩,mem_connectedComponentIn hyE⟩)
    have hAll : U⊆C∪{p} := hUc.isPreconnected.subset_left_of_subset_union hAOpen hDo hDdis hcover
      ⟨p,hp,Or.inr rfl⟩
    have hCE : C=E := (connectedComponentIn_subset _ _).antisymm fun y hy =>
      (hAll hy.1).resolve_right hy.2
    rw [← hCE]
    exact isConnected_connectedComponentIn_iff.2 hxE
  · rw [sdiff_eq_left.mpr (disjoint_singleton_right.2 hp)]
    exact hUc

end IGBlueprint.Lib.N28_2
