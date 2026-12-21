import IGBlueprint.Lib.N4_1WallLimits
import IGBlueprint.Lib.N4_1CommonTargetChart
import IGBlueprint.Lib.N4_1TargetWallLimit
import IGBlueprint.Lib.N4_1BoundaryAffine
import IGBlueprint.Lib.N4_1LaunchInverse

/-! Two actual launch charts for the same passive target agree after
translation at the root and one positive scaling, on the protected
physical inner cap and its real buffer. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

theorem common_initial_chart {N : Nest} {A B : Launch} (hN : N.valid) (hA : A.valid N) (hB : B.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    {φ ψ : ℂ → ℂ}
    (hE : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    (hF : IsHPHull (H \ Sec7.targetChange (B.wall x) '' (localCoord B.embed '' points N.outer.inside)))
    (hφ : IsMapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ)
    (hψ : IsMapOut (H \ Sec7.targetChange (B.wall x) '' (localCoord B.embed '' points N.outer.inside)) ψ) :
    ∃ c : ℝ, 0<c ∧
      (∀ y∈Icc L R, initialRealChart (B.wall x) ψ (B.wall y)/c=initialRealChart (A.wall x) φ (A.wall y)) ∧
      (∀ z∈closure (points N.inner.inside),
        targetInitialChart (B.wall x) ψ (localCoord B.embed z)=
          (c:ℂ)*targetInitialChart (A.wall x) φ (localCoord A.embed z)) := by
  obtain ⟨c,hc,d,he⟩ := common_target_cap_affine hN hA hB hx hφ hψ
  let F₀ := fun y : ℝ => reflectMapOut φ (Sec7.targetChangeReal (A.wall x) (A.wall y):ℂ)
  let G₀ := fun y : ℝ => reflectMapOut ψ (Sec7.targetChangeReal (B.wall x) (B.wall y):ℂ)
  have hmid : Icc L R⊆N.middle.flat := fun y hy =>
    ⟨hL.trans hy.1,hy.2.trans (hRx.trans hx.2).le⟩
  have hout : ∀ y∈Icc L R, y∈N.outer.flat := fun y hy =>
    Ioo_subset_Icc_self (contact_strict hN (cap_real_mem_closure hN.2.1 (hmid hy))).1
  have hz : (0:ℝ)∈Icc L R := ⟨(hLi.trans hN.1.1).le,(hN.1.2.1.trans hRi).le⟩
  have hwall : ∀ y∈Icc L R, G₀ y=(c:ℂ)*F₀ y+d := by
    intro y hy
    exact boundary_affine_of_tendsto (cap_real_mem_closure hN.2.2.1 (hout y hy)) he
      (target_wall_limit hN hA hx hL hLi hRi hRx hE hφ hy)
      (target_wall_limit hN hB hx hL hLi hRi hRx hF hψ hy)
  have hf0 : F₀ 0=reflectMapOut φ 0 := by simp [F₀,wall_origin hA]
  have hg0 : G₀ 0=reflectMapOut ψ 0 := by simp [G₀,wall_origin hB]
  have hr0 := congrArg Complex.re (hwall 0 hz)
  rw [hf0,hg0,add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,ofReal_re] at hr0
  refine ⟨c,hc,?_,?_⟩
  · intro y hy
    have h := centered_affine_values hc hz hwall y hy
    rw [hf0,hg0] at h
    exact h
  · intro z hzC
    have hH : 0≤z.im := closure_minimal
      (fun w hw => (show (0:ℝ)<w.im from inside_le_hWin hN.1 hw).le)
      (isClosed_le continuous_const continuous_im) hzC
    have haff : reflectMapOut ψ (Sec7.targetChange (B.wall x) (localCoord B.embed z))=
        (c:ℂ)*reflectMapOut φ (Sec7.targetChange (A.wall x) (localCoord A.embed z))+d := by
      rcases lt_or_eq_of_le hH with hp|hp
      · have hz' := closure_inner_upper_subset_outer hN hzC hp
        rw [reflectMapOut_of_pos ψ (Sec7.targetChange_mem_H (right_anchor_wall_pos hN hB hx) (embed_pt hB hz').2),
          reflectMapOut_of_pos φ (Sec7.targetChange_mem_H (right_anchor_wall_pos hN hA hx) (embed_pt hA hz').2)]
        exact he hz'
      · have hz' : z=(z.re:ℂ) := Complex.ext rfl (by simpa using hp.symm)
        have hflat := cap_real_mem_flat_of_closure hN.1 (hz' ▸ hzC)
        have hy : z.re∈Icc L R := ⟨hLi.le.trans hflat.1,hflat.2.trans hRi.le⟩
        rw [hz',localCoord_real hA (hout _ hy),localCoord_real hB (hout _ hy),
          Sec7.targetChange_ofReal,Sec7.targetChange_ofReal]
        exact hwall _ hy
    unfold targetInitialChart
    rw [haff,hr0,ofReal_add,ofReal_mul]
    ring

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.common_initial_chart
