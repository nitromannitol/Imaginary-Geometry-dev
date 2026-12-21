import IGBlueprint.Lib.N3_2ZhanLaunchDrift

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N3_2

/-- A global bounded continuous correction agreeing with the actual
intermediate correction throughout any compact collar in the
nonnegative first-gap and positive intermark-gap domain. -/
theorem intermediate_correction_clip {k ρ ε M : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    (hε : 0<ε) (hM : ε≤M) :
    ∃ F : ℝ  ×  ℝ  →  ℝ,Continuous F ∧ (∃ C : ℝ,∀ z,|F z|≤C) ∧
      ∀ x d : ℝ,x∈Icc (0:ℝ) M  →  d∈Icc ε M  →
        F (x,d)=intermediateLaunchDrift k ρ x (x+d) := by
  let S := Icc (0:ℝ) M ×ˢ Icc ε M
  let C : ℝ  ×  ℝ  →  ℝ  ×  ℝ := fun z=>(min (max z.1 0) M,min (max z.2 ε) M)
  let D : ℝ  ×  ℝ  →  ℝ  ×  ℝ := fun z=>(z.1,z.1+z.2)
  have hC : Continuous C := ((continuous_fst.max continuous_const).min continuous_const).prodMk
    ((continuous_snd.max continuous_const).min continuous_const)
  have hD : Continuous D := continuous_fst.prodMk (continuous_fst.add continuous_snd)
  have hmap : MapsTo C univ S := by
    intro z hz
    exact ⟨⟨le_min (le_max_right _ _) (hε.le.trans hM),min_le_right _ _⟩,
      ⟨le_min (le_max_right _ _) hM,min_le_right _ _⟩⟩
  have hmapD : MapsTo D S {z : ℝ  ×  ℝ | 0<z.2 ∧ z.1/z.2∈Ioo (-1:ℝ) 1} := by
    intro z hz
    have hd : 0<z.2 := hε.trans_le hz.2.1
    have hy : 0<z.1+z.2 := add_pos_of_nonneg_of_pos hz.1.1 hd
    exact ⟨hy,lt_of_lt_of_le (by norm_num) (div_nonneg hz.1.1 hy.le),
      (div_lt_one hy).2 (by linarith)⟩
  let f : ℝ  ×  ℝ  →  ℝ := fun z=>intermediateLaunchDrift k ρ z.1 (z.1+z.2)
  have hf : ContinuousOn f S :=
    (continuousOn_intermediateLaunchDrift hk hk4 hρ).comp hD.continuousOn hmapD
  have hK : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hne : S.Nonempty := ⟨(0,ε),⟨le_rfl,hε.le.trans hM⟩,⟨le_rfl,hM⟩⟩
  obtain ⟨z,hz,hmax⟩ := hK.exists_isMaxOn hne hf.abs
  refine ⟨f ∘ C,continuousOn_univ.1 (hf.comp hC.continuousOn hmap),
    ⟨|f z|,fun z'=>hmax (hmap (mem_univ z'))⟩,?_⟩
  intro x d hx hd
  have hCeq : C (x,d)=(x,d) := by
    dsimp [C]
    rw [max_eq_left hx.1,min_eq_left hx.2,max_eq_left hd.1,min_eq_left hd.2]
  simp [Function.comp_apply,hCeq,f]

end IGBlueprint.Lib.N3_2
