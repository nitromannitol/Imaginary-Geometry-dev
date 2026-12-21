import IGBlueprint.Lib.N3_2ZhanClip
import IGBlueprint.Lib.N3_2ZhanVDeriv

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N3_2

/-- The nonsingular drift correction in the degenerate launch of Zhan
(3.13)–(3.14). This formula extends across the initial zero force gap. -/
def intermediateLaunchDrift (k ρ x y : ℝ) : ℝ :=
  ρ/y-k*(1-x/y)*(deriv (intermediateU k ρ) (x/y)/intermediateU k ρ (x/y))/y

theorem intermediateLaunchDrift_eq {k ρ x y : ℝ} (hx : 0<x) (hy : x<y) :
    intermediateLaunchDrift k ρ x y=intermediateJ k ρ x y+ρ/x := by
  unfold intermediateLaunchDrift intermediateJ
  rw [intermediateG_eq_U]
  field_simp [hx.ne',(hx.trans hy).ne']
  ring

/-- At the coincident initial force, the removable singularity has the
value prescribed in the launch argument. -/
theorem intermediateLaunchDrift_zero (k ρ y : ℝ) :
    intermediateLaunchDrift k ρ 0 y=ρ/y-k*(deriv (intermediateU k ρ) 0/intermediateU k ρ 0)/y := by
  simp [intermediateLaunchDrift]

theorem continuousOn_intermediateLaunchDrift {k ρ : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) :
    ContinuousOn (fun z : ℝ×ℝ=>intermediateLaunchDrift k ρ z.1 z.2)
      {z | 0<z.2 ∧ z.1/z.2∈Ioo (-1:ℝ) 1} := by
  let S : Set (ℝ×ℝ) := {z | 0<z.2 ∧ z.1/z.2∈Ioo (-1:ℝ) 1}
  have hratio : ContinuousOn (fun z : ℝ×ℝ=>z.1/z.2) S :=
    continuous_fst.continuousOn.div continuous_snd.continuousOn (fun z hz=>hz.1.ne')
  have hmap : MapsTo (fun z : ℝ×ℝ=>z.1/z.2) S (Ioo (-1:ℝ) 1) := fun z hz=>hz.2
  obtain ⟨hU,hpos⟩ := intermediateU_smooth_positive hk hk4 hρ
  have hd : ContDiffOn ℝ 1 (deriv (intermediateU k ρ)) (Ioo (-1:ℝ) 1) := hU.deriv_of_isOpen isOpen_Ioo (by simp)
  have hL : ContinuousOn (fun r=>deriv (intermediateU k ρ) r/intermediateU k ρ r) (Ioo (-1:ℝ) 1) :=
    hd.continuousOn.div hU.continuousOn (fun r hr=>(hpos r hr).ne')
  exact (continuous_const.continuousOn.div continuous_snd.continuousOn (fun z hz=>hz.1.ne')).sub
    (((continuous_const.continuousOn.mul (continuous_const.continuousOn.sub hratio)).mul
      (hL.comp hratio hmap)).div continuous_snd.continuousOn (fun z hz=>hz.1.ne'))

/-- A globally continuous bounded drift agrees with the genuine launch
correction on a fixed positive remote-gap collar. -/
def intermediateLaunchClip (d : ℝ) (z : ℝ×ℝ) : ℝ×ℝ :=
  (min (max z.1 0) (d/4),min (max z.2 (d/2)) (2*d))

theorem intermediateLaunchClip_continuous (d : ℝ) : Continuous (intermediateLaunchClip d) :=
  ((continuous_fst.max continuous_const).min continuous_const).prodMk
    ((continuous_snd.max continuous_const).min continuous_const)

theorem intermediateLaunchClip_mem {d : ℝ} (hd : 0<d) (z : ℝ×ℝ) :
    intermediateLaunchClip d z∈Icc (0:ℝ) (d/4)×ˢIcc (d/2) (2*d) := by
  constructor
  · exact ⟨le_min (le_max_right _ _) (by linarith),min_le_right _ _⟩
  · exact ⟨le_min (le_max_right _ _) (by linarith),min_le_right _ _⟩

theorem intermediateLaunchClip_eq {d : ℝ} {z : ℝ×ℝ}
    (hz : z∈Icc (0:ℝ) (d/4)×ˢIcc (d/2) (2*d)) : intermediateLaunchClip d z=z := by
  exact Prod.ext (by dsimp [intermediateLaunchClip]; rw [max_eq_left hz.1.1,min_eq_left hz.1.2])
    (by dsimp [intermediateLaunchClip]; rw [max_eq_left hz.2.1,min_eq_left hz.2.2])

theorem intermediateLaunchDrift_clipped {k ρ d : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hd : 0<d) :
    let F := (fun z : ℝ×ℝ=>intermediateLaunchDrift k ρ z.1 z.2) ∘ intermediateLaunchClip d
    Continuous F ∧ (∃ M : ℝ,∀ z,|F z|≤M) ∧
    ∀ z∈Icc (0:ℝ) (d/4)×ˢIcc (d/2) (2*d),F z=intermediateLaunchDrift k ρ z.1 z.2 := by
  dsimp only
  let S := Icc (0:ℝ) (d/4)×ˢIcc (d/2) (2*d)
  have hsub : S⊆{z : ℝ×ℝ | 0<z.2 ∧ z.1/z.2∈Ioo (-1:ℝ) 1} := by
    intro z hz
    have hy : 0<z.2 := (by linarith : 0<d/2).trans_le hz.2.1
    exact ⟨hy,lt_of_lt_of_le (by norm_num) (div_nonneg hz.1.1 hy.le),
      (div_lt_one hy).2 (by linarith [hz.1.2,hz.2.1])⟩
  have hc := (continuousOn_intermediateLaunchDrift hk hk4 hρ).mono hsub
  have hmap : MapsTo (intermediateLaunchClip d) univ S := fun z _=>intermediateLaunchClip_mem hd z
  have hK : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hne : S.Nonempty := ⟨(0,d),⟨le_rfl,by linarith⟩,⟨by linarith,by linarith⟩⟩
  obtain ⟨v,hv,hmax⟩ := hK.exists_isMaxOn hne hc.abs
  exact ⟨continuousOn_univ.1 (hc.comp (intermediateLaunchClip_continuous d).continuousOn hmap),
    ⟨|intermediateLaunchDrift k ρ v.1 v.2|,fun z=>hmax (hmap (mem_univ z))⟩,
    fun z hz=>by simp [Function.comp_apply,intermediateLaunchClip_eq hz]⟩

end IGBlueprint.Lib.N3_2
